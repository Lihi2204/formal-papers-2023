module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.Data.Int.Lucas

import Papers.arxiv_2303_15478.FloorGenerating
import PaperLib.NumberTheory.LucasLehmer.LucasNumber

/-!
# Fibonacci and Lucas Floor Generating Functions and Double Gibonacci Series

This module formalizes Section 6 ("Concluding comments") of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`, lines 1333–1378): the classical ordinary generating functions of `Nat.fib`
and `Nat.lucas`, the floor-quotient generating functions `∑_{n = 0}^∞ F_{⌊n / k⌋} z^n` and
`∑_{n = 0}^∞ L_{⌊n / k⌋} z^n` over `[RCLike 𝕜]`, the characteristic denominator `D_k(p)`
(`doubleFloorDenom`), and all four closed-form double-Fibonacci/Lucas infinite series under the
sharp convergence condition `φ ^ (k + 1) < p ^ k` (together with integer corollaries for `3 ≤ p`
and for `3 ≤ k, 2 ≤ p`, plus divergence counterexamples at `(k, p) = (1, 2)` and `(2, 2)` and a
convergent counterexample at `(k, p, m) = (1, 3, 0)` witnessing the two misprints in the third
displayed identity).

## Main declarations

* `hasSum_fib_mul_pow`, `tsum_fib_mul_pow`, `hasSum_lucas_mul_pow`, `tsum_lucas_mul_pow`:
  classical ordinary generating functions of `F_n` and `L_n` on `‖z‖ < φ⁻¹` (`= |ψ|`) over
  `[RCLike 𝕜]` (`main.tex` line 1345).
* `hasSum_fib_div_mul_pow`, `tsum_fib_div_mul_pow`,
  `hasSum_fib_div_mul_pow_of_norm_lt_abs_goldenConj`,
  `hasSum_lucas_div_mul_pow`, `tsum_lucas_div_mul_pow`,
  `hasSum_lucas_div_mul_pow_of_norm_lt_abs_goldenConj`: floor-quotient generating functions of
  `F_{⌊n / k⌋}` and `L_{⌊n / k⌋}` on `‖z‖ < 1, ‖z ^ k‖ < φ⁻¹` and on `‖z‖ < |ψ|` (`main.tex`
  lines 1346–1350).
* `doubleFloorDenom`, `doubleFloorDenom_def`, `doubleFloorDenom_pos`: the degree-`(4k + 2)`
  denominator `D_k(p)` (`main.tex` line 1376) and its strict positivity whenever `1 ≤ k`, `0 < p`,
  and `φ ^ (k + 1) < p ^ k`.
* `hasSum_doubleFloorDenom_mul_fib_div_mul_fib`, `doubleFloorDenom_mul_tsum_fib_div_mul_fib`,
  `hasSum_doubleFloorDenom_mul_fib_div_mul_lucas`, `doubleFloorDenom_mul_tsum_fib_div_mul_lucas`,
  `hasSum_doubleFloorDenom_mul_lucas_div_mul_fib`, `doubleFloorDenom_mul_tsum_lucas_div_mul_fib`,
  `hasSum_doubleFloorDenom_mul_lucas_div_mul_lucas`,
  `doubleFloorDenom_mul_tsum_lucas_div_mul_lucas`: all four double-Fibonacci/Lucas infinite series
  (`main.tex` lines 1356–1375, with the repaired third identity) under `1 ≤ k`, `0 < p`, and
  `φ ^ (k + 1) < p ^ k`, plus integer specializations `..._of_three_le_p` (`1 ≤ k, 3 ≤ p`) and
  `..._of_three_le_k` (`3 ≤ k, 2 ≤ p`).
* `not_summable_fib_div_one_mul_fib_div_two_pow`, `not_summable_fib_div_two_mul_fib_div_two_pow`,
  `doubleFloorDenom_mul_tsum_lucas_div_mul_fib_printed_counterexample`: divergence counterexamples
  at `(k, p) = (1, 2)` and `(2, 2)` and convergent counterexample at `(k, p, m) = (1, 3, 0)`
  demonstrating `80 ≠ -154` for the literal printed third identity.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 6 (lines 1333–1378).

## Formalization Notes

* Section 6, Theorem (`main.tex` line 1354): the theorem states convergence and closed-form
  identities for all integers `k ≥ 1` and `p ≥ 2`. Evaluating the floor generating functions at
  `z = φ / p` requires `|(φ / p)^k| < |ψ| = φ⁻¹`, i.e. `φ^{k + 1} < p^k`. For `p = 2` and
  `k ∈ {1, 2}`, we have `φ^2 = (3 + √5) / 2 > 2` and `φ^3 = 2 + √5 > 4`, so the series diverge
  (`not_summable_fib_div_one_mul_fib_div_two_pow`, `not_summable_fib_div_two_mul_fib_div_two_pow`).
  Convergence holds for every real `p > 0` with `φ^{k + 1} < p^k` — in particular for all integers
  `k ≥ 1, p ≥ 3` (`goldenRatio_pow_succ_lt_pow_of_three_le`) and all integers `k ≥ 3, p ≥ 2`
  (`goldenRatio_pow_succ_lt_pow_of_three_le_k`).
* Section 6, Theorem, third identity (`main.tex` lines 1364–1369): in the closed form for
  `D_k(p) ∑_{n = 0}^∞ L_{⌊n / k⌋} F_{n + m} / p^{n + 1}`, the `p^{2k + 1}` bracket prints
  `+ 3 (-1)^k L_m` instead of `+ 3 (-1)^k F_m` (line 1366), and the `p^{k + 1}` term prints
  `+ (-1)^k p^{k + 1} (3 (-1)^m F_{k - m} + F_{k + m})` instead of
  `- (-1)^k p^{k + 1} (3 (-1)^m F_{k - m} + F_{k + m})` (line 1368). At the convergent parameter
  choice `(k, p, m) = (1, 3, 0)`, `D_1(3) ∑_{n = 0}^∞ L_n F_n / 3^{n + 1} = 80`, whereas the
  literal printed right-hand side evaluates to `-154 ≠ 80`
  (`doubleFloorDenom_mul_tsum_lucas_div_mul_fib_printed_counterexample`).
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Classical and floor-quotient generating functions of Fibonacci and Lucas numbers -/

private theorem abs_goldenConj_eq_inv_goldenRatio : |ψ| = φ⁻¹ := by
  rw [abs_of_neg Real.goldenConj_neg, Real.inv_goldenRatio]

/-- Classical ordinary generating function (`HasSum` form) of `Nat.fib` on `‖z‖ < φ⁻¹` over
`[RCLike 𝕜]`: `∑_{n = 0}^∞ F_n z^n = z / (1 - z - z^2)`. -/
theorem hasSum_fib_mul_pow {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < φ⁻¹) :
    HasSum (fun n : ℕ ↦ (Nat.fib n : 𝕜) * z ^ n) (z / (1 - z - z ^ 2)) := by
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hφz_lt : ‖(φ : 𝕜) * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hφ_pos]
    calc φ * ‖z‖ < φ * φ⁻¹ := mul_lt_mul_of_pos_left hz hφ_pos
      _ = 1 := mul_inv_cancel₀ hφ_pos.ne'
  have hψ_lt1 : |ψ| < 1 := by
    rw [abs_goldenConj_eq_inv_goldenRatio]
    exact inv_lt_one_of_one_lt₀ hφ_gt1
  have hφinv_lt1 : φ⁻¹ < 1 := by rwa [← abs_goldenConj_eq_inv_goldenRatio]
  have hψz_lt : ‖(ψ : 𝕜) * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_ofReal]
    calc |ψ| * ‖z‖ < 1 * 1 :=
        mul_lt_mul'' hψ_lt1 (hz.trans hφinv_lt1) (abs_nonneg ψ) (norm_nonneg z)
      _ = 1 := one_mul 1
  have h1a : 1 - (φ : 𝕜) * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
    rw [← h1, norm_one] at hφz_lt; exact lt_irrefl 1 hφz_lt
  have h1b : 1 - (ψ : 𝕜) * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
    rw [← h1, norm_one] at hψz_lt; exact lt_irrefl 1 hψz_lt
  have h5_ne : ((√5 : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (by positivity)
  have hsum_ab : (φ : 𝕜) + (ψ : 𝕜) = 1 := by
    rw [← RCLike.ofReal_add, Real.goldenRatio_add_goldenConj, RCLike.ofReal_one]
  have hmul_ab : (φ : 𝕜) * (ψ : 𝕜) = -1 := by
    rw [← RCLike.ofReal_mul, Real.goldenRatio_mul_goldenConj, RCLike.ofReal_neg, RCLike.ofReal_one]
  have hsub_ab : (φ : 𝕜) - (ψ : 𝕜) = ((√5 : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_sub, Real.goldenRatio_sub_goldenConj]
  have hcomb := ((hasSum_geometric_of_norm_lt_one hφz_lt).sub
    (hasSum_geometric_of_norm_lt_one hψz_lt)).mul_left ((√5 : ℝ) : 𝕜)⁻¹
  have hrhs : ((√5 : ℝ) : 𝕜)⁻¹ *
      ((1 - (φ : 𝕜) * z)⁻¹ - (1 - (ψ : 𝕜) * z)⁻¹) =
      z / (1 - z - z ^ 2) := by
    have hden : (1 - (φ : 𝕜) * z) * (1 - (ψ : 𝕜) * z) = 1 - z - z ^ 2 := by
      linear_combination -z * hsum_ab + z ^ 2 * hmul_ab
    have hnum : (1 - (ψ : 𝕜) * z) - (1 - (φ : 𝕜) * z) = ((√5 : ℝ) : 𝕜) * z := by
      linear_combination z * hsub_ab
    rw [inv_sub_inv h1a h1b, hnum, hden]
    field_simp [h5_ne]
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hfib_k : (Nat.fib n : 𝕜) = ((√5 : ℝ) : 𝕜)⁻¹ * ((φ : 𝕜) ^ n - (ψ : 𝕜) ^ n) := by
    have hm := congrArg (RCLike.ofReal (K := 𝕜)) (Real.coe_fib_eq n)
    rw [RCLike.ofReal_natCast, RCLike.ofReal_div, RCLike.ofReal_sub, RCLike.ofReal_pow,
      RCLike.ofReal_pow] at hm
    rw [hm, div_eq_inv_mul]
  rw [hfib_k, mul_pow, mul_pow]
  ring

/-- Classical ordinary generating function (`tsum` form) of `Nat.fib` on `‖z‖ < φ⁻¹` over
`[RCLike 𝕜]`. -/
theorem tsum_fib_mul_pow {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < φ⁻¹) :
    (∑' n : ℕ, (Nat.fib n : 𝕜) * z ^ n) = z / (1 - z - z ^ 2) :=
  (hasSum_fib_mul_pow hz).tsum_eq

/-- Classical ordinary generating function (`HasSum` form) of `Nat.lucas` on `‖z‖ < φ⁻¹` over
`[RCLike 𝕜]`: `∑_{n = 0}^∞ L_n z^n = (2 - z) / (1 - z - z^2)`. -/
theorem hasSum_lucas_mul_pow {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < φ⁻¹) :
    HasSum (fun n : ℕ ↦ (Nat.lucas n : 𝕜) * z ^ n) ((2 - z) / (1 - z - z ^ 2)) := by
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hφz_lt : ‖(φ : 𝕜) * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hφ_pos]
    calc φ * ‖z‖ < φ * φ⁻¹ := mul_lt_mul_of_pos_left hz hφ_pos
      _ = 1 := mul_inv_cancel₀ hφ_pos.ne'
  have hψ_lt1 : |ψ| < 1 := by
    rw [abs_goldenConj_eq_inv_goldenRatio]
    exact inv_lt_one_of_one_lt₀ hφ_gt1
  have hφinv_lt1 : φ⁻¹ < 1 := by rwa [← abs_goldenConj_eq_inv_goldenRatio]
  have hψz_lt : ‖(ψ : 𝕜) * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_ofReal]
    calc |ψ| * ‖z‖ < 1 * 1 :=
        mul_lt_mul'' hψ_lt1 (hz.trans hφinv_lt1) (abs_nonneg ψ) (norm_nonneg z)
      _ = 1 := one_mul 1
  have h1a : 1 - (φ : 𝕜) * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
    rw [← h1, norm_one] at hφz_lt; exact lt_irrefl 1 hφz_lt
  have h1b : 1 - (ψ : 𝕜) * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
    rw [← h1, norm_one] at hψz_lt; exact lt_irrefl 1 hψz_lt
  have hsum_ab : (φ : 𝕜) + (ψ : 𝕜) = 1 := by
    rw [← RCLike.ofReal_add, Real.goldenRatio_add_goldenConj, RCLike.ofReal_one]
  have hmul_ab : (φ : 𝕜) * (ψ : 𝕜) = -1 := by
    rw [← RCLike.ofReal_mul, Real.goldenRatio_mul_goldenConj, RCLike.ofReal_neg, RCLike.ofReal_one]
  have hcomb := (hasSum_geometric_of_norm_lt_one hφz_lt).add
    (hasSum_geometric_of_norm_lt_one hψz_lt)
  have hrhs : (1 - (φ : 𝕜) * z)⁻¹ + (1 - (ψ : 𝕜) * z)⁻¹ =
      (2 - z) / (1 - z - z ^ 2) := by
    have hden : (1 - (φ : 𝕜) * z) * (1 - (ψ : 𝕜) * z) = 1 - z - z ^ 2 := by
      linear_combination -z * hsum_ab + z ^ 2 * hmul_ab
    have hnum : (1 - (ψ : 𝕜) * z) + (1 - (φ : 𝕜) * z) = 2 - z := by
      linear_combination -z * hsum_ab
    rw [inv_add_inv h1a h1b, add_comm (1 - (φ : 𝕜) * z), hnum, hden]
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hluc_k : (Nat.lucas n : 𝕜) = (φ : 𝕜) ^ n + (ψ : 𝕜) ^ n := by
    have hm := congrArg (RCLike.ofReal (K := 𝕜)) (Real.coe_lucas_eq n)
    rwa [RCLike.ofReal_natCast, RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_pow] at hm
  rw [hluc_k, mul_pow, mul_pow]
  ring

/-- Classical ordinary generating function (`tsum` form) of `Nat.lucas` on `‖z‖ < φ⁻¹` over
`[RCLike 𝕜]`. -/
theorem tsum_lucas_mul_pow {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < φ⁻¹) :
    (∑' n : ℕ, (Nat.lucas n : 𝕜) * z ^ n) = (2 - z) / (1 - z - z ^ 2) :=
  (hasSum_lucas_mul_pow hz).tsum_eq

/-- Floor-quotient Fibonacci generating function (`HasSum` form) on `‖z‖ < 1` and `‖z ^ k‖ < φ⁻¹`
for `1 ≤ k` over `[RCLike 𝕜]`:
`∑_{n = 0}^∞ F_{⌊n / k⌋} z^n = (1 - z^k) z^k / ((1 - z)(1 - z^k - z^{2k}))`. -/
theorem hasSum_fib_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) (hzk : ‖z ^ k‖ < φ⁻¹) :
    HasSum (fun n : ℕ ↦ (Nat.fib (n / k) : 𝕜) * z ^ n)
      ((1 - z ^ k) * z ^ k / ((1 - z) * (1 - z ^ k - z ^ (2 * k)))) := by
  have h := hasSum_div_mul_pow hk hz (hasSum_fib_mul_pow hzk)
  have hrhs : (1 - z ^ k) / (1 - z) * (z ^ k / (1 - z ^ k - (z ^ k) ^ 2)) =
      (1 - z ^ k) * z ^ k / ((1 - z) * (1 - z ^ k - z ^ (2 * k))) := by
    rw [← pow_mul', div_mul_div_comm]
  rwa [hrhs] at h

/-- Floor-quotient Fibonacci generating function (`tsum` form) on `‖z‖ < 1` and `‖z ^ k‖ < φ⁻¹`. -/
theorem tsum_fib_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) (hzk : ‖z ^ k‖ < φ⁻¹) :
    (∑' n : ℕ, (Nat.fib (n / k) : 𝕜) * z ^ n) =
      (1 - z ^ k) * z ^ k / ((1 - z) * (1 - z ^ k - z ^ (2 * k))) :=
  (hasSum_fib_div_mul_pow hk hz hzk).tsum_eq

/-- Floor-quotient Fibonacci generating function on the disk `‖z‖ < |ψ|` (`main.tex` line 1348). -/
theorem hasSum_fib_div_mul_pow_of_norm_lt_abs_goldenConj {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {z : 𝕜} (hz : ‖z‖ < |ψ|) :
    HasSum (fun n : ℕ ↦ (Nat.fib (n / k) : 𝕜) * z ^ n)
      ((1 - z ^ k) * z ^ k / ((1 - z) * (1 - z ^ k - z ^ (2 * k)))) := by
  rw [abs_goldenConj_eq_inv_goldenRatio] at hz
  have hφinv_lt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hz1 : ‖z‖ < 1 := hz.trans hφinv_lt1
  have hzk : ‖z ^ k‖ < φ⁻¹ := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg z) hz1.le (by omega)).trans_lt hz
  exact hasSum_fib_div_mul_pow hk hz1 hzk

/-- Floor-quotient Lucas generating function (`HasSum` form) on `‖z‖ < 1` and `‖z ^ k‖ < φ⁻¹`
for `1 ≤ k` over `[RCLike 𝕜]`:
`∑_{n = 0}^∞ L_{⌊n / k⌋} z^n = (1 - z^k)(2 - z^k) / ((1 - z)(1 - z^k - z^{2k}))`. -/
theorem hasSum_lucas_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) (hzk : ‖z ^ k‖ < φ⁻¹) :
    HasSum (fun n : ℕ ↦ (Nat.lucas (n / k) : 𝕜) * z ^ n)
      ((1 - z ^ k) * (2 - z ^ k) / ((1 - z) * (1 - z ^ k - z ^ (2 * k)))) := by
  have h := hasSum_div_mul_pow hk hz (hasSum_lucas_mul_pow hzk)
  have hrhs : (1 - z ^ k) / (1 - z) * ((2 - z ^ k) / (1 - z ^ k - (z ^ k) ^ 2)) =
      (1 - z ^ k) * (2 - z ^ k) / ((1 - z) * (1 - z ^ k - z ^ (2 * k))) := by
    rw [← pow_mul', div_mul_div_comm]
  rwa [hrhs] at h

/-- Floor-quotient Lucas generating function (`tsum` form) on `‖z‖ < 1` and `‖z ^ k‖ < φ⁻¹`. -/
theorem tsum_lucas_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) (hzk : ‖z ^ k‖ < φ⁻¹) :
    (∑' n : ℕ, (Nat.lucas (n / k) : 𝕜) * z ^ n) =
      (1 - z ^ k) * (2 - z ^ k) / ((1 - z) * (1 - z ^ k - z ^ (2 * k))) :=
  (hasSum_lucas_div_mul_pow hk hz hzk).tsum_eq

/-- Floor-quotient Lucas generating function on the disk `‖z‖ < |ψ|` (`main.tex` line 1349). -/
theorem hasSum_lucas_div_mul_pow_of_norm_lt_abs_goldenConj {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {z : 𝕜} (hz : ‖z‖ < |ψ|) :
    HasSum (fun n : ℕ ↦ (Nat.lucas (n / k) : 𝕜) * z ^ n)
      ((1 - z ^ k) * (2 - z ^ k) / ((1 - z) * (1 - z ^ k - z ^ (2 * k)))) := by
  rw [abs_goldenConj_eq_inv_goldenRatio] at hz
  have hφinv_lt1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hz1 : ‖z‖ < 1 := hz.trans hφinv_lt1
  have hzk : ‖z ^ k‖ < φ⁻¹ := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg z) hz1.le (by omega)).trans_lt hz
  exact hasSum_lucas_div_mul_pow hk hz1 hzk

/-! ### Characteristic denominator `D_k(p)` and sharp convergence domain -/

/-- Characteristic denominator
`D_k(p) = (p^2 - p - 1) * (p^{4k} - p^{3k} L_k - p^{2k} (L_{2k} - (-1)^k) + (-1)^k p^k L_k + 1)`
of the double-Fibonacci/Lucas floor series over any commutative ring `R`. -/
def doubleFloorDenom {R : Type*} [CommRing R] (k : ℕ) (p : R) : R :=
  (p ^ 2 - p - 1) *
    (p ^ (4 * k) - p ^ (3 * k) * (Int.lucas (k : ℤ) : R) -
      p ^ (2 * k) * ((Int.lucas (2 * (k : ℤ)) : R) - (-1 : R) ^ k) +
      (-1 : R) ^ k * p ^ k * (Int.lucas (k : ℤ) : R) + 1)

/-- Unfolding characterization of `doubleFloorDenom`. -/
theorem doubleFloorDenom_def {R : Type*} [CommRing R] (k : ℕ) (p : R) :
    doubleFloorDenom k p =
      (p ^ 2 - p - 1) *
        (p ^ (4 * k) - p ^ (3 * k) * (Int.lucas (k : ℤ) : R) -
          p ^ (2 * k) * ((Int.lucas (2 * (k : ℤ)) : R) - (-1 : R) ^ k) +
          (-1 : R) ^ k * p ^ k * (Int.lucas (k : ℤ) : R) + 1) := by
  rfl

private theorem doubleFloorDenom_factor (k : ℕ) (p : ℝ) :
    doubleFloorDenom k p =
      (p - φ) * (p - ψ) *
        (p ^ (2 * k) - p ^ k * φ ^ k - φ ^ (2 * k)) *
        (p ^ (2 * k) - p ^ k * ψ ^ k - ψ ^ (2 * k)) := by
  rw [doubleFloorDenom_def]
  have h1 : (p - φ) * (p - ψ) = p ^ 2 - p - 1 := by
    linear_combination -p * Real.goldenRatio_add_goldenConj + Real.goldenRatio_mul_goldenConj
  have hlk : (Int.lucas (k : ℤ) : ℝ) = φ ^ k + ψ ^ k := by
    rw [Int.lucas_natCast, Int.cast_natCast, Real.coe_lucas_eq]
  have hl2k : (Int.lucas (2 * (k : ℤ)) : ℝ) = (φ ^ k) ^ 2 + (ψ ^ k) ^ 2 := by
    rw [show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
      Int.lucas_natCast, Int.cast_natCast, Real.coe_lucas_eq, pow_mul', pow_mul']
  have hrsk : φ ^ k * ψ ^ k = (-1 : ℝ) ^ k := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  have hm1_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  have hp4 : p ^ (4 * k) = (p ^ k) ^ 4 := by rw [← pow_mul, mul_comm k 4]
  have hp3 : p ^ (3 * k) = (p ^ k) ^ 3 := by rw [← pow_mul, mul_comm k 3]
  have hp2 : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2]
  rw [← h1, hlk, hl2k, pow_mul' φ 2 k, pow_mul' ψ 2 k, hp4, hp3, hp2]
  have hq : ((p ^ k) ^ 2 - p ^ k * φ ^ k - (φ ^ k) ^ 2) *
      ((p ^ k) ^ 2 - p ^ k * ψ ^ k - (ψ ^ k) ^ 2) =
      (p ^ k) ^ 4 - (p ^ k) ^ 3 * (φ ^ k + ψ ^ k) -
        (p ^ k) ^ 2 * ((φ ^ k) ^ 2 + (ψ ^ k) ^ 2 - (-1 : ℝ) ^ k) +
        (-1 : ℝ) ^ k * p ^ k * (φ ^ k + ψ ^ k) + 1 := by
    calc ((p ^ k) ^ 2 - p ^ k * φ ^ k - (φ ^ k) ^ 2) *
          ((p ^ k) ^ 2 - p ^ k * ψ ^ k - (ψ ^ k) ^ 2)
      _ = (p ^ k) ^ 4 - (p ^ k) ^ 3 * (φ ^ k + ψ ^ k) -
            (p ^ k) ^ 2 * ((φ ^ k) ^ 2 + (ψ ^ k) ^ 2 - φ ^ k * ψ ^ k) +
            (φ ^ k * ψ ^ k) * p ^ k * (φ ^ k + ψ ^ k) + (φ ^ k * ψ ^ k) ^ 2 := by ring
      _ = _ := by rw [hrsk, hm1_sq]
  rw [mul_assoc ((p - φ) * (p - ψ)), hq]

private theorem goldenRatio_lt_of_pow_succ_lt {k : ℕ} (_hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) : φ < p := by
  by_contra hnot
  have hle : p ≤ φ := le_of_not_gt hnot
  have hp_le : p ^ k ≤ φ ^ k := pow_le_pow_left₀ hp.le hle k
  have hlt : φ ^ k < φ ^ (k + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos Real.goldenRatio_pos k) Real.one_lt_goldenRatio
  linarith

private theorem one_sub_sub_sq_pos_of_abs_lt {w : ℝ} (hw : |w| < φ⁻¹) :
    0 < 1 - w - w ^ 2 := by
  have hfac : 1 - w - w ^ 2 = (1 - φ * w) * (1 - ψ * w) := by
    have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [Real.goldenRatio, Real.goldenConj]
    ring_nf
    rw [h5]
    ring
  have h1 : |φ * w| < 1 := by
    rw [abs_mul, abs_of_pos Real.goldenRatio_pos]
    calc φ * |w| < φ * φ⁻¹ := mul_lt_mul_of_pos_left hw Real.goldenRatio_pos
      _ = 1 := mul_inv_cancel₀ Real.goldenRatio_pos.ne'
  have h2 : |ψ * w| < 1 := by
    rw [abs_mul, abs_goldenConj_eq_inv_goldenRatio]
    have hinv1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    calc φ⁻¹ * |w| < 1 * 1 := mul_lt_mul'' hinv1 (hw.trans hinv1) (by positivity) (abs_nonneg w)
      _ = 1 := one_mul 1
  rw [hfac]
  exact mul_pos (by linarith [abs_lt.mp h1]) (by linarith [abs_lt.mp h2])

private theorem pow_two_mul_sub_pow_mul_sub_pow_pos {k : ℕ} {p r : ℝ} (hp : 0 < p)
    (hrk_lt : |(r / p) ^ k| < φ⁻¹) :
    0 < p ^ (2 * k) - p ^ k * r ^ k - r ^ (2 * k) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp k
  have heq : p ^ (2 * k) - p ^ k * r ^ k - r ^ (2 * k) =
      p ^ (2 * k) * (1 - (r / p) ^ k - ((r / p) ^ k) ^ 2) := by
    rw [div_pow, div_pow, ← pow_mul' r 2 k, pow_mul' p 2 k]
    have hpk_ne : p ^ k ≠ 0 := hpk_pos.ne'
    field_simp
  rw [heq]
  exact mul_pos (pow_pos hp (2 * k)) (one_sub_sub_sq_pos_of_abs_lt hrk_lt)

/-- Whenever `1 ≤ k`, `0 < p`, and `φ ^ (k + 1) < p ^ k`, the denominator `doubleFloorDenom k p` is
strictly positive. -/
theorem doubleFloorDenom_pos {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) : 0 < doubleFloorDenom k p := by
  rw [doubleFloorDenom_factor]
  have hφ_lt_p : φ < p := goldenRatio_lt_of_pow_succ_lt hk hp hconv
  have hpφ_pos : 0 < p - φ := by linarith
  have hpψ_pos : 0 < p - ψ := by linarith [Real.goldenConj_neg, Real.goldenRatio_pos]
  have hpk_pos : 0 < p ^ k := pow_pos hp k
  have hw_lt : (φ / p) ^ k < φ⁻¹ := by
    rw [div_pow, div_lt_iff₀ hpk_pos]
    calc φ ^ k = φ⁻¹ * φ ^ (k + 1) := by
          rw [pow_succ' φ k, ← mul_assoc, inv_mul_cancel₀ Real.goldenRatio_pos.ne', one_mul]
      _ < φ⁻¹ * p ^ k := mul_lt_mul_of_pos_left hconv (inv_pos.mpr Real.goldenRatio_pos)
  have hv_lt : |(ψ / p) ^ k| < φ⁻¹ := by
    rw [abs_pow, abs_div, abs_of_pos hp]
    have hψφ : |ψ| / p < φ / p := by
      refine div_lt_div_of_pos_right ?_ hp
      rw [abs_goldenConj_eq_inv_goldenRatio]
      exact (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio
    exact (pow_lt_pow_left₀ hψφ (div_nonneg (abs_nonneg ψ) hp.le) (by omega)).trans hw_lt
  have hq1_pos : 0 < p ^ (2 * k) - p ^ k * φ ^ k - φ ^ (2 * k) :=
    pow_two_mul_sub_pow_mul_sub_pow_pos hp
      (by rwa [abs_of_pos (pow_pos (div_pos Real.goldenRatio_pos hp) k)])
  have hq2_pos : 0 < p ^ (2 * k) - p ^ k * ψ ^ k - ψ ^ (2 * k) :=
    pow_two_mul_sub_pow_mul_sub_pow_pos hp hv_lt
  exact mul_pos (mul_pos (mul_pos hpφ_pos hpψ_pos) hq1_pos) hq2_pos

/-- For every `1 ≤ k` and every integer `3 ≤ p`, the convergence condition
`φ ^ (k + 1) < (p : ℝ) ^ k` holds. -/
theorem goldenRatio_pow_succ_lt_pow_of_three_le {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp : 3 ≤ p) :
    φ ^ (k + 1) < (p : ℝ) ^ k := by
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hφ2_lt3 : φ ^ 2 < 3 := by linarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
  calc φ ^ (k + 1) ≤ φ ^ (2 * k) :=
        pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
    _ = (φ ^ 2) ^ k := pow_mul φ 2 k
    _ < (3 : ℝ) ^ k := pow_lt_pow_left₀ hφ2_lt3 (by positivity) (by omega)
    _ ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp_real k

/-- For every `3 ≤ k` and every integer `2 ≤ p`, the convergence condition
`φ ^ (k + 1) < (p : ℝ) ^ k` holds. -/
theorem goldenRatio_pow_succ_lt_pow_of_three_le_k {k : ℕ} (hk : 3 ≤ k) {p : ℤ} (hp : 2 ≤ p) :
    φ ^ (k + 1) < (p : ℝ) ^ k := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  have h2 : φ ^ (3 + d + 1) < (2 : ℝ) ^ (3 + d) := by
    induction d with
    | zero =>
      have hφ2 := Real.goldenRatio_sq
      have hφ4 : φ ^ 4 = 3 * φ + 2 := by
        calc φ ^ 4 = (φ ^ 2) ^ 2 := by ring
          _ = (φ + 1) ^ 2 := by rw [hφ2]
          _ = φ ^ 2 + 2 * φ + 1 := by ring
          _ = 3 * φ + 2 := by rw [hφ2]; ring
      norm_num
      linarith [Real.goldenRatio_lt_two]
    | succ d ih =>
      rw [show 3 + (d + 1) + 1 = (3 + d + 1) + 1 by omega, pow_succ φ (3 + d + 1),
        show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ (2 : ℝ) (3 + d)]
      exact mul_lt_mul'' ih Real.goldenRatio_lt_two (pow_nonneg Real.goldenRatio_pos.le _)
        Real.goldenRatio_pos.le
  exact h2.trans_le (pow_le_pow_left₀ (by norm_num) hp_real (3 + d))

/-! ### Closed-form double-Fibonacci/Lucas floor series (`main.tex` lines 1353–1377) -/

private theorem doubleFloorDenom_factor_symm (k : ℕ) (p : ℝ) {r s : ℝ} (hrs_add : r + s = 1)
    (hrs_mul : r * s = -1) :
    doubleFloorDenom k p =
      (p - r) * (p - s) *
        (p ^ (2 * k) - p ^ k * r ^ k - r ^ (2 * k)) *
        (p ^ (2 * k) - p ^ k * s ^ k - s ^ (2 * k)) := by
  rw [doubleFloorDenom_factor]
  have h1 : (p - φ) * (p - ψ) = (p - r) * (p - s) := by
    linear_combination -p * Real.goldenRatio_add_goldenConj + Real.goldenRatio_mul_goldenConj +
      p * hrs_add - hrs_mul
  have hlk : φ ^ k + ψ ^ k = r ^ k + s ^ k := by
    have hp_sum : ∀ n : ℕ, φ ^ n + ψ ^ n = r ^ n + s ^ n := by
      intro n
      induction n using Nat.twoStepInduction with
      | zero => simp
      | one => simp [Real.goldenRatio_add_goldenConj, hrs_add]
      | more n ih0 ih1 =>
        have hφ_step : φ ^ (n + 2) + ψ ^ (n + 2) =
            (φ + ψ) * (φ ^ (n + 1) + ψ ^ (n + 1)) - (φ * ψ) * (φ ^ n + ψ ^ n) := by ring
        have hr_step : r ^ (n + 2) + s ^ (n + 2) =
            (r + s) * (r ^ (n + 1) + s ^ (n + 1)) - (r * s) * (r ^ n + s ^ n) := by ring
        rw [hφ_step, hr_step, Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj,
          hrs_add, hrs_mul, ih0, ih1]
    exact hp_sum k
  have hl2k : φ ^ (2 * k) + ψ ^ (2 * k) = r ^ (2 * k) + s ^ (2 * k) := by
    have hφ_sq : φ ^ (2 * k) + ψ ^ (2 * k) = (φ ^ k + ψ ^ k) ^ 2 - 2 * (φ * ψ) ^ k := by
      rw [pow_mul' φ 2 k, pow_mul' ψ 2 k, mul_pow]; ring
    have hr_sq : r ^ (2 * k) + s ^ (2 * k) = (r ^ k + s ^ k) ^ 2 - 2 * (r * s) ^ k := by
      rw [pow_mul' r 2 k, pow_mul' s 2 k, mul_pow]; ring
    rw [hφ_sq, hr_sq, hlk, Real.goldenRatio_mul_goldenConj, hrs_mul]
  have h2 : (p ^ (2 * k) - p ^ k * φ ^ k - φ ^ (2 * k)) *
      (p ^ (2 * k) - p ^ k * ψ ^ k - ψ ^ (2 * k)) =
      (p ^ (2 * k) - p ^ k * r ^ k - r ^ (2 * k)) *
        (p ^ (2 * k) - p ^ k * s ^ k - s ^ (2 * k)) := by
    have hexp : ∀ a b : ℝ, a * b = (-1 : ℝ) ^ k →
        (p ^ (2 * k) - p ^ k * a - a ^ 2) * (p ^ (2 * k) - p ^ k * b - b ^ 2) =
          (p ^ (2 * k)) ^ 2 - p ^ (2 * k) * p ^ k * (a + b) -
            p ^ (2 * k) * (a ^ 2 + b ^ 2 - (-1 : ℝ) ^ k) +
            (-1 : ℝ) ^ k * p ^ k * (a + b) + ((-1 : ℝ) ^ k) ^ 2 := fun a b hab ↦ by
      calc (p ^ (2 * k) - p ^ k * a - a ^ 2) * (p ^ (2 * k) - p ^ k * b - b ^ 2)
        _ = (p ^ (2 * k)) ^ 2 - p ^ (2 * k) * p ^ k * (a + b) -
              p ^ (2 * k) * (a ^ 2 + b ^ 2 - a * b) +
              (a * b) * p ^ k * (a + b) + (a * b) ^ 2 := by ring
        _ = _ := by rw [hab]
    rw [pow_mul' φ 2 k, pow_mul' ψ 2 k, pow_mul' r 2 k, pow_mul' s 2 k,
      hexp (φ ^ k) (ψ ^ k) (by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]),
      hexp (r ^ k) (s ^ k) (by rw [← mul_pow, hrs_mul]),
      hlk, ← pow_mul' φ 2 k, ← pow_mul' ψ 2 k, hl2k, pow_mul' r 2 k, pow_mul' s 2 k]
  rw [h1, mul_assoc ((p - r) * (p - s)), h2, ← mul_assoc]

private theorem hasSum_fib_div_mul_golden_branch {k : ℕ} (hk : 1 ≤ k) (m : ℤ)
    {p r s : ℝ} (hp : 0 < p) (hr_lt : |r / p| < 1) (hrk_lt : |(r / p) ^ k| < φ⁻¹)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hrs_add : r + s = 1) (hrs_mul : r * s = -1) :
    HasSum (fun n : ℕ ↦
        doubleFloorDenom k p * ((Nat.fib (n / k) : ℝ) * r ^ ((n : ℤ) + m) / p ^ (n + 1)))
      (p ^ (3 * k + 1) * r ^ ((k : ℤ) + m) + p ^ (3 * k) * r ^ ((k : ℤ) + m - 1) -
        p ^ (2 * k + 1) * ((-1 : ℝ) ^ k * r ^ m + r ^ (2 * (k : ℤ) + m)) -
        p ^ (2 * k) * ((-1 : ℝ) ^ k * r ^ (m - 1) + r ^ (2 * (k : ℤ) + m - 1)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) * (r ^ ((k : ℤ) + m) - (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m)) +
        (-1 : ℝ) ^ k * p ^ k * (r ^ ((k : ℤ) + m - 1) + (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m + 1)) +
        p * r ^ m + r ^ (m - 1)) := by
  have hp_ne : p ≠ 0 := hp.ne'
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp_ne
  have hbase := ((hasSum_fib_div_mul_pow (𝕜 := ℝ) hk
    (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])).mul_left
    (doubleFloorDenom k p * r ^ m / p))
  have h1_sub_ne : 1 - r / p ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hr_lt
  have hpr_ne : p - r ≠ 0 := fun h0 ↦
    h1_sub_ne (by rw [show r = p by linarith, div_self hp_ne, sub_self])
  have hquad_ne : p ^ (2 * k) - p ^ k * r ^ k - r ^ (2 * k) ≠ 0 :=
    (pow_two_mul_sub_pow_mul_sub_pow_pos hp hrk_lt).ne'
  have hden_fac := doubleFloorDenom_factor_symm k p hrs_add hrs_mul
  have hrsk : r ^ k * s ^ k = (-1 : ℝ) ^ k := by rw [← mul_pow, hrs_mul]
  have hm1_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  have hs_neg : -s = r⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hrs_mul)
  have hstep_r : ∀ j : ℤ, r ^ j * (p - s) = p * r ^ j + r ^ (j - 1) := fun j ↦ by
    rw [sub_eq_add_neg, hs_neg, mul_add, ← zpow_sub_one₀ hr0]; ring
  have hrm_rk : r ^ m * r ^ k = r ^ ((k : ℤ) + m) := by
    rw [← zpow_natCast r k, ← zpow_add₀ hr0, add_comm]
  have hrm_r2k : r ^ m * (r ^ k) ^ 2 = r ^ (2 * (k : ℤ) + m) := by
    rw [← pow_mul', ← zpow_natCast r (2 * k), ← zpow_add₀ hr0,
      show m + ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) + m by push_cast; ring]
  have hrm_sk : r ^ m * s ^ k = (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m) := by
    have hr_eq : r = (-1 : ℝ) * s⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hs0]; exact hrs_mul
    rw [hr_eq, mul_zpow, inv_zpow, ← zpow_neg, mul_assoc, ← zpow_natCast s k,
      ← zpow_add₀ hs0, show -m + (k : ℤ) = (k : ℤ) - m by ring]
  have hsm_step : s ^ ((k : ℤ) - m) * s = s ^ ((k : ℤ) - m + 1) :=
    (zpow_add_one₀ hs0 ((k : ℤ) - m)).symm
  have hpoly_F : (p ^ k - r ^ k) * r ^ k * ((p ^ k) ^ 2 - p ^ k * s ^ k - (s ^ k) ^ 2) =
      (p ^ k) ^ 3 * r ^ k - (p ^ k) ^ 2 * ((-1 : ℝ) ^ k + (r ^ k) ^ 2) +
        (-1 : ℝ) ^ k * p ^ k * (r ^ k - s ^ k) + 1 := by
    calc (p ^ k - r ^ k) * r ^ k * ((p ^ k) ^ 2 - p ^ k * s ^ k - (s ^ k) ^ 2)
      _ = (p ^ k) ^ 3 * r ^ k - (p ^ k) ^ 2 * (r ^ k * s ^ k + (r ^ k) ^ 2) +
            (r ^ k * s ^ k) * p ^ k * (r ^ k - s ^ k) + (r ^ k * s ^ k) ^ 2 := by ring
      _ = _ := by rw [hrsk, hm1_sq]
  have hrhs : doubleFloorDenom k p * r ^ m / p *
      ((1 - (r / p) ^ k) * (r / p) ^ k /
        ((1 - r / p) * (1 - (r / p) ^ k - (r / p) ^ (2 * k)))) =
      p ^ (3 * k + 1) * r ^ ((k : ℤ) + m) + p ^ (3 * k) * r ^ ((k : ℤ) + m - 1) -
        p ^ (2 * k + 1) * ((-1 : ℝ) ^ k * r ^ m + r ^ (2 * (k : ℤ) + m)) -
        p ^ (2 * k) * ((-1 : ℝ) ^ k * r ^ (m - 1) + r ^ (2 * (k : ℤ) + m - 1)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) * (r ^ ((k : ℤ) + m) - (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m)) +
        (-1 : ℝ) ^ k * p ^ k * (r ^ ((k : ℤ) + m - 1) + (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m + 1)) +
        p * r ^ m + r ^ (m - 1) := by
    have hclears : doubleFloorDenom k p * r ^ m / p *
        ((1 - (r / p) ^ k) * (r / p) ^ k /
          ((1 - r / p) * (1 - (r / p) ^ k - (r / p) ^ (2 * k)))) =
        r ^ m * (p - s) *
          ((p ^ k - r ^ k) * r ^ k * ((p ^ k) ^ 2 - p ^ k * s ^ k - (s ^ k) ^ 2)) := by
      rw [pow_mul' p 2 k, pow_mul' r 2 k] at hquad_ne
      rw [hden_fac, div_pow r p k, div_pow r p (2 * k), pow_mul' p 2 k, pow_mul' r 2 k,
        pow_mul' s 2 k, one_sub_div hp_ne,
        show (1 : ℝ) - r ^ k / p ^ k - (r ^ k) ^ 2 / (p ^ k) ^ 2 =
          ((p ^ k) ^ 2 - p ^ k * r ^ k - (r ^ k) ^ 2) / (p ^ k) ^ 2 by field_simp,
        one_sub_div hpk_ne]
      field_simp [hpr_ne, hquad_ne]
      rw [div_eq_iff (fun h0 ↦ hquad_ne (by linear_combination h0))]
      ring
    rw [hclears, hpoly_F]
    have hp3k : (p ^ k) ^ 3 = p ^ (3 * k) := by rw [← pow_mul, mul_comm]
    have hp2k : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
    rw [hp3k, hp2k, pow_succ p (3 * k), pow_succ p (2 * k), pow_succ p k]
    calc r ^ m * (p - s) *
          (p ^ (3 * k) * r ^ k - p ^ (2 * k) * ((-1 : ℝ) ^ k + (r ^ k) ^ 2) +
            (-1 : ℝ) ^ k * p ^ k * (r ^ k - s ^ k) + 1)
      _ = p ^ (3 * k) * ((r ^ m * r ^ k) * (p - s)) -
            p ^ (2 * k) * ((-1 : ℝ) ^ k * (r ^ m * (p - s)) + (r ^ m * (r ^ k) ^ 2) * (p - s)) +
            (-1 : ℝ) ^ k * p ^ k * ((r ^ m * r ^ k) * (p - s) - (r ^ m * s ^ k) * (p - s)) +
            r ^ m * (p - s) := by ring
      _ = p ^ (3 * k) * (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) -
            p ^ (2 * k) * ((-1 : ℝ) ^ k * (p * r ^ m + r ^ (m - 1)) +
              (p * r ^ (2 * (k : ℤ) + m) + r ^ (2 * (k : ℤ) + m - 1))) +
            (-1 : ℝ) ^ k * p ^ k * ((p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) -
              (-1 : ℝ) ^ m * (p * s ^ ((k : ℤ) - m) - s ^ ((k : ℤ) - m) * s)) +
            (p * r ^ m + r ^ (m - 1)) := by
          rw [hrm_rk, hrm_r2k, hrm_sk, hstep_r ((k : ℤ) + m), hstep_r m,
            hstep_r (2 * (k : ℤ) + m)]
          ring
      _ = _ := by rw [hsm_step]; ring
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [div_pow r p n, pow_succ p n, add_comm (n : ℤ) m, zpow_add₀ hr0, zpow_natCast]
  ring

private theorem hasSum_lucas_div_mul_golden_branch {k : ℕ} (hk : 1 ≤ k) (m : ℤ)
    {p r s : ℝ} (hp : 0 < p) (hr_lt : |r / p| < 1) (hrk_lt : |(r / p) ^ k| < φ⁻¹)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hrs_add : r + s = 1) (hrs_mul : r * s = -1) :
    HasSum (fun n : ℕ ↦
        doubleFloorDenom k p * ((Nat.lucas (n / k) : ℝ) * r ^ ((n : ℤ) + m) / p ^ (n + 1)))
      (2 * p ^ (4 * k + 1) * r ^ m + 2 * p ^ (4 * k) * r ^ (m - 1) +
        p ^ (3 * k + 1) * (-3 * r ^ ((k : ℤ) + m) - 2 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m)) +
        p ^ (3 * k) * (-3 * r ^ ((k : ℤ) + m - 1) + 2 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m + 1)) +
        p ^ (2 * k + 1) * (r ^ (2 * (k : ℤ) + m) - 2 * (-1 : ℝ) ^ m * s ^ (2 * (k : ℤ) - m) +
          3 * (-1 : ℝ) ^ k * r ^ m) +
        p ^ (2 * k) * (r ^ (2 * (k : ℤ) + m - 1) + 3 * (-1 : ℝ) ^ k * r ^ (m - 1) +
          2 * (-1 : ℝ) ^ m * s ^ (2 * (k : ℤ) - m + 1)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) * (3 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m) - r ^ ((k : ℤ) + m)) -
        (-1 : ℝ) ^ k * p ^ k * (r ^ ((k : ℤ) + m - 1) + 3 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m + 1)) -
        p * r ^ m - r ^ (m - 1)) := by
  have hp_ne : p ≠ 0 := hp.ne'
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp_ne
  have hbase := ((hasSum_lucas_div_mul_pow (𝕜 := ℝ) hk
    (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])).mul_left
    (doubleFloorDenom k p * r ^ m / p))
  have h1_sub_ne : 1 - r / p ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hr_lt
  have hpr_ne : p - r ≠ 0 := fun h0 ↦
    h1_sub_ne (by rw [show r = p by linarith, div_self hp_ne, sub_self])
  have hquad_ne : p ^ (2 * k) - p ^ k * r ^ k - r ^ (2 * k) ≠ 0 :=
    (pow_two_mul_sub_pow_mul_sub_pow_pos hp hrk_lt).ne'
  have hden_fac := doubleFloorDenom_factor_symm k p hrs_add hrs_mul
  have hrsk : r ^ k * s ^ k = (-1 : ℝ) ^ k := by rw [← mul_pow, hrs_mul]
  have hm1_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  have hs_neg : -s = r⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hrs_mul)
  have hstep_r : ∀ j : ℤ, r ^ j * (p - s) = p * r ^ j + r ^ (j - 1) := fun j ↦ by
    rw [sub_eq_add_neg, hs_neg, mul_add, ← zpow_sub_one₀ hr0]; ring
  have hrm_rk : r ^ m * r ^ k = r ^ ((k : ℤ) + m) := by
    rw [← zpow_natCast r k, ← zpow_add₀ hr0, add_comm]
  have hrm_r2k : r ^ m * (r ^ k) ^ 2 = r ^ (2 * (k : ℤ) + m) := by
    rw [← pow_mul', ← zpow_natCast r (2 * k), ← zpow_add₀ hr0,
      show m + ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) + m by push_cast; ring]
  have hr_eq_sinv : r = (-1 : ℝ) * s⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hs0]; exact hrs_mul
  have hrm_sk : r ^ m * s ^ k = (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m) := by
    rw [hr_eq_sinv, mul_zpow, inv_zpow, ← zpow_neg, mul_assoc, ← zpow_natCast s k,
      ← zpow_add₀ hs0, show -m + (k : ℤ) = (k : ℤ) - m by ring]
  have hrm_s2k : r ^ m * (s ^ k) ^ 2 = (-1 : ℝ) ^ m * s ^ (2 * (k : ℤ) - m) := by
    rw [hr_eq_sinv, ← pow_mul', mul_zpow, inv_zpow, ← zpow_neg, mul_assoc,
      ← zpow_natCast s (2 * k), ← zpow_add₀ hs0,
      show -m + ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) - m by push_cast; ring]
  have hsm_step : s ^ ((k : ℤ) - m) * s = s ^ ((k : ℤ) - m + 1) :=
    (zpow_add_one₀ hs0 ((k : ℤ) - m)).symm
  have hs2m_step : s ^ (2 * (k : ℤ) - m) * s = s ^ (2 * (k : ℤ) - m + 1) :=
    (zpow_add_one₀ hs0 (2 * (k : ℤ) - m)).symm
  have hpoly_L :
      (p ^ k - r ^ k) * (2 * p ^ k - r ^ k) * ((p ^ k) ^ 2 - p ^ k * s ^ k - (s ^ k) ^ 2) =
        2 * (p ^ k) ^ 4 + (p ^ k) ^ 3 * (-3 * r ^ k - 2 * s ^ k) +
          (p ^ k) ^ 2 * ((r ^ k) ^ 2 - 2 * (s ^ k) ^ 2 + 3 * (-1 : ℝ) ^ k) +
          (-1 : ℝ) ^ k * p ^ k * (3 * s ^ k - r ^ k) - 1 := by
    calc (p ^ k - r ^ k) * (2 * p ^ k - r ^ k) * ((p ^ k) ^ 2 - p ^ k * s ^ k - (s ^ k) ^ 2)
      _ = 2 * (p ^ k) ^ 4 + (p ^ k) ^ 3 * (-3 * r ^ k - 2 * s ^ k) +
            (p ^ k) ^ 2 * ((r ^ k) ^ 2 - 2 * (s ^ k) ^ 2 + 3 * (r ^ k * s ^ k)) +
            (r ^ k * s ^ k) * p ^ k * (3 * s ^ k - r ^ k) - (r ^ k * s ^ k) ^ 2 := by ring
      _ = _ := by rw [hrsk, hm1_sq]
  have hrhs : doubleFloorDenom k p * r ^ m / p *
      ((1 - (r / p) ^ k) * (2 - (r / p) ^ k) /
        ((1 - r / p) * (1 - (r / p) ^ k - (r / p) ^ (2 * k)))) =
      2 * p ^ (4 * k + 1) * r ^ m + 2 * p ^ (4 * k) * r ^ (m - 1) +
        p ^ (3 * k + 1) * (-3 * r ^ ((k : ℤ) + m) - 2 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m)) +
        p ^ (3 * k) * (-3 * r ^ ((k : ℤ) + m - 1) + 2 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m + 1)) +
        p ^ (2 * k + 1) * (r ^ (2 * (k : ℤ) + m) - 2 * (-1 : ℝ) ^ m * s ^ (2 * (k : ℤ) - m) +
          3 * (-1 : ℝ) ^ k * r ^ m) +
        p ^ (2 * k) * (r ^ (2 * (k : ℤ) + m - 1) + 3 * (-1 : ℝ) ^ k * r ^ (m - 1) +
          2 * (-1 : ℝ) ^ m * s ^ (2 * (k : ℤ) - m + 1)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) * (3 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m) - r ^ ((k : ℤ) + m)) -
        (-1 : ℝ) ^ k * p ^ k * (r ^ ((k : ℤ) + m - 1) + 3 * (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m + 1)) -
        p * r ^ m - r ^ (m - 1) := by
    have hclears : doubleFloorDenom k p * r ^ m / p *
        ((1 - (r / p) ^ k) * (2 - (r / p) ^ k) /
          ((1 - r / p) * (1 - (r / p) ^ k - (r / p) ^ (2 * k)))) =
        r ^ m * (p - s) * ((p ^ k - r ^ k) * (2 * p ^ k - r ^ k) *
          ((p ^ k) ^ 2 - p ^ k * s ^ k - (s ^ k) ^ 2)) := by
      rw [pow_mul' p 2 k, pow_mul' r 2 k] at hquad_ne
      rw [hden_fac, div_pow r p k, div_pow r p (2 * k), pow_mul' p 2 k, pow_mul' r 2 k,
        pow_mul' s 2 k, one_sub_div hp_ne,
        show (1 : ℝ) - r ^ k / p ^ k - (r ^ k) ^ 2 / (p ^ k) ^ 2 =
          ((p ^ k) ^ 2 - p ^ k * r ^ k - (r ^ k) ^ 2) / (p ^ k) ^ 2 by field_simp,
        one_sub_div hpk_ne,
        show (2 : ℝ) - r ^ k / p ^ k = (2 * p ^ k - r ^ k) / p ^ k by field_simp]
      field_simp [hpr_ne, hquad_ne]
      rw [div_eq_iff (fun h0 ↦ hquad_ne (by linear_combination h0))]
      ring
    rw [hclears, hpoly_L]
    have hp4k : (p ^ k) ^ 4 = p ^ (4 * k) := by rw [← pow_mul, mul_comm]
    have hp3k : (p ^ k) ^ 3 = p ^ (3 * k) := by rw [← pow_mul, mul_comm]
    have hp2k : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
    rw [hp4k, hp3k, hp2k, pow_succ p (4 * k), pow_succ p (3 * k), pow_succ p (2 * k),
      pow_succ p k]
    calc r ^ m * (p - s) *
          (2 * p ^ (4 * k) + p ^ (3 * k) * (-3 * r ^ k - 2 * s ^ k) +
            p ^ (2 * k) * ((r ^ k) ^ 2 - 2 * (s ^ k) ^ 2 + 3 * (-1 : ℝ) ^ k) +
            (-1 : ℝ) ^ k * p ^ k * (3 * s ^ k - r ^ k) - 1)
      _ = 2 * p ^ (4 * k) * (r ^ m * (p - s)) +
            p ^ (3 * k) * (-3 * ((r ^ m * r ^ k) * (p - s)) - 2 * ((r ^ m * s ^ k) * (p - s))) +
            p ^ (2 * k) * (((r ^ m * (r ^ k) ^ 2) * (p - s)) -
              2 * ((r ^ m * (s ^ k) ^ 2) * (p - s)) + 3 * (-1 : ℝ) ^ k * (r ^ m * (p - s))) +
            (-1 : ℝ) ^ k * p ^ k * (3 * ((r ^ m * s ^ k) * (p - s)) -
              ((r ^ m * r ^ k) * (p - s))) -
            (r ^ m * (p - s)) := by ring
      _ = 2 * p ^ (4 * k) * (p * r ^ m + r ^ (m - 1)) +
            p ^ (3 * k) * (-3 * (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) -
              2 * ((-1 : ℝ) ^ m * (p * s ^ ((k : ℤ) - m) - s ^ ((k : ℤ) - m) * s))) +
            p ^ (2 * k) * ((p * r ^ (2 * (k : ℤ) + m) + r ^ (2 * (k : ℤ) + m - 1)) -
              2 * ((-1 : ℝ) ^ m * (p * s ^ (2 * (k : ℤ) - m) - s ^ (2 * (k : ℤ) - m) * s)) +
              3 * (-1 : ℝ) ^ k * (p * r ^ m + r ^ (m - 1))) +
            (-1 : ℝ) ^ k * p ^ k * (3 * ((-1 : ℝ) ^ m * (p * s ^ ((k : ℤ) - m) -
              s ^ ((k : ℤ) - m) * s)) -
              (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1))) -
            (p * r ^ m + r ^ (m - 1)) := by
          rw [hrm_rk, hrm_r2k, hrm_sk, hrm_s2k, hstep_r m, hstep_r ((k : ℤ) + m),
            hstep_r (2 * (k : ℤ) + m)]
          ring
      _ = _ := by rw [hsm_step, hs2m_step]; ring
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [div_pow r p n, pow_succ p n, add_comm (n : ℤ) m, zpow_add₀ hr0, zpow_natCast]
  ring

private theorem golden_branch_bounds {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) :
    |φ / p| < 1 ∧ |(φ / p) ^ k| < φ⁻¹ ∧ |ψ / p| < 1 ∧ |(ψ / p) ^ k| < φ⁻¹ := by
  have hφ_lt_p : φ < p := goldenRatio_lt_of_pow_succ_lt hk hp hconv
  have h1 : |φ / p| < 1 := by
    rw [abs_of_pos (div_pos Real.goldenRatio_pos hp), div_lt_one hp]; exact hφ_lt_p
  have h2 : |(φ / p) ^ k| < φ⁻¹ := by
    rw [abs_of_pos (pow_pos (div_pos Real.goldenRatio_pos hp) k), div_pow,
      div_lt_iff₀ (pow_pos hp k)]
    calc φ ^ k = φ⁻¹ * φ ^ (k + 1) := by
          rw [pow_succ' φ k, ← mul_assoc, inv_mul_cancel₀ Real.goldenRatio_pos.ne', one_mul]
      _ < φ⁻¹ * p ^ k := mul_lt_mul_of_pos_left hconv (inv_pos.mpr Real.goldenRatio_pos)
  have hψ_lt_φ : |ψ| < φ := by
    rw [abs_goldenConj_eq_inv_goldenRatio]
    exact (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).trans Real.one_lt_goldenRatio
  have h3 : |ψ / p| < 1 := by
    rw [abs_div, abs_of_pos hp, div_lt_one hp]; exact hψ_lt_φ.trans hφ_lt_p
  have h4 : |(ψ / p) ^ k| < φ⁻¹ := by
    rw [abs_pow, abs_div, abs_of_pos hp]
    have hlt : |ψ| / p < φ / p := div_lt_div_of_pos_right hψ_lt_φ hp
    have hpk : (|ψ| / p) ^ k < (φ / p) ^ k :=
      pow_lt_pow_left₀ hlt (div_nonneg (abs_nonneg ψ) hp.le) (by omega)
    rw [← abs_of_pos (pow_pos (div_pos Real.goldenRatio_pos hp) k)] at hpk
    exact hpk.trans h2
  exact ⟨h1, h2, h3, h4⟩

/-- First double-Fibonacci floor series (`HasSum` form, `main.tex` lines 1356–1359): closed form
for `D_k(p) ∑_{n = 0}^∞ F_{⌊n / k⌋} F_{n + m} / p^{n + 1}` whenever `1 ≤ k`, `0 < p`, and
`φ ^ (k + 1) < p ^ k`. -/
theorem hasSum_doubleFloorDenom_mul_fib_div_mul_fib {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦
        doubleFloorDenom k p *
          ((Nat.fib (n / k) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / p ^ (n + 1)))
      (p ^ (3 * k + 1) * (Int.fib ((k : ℤ) + m) : ℝ) +
        p ^ (3 * k) * (Int.fib ((k : ℤ) + m - 1) : ℝ) -
        p ^ (2 * k + 1) * ((-1 : ℝ) ^ k * (Int.fib m : ℝ) + (Int.fib (2 * (k : ℤ) + m) : ℝ)) -
        p ^ (2 * k) * ((-1 : ℝ) ^ k * (Int.fib (m - 1) : ℝ) +
          (Int.fib (2 * (k : ℤ) + m - 1) : ℝ)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) + (Int.fib ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ k *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ) - (Int.fib ((k : ℤ) + m - 1) : ℝ)) +
        p * (Int.fib m : ℝ) + (Int.fib (m - 1) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := golden_branch_bounds hk hp hconv
  have hb1 := hasSum_fib_div_mul_golden_branch hk m hp h1 h2 Real.goldenRatio_ne_zero
    Real.goldenConj_ne_zero Real.goldenRatio_add_goldenConj Real.goldenRatio_mul_goldenConj
  have hb2 := hasSum_fib_div_mul_golden_branch hk m hp h3 h4 Real.goldenConj_ne_zero
    Real.goldenRatio_ne_zero (by rw [add_comm]; exact Real.goldenRatio_add_goldenConj)
    (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj)
  have hcomb := (hb1.sub hb2).mul_left (1 / √5)
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intFib_eq]; ring
  · simp only [Real.coe_intFib_eq]; ring

/-- First double-Fibonacci floor series (`tsum` form) under `1 ≤ k`, `0 < p`, and
`φ ^ (k + 1) < p ^ k`. -/
theorem doubleFloorDenom_mul_tsum_fib_div_mul_fib {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    doubleFloorDenom k p *
        (∑' n : ℕ, (Nat.fib (n / k) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / p ^ (n + 1)) =
      p ^ (3 * k + 1) * (Int.fib ((k : ℤ) + m) : ℝ) +
        p ^ (3 * k) * (Int.fib ((k : ℤ) + m - 1) : ℝ) -
        p ^ (2 * k + 1) * ((-1 : ℝ) ^ k * (Int.fib m : ℝ) + (Int.fib (2 * (k : ℤ) + m) : ℝ)) -
        p ^ (2 * k) * ((-1 : ℝ) ^ k * (Int.fib (m - 1) : ℝ) +
          (Int.fib (2 * (k : ℤ) + m - 1) : ℝ)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) + (Int.fib ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ k *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ) - (Int.fib ((k : ℤ) + m - 1) : ℝ)) +
        p * (Int.fib m : ℝ) + (Int.fib (m - 1) : ℝ) := by
  rw [← tsum_mul_left, (hasSum_doubleFloorDenom_mul_fib_div_mul_fib hk hp hconv m).tsum_eq]

/-- Mixed Fibonacci-floor / Lucas series (`HasSum` form, `main.tex` lines 1360–1363) whenever
`1 ≤ k`, `0 < p`, and `φ ^ (k + 1) < p ^ k`. -/
theorem hasSum_doubleFloorDenom_mul_fib_div_mul_lucas {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦
        doubleFloorDenom k p *
          ((Nat.fib (n / k) : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) / p ^ (n + 1)))
      (p ^ (3 * k + 1) * (Int.lucas ((k : ℤ) + m) : ℝ) +
        p ^ (3 * k) * (Int.lucas ((k : ℤ) + m - 1) : ℝ) -
        p ^ (2 * k + 1) * ((-1 : ℝ) ^ k * (Int.lucas m : ℝ) + (Int.lucas (2 * (k : ℤ) + m) : ℝ)) -
        p ^ (2 * k) * ((-1 : ℝ) ^ k * (Int.lucas (m - 1) : ℝ) +
          (Int.lucas (2 * (k : ℤ) + m - 1) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          ((-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m) : ℝ) - (Int.lucas ((k : ℤ) + m) : ℝ)) +
        (-1 : ℝ) ^ k * p ^ k *
          ((-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m + 1) : ℝ) + (Int.lucas ((k : ℤ) + m - 1) : ℝ)) +
        p * (Int.lucas m : ℝ) + (Int.lucas (m - 1) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := golden_branch_bounds hk hp hconv
  have hb1 := hasSum_fib_div_mul_golden_branch hk m hp h1 h2 Real.goldenRatio_ne_zero
    Real.goldenConj_ne_zero Real.goldenRatio_add_goldenConj Real.goldenRatio_mul_goldenConj
  have hb2 := hasSum_fib_div_mul_golden_branch hk m hp h3 h4 Real.goldenConj_ne_zero
    Real.goldenRatio_ne_zero (by rw [add_comm]; exact Real.goldenRatio_add_goldenConj)
    (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj)
  have hcomb := hb1.add hb2
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intLucas_eq ((n : ℤ) + m)]; ring
  · simp only [Real.coe_intLucas_eq]; ring

/-- Mixed Fibonacci-floor / Lucas series (`tsum` form) under `1 ≤ k`, `0 < p`, and
`φ ^ (k + 1) < p ^ k`. -/
theorem doubleFloorDenom_mul_tsum_fib_div_mul_lucas {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    doubleFloorDenom k p *
        (∑' n : ℕ, (Nat.fib (n / k) : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) / p ^ (n + 1)) =
      p ^ (3 * k + 1) * (Int.lucas ((k : ℤ) + m) : ℝ) +
        p ^ (3 * k) * (Int.lucas ((k : ℤ) + m - 1) : ℝ) -
        p ^ (2 * k + 1) * ((-1 : ℝ) ^ k * (Int.lucas m : ℝ) + (Int.lucas (2 * (k : ℤ) + m) : ℝ)) -
        p ^ (2 * k) * ((-1 : ℝ) ^ k * (Int.lucas (m - 1) : ℝ) +
          (Int.lucas (2 * (k : ℤ) + m - 1) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          ((-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m) : ℝ) - (Int.lucas ((k : ℤ) + m) : ℝ)) +
        (-1 : ℝ) ^ k * p ^ k *
          ((-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m + 1) : ℝ) + (Int.lucas ((k : ℤ) + m - 1) : ℝ)) +
        p * (Int.lucas m : ℝ) + (Int.lucas (m - 1) : ℝ) := by
  rw [← tsum_mul_left, (hasSum_doubleFloorDenom_mul_fib_div_mul_lucas hk hp hconv m).tsum_eq]

/-- Repaired mixed Lucas-floor / Fibonacci series (`HasSum` form, `main.tex` lines 1364–1369 with
`+ 3 (-1)^k F_m` in place of `+ 3 (-1)^k L_m` and `- (-1)^k p^{k + 1}` in place of
`+ (-1)^k p^{k + 1}`) whenever `1 ≤ k`, `0 < p`, and `φ ^ (k + 1) < p ^ k`. -/
theorem hasSum_doubleFloorDenom_mul_lucas_div_mul_fib {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦
        doubleFloorDenom k p *
          ((Nat.lucas (n / k) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / p ^ (n + 1)))
      (2 * p ^ (4 * k + 1) * (Int.fib m : ℝ) + 2 * p ^ (4 * k) * (Int.fib (m - 1) : ℝ) +
        p ^ (3 * k + 1) *
          (2 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) - 3 * (Int.fib ((k : ℤ) + m) : ℝ)) -
        p ^ (3 * k) *
          (3 * (Int.fib ((k : ℤ) + m - 1) : ℝ) +
            2 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ)) +
        p ^ (2 * k + 1) *
          ((Int.fib (2 * (k : ℤ) + m) : ℝ) + 2 * (-1 : ℝ) ^ m * (Int.fib (2 * (k : ℤ) - m) : ℝ) +
            3 * (-1 : ℝ) ^ k * (Int.fib m : ℝ)) +
        p ^ (2 * k) *
          ((Int.fib (2 * (k : ℤ) + m - 1) : ℝ) + 3 * (-1 : ℝ) ^ k * (Int.fib (m - 1) : ℝ) -
            2 * (-1 : ℝ) ^ m * (Int.fib (2 * (k : ℤ) - m + 1) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          (3 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) + (Int.fib ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ k *
          ((Int.fib ((k : ℤ) + m - 1) : ℝ) - 3 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ)) -
        p * (Int.fib m : ℝ) - (Int.fib (m - 1) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := golden_branch_bounds hk hp hconv
  have hb1 := hasSum_lucas_div_mul_golden_branch hk m hp h1 h2 Real.goldenRatio_ne_zero
    Real.goldenConj_ne_zero Real.goldenRatio_add_goldenConj Real.goldenRatio_mul_goldenConj
  have hb2 := hasSum_lucas_div_mul_golden_branch hk m hp h3 h4 Real.goldenConj_ne_zero
    Real.goldenRatio_ne_zero (by rw [add_comm]; exact Real.goldenRatio_add_goldenConj)
    (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj)
  have hcomb := (hb1.sub hb2).mul_left (1 / √5)
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intFib_eq]; ring
  · simp only [Real.coe_intFib_eq]; ring

/-- Repaired mixed Lucas-floor / Fibonacci series (`tsum` form) under `1 ≤ k`, `0 < p`, and
`φ ^ (k + 1) < p ^ k`. -/
theorem doubleFloorDenom_mul_tsum_lucas_div_mul_fib {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    doubleFloorDenom k p *
        (∑' n : ℕ, (Nat.lucas (n / k) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / p ^ (n + 1)) =
      2 * p ^ (4 * k + 1) * (Int.fib m : ℝ) + 2 * p ^ (4 * k) * (Int.fib (m - 1) : ℝ) +
        p ^ (3 * k + 1) *
          (2 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) - 3 * (Int.fib ((k : ℤ) + m) : ℝ)) -
        p ^ (3 * k) *
          (3 * (Int.fib ((k : ℤ) + m - 1) : ℝ) +
            2 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ)) +
        p ^ (2 * k + 1) *
          ((Int.fib (2 * (k : ℤ) + m) : ℝ) + 2 * (-1 : ℝ) ^ m * (Int.fib (2 * (k : ℤ) - m) : ℝ) +
            3 * (-1 : ℝ) ^ k * (Int.fib m : ℝ)) +
        p ^ (2 * k) *
          ((Int.fib (2 * (k : ℤ) + m - 1) : ℝ) + 3 * (-1 : ℝ) ^ k * (Int.fib (m - 1) : ℝ) -
            2 * (-1 : ℝ) ^ m * (Int.fib (2 * (k : ℤ) - m + 1) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          (3 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) + (Int.fib ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ k *
          ((Int.fib ((k : ℤ) + m - 1) : ℝ) - 3 * (-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ)) -
        p * (Int.fib m : ℝ) - (Int.fib (m - 1) : ℝ) := by
  rw [← tsum_mul_left, (hasSum_doubleFloorDenom_mul_lucas_div_mul_fib hk hp hconv m).tsum_eq]

/-- Double-Lucas floor series (`HasSum` form, `main.tex` lines 1370–1375) whenever `1 ≤ k`, `0 < p`,
and `φ ^ (k + 1) < p ^ k`. -/
theorem hasSum_doubleFloorDenom_mul_lucas_div_mul_lucas {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦
        doubleFloorDenom k p *
          ((Nat.lucas (n / k) : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) / p ^ (n + 1)))
      (2 * p ^ (4 * k + 1) * (Int.lucas m : ℝ) + 2 * p ^ (4 * k) * (Int.lucas (m - 1) : ℝ) -
        p ^ (3 * k + 1) *
          (3 * (Int.lucas ((k : ℤ) + m) : ℝ) + 2 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m) : ℝ)) -
        p ^ (3 * k) *
          (3 * (Int.lucas ((k : ℤ) + m - 1) : ℝ) -
            2 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m + 1) : ℝ)) +
        p ^ (2 * k + 1) *
          ((Int.lucas (2 * (k : ℤ) + m) : ℝ) -
            2 * (-1 : ℝ) ^ m * (Int.lucas (2 * (k : ℤ) - m) : ℝ) +
            3 * (-1 : ℝ) ^ k * (Int.lucas m : ℝ)) +
        p ^ (2 * k) *
          ((Int.lucas (2 * (k : ℤ) + m - 1) : ℝ) + 3 * (-1 : ℝ) ^ k * (Int.lucas (m - 1) : ℝ) +
            2 * (-1 : ℝ) ^ m * (Int.lucas (2 * (k : ℤ) - m + 1) : ℝ)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          (3 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m) : ℝ) - (Int.lucas ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ k *
          (3 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m + 1) : ℝ) +
            (Int.lucas ((k : ℤ) + m - 1) : ℝ)) -
        p * (Int.lucas m : ℝ) - (Int.lucas (m - 1) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := golden_branch_bounds hk hp hconv
  have hb1 := hasSum_lucas_div_mul_golden_branch hk m hp h1 h2 Real.goldenRatio_ne_zero
    Real.goldenConj_ne_zero Real.goldenRatio_add_goldenConj Real.goldenRatio_mul_goldenConj
  have hb2 := hasSum_lucas_div_mul_golden_branch hk m hp h3 h4 Real.goldenConj_ne_zero
    Real.goldenRatio_ne_zero (by rw [add_comm]; exact Real.goldenRatio_add_goldenConj)
    (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj)
  have hcomb := hb1.add hb2
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intLucas_eq ((n : ℤ) + m)]; ring
  · simp only [Real.coe_intLucas_eq]; ring

/-- Double-Lucas floor series (`tsum` form) under `1 ≤ k`, `0 < p`, and `φ ^ (k + 1) < p ^ k`. -/
theorem doubleFloorDenom_mul_tsum_lucas_div_mul_lucas {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p)
    (hconv : φ ^ (k + 1) < p ^ k) (m : ℤ) :
    doubleFloorDenom k p *
        (∑' n : ℕ, (Nat.lucas (n / k) : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) / p ^ (n + 1)) =
      2 * p ^ (4 * k + 1) * (Int.lucas m : ℝ) + 2 * p ^ (4 * k) * (Int.lucas (m - 1) : ℝ) -
        p ^ (3 * k + 1) *
          (3 * (Int.lucas ((k : ℤ) + m) : ℝ) + 2 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m) : ℝ)) -
        p ^ (3 * k) *
          (3 * (Int.lucas ((k : ℤ) + m - 1) : ℝ) -
            2 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m + 1) : ℝ)) +
        p ^ (2 * k + 1) *
          ((Int.lucas (2 * (k : ℤ) + m) : ℝ) -
            2 * (-1 : ℝ) ^ m * (Int.lucas (2 * (k : ℤ) - m) : ℝ) +
            3 * (-1 : ℝ) ^ k * (Int.lucas m : ℝ)) +
        p ^ (2 * k) *
          ((Int.lucas (2 * (k : ℤ) + m - 1) : ℝ) + 3 * (-1 : ℝ) ^ k * (Int.lucas (m - 1) : ℝ) +
            2 * (-1 : ℝ) ^ m * (Int.lucas (2 * (k : ℤ) - m + 1) : ℝ)) +
        (-1 : ℝ) ^ k * p ^ (k + 1) *
          (3 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m) : ℝ) - (Int.lucas ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * p ^ k *
          (3 * (-1 : ℝ) ^ m * (Int.lucas ((k : ℤ) - m + 1) : ℝ) +
            (Int.lucas ((k : ℤ) + m - 1) : ℝ)) -
        p * (Int.lucas m : ℝ) - (Int.lucas (m - 1) : ℝ) := by
  rw [← tsum_mul_left, (hasSum_doubleFloorDenom_mul_lucas_div_mul_lucas hk hp hconv m).tsum_eq]

/-! ### Integer corollaries (`3 ≤ p` for all `1 ≤ k`, and `2 ≤ p` for all `3 ≤ k`) -/

/-- Double-Fibonacci floor series for integers `1 ≤ k`, `3 ≤ p`, and `m ∈ ℤ`. -/
theorem doubleFloorDenom_mul_tsum_fib_div_mul_fib_of_three_le_p {k : ℕ} (hk : 1 ≤ k) {p : ℤ}
    (hp : 3 ≤ p) (m : ℤ) :
    doubleFloorDenom k (p : ℝ) *
        (∑' n : ℕ, (Nat.fib (n / k) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / (p : ℝ) ^ (n + 1)) =
      (p : ℝ) ^ (3 * k + 1) * (Int.fib ((k : ℤ) + m) : ℝ) +
        (p : ℝ) ^ (3 * k) * (Int.fib ((k : ℤ) + m - 1) : ℝ) -
        (p : ℝ) ^ (2 * k + 1) *
          ((-1 : ℝ) ^ k * (Int.fib m : ℝ) + (Int.fib (2 * (k : ℤ) + m) : ℝ)) -
        (p : ℝ) ^ (2 * k) * ((-1 : ℝ) ^ k * (Int.fib (m - 1) : ℝ) +
          (Int.fib (2 * (k : ℤ) + m - 1) : ℝ)) +
        (-1 : ℝ) ^ k * (p : ℝ) ^ (k + 1) *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) + (Int.fib ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * (p : ℝ) ^ k *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ) - (Int.fib ((k : ℤ) + m - 1) : ℝ)) +
        (p : ℝ) * (Int.fib m : ℝ) + (Int.fib (m - 1) : ℝ) :=
  doubleFloorDenom_mul_tsum_fib_div_mul_fib hk (by exact_mod_cast (by omega : 0 < p))
    (goldenRatio_pow_succ_lt_pow_of_three_le hk hp) m

/-- Double-Fibonacci floor series for integers `3 ≤ k`, `2 ≤ p`, and `m ∈ ℤ`. -/
theorem doubleFloorDenom_mul_tsum_fib_div_mul_fib_of_three_le_k {k : ℕ} (hk : 3 ≤ k) {p : ℤ}
    (hp : 2 ≤ p) (m : ℤ) :
    doubleFloorDenom k (p : ℝ) *
        (∑' n : ℕ, (Nat.fib (n / k) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / (p : ℝ) ^ (n + 1)) =
      (p : ℝ) ^ (3 * k + 1) * (Int.fib ((k : ℤ) + m) : ℝ) +
        (p : ℝ) ^ (3 * k) * (Int.fib ((k : ℤ) + m - 1) : ℝ) -
        (p : ℝ) ^ (2 * k + 1) *
          ((-1 : ℝ) ^ k * (Int.fib m : ℝ) + (Int.fib (2 * (k : ℤ) + m) : ℝ)) -
        (p : ℝ) ^ (2 * k) * ((-1 : ℝ) ^ k * (Int.fib (m - 1) : ℝ) +
          (Int.fib (2 * (k : ℤ) + m - 1) : ℝ)) +
        (-1 : ℝ) ^ k * (p : ℝ) ^ (k + 1) *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m) : ℝ) + (Int.fib ((k : ℤ) + m) : ℝ)) -
        (-1 : ℝ) ^ k * (p : ℝ) ^ k *
          ((-1 : ℝ) ^ m * (Int.fib ((k : ℤ) - m + 1) : ℝ) - (Int.fib ((k : ℤ) + m - 1) : ℝ)) +
        (p : ℝ) * (Int.fib m : ℝ) + (Int.fib (m - 1) : ℝ) :=
  doubleFloorDenom_mul_tsum_fib_div_mul_fib (by omega) (by exact_mod_cast (by omega : 0 < p))
    (goldenRatio_pow_succ_lt_pow_of_three_le_k hk hp) m

/-! ### Divergence at `(k, p) = (1, 2)`, `(2, 2)` and Identity 3 counterexample -/

private theorem goldenRatio_pow_le_fib_add_two (n : ℕ) : φ ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pow_one, show Nat.fib (1 + 2) = 2 by decide]
    exact_mod_cast Real.goldenRatio_lt_two.le
  | more n ih0 ih1 =>
    have hrec : (Nat.fib (n + 2 + 2) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 1 + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    have hpow : φ ^ (n + 2) = φ ^ n + φ ^ (n + 1) := by
      calc φ ^ (n + 2) = φ ^ n * φ ^ 2 := by ring
        _ = φ ^ n * (φ + 1) := by rw [Real.goldenRatio_sq]
        _ = φ ^ n + φ ^ (n + 1) := by ring
    rw [hpow, hrec]
    exact add_le_add ih0 ih1

/-- Divergence counterexample at `k = 1`, `p = 2`, `m = 2`: `φ ^ 2 > 2`, so the double-Fibonacci
series `∑_{n = 0}^∞ F_{⌊n / 1⌋} F_{n + 2} / 2^{n + 1}` fails to be summable. -/
theorem not_summable_fib_div_one_mul_fib_div_two_pow :
    ¬ Summable (fun n : ℕ ↦
        (Nat.fib (n / 1) : ℝ) * (Int.fib ((n : ℤ) + 2) : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  intro hsumm
  have hshift := hsumm.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 2)
  have hφ2_gt2 : (2 : ℝ) < φ ^ 2 := by linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hlow : ∀ q : ℕ, (1 / 4 : ℝ) ≤
      (Nat.fib ((q + 2) / 1) : ℝ) * (Int.fib (((q + 2 : ℕ) : ℤ) + 2) : ℝ) /
        (2 : ℝ) ^ ((q + 2) + 1) := fun q ↦ by
    rw [Nat.div_one, show ((q + 2 : ℕ) : ℤ) + 2 = ((q + 4 : ℕ) : ℤ) by omega, Int.fib_natCast,
      Int.cast_natCast]
    have hf1 := goldenRatio_pow_le_fib_add_two q
    have hf2 := goldenRatio_pow_le_fib_add_two (q + 2)
    have hprod : φ ^ (2 * q + 2) ≤ (Nat.fib (q + 2) : ℝ) * (Nat.fib (q + 4) : ℝ) := by
      calc φ ^ (2 * q + 2) = φ ^ q * φ ^ (q + 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ (Nat.fib (q + 2) : ℝ) * (Nat.fib (q + 4) : ℝ) :=
            mul_le_mul hf1 hf2 (pow_nonneg Real.goldenRatio_pos.le _) (Nat.cast_nonneg _)
    have hq_ge : (2 : ℝ) ^ (q + 1) ≤ φ ^ (2 * q + 2) := by
      rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul φ 2 (q + 1)]
      exact pow_le_pow_left₀ (by norm_num) hφ2_gt2.le (q + 1)
    have hden : (2 : ℝ) ^ ((q + 2) + 1) = 4 * (2 : ℝ) ^ (q + 1) := by
      rw [show (q + 2) + 1 = (q + 1) + 2 by omega, pow_add]; ring
    rw [hden, le_div_iff₀ (by positivity)]
    linarith
  have hle0 := ge_of_tendsto' hshift hlow
  linarith

/-- Divergence counterexample at `k = 2`, `p = 2`, `m = 4`: `φ ^ 3 = 2 + √5 > 4`, so the
double-Fibonacci series `∑_{n = 0}^∞ F_{⌊n / 2⌋} F_{n + 4} / 2^{n + 1}` fails to be summable. -/
theorem not_summable_fib_div_two_mul_fib_div_two_pow :
    ¬ Summable (fun n : ℕ ↦
        (Nat.fib (n / 2) : ℝ) * (Int.fib ((n : ℤ) + 4) : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  intro hsumm
  have hsub_tend : Filter.Tendsto (fun q : ℕ ↦ 2 * (q + 2)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun q hq ↦ by omega⟩
  have hshift := hsumm.tendsto_atTop_zero.comp hsub_tend
  have hφ3_gt4 : (4 : ℝ) < φ ^ 3 := by
    have h5 : (2 : ℝ) < √5 := by
      have hsq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hp : (0 : ℝ) < √5 := by positivity
      nlinarith
    have hφ_gt : (3 / 2 : ℝ) < φ := by rw [Real.goldenRatio]; linarith
    have hφ3 : φ ^ 3 = 2 * φ + 1 := by
      calc φ ^ 3 = φ * φ ^ 2 := by ring
        _ = φ * (φ + 1) := by rw [Real.goldenRatio_sq]
        _ = φ ^ 2 + φ := by ring
        _ = 2 * φ + 1 := by rw [Real.goldenRatio_sq]; ring
    linarith
  have hlow : ∀ q : ℕ, (1 / 2 : ℝ) ≤
      (Nat.fib ((2 * (q + 2)) / 2) : ℝ) * (Int.fib (((2 * (q + 2) : ℕ) : ℤ) + 4) : ℝ) /
        (2 : ℝ) ^ (2 * (q + 2) + 1) := fun q ↦ by
    rw [Nat.mul_div_right _ (by omega : 0 < 2),
      show ((2 * (q + 2) : ℕ) : ℤ) + 4 = ((2 * q + 6 + 2 : ℕ) : ℤ) by omega, Int.fib_natCast,
      Int.cast_natCast]
    have hf1 := goldenRatio_pow_le_fib_add_two q
    have hf2 := goldenRatio_pow_le_fib_add_two (2 * q + 6)
    have hprod : φ ^ (3 * (q + 2)) ≤ (Nat.fib (q + 2) : ℝ) * (Nat.fib (2 * q + 6 + 2) : ℝ) := by
      calc φ ^ (3 * (q + 2)) = φ ^ q * φ ^ (2 * q + 6) := by rw [← pow_add]; congr 1; omega
        _ ≤ (Nat.fib (q + 2) : ℝ) * (Nat.fib (2 * q + 6 + 2) : ℝ) :=
            mul_le_mul hf1 hf2 (pow_nonneg Real.goldenRatio_pos.le _) (Nat.cast_nonneg _)
    have hq_ge : (4 : ℝ) ^ (q + 2) ≤ φ ^ (3 * (q + 2)) := by
      rw [pow_mul φ 3 (q + 2)]
      exact pow_le_pow_left₀ (by norm_num) hφ3_gt4.le (q + 2)
    have hden : (2 : ℝ) ^ (2 * (q + 2) + 1) = 2 * (4 : ℝ) ^ (q + 2) := by
      rw [pow_succ', pow_mul (2 : ℝ) 2 (q + 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [hden, le_div_iff₀ (by positivity)]
    linarith
  have hle0 := ge_of_tendsto' hshift hlow
  linarith

/-- Convergent counterexample at `k = 1`, `p = 3`, `m = 0` (`φ ^ 2 < 3`) for the literal printed
third identity (`main.tex` lines 1364–1369): the true left-hand side equals `80`, whereas the
literal printed right-hand side (with `+ 3 (-1)^k L_m` and `+ (-1)^k p^{k + 1}`) equals `-154`. -/
theorem doubleFloorDenom_mul_tsum_lucas_div_mul_fib_printed_counterexample :
    doubleFloorDenom 1 (3 : ℝ) *
        (∑' n : ℕ,
          (Nat.lucas (n / 1) : ℝ) * (Int.fib ((n : ℤ) + 0) : ℝ) / (3 : ℝ) ^ (n + 1)) ≠
      2 * (3 : ℝ) ^ (4 * 1 + 1) * (Int.fib 0 : ℝ) +
        2 * (3 : ℝ) ^ (4 * 1) * (Int.fib (0 - 1) : ℝ) +
        (3 : ℝ) ^ (3 * 1 + 1) *
          (2 * (-1 : ℝ) ^ (0 : ℤ) * (Int.fib ((1 : ℤ) - 0) : ℝ) -
            3 * (Int.fib ((1 : ℤ) + 0) : ℝ)) -
        (3 : ℝ) ^ (3 * 1) *
          (3 * (Int.fib ((1 : ℤ) + 0 - 1) : ℝ) +
            2 * (-1 : ℝ) ^ (0 : ℤ) * (Int.fib ((1 : ℤ) - 0 + 1) : ℝ)) +
        (3 : ℝ) ^ (2 * 1 + 1) *
          ((Int.fib (2 * (1 : ℤ) + 0) : ℝ) +
            2 * (-1 : ℝ) ^ (0 : ℤ) * (Int.fib (2 * (1 : ℤ) - 0) : ℝ) +
            3 * (-1 : ℝ) ^ (1 : ℕ) * (Int.lucas 0 : ℝ)) +
        (3 : ℝ) ^ (2 * 1) *
          ((Int.fib (2 * (1 : ℤ) + 0 - 1) : ℝ) +
            3 * (-1 : ℝ) ^ (1 : ℕ) * (Int.fib (0 - 1) : ℝ) -
            2 * (-1 : ℝ) ^ (0 : ℤ) * (Int.fib (2 * (1 : ℤ) - 0 + 1) : ℝ)) +
        (-1 : ℝ) ^ (1 : ℕ) * (3 : ℝ) ^ (1 + 1) *
          (3 * (-1 : ℝ) ^ (0 : ℤ) * (Int.fib ((1 : ℤ) - 0) : ℝ) +
            (Int.fib ((1 : ℤ) + 0) : ℝ)) -
        (-1 : ℝ) ^ (1 : ℕ) * (3 : ℝ) ^ (1 : ℕ) *
          ((Int.fib ((1 : ℤ) + 0 - 1) : ℝ) -
            3 * (-1 : ℝ) ^ (0 : ℤ) * (Int.fib ((1 : ℤ) - 0 + 1) : ℝ)) -
        (3 : ℝ) * (Int.fib 0 : ℝ) - (Int.fib (0 - 1) : ℝ) := by
  have htrue := doubleFloorDenom_mul_tsum_lucas_div_mul_fib (k := 1) le_rfl
    (p := (3 : ℝ)) (by norm_num) (goldenRatio_pow_succ_lt_pow_of_three_le (k := 1) le_rfl
      (p := 3) (by omega)) 0
  rw [htrue]
  have hf3 : Int.fib 3 = 2 := by decide
  have hf_neg1 : Int.fib (-1) = 1 := by decide
  norm_num [Int.fib_zero, Int.fib_one, Int.fib_two, hf3, hf_neg1, Int.lucas_zero]

end Papers.arxiv_2303_15478
