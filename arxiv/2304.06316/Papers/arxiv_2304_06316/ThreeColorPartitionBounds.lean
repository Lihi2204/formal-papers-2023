module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.CircleMethodDecomposition
public import Papers.arxiv_2304_06316.ColoredPartitionAsymptotics

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.OrderDeriv
import PaperLib.Combinatorics.Enumerative.WeightedPartition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Explicit $3$-Colored Partition Bounds and $k = 3$ Main Bessel Sums

This module establishes the explicit $p_3(n)$ upper and lower bounds (Lemma `\ref{lem-bound-p3}`),
the $n = 1$ counterexample to the paper's literal $(8n - 1)^{-9/8}$ exponent (`\eqref{bound-p3}`),
the GCD-reduced $k = 3$ main Bessel sums `crankThreeG1`, `crankThreeG2`, and
`crankThreeG1Coprime`, and the composite-modulus disproof `not_lem_bound_G1_composite` of literal
Lemma `\ref{lem-bound-G}` from Section 5 of `main.tex`
(`arXiv:2304.06316`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».not_lem_bound_p3_literal`
- `Papers.«arxiv-2304.06316».coloredPartitionCount_three_gt_and_lt`
- `Papers.«arxiv-2304.06316».crankThreeG1`, `Papers.«arxiv-2304.06316».crankThreeG1_def`,
  `Papers.«arxiv-2304.06316».crankThreeG1_eq_paper`
- `Papers.«arxiv-2304.06316».crankThreeG2`, `Papers.«arxiv-2304.06316».crankThreeG2_def`,
  `Papers.«arxiv-2304.06316».crankThreeG2_eq_paper`
- `Papers.«arxiv-2304.06316».crankThreeG1Coprime`,
  `Papers.«arxiv-2304.06316».crankThreeG1Coprime_def`
- `Papers.«arxiv-2304.06316».not_lem_bound_G1_composite`

## Source correspondence

- `main.tex` (`arXiv:2304.06316`):
  - `\label{lem-bound-p3}` (`\eqref{bound-p3}`, `L1331–1420`):
    `Papers.«arxiv-2304.06316».not_lem_bound_p3_literal`,
    `Papers.«arxiv-2304.06316».coloredPartitionCount_three_gt_and_lt`.
  - `\eqref{M3-formula}` (`L1218–1228`) and `\label{lem-bound-G}` (`L1230–1239`):
    `Papers.«arxiv-2304.06316».crankThreeG1`, `Papers.«arxiv-2304.06316».crankThreeG2`,
    `Papers.«arxiv-2304.06316».crankThreeG1_eq_paper`,
    `Papers.«arxiv-2304.06316».crankThreeG2_eq_paper`,
    `Papers.«arxiv-2304.06316».not_lem_bound_G1_composite`.

## Formalization notes

- In `main.tex` (`\eqref{bound-p3}`, `L1334`, `L1353`), the prefactor exponent for $p_3(n)$ is
  printed as $(8n - 1)^{-9/8}$; the true exponent is $(8n - 1)^{-3/2}$, and the literal $9/8$
  lower bound fails at $n = 1$ (`not_lem_bound_p3_literal`, since $p_3(1) = 3 < 3.88$).
- In `main.tex` (`\eqref{M3-formula}`, `L1220`, and Lemma `\ref{lem-bound-G}`, `L1233`),
  composite odd moduli $c$ require GCD reduction $\beta_1 = \beta / \gcd(\beta, c)$,
  $c_1 = c / \gcd(\beta, c)$ (`crankThreeG1`, `crankThreeG2`), and the literal `|G_1|` bound
  fails at `c = 9, a = 1, n = 75` (`not_lem_bound_G1_composite`).
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset
open scoped BigOperators Nat Real Topology

/-! ### 1. Exact $k = 3$ Rademacher Expansion, Erratum Disproof, and Repaired Bounds -/

private lemma coloredPartitionCount_three_one : coloredPartitionCount 3 1 = 3 := by
  rw [coloredPartitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_one]

private lemma muThree_pos {n : ℕ} (hn : 1 ≤ n) : 0 < muThree n := by
  rw [muThree_def]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hrad : 0 < 2 * (n : ℝ) - 1 / 4 := by linarith
  positivity

private lemma muThree_one_gt : 4.15 < muThree 1 := by
  rw [muThree_def]
  have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
  have hsq : 2.645 < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [show (2 * ((1 : ℕ) : ℝ) - 1 / 4) = 7 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]
  nlinarith

/-- Erratum disproof for `\eqref{bound-p3}` (`main.tex:1334`): the literal $(8n - 1)^{-9/8}$
lower bound already fails at $n = 1$, where $p_3(1) = 3 < 3.88 < \mathrm{LHS}$. -/
theorem not_lem_bound_p3_literal :
    ¬ ((2 : ℝ) / (8 * (1 : ℝ) - 1) ^ (9 / 8 : ℝ) * (1 - 3 / muThree 1) *
        Real.exp (muThree 1) < (coloredPartitionCount 3 1 : ℝ)) := by
  rw [coloredPartitionCount_three_one]
  have hμ := muThree_one_gt
  have hfac : (23 : ℝ) / 83 < 1 - 3 / muThree 1 := by
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) (by norm_num) hμ]
  have he415 : 63 < Real.exp 4.15 := by
    have he1 : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : 54.5 < Real.exp 4 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      linarith [pow_lt_pow_left₀ he1 (by norm_num) (by decide : 4 ≠ 0)]
    have he15 : 1.16 < Real.exp 0.15 := by
      have hs := Real.sum_le_exp_of_nonneg (x := (0.15 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hs
      linarith
    rw [show Real.exp 4.15 = Real.exp 4 * Real.exp 0.15 by rw [← Real.exp_add]; congr 1; norm_num]
    nlinarith
  have hexp : 63 < Real.exp (muThree 1) := he415.trans (Real.exp_lt_exp.mpr hμ)
  have hden : (8 * (1 : ℝ) - 1) ^ (9 / 8 : ℝ) < 9 := by
    rw [show 8 * (1 : ℝ) - 1 = 7 by norm_num]
    have h7 := Real.rpow_lt_rpow (by positivity) (by norm_num : (7 : ℝ) ^ (9 : ℕ) < (9 : ℝ) ^ 8)
      (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← Real.rpow_natCast 7 9, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 9 8, ← Real.rpow_mul (by norm_num)] at h7
    norm_num at h7 ⊢; exact h7
  have htwo : (2 : ℝ) / 9 < (2 : ℝ) / (8 * (1 : ℝ) - 1) ^ (9 / 8 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hden
  have hprod : (2 : ℝ) / 9 * ((23 : ℝ) / 83) * 63 <
      (2 : ℝ) / (8 * (1 : ℝ) - 1) ^ (9 / 8 : ℝ) * (1 - 3 / muThree 1) * Real.exp (muThree 1) := by
    gcongr
  norm_num at hprod ⊢; linarith

private noncomputable def besselFiveHalvesFactor (x : ℝ) : ℝ :=
  -(6 / x) * Real.cosh x + (2 + 6 / x ^ 2) * Real.sinh x

private lemma factorial_two_mul_add_three (m : ℕ) :
    ((2 * m + 3).factorial : ℝ) =
      (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
  exact_mod_cast (show (2 * m + 3).factorial = (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial
    by rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; ring)

private lemma besselFiveHalvesFactor_taylor {x : ℝ} (hx : 0 < x) :
    HasSum
      (fun m : ℕ ↦
        8 * (m : ℝ) * ((m : ℝ) + 1) / ((2 * m + 3).factorial : ℝ) * x ^ (2 * m + 1))
      (besselFiveHalvesFactor x) := by
  have hx0 : x ≠ 0 := hx.ne'
  have h2s : HasSum (fun m : ℕ ↦ 6 / x ^ 2 *
      (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)))
      (6 / x ^ 2 * Real.sinh x - 6 / x ^ 2 * (x ^ 1 / ((1 : ℕ).factorial : ℝ))) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr ((Real.hasSum_sinh x).mul_left (6 / x ^ 2))
  have h3s : HasSum (fun m : ℕ ↦ (-(6 / x)) *
      (x ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)))
      (-(6 / x) * Real.cosh x - (-(6 / x)) * (x ^ 0 / ((0 : ℕ).factorial : ℝ))) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr ((Real.hasSum_cosh x).mul_left (-(6 / x)))
  have hsum := (((Real.hasSum_sinh x).mul_left 2).add h2s).add h3s
  have hrhs : 2 * Real.sinh x +
      (6 / x ^ 2 * Real.sinh x - 6 / x ^ 2 * (x ^ 1 / ((1 : ℕ).factorial : ℝ))) +
      (-(6 / x) * Real.cosh x - (-(6 / x)) * (x ^ 0 / ((0 : ℕ).factorial : ℝ))) =
      besselFiveHalvesFactor x := by
    rw [besselFiveHalvesFactor]
    simp only [pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one]
    field_simp [hx0]; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
      (2 * (m : ℝ) + 2) * ((2 * m + 1).factorial : ℝ) := by
    exact_mod_cast (show (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1).factorial by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ])
  have hfac3 : ((2 * (m + 1) + 1).factorial : ℝ) = ((2 * m + 3).factorial : ℝ) := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
  have hpow1 : x ^ (2 * (m + 1) + 1) = x ^ 2 * x ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
  have hpow2 : x ^ (2 * (m + 1)) = x * x ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
  have hf1 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
  have hm2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  have hm3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  rw [hfac3, hfac2, factorial_two_mul_add_three m, hpow1, hpow2]
  field_simp [hx0, hf1, hm2, hm3]; ring

private lemma hasSum_sqrt_mul_besselFiveHalvesFactor {μ : ℝ} (hμ : 0 < μ) {p : ℕ} (hp : 1 ≤ p) :
    HasSum (fun m : ℕ ↦
      8 * ((m : ℝ) + 1) * ((m : ℝ) + 2) / ((2 * (m + 1) + 3).factorial : ℝ) *
        μ ^ (2 * (m + 1) + 1) * (p : ℝ) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)))
      (Real.sqrt (p : ℝ) * besselFiveHalvesFactor (μ / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have ht := (hasSum_nat_add_iff' 1).mpr
    ((besselFiveHalvesFactor_taylor (div_pos hμ hp_pos)).mul_left (Real.sqrt (p : ℝ)))
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, zero_mul, zero_div,
    sub_zero] at ht
  refine ht.congr_fun fun m ↦ ?_
  rw [div_pow, Real.sqrt_eq_rpow]
  have hpow : (p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) ^ (2 * (m + 1) + 1))⁻¹ =
      (p : ℝ) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) := by
    rw [← Real.rpow_natCast (p : ℝ) (2 * (m + 1) + 1), ← Real.rpow_neg hp_pos.le,
      ← Real.rpow_add hp_pos]; congr 1; push_cast; ring
  rw [← hpow]; push_cast; ring

private lemma tsum_nat_add_rpow_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (∑' k : ℕ, ((k : ℝ) + ((N : ℝ) + 1)) ^ (-(2 * (m : ℝ) + 1 / 2))) ≤
      2 / (4 * (m : ℝ) - 1) * (N : ℝ) ^ (-(2 * (m : ℝ) - 1 / 2)) := by
  let s : ℝ := 2 * (m : ℝ) - 1 / 2
  have hmR : (1 : ℝ) ≤ (m : ℝ) := mod_cast hm
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + ((N : ℝ) + 1)) ^ (-(2 * (m : ℝ) + 1 / 2))) :=
    ((summable_nat_add_iff (N + 1)).mpr ((Real.summable_nat_rpow
      (p := -(2 * (m : ℝ) + 1 / 2))).mpr (by linarith))).congr fun k ↦ by
        congr 1; push_cast; ring
  have hstep : ∀ k : ℕ, ((k : ℝ) + ((N : ℝ) + 1)) ^ (-(2 * (m : ℝ) + 1 / 2)) ≤
      (((k : ℝ) + (N : ℝ)) ^ (-s) - ((k : ℝ) + ((N : ℝ) + 1)) ^ (-s)) / s := fun k ↦ by
    let a : ℝ := (k : ℝ) + (N : ℝ); let b : ℝ := (k : ℝ) + ((N : ℝ) + 1)
    have ha_pos : 0 < a := by have : (1 : ℝ) ≤ (N : ℝ) := mod_cast hN; dsimp [a]; positivity
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ -(t ^ (-s)) / s)
      (fun t : ℝ ↦ t ^ (-s - 1)) (by dsimp [a, b]; linarith : a < b)
      (fun t ht ↦ ((Real.hasDerivAt_rpow_const (p := -s)
        (Or.inl (ha_pos.trans_le ht.1).ne')).neg.div_const s).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((Real.hasDerivAt_rpow_const (p := -s)
        (Or.inl (ha_pos.trans ht.1).ne')).neg.div_const s).congr_deriv (by
          field_simp [hs_pos.ne']))
    have hval : (-(b ^ (-s)) / s - -(a ^ (-s)) / s) / (b - a) = (a ^ (-s) - b ^ (-s)) / s := by
      rw [show b - a = 1 by dsimp [a, b]; ring, div_one]; ring
    have hexp : -(2 * (m : ℝ) + 1 / 2) = -s - 1 := by dsimp [s]; ring
    rw [show ((k : ℝ) + ((N : ℝ) + 1)) ^ (-(2 * (m : ℝ) + 1 / 2)) = b ^ (-s - 1) by
      rw [hexp], ← hval, ← hslope]
    exact Real.rpow_le_rpow_of_nonpos (ha_pos.trans hξ.1) hξ.2.le (by dsimp [s]; linarith)
  refine hsum.tsum_le_of_sum_range_le fun P ↦ ?_
  have htele := Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + (N : ℝ)) ^ (-s)) P
  simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at htele
  have hsum_eq : ∑ k ∈ Finset.range P,
      (((k : ℝ) + (N : ℝ)) ^ (-s) - ((k : ℝ) + ((N : ℝ) + 1)) ^ (-s)) =
      (N : ℝ) ^ (-s) - ((P : ℝ) + (N : ℝ)) ^ (-s) := by
    rw [← htele]; refine Finset.sum_congr rfl fun k _ ↦ by ring_nf
  have h4m : 4 * (m : ℝ) - 1 ≠ 0 := by linarith
  have hs_inv : s⁻¹ = 2 / (4 * (m : ℝ) - 1) := by dsimp [s]; field_simp [hs_pos.ne', h4m]; ring
  have hP_nn : 0 ≤ ((P : ℝ) + (N : ℝ)) ^ (-s) := by positivity
  calc ∑ k ∈ Finset.range P, ((k : ℝ) + ((N : ℝ) + 1)) ^ (-(2 * (m : ℝ) + 1 / 2))
      ≤ ∑ k ∈ Finset.range P, _ := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ((N : ℝ) ^ (-s) - ((P : ℝ) + (N : ℝ)) ^ (-s)) / s := by rw [← Finset.sum_div, hsum_eq]
    _ ≤ (N : ℝ) ^ (-s) / s := div_le_div_of_nonneg_right (by linarith) hs_pos.le
    _ = 2 / (4 * (m : ℝ) - 1) * (N : ℝ) ^ (-(2 * (m : ℝ) - 1 / 2)) := by
        rw [div_eq_mul_inv, hs_inv, mul_comm]

private lemma summable_nat_add_rpow_half (M m : ℕ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + (M : ℝ)) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2))) := by
  have h0 := (Real.summable_nat_rpow (p := -(2 * ((m : ℝ) + 1) + 1 / 2))).mpr
    (by linarith [m.cast_nonneg (α := ℝ)])
  exact ((summable_nat_add_iff M).mpr h0).congr fun k ↦ by congr 1; push_cast; ring

private lemma tsum_tail_besselFiveHalves_le {μ x c : ℝ} (hμ : 0 < μ) (hc_nn : 0 ≤ c) (hx_nn : 0 ≤ x)
    (hbound : ∀ m : ℕ,
      8 * ((m : ℝ) + 1) * ((m : ℝ) + 2) / ((2 * (m + 1) + 3).factorial : ℝ) *
        μ ^ (2 * (m + 1) + 1) *
        ∑' k : ℕ, ((k : ℝ) + 2) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) ≤
      c * (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ))) :
    Summable (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) ∧
      (∑' k : ℕ, Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) ≤
        c * Real.sinh x := by
  let a : ℕ → ℕ → ℝ := fun k m ↦
    8 * ((m : ℝ) + 1) * ((m : ℝ) + 2) / ((2 * (m + 1) + 3).factorial : ℝ) *
      μ ^ (2 * (m + 1) + 1) * ((k : ℝ) + 2) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2))
  have ha_nn : ∀ k m, 0 ≤ a k m := fun k m ↦ by dsimp [a]; positivity
  have hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ a k m)
      (Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) := fun k ↦ by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      hasSum_sqrt_mul_besselFiveHalvesFactor hμ (p := k + 2) (by omega)
  have hcol_sum_k : ∀ m : ℕ, Summable (fun k : ℕ ↦ a k m) := fun m ↦ by
    simpa only [a, Nat.cast_ofNat, ← mul_assoc] using (summable_nat_add_rpow_half 2 m).mul_left _
  have hcol_le : ∀ m : ℕ,
      (∑' k : ℕ, a k m) ≤ c * (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) :=
    fun m ↦ by
      rw [show (fun k : ℕ ↦ a k m) = fun k : ℕ ↦ (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2) /
          ((2 * (m + 1) + 3).factorial : ℝ) * μ ^ (2 * (m + 1) + 1)) *
          ((k : ℝ) + 2) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) from rfl, tsum_mul_left]
      exact hbound m
  have hsinh_sh : Summable (fun m : ℕ ↦
      c * (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ))) :=
    ((summable_nat_add_iff 1).mpr (Real.hasSum_sinh x).summable).mul_left c
  have hcol_sum : Summable (fun m : ℕ ↦ ∑' k : ℕ, a k m) :=
    hsinh_sh.of_nonneg_of_le (fun m ↦ tsum_nonneg fun k ↦ ha_nn k m) hcol_le
  have ha_uncurry : Summable (Function.uncurry a) :=
    ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ a p.2 p.1)
      fun p ↦ ha_nn p.2 p.1).mpr ⟨hcol_sum_k, hcol_sum⟩).prod_symm
  have hrow_sum : Summable (fun k : ℕ ↦ ∑' m : ℕ, a k m) :=
    ((summable_prod_of_nonneg (f := Function.uncurry a) fun p ↦ ha_nn p.1 p.2).mp ha_uncurry).2
  have hrow_eq : (fun k : ℕ ↦
        Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) =
      fun k : ℕ ↦ ∑' m : ℕ, a k m := funext fun k ↦ (hrow k).tsum_eq.symm
  refine ⟨hrow_eq ▸ hrow_sum, ?_⟩
  rw [hrow_eq, ← Summable.tsum_comm ha_uncurry]
  have hsinh_le : (∑' m : ℕ, c * (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ))) ≤
      c * Real.sinh x := by
    rw [tsum_mul_left, ← (Real.hasSum_sinh x).tsum_eq,
      (Real.hasSum_sinh x).summable.tsum_eq_zero_add]
    have hx0 : 0 ≤ x ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ) := by positivity
    nlinarith
  exact (Summable.tsum_le_tsum hcol_le hcol_sum hsinh_sh).trans hsinh_le

private lemma tsum_sqrt_mul_besselFiveHalvesFactor_shift_one {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) ∧
      (∑' k : ℕ, Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) ≤
        4 / 7 * Real.sinh μ := by
  refine tsum_tail_besselFiveHalves_le hμ (by norm_num) hμ.le fun m ↦ ?_
  have htail := tsum_nat_add_rpow_le (N := 1) (m := m + 1) (by omega) (by omega)
  simp only [Nat.cast_one, Real.one_rpow, Nat.cast_add] at htail; norm_num at htail
  have hmR : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
  have h4m1 : 4 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
  have hm2 : 2 * ((m : ℝ) + 1) + 2 ≠ 0 := by positivity
  have hm3 : 2 * ((m : ℝ) + 1) + 3 ≠ 0 := by positivity
  have hf1 : ((2 * (m + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
  have hquad : 14 * ((m : ℝ) + 1) ≤ (2 * ((m : ℝ) + 1) + 3) * (4 * ((m : ℝ) + 1) - 1) := by
    nlinarith
  have hcoeff : 8 * ((m : ℝ) + 1) / ((2 * ((m : ℝ) + 1) + 3) * (4 * ((m : ℝ) + 1) - 1)) ≤
      4 / 7 := by rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; linarith
  have hfac : ((2 * (m + 1) + 3).factorial : ℝ) =
      (2 * ((m : ℝ) + 1) + 3) * (2 * ((m : ℝ) + 1) + 2) * ((2 * (m + 1) + 1).factorial : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using factorial_two_mul_add_three (m + 1)
  calc _ ≤ (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2) / ((2 * (m + 1) + 3).factorial : ℝ) *
          μ ^ (2 * (m + 1) + 1)) * (2 / (4 * ((m : ℝ) + 1) - 1)) :=
        mul_le_mul_of_nonneg_left (by simpa [add_assoc] using htail) (by positivity)
    _ = (8 * ((m : ℝ) + 1) / ((2 * ((m : ℝ) + 1) + 3) * (4 * ((m : ℝ) + 1) - 1))) *
          (μ ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) := by
        rw [hfac]; field_simp [hm2, hm3, h4m1, hf1]; ring
    _ ≤ 4 / 7 * (μ ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) := by gcongr

private lemma tsum_sqrt_mul_besselFiveHalvesFactor_two_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' k : ℕ, Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) ≤
      2 * Real.sqrt 2 * Real.sinh (μ / 2) := by
  refine (tsum_tail_besselFiveHalves_le hμ (by positivity) (by positivity) fun m ↦ ?_).2
  have hsplit : (∑' k : ℕ, ((k : ℝ) + 2) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2))) =
      (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) +
        ∑' k : ℕ, ((k : ℝ) + 3) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) := by
    have h0 := (summable_nat_add_rpow_half 2 m).tsum_eq_zero_add
    simp only [Nat.cast_ofNat, Nat.cast_zero, zero_add] at h0
    rw [h0]; exact congrArg (_ + ·) (tsum_congr fun k ↦ by congr 1; push_cast; ring)
  rw [hsplit]
  have htail := tsum_nat_add_rpow_le (N := 2) (m := m + 1) (by omega) (by omega)
  simp only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at htail
  have hpow2_eq : (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1) + 1)) = ((2 : ℝ) ^ (2 * (m + 1) + 1))⁻¹ := by
    rw [Real.rpow_neg zero_le_two, ← Real.rpow_natCast 2 (2 * (m + 1) + 1)]
    congr 2; push_cast; ring
  have h2_a : (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) =
      Real.sqrt 2 * ((2 : ℝ) ^ (2 * (m + 1) + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← hpow2_eq, ← Real.rpow_add two_pos]; congr 1; ring
  have h2_b : (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1) - 1 / 2)) =
      2 * Real.sqrt 2 * ((2 : ℝ) ^ (2 * (m + 1) + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← hpow2_eq,
      show (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) by
        conv_lhs => arg 1; rw [← Real.rpow_one 2]
        rw [← Real.rpow_add two_pos]; norm_num,
      ← Real.rpow_add two_pos]; congr 1; ring
  have hmR : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
  have h4m1 : 4 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
  have hm2 : 2 * ((m : ℝ) + 1) + 2 ≠ 0 := by positivity
  have hm3 : 2 * ((m : ℝ) + 1) + 3 ≠ 0 := by positivity
  have hf1 : ((2 * (m + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2p : (2 : ℝ) ^ (2 * (m + 1) + 1) ≠ 0 := by positivity
  have hsum2 : (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) +
        ∑' k : ℕ, ((k : ℝ) + 3) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) ≤
      Real.sqrt 2 * (4 * ((m : ℝ) + 1) + 3) / (4 * ((m : ℝ) + 1) - 1) *
        ((2 : ℝ) ^ (2 * (m + 1) + 1))⁻¹ := by
    calc _ ≤ (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1) + 1 / 2)) +
          2 / (4 * ((m : ℝ) + 1) - 1) * (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1) - 1 / 2)) := by
          gcongr; exact le_trans (le_of_eq (tsum_congr fun k ↦ by congr 1; ring)) htail
      _ = _ := by rw [h2_a, h2_b]; field_simp [h4m1]; ring
  have hquad : 2 * ((m : ℝ) + 1) * (4 * ((m : ℝ) + 1) + 3) ≤
      (2 * ((m : ℝ) + 1) + 3) * (4 * ((m : ℝ) + 1) - 1) := by nlinarith
  have hcoeff : 4 * ((m : ℝ) + 1) * (4 * ((m : ℝ) + 1) + 3) /
      ((2 * ((m : ℝ) + 1) + 3) * (4 * ((m : ℝ) + 1) - 1)) ≤ 2 := by
    rw [div_le_iff₀ (by nlinarith)]; linarith
  have hfac : ((2 * (m + 1) + 3).factorial : ℝ) =
      (2 * ((m : ℝ) + 1) + 3) * (2 * ((m : ℝ) + 1) + 2) * ((2 * (m + 1) + 1).factorial : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using factorial_two_mul_add_three (m + 1)
  calc _ ≤ (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2) / ((2 * (m + 1) + 3).factorial : ℝ) *
          μ ^ (2 * (m + 1) + 1)) *
          (Real.sqrt 2 * (4 * ((m : ℝ) + 1) + 3) / (4 * ((m : ℝ) + 1) - 1) *
            ((2 : ℝ) ^ (2 * (m + 1) + 1))⁻¹) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = Real.sqrt 2 * (4 * ((m : ℝ) + 1) * (4 * ((m : ℝ) + 1) + 3) /
          ((2 * ((m : ℝ) + 1) + 3) * (4 * ((m : ℝ) + 1) - 1))) *
          ((μ / 2) ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) := by
        rw [hfac, div_pow]; field_simp [hm2, hm3, h4m1, hf1, h2p]; ring
    _ ≤ Real.sqrt 2 * 2 * ((μ / 2) ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) := by
        gcongr
    _ = 2 * Real.sqrt 2 * ((μ / 2) ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) := by
        ring

private lemma coloredPartitionCount_three_eq_main_add_tail {n : ℕ} (hn : 1 ≤ n) :
    let μ := muThree n
    (coloredPartitionCount 3 n : ℝ) =
      2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
        (besselFiveHalvesFactor μ +
          ∑' k : ℕ, ((sumA (k + 2) 3 (n : ℤ) 0).re / Real.sqrt ((k : ℝ) + 2)) *
            besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) := by
  intro μ
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hμ : 0 < μ := muThree_pos hn
  have hterm : ∀ p : ℕ, 1 ≤ p →
      (2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ))) *
          ((sumA p 3 (n : ℤ) 0).re / (p : ℝ)) * Real.besselI (5 / 2) (μ / (p : ℝ)) =
        2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
          (((sumA p 3 (n : ℤ) 0).re / Real.sqrt (p : ℝ)) *
            besselFiveHalvesFactor (μ / (p : ℝ))) := fun p hp ↦ by
    have hpR : (0 : ℝ) < (p : ℝ) := by positivity
    rw [besselI_five_halves (div_pos hμ hpR)]
    have hsqrt_rad : 2 * Real.pi * (μ / (p : ℝ)) =
        Real.pi ^ 2 * Real.sqrt (8 * (n : ℝ) - 1) / (p : ℝ) := by
      dsimp only [μ]; rw [muThree_def]
      rw [show 2 * (n : ℝ) - 1 / 4 = (8 * (n : ℝ) - 1) * (1 / 2 : ℝ) ^ 2 by ring,
        Real.sqrt_mul h8n1.le, Real.sqrt_sq (by norm_num)]; ring
    have hsqrt_den : Real.sqrt (2 * Real.pi * (μ / (p : ℝ))) =
        Real.pi * (8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ) / Real.sqrt (p : ℝ) := by
      rw [hsqrt_rad, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg Real.pi),
        Real.sqrt_sq Real.pi_pos.le, Real.sqrt_eq_rpow (8 * (n : ℝ) - 1),
        Real.sqrt_eq_rpow ((8 * (n : ℝ) - 1) ^ (1 / 2 : ℝ)), ← Real.rpow_mul h8n1.le]; norm_num
    have h8_pow : (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) / (8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ) =
        ((8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub h8n1, ← Real.rpow_neg h8n1.le]; congr 1; norm_num
    have hps : Real.sqrt (p : ℝ) / (p : ℝ) = (Real.sqrt (p : ℝ))⁻¹ := by
      conv_lhs => arg 2; rw [← Real.sq_sqrt hpR.le]
      field_simp [(Real.sqrt_pos.mpr hpR).ne']
    rw [hsqrt_den, besselFiveHalvesFactor]
    calc _ = 2 * ((8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ)) / (8 * (n : ℝ) - 1) ^ (1 / 4 : ℝ)) *
            ((sumA p 3 (n : ℤ) 0).re * Real.sqrt (p : ℝ) / (p : ℝ)) *
            (-(6 / (μ / (p : ℝ))) * Real.cosh (μ / (p : ℝ)) +
              (2 + 6 / (μ / (p : ℝ)) ^ 2) * Real.sinh (μ / (p : ℝ))) := by
          field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos h8n1 _).ne',
            (Real.sqrt_pos.mpr hpR).ne', hpR.ne']
      _ = _ := by rw [h8_pow, div_eq_mul_inv (2 : ℝ), mul_div_assoc, hps, ← div_eq_mul_inv]; ring
  have hsumm_re : Summable (fun p : ℕ ↦
      if p = 0 then 0
      else (2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ))) *
        ((sumA p 3 (n : ℤ) 0).re / (p : ℝ)) * Real.besselI (5 / 2) (μ / (p : ℝ))) := by
    refine (Complex.reCLM.hasSum (hasSum_coloredPartitionCount_three hn)).summable.congr fun p ↦ ?_
    rw [Complex.reCLM_apply]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [ite_eq_right hp, ite_eq_right hp]
      have hdiv : (sumA p 3 (n : ℤ) 0 / (p : ℂ)).re = (sumA p 3 (n : ℤ) 0).re / (p : ℝ) := by
        rw [div_eq_mul_inv, show ((p : ℂ)⁻¹) = (((p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
      rw [mul_comm _ (Real.besselI (5 / 2) (muThree n / (p : ℝ)) : ℂ), Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, hdiv]
      dsimp only [μ]; ring
  rw [coloredPartitionCount_three_eq_tsum_real hn, hsumm_re.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add]
  rw [((summable_nat_add_iff 1).mpr hsumm_re).tsum_eq_zero_add]
  have h1 : (if (0 + 1 : ℕ) = 0 then (0 : ℝ) else
      (2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ))) *
        ((sumA (0 + 1) 3 (n : ℤ) 0).re / ((0 + 1 : ℕ) : ℝ)) *
        Real.besselI (5 / 2) (μ / ((0 + 1 : ℕ) : ℝ))) =
      2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * besselFiveHalvesFactor μ := by
    simp only [zero_add, one_ne_zero, ↓reduceIte]; rw [hterm 1 le_rfl]; simp
  have htail_eq :
      (∑' k : ℕ, if k + 1 + 1 = 0 then (0 : ℝ) else
        (2 * Real.pi * (8 * (n : ℝ) - 1) ^ (-(5 / 4 : ℝ))) *
          ((sumA (k + 1 + 1) 3 (n : ℤ) 0).re / ((k + 1 + 1 : ℕ) : ℝ)) *
          Real.besselI (5 / 2) (μ / ((k + 1 + 1 : ℕ) : ℝ))) =
      2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
        ∑' k : ℕ, ((sumA (k + 2) 3 (n : ℤ) 0).re / Real.sqrt ((k : ℝ) + 2)) *
          besselFiveHalvesFactor (μ / ((k : ℝ) + 2)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [ite_eq_right (by omega : k + 1 + 1 ≠ 0), show k + 1 + 1 = k + 2 by omega,
      hterm (k + 2) (by omega)]
    push_cast; ring
  rw [h1, htail_eq, ← mul_add]

private lemma besselFiveHalvesFactor_eq_exp (μ : ℝ) (hμ : μ ≠ 0) :
    besselFiveHalvesFactor μ =
      (3 / μ ^ 2 - 3 / μ + 1) * Real.exp μ - (3 / μ ^ 2 + 3 / μ + 1) * Real.exp (-μ) := by
  rw [besselFiveHalvesFactor, Real.cosh_eq, Real.sinh_eq]; field_simp [hμ]; ring

private lemma muThree_ge_six_point_oh_eight {n : ℕ} (hn : 2 ≤ n) : 6.08 < muThree n := by
  rw [muThree_def]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hsq : 1.936 < Real.sqrt (2 * (n : ℝ) - 1 / 4) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  nlinarith [Real.pi_gt_d4]

private lemma exp_half_mu_gt_and_lower {x : ℝ} (hx : 6.08 < x) :
    (3 / x ^ 2 + 3 / x + 1) * Real.exp (-x) + Real.sqrt 2 * Real.exp (x / 2) <
      (3 / x ^ 2) * Real.exp x := by
  have hx_pos : 0 < x := by linarith
  have he1 : 2.71828 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : 20.085 < Real.exp 3 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [pow_lt_pow_left₀ he1 (by norm_num) (by decide : 3 ≠ 0)]
  have he04 : 1.0408 ≤ Real.exp 0.04 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (0.04 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hs
    linarith
  have he304 : 20.9 < Real.exp 3.04 := by
    rw [show Real.exp 3.04 = Real.exp 3 * Real.exp 0.04 by rw [← Real.exp_add]; congr 1; norm_num]
    nlinarith
  let y : ℝ := x - 6.08
  have hy_exp : 1 + y / 2 + y ^ 2 / 8 ≤ Real.exp (y / 2) := by
    have hs := Real.sum_le_exp_of_nonneg (x := y / 2) (by dsimp [y]; linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hs
    linarith
  have hexp_half : 20.9 * (1 + y / 2 + y ^ 2 / 8) < Real.exp (x / 2) := by
    rw [show Real.exp (x / 2) = Real.exp 3.04 * Real.exp (y / 2) by
      rw [← Real.exp_add]; congr 1; dsimp [y]; ring]
    nlinarith [Real.exp_pos (y / 2)]
  have hsq2 : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp_half_gt20 : 20 < Real.exp (x / 2) := by dsimp [y] at *; nlinarith [sq_nonneg y]
  have hexp_neg3half : Real.exp (-x - x / 2) < 1 / 8000 := by
    rw [show -x - x / 2 = -(3 * (x / 2)) by ring, Real.exp_neg]
    refine (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr ?_
    rw [show Real.exp (3 * (x / 2)) = Real.exp (x / 2) ^ 3 by
      rw [← Real.exp_nat_mul]; push_cast; rfl]
    linarith [pow_lt_pow_left₀ hexp_half_gt20 (by norm_num) (by decide : 3 ≠ 0)]
  have hpoly : (3 / x ^ 2 + 3 / x + 1) * Real.exp (-x - x / 2) < 0.01 := by
    have h1a : 3 / x ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hx_pos)).mpr (by nlinarith)
    have h1b : 3 / x < 1 := (div_lt_one hx_pos).mpr (by linarith)
    have h2 : 0 ≤ 3 / x ^ 2 + 3 / x + 1 := by positivity
    nlinarith
  have hmain : (0.01 + Real.sqrt 2) * x ^ 2 < 3 * Real.exp (x / 2) := by
    have hnum : (0.01 + 1.415) * (6.08 + y) ^ 2 < 3 * (20.9 * (1 + y / 2 + y ^ 2 / 8)) := by
      dsimp [y]; nlinarith [sq_nonneg (x - 6.08)]
    rw [show 6.08 + y = x by dsimp [y]; ring] at hnum
    have h1 : (0.01 + Real.sqrt 2) * x ^ 2 < (0.01 + 1.415) * x ^ 2 := by gcongr
    have h2 : 3 * (20.9 * (1 + y / 2 + y ^ 2 / 8)) < 3 * Real.exp (x / 2) := by gcongr
    linarith
  have hdiv : (3 / x ^ 2 + 3 / x + 1) * Real.exp (-x - x / 2) + Real.sqrt 2 <
      3 / x ^ 2 * Real.exp (x / 2) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hx_pos)]; nlinarith
  have hmul := mul_lt_mul_of_pos_right hdiv (Real.exp_pos (x / 2))
  rw [add_mul, mul_assoc, ← Real.exp_add, mul_assoc (3 / x ^ 2), ← Real.exp_add] at hmul
  simpa [show -x - x / 2 + x / 2 = -x by ring, show x / 2 + x / 2 = x by ring] using hmul

private lemma p3_one_lower_bound :
    2 / (8 * (1 : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree 1) * Real.exp (muThree 1) <
      (coloredPartitionCount 3 1 : ℝ) := by
  rw [coloredPartitionCount_three_one]
  have hμ1 := muThree_one_gt
  have hμ1_ub : muThree 1 < 4.16 := by
    rw [muThree_def]
    have hpi := Real.pi_lt_d4
    have hsq : Real.sqrt 7 < 2.646 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show (2 * ((1 : ℕ) : ℝ) - 1 / 4) = 7 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
    nlinarith [Real.pi_pos, Real.sqrt_nonneg 7]
  have h7_lb : 18.5 < (8 * (1 : ℝ) - 1) ^ (3 / 2 : ℝ) := by
    rw [show 8 * (1 : ℝ) - 1 = 7 by norm_num]
    have h2 := Real.rpow_lt_rpow (by positivity) (by norm_num : (18.5 : ℝ) ^ (2 : ℕ) < 7 ^ 3)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.rpow_natCast 18.5 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 7 3, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2 ⊢; exact h2
  have hexp_ub : Real.exp (muThree 1) < 64.5 := by
    have he1 : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 < 54.61 := by
      rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      linarith [pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by decide : 4 ≠ 0)]
    have he16 : Real.exp 0.16 < 1.18 := by
      have hs := Real.exp_bound (x := (0.16 : ℝ)) (by norm_num) (n := 3) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hs
      linarith [(abs_sub_le_iff.mp hs).1]
    have hsp : Real.exp 4.16 = Real.exp 4 * Real.exp 0.16 := by
      rw [← Real.exp_add]; congr 1; norm_num
    linarith [(Real.exp_lt_exp.mpr hμ1_ub).trans (hsp ▸ mul_lt_mul'' he4 he16
      (Real.exp_pos _).le (Real.exp_pos _).le)]
  have hfac_ub : 1 - 3 / muThree 1 < 1 - 3 / 4.16 := by
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) (by linarith) hμ1_ub]
  have htwo_ub : 2 / (8 * (1 : ℝ) - 1) ^ (3 / 2 : ℝ) < 2 / 18.5 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) h7_lb
  have hfac_pos : 0 < 1 - 3 / muThree 1 := by
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) (by norm_num) hμ1]
  have hprod : 2 / (8 * (1 : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree 1) *
      Real.exp (muThree 1) < (2 / 18.5) * (1 - 3 / 4.16) * 64.5 := by gcongr
  norm_num at hprod ⊢; linarith

/-- Repaired Lemma `\ref{lem-bound-p3}` (`\eqref{bound-p3}`, `main.tex:1334`, corrected exponent
`3 / 2`): for all $n \ge 1$,
$\frac{2}{(8n - 1)^{3/2}}\left(1 - \frac{3}{\mu(n)}\right)e^{\mu(n)} < p_3(n) <
\frac{2}{(8n - 1)^{3/2}}\left(\frac{9}{7} + \frac{3}{\mu(n)}\right)e^{\mu(n)}$. -/
theorem coloredPartitionCount_three_gt_and_lt {n : ℕ} (hn : 1 ≤ n) :
    2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree n) * Real.exp (muThree n) <
        (coloredPartitionCount 3 n : ℝ) ∧
      (coloredPartitionCount 3 n : ℝ) <
        2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (9 / 7 + 3 / muThree n) *
          Real.exp (muThree n) := by
  let μ : ℝ := muThree n
  have hμ : 0 < μ := muThree_pos hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hpref_pos : 0 < 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) := by positivity
  have hexp_eq := coloredPartitionCount_three_eq_main_add_tail hn
  dsimp only at hexp_eq
  obtain ⟨hsumm_abs, hle_sinh⟩ := tsum_sqrt_mul_besselFiveHalvesFactor_shift_one hμ
  have hterm_le : ∀ k : ℕ,
      |((sumA (k + 2) 3 (n : ℤ) 0).re / Real.sqrt ((k : ℝ) + 2)) *
          besselFiveHalvesFactor (μ / ((k : ℝ) + 2))| ≤
        Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hf_nn : 0 ≤ besselFiveHalvesFactor (μ / ((k : ℝ) + 2)) :=
      (besselFiveHalvesFactor_taylor (div_pos hμ hk_pos)).nonneg fun _ ↦ by positivity
    have hre_le := abs_re_sumA_zero_le (k + 2) 3 (n : ℤ)
    have hsq_eq : ((k + 2 : ℕ) : ℝ) / Real.sqrt ((k : ℝ) + 2) = Real.sqrt ((k : ℝ) + 2) := by
      conv_lhs => arg 1; rw [Nat.cast_add, Nat.cast_ofNat, ← Real.sq_sqrt hk_pos.le, sq]
      exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hk_pos).ne'
    rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hk_pos), abs_of_nonneg hf_nn]
    calc |(sumA (k + 2) 3 (n : ℤ) 0).re| / Real.sqrt ((k : ℝ) + 2) * _
        ≤ (((k + 2 : ℕ) : ℝ) / Real.sqrt ((k : ℝ) + 2)) * _ := by gcongr
      _ = _ := by rw [hsq_eq]
  have hsumm_tail : Summable (fun k : ℕ ↦
      ((sumA (k + 2) 3 (n : ℤ) 0).re / Real.sqrt ((k : ℝ) + 2)) *
        besselFiveHalvesFactor (μ / ((k : ℝ) + 2))) :=
    (hsumm_abs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le).of_abs
  have htail_abs_le :
      |∑' k : ℕ, ((sumA (k + 2) 3 (n : ℤ) 0).re / Real.sqrt ((k : ℝ) + 2)) *
          besselFiveHalvesFactor (μ / ((k : ℝ) + 2))| ≤
        ∑' k : ℕ, Real.sqrt ((k : ℝ) + 2) * besselFiveHalvesFactor (μ / ((k : ℝ) + 2)) := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsumm_tail.norm).trans
      (Summable.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact hterm_le k)
        hsumm_tail.norm hsumm_abs)
  have hupper : (coloredPartitionCount 3 n : ℝ) <
      2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (9 / 7 + 3 / μ) * Real.exp μ := by
    have htail_ub :
        ∑' k : ℕ, ((sumA (k + 2) 3 (n : ℤ) 0).re / Real.sqrt ((k : ℝ) + 2)) *
            besselFiveHalvesFactor (μ / ((k : ℝ) + 2)) ≤ 4 / 7 * Real.sinh μ :=
      (le_abs_self _).trans (htail_abs_le.trans hle_sinh)
    have hcomb : besselFiveHalvesFactor μ + 4 / 7 * Real.sinh μ < (9 / 7 + 3 / μ) * Real.exp μ := by
      rw [besselFiveHalvesFactor_eq_exp μ hμ.ne', Real.sinh_eq]
      have hμ4 : 4.15 < μ := by
        rcases eq_or_lt_of_le hn with rfl | hn2
        · exact muThree_one_gt
        · exact lt_trans (by norm_num) (muThree_ge_six_point_oh_eight hn2)
      have h1 : 3 / μ ^ 2 < 3 / μ := div_lt_div_of_pos_left (by norm_num) hμ (by nlinarith)
      have h3 : 3 / μ ^ 2 - 3 / μ < 3 / μ := by
        have h3p : 0 < 3 / μ := by positivity
        linarith
      have hexp_pos : 0 < Real.exp μ := Real.exp_pos μ
      have hexp_neg_pos : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
      have hneg_coeff : 0 < 3 / μ ^ 2 + 3 / μ + 9 / 7 := by positivity
      have heq : ((3 / μ ^ 2 - 3 / μ + 1) * Real.exp μ - (3 / μ ^ 2 + 3 / μ + 1) * Real.exp (-μ)) +
          4 / 7 * ((Real.exp μ - Real.exp (-μ)) / 2) =
          (3 / μ ^ 2 - 3 / μ + 9 / 7) * Real.exp μ -
            (3 / μ ^ 2 + 3 / μ + 9 / 7) * Real.exp (-μ) := by ring
      rw [heq]; nlinarith
    rw [hexp_eq]
    calc _ ≤ 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
            (besselFiveHalvesFactor μ + 4 / 7 * Real.sinh μ) :=
          mul_le_mul_of_nonneg_left (by gcongr) hpref_pos.le
      _ < 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * ((9 / 7 + 3 / μ) * Real.exp μ) :=
          mul_lt_mul_of_pos_left hcomb hpref_pos
      _ = _ := by ring
  refine ⟨?_, hupper⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using p3_one_lower_bound
  · have htail_lb : -(2 * Real.sqrt 2 * Real.sinh (μ / 2)) ≤
        ∑' k : ℕ, ((sumA (k + 2) 3 (n : ℤ) 0).re / Real.sqrt ((k : ℝ) + 2)) *
          besselFiveHalvesFactor (μ / ((k : ℝ) + 2)) :=
      neg_le_of_abs_le (htail_abs_le.trans (tsum_sqrt_mul_besselFiveHalvesFactor_two_le hμ))
    have hsinh_half : 2 * Real.sqrt 2 * Real.sinh (μ / 2) < Real.sqrt 2 * Real.exp (μ / 2) := by
      rw [Real.sinh_eq]; nlinarith [Real.exp_pos (-(μ / 2)), Real.sqrt_pos.mpr two_pos]
    have hkey := exp_half_mu_gt_and_lower (muThree_ge_six_point_oh_eight hn2)
    have hcomb : (1 - 3 / μ) * Real.exp μ <
        besselFiveHalvesFactor μ - 2 * Real.sqrt 2 * Real.sinh (μ / 2) := by
      rw [besselFiveHalvesFactor_eq_exp μ hμ.ne']; linarith
    rw [hexp_eq]
    calc 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / μ) * Real.exp μ
        = 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * ((1 - 3 / μ) * Real.exp μ) := by ring
      _ < 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
            (besselFiveHalvesFactor μ - 2 * Real.sqrt 2 * Real.sinh (μ / 2)) :=
          mul_lt_mul_of_pos_left hcomb hpref_pos
      _ ≤ _ := by gcongr; linarith

/-! ### 2. GCD-Reduced $k = 3$ Main Bessel Sums `crankThreeG1`, `crankThreeG2`, and Paper Forms -/

/-- GCD-reduced $k = 3$ first main Bessel sum $G_1(a, c; n)$ from `\eqref{M3-formula}`
(`L1220`). -/
noncomputable def crankThreeG1 (a c n : ℕ) : ℂ :=
  (1 / (c : ℂ)) * ∑ β ∈ Finset.Ico 1 c,
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
      rootSigmaOneMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n

/-- Definitional unfolding of `crankThreeG1`. -/
theorem crankThreeG1_def (a c n : ℕ) :
    crankThreeG1 a c n =
      (1 / (c : ℂ)) * ∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          rootSigmaOneMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n := by rfl

/-- GCD-reduced $k = 3$ second main Bessel sum $G_2(a, c; n)$ from `\eqref{M3-formula}`
(`L1222`). -/
noncomputable def crankThreeG2 (a c n : ℕ) : ℂ :=
  (1 / (c : ℂ)) * ∑ β ∈ Finset.Ico 1 c,
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
      rootSigmaTwoMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n

/-- Definitional unfolding of `crankThreeG2`. -/
theorem crankThreeG2_def (a c n : ℕ) :
    crankThreeG2 a c n =
      (1 / (c : ℂ)) * ∑ β ∈ Finset.Ico 1 c,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          rootSigmaTwoMain 3 (β / Nat.gcd β c) (c / Nat.gcd β c) n := by rfl

/-- Primitive ($\gcd(\beta, c) = 1$) part of `crankThreeG1`. -/
noncomputable def crankThreeG1Coprime (a c n : ℕ) : ℂ :=
  (1 / (c : ℂ)) * ∑ β ∈ (Finset.Ico 1 c).filter (fun β ↦ Nat.Coprime β c),
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
      rootSigmaOneMain 3 β c n

/-- Definitional unfolding of `crankThreeG1Coprime`. -/
theorem crankThreeG1Coprime_def (a c n : ℕ) :
    crankThreeG1Coprime a c n =
      (1 / (c : ℂ)) * ∑ β ∈ (Finset.Ico 1 c).filter (fun β ↦ Nat.Coprime β c),
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          rootSigmaOneMain 3 β c n := by rfl

/-- Exact paper expansion (`\eqref{M3-formula}`, `L1220`) of `crankThreeG1` in terms of
$I_{3/2}(\mu(n) / p)$ and $B_{\beta_1, c_1, p, 3}(-n, 0)$. -/
theorem crankThreeG1_eq_paper (a c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    crankThreeG1 a c n =
      (1 / (c : ℂ)) * ∑ β ∈ Finset.Ico 1 c,
        let g := Nat.gcd β c
        let β₁ := β / g
        let c₁ := c / g
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          (2 * Real.pi * Complex.I / (((8 * (n : ℝ) - 1) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
            ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c₁ ∣ p),
              (sumB (β₁ : ℤ) c₁ p 3 (-n) 0 / (p : ℂ)) *
                (Real.besselI (3 / 2) (muThree n / (p : ℝ)) : ℂ)) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have h24n : 24 * (n : ℝ) - 3 ≠ 0 := by linarith
  have hpref : (((3 : ℝ) / (24 * (n : ℝ) - (3 : ℝ))) ^ ((3 : ℝ) / 4) : ℝ) =
      ((8 * (n : ℝ) - 1) ^ (3 / 4 : ℝ))⁻¹ := by
    have hdiv : (3 : ℝ) / (24 * (n : ℝ) - 3) = (8 * (n : ℝ) - 1)⁻¹ := by
      rw [show 24 * (n : ℝ) - 3 = 3 * (8 * (n : ℝ) - 1) by ring,
        div_mul_cancel_left₀ (by norm_num : (3 : ℝ) ≠ 0)]
    rw [hdiv, Real.inv_rpow h8n1.le]
  have harg : ∀ p : ℕ,
      Real.pi * Real.sqrt ((3 : ℝ) * (24 * (n : ℝ) - (3 : ℝ))) / (6 * (p : ℝ)) =
        muThree n / (p : ℝ) := fun p ↦ by
    rw [muThree_def, show (3 : ℝ) * (24 * (n : ℝ) - 3) = 36 * (2 * (n : ℝ) - 1 / 4) by ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [crankThreeG1_def]; congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_; dsimp only
  rw [rootSigmaOneMain_eq_besselSum (by decide : 3 ≤ 12) hn]
  simp only [Nat.cast_ofNat]; rw [hpref]
  have hsum : (∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c / β.gcd c ∣ p),
      sumB (↑(β / β.gcd c)) (c / β.gcd c) p 3 (-↑n) 0 / (p : ℂ) *
        (Real.besselI ((3 : ℝ) / 2)
          (Real.pi * Real.sqrt (3 * (24 * (n : ℝ) - 3)) / (6 * (p : ℝ))) : ℂ)) =
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c / β.gcd c ∣ p),
        sumB (↑(β / β.gcd c)) (c / β.gcd c) p 3 (-↑n) 0 / (p : ℂ) *
          (Real.besselI (3 / 2 : ℝ) (muThree n / (p : ℝ)) : ℂ) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [harg, show ((3 : ℝ) / 2) = (3 / 2 : ℝ) by norm_num]
  rw [hsum]; push_cast; ring

/-- Exact paper expansion (`\eqref{M3-formula}`, `L1222–1225`) of `crankThreeG2` in terms of
$I_{3/2}(2\sqrt{2\delta}\mu(n) / p)$ and $D_{\beta_1, c_1, p, 3}(-n, m)$. -/
theorem crankThreeG2_eq_paper (a c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    crankThreeG2 a c n =
      (1 / (c : ℂ)) * ∑ β ∈ Finset.Ico 1 c,
        let g := Nat.gcd β c
        let β₁ := β / g
        let c₁ := c / g
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (β : ℂ) / (c : ℂ)) *
          (((4 * Real.pi * Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) /
              ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
            ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c₁ ∣ p),
              ((∑ r ∈ (Finset.range (3 * c₁ + 1)).filter
                  (fun r ↦ 0 < deltaPlus (β₁ : ℤ) c₁ p r 3),
                  ((deltaPlus (β₁ : ℤ) c₁ p r 3 ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
                    sumD (β₁ : ℤ) c₁ p 3 (-n) (mPlus (β₁ : ℤ) c₁ p r) / (p : ℂ) *
                    (Real.besselI (3 / 2)
                      (2 * Real.sqrt (2 * deltaPlus (β₁ : ℤ) c₁ p r 3) *
                        muThree n / (p : ℝ)) : ℂ)) +
               (∑ r ∈ (Finset.range (3 * c₁ + 1)).filter
                  (fun r ↦ 0 < deltaMinus (β₁ : ℤ) c₁ p r 3),
                  ((deltaMinus (β₁ : ℤ) c₁ p r 3 ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
                    sumD (β₁ : ℤ) c₁ p 3 (-n) (mMinus (β₁ : ℤ) c₁ p r) / (p : ℂ) *
                    (Real.besselI (3 / 2)
                      (2 * Real.sqrt (2 * deltaMinus (β₁ : ℤ) c₁ p r 3) *
                        muThree n / (p : ℝ)) : ℂ)))) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have h8n1 : (0 : ℝ) < (n : ℝ) - 1 / 8 := by linarith
  have h2n : 0 < 2 * (n : ℝ) - 1 / 4 := by linarith
  have h24 : (24 : ℝ) ^ ((3 : ℝ) / 4) / (24 * (n : ℝ) - (3 : ℝ)) ^ ((3 : ℝ) / 4) =
      (((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ))⁻¹ := by
    have hdiv : (24 : ℝ) / (24 * (n : ℝ) - 3) = ((n : ℝ) - 1 / 8)⁻¹ := by
      rw [show 24 * (n : ℝ) - 3 = 24 * ((n : ℝ) - 1 / 8) by ring,
        div_mul_cancel_left₀ (by norm_num : (24 : ℝ) ≠ 0)]
    rw [← Real.div_rpow (by norm_num) (by linarith), hdiv, Real.inv_rpow h8n1.le]
  have harg : ∀ (δ : ℝ) (p : ℕ), 0 < δ →
      Real.pi / (p : ℝ) * Real.sqrt (2 * δ * (24 * (n : ℝ) - (3 : ℝ)) / 3) =
        2 * Real.sqrt (2 * δ) * muThree n / (p : ℝ) := fun δ p hδ ↦ by
    rw [muThree_def,
      show 2 * δ * (24 * (n : ℝ) - 3) / 3 = 4 * (2 * δ) * (2 * (n : ℝ) - 1 / 4) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  rw [crankThreeG2_def]; congr 1; refine Finset.sum_congr rfl fun β hβ ↦ ?_; dsimp only
  rw [Finset.mem_Ico] at hβ
  have hg_pos : 0 < Nat.gcd β c := Nat.gcd_pos_of_pos_right β (by omega)
  have hc1_pos : 0 < c / Nat.gcd β c :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right β c)) hg_pos
  have hgR : (Nat.gcd β c : ℝ) ≠ 0 := by positivity
  have hc1R : ((c / Nat.gcd β c : ℕ) : ℝ) ≠ 0 := by positivity
  have hratio : ((β / Nat.gcd β c : ℕ) : ℝ) / ((c / Nat.gcd β c : ℕ) : ℝ) =
      (β : ℝ) / (c : ℝ) := by
    have h1R : ((β / Nat.gcd β c : ℕ) : ℝ) * (Nat.gcd β c : ℝ) = (β : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left β c)
    have h2R : ((c / Nat.gcd β c : ℕ) : ℝ) * (Nat.gcd β c : ℝ) = (c : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right β c)
    rw [← h1R, ← h2R]; field_simp [hgR, hc1R]
  rw [rootSigmaTwoMain_eq_besselSum (by decide : 3 ≤ 12) hn]; simp only [Nat.cast_ofNat]
  have hpre_eq : ((4 * (24 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi *
        Real.sin (Real.pi * ((β / β.gcd c : ℕ) : ℝ) / ((c / β.gcd c : ℕ) : ℝ)) /
        (24 * (n : ℝ) - 3) ^ ((3 : ℝ) / 4) : ℝ) : ℂ) =
      ((4 * Real.pi * Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) /
        ((n : ℝ) - 1 / 8) ^ (3 / 4 : ℝ) : ℝ) : ℂ) := by
    congr 1; rw [mul_div_assoc Real.pi, hratio, ← mul_div_assoc Real.pi]
    have hlhs : 4 * (24 : ℝ) ^ ((3 : ℝ) / 4) * Real.pi *
          Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) / (24 * (n : ℝ) - (3 : ℝ)) ^ ((3 : ℝ) / 4) =
        4 * Real.pi * Real.sin (Real.pi * (β : ℝ) / (c : ℝ)) *
          ((24 : ℝ) ^ ((3 : ℝ) / 4) / (24 * (n : ℝ) - (3 : ℝ)) ^ ((3 : ℝ) / 4)) := by ring
    rw [hlhs, h24, ← div_eq_mul_inv]
  have hsum_eq :
      (∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c / β.gcd c ∣ p),
        ((∑ r ∈ (Finset.range (3 * (c / β.gcd c) + 1)).filter
            (fun r ↦ 0 < deltaPlus ↑(β / β.gcd c) (c / β.gcd c) p r 3),
            ((deltaPlus ↑(β / β.gcd c) (c / β.gcd c) p r 3 ^ ((3 : ℝ) / 4) : ℝ) : ℂ) *
              sumD ↑(β / β.gcd c) (c / β.gcd c) p 3 (-↑n)
                (mPlus ↑(β / β.gcd c) (c / β.gcd c) p r) / (p : ℂ) *
              (Real.besselI ((3 : ℝ) / 2)
                (Real.pi / (p : ℝ) * Real.sqrt
                  (2 * deltaPlus ↑(β / β.gcd c) (c / β.gcd c) p r 3 *
                    (24 * (n : ℝ) - 3) / 3)) : ℂ)) +
         (∑ r ∈ (Finset.range (3 * (c / β.gcd c) + 1)).filter
            (fun r ↦ 0 < deltaMinus ↑(β / β.gcd c) (c / β.gcd c) p r 3),
            ((deltaMinus ↑(β / β.gcd c) (c / β.gcd c) p r 3 ^ ((3 : ℝ) / 4) : ℝ) : ℂ) *
              sumD ↑(β / β.gcd c) (c / β.gcd c) p 3 (-↑n)
                (mMinus ↑(β / β.gcd c) (c / β.gcd c) p r) / (p : ℂ) *
              (Real.besselI ((3 : ℝ) / 2)
                (Real.pi / (p : ℝ) * Real.sqrt
                  (2 * deltaMinus ↑(β / β.gcd c) (c / β.gcd c) p r 3 *
                    (24 * (n : ℝ) - 3) / 3)) : ℂ)))) =
      ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c / β.gcd c ∣ p),
        ((∑ r ∈ (Finset.range (3 * (c / β.gcd c) + 1)).filter
            (fun r ↦ 0 < deltaPlus ↑(β / β.gcd c) (c / β.gcd c) p r 3),
            ((deltaPlus ↑(β / β.gcd c) (c / β.gcd c) p r 3 ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
              sumD ↑(β / β.gcd c) (c / β.gcd c) p 3 (-↑n)
                (mPlus ↑(β / β.gcd c) (c / β.gcd c) p r) / (p : ℂ) *
              (Real.besselI (3 / 2)
                (2 * Real.sqrt (2 * deltaPlus ↑(β / β.gcd c) (c / β.gcd c) p r 3) *
                  muThree n / (p : ℝ)) : ℂ)) +
         (∑ r ∈ (Finset.range (3 * (c / β.gcd c) + 1)).filter
            (fun r ↦ 0 < deltaMinus ↑(β / β.gcd c) (c / β.gcd c) p r 3),
            ((deltaMinus ↑(β / β.gcd c) (c / β.gcd c) p r 3 ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
              sumD ↑(β / β.gcd c) (c / β.gcd c) p 3 (-↑n)
                (mMinus ↑(β / β.gcd c) (c / β.gcd c) p r) / (p : ℂ) *
              (Real.besselI (3 / 2)
                (2 * Real.sqrt (2 * deltaMinus ↑(β / β.gcd c) (c / β.gcd c) p r 3) *
                  muThree n / (p : ℝ)) : ℂ))) := by
    refine Finset.sum_congr rfl fun p _ ↦ congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [harg _ p (Finset.mem_filter.mp hr).2,
        show ((3 : ℝ) / 4) = (3 / 4 : ℝ) by norm_num,
        show ((3 : ℝ) / 2) = (3 / 2 : ℝ) by norm_num]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [harg _ p (Finset.mem_filter.mp hr).2,
        show ((3 : ℝ) / 4) = (3 / 4 : ℝ) by norm_num,
        show ((3 : ℝ) / 2) = (3 / 2 : ℝ) by norm_num]
  rw [hpre_eq, hsum_eq]

/-! ### 3. Composite-Modulus Disproof of Literal Lemma `\ref{lem-bound-G}` (`G_1`) -/

private lemma modNegInv_one_three_pb : modNegInv 1 3 = 2 := by
  have h1 := mul_modNegInv_modEq_neg_one (h := 1) (p := 3) (by decide)
  have hnn : 0 ≤ modNegInv 1 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_nonneg _ (by decide)
  have hlt : modNegInv 1 3 < 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [one_mul, Int.modEq_iff_dvd] at h1; obtain ⟨q, hq⟩ := h1; omega

private lemma modNegInv_two_three_pb : modNegInv 2 3 = 1 := by
  have h1 := mul_modNegInv_modEq_neg_one (h := 2) (p := 3) (by decide)
  have hnn : 0 ≤ modNegInv 2 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_nonneg _ (by decide)
  have hlt : modNegInv 2 3 < 3 := by
    rw [modNegInv_def]; simp only [show ¬ Even 3 by decide, ↓reduceIte]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [Int.modEq_iff_dvd] at h1; obtain ⟨q, hq⟩ := h1; omega

private lemma coprimeResidues_three_pb : coprimeResidues 3 = {1, 2} := by
  ext x; rw [coprimeResidues_def, Finset.mem_filter, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hcx⟩ ↦ by interval_cases x <;> simp_all, by rintro (rfl | rfl) <;> decide⟩

private lemma coprimeResidues_six_pb : coprimeResidues 6 = {1, 5} := by
  ext x; rw [coprimeResidues_def, Finset.mem_filter, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hcx⟩; interval_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl |
      exact absurd hcx (by decide)
  · rintro (rfl | rfl) <;> decide

private lemma sumB_three_three_neg_seventyFive (β₁ : ℕ) (hβ : β₁ = 1 ∨ β₁ = 2) :
    sumB (β₁ : ℤ) 3 3 3 (-75) 0 = -2 * Complex.I := by
  have hds2 : GaussSum.dedekindSum 2 3 = -1 / 18 := by
    rw [show (2 : ℤ) = -1 + 1 * 3 by norm_num, GaussSum.dedekindSum_add_mul,
      GaussSum.dedekindSum_neg_left, GaussSum.dedekindSum_one_three]; norm_num
  have hcexp : Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show -(Real.pi / 2 : ℝ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    simp
  have hcexp_pos : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [show (Real.pi / 2 : ℝ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  have hred : reducedP1 3 3 = 1 := by rw [reducedP1_def, Nat.gcd_self, Nat.div_self (by decide)]
  have hsin1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsin2 : Real.sin (Real.pi * 2 / 3) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsin4 : Real.sin (Real.pi * 2 * 2 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * 2 * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have he1 : Complex.exp (2 * Real.pi * Complex.I / 3 * (-75 : ℂ)) = 1 := by
    rw [show 2 * Real.pi * Complex.I / 3 * (-75 : ℂ) =
      ((-25 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have he2 : Complex.exp (2 * Real.pi * Complex.I / 3 * (-75 * 2 : ℂ)) = 1 := by
    rw [show 2 * Real.pi * Complex.I / 3 * (-75 * 2 : ℂ) =
      ((-50 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hsq3 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.sqrt 3 / 2 ≠ 0)
  rcases hβ with rfl | rfl
  · rw [sumB_def, coprimeResidues_three_pb, Finset.sum_pair (by decide), hred]
    simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
      Int.cast_zero, mul_one]
    rw [modNegInv_one_three_pb, modNegInv_two_three_pb]
    simp only [Int.cast_ofNat, Int.cast_one, mul_one, zero_mul, add_zero]
    have ho1 : dedekindOmega 1 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 1 ^ 2 * 2 / 3) =
        -Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [GaussSum.dedekindSum_one_three, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 1 ^ 2 * 2 / 3) = -(Real.pi / 2 : ℝ) * Complex.I by
        push_cast; norm_num; ring, hcexp]
    have ho2 : dedekindOmega 2 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 1 ^ 2 / 3) =
        -Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [hds2, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((-1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 1 ^ 2 / 3) = -(Real.pi / 2 : ℝ) * Complex.I by
        push_cast; norm_num; ring, hcexp]
    rw [hsin1, hsin2, he1, he2, mul_one, mul_one,
      show (-1 : ℂ) ^ ((1 : ℤ) * 3 + 1) = 1 by norm_num, one_mul,
      div_mul_eq_mul_div, ho1, div_mul_eq_mul_div, ho2]
    field_simp [hsq3]; ring
  · rw [sumB_def, coprimeResidues_three_pb, Finset.sum_pair (by decide), hred]
    simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_neg, Int.cast_zero,
      mul_one]
    rw [modNegInv_one_three_pb, modNegInv_two_three_pb]
    simp only [Int.cast_ofNat, Int.cast_one, mul_one, zero_mul, add_zero]
    have ho1 : dedekindOmega 1 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 2 ^ 2 * 2 / 3) =
        -Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [GaussSum.dedekindSum_one_three, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 2 ^ 2 * 2 / 3) =
          -(Real.pi / 2 : ℝ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; norm_num; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        hcexp]
    have ho2 : dedekindOmega 2 3 ^ 3 * Complex.exp (-Real.pi * Complex.I * 2 ^ 2 / 3) =
        Complex.I := by
      rw [dedekindOmega_def]; simp only [Nat.cast_ofNat]
      rw [hds2, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((3 : ℕ) : ℂ) * (Real.pi * Complex.I * ((-1 / 18 : ℚ) : ℂ)) +
          (-Real.pi * Complex.I * 2 ^ 2 / 3) =
          (Real.pi / 2 : ℝ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; norm_num; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        hcexp_pos]
    rw [hsin2, hsin4, he1, he2, mul_one, mul_one,
      show (-1 : ℂ) ^ ((2 : ℤ) * 3 + 1) = -1 by norm_num,
      div_mul_eq_mul_div, ho1, div_mul_eq_mul_div, ho2]
    push_cast; field_simp [hsq3]; ring

private lemma norm_sumB_three_six_le (β₁ : ℕ) (hβ : β₁ = 1 ∨ β₁ = 2) (n : ℤ) :
    ‖sumB (β₁ : ℤ) 3 6 3 n 0‖ ≤ 2 := by
  have hcop : coprimeResidues 6 = {1, 5} := coprimeResidues_six_pb
  have hinv_cop : ∀ h ∈ ({1, 5} : Finset ℕ), ¬ (3 : ℤ) ∣ modNegInv (h : ℤ) 6 := fun h hh ↦ by
    have h1 := mul_modNegInv_modEq_neg_one (h := (h : ℤ)) (p := 6) (by
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · decide
      · rw [Finset.mem_singleton.mp hh']; decide)
    intro ⟨q, hq⟩
    rw [Int.modEq_iff_dvd] at h1; obtain ⟨r, hr⟩ := h1
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · omega
    · obtain rfl := Finset.mem_singleton.mp hh'; omega
  have hsin_eq : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z →
      |Real.sin (Real.pi * (z : ℝ) / 3)| = Real.sqrt 3 / 2 := fun z hz ↦ by
    have hmod : z % 3 = 1 ∨ z % 3 = 2 := by omega
    have hz_eq : (z : ℝ) = (z % 3 : ℤ) + 3 * (z / 3 : ℤ) := by
      exact_mod_cast (Int.emod_add_mul_ediv z 3).symm
    have hsin_shift : ∀ (θ : ℝ) (k : ℤ), |Real.sin (θ + (k : ℝ) * Real.pi)| = |Real.sin θ| :=
      fun θ k ↦ by
        rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [hz_eq, show Real.pi * ((z % 3 : ℤ) + 3 * (z / 3 : ℤ)) / 3 =
        Real.pi * (z % 3 : ℤ) / 3 + ((z / 3 : ℤ) : ℝ) * Real.pi by ring, hsin_shift]
    rcases hmod with h1 | h2
    · rw [h1]; push_cast
      rw [mul_one, Real.sin_pi_div_three, abs_of_pos (by positivity)]
    · rw [h2]; push_cast
      rw [show Real.pi * 2 / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three, abs_of_pos (by positivity)]
  have hsin_β : |Real.sin (Real.pi * (((β₁ : ℤ) : ℝ)) / ((3 : ℕ) : ℝ))| = Real.sqrt 3 / 2 := by
    simpa using hsin_eq (β₁ : ℤ) (by rcases hβ with rfl | rfl <;> decide)
  rw [sumB_def, hcop, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, hsin_β]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hterm : ∀ h ∈ ({1, 5} : Finset ℕ),
      ‖dedekindOmega (h : ℤ) 6 ^ 3 /
          (Real.sin (Real.pi * (((β₁ : ℤ) : ℝ)) * (modNegInv (h : ℤ) 6 : ℝ) / ((3 : ℕ) : ℝ)) :
            ℂ) *
        Complex.exp (-Real.pi * Complex.I * (((β₁ : ℤ) : ℂ)) ^ 2 * (reducedP1 6 3 : ℂ) *
          (modNegInv (h : ℤ) 6 : ℂ) / ((3 : ℕ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I / ((6 : ℕ) : ℂ) *
          ((n : ℂ) * (h : ℂ) + ((0 : ℤ) : ℂ) * (modNegInv (h : ℤ) 6 : ℂ)))‖ =
        (Real.sqrt 3 / 2)⁻¹ := fun h hh ↦ by
    have hnd : ¬ (3 : ℤ) ∣ ((β₁ : ℤ) * modNegInv (h : ℤ) 6) := by
      have h1 := hinv_cop h hh
      rcases hβ with rfl | rfl <;> omega
    have hsin_h :
        |Real.sin (Real.pi * (((β₁ : ℤ) : ℝ)) * (modNegInv (h : ℤ) 6 : ℝ) / ((3 : ℕ) : ℝ))| =
        Real.sqrt 3 / 2 := by
      have := hsin_eq ((β₁ : ℤ) * modNegInv (h : ℤ) 6) hnd
      push_cast at this; simpa [mul_assoc] using this
    have he1 : ‖Complex.exp (-Real.pi * Complex.I * (((β₁ : ℤ) : ℂ)) ^ 2 * (reducedP1 6 3 : ℂ) *
        (modNegInv (h : ℤ) 6 : ℂ) / ((3 : ℕ) : ℂ))‖ = 1 := by
      rw [show -Real.pi * Complex.I * (((β₁ : ℤ) : ℂ)) ^ 2 * (reducedP1 6 3 : ℂ) *
          (modNegInv (h : ℤ) 6 : ℂ) / ((3 : ℕ) : ℂ) =
          (((-(Real.pi * (β₁ : ℝ) ^ 2 * (reducedP1 6 3 : ℝ) *
            (modNegInv (h : ℤ) 6 : ℝ) / 3)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.exp (2 * Real.pi * Complex.I / ((6 : ℕ) : ℂ) *
        ((n : ℂ) * (h : ℂ) + ((0 : ℤ) : ℂ) * (modNegInv (h : ℤ) 6 : ℂ)))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I / ((6 : ℕ) : ℂ) *
          ((n : ℂ) * (h : ℂ) + ((0 : ℤ) : ℂ) * (modNegInv (h : ℤ) 6 : ℂ)) =
          (((2 * Real.pi / 6 * ((n : ℝ) * (h : ℝ)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_dedekindOmega, one_pow, Complex.norm_real,
      Real.norm_eq_abs, hsin_h, he1, he2, mul_one, mul_one, one_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : ({1, 5} : Finset ℕ).card = 2 := by decide
  rw [hcard]; field_simp [(by positivity : Real.sqrt 3 / 2 ≠ 0)]; norm_num

/-- **Source erratum counterexample**: the literal `|G_1|` bound of Lemma `\ref{lem-bound-G}`
(`main.tex:1233`) fails for composite odd modulus `c = 9` at `a = 1, n = 75` (`Odd 9`, `0 < 1 < 9`,
`Nat.Coprime 1 9`, `1 ≤ 75`): the `β = 3, 6` summands reduce to modulus `c_1 = 3` and contribute
at exponential scale `e^{\mu(n)/3} \gg e^{\mu(n)/9}`. -/
theorem not_lem_bound_G1_composite :
    ∃ n : ℕ, 1 ≤ n ∧
      1.0816 * (9 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) / (8 * (n : ℝ) - 1) *
        Real.exp (muThree n / 9) < ‖crankThreeG1 1 9 n‖ := by
  refine ⟨75, by decide, ?_⟩
  have hsqrt75 : Nat.sqrt 75 = 8 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  have hfilt9 : (Finset.Icc 1 (Nat.sqrt 75)).filter (fun p ↦ 9 ∣ p) = ∅ := by
    rw [hsqrt75]; ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]; intro hx hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hfilt3 : (Finset.Icc 1 (Nat.sqrt 75)).filter (fun p ↦ 3 ∣ p) = {3, 6} := by
    rw [hsqrt75]; ext x; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h8⟩, hd⟩; interval_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl |
        exact absurd hd (by decide)
    · rintro (rfl | rfl) <;> decide
  set x₁ : ℝ := muThree 75 / 3
  set x₂ : ℝ := muThree 75 / 6
  set x₀ : ℝ := muThree 75 / 9
  have hsq149_lo : 12.23 < Real.sqrt (2 * (75 : ℝ) - 1 / 4) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq149_hi : Real.sqrt (2 * (75 : ℝ) - 1 / 4) < 12.24 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have hμ_lo : 38.42 < muThree 75 := by
    rw [muThree_def]; nlinarith only [hsq149_lo, hpi_lo]
  have hμ_hi : muThree 75 < 38.46 := by
    rw [muThree_def]; nlinarith only [hsq149_hi, hpi_hi, hsq149_lo, hpi_lo]
  have hx1_lo : 12.80 < x₁ := by dsimp [x₁]; linarith only [hμ_lo]
  have hx1_hi : x₁ < 12.82 := by dsimp [x₁]; linarith only [hμ_hi]
  have hx2_lo : 6.40 < x₂ := by dsimp [x₂]; linarith only [hμ_lo]
  have hx2_hi : x₂ < 6.41 := by dsimp [x₂]; linarith only [hμ_hi]
  have hx0_hi : x₀ < 4.28 := by dsimp [x₀]; linarith only [hμ_hi]
  have hIco : Finset.Ico 1 9 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  have h599_eq : (8 * (75 : ℝ) - 1) = 599 := by norm_num
  set D : ℝ := (599 : ℝ) ^ (3 / 4 : ℝ)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_lt : D < 125 := by
    have h625 : (625 : ℝ) ^ (3 / 4 : ℝ) = 125 := by
      rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h625 ▸ Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hG1_split :
      crankThreeG1 1 9 75 =
        ((-(4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₁) : ℝ) : ℂ) +
        (1 / 9 : ℂ) * (2 * Real.pi * Complex.I / (D : ℂ)) *
          ((Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) *
              (sumB 1 3 6 3 (-75) 0 / 6) +
            Complex.exp (-2 * Real.pi * Complex.I * 6 / 9) *
              (sumB 2 3 6 3 (-75) 0 / 6)) *
            (Real.besselI (3 / 2) x₂ : ℂ)) := by
    rw [crankThreeG1_eq_paper 1 9 (by decide : 1 ≤ 75), hIco]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hgc : Nat.gcd 1 9 = 1 ∧ Nat.gcd 2 9 = 1 ∧ Nat.gcd 3 9 = 3 ∧ Nat.gcd 4 9 = 1 ∧
        Nat.gcd 5 9 = 1 ∧ Nat.gcd 6 9 = 3 ∧ Nat.gcd 7 9 = 1 ∧ Nat.gcd 8 9 = 1 := by decide
    simp only [hgc.1, hgc.2.1, hgc.2.2.1, hgc.2.2.2.1, hgc.2.2.2.2.1, hgc.2.2.2.2.2.1,
      hgc.2.2.2.2.2.2.1, hgc.2.2.2.2.2.2.2, Nat.div_one,
      show 3 / 3 = 1 by decide, show 6 / 3 = 2 by decide, show 9 / 3 = 3 by decide,
      hfilt9, hfilt3, Finset.sum_empty, mul_zero, add_zero, zero_add,
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 6), Nat.cast_one, Nat.cast_ofNat, mul_one, h599_eq]
    have hs1 : sumB 1 3 3 3 (-75) 0 = -2 * Complex.I :=
      sumB_three_three_neg_seventyFive 1 (Or.inl rfl)
    have hs2 : sumB 2 3 3 3 (-75) 0 = -2 * Complex.I :=
      sumB_three_three_neg_seventyFive 2 (Or.inr rfl)
    rw [hs1, hs2]
    have hzeta : Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) +
        Complex.exp (-2 * Real.pi * Complex.I * 6 / 9) = -1 := by
      have h1 : Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) =
          Complex.cos (2 * Real.pi / 3) - Complex.sin (2 * Real.pi / 3) * Complex.I := by
        rw [show -2 * Real.pi * Complex.I * 3 / 9 = (-(2 * Real.pi / 3) : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      have h2 : Complex.exp (-2 * Real.pi * Complex.I * 6 / 9) =
          Complex.cos (2 * Real.pi / 3) + Complex.sin (2 * Real.pi / 3) * Complex.I := by
        rw [show -2 * Real.pi * Complex.I * 6 / 9 =
            (2 * Real.pi / 3 : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_mul_I]
      have hcos : Complex.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show (2 * Real.pi / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
      rw [h1, h2]; linear_combination 2 * hcos
    have hD_eq : (599 : ℝ) ^ (3 / 4 : ℝ) = D := rfl
    rw [hD_eq]
    dsimp only [x₁, x₂]
    push_cast
    linear_combination
      (-(4 * (Real.pi : ℂ) * (Real.besselI (3 / 2) (muThree 75 / 3) : ℂ) / (27 * (D : ℂ))) *
        (Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) +
          Complex.exp (-2 * Real.pi * Complex.I * 6 / 9))) * Complex.I_sq +
      (4 * (Real.pi : ℂ) * (Real.besselI (3 / 2) (muThree 75 / 3) : ℂ) / (27 * (D : ℂ))) * hzeta
  have htail_le : ‖(1 / 9 : ℂ) * (2 * Real.pi * Complex.I / (D : ℂ)) *
        ((Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) *
            (sumB 1 3 6 3 (-75) 0 / 6) +
          Complex.exp (-2 * Real.pi * Complex.I * 6 / 9) *
            (sumB 2 3 6 3 (-75) 0 / 6)) *
          (Real.besselI (3 / 2) x₂ : ℂ))‖ ≤
      4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₂ := by
    have hI2_nn : 0 ≤ Real.besselI (3 / 2) x₂ :=
      (Real.besselI_pos (by norm_num) (by linarith only [hx2_lo])).le
    have he3 : ‖Complex.exp (-2 * Real.pi * Complex.I * 3 / 9)‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * 3 / 9 = (((-2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have he6 : ‖Complex.exp (-2 * Real.pi * Complex.I * 6 / 9)‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * 6 / 9 = (((-4 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hsum6 : ‖Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) * (sumB 1 3 6 3 (-75) 0 / 6) +
        Complex.exp (-2 * Real.pi * Complex.I * 6 / 9) * (sumB 2 3 6 3 (-75) 0 / 6)‖ ≤ 2 / 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, he3, he6, one_mul, one_mul, norm_div, norm_div,
        show ‖(6 : ℂ)‖ = 6 by norm_num]
      have hb1 : ‖sumB 1 3 6 3 (-75) 0‖ ≤ 2 := norm_sumB_three_six_le 1 (Or.inl rfl) (-75)
      have hb2 : ‖sumB 2 3 6 3 (-75) 0‖ ≤ 2 := norm_sumB_three_six_le 2 (Or.inr rfl) (-75)
      linarith only [hb1, hb2]
    have hfac1 : ‖(1 / 9 : ℂ)‖ = 1 / 9 := by norm_num
    have hfac2 : ‖2 * (Real.pi : ℂ) * Complex.I / (D : ℂ)‖ = 2 * Real.pi / D := by
      rw [norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos]
    rw [norm_mul, norm_mul, norm_mul, hfac1, hfac2,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI2_nn]
    calc 1 / 9 * (2 * Real.pi / D) *
          (‖Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) * (sumB 1 3 6 3 (-75) 0 / 6) +
            Complex.exp (-2 * Real.pi * Complex.I * 6 / 9) * (sumB 2 3 6 3 (-75) 0 / 6)‖ *
            Real.besselI (3 / 2) x₂)
        ≤ 1 / 9 * (2 * Real.pi / D) * (2 / 3 * Real.besselI (3 / 2) x₂) := by gcongr
      _ = 4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₂ := by ring
  have he_lo : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hI1_lb : (28000 : ℝ) < Real.besselI (3 / 2) x₁ := by
    have hexp_x1 : (284000 : ℝ) < Real.exp x₁ := by
      have hexp12 : (160000 : ℝ) < Real.exp 12 := by
        rw [show Real.exp 12 = (Real.exp 1) ^ 12 by rw [← Real.exp_nat_mul]; norm_num]
        have h12 := pow_lt_pow_left₀ he_lo (by norm_num) (by decide : 12 ≠ 0)
        linarith only [h12, show (160000 : ℝ) < (2.718 : ℝ) ^ 12 by norm_num]
      have hsplit : Real.exp 12 * Real.exp (x₁ - 12) = Real.exp x₁ := by
        rw [← Real.exp_add]; congr 1; ring
      have h18 : (1.8 : ℝ) ≤ Real.exp (x₁ - 12) := by
        linarith only [Real.add_one_le_exp (x₁ - 12), hx1_lo]
      nlinarith only [hexp12, hsplit, h18, Real.exp_pos (x₁ - 12)]
    rw [Real.besselI_three_halves (by linarith only [hx1_lo])]
    have hsq_rad : (0.049 : ℝ) < 2 / (Real.pi * x₁) := by
      rw [lt_div_iff₀ (by nlinarith only [hpi_lo, hx1_lo])]
      nlinarith only [hpi_lo, hpi_hi, hx1_lo, hx1_hi]
    have hsq_lb : (0.22 : ℝ) < Real.sqrt (2 / (Real.pi * x₁)) :=
      Real.lt_sqrt_of_sq_lt (by linarith only [hsq_rad, show (0.22 : ℝ) ^ 2 < 0.049 by norm_num])
    have hcosh_lb : (0.46 : ℝ) * Real.exp x₁ < Real.cosh x₁ - Real.sinh x₁ / x₁ := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have hcoef : (0.92 : ℝ) < 1 - 1 / x₁ := by
        have h125 : (1 / x₁ : ℝ) < 1 / 12.5 :=
          one_div_lt_one_div_of_lt (by norm_num) (by linarith only [hx1_lo])
        linarith only [h125, show (1 / 12.5 : ℝ) = 0.08 by norm_num]
      have h1 := mul_lt_mul_of_pos_right hcoef (Real.exp_pos x₁)
      have h2 : 0 ≤ (1 + 1 / x₁) * Real.exp (-x₁) := by positivity
      have heq : (Real.exp x₁ + Real.exp (-x₁)) / 2 - (Real.exp x₁ - Real.exp (-x₁)) / 2 / x₁ =
          ((1 - 1 / x₁) * Real.exp x₁ + (1 + 1 / x₁) * Real.exp (-x₁)) / 2 := by
        field_simp [(by linarith only [hx1_lo] : x₁ ≠ 0)]; ring
      rw [heq]; linarith only [h1, h2]
    nlinarith only [hsq_lb, hcosh_lb, hexp_x1, Real.exp_pos x₁,
      show (28000 : ℝ) < 0.22 * (0.46 * 284000) by norm_num]
  have hI2_ub : Real.besselI (3 / 2) x₂ < 180 := by
    have hexp_x2 : Real.exp x₂ < 1104 := by
      have hle : Real.exp x₂ ≤ Real.exp 7 := Real.exp_le_exp.mpr (by linarith only [hx2_hi])
      rw [show Real.exp 7 = (Real.exp 1) ^ 7 by rw [← Real.exp_nat_mul]; norm_num] at hle
      have h7 := pow_lt_pow_left₀ he_hi (Real.exp_pos _).le (by decide : 7 ≠ 0)
      linarith only [hle, h7, show (2.72 : ℝ) ^ 7 < 1104 by norm_num]
    have hle := besselI_three_halves_le (by linarith only [hx2_lo] : 0 < x₂)
    have hsq_lb : (6.3 : ℝ) < Real.sqrt (2 * Real.pi * x₂) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith only [hpi_lo, hx2_lo])
    have hdiv : Real.exp x₂ / Real.sqrt (2 * Real.pi * x₂) < 1104 / 6.3 :=
      (div_lt_div_of_pos_right hexp_x2 (by linarith only [hsq_lb])).trans_le
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_lb.le)
    linarith only [hle, hdiv, show (1104 : ℝ) / 6.3 < 180 by norm_num]
  have hG1_lb : (103 : ℝ) < ‖crankThreeG1 1 9 75‖ := by
    have hI1_nn : 0 ≤ Real.besselI (3 / 2) x₁ := by linarith only [hI1_lb]
    have hmain_norm : ‖((-(4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₁) : ℝ) : ℂ)‖ =
        4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₁ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le
      (((-(4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₁) : ℝ) : ℂ))
      (-((1 / 9 : ℂ) * (2 * Real.pi * Complex.I / (D : ℂ)) *
        ((Complex.exp (-2 * Real.pi * Complex.I * 3 / 9) * (sumB 1 3 6 3 (-75) 0 / 6) +
          Complex.exp (-2 * Real.pi * Complex.I * 6 / 9) * (sumB 2 3 6 3 (-75) 0 / 6)) *
          (Real.besselI (3 / 2) x₂ : ℂ))))
    rw [sub_neg_eq_add, ← hG1_split, norm_neg, hmain_norm] at htri
    have hfac_lb : (0.00372 : ℝ) < 4 * Real.pi / (27 * D) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hpi_lo, hD_lt]
    have hdiff : (27820 : ℝ) < Real.besselI (3 / 2) x₁ - Real.besselI (3 / 2) x₂ := by
      linarith only [hI1_lb, hI2_ub]
    have hprod : (103 : ℝ) < 4 * Real.pi / (27 * D) *
        (Real.besselI (3 / 2) x₁ - Real.besselI (3 / 2) x₂) := by
      nlinarith only [hfac_lb, hdiff, show (103 : ℝ) < 0.00372 * 27820 by norm_num]
    linarith only [htri, htail_le, hprod,
      show 4 * Real.pi / (27 * D) * (Real.besselI (3 / 2) x₁ - Real.besselI (3 / 2) x₂) =
        4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₁ -
        4 * Real.pi / (27 * D) * Real.besselI (3 / 2) x₂ by ring]
  have hrhs_ub : 1.0816 * (9 : ℝ) ^ (3 / 2 : ℝ) * (75 : ℝ) ^ (1 / 2 : ℝ) / (8 * (75 : ℝ) - 1) *
      Real.exp x₀ < 35 := by
    have h9 : (9 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hsq75 : (75 : ℝ) ^ (1 / 2 : ℝ) < 8.7 := by
      rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hexp_x0 : Real.exp x₀ < 77 := by
      have hexp4 : Real.exp 4 < 54.8 := by
        rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
        linarith only [pow_lt_pow_left₀ he_hi (Real.exp_pos _).le (by decide : 4 ≠ 0),
          show (2.72 : ℝ) ^ 4 < 54.8 by norm_num]
      have h028 : Real.exp (0.28 : ℝ) < 1.4 := by
        have h1 := Real.add_one_le_exp (-(0.28 : ℝ))
        have hinv : Real.exp (0.28 : ℝ) = (Real.exp (-(0.28 : ℝ)))⁻¹ := by
          rw [Real.exp_neg, inv_inv]
        rw [hinv, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith only [h1, show (1.4 : ℝ)⁻¹ < 0.72 by norm_num]
      have hsplit : Real.exp x₀ ≤ Real.exp 4 * Real.exp (0.28 : ℝ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hx0_hi])
      nlinarith only [hsplit, hexp4, h028, Real.exp_pos (0.28 : ℝ), Real.exp_pos 4]
    rw [h9, h599_eq]
    have hfrac : 1.0816 * 27 * (75 : ℝ) ^ (1 / 2 : ℝ) / 599 < 0.43 := by
      linarith only [hsq75]
    nlinarith only [hfrac, hexp_x0, Real.exp_pos x₀,
      show (0 : ℝ) ≤ 1.0816 * 27 * (75 : ℝ) ^ (1 / 2 : ℝ) / 599 by positivity]
  simpa only [Nat.cast_ofNat] using lt_trans hrhs_ub (by linarith only [hG1_lb])

end Papers.arxiv_2304_06316
