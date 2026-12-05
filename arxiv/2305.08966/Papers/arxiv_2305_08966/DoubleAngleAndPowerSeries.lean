module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andie Burazin, Veselin Jungić, Miroslav
   Lovrić, "On a Class of Integrals related to Wallis Integrals", arXiv:2305.08966 (v1),
   https://arxiv.org/abs/2305.08966. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2305_08966.RecurrenceAndClosedForms
public import Papers.arxiv_2305_08966.SawtoothAndWallis

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Binomial

/-!
# Double-Angle Relations, Binomial Identities, and Power Series for Wallis Integrals

This module formalizes the double-angle weighted cosine integral identities, half-angle binomial
expansions, and half-integer power series representations for $I_k$, $J_k$, and $W_k$ from
*On a Class of Integrals related to Wallis Integrals* (`arXiv:2305.08966v1`) by Andie Burazin,
Veselin Jungić, and Miroslav Lovrić, under standard Lean axioms.

## Main results

- `Papers.«arxiv-2305.08966».I_zero_eq_J_zero`, `Papers.«arxiv-2305.08966».J_zero`,
  `Papers.«arxiv-2305.08966».J_eq_I_add_W`, `Papers.«arxiv-2305.08966».J_even`,
  `Papers.«arxiv-2305.08966».J_even_eq_doubleFactorial`,
  `Papers.«arxiv-2305.08966».I_even_eq_J_sub`,
  `Papers.«arxiv-2305.08966».I_six`, `Papers.«arxiv-2305.08966».I_eight`,
  `Papers.«arxiv-2305.08966».I_even_eq_J_mul_centralBinom`, and
  `Papers.«arxiv-2305.08966».J_odd`: identities relating
  $J_k = \int_0^{\pi/2} x \cos^k(2x) \, dx$ to $I_k$ and $W_k$, together with explicit evaluations.
- `Papers.«arxiv-2305.08966».integral_cos_pow_zero_two_pi_of_even` and
  `Papers.«arxiv-2305.08966».J_even_eq_average_cos_pow`: interpretation of $J_{2n}$ as
  $\frac{\pi^2}{8}$ times the average value of $\cos^{2n} x$ over $[0, 2\pi]$.
- `Papers.«arxiv-2305.08966».cos_pow_eq_of_even`,
  `Papers.«arxiv-2305.08966».cos_two_mul_pow_eq`,
  `Papers.«arxiv-2305.08966».I_two_mul_eq_sum_J`, and explicit Pascal-triangle evaluations
  `Papers.«arxiv-2305.08966».I_two_eq_half_J_sum` through
  `Papers.«arxiv-2305.08966».I_eight_eq_sixteenth_J_sum`.
- `Papers.«arxiv-2305.08966».hasSum_J_two_mul_mul_pow`,
  `Papers.«arxiv-2305.08966».inv_sqrt_one_sub_eq_tsum_J`,
  `Papers.«arxiv-2305.08966».hasSum_doubleFactorial_odd_div_even_mul_pow`,
  `Papers.«arxiv-2305.08966».inv_sqrt_one_sub_eq_tsum_doubleFactorial`,
  `Papers.«arxiv-2305.08966».iteratedDeriv_inv_sqrt_one_sub_zero`,
  `Papers.«arxiv-2305.08966».J_two_mul_ne_iteratedDeriv_inv_sqrt_one_sub`, and
  `Papers.«arxiv-2305.08966».J_two_mul_eq_pi_sq_div_eight_factorial_mul_iteratedDeriv`:
  power series for $(1 - x)^{-1/2}$ in terms of $J_{2n}$ and double factorials, together with
  the Maclaurin derivative counterexample and exact factorial-rescaled formula.
- `Papers.«arxiv-2305.08966».hasSum_W_two_mul_mul_pow` and
  `Papers.«arxiv-2305.08966».inv_sqrt_one_sub_eq_tsum_W`: power series for $(1 - x)^{-1/2}$ in
  terms of $W_{2n}$.
- `Papers.«arxiv-2305.08966».hasSum_ringChoose_neg_three_halves_mul_neg_pow`,
  `Papers.«arxiv-2305.08966».one_sub_rpow_neg_three_halves_eq_tsum_ringChoose`,
  `Papers.«arxiv-2305.08966».one_sub_rpow_neg_three_halves_eq_tsum_doubleFactorial`,
  `Papers.«arxiv-2305.08966».hasSum_inv_W_two_mul_add_one_mul_pow`, and
  `Papers.«arxiv-2305.08966».one_sub_rpow_neg_three_halves_eq_tsum_inv_W`: power series for
  $(1 - x)^{-3/2}$ via generalized binomial coefficients, double factorials, and $1 / W_{2n+1}$.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2305_08966

/-! ### Relating $I_k$, $J_k$, and $W_k$ -/

/-- Base case coincidence $I_0 = J_0$. -/
theorem I_zero_eq_J_zero : I 0 = J 0 := by
  rw [I_def, J_def]
  simp only [pow_zero, mul_one]

/-- Base case $J_0 = \frac{1}{8} \pi^2$. -/
@[simp]
theorem J_zero : J 0 = (1 / 8 : ℝ) * Real.pi ^ 2 := by
  rw [← I_zero_eq_J_zero, I_zero]

/-- General identity expressing $J_k$ in terms of $I_k$ and $W_k$ for all $k \in \mathbb{N}$. -/
theorem J_eq_I_add_W (k : ℕ) :
    J k = (1 / 4 : ℝ) * (I k + (-1 : ℝ) ^ (k + 1) * I k + (-1 : ℝ) ^ k * Real.pi * W k) := by
  rw [J_def]
  have hhalf : (∫ x in (0 : ℝ)..(Real.pi / 2), x * (Real.cos (2 * x)) ^ k) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(Real.pi / 2), (2 * x) * (Real.cos (2 * x)) ^ k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hcomp : (∫ x in (0 : ℝ)..(Real.pi / 2), (2 * x) * (Real.cos (2 * x)) ^ k) =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..Real.pi, u * (Real.cos u) ^ k := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ u * (Real.cos u) ^ k) (by norm_num : (2 : ℝ) ≠ 0)
      (a := 0) (b := Real.pi / 2)
    rw [mul_zero, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    simpa [one_div] using h
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ u * (Real.cos u) ^ k)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun u : ℝ ↦ u * (Real.cos u) ^ k).intervalIntegrable
      0 (Real.pi / 2)
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u * (Real.cos u) ^ k)
      MeasureTheory.volume (Real.pi / 2) Real.pi :=
    (by fun_prop : Continuous fun u : ℝ ↦ u * (Real.cos u) ^ k).intervalIntegrable
      (Real.pi / 2) Real.pi
  have hsplit : (∫ u in (0 : ℝ)..Real.pi, u * (Real.cos u) ^ k) =
      I k + ∫ u in (Real.pi / 2)..Real.pi, u * (Real.cos u) ^ k := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, I_def]
  have hreflect : (∫ u in (Real.pi / 2)..Real.pi, u * (Real.cos u) ^ k) =
      (-1 : ℝ) ^ (k + 1) * I k + (-1 : ℝ) ^ k * Real.pi * W k := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u * (Real.cos u) ^ k) Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    rw [← hsub]
    have hpoint : (fun x : ℝ ↦ (Real.pi - x) * (Real.cos (Real.pi - x)) ^ k) =
        fun x : ℝ ↦
          ((-1 : ℝ) ^ (k + 1)) * (x * (Real.cos x) ^ k) +
            ((-1 : ℝ) ^ k * Real.pi) * (Real.cos x) ^ k := by
      ext x
      rw [Real.cos_pi_sub, neg_eq_neg_one_mul, mul_pow, pow_succ]
      ring
    have ha : IntervalIntegrable (fun x : ℝ ↦ ((-1 : ℝ) ^ (k + 1)) * (x * (Real.cos x) ^ k))
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
    have hb : IntervalIntegrable (fun x : ℝ ↦ ((-1 : ℝ) ^ k * Real.pi) * (Real.cos x) ^ k)
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 2)
    rw [hpoint, intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, I_def, W_def]
  rw [hhalf, hcomp, hsplit, hreflect]
  ring

/-- Expression $J_{2n} = \frac{\pi}{4} W_{2n}$ for even indices. -/
theorem J_two_mul (n : ℕ) : J (2 * n) = (Real.pi / 4) * W (2 * n) := by
  rw [J_eq_I_add_W (2 * n), (odd_two_mul_add_one n).neg_one_pow, (even_two_mul n).neg_one_pow]
  ring

/-- Double-factorial closed form $J_{2n} = \frac{(2n-1)!!}{(2n)!!} \frac{\pi^2}{8}$. -/
theorem J_two_mul_eq_doubleFactorial (n : ℕ) :
    J (2 * n) =
      ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)) *
        (Real.pi ^ 2 / 8) := by
  rw [J_two_mul n, W_two_mul n]
  ring

/-- Expression $J_k = \frac{\pi}{4} W_k$ whenever $k$ is even. -/
theorem J_even {k : ℕ} (hk : Even k) : J k = (Real.pi / 4) * W k := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk
  exact J_two_mul n

/-- Double-factorial closed form for $J_k$ when $k \ge 2$ is even. -/
theorem J_even_eq_doubleFactorial {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    J k =
      ((Nat.doubleFactorial (k - 1) : ℝ) / (Nat.doubleFactorial k : ℝ)) *
        (Real.pi ^ 2 / 8) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨n, hn⟩ := even_iff_exists_two_mul.mp hk_even
  have hm : 2 + m = 2 * n := hn
  rw [hm]
  exact J_two_mul_eq_doubleFactorial n

/-- Closed-form difference expressing $I_{2n}$ in terms of $J_{2n}$ for $n \ge 1$. -/
theorem I_two_mul_eq_J_sub {n : ℕ} (hn : 1 ≤ n) :
    I (2 * n) =
      J (2 * n) -
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (4 * (Nat.doubleFactorial (2 * n) : ℝ))) *
          ∑ j ∈ Finset.Icc 1 n,
            (1 / (j : ℝ) ^ 2) *
              ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ)) := by
  rw [I_two_mul_eq_doubleFactorial hn, J_two_mul_eq_doubleFactorial n]
  ring

/-- Closed-form difference expressing $I_k$ in terms of $J_k$ when $k \ge 2$ is even. -/
theorem I_even_eq_J_sub {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    I k =
      J k -
        ((Nat.doubleFactorial (k - 1) : ℝ) / (4 * (Nat.doubleFactorial k : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (k / 2),
            (1 / (j : ℝ) ^ 2) *
              ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ)) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  have hn : 1 ≤ n := by omega
  rw [Nat.mul_div_right n zero_lt_two]
  exact I_two_mul_eq_J_sub hn

private lemma doubleFactorial_small_vals :
    Nat.doubleFactorial 1 = 1 ∧ Nat.doubleFactorial 2 = 2 ∧
      Nat.doubleFactorial 3 = 3 ∧ Nat.doubleFactorial 4 = 8 ∧
      Nat.doubleFactorial 5 = 15 ∧ Nat.doubleFactorial 6 = 48 ∧
      Nat.doubleFactorial 7 = 105 ∧ Nat.doubleFactorial 8 = 384 := by
  decide

/-- Explicit evaluation $J_2 = \frac{1}{16} \pi^2$. -/
theorem J_two : J 2 = (1 / 16 : ℝ) * Real.pi ^ 2 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, J_two_mul_eq_doubleFactorial 1]
  norm_num [doubleFactorial_small_vals]
  ring

/-- Explicit relation $I_2 = J_2 - \frac{1}{4}$. -/
theorem I_two_eq_J_two : I 2 = J 2 - 1 / 4 := by
  have h := I_two_mul_eq_J_sub (n := 1) (by omega)
  norm_num [Finset.sum_Icc_succ_top, doubleFactorial_small_vals] at h
  exact h

/-- Explicit evaluation $J_4 = \frac{3}{64} \pi^2$. -/
theorem J_four : J 4 = (3 / 64 : ℝ) * Real.pi ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, J_two_mul_eq_doubleFactorial 2]
  norm_num [doubleFactorial_small_vals]
  ring

/-- Explicit relation $I_4 = J_4 - \frac{1}{4}$. -/
theorem I_four_eq_J_four : I 4 = J 4 - 1 / 4 := by
  have h := I_two_mul_eq_J_sub (n := 2) (by omega)
  norm_num [Finset.sum_Icc_succ_top, doubleFactorial_small_vals] at h
  exact h

/-- Explicit evaluation $J_6 = \frac{5}{128} \pi^2$. -/
theorem J_six : J 6 = (5 / 128 : ℝ) * Real.pi ^ 2 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, J_two_mul_eq_doubleFactorial 3]
  norm_num [doubleFactorial_small_vals]
  ring

/-- Explicit relation $I_6 = J_6 - \frac{17}{72}$. -/
theorem I_six_eq_J_six : I 6 = J 6 - 17 / 72 := by
  have h := I_two_mul_eq_J_sub (n := 3) (by omega)
  norm_num [Finset.sum_Icc_succ_top, doubleFactorial_small_vals] at h
  exact h

/-- Explicit evaluation $I_6 = -\frac{17}{72} + \frac{5}{128} \pi^2$. -/
theorem I_six : I 6 = -(17 / 72 : ℝ) + (5 / 128 : ℝ) * Real.pi ^ 2 := by
  rw [I_six_eq_J_six, J_six]
  ring

/-- Explicit evaluation $J_8 = \frac{35}{1024} \pi^2$. -/
theorem J_eight : J 8 = (35 / 1024 : ℝ) * Real.pi ^ 2 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, J_two_mul_eq_doubleFactorial 4]
  norm_num [doubleFactorial_small_vals]
  ring

/-- Explicit relation $I_8 = J_8 - \frac{2}{9}$. -/
theorem I_eight_eq_J_eight : I 8 = J 8 - 2 / 9 := by
  have h := I_two_mul_eq_J_sub (n := 4) (by omega)
  norm_num [Finset.sum_Icc_succ_top, doubleFactorial_small_vals] at h
  exact h

/-- Explicit evaluation $I_8 = -\frac{2}{9} + \frac{35}{1024} \pi^2$. -/
theorem I_eight : I 8 = -(2 / 9 : ℝ) + (35 / 1024 : ℝ) * Real.pi ^ 2 := by
  rw [I_eight_eq_J_eight, J_eight]
  ring

/-- Central-binomial factored formula for $I_{2n}$ in terms of $J_{2n}$ for $n \ge 1$. -/
theorem I_two_mul_eq_J_mul_centralBinom {n : ℕ} (hn : 1 ≤ n) :
    I (2 * n) =
      J (2 * n) *
        (1 -
          (2 / Real.pi ^ 2) *
            ∑ j ∈ Finset.Icc 1 n,
              (2 ^ (2 * j) : ℝ) / ((j : ℝ) ^ 2 * (Nat.choose (2 * j) j : ℝ))) := by
  rw [I_two_mul_eq_J_sub hn, J_two_mul_eq_doubleFactorial n]
  have hsum :
      (∑ j ∈ Finset.Icc 1 n,
        (1 / (j : ℝ) ^ 2) *
          ((Nat.doubleFactorial (2 * j) : ℝ) / (Nat.doubleFactorial (2 * j - 1) : ℝ))) =
        ∑ j ∈ Finset.Icc 1 n,
          (2 ^ (2 * j) : ℝ) / ((j : ℝ) ^ 2 * (Nat.choose (2 * j) j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [doubleFactorial_even_div_odd_eq_centralBinom j]
    ring
  rw [hsum]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Central-binomial factored formula for $I_k$ in terms of $J_k$ when $k \ge 2$ is even. -/
theorem I_even_eq_J_mul_centralBinom {k : ℕ} (hk_even : Even k) (hk : 2 ≤ k) :
    I k =
      J k *
        (1 -
          (2 / Real.pi ^ 2) *
            ∑ j ∈ Finset.Icc 1 (k / 2),
              (2 ^ (2 * j) : ℝ) / ((j : ℝ) ^ 2 * (Nat.choose (2 * j) j : ℝ))) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk_even
  have hn : 1 ≤ n := by omega
  rw [Nat.mul_div_right n zero_lt_two]
  exact I_two_mul_eq_J_mul_centralBinom hn

/-- Symmetry relation $\int_0^{2\pi} \cos^k x \, dx = 4 W_k$ for even $k \in \mathbb{N}$. -/
theorem integral_cos_pow_zero_two_pi_of_even {k : ℕ} (hk : Even k) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (Real.cos x) ^ k) = 4 * W k := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (Real.cos x) ^ k)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos x) ^ k).intervalIntegrable 0 (Real.pi / 2)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (Real.cos x) ^ k)
      MeasureTheory.volume (Real.pi / 2) Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos x) ^ k).intervalIntegrable
      (Real.pi / 2) Real.pi
  have hhalf : (∫ x in (0 : ℝ)..Real.pi, (Real.cos x) ^ k) = 2 * W k := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, W_def]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ (Real.cos x) ^ k) Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    have hcongr : (∫ x in (0 : ℝ)..(Real.pi / 2), (Real.cos (Real.pi - x)) ^ k) =
        ∫ x in (0 : ℝ)..(Real.pi / 2), (Real.cos x) ^ k := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Real.cos_pi_sub, hk.neg_pow]
    rw [← hsub, hcongr]
    ring
  have hint3 : IntervalIntegrable (fun x : ℝ ↦ (Real.cos x) ^ k)
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos x) ^ k).intervalIntegrable 0 Real.pi
  have hint4 : IntervalIntegrable (fun x : ℝ ↦ (Real.cos x) ^ k)
      MeasureTheory.volume Real.pi (2 * Real.pi) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.cos x) ^ k).intervalIntegrable
      Real.pi (2 * Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint3 hint4, hhalf]
  have hadd := intervalIntegral.integral_comp_add_left
    (fun x : ℝ ↦ (Real.cos x) ^ k) Real.pi (a := 0) (b := Real.pi)
  rw [add_zero, ← two_mul] at hadd
  have hcongr2 : (∫ x in (0 : ℝ)..Real.pi, (Real.cos (Real.pi + x)) ^ k) =
      ∫ x in (0 : ℝ)..Real.pi, (Real.cos x) ^ k := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [add_comm Real.pi x, Real.cos_add_pi, hk.neg_pow]
  rw [← hadd, hcongr2, hhalf]
  ring

/-- Average-value interpretation of $J_k$ for even $k \in \mathbb{N}$:
$J_k = \frac{\pi^2}{8} \cdot \frac{1}{2\pi} \int_0^{2\pi} \cos^k x \, dx$. -/
theorem J_even_eq_average_cos_pow {k : ℕ} (hk : Even k) :
    J k =
      (Real.pi ^ 2 / 8) *
        ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (Real.cos x) ^ k) := by
  rw [J_even hk, integral_cos_pow_zero_two_pi_of_even hk]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Relation $J_k = \frac{1}{4}(2 I_k - \pi W_k)$ for odd $k \in \mathbb{N}$. -/
theorem J_odd {k : ℕ} (hk : Odd k) :
    J k = (1 / 4 : ℝ) * (2 * I k - Real.pi * W k) := by
  rw [J_eq_I_add_W k, (hk.add_one).neg_one_pow, hk.neg_one_pow]
  ring

/-- Double-factorial relation $J_k = \frac{1}{2} I_k - \frac{(k-1)!!}{k!!} \frac{\pi}{4}$ for
odd $k \ge 1$. -/
theorem J_odd_eq_doubleFactorial {k : ℕ} (hk_odd : Odd k) (hk : 1 ≤ k) :
    J k =
      (1 / 2 : ℝ) * I k -
        ((Nat.doubleFactorial (k - 1) : ℝ) / (Nat.doubleFactorial k : ℝ)) * (Real.pi / 4) := by
  rw [J_odd hk_odd, W_odd hk_odd hk]
  ring

/-- Double-factorial relation for $J_{2n+1}$ in terms of $I_{2n+1}$. -/
theorem J_two_mul_add_one (n : ℕ) :
    J (2 * n + 1) =
      (1 / 2 : ℝ) * I (2 * n + 1) -
        ((Nat.doubleFactorial (2 * n) : ℝ) / (Nat.doubleFactorial (2 * n + 1) : ℝ)) *
          (Real.pi / 4) := by
  simpa [Nat.add_sub_cancel] using
    J_odd_eq_doubleFactorial (odd_two_mul_add_one n) (by omega)

/-! ### Half-angle binomial identity relating $I_{2n}$ and $J_i$ -/

/-- Half-angle power identity $\cos^{2n} x = \frac{1}{2^n} (1 + \cos(2x))^n$. -/
theorem cos_two_mul_pow_eq (n : ℕ) (x : ℝ) :
    (Real.cos x) ^ (2 * n) = (1 / (2 : ℝ) ^ n) * (1 + Real.cos (2 * x)) ^ n := by
  have hsq : Real.cos x ^ 2 = (1 / 2 : ℝ) * (1 + Real.cos (2 * x)) := by
    rw [Real.cos_two_mul]
    ring
  rw [pow_mul, hsq, mul_pow, one_div, inv_pow]
  ring

/-- Half-angle power identity $\cos^k x = \frac{1}{2^{k/2}} (1 + \cos(2x))^{k/2}$ for even
$k \in \mathbb{N}$. -/
theorem cos_pow_eq_of_even {k : ℕ} (hk : Even k) (x : ℝ) :
    (Real.cos x) ^ k = (1 / (2 : ℝ) ^ (k / 2)) * (1 + Real.cos (2 * x)) ^ (k / 2) := by
  obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.mp hk
  rw [Nat.mul_div_right n zero_lt_two]
  exact cos_two_mul_pow_eq n x

/-- Pascal-triangle expansion $I_{2n} = \frac{1}{2^n} \sum_{i=0}^n \binom{n}{i} J_i$. -/
theorem I_two_mul_eq_sum_J (n : ℕ) :
    I (2 * n) =
      (1 / (2 : ℝ) ^ n) *
        ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * J i := by
  rw [I_def]
  have hpoint : ∀ x : ℝ,
      x * (Real.cos x) ^ (2 * n) =
        ∑ i ∈ Finset.range (n + 1),
          ((1 / (2 : ℝ) ^ n) * (Nat.choose n i : ℝ)) * (x * (Real.cos (2 * x)) ^ i) := by
    intro x
    rw [cos_two_mul_pow_eq n x]
    have hbin : (1 + Real.cos (2 * x)) ^ n =
        ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * (Real.cos (2 * x)) ^ i := by
      rw [add_comm 1 (Real.cos (2 * x)), add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hbin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, J_def]
    ring
  · intro i _
    exact (by fun_prop : Continuous fun x : ℝ ↦
      ((1 / (2 : ℝ) ^ n) * (Nat.choose n i : ℝ)) *
        (x * (Real.cos (2 * x)) ^ i)).intervalIntegrable 0 (Real.pi / 2)

/-- Explicit Pascal-triangle relation $I_2 = \frac{1}{2}(J_0 + J_1)$. -/
theorem I_two_eq_half_J_sum : I 2 = (1 / 2 : ℝ) * (J 0 + J 1) := by
  have h := I_two_mul_eq_sum_J 1
  norm_num [-J_zero, Finset.sum_range_succ, Nat.choose] at h
  rw [h]

/-- Explicit Pascal-triangle relation $I_4 = \frac{1}{4}(J_0 + 2 J_1 + J_2)$. -/
theorem I_four_eq_quarter_J_sum : I 4 = (1 / 4 : ℝ) * (J 0 + 2 * J 1 + J 2) := by
  have h := I_two_mul_eq_sum_J 2
  norm_num [-J_zero, Finset.sum_range_succ, Nat.choose] at h
  rw [h]

/-- Explicit Pascal-triangle relation $I_6 = \frac{1}{8}(J_0 + 3 J_1 + 3 J_2 + J_3)$. -/
theorem I_six_eq_eighth_J_sum : I 6 = (1 / 8 : ℝ) * (J 0 + 3 * J 1 + 3 * J 2 + J 3) := by
  have h := I_two_mul_eq_sum_J 3
  norm_num [-J_zero, Finset.sum_range_succ, Nat.choose] at h
  rw [h]

/-- Explicit Pascal-triangle relation $I_8 = \frac{1}{16}(J_0 + 4 J_1 + 6 J_2 + 4 J_3 + J_4)$. -/
theorem I_eight_eq_sixteenth_J_sum :
    I 8 = (1 / 16 : ℝ) * (J 0 + 4 * J 1 + 6 * J 2 + 4 * J 3 + J 4) := by
  have h := I_two_mul_eq_sum_J 4
  norm_num [-J_zero, Finset.sum_range_succ, Nat.choose] at h
  rw [h]

/-! ### Power series for $J_{2n}$, Maclaurin derivative counterexample, and repair -/

private lemma doubleFactorial_odd_div_even_eq_centralBinomHalf (n : ℕ) :
    (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ) =
      Real.centralBinomHalf n := by
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  have h := doubleFactorial_even_div_odd_eq_centralBinom n
  have hne1 : (Nat.doubleFactorial (2 * n) : ℝ) ≠ 0 := by positivity
  have hne2 : (Nat.doubleFactorial (2 * n - 1) : ℝ) ≠ 0 := by positivity
  have hne3 : (Nat.choose (2 * n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hpow : (4 : ℝ) ^ n = (2 ^ (2 * n) : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [hpow, div_eq_div_iff hne1 (by positivity)]
  rw [div_eq_div_iff hne2 hne3] at h
  linarith

/-- Generalized binomial representation $J_{2n} = (-1)^n \binom{-1/2}{n} \frac{\pi^2}{8}$. -/
theorem J_two_mul_eq_ringChoose (n : ℕ) :
    J (2 * n) = (-1 : ℝ) ^ n * Ring.choose (-1 / 2 : ℝ) n * (Real.pi ^ 2 / 8) := by
  rw [J_two_mul_eq_doubleFactorial n, doubleFactorial_odd_div_even_eq_centralBinomHalf n,
    Real.centralBinomHalf_eq_neg_one_pow_mul_choose n]

private lemma one_sub_rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : |x| < 1) :
    (1 - x) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow, one_div]

/-- Power series $\sum_{n=0}^{\infty} \frac{8}{\pi^2} J_{2n} x^n = \frac{1}{\sqrt{1 - x}}$ on
$(-1, 1)$ in `HasSum` form. -/
theorem hasSum_J_two_mul_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (8 / Real.pi ^ 2) * J (2 * n) * x ^ n) (1 / Real.sqrt (1 - x)) := by
  rw [← one_sub_rpow_neg_half_eq_inv_sqrt hx]
  refine (Real.hasSum_centralBinomHalf_mul_pow hx).congr_fun fun n ↦ ?_
  rw [J_two_mul_eq_ringChoose n, ← Real.centralBinomHalf_eq_neg_one_pow_mul_choose n]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Power series identity $\frac{1}{\sqrt{1 - x}} = \frac{8}{\pi^2} \sum_{n=0}^{\infty} J_{2n} x^n$
for $|x| < 1$. -/
theorem inv_sqrt_one_sub_eq_tsum_J {x : ℝ} (hx : |x| < 1) :
    1 / Real.sqrt (1 - x) = (8 / Real.pi ^ 2) * ∑' n : ℕ, J (2 * n) * x ^ n := by
  have h := (hasSum_J_two_mul_mul_pow hx).tsum_eq
  have hmul : (∑' n : ℕ, (8 / Real.pi ^ 2) * J (2 * n) * x ^ n) =
      (8 / Real.pi ^ 2) * ∑' n : ℕ, J (2 * n) * x ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [← hmul, h]

/-- Power series $\sum_{n=0}^{\infty} \frac{(2n-1)!!}{(2n)!!} x^n = \frac{1}{\sqrt{1 - x}}$ on
$(-1, 1)$ in `HasSum` form. -/
theorem hasSum_doubleFactorial_odd_div_even_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)) * x ^ n)
      (1 / Real.sqrt (1 - x)) := by
  rw [← one_sub_rpow_neg_half_eq_inv_sqrt hx]
  refine (Real.hasSum_centralBinomHalf_mul_pow hx).congr_fun fun n ↦ ?_
  rw [doubleFactorial_odd_div_even_eq_centralBinomHalf n]

/-- Power series identity
$\frac{1}{\sqrt{1 - x}} = \sum_{n=0}^{\infty} \frac{(2n-1)!!}{(2n)!!} x^n$ for $|x| < 1$. -/
theorem inv_sqrt_one_sub_eq_tsum_doubleFactorial {x : ℝ} (hx : |x| < 1) :
    1 / Real.sqrt (1 - x) =
      ∑' n : ℕ,
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)) * x ^ n :=
  (hasSum_doubleFactorial_odd_div_even_mul_pow hx).tsum_eq.symm

/-- Exact $n$-th Maclaurin derivative of $x \mapsto \frac{1}{\sqrt{1 - x}}$ at $x = 0$:
$\left.\frac{d^n}{dx^n}(1 - x)^{-1/2}\right|_{x=0} = n! \frac{(2n-1)!!}{(2n)!!}$. -/
theorem iteratedDeriv_inv_sqrt_one_sub_zero (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ 1 / Real.sqrt (1 - x)) 0 =
      (Nat.factorial n : ℝ) *
        ((Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)) := by
  have hball : HasFPowerSeriesOnBall (fun x : ℝ ↦ 1 / Real.sqrt (1 - x))
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ Ring.choose (1 / 2 + (m : ℝ) - 1) m) 0 1 := by
    refine (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).congr ?_
    intro x _
    dsimp only
    rw [← Real.sqrt_eq_rpow (1 - x)]
  have hsmul := (hball.factorial_smul 1 n).symm
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hsmul
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, one_pow, one_mul] at hsmul
  rw [hsmul, doubleFactorial_odd_div_even_eq_centralBinomHalf n,
    Real.centralBinomHalf_eq_choose_sub_one_half n]
  congr 2
  ring

/-- Counterexample to the unrescaled Maclaurin derivative formula for $J_{2n}$:
for every $n \in \mathbb{N}$, $J_{2n} \ne \left.\frac{d^n}{dx^n}(1 - x)^{-1/2}\right|_{x=0}$. -/
theorem J_two_mul_ne_iteratedDeriv_inv_sqrt_one_sub (n : ℕ) :
    J (2 * n) ≠ iteratedDeriv n (fun x : ℝ ↦ 1 / Real.sqrt (1 - x)) 0 := by
  rw [J_two_mul_eq_doubleFactorial n, iteratedDeriv_inv_sqrt_one_sub_zero n]
  set r : ℝ := (Nat.doubleFactorial (2 * n - 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)
  have hr : 0 < r := by positivity
  intro heq
  have hpi_fact : Real.pi ^ 2 / 8 = (Nat.factorial n : ℝ) := by
    have hmul : (Real.pi ^ 2 / 8) * r = (Nat.factorial n : ℝ) * r := by
      linarith
    exact mul_right_cancel₀ hr.ne' hmul
  rcases le_or_gt n 1 with hn1 | hn2
  · have hfact : (Nat.factorial n : ℝ) = 1 := by
      interval_cases n <;> simp
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  · have hfact : (2 : ℝ) ≤ (Nat.factorial n : ℝ) := by
      exact_mod_cast le_trans hn2 (Nat.self_le_factorial n)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
    linarith

/-- Explicit $n = 0$ counterexample $J_0 \ne \left.(1 - x)^{-1/2}\right|_{x=0}$. -/
theorem J_zero_ne_iteratedDeriv_zero :
    J 0 ≠ iteratedDeriv 0 (fun x : ℝ ↦ 1 / Real.sqrt (1 - x)) 0 := by
  simpa using J_two_mul_ne_iteratedDeriv_inv_sqrt_one_sub 0

/-- Explicit $n = 1$ counterexample $J_2 \ne \left.\frac{d}{dx}(1 - x)^{-1/2}\right|_{x=0}$. -/
theorem J_two_ne_iteratedDeriv_one :
    J 2 ≠ iteratedDeriv 1 (fun x : ℝ ↦ 1 / Real.sqrt (1 - x)) 0 := by
  simpa using J_two_mul_ne_iteratedDeriv_inv_sqrt_one_sub 1

/-- Repaired Maclaurin derivative formula for $J_{2n}$:
$J_{2n} = \frac{\pi^2}{8 n!} \left.\frac{d^n}{dx^n}(1 - x)^{-1/2}\right|_{x=0}$. -/
theorem J_two_mul_eq_pi_sq_div_eight_factorial_mul_iteratedDeriv (n : ℕ) :
    J (2 * n) =
      (Real.pi ^ 2 / (8 * (Nat.factorial n : ℝ))) *
        iteratedDeriv n (fun x : ℝ ↦ 1 / Real.sqrt (1 - x)) 0 := by
  rw [J_two_mul_eq_doubleFactorial n, iteratedDeriv_inv_sqrt_one_sub_zero n]
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-! ### Power series for even Wallis integrals $W_{2n}$ -/

/-- Generalized binomial representation $W_{2n} = \frac{\pi}{2} (-1)^n \binom{-1/2}{n}$. -/
theorem W_two_mul_eq_ringChoose (n : ℕ) :
    W (2 * n) = (Real.pi / 2) * ((-1 : ℝ) ^ n * Ring.choose (-1 / 2 : ℝ) n) := by
  rw [W_two_mul n, doubleFactorial_odd_div_even_eq_centralBinomHalf n,
    Real.centralBinomHalf_eq_neg_one_pow_mul_choose n]
  ring

/-- Power series $\sum_{n=0}^{\infty} \frac{2}{\pi} W_{2n} x^n = \frac{1}{\sqrt{1 - x}}$ on
$(-1, 1)$ in `HasSum` form. -/
theorem hasSum_W_two_mul_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (2 / Real.pi) * W (2 * n) * x ^ n) (1 / Real.sqrt (1 - x)) := by
  rw [← one_sub_rpow_neg_half_eq_inv_sqrt hx]
  refine (Real.hasSum_centralBinomHalf_mul_pow hx).congr_fun fun n ↦ ?_
  rw [W_two_mul_eq_ringChoose n, ← Real.centralBinomHalf_eq_neg_one_pow_mul_choose n]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Power series identity $\frac{1}{\sqrt{1 - x}} = \frac{2}{\pi} \sum_{n=0}^{\infty} W_{2n} x^n$
for $|x| < 1$. -/
theorem inv_sqrt_one_sub_eq_tsum_W {x : ℝ} (hx : |x| < 1) :
    1 / Real.sqrt (1 - x) = (2 / Real.pi) * ∑' n : ℕ, W (2 * n) * x ^ n := by
  have h := (hasSum_W_two_mul_mul_pow hx).tsum_eq
  have hmul : (∑' n : ℕ, (2 / Real.pi) * W (2 * n) * x ^ n) =
      (2 / Real.pi) * ∑' n : ℕ, W (2 * n) * x ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [← hmul, h]

/-! ### Power series for reciprocals of odd Wallis integrals $1 / W_{2n+1}$ -/

/-- Double-factorial formula $\frac{1}{W_{2n+1}} = \frac{(2n+1)!!}{(2n)!!}$. -/
theorem inv_W_two_mul_add_one_eq_doubleFactorial (n : ℕ) :
    1 / W (2 * n + 1) =
      (Nat.doubleFactorial (2 * n + 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ) := by
  rw [W_two_mul_add_one n, one_div_div]

private lemma choose_real_succ (a : ℝ) (m : ℕ) :
    Ring.choose a (m + 1) = (a - (m : ℝ)) / ((m : ℝ) + 1) * Ring.choose a m := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one, Nat.factorial_succ]
  push_cast
  simp only [smul_eq_mul]
  field_simp

/-- Generalized binomial identity
$\binom{-3/2}{n} (-1)^n = \frac{(2n+1)!!}{(2n)!!}$. -/
theorem ringChoose_neg_three_halves_mul_neg_one_pow (n : ℕ) :
    Ring.choose (-3 / 2 : ℝ) n * (-1 : ℝ) ^ n =
      (Nat.doubleFactorial (2 * n + 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [choose_real_succ, pow_succ]
    have hm : (n : ℝ) + 1 ≠ 0 := by positivity
    have hmul :
        (((-3 / 2 : ℝ) - (n : ℝ)) / ((n : ℝ) + 1) * Ring.choose (-3 / 2 : ℝ) n) *
            ((-1 : ℝ) ^ n * -1) =
          ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2)) *
            (Ring.choose (-3 / 2 : ℝ) n * (-1 : ℝ) ^ n) := by
      field_simp
      ring
    rw [hmul, ih]
    have hnum : (2 * (n + 1) + 1)‼ = (2 * n + 3) * (2 * n + 1)‼ := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring,
        Nat.doubleFactorial_add_two (2 * n + 1)]
    have hden : (2 * (n + 1))‼ = (2 * n + 2) * (2 * n)‼ := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.doubleFactorial_add_two (2 * n)]
    rw [hnum, hden]
    push_cast
    field_simp

/-- Generalized binomial representation $\binom{-3/2}{n} (-1)^n = \frac{1}{W_{2n+1}}$. -/
theorem ringChoose_neg_three_halves_mul_neg_one_pow_eq_inv_W (n : ℕ) :
    Ring.choose (-3 / 2 : ℝ) n * (-1 : ℝ) ^ n = 1 / W (2 * n + 1) := by
  rw [ringChoose_neg_three_halves_mul_neg_one_pow n, inv_W_two_mul_add_one_eq_doubleFactorial n]

/-- Power series $\sum_{n=0}^{\infty} \frac{1}{W_{2n+1}} x^n = (1 - x)^{-3/2}$ on $(-1, 1)$ in
`HasSum` form. -/
theorem hasSum_inv_W_two_mul_add_one_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (1 / W (2 * n + 1)) * x ^ n) ((1 - x) ^ (-3 / 2 : ℝ)) := by
  have hnonneg : 0 ≤ 1 - x := sub_nonneg.mpr (abs_lt.mp hx).2.le
  have hrpow : 1 / (1 - x) ^ (3 / 2 : ℝ) = (1 - x) ^ (-3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hnonneg, one_div]
  rw [← hrpow]
  refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 3 / 2) hx).congr_fun
    fun n ↦ ?_
  have hneg : Ring.choose (-3 / 2 : ℝ) n = (-1 : ℝ) ^ n * Ring.multichoose (3 / 2 : ℝ) n := by
    simpa [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Units.smul_def, zsmul_eq_mul,
      Int.cast_negOnePow_natCast] using Ring.choose_neg' (3 / 2 : ℝ) n
  have hmc : Ring.multichoose (3 / 2 : ℝ) n =
      Ring.choose (-3 / 2 : ℝ) n * (-1 : ℝ) ^ n := by
    rw [hneg]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (Ring.multichoose (3 / 2 : ℝ) n) * (-hsq)
  rw [hmc, ringChoose_neg_three_halves_mul_neg_one_pow_eq_inv_W n]

/-- Power series identity $(1 - x)^{-3/2} = \sum_{n=0}^{\infty} \frac{1}{W_{2n+1}} x^n$ for
$|x| < 1$. -/
theorem one_sub_rpow_neg_three_halves_eq_tsum_inv_W {x : ℝ} (hx : |x| < 1) :
    (1 - x) ^ (-3 / 2 : ℝ) = ∑' n : ℕ, (1 / W (2 * n + 1)) * x ^ n :=
  (hasSum_inv_W_two_mul_add_one_mul_pow hx).tsum_eq.symm

/-- Power series $\sum_{n=0}^{\infty} \binom{-3/2}{n} (-x)^n = (1 - x)^{-3/2}$ on $(-1, 1)$ in
`HasSum` form. -/
theorem hasSum_ringChoose_neg_three_halves_mul_neg_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (-3 / 2 : ℝ) n * (-x) ^ n) ((1 - x) ^ (-3 / 2 : ℝ)) := by
  refine (hasSum_inv_W_two_mul_add_one_mul_pow hx).congr_fun fun n ↦ ?_
  rw [← ringChoose_neg_three_halves_mul_neg_one_pow_eq_inv_W n, neg_eq_neg_one_mul x, mul_pow]
  ring

/-- Power series identity $(1 - x)^{-3/2} = \sum_{n=0}^{\infty} \binom{-3/2}{n} (-x)^n$ for
$|x| < 1$. -/
theorem one_sub_rpow_neg_three_halves_eq_tsum_ringChoose {x : ℝ} (hx : |x| < 1) :
    (1 - x) ^ (-3 / 2 : ℝ) = ∑' n : ℕ, Ring.choose (-3 / 2 : ℝ) n * (-x) ^ n :=
  (hasSum_ringChoose_neg_three_halves_mul_neg_pow hx).tsum_eq.symm

/-- Power series identity
$(1 - x)^{-3/2} = \sum_{n=0}^{\infty} \frac{(2n+1)!!}{(2n)!!} x^n$ for $|x| < 1$. -/
theorem one_sub_rpow_neg_three_halves_eq_tsum_doubleFactorial {x : ℝ} (hx : |x| < 1) :
    (1 - x) ^ (-3 / 2 : ℝ) =
      ∑' n : ℕ,
        ((Nat.doubleFactorial (2 * n + 1) : ℝ) / (Nat.doubleFactorial (2 * n) : ℝ)) * x ^ n := by
  rw [one_sub_rpow_neg_three_halves_eq_tsum_inv_W hx]
  refine tsum_congr fun n ↦ ?_
  rw [inv_W_two_mul_add_one_eq_doubleFactorial n]

end Papers.arxiv_2305_08966
