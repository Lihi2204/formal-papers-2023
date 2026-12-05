module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2304_11471.GeneratingSeries

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Analytic Hypergeometric Representations of $U(t)$ and $V(t)$

This module formalizes the analytic representations of the exponential generating series $U(t)$ and
$V(t)$ of Romik's sequences $u(n)$ and $v(n)$ in terms of Gauss's ordinary hypergeometric function
${}_2F_1$ from Section 2 of Krattenthaler and Müller (`arXiv:2304.11471`), under standard Lean
axioms.

## Main declarations

* `ascPochhammer_three_fourths`, `factorial_mul_ascPochhammer_three_halves`,
  `ascPochhammer_one_fourth`, `factorial_mul_ascPochhammer_one_half`: Pochhammer identities
  linking $\Pi_1(n)$ and $\Pi_3(n)$ to hypergeometric coefficients.
* `hasSum_seriesF1_ordinaryHypergeometric`, `hasSum_seriesF3_ordinaryHypergeometric`: convergence
  of the $\Pi_1$ and $\Pi_3$ series to ${}_2F_1(3/4, 3/4; 3/2; 4z)$ and
  ${}_2F_1(1/4, 1/4; 1/2; 4z)$.
* `ordinaryHypergeometric_mul_tsum_seriesU`, `tsum_seriesU_eq_ordinaryHypergeometric`: analytic
  hypergeometric product and quotient identities for $U(t)$ (`\eqref{eq:u-def}`).
* `tsum_seriesV_sq_eq_ordinaryHypergeometric`, `tsum_seriesV_eq_sqrt_ordinaryHypergeometric`:
  analytic squaring and square-root hypergeometric identities for $V(t)$ (`\eqref{eq:v-def}`).

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Section 2):
  * `\eqref{eq:u-def}`: `hasSum_seriesF1_ordinaryHypergeometric`,
    `hasSum_seriesF3_ordinaryHypergeometric`, `ordinaryHypergeometric_mul_tsum_seriesU`,
    `tsum_seriesU_eq_ordinaryHypergeometric`.
  * `\eqref{eq:v-def}`: `tsum_seriesV_sq_eq_ordinaryHypergeometric`,
    `tsum_seriesV_eq_sqrt_ordinaryHypergeometric`.

## Formalization Notes

None.
-/

public section

open scoped Finset Nat PowerSeries

namespace Papers.arxiv_2304_11471

/-- Rational Pochhammer identity $(3/4)_n^2 = \Pi_1(n) / 16^n$. -/
theorem ascPochhammer_three_fourths (n : ℕ) :
    (ascPochhammer ℚ n).eval (3 / 4 : ℚ) ^ 2 = (pi1 n : ℚ) / (16 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, mul_pow, ih, pi1_succ]
    have hsub : ((4 * (n + 1) - 1 : ℕ) : ℚ) = 4 * (n : ℚ) + 3 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Nat.cast_mul, Nat.cast_pow, hsub, pow_succ]
    ring

/-- Rational Pochhammer identity $n! (3/2)_n = (2n + 1)! / 4^n$. -/
theorem factorial_mul_ascPochhammer_three_halves (n : ℕ) :
    (n ! : ℚ) * (ascPochhammer ℚ n).eval (3 / 2 : ℚ) = ((2 * n + 1)! : ℚ) / (4 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, ascPochhammer_succ_eval,
      show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination (n + 1 : ℚ) * ((3 / 2 : ℚ) + n) * ih

/-- Rational Pochhammer identity $(1/4)_n^2 = \Pi_3(n) / 16^n$. -/
theorem ascPochhammer_one_fourth (n : ℕ) :
    (ascPochhammer ℚ n).eval (1 / 4 : ℚ) ^ 2 = (pi3 n : ℚ) / (16 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, mul_pow, ih, pi3_succ]
    have hsub : ((4 * (n + 1) - 3 : ℕ) : ℚ) = 4 * (n : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Nat.cast_mul, Nat.cast_pow, hsub, pow_succ]
    ring

/-- Rational Pochhammer identity $n! (1/2)_n = (2n)! / 4^n$. -/
theorem factorial_mul_ascPochhammer_one_half (n : ℕ) :
    (n ! : ℚ) * (ascPochhammer ℚ n).eval (1 / 2 : ℚ) = ((2 * n)! : ℚ) / (4 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, ascPochhammer_succ_eval,
      show 2 * (n + 1) = (2 * n) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination (n + 1 : ℚ) * ((1 / 2 : ℚ) + n) * ih

private lemma ascPochhammer_eval_ratCast {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (q : ℚ) (j : ℕ) :
    (ascPochhammer 𝕂 j).eval (algebraMap ℚ 𝕂 q) =
      algebraMap ℚ 𝕂 ((ascPochhammer ℚ j).eval q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, map_mul, map_add, map_natCast]

private lemma hypergeometric_term_rat {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] {j : ℕ}
    (a c : ℚ) (P D : ℕ)
    (hnum : (ascPochhammer ℚ j).eval a ^ 2 = (P : ℚ) / (16 : ℚ) ^ j)
    (hden : (j ! : ℚ) * (ascPochhammer ℚ j).eval c = (D ! : ℚ) / (4 : ℚ) ^ j) (z : 𝕂) :
    ordinaryHypergeometricCoefficient (algebraMap ℚ 𝕂 a) (algebraMap ℚ 𝕂 a) (algebraMap ℚ 𝕂 c) j •
        (4 * z) ^ j =
      ((P : 𝕂) / (D ! : 𝕂)) * z ^ j := by
  have h1 := ascPochhammer_eval_ratCast (𝕂 := 𝕂) a j
  have h2 := ascPochhammer_eval_ratCast (𝕂 := 𝕂) c j
  have hq :
      ((j !⁻¹ : ℚ) * (ascPochhammer ℚ j).eval a * (ascPochhammer ℚ j).eval a *
        ((ascPochhammer ℚ j).eval c)⁻¹) * (4 : ℚ) ^ j = (P : ℚ) / (D ! : ℚ) := by
    have hnum' : (ascPochhammer ℚ j).eval a * (ascPochhammer ℚ j).eval a =
        (P : ℚ) / (16 : ℚ) ^ j := by rw [← sq, hnum]
    have h16 : (16 : ℚ) ^ j = (4 : ℚ) ^ j * (4 : ℚ) ^ j := by rw [← mul_pow]; norm_num
    have h4_ne : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    calc
      ((j !⁻¹ : ℚ) * (ascPochhammer ℚ j).eval a * (ascPochhammer ℚ j).eval a *
          ((ascPochhammer ℚ j).eval c)⁻¹) * (4 : ℚ) ^ j
          = ((ascPochhammer ℚ j).eval a * (ascPochhammer ℚ j).eval a) /
              ((j ! : ℚ) * (ascPochhammer ℚ j).eval c) * (4 : ℚ) ^ j := by ring
      _ = ((P : ℚ) / (16 : ℚ) ^ j) / ((D ! : ℚ) / (4 : ℚ) ^ j) * (4 : ℚ) ^ j := by rw [hnum', hden]
      _ = (P : ℚ) / (D ! : ℚ) := by rw [h16]; field_simp
  have hk := congrArg (algebraMap ℚ 𝕂) hq
  simp only [map_mul, map_div₀, map_inv₀, map_pow, map_natCast, map_ofNat] at hk
  rw [ordinaryHypergeometricCoefficient, smul_eq_mul, mul_pow, ← mul_assoc, h1, h2]
  rw [show ((j ! : 𝕂)⁻¹ * algebraMap ℚ 𝕂 ((ascPochhammer ℚ j).eval a) *
      algebraMap ℚ 𝕂 ((ascPochhammer ℚ j).eval a) *
      (algebraMap ℚ 𝕂 ((ascPochhammer ℚ j).eval c))⁻¹ * (4 : 𝕂) ^ j) =
      (P : 𝕂) / (D ! : 𝕂) from hk]

private lemma hypergeometric_term_seriesF1 {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (z : 𝕂) (j : ℕ) :
    ordinaryHypergeometricCoefficient (3 / 4 : 𝕂) (3 / 4) (3 / 2) j • (4 * z) ^ j =
      ((pi1 j : 𝕂) / ((2 * j + 1)! : 𝕂)) * z ^ j := by
  simpa using hypergeometric_term_rat (j := j) (3 / 4) (3 / 2) (pi1 j) (2 * j + 1)
    (ascPochhammer_three_fourths j) (factorial_mul_ascPochhammer_three_halves j) z

private lemma hypergeometric_term_seriesF3 {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (z : 𝕂) (j : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 4 : 𝕂) (1 / 4) (1 / 2) j • (4 * z) ^ j =
      ((pi3 j : 𝕂) / ((2 * j)! : 𝕂)) * z ^ j := by
  simpa using hypergeometric_term_rat (j := j) (1 / 4) (1 / 2) (pi3 j) (2 * j)
    (ascPochhammer_one_fourth j) (factorial_mul_ascPochhammer_one_half j) z

private lemma mem_eball_zero_one_of_norm_lt {𝕂 : Type*} [NormedField 𝕂] {w : 𝕂} (hw : ‖w‖ < 1) :
    w ∈ Metric.eball (0 : 𝕂) 1 := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ENNReal.ofReal_lt_one.mpr hw

/-- Summability of the $\Pi_1$ series to ${}_2F_1(3/4, 3/4; 3/2; 4z)$ for `‖4 * z‖ < 1`. -/
theorem hasSum_seriesF1_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] {z : 𝕂}
    (hz : ‖4 * z‖ < 1) :
    HasSum (fun j : ℕ ↦ ((pi1 j : 𝕂) / ((2 * j + 1)! : 𝕂)) * z ^ j)
      (₂F₁ (3 / 4 : 𝕂) (3 / 4) (3 / 2) (4 * z)) := by
  have h1 := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 (3 / 4 : 𝕂) (3 / 4) (3 / 2)
  have hmem : (4 * z : 𝕂) ∈
      Metric.eball (0 : 𝕂)
        (ordinaryHypergeometricSeries 𝕂 (3 / 4 : 𝕂) (3 / 4) (3 / 2)).radius :=
    Metric.eball_subset_eball h1 (mem_eball_zero_one_of_norm_lt hz)
  have hs := ((ordinaryHypergeometricSeries 𝕂 (3 / 4 : 𝕂) (3 / 4) (3 / 2)).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le h1)).hasSum hmem
  rw [zero_add] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, hypergeometric_term_seriesF1]

/-- Summability of the $\Pi_3$ series to ${}_2F_1(1/4, 1/4; 1/2; 4z)$ for `‖4 * z‖ < 1`. -/
theorem hasSum_seriesF3_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] {z : 𝕂}
    (hz : ‖4 * z‖ < 1) :
    HasSum (fun j : ℕ ↦ ((pi3 j : 𝕂) / ((2 * j)! : 𝕂)) * z ^ j)
      (₂F₁ (1 / 4 : 𝕂) (1 / 4) (1 / 2) (4 * z)) := by
  have h1 := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 (1 / 4 : 𝕂) (1 / 4) (1 / 2)
  have hmem : (4 * z : 𝕂) ∈
      Metric.eball (0 : 𝕂)
        (ordinaryHypergeometricSeries 𝕂 (1 / 4 : 𝕂) (1 / 4) (1 / 2)).radius :=
    Metric.eball_subset_eball h1 (mem_eball_zero_one_of_norm_lt hz)
  have hs := ((ordinaryHypergeometricSeries 𝕂 (1 / 4 : 𝕂) (1 / 4) (1 / 2)).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le h1)).hasSum hmem
  rw [zero_add] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, hypergeometric_term_seriesF3]

private lemma pi1_le_four_pow_mul_factorial (n : ℕ) :
    pi1 n ≤ 4 ^ n * (2 * n + 1)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pi1_succ, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ 4 n]
    have hge : 1 ≤ 4 * (n + 1) := by omega
    have hstep : (4 * (n + 1) - 1) ^ 2 ≤ 4 * ((2 * n + 3) * (2 * n + 2)) := by
      zify [hge]
      nlinarith
    calc
      pi1 n * (4 * (n + 1) - 1) ^ 2
          ≤ (4 ^ n * (2 * n + 1)!) * (4 * ((2 * n + 3) * (2 * n + 2))) :=
            Nat.mul_le_mul ih hstep
      _ = 4 ^ n * 4 * ((2 * n + 2 + 1) * ((2 * n + 1 + 1) * (2 * n + 1)!)) := by ring

private lemma pi3_le_four_pow_mul_factorial (n : ℕ) :
    pi3 n ≤ 4 ^ n * (2 * n)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pi3_succ, show 2 * (n + 1) = (2 * n) + 2 by omega, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ 4 n]
    have hge : 3 ≤ 4 * (n + 1) := by omega
    have hstep : (4 * (n + 1) - 3) ^ 2 ≤ 4 * ((2 * n + 2) * (2 * n + 1)) := by
      zify [hge]
      nlinarith
    calc
      pi3 n * (4 * (n + 1) - 3) ^ 2
          ≤ (4 ^ n * (2 * n)!) * (4 * ((2 * n + 2) * (2 * n + 1))) :=
            Nat.mul_le_mul ih hstep
      _ = 4 ^ n * 4 * ((2 * n + 1 + 1) * ((2 * n + 1) * (2 * n)!)) := by ring

private lemma abs_romikU_le (n : ℕ) :
    |(romikU n : ℝ)| ≤ (8 : ℝ) ^ n * ((2 * n + 1)! : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hrec : (romikU n : ℝ) =
          (pi1 n : ℝ) - ∑ m ∈ Finset.range n,
            ((2 * n + 1).choose (2 * m + 1) : ℝ) * (pi3 (n - m) : ℝ) * (romikU m : ℝ) := by
        exact_mod_cast romikU_eq hn
      have h1 : (pi1 n : ℝ) ≤ (4 : ℝ) ^ n * ((2 * n + 1)! : ℝ) := by
        exact_mod_cast pi1_le_four_pow_mul_factorial n
      have hsum :
          ∑ m ∈ Finset.range n,
            |((2 * n + 1).choose (2 * m + 1) : ℝ) * (pi3 (n - m) : ℝ) * (romikU m : ℝ)| ≤
            ∑ m ∈ Finset.range n, (4 : ℝ) ^ (n - m) * (8 : ℝ) ^ m * ((2 * n + 1)! : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        have hpi3 : (pi3 (n - m) : ℝ) ≤ (4 : ℝ) ^ (n - m) * ((2 * (n - m))! : ℝ) := by
          exact_mod_cast pi3_le_four_pow_mul_factorial (n - m)
        have hu : |(romikU m : ℝ)| ≤ (8 : ℝ) ^ m * ((2 * m + 1)! : ℝ) := ih m hm
        have hch :
            ((2 * n + 1).choose (2 * m + 1) : ℝ) * ((2 * (n - m))! : ℝ) * ((2 * m + 1)! : ℝ) =
              ((2 * n + 1)! : ℝ) := by
          have hnat := Nat.add_choose_mul_factorial_mul_factorial (2 * (n - m)) (2 * m + 1)
          rw [show 2 * (n - m) + (2 * m + 1) = 2 * n + 1 by omega] at hnat
          exact_mod_cast hnat
        calc
          ((2 * n + 1).choose (2 * m + 1) : ℝ) * (pi3 (n - m) : ℝ) * |(romikU m : ℝ)|
              ≤ ((2 * n + 1).choose (2 * m + 1) : ℝ) *
                  ((4 : ℝ) ^ (n - m) * ((2 * (n - m))! : ℝ)) *
                  ((8 : ℝ) ^ m * ((2 * m + 1)! : ℝ)) := by gcongr
          _ = (4 : ℝ) ^ (n - m) * (8 : ℝ) ^ m *
                (((2 * n + 1).choose (2 * m + 1) : ℝ) * ((2 * (n - m))! : ℝ) *
                  ((2 * m + 1)! : ℝ)) := by ring
          _ = (4 : ℝ) ^ (n - m) * (8 : ℝ) ^ m * ((2 * n + 1)! : ℝ) := by rw [hch]
      have hgeom : ∀ k : ℕ, 1 ≤ k →
          (4 : ℝ) ^ k + ∑ m ∈ Finset.range k, (4 : ℝ) ^ (k - m) * (8 : ℝ) ^ m = (8 : ℝ) ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · norm_num
          · rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
            have hshift :
                ∑ m ∈ Finset.range k, (4 : ℝ) ^ (k + 1 - m) * (8 : ℝ) ^ m =
                  4 * ∑ m ∈ Finset.range k, (4 : ℝ) ^ (k - m) * (8 : ℝ) ^ m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [Finset.mem_range] at hm
              rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ']
              ring
            rw [hshift, pow_succ' (4 : ℝ) k]
            linear_combination 4 * ihk hkpos
      calc
        |(romikU n : ℝ)|
            ≤ |(pi1 n : ℝ)| + ∑ m ∈ Finset.range n,
                |((2 * n + 1).choose (2 * m + 1) : ℝ) * (pi3 (n - m) : ℝ) * (romikU m : ℝ)| := by
              rw [hrec]
              exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (4 : ℝ) ^ n * ((2 * n + 1)! : ℝ) +
              ∑ m ∈ Finset.range n, (4 : ℝ) ^ (n - m) * (8 : ℝ) ^ m * ((2 * n + 1)! : ℝ) := by
              rw [Nat.abs_cast]
              exact add_le_add h1 hsum
        _ = ((4 : ℝ) ^ n + ∑ m ∈ Finset.range n, (4 : ℝ) ^ (n - m) * (8 : ℝ) ^ m) *
              ((2 * n + 1)! : ℝ) := by
              rw [← Finset.sum_mul, add_mul]
        _ = (8 : ℝ) ^ n * ((2 * n + 1)! : ℝ) := by rw [hgeom n hn]

private lemma catalan_pos_aux (r : ℕ) : 0 < catalan r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [catalan_succ]
      have h0 : (0 : Fin (r + 1)) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum
        (f := fun i : Fin (r + 1) ↦ catalan i.1 * catalan (r - i.1))
        (fun _ _ ↦ Nat.zero_le _) h0
      have hpos : 0 < catalan 0 * catalan (r - 0) :=
        Nat.mul_pos (ih 0 (Nat.succ_pos r)) (ih (r - 0) (by omega))
      exact lt_of_lt_of_le hpos hle

private lemma catalan_le_four_pow_aux (r : ℕ) : catalan r ≤ 4 ^ r := by
  rw [catalan_eq_centralBinom_div]
  refine (Nat.div_le_self _ _).trans ?_
  have hmem : r ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun k ↦ (2 * r).choose k) (fun _ _ ↦ Nat.zero_le _) hmem
  rw [Nat.sum_range_choose, pow_mul] at hle
  exact hle

private lemma abs_romikV_le (n : ℕ) :
    |(romikV n : ℝ)| ≤ (16 : ℝ) ^ n * ((2 : ℝ) ^ n * ((2 * n)! : ℝ)) := by
  have hcat : ∀ k : ℕ, 1 ≤ k →
      |(romikV k : ℝ)| ≤
        (4 : ℝ) ^ k * (catalan (k - 1) : ℝ) * ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [romikV_one]
        norm_num
      · have hrec : (2 : ℝ) * (romikV k : ℝ) =
            (2 : ℝ) ^ k * (pi3 k : ℝ) - ∑ m ∈ Finset.Ico 1 k,
              ((2 * k).choose (2 * m) : ℝ) * (romikV m : ℝ) * (romikV (k - m) : ℝ) := by
          exact_mod_cast two_mul_romikV (by omega : 0 < k)
        have hpi3 : (pi3 k : ℝ) ≤ (4 : ℝ) ^ k * ((2 * k)! : ℝ) := by
          exact_mod_cast pi3_le_four_pow_mul_factorial k
        have hsum :
            ∑ m ∈ Finset.Ico 1 k,
              |((2 * k).choose (2 * m) : ℝ) * (romikV m : ℝ) * (romikV (k - m) : ℝ)| ≤
              ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * ((4 : ℝ) ^ k * (catalan (k - 1) : ℝ)) := by
          have hterm : ∀ m ∈ Finset.Ico 1 k,
              |((2 * k).choose (2 * m) : ℝ) * (romikV m : ℝ) * (romikV (k - m) : ℝ)| ≤
                (((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * (4 : ℝ) ^ k) *
                  ((catalan (m - 1) : ℝ) * (catalan (k - m - 1) : ℝ)) := by
            intro m hm
            rw [Finset.mem_Ico] at hm
            rw [abs_mul, abs_mul, Nat.abs_cast]
            have hm1 := ih m hm.2 hm.1
            have hm2 := ih (k - m) (by omega) (by omega)
            have hch :
                ((2 * k).choose (2 * m) : ℝ) * ((2 * m)! : ℝ) * ((2 * (k - m))! : ℝ) =
                  ((2 * k)! : ℝ) := by
              have hnat := Nat.add_choose_mul_factorial_mul_factorial (2 * (k - m)) (2 * m)
              rw [show 2 * (k - m) + 2 * m = 2 * k by omega,
                mul_right_comm ((2 * k).choose (2 * m)) ((2 * (k - m))!) ((2 * m)!)] at hnat
              exact_mod_cast hnat
            have h2k : (2 : ℝ) ^ m * (2 : ℝ) ^ (k - m) = (2 : ℝ) ^ k := by
              rw [← pow_add, Nat.add_sub_cancel' hm.2.le]
            have h4k : (4 : ℝ) ^ m * (4 : ℝ) ^ (k - m) = (4 : ℝ) ^ k := by
              rw [← pow_add, Nat.add_sub_cancel' hm.2.le]
            calc
              ((2 * k).choose (2 * m) : ℝ) * |(romikV m : ℝ)| * |(romikV (k - m) : ℝ)|
                  ≤ ((2 * k).choose (2 * m) : ℝ) *
                      ((4 : ℝ) ^ m * (catalan (m - 1) : ℝ) * ((2 : ℝ) ^ m * ((2 * m)! : ℝ))) *
                      ((4 : ℝ) ^ (k - m) * (catalan (k - m - 1) : ℝ) *
                        ((2 : ℝ) ^ (k - m) * ((2 * (k - m))! : ℝ))) := by gcongr
              _ = (((2 : ℝ) ^ m * (2 : ℝ) ^ (k - m)) *
                    (((2 * k).choose (2 * m) : ℝ) * ((2 * m)! : ℝ) * ((2 * (k - m))! : ℝ)) *
                    ((4 : ℝ) ^ m * (4 : ℝ) ^ (k - m))) *
                    ((catalan (m - 1) : ℝ) * (catalan (k - m - 1) : ℝ)) := by ring
              _ = (((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * (4 : ℝ) ^ k) *
                    ((catalan (m - 1) : ℝ) * (catalan (k - m - 1) : ℝ)) := by
                  rw [h2k, hch, h4k]
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          have hcat_sum :
              ∑ m ∈ Finset.Ico 1 k, (catalan (m - 1) : ℝ) * (catalan (k - m - 1) : ℝ) =
                (catalan (k - 1) : ℝ) := by
            obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
            rw [Finset.sum_Ico_eq_sum_range, show r + 2 - 1 = r + 1 by omega, catalan_succ r,
              Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (r - i)) (r + 1)]
            push_cast
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [Nat.add_sub_cancel_left, show r + 2 - (1 + j) - 1 = r - j by omega]
          calc
            ∑ m ∈ Finset.Ico 1 k,
                (((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * (4 : ℝ) ^ k) *
                  ((catalan (m - 1) : ℝ) * (catalan (k - m - 1) : ℝ))
                = (((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * (4 : ℝ) ^ k) *
                    ∑ m ∈ Finset.Ico 1 k, (catalan (m - 1) : ℝ) * (catalan (k - m - 1) : ℝ) :=
                  (Finset.mul_sum _ _ _).symm
            _ = ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * ((4 : ℝ) ^ k * (catalan (k - 1) : ℝ)) := by
                  rw [hcat_sum]
                  ring
        have hcat_pos : (1 : ℝ) ≤ (catalan (k - 1) : ℝ) := by
          exact_mod_cast catalan_pos_aux (k - 1)
        have h2v : (2 : ℝ) * |(romikV k : ℝ)| ≤
            2 * ((4 : ℝ) ^ k * (catalan (k - 1) : ℝ) * ((2 : ℝ) ^ k * ((2 * k)! : ℝ))) := by
          calc
            (2 : ℝ) * |(romikV k : ℝ)| = |(2 : ℝ) * (romikV k : ℝ)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ |(2 : ℝ) ^ k * (pi3 k : ℝ)| + ∑ m ∈ Finset.Ico 1 k,
                  |((2 * k).choose (2 * m) : ℝ) * (romikV m : ℝ) * (romikV (k - m) : ℝ)| := by
                rw [hrec]
                exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
            _ ≤ ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * ((4 : ℝ) ^ k * 1) +
                  ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * ((4 : ℝ) ^ k * (catalan (k - 1) : ℝ)) := by
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), Nat.abs_cast]
                refine add_le_add ?_ hsum
                calc
                  (2 : ℝ) ^ k * (pi3 k : ℝ) ≤ (2 : ℝ) ^ k * ((4 : ℝ) ^ k * ((2 * k)! : ℝ)) := by
                    gcongr
                  _ = ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * ((4 : ℝ) ^ k * 1) := by ring
            _ ≤ ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * ((4 : ℝ) ^ k * (catalan (k - 1) : ℝ)) +
                  ((2 : ℝ) ^ k * ((2 * k)! : ℝ)) * ((4 : ℝ) ^ k * (catalan (k - 1) : ℝ)) := by
                gcongr
            _ = 2 * ((4 : ℝ) ^ k * (catalan (k - 1) : ℝ) *
                  ((2 : ℝ) ^ k * ((2 * k)! : ℝ))) := by
                ring
        linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := hcat n hn
    have h2 : (catalan (n - 1) : ℝ) ≤ (4 : ℝ) ^ (n - 1) := by
      exact_mod_cast catalan_le_four_pow_aux (n - 1)
    have h4 : (4 : ℝ) ^ n * (4 : ℝ) ^ (n - 1) ≤ (16 : ℝ) ^ n := by
      have hle : (4 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
      calc
        (4 : ℝ) ^ n * (4 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ n * (4 : ℝ) ^ n := by gcongr
        _ = (16 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    calc
      |(romikV n : ℝ)|
          ≤ (4 : ℝ) ^ n * (catalan (n - 1) : ℝ) * ((2 : ℝ) ^ n * ((2 * n)! : ℝ)) := h1
      _ ≤ (4 : ℝ) ^ n * (4 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n * ((2 * n)! : ℝ)) := by gcongr
      _ ≤ (16 : ℝ) ^ n * ((2 : ℝ) ^ n * ((2 * n)! : ℝ)) := by gcongr

private lemma norm_intCast_rclike {𝕂 : Type*} [RCLike 𝕂] (z : ℤ) :
    ‖(z : 𝕂)‖ = |(z : ℝ)| := by
  rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal]

private lemma norm_natCast_rclike {𝕂 : Type*} [RCLike 𝕂] (n : ℕ) :
    ‖(n : 𝕂)‖ = (n : ℝ) := by
  rw [← RCLike.ofReal_natCast, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)]

private lemma summable_norm_seriesU_term {𝕂 : Type*} [RCLike 𝕂] {t : 𝕂} (ht : ‖t‖ < 1 / 3) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (seriesU 𝕂) * t ^ n‖ := by
  have hodd :
      Summable fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m + 1) (seriesU 𝕂) * t ^ (2 * m + 1)‖ := by
    have hgeom : Summable fun m : ℕ ↦ ‖t‖ * (8 * ‖t‖ ^ 2) ^ m :=
      (summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg t])).mul_left ‖t‖
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [seriesU_def, coeff_seriesUOf, ite_eq_left (by simp),
      show (2 * m + 1) / 2 = m by omega, norm_mul, norm_div, norm_pow,
      norm_intCast_rclike, norm_natCast_rclike]
    have hfac_pos : (0 : ℝ) < ((2 * m + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hdiv : |(romikU m : ℝ)| / ((2 * m + 1)! : ℝ) ≤ (8 : ℝ) ^ m :=
      (div_le_iff₀ hfac_pos).mpr (abs_romikU_le m)
    calc
      |(romikU m : ℝ)| / ((2 * m + 1)! : ℝ) * ‖t‖ ^ (2 * m + 1)
          ≤ (8 : ℝ) ^ m * ‖t‖ ^ (2 * m + 1) := by gcongr
      _ = ‖t‖ * (8 * ‖t‖ ^ 2) ^ m := by
          rw [pow_succ', pow_mul, mul_pow]
          ring
  have heven : Summable fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m) (seriesU 𝕂) * t ^ (2 * m)‖ := by
    have h0 : (fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m) (seriesU 𝕂) * t ^ (2 * m)‖) = fun _ ↦ 0 := by
      ext m
      rw [seriesU_def, coeff_seriesUOf, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul m)),
        zero_mul, norm_zero]
    rw [h0]
    exact summable_zero
  exact Summable.even_add_odd heven hodd

private lemma summable_norm_seriesF3_term {𝕂 : Type*} [RCLike 𝕂] {t : 𝕂}
    (ht : ‖4 * t ^ 2‖ < 1) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (seriesF3 𝕂) * t ^ n‖ := by
  have h1 := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 (1 / 4 : 𝕂) (1 / 4) (1 / 2)
  have hmem : (4 * t ^ 2 : 𝕂) ∈
      Metric.eball (0 : 𝕂)
        (ordinaryHypergeometricSeries 𝕂 (1 / 4 : 𝕂) (1 / 4) (1 / 2)).radius :=
    Metric.eball_subset_eball h1 (mem_eball_zero_one_of_norm_lt ht)
  have heven : Summable fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m) (seriesF3 𝕂) * t ^ (2 * m)‖ := by
    refine ((ordinaryHypergeometricSeries 𝕂 (1 / 4 : 𝕂) (1 / 4) (1 / 2)).summable_norm_apply
      hmem).congr fun m ↦ ?_
    rw [ordinaryHypergeometricSeries_apply_eq, hypergeometric_term_seriesF3, pow_mul,
      coeff_seriesF3, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  have hodd :
      Summable fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m + 1) (seriesF3 𝕂) * t ^ (2 * m + 1)‖ := by
    have h0 : (fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m + 1) (seriesF3 𝕂) * t ^ (2 * m + 1)‖) =
        fun _ ↦ 0 := by
      ext m
      rw [coeff_seriesF3, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩), zero_mul, norm_zero]
    rw [h0]
    exact summable_zero
  exact Summable.even_add_odd heven hodd

private lemma summable_norm_seriesV_term {𝕂 : Type*} [RCLike 𝕂] {t : 𝕂} (ht : ‖t‖ < 1 / 4) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (seriesV 𝕂) * t ^ n‖ := by
  have heven : Summable fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m) (seriesV 𝕂) * t ^ (2 * m)‖ := by
    have hgeom : Summable fun m : ℕ ↦ (16 * ‖t‖ ^ 2) ^ m :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg t])
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [seriesV_def, coeff_seriesVOf, ite_eq_left (by simp),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2), ← romikV_def, norm_mul, norm_div, norm_pow,
      norm_intCast_rclike, norm_mul, norm_pow, show ‖(2 : 𝕂)‖ = 2 by simp, norm_natCast_rclike]
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ m * ((2 * m)! : ℝ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hdiv : |(romikV m : ℝ)| / ((2 : ℝ) ^ m * ((2 * m)! : ℝ)) ≤ (16 : ℝ) ^ m :=
      (div_le_iff₀ hden_pos).mpr (abs_romikV_le m)
    calc
      |(romikV m : ℝ)| / ((2 : ℝ) ^ m * ((2 * m)! : ℝ)) * ‖t‖ ^ (2 * m)
          ≤ (16 : ℝ) ^ m * ‖t‖ ^ (2 * m) := by gcongr
      _ = (16 * ‖t‖ ^ 2) ^ m := by rw [pow_mul, mul_pow]
  have hodd :
      Summable fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m + 1) (seriesV 𝕂) * t ^ (2 * m + 1)‖ := by
    have h0 : (fun m : ℕ ↦ ‖PowerSeries.coeff (2 * m + 1) (seriesV 𝕂) * t ^ (2 * m + 1)‖) =
        fun _ ↦ 0 := by
      ext m
      rw [seriesV_def, coeff_seriesVOf, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩),
        zero_mul, norm_zero]
    rw [h0]
    exact summable_zero
  exact Summable.even_add_odd heven hodd

private lemma tsum_seq_mul_pow_eq_even {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {t : R} (a : ℕ → R) (hodd : ∀ m : ℕ, a (2 * m + 1) = 0) :
    ∑' n : ℕ, a n * t ^ n = ∑' m : ℕ, a (2 * m) * (t ^ 2) ^ m := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun i j hij ↦ by
    dsimp only at hij
    omega
  have hsupp : Function.support (fun n : ℕ ↦ a n * t ^ n) ⊆ Set.range (fun m : ℕ ↦ 2 * m) := by
    intro n hn
    rw [Function.mem_support] at hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, by dsimp only; omega⟩
    · exact absurd (by rw [hodd m, zero_mul]) hn
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m ↦ ?_
  rw [pow_mul]

private lemma tsum_seq_mul_pow_eq_odd {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {t : R} (a : ℕ → R) (heven : ∀ m : ℕ, a (2 * m) = 0) :
    ∑' n : ℕ, a n * t ^ n = ∑' m : ℕ, a (2 * m + 1) * t ^ (2 * m + 1) := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun i j hij ↦ by
    dsimp only at hij
    omega
  have hsupp :
      Function.support (fun n : ℕ ↦ a n * t ^ n) ⊆ Set.range (fun m : ℕ ↦ 2 * m + 1) := by
    intro n hn
    rw [Function.mem_support] at hn
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (by rw [show m + m = 2 * m by omega, heven m, zero_mul]) hn
    · exact ⟨m, rfl⟩
  exact (hinj.tsum_eq hsupp).symm

/-- Hypergeometric product identity for Romik's $u$-series on `‖t‖ < 1 / 3`:
${}_2F_1(1/4, 1/4; 1/2; 4t^2) \sum_{n \ge 0} \frac{u(n)}{(2n+1)!} t^{2n+1} =
t \, {}_2F_1(3/4, 3/4; 3/2; 4t^2)$. -/
theorem ordinaryHypergeometric_mul_tsum_seriesU {𝕂 : Type*} [RCLike 𝕂] {t : 𝕂}
    (ht : ‖t‖ < 1 / 3) :
    ₂F₁ (1 / 4 : 𝕂) (1 / 4) (1 / 2) (4 * t ^ 2) *
        (∑' n : ℕ, ((romikU n : 𝕂) / ((2 * n + 1)! : 𝕂)) * t ^ (2 * n + 1)) =
      t * ₂F₁ (3 / 4 : 𝕂) (3 / 4) (3 / 2) (4 * t ^ 2) := by
  have h4t2 : ‖4 * t ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, show ‖(4 : 𝕂)‖ = 4 by simp]
    nlinarith [norm_nonneg t]
  have hF3_sum := summable_norm_seriesF3_term (𝕂 := 𝕂) h4t2
  have hU_sum := summable_norm_seriesU_term (𝕂 := 𝕂) ht
  have hF3_eq :
      ₂F₁ (1 / 4 : 𝕂) (1 / 4) (1 / 2) (4 * t ^ 2) =
        ∑' n : ℕ, PowerSeries.coeff n (seriesF3 𝕂) * t ^ n := by
    rw [tsum_seq_mul_pow_eq_even (fun n ↦ PowerSeries.coeff n (seriesF3 𝕂))
      (fun m ↦ by simp [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩])]
    refine (hasSum_seriesF3_ordinaryHypergeometric h4t2).tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
    rw [coeff_seriesF3, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  have hU_eq :
      ∑' n : ℕ, ((romikU n : 𝕂) / ((2 * n + 1)! : 𝕂)) * t ^ (2 * n + 1) =
        ∑' n : ℕ, PowerSeries.coeff n (seriesU 𝕂) * t ^ n := by
    rw [tsum_seq_mul_pow_eq_odd (fun n ↦ PowerSeries.coeff n (seriesU 𝕂))
      (fun m ↦ by simp [seriesU_def, Nat.not_odd_iff_even.mpr (even_two_mul m)])]
    refine tsum_congr fun m ↦ ?_
    rw [seriesU_def, coeff_seriesUOf, ite_eq_left (by simp), show (2 * m + 1) / 2 = m by omega]
  rw [hF3_eq, hU_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF3_sum hU_sum]
  have hcauchy :
      (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (seriesF3 𝕂) * t ^ k) *
            (PowerSeries.coeff (n - k) (seriesU 𝕂) * t ^ (n - k))) =
        ∑' n : ℕ, PowerSeries.coeff n (seriesF1 𝕂) * t ^ n := by
    refine tsum_congr fun n ↦ ?_
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff k (seriesF3 𝕂) * t ^ k) *
          (PowerSeries.coeff (n - k) (seriesU 𝕂) * t ^ (n - k)) =
          (PowerSeries.coeff k (seriesF3 𝕂) * PowerSeries.coeff (n - k) (seriesU 𝕂)) *
            t ^ n := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show (PowerSeries.coeff k (seriesF3 𝕂) * t ^ k) *
          (PowerSeries.coeff (n - k) (seriesU 𝕂) * t ^ (n - k)) =
          (PowerSeries.coeff k (seriesF3 𝕂) * PowerSeries.coeff (n - k) (seriesU 𝕂)) *
            (t ^ k * t ^ (n - k)) by ring, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← coeff_mul_eq_sum_range,
      seriesF3_mul_seriesU]
  rw [hcauchy, tsum_seq_mul_pow_eq_odd (fun n ↦ PowerSeries.coeff n (seriesF1 𝕂))
    (fun m ↦ by simp [Nat.not_odd_iff_even.mpr (even_two_mul m)])]
  have hF1_tsum :
      ∑' m : ℕ, PowerSeries.coeff (2 * m + 1) (seriesF1 𝕂) * t ^ (2 * m + 1) =
        t * ∑' m : ℕ, ((pi1 m : 𝕂) / ((2 * m + 1)! : 𝕂)) * (t ^ 2) ^ m := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [coeff_seriesF1, ite_eq_left (by simp), show (2 * m + 1) / 2 = m by omega,
      pow_succ' t (2 * m), pow_mul t 2 m]
    ring
  rw [hF1_tsum, (hasSum_seriesF1_ordinaryHypergeometric h4t2).tsum_eq]

private lemma one_le_ordinaryHypergeometric_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 ≤ ₂F₁ (1 / 4 : ℝ) (1 / 4) (1 / 2) x := by
  have h4 : ‖4 * (x / 4)‖ < 1 := by
    rw [show 4 * (x / 4) = x by ring, Real.norm_of_nonneg hx0]
    exact hx1
  have hs := hasSum_seriesF3_ordinaryHypergeometric (𝕂 := ℝ) h4
  rw [show 4 * (x / 4) = x by ring] at hs
  have hnonneg : ∀ j : ℕ, 0 ≤ ((pi3 j : ℝ) / ((2 * j)! : ℝ)) * (x / 4) ^ j := fun j ↦ by
    positivity
  have hle := hs.summable.le_tsum 0 (fun j _ ↦ hnonneg j)
  rw [hs.tsum_eq] at hle
  simpa using hle

/-- Real quotient representation of Romik's $u$-series on $|t| < 1 / 3$:
$\sum_{n \ge 0} \frac{u(n)}{(2n+1)!} t^{2n+1} =
t \frac{{}_2F_1(3/4, 3/4; 3/2; 4t^2)}{{}_2F_1(1/4, 1/4; 1/2; 4t^2)}$. -/
theorem tsum_seriesU_eq_ordinaryHypergeometric {t : ℝ} (ht : |t| < 1 / 3) :
    ∑' n : ℕ, ((romikU n : ℝ) / ((2 * n + 1)! : ℝ)) * t ^ (2 * n + 1) =
      t * ₂F₁ (3 / 4 : ℝ) (3 / 4) (3 / 2) (4 * t ^ 2) /
        ₂F₁ (1 / 4 : ℝ) (1 / 4) (1 / 2) (4 * t ^ 2) := by
  have hmul := ordinaryHypergeometric_mul_tsum_seriesU (𝕂 := ℝ) (by simpa using ht)
  have hpos : 0 < ₂F₁ (1 / 4 : ℝ) (1 / 4) (1 / 2) (4 * t ^ 2) := by
    have h1 := one_le_ordinaryHypergeometric_real (x := 4 * t ^ 2) (by positivity)
      (by nlinarith [abs_lt.mp ht])
    linarith
  rw [eq_div_iff hpos.ne', mul_comm]
  exact hmul

/-- Squaring identity for Romik's $v$-series on `‖t‖ < 1 / 4`:
$\left(\sum_{n \ge 0} \frac{v(n)}{2^n (2n)!} t^{2n}\right)^2 =
{}_2F_1(1/4, 1/4; 1/2; 4t^2)$. -/
theorem tsum_seriesV_sq_eq_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] {t : 𝕂}
    (ht : ‖t‖ < 1 / 4) :
    (∑' n : ℕ, ((romikV n : 𝕂) / ((2 : 𝕂) ^ n * ((2 * n)! : 𝕂))) * t ^ (2 * n)) ^ 2 =
      ₂F₁ (1 / 4 : 𝕂) (1 / 4) (1 / 2) (4 * t ^ 2) := by
  have h4t2 : ‖4 * t ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, show ‖(4 : 𝕂)‖ = 4 by simp]
    nlinarith [norm_nonneg t]
  have hV_sum := summable_norm_seriesV_term (𝕂 := 𝕂) ht
  have hV_eq :
      ∑' n : ℕ, ((romikV n : 𝕂) / ((2 : 𝕂) ^ n * ((2 * n)! : 𝕂))) * t ^ (2 * n) =
        ∑' n : ℕ, PowerSeries.coeff n (seriesV 𝕂) * t ^ n := by
    rw [tsum_seq_mul_pow_eq_even (fun n ↦ PowerSeries.coeff n (seriesV 𝕂))
      (fun m ↦ by simp [seriesV_def, Nat.not_even_iff_odd.mpr ⟨m, rfl⟩])]
    refine tsum_congr fun m ↦ ?_
    rw [seriesV_def, coeff_seriesVOf, ite_eq_left (even_two_mul m),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2), ← romikV_def, pow_mul]
  rw [hV_eq, sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hV_sum hV_sum]
  have hcauchy :
      (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (seriesV 𝕂) * t ^ k) *
            (PowerSeries.coeff (n - k) (seriesV 𝕂) * t ^ (n - k))) =
        ∑' n : ℕ, PowerSeries.coeff n (seriesF3 𝕂) * t ^ n := by
    refine tsum_congr fun n ↦ ?_
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (PowerSeries.coeff k (seriesV 𝕂) * t ^ k) *
          (PowerSeries.coeff (n - k) (seriesV 𝕂) * t ^ (n - k)) =
          (PowerSeries.coeff k (seriesV 𝕂) * PowerSeries.coeff (n - k) (seriesV 𝕂)) *
            t ^ n := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show (PowerSeries.coeff k (seriesV 𝕂) * t ^ k) *
          (PowerSeries.coeff (n - k) (seriesV 𝕂) * t ^ (n - k)) =
          (PowerSeries.coeff k (seriesV 𝕂) * PowerSeries.coeff (n - k) (seriesV 𝕂)) *
            (t ^ k * t ^ (n - k)) by ring, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hk)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← coeff_mul_eq_sum_range,
      ← sq, seriesV_sq_eq_seriesF3]
  rw [hcauchy, tsum_seq_mul_pow_eq_even (fun n ↦ PowerSeries.coeff n (seriesF3 𝕂))
    (fun m ↦ by simp [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩])]
  have hF3_tsum :
      ∑' m : ℕ, PowerSeries.coeff (2 * m) (seriesF3 𝕂) * (t ^ 2) ^ m =
        ∑' m : ℕ, ((pi3 m : 𝕂) / ((2 * m)! : 𝕂)) * (t ^ 2) ^ m := by
    refine tsum_congr fun m ↦ ?_
    rw [coeff_seriesF3, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  rw [hF3_tsum, (hasSum_seriesF3_ordinaryHypergeometric h4t2).tsum_eq]

/-- Square-root identity for Romik's $v$-series on $|t| < 1 / 4$:
$\sum_{n \ge 0} \frac{v(n)}{2^n (2n)!} t^{2n} = \sqrt{{}_2F_1(1/4, 1/4; 1/2; 4t^2)}$. -/
theorem tsum_seriesV_eq_sqrt_ordinaryHypergeometric {t : ℝ} (ht : |t| < 1 / 4) :
    ∑' n : ℕ, ((romikV n : ℝ) / ((2 : ℝ) ^ n * ((2 * n)! : ℝ))) * t ^ (2 * n) =
      Real.sqrt (₂F₁ (1 / 4 : ℝ) (1 / 4) (1 / 2) (4 * t ^ 2)) := by
  let S : ℝ → ℝ := fun u ↦
    ∑' n : ℕ, ((romikV n : ℝ) / ((2 : ℝ) ^ n * ((2 * n)! : ℝ))) * u ^ (2 * n)
  change S t = Real.sqrt (₂F₁ (1 / 4 : ℝ) (1 / 4) (1 / 2) (4 * t ^ 2))
  have hS_sq : ∀ u ∈ Metric.ball (0 : ℝ) (1 / 4),
      S u ^ 2 = ₂F₁ (1 / 4 : ℝ) (1 / 4) (1 / 2) (4 * u ^ 2) := fun u hu ↦
    tsum_seriesV_sq_eq_ordinaryHypergeometric (𝕂 := ℝ) (by simpa using hu)
  have hS_cont : ContinuousOn S (Metric.ball (0 : ℝ) (1 / 4)) := by
    rw [Metric.isOpen_ball.continuousOn_iff]
    intro u₀ hu₀
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu₀
    let r : ℝ := (|u₀| + 1 / 4) / 2
    have hr_pos : 0 < r := by
      dsimp only [r]
      linarith [abs_nonneg u₀]
    have hr_lt : r < 1 / 4 := by
      dsimp only [r]
      linarith
    have hcont_on : ContinuousOn S (Metric.closedBall (0 : ℝ) r) := by
      refine continuousOn_tsum (fun n ↦ ?_)
        (summable_geometric_of_lt_one (r := 16 * r ^ 2) (by positivity) (by nlinarith))
        fun n u hu ↦ ?_
      · fun_prop
      · rw [Metric.mem_closedBall, dist_zero_right] at hu
        rw [norm_mul, norm_div, norm_pow,
          show ‖(2 : ℝ) ^ n * (((2 * n)! : ℕ) : ℝ)‖ = (2 : ℝ) ^ n * ((2 * n)! : ℝ) by simp]
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n * ((2 * n)! : ℝ) :=
          mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
        have hdiv : ‖(romikV n : ℝ)‖ / ((2 : ℝ) ^ n * ((2 * n)! : ℝ)) ≤ (16 : ℝ) ^ n :=
          (div_le_iff₀ hden_pos).mpr (by simpa using abs_romikV_le n)
        have hpow : ‖u‖ ^ (2 * n) ≤ r ^ (2 * n) :=
          pow_le_pow_left₀ (norm_nonneg u) hu (2 * n)
        calc
          ‖(romikV n : ℝ)‖ / ((2 : ℝ) ^ n * ((2 * n)! : ℝ)) * ‖u‖ ^ (2 * n)
              ≤ (16 : ℝ) ^ n * r ^ (2 * n) := mul_le_mul hdiv hpow (by positivity) (by positivity)
          _ = (16 * r ^ 2) ^ n := by rw [pow_mul, mul_pow]
    have hnhds : Metric.closedBall (0 : ℝ) r ∈ nhds u₀ :=
      Metric.closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        dsimp only [r]
        linarith)
    exact hcont_on.continuousAt hnhds
  have hS_nonneg : 0 ≤ S t := by
    by_contra! hneg
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 4) := Metric.mem_ball_self (by norm_num)
    have ht_mem : t ∈ Metric.ball (0 : ℝ) (1 / 4) := by simpa using ht
    have hS0 : S 0 = 1 := by
      dsimp only [S]
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
      simp
    have hmem_icc : (0 : ℝ) ∈ Set.Icc (S t) (S 0) :=
      Set.mem_Icc.mpr ⟨hneg.le, by linarith⟩
    have hivt := (convex_ball (0 : ℝ) (1 / 4)).isPreconnected.intermediate_value ht_mem h0_mem
      hS_cont hmem_icc
    obtain ⟨c, hc_mem, hc_zero⟩ := hivt
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc_mem
    have h1 := one_le_ordinaryHypergeometric_real (x := 4 * c ^ 2) (by positivity)
      (by nlinarith [abs_lt.mp hc_mem])
    have hsq := hS_sq c (by simpa using hc_mem)
    rw [hc_zero, zero_pow two_ne_zero] at hsq
    linarith
  rw [← hS_sq t (by simpa using ht), Real.sqrt_sq hS_nonneg]

end Papers.arxiv_2304_11471

end
