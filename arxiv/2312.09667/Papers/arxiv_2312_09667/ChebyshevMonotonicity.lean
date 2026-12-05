module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Thea Kosche, Ping Liu, "Exponentially localised interface eigenmodes
   in finite chains of resonators", arXiv:2312.09667 (v1), https://arxiv.org/abs/2312.09667.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09667.SpectralGapLocalisation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Chebyshev Positivity, Identities, and Monotonicity (Lemma 5.2)

This module formalizes Section 5.2 Lemma 5.2 of arXiv:2312.09667v1 under standard Lean axioms,
together with counterexamples for the Section 5.2 errata recorded in
`README.md#formalization-notes`:

- Chebyshev positivity outside `(-1, 1)`: `k + 1 ≤ U_k(x)` for `1 ≤ x` and
  `k + 1 ≤ (-1)^k U_k(x)` for `x ≤ -1` (strict for `1 ≤ k`, `1 < |x|`).
- Derivative identity `(5.9)` (`(X² - 1) U_k' = (k + 1) T_{k+1} - X U_k`) and product identity
  `(5.10)` (`2 T_l U_n = U_{l+n} + U_{n-l}` and its two-branch piecewise form).
- Derivative negativity `(5.8)`–`(5.11)` and separate strict decrease of `U_{k - 1}(x) / U_k(x)`
  on `[1, +∞)` and `(-∞, -1]` for `1 ≤ k`, together with its range `(-k / (k + 1), 0)` on
  `(-∞, -1)`.
- Counterexamples refuting the literal claim for `k = 0` (`U_{-1} / U_0 = 0`) and across the
  disconnected union `(-∞, -1) ∪ (1, +∞)` (`-2 < 2` with `-1/4 < 1/4` for `k = 1`).
-/

public section

namespace Papers.arxiv_2312_09667

open Polynomial

private theorem chebyshevU_neg_eval (k : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-x) =
      (-1 : ℝ) ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x := by
  simp [Polynomial.Chebyshev.U_eval_neg]

private theorem chebyshevU_diff_gt_one_of_one_lt {x : ℝ} (hx : 1 < x) (k : ℕ) :
    (1 : ℝ) < (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x -
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x ∧
      (k : ℝ) + 1 ≤ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero,
      eval_mul, eval_ofNat, eval_X, eval_one]
    exact ⟨by linarith, le_rfl⟩
  | succ k ih =>
    have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.U_add_two ℝ (k : ℤ))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
    have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    have hk2_cast : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 := by push_cast; ring
    rw [hk2_cast, hk_cast]
    have hk1_pos : (0 : ℝ) < (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x := by
      linarith [ih.1, ih.2]
    have hstep : (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 2)).eval x -
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x =
        ((Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x -
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) +
          2 * (x - 1) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x := by
      linarith
    have hprod : 0 < 2 * (x - 1) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x := by nlinarith
    exact ⟨by linarith, by push_cast; linarith⟩

/-- For `1 ≤ x` and `k : ℕ`, `k + 1 ≤ U_k(x)`. -/
theorem chebyshevU_ge_add_one_of_one_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (k : ℝ) + 1 ≤ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp [Polynomial.Chebyshev.U_eval_one]
  · exact (chebyshevU_diff_gt_one_of_one_lt hgt k).2

/-- For `1 < x` and `1 ≤ k`, `k + 1 < U_k(x)`. -/
theorem chebyshevU_gt_add_one_of_one_lt {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 < x) :
    (k : ℝ) + 1 < (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := chebyshevU_diff_gt_one_of_one_lt hx m
  have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  rw [hcast]; push_cast; linarith

/-- For `x ≤ -1` and `k : ℕ`, `k + 1 ≤ (-1)^k U_k(x)` (strict when `1 ≤ k` and `x < -1`). -/
theorem chebyshevU_neg_sign_ge_add_one_of_le_neg_one (k : ℕ) {x : ℝ} (hx : x ≤ -1) :
    (k : ℝ) + 1 ≤ (-1 : ℝ) ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x ∧
      (1 ≤ k → x < -1 →
        (k : ℝ) + 1 < (-1 : ℝ) ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) := by
  have hneg : 1 ≤ -x := by linarith
  have hev := chebyshevU_neg_eval k (-x)
  rw [neg_neg] at hev
  have hmul : (-1 : ℝ) ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x =
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-x) := by
    rw [hev, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]
  rw [hmul]
  exact ⟨chebyshevU_ge_add_one_of_one_le k hneg, fun hk hlt ↦
    chebyshevU_gt_add_one_of_one_lt hk (by linarith)⟩

/-- For `1 ≤ |x|` and `k : ℕ`, `U_k(x) ≠ 0`. -/
theorem chebyshevU_ne_zero_of_one_le_abs (k : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x ≠ 0 := by
  rcases le_abs.mp hx with hpos | hneg
  · exact ((by positivity : (0 : ℝ) < (k : ℝ) + 1).trans_le
      (chebyshevU_ge_add_one_of_one_le k hpos)).ne'
  · have hge := (chebyshevU_neg_sign_ge_add_one_of_le_neg_one k (by linarith)).1
    intro h0; rw [h0, mul_zero] at hge; linarith

/-- Derivative identity `T_n' = n * U_{n - 1}` in `ℝ[X]` for all `n : ℕ`. -/
theorem derivative_chebyshevT (n : ℕ) :
    derivative (Polynomial.Chebyshev.T ℝ (n : ℤ)) =
      (n : ℝ) • Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Polynomial.Chebyshev.T_zero]
    · simp [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_zero]
    · have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hk2 : ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have ih0 := ih k (by omega)
      have ih1 := ih (k + 1) (by omega)
      rw [hk1] at ih1
      have hU_rel : Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1) =
          X * Polynomial.Chebyshev.U ℝ (k : ℤ) -
            Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) := by
        have h1 := Polynomial.Chebyshev.U_add_one ℝ (k : ℤ)
        have h2 := Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℝ (k : ℤ)
        linear_combination h1 - h2
      rw [hk2, Polynomial.Chebyshev.T_add_two, derivative_sub, derivative_mul, derivative_mul,
        derivative_ofNat, zero_mul, zero_add, derivative_X, mul_one, ih1, ih0,
        show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring,
        Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℝ (k : ℤ), hU_rel]
      simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

/-- Derivative identity `(5.9)` in `ℝ[X]`: `(X² - 1) * U_k' = (k + 1) * T_{k+1} - X * U_k`. -/
theorem sq_sub_one_mul_derivative_chebyshevU (k : ℕ) :
    (X ^ 2 - 1) * derivative (Polynomial.Chebyshev.U ℝ (k : ℤ)) =
      C ((k : ℝ) + 1) * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) -
        X * Polynomial.Chebyshev.U ℝ (k : ℤ) := by
  have hrel := congrArg derivative (Polynomial.Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T ℝ (k : ℤ))
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
  have hd1 := derivative_chebyshevT (k + 1)
  have hd2 := derivative_chebyshevT (k + 2)
  rw [hk1, show (k : ℤ) + 1 - 1 = (k : ℤ) by ring] at hd1
  rw [hk2, show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring] at hd2
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_sq, derivative_X,
    zero_sub, one_mul, hd1, hd2, Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℝ (k : ℤ)] at hrel
  have hre : (1 - X ^ 2) * derivative (Polynomial.Chebyshev.U ℝ (k : ℤ)) =
      -(C ((k : ℝ) + 1) * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1) -
        X * Polynomial.Chebyshev.U ℝ (k : ℤ)) := by
    simp only [Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      map_add, map_one, map_ofNat] at hrel ⊢
    linear_combination hrel
  linear_combination -hre

/-- Chebyshev product identity `(5.10)` in `ℝ[X]`: `2 * T_l * U_n = U_{l+n} + U_{n-l}` for all
`l, n : ℤ`, recovering both branches of `(5.10)` via `U_{-1} = 0` and `U_{-k-2} = -U_k`. -/
theorem two_mul_chebyshevT_mul_chebyshevU (l n : ℤ) :
    2 * Polynomial.Chebyshev.T ℝ l * Polynomial.Chebyshev.U ℝ n =
      Polynomial.Chebyshev.U ℝ (l + n) + Polynomial.Chebyshev.U ℝ (n - l) := by
  induction l using Polynomial.Chebyshev.induct' with
  | zero => simp [Polynomial.Chebyshev.T_zero, two_mul]
  | one =>
    rw [Polynomial.Chebyshev.T_one, add_comm (1 : ℤ) n, Polynomial.Chebyshev.U_add_one]; ring
  | add_two k ih1 ih0 =>
    rw [Polynomial.Chebyshev.T_add_two, show 2 * (2 * X * Polynomial.Chebyshev.T ℝ (↑k + 1) -
        Polynomial.Chebyshev.T ℝ (k : ℤ)) * Polynomial.Chebyshev.U ℝ n =
      2 * X * (2 * Polynomial.Chebyshev.T ℝ (↑k + 1) * Polynomial.Chebyshev.U ℝ n) -
        2 * Polynomial.Chebyshev.T ℝ (k : ℤ) * Polynomial.Chebyshev.U ℝ n by ring,
      ih1, ih0, show (k : ℤ) + 2 + n = ((k : ℤ) + 1 + n) + 1 by ring,
      show n - ((k : ℤ) + 2) = (n - ((k : ℤ) + 1)) - 1 by ring,
      Polynomial.Chebyshev.U_add_one ℝ ((k : ℤ) + 1 + n),
      Polynomial.Chebyshev.U_sub_one ℝ (n - ((k : ℤ) + 1))]
    rw [show (k : ℤ) + 1 + n - 1 = (k : ℤ) + n by ring,
      show n - ((k : ℤ) + 1) + 1 = n - (k : ℤ) by ring]
    ring
  | neg m ih =>
    rw [Polynomial.Chebyshev.T_neg, ih, add_comm (-m) n, sub_neg_eq_add, add_comm n m,
      sub_eq_add_neg, add_comm (Polynomial.Chebyshev.U ℝ (n + -m))]

/-- Piecewise form `(5.10)` matching both index regimes `l - 1 ≤ n` and `n ≤ l - 2`. -/
theorem chebyshevT_mul_chebyshevU_cases (l n : ℤ) :
    Polynomial.Chebyshev.T ℝ l * Polynomial.Chebyshev.U ℝ n =
      if l - 1 ≤ n then
        (1 / 2 : ℝ) •
          (Polynomial.Chebyshev.U ℝ (l + n) + Polynomial.Chebyshev.U ℝ (n - l))
      else
        (1 / 2 : ℝ) •
          (Polynomial.Chebyshev.U ℝ (l + n) - Polynomial.Chebyshev.U ℝ (l - n - 2)) := by
  have h := two_mul_chebyshevT_mul_chebyshevU l n
  have hhalf : (C (1 / 2 : ℝ) : ℝ[X]) * 2 = 1 := by
    rw [← C_ofNat, ← map_mul]
    norm_num
  split_ifs with hle
  · rw [Polynomial.smul_eq_C_mul, ← h, ← mul_assoc, ← mul_assoc, hhalf, one_mul]
  · have hneg : Polynomial.Chebyshev.U ℝ (n - l) =
        -Polynomial.Chebyshev.U ℝ (l - n - 2) := by
      have h0 := Polynomial.Chebyshev.U_neg_sub_two ℝ (l - n - 2)
      rwa [show -(l - n - 2) - 2 = n - l by ring] at h0
    rw [Polynomial.smul_eq_C_mul, sub_eq_add_neg, ← hneg, ← h, ← mul_assoc, ← mul_assoc, hhalf,
      one_mul]

/-- Derivative formula `(5.8)`–`(5.11)` for `U_{k - 1}(x) / U_k(x)` at `1 < |x|` and `1 ≤ k`,
together with strict negativity `-(U_{2k}(x) - (2k + 1)) / (2 (x² - 1) U_k(x)²) < 0`. -/
theorem chebyshevU_ratio_hasDerivAt_neg {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 < |x|) :
    let d := -((Polynomial.Chebyshev.U ℝ ((2 * k : ℕ) : ℤ)).eval x - (2 * (k : ℝ) + 1)) /
      (2 * (x ^ 2 - 1) * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) ^ 2)
    HasDerivAt
      (fun t : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t /
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t) d x ∧ d < 0 := by
  dsimp only
  have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hUk_ne : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x ≠ 0 :=
    chebyshevU_ne_zero_of_one_le_abs k hx.le
  have hx2_pos : 0 < x ^ 2 - 1 := by
    have : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have hd_num : HasDerivAt (fun t : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t)
      ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).derivative.eval x) x :=
    (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).hasDerivAt x
  have hd_den : HasDerivAt (fun t : ℝ ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t)
      ((Polynomial.Chebyshev.U ℝ (k : ℤ)).derivative.eval x) x :=
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).hasDerivAt x
  have hq := HasDerivAt.fun_div hd_num hd_den hUk_ne
  have hd1 := congrArg (Polynomial.eval x) (sq_sub_one_mul_derivative_chebyshevU (k - 1))
  have hd2 := congrArg (Polynomial.eval x) (sq_sub_one_mul_derivative_chebyshevU k)
  rw [hk_cast, show (k : ℤ) - 1 + 1 = (k : ℤ) by ring] at hd1
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at hd1 hd2
  have hT1 := congrArg (Polynomial.eval x) (two_mul_chebyshevT_mul_chebyshevU (k : ℤ) (k : ℤ))
  have hT2 := congrArg (Polynomial.eval x)
    (two_mul_chebyshevT_mul_chebyshevU ((k : ℤ) + 1) ((k : ℤ) - 1))
  simp only [eval_mul, eval_ofNat, eval_add] at hT1 hT2
  rw [show (k : ℤ) + (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, sub_self,
    Polynomial.Chebyshev.U_zero, eval_one] at hT1
  rw [show (k : ℤ) + 1 + ((k : ℤ) - 1) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) - 1 - ((k : ℤ) + 1) = -2 by ring,
    Polynomial.Chebyshev.U_neg_two, eval_neg, eval_one] at hT2
  have halg : ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).derivative.eval x *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x -
      (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).derivative.eval x) /
      ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) ^ 2 =
      -((Polynomial.Chebyshev.U ℝ ((2 * k : ℕ) : ℤ)).eval x - (2 * (k : ℝ) + 1)) /
        (2 * (x ^ 2 - 1) * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) ^ 2) := by
    have hnum_eq : 2 * (x ^ 2 - 1) *
        ((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).derivative.eval x *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x -
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).derivative.eval x) =
        -((Polynomial.Chebyshev.U ℝ ((2 * k : ℕ) : ℤ)).eval x - (2 * (k : ℝ) + 1)) := by
      have hc : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
      rw [hc] at hd1
      linear_combination 2 * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x * hd1 -
        2 * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x * hd2 +
        (k : ℝ) * hT1 - ((k : ℝ) + 1) * hT2
    field_simp [hx2_pos.ne', hUk_ne]
    linear_combination hnum_eq
  have hU2k_gt : (2 * (k : ℝ) + 1) < (Polynomial.Chebyshev.U ℝ ((2 * k : ℕ) : ℤ)).eval x := by
    rcases lt_abs.mp hx with hpos | hneg
    · simpa [Nat.cast_mul, Nat.cast_ofNat] using
        chebyshevU_gt_add_one_of_one_lt (k := 2 * k) (by omega) hpos
    · have hev : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by omega⟩
      have hgt := (chebyshevU_neg_sign_ge_add_one_of_le_neg_one (2 * k) (x := x)
        (by linarith)).2 (by omega) (by linarith)
      rw [hev, one_mul] at hgt
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hgt
  refine ⟨hq.congr_deriv halg, div_neg_of_neg_of_pos (by linarith) ?_⟩
  exact mul_pos (mul_pos two_pos hx2_pos) (sq_pos_of_ne_zero hUk_ne)

private theorem chebyshevU_cross_diff_pos {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    ∀ k : ℕ, 1 ≤ k →
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x *
          (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval y <
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y *
          (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x := by
  intro k hk
  have hsum : ∀ n : ℕ, 1 ≤ n →
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x *
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval y -
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y *
          (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval x =
        2 * (x - y) * ∑ j ∈ Finset.range n,
          (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x *
            (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval y := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      simp [Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero]; ring
    | succ m ih =>
      have ihm := ih (by omega)
      have hrec_x := congrArg (Polynomial.eval x)
        (Polynomial.Chebyshev.U_add_two ℝ (m : ℤ))
      have hrec_y := congrArg (Polynomial.eval y)
        (Polynomial.Chebyshev.U_add_two ℝ (m : ℤ))
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec_x hrec_y
      rw [Finset.sum_range_succ, mul_add, ← ihm]
      have hc1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hc2 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      have hc0 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hc0] at ihm ⊢
      rw [hc1, hc2, show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by ring]
      linear_combination (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval y * hrec_x -
        (Polynomial.Chebyshev.U ℝ ((m : ℤ) + 1)).eval x * hrec_y
  have hpos_sum : 0 < ∑ j ∈ Finset.range k,
      (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x *
        (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval y := by
    refine Finset.sum_pos (fun j _ ↦ mul_pos ?_ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    · exact (by positivity : (0 : ℝ) < (j : ℝ) + 1).trans_le
        (chebyshevU_ge_add_one_of_one_le j hx)
    · exact (by positivity : (0 : ℝ) < (j : ℝ) + 1).trans_le
        (chebyshevU_ge_add_one_of_one_le j (hx.trans hxy.le))
  have hdiff := hsum k hk
  nlinarith

/-- **Lemma 5.2 (sharpened)**: for `1 ≤ k`, `x ↦ U_{k - 1}(x) / U_k(x)` is strictly decreasing on
`[1, +∞)` and strictly decreasing on `(-∞, -1]`. -/
theorem chebyshevU_ratio_strictAntiOn {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x /
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) (Set.Ici (1 : ℝ)) ∧
      StrictAntiOn (fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x /
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) (Set.Iic (-1 : ℝ)) := by
  have hpos_R : StrictAntiOn (fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval x /
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) (Set.Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    have hUx : 0 < (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x :=
      (by positivity : (0 : ℝ) < (k : ℝ) + 1).trans_le (chebyshevU_ge_add_one_of_one_le k hx)
    have hUy : 0 < (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y :=
      (by positivity : (0 : ℝ) < (k : ℝ) + 1).trans_le
        (chebyshevU_ge_add_one_of_one_le k hy)
    rw [div_lt_div_iff₀ hUy hUx]
    linarith [chebyshevU_cross_diff_pos hx hxy k hk]
  refine ⟨hpos_R, fun x hx y hy hxy ↦ ?_⟩
  rw [Set.mem_Iic] at hx hy
  have hneg_xy : -y < -x := by linarith
  have hlt := hpos_R (show (1 : ℝ) ≤ -y by linarith) (show (1 : ℝ) ≤ -x by linarith) hneg_xy
  have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hev_neg : ∀ t : ℝ, (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (-t) /
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-t) =
      -((Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval t /
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t) := fun t ↦ by
    rw [← hk_cast, chebyshevU_neg_eval (k - 1) t, chebyshevU_neg_eval k t]
    have hp : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      nth_rw 1 [← Nat.sub_add_cancel hk]
      rw [pow_succ]; ring
    rw [hp]
    by_cases h0 : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t = 0
    · simp [h0]
    · have hpow : (-1 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h0, hpow]
  dsimp only at hlt
  rw [hev_neg y, hev_neg x] at hlt
  linarith

/-- For `1 ≤ k` and `y < -1`, `U_{k - 1}(y) / U_k(y) ∈ (-k / (k + 1), 0) ⊂ (-1, 0)`. -/
theorem chebyshevU_ratio_mem_Ioo_of_lt_neg_one {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : y < -1) :
    -(k : ℝ) / ((k : ℝ) + 1) < (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval y /
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y ∧
      (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval y /
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y < 0 := by
  have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hat := (chebyshevU_ratio_strictAntiOn hk).2 hy.le (by norm_num) hy
  have hval_neg_one : (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval (-1) /
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-1) = -(k : ℝ) / ((k : ℝ) + 1) := by
    rw [← hk_cast, chebyshevU_neg_eval (k - 1) 1, chebyshevU_neg_eval k 1,
      Polynomial.Chebyshev.U_eval_one, Polynomial.Chebyshev.U_eval_one]
    have hp : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      nth_rw 1 [← Nat.sub_add_cancel hk]
      rw [pow_succ]; ring
    have hc : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    have hpow : (-1 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [hp, hc]
    field_simp [hpow, hk1]
  have hneg_lt : (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 1)).eval y /
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y < 0 := by
    have hUy := (chebyshevU_neg_sign_ge_add_one_of_le_neg_one k hy.le).1
    have hUy_prev := (chebyshevU_neg_sign_ge_add_one_of_le_neg_one (k - 1) hy.le).1
    rw [← hk_cast]
    have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      nth_rw 1 [← Nat.sub_add_cancel hk]
      rw [pow_succ]; ring
    have hpos_prod : 0 < (-1 : ℝ) ^ (k - 1) * (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval y *
        ((-1 : ℝ) ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y) := by nlinarith
    have hsq : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ k = -1 := by
      rw [hpow, mul_neg, ← mul_pow]; norm_num
    have hmul_neg : (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval y *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y < 0 := by
      nlinarith [hsq, hpos_prod]
    have hUk_ne : (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y ≠ 0 :=
      chebyshevU_ne_zero_of_one_le_abs k (by rw [abs_of_neg (by linarith)]; linarith)
    rw [show (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval y /
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y =
        ((Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval y *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y) /
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval y) ^ 2 by field_simp [hUk_ne]]
    exact div_neg_of_neg_of_pos hmul_neg (sq_pos_of_ne_zero hUk_ne)
  exact ⟨by linarith, hneg_lt⟩

/-- Counterexamples for the literal statement of Lemma 5.2: at `k = 0`, `U_{-1}(x) / U_0(x) = 0` is
constant (not strictly decreasing on `(1, +∞)`), and for `k = 1`, `U_0 / U_1` increases across the
gap `(-∞, -1) ∪ (1, +∞)` (`-2 < 2` gives `-1/4 < 1/4`). -/
theorem chebyshevU_ratio_errata_counterexample :
    (¬ StrictAntiOn (fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((0 : ℤ) - 1)).eval x /
        (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval x) (Set.Ioi (1 : ℝ))) ∧
      (¬ StrictAntiOn (fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ ((1 : ℤ) - 1)).eval x /
        (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval x) (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ))) := by
  constructor
  · intro h
    have hlt := h (show (2 : ℝ) ∈ Set.Ioi 1 by norm_num) (show (3 : ℝ) ∈ Set.Ioi 1 by norm_num)
      (by norm_num)
    simp [Polynomial.Chebyshev.U_neg_one] at hlt
  · intro h
    have hlt := h (show (-2 : ℝ) ∈ Set.Iio (-1) ∪ Set.Ioi 1 from Or.inl (by norm_num))
      (show (2 : ℝ) ∈ Set.Iio (-1) ∪ Set.Ioi 1 from Or.inr (by norm_num)) (by norm_num)
    simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one] at hlt
    norm_num at hlt

end Papers.arxiv_2312_09667
