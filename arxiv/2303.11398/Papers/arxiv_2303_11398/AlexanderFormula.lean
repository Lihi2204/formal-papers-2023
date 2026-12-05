module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark E. AlSukaiti, Nafaa Chbili, "Alexander
   and Jones Polynomials of weaving 3-braid links and Whitney rank polynomials of Lucas
   lattice", arXiv:2303.11398, https://arxiv.org/abs/2303.11398v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11398.WeavingBraid
public import TauCeti.KnotTheory.Burau.Normalization
public import PaperLib.KnotTheory.Burau.AlexanderDuality.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Formula for the Alexander Polynomial of Weaving 3-Braid Links (Theorem 1.2(1))

This module formalizes Part (1) of Theorem 1.2 of AlSukaiti–Chbili
(`arXiv:2303.11398`):

- `trinomialCoeff`, `one_sub_add_sq_pow_eq_sum`: trinomial coefficients $\binom{n; 3}{k}$ defined
  as the coefficient of $q^k$ in $(1 + q + q^2)^n$, together with the expansion
  $(1 - s + s^2)^k = \sum_{l=0}^{2k} (-1)^l \binom{k; 3}{l} s^l$.
- `chebyshevT_eq_sum_one_sub`: the explicit factorial expansion of the Chebyshev polynomial of
  the first kind,
  $$T_n(x) = n \sum_{k=0}^n (-2)^k \frac{(n+k-1)!}{(n-k)!(2k)!} (1 - x)^k \qquad (n \ge 1).$$
- `one_add_add_sq_mul_burauAlexander_threeStrand`: the exact three-strand identity relating the
  unreduced Burau corner minor `TauCeti.MarkovBraid.burauAlexander ⟨2, b⟩ t` to the reduced Burau
  determinant $\det(\overline{\beta}_3(t)(b) - I_2)$:
  $$(1 + t + t^2) \cdot \mathrm{burauAlexander}(\langle 2, b \rangle, t)
    = t^2 \cdot \det\bigl(\overline{\beta}_3(t)(b) - I_2\bigr).$$
- `weavingAlexanderCoeff`, `weavingAlexanderCoeff_eq_rat`,
  `normalizedBurauAlexander_weavingLink_eq_sum`,
  `shift_mul_normalizedBurauAlexander_weavingLink_eq_sum`: Theorem 1.2(1), giving the explicit
  coefficients $\alpha_{n,k}$ of the Alexander polynomial $\Delta_{W(3,n)}(s)$ with $s = -t$.

## Source correspondence

- Theorem 1.2(1) and Section 4:
  `trinomialCoeff`, `chebyshevT_eq_sum_one_sub`, `weavingAlexanderCoeff`,
  `weavingAlexanderCoeff_eq_rat`, `normalizedBurauAlexander_weavingLink_eq_sum`,
  `shift_mul_normalizedBurauAlexander_weavingLink_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2303_11398

open _root_.TauCeti _root_.TauCeti.BraidGroup _root_.TauCeti.KnotTheory
open scoped Matrix Polynomial

/-! ### 1. Trinomial Coefficients $\binom{n; 3}{k}$ -/

/-- The trinomial coefficient $\binom{n; 3}{k}$, defined as the coefficient of $q^k$ in the
expansion of $(1 + q + q^2)^n$. -/
noncomputable def trinomialCoeff (n k : ℕ) : ℕ :=
  ((1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ n).coeff k

@[simp]
lemma trinomialCoeff_zero_left (k : ℕ) :
    trinomialCoeff 0 k = if k = 0 then 1 else 0 := by
  simp [trinomialCoeff, Polynomial.coeff_one]

@[simp]
lemma trinomialCoeff_zero_right (n : ℕ) :
    trinomialCoeff n 0 = 1 := by
  simp [trinomialCoeff, Polynomial.coeff_zero_eq_eval_zero]

lemma trinomialCoeff_eq_zero_of_gt {n k : ℕ} (hk : 2 * n < k) :
    trinomialCoeff n k = 0 := by
  rw [trinomialCoeff]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hdeg1 : (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]).natDegree ≤ 2 := by
    compute_degree!
  have hdeg2 : ((1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ n).natDegree ≤ 2 * n := by
    calc ((1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ n).natDegree
        ≤ n * (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ n * 2 := Nat.mul_le_mul_left n hdeg1
      _ = 2 * n := Nat.mul_comm n 2
  omega

/-- Expansion of $(1 - s + s^2)^k$ in terms of trinomial coefficients:
$$(1 - s + s^2)^k = \sum_{l=0}^{2k} (-1)^l \binom{k; 3}{l} s^l.$$ -/
lemma one_sub_add_sq_pow_eq_sum {R : Type*} [CommRing R] (s : R) (k : ℕ) :
    (1 - s + s ^ 2) ^ k =
      ∑ l ∈ Finset.range (2 * k + 1), (-1 : R) ^ l * (trinomialCoeff k l : R) * s ^ l := by
  let P : ℕ[X] := (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]) ^ k
  have hdeg : P.natDegree < 2 * k + 1 := by
    have h1 : (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]).natDegree ≤ 2 := by
      compute_degree!
    have h2 : P.natDegree ≤ 2 * k := by
      calc P.natDegree
          ≤ k * (1 + Polynomial.X + Polynomial.X ^ 2 : ℕ[X]).natDegree :=
              Polynomial.natDegree_pow_le
        _ ≤ k * 2 := Nat.mul_le_mul_left k h1
        _ = 2 * k := Nat.mul_comm k 2
    omega
  have heval1 : P.eval₂ (Nat.castRingHom R) (-s) = (1 - s + s ^ 2) ^ k := by
    simp only [P, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_X]
    ring
  have heval2 :
      P.eval₂ (Nat.castRingHom R) (-s) =
        ∑ l ∈ Finset.range (2 * k + 1), (-1 : R) ^ l * (trinomialCoeff k l : R) * s ^ l := by
    rw [Polynomial.eval₂_eq_sum_range' (f := Nat.castRingHom R) (x := -s) hdeg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_pow]
    dsimp only [P, trinomialCoeff]
    simp only [eq_natCast]
    ring
  rw [← heval1, heval2]

/-! ### 2. Explicit Factorial Expansion of Chebyshev Polynomials $T_n(x)$ -/

private def chebyshevTerm {F : Type*} [Field F] (n k : ℕ) : F :=
  (n : F) * (-2 : F) ^ k * ((Nat.factorial (n + k - 1) : F) /
    ((Nat.factorial (n - k) : F) * (Nat.factorial (2 * k) : F)))

private lemma chebyshevTerm_zero {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) :
    chebyshevTerm (F := F) n 0 = 1 := by
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [chebyshevTerm, pow_zero, mul_one, Nat.add_zero, Nat.sub_zero,
    Nat.mul_zero, Nat.factorial_zero, Nat.cast_one]
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (Nat.factorial m : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hn0, hfac]

private lemma chebyshevTerm_rat_recurrence_inner
    {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    chebyshevTerm (F := ℚ) (n + 1) k + chebyshevTerm (F := ℚ) (n - 1) k =
      2 * chebyshevTerm (F := ℚ) n k - 2 * chebyshevTerm (F := ℚ) n (k - 1) := by
  have h1 : n + 1 + k - 1 = (n + k - 2) + 2 := by omega
  have h2 : n + k - 1 = (n + k - 2) + 1 := by omega
  have h3 : n + 1 - k = (n - 1 - k) + 2 := by omega
  have h4 : n - k = (n - 1 - k) + 1 := by omega
  have h5 : 2 * k = (2 * (k - 1)) + 2 := by omega
  have h6 : n - (k - 1) = (n - 1 - k) + 2 := by omega
  have h7 : n + (k - 1) - 1 = n + k - 2 := by omega
  have h7' : n - 1 + k - 1 = n + k - 2 := by omega
  have h8 : k = (k - 1) + 1 := by omega
  have hp1 : (-2 : ℚ) ^ k = (-2 : ℚ) ^ (k - 1) * (-2) := by
    conv_lhs => rw [h8]
    rw [pow_succ]
  have hfA : (Nat.factorial (n + k - 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfB : (Nat.factorial (n - 1 - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfC : (Nat.factorial (2 * (k - 1)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [chebyshevTerm, h1, h2, h3, h4, h5, h6, h7, h7', hp1, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hcast_n : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast_nk2 : ((n + k - 2 : ℕ) : ℚ) = (n : ℚ) + (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast_n1k : ((n - 1 - k : ℕ) : ℚ) = (n : ℚ) - 1 - (k : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hcast_k1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk1]; push_cast; ring
  rw [hcast_n, hcast_nk2, hcast_n1k, hcast_k1]
  have hkn_nat : k + 1 ≤ n := by omega
  have hd1 : (n : ℚ) - 1 - (k : ℚ) + 1 ≠ 0 := by
    have : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hkn_nat
    linarith
  have hd2 : (n : ℚ) - 1 - (k : ℚ) + 1 + 1 ≠ 0 := by
    have : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hkn_nat
    linarith
  have hd3 : 2 * ((k : ℚ) - 1) + 1 ≠ 0 := by
    have : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk1
    linarith
  have hd4 : 2 * ((k : ℚ) - 1) + 1 + 1 ≠ 0 := by
    have : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk1
    linarith
  field_simp [hfA, hfB, hfC, hd1, hd2, hd3, hd4]
  ring

private lemma chebyshevTerm_rat_recurrence_top {n : ℕ} (hn : 2 ≤ n) :
    chebyshevTerm (F := ℚ) (n + 1) n =
      2 * chebyshevTerm (F := ℚ) n n - 2 * chebyshevTerm (F := ℚ) n (n - 1) := by
  have h1 : n + 1 + n - 1 = (2 * n - 2) + 2 := by omega
  have h2 : n + n - 1 = (2 * n - 2) + 1 := by omega
  have h3 : n + (n - 1) - 1 = 2 * n - 2 := by omega
  have h5 : 2 * (n - 1) = 2 * n - 2 := by omega
  have h6 : n - (n - 1) = 1 := by omega
  have h7 : n = (n - 1) + 1 := by omega
  have hp1 : (-2 : ℚ) ^ n = (-2 : ℚ) ^ (n - 1) * (-2) := by
    conv_lhs => rw [h7]
    rw [pow_succ]
  have hfac2n :
      (2 * n).factorial = ((2 * n - 2) + 2) * (((2 * n - 2) + 1) * (2 * n - 2).factorial) := by
    have h4 : 2 * n = ((2 * n - 2) + 1) + 1 := by omega
    conv_lhs => rw [h4, Nat.factorial_succ, Nat.factorial_succ]
  have hfA : (Nat.factorial (2 * n - 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [chebyshevTerm, Nat.add_sub_cancel_left, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, one_mul]
  rw [h1, h2, h3, h5, h6, hfac2n]
  conv_lhs => rw [hp1]
  conv_rhs => enter [1, 2]; rw [hp1]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hcast : ((2 * n - 2 : ℕ) : ℚ) = 2 * (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have hn_cast : (2 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn
  have hn0 : (n : ℚ) ≠ 0 := by linarith
  have hd1 : 2 * (n : ℚ) - 1 ≠ 0 := by linarith
  have hd1' : -1 + (n : ℚ) * 2 ≠ 0 := by linarith
  have hinv : (-1 + (n : ℚ) * 2)⁻¹ * (-1 + (n : ℚ) * 2) = 1 := inv_mul_cancel₀ hd1'
  field_simp [hfA, hn0, hd1]
  linear_combination -(n : ℚ) ^ 2 * 2 * hinv

private lemma chebyshevTerm_rat_recurrence_last {n : ℕ} (hn : 2 ≤ n) :
    chebyshevTerm (F := ℚ) (n + 1) (n + 1) = -2 * chebyshevTerm (F := ℚ) n n := by
  have h1 : n + 1 + (n + 1) - 1 = (2 * n - 1) + 2 := by omega
  have h2 : n + n - 1 = 2 * n - 1 := by omega
  have h3 : 2 * (n + 1) = (2 * n - 1) + 3 := by omega
  have hfac2n : (2 * n).factorial = ((2 * n - 1) + 1) * (2 * n - 1).factorial := by
    have h4 : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h4, Nat.factorial_succ]
  have hfA : (Nat.factorial (2 * n - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [chebyshevTerm, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [h1, h2, h3, hfac2n]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
    Nat.cast_ofNat]
  have hcast : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have hn_cast : (2 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn
  have hn0 : (n : ℚ) ≠ 0 := by linarith
  have hd1 : 2 * (n : ℚ) + 1 ≠ 0 := by linarith
  have hd2 : 2 * (n : ℚ) + 2 ≠ 0 := by linarith
  have hq : 2 + (n : ℚ) * 6 + (n : ℚ) ^ 2 * 4 ≠ 0 := by positivity
  have hinv :
      (2 + (n : ℚ) * 6 + (n : ℚ) ^ 2 * 4)⁻¹ * (2 + (n : ℚ) * 6 + (n : ℚ) ^ 2 * 4) = 1 :=
    inv_mul_cancel₀ hq
  field_simp [hfA, hn0, hd1, hd2]
  linear_combination -(n : ℚ) * hinv

private theorem chebyshevT_rat_eq_sum_one_sub {n : ℕ} (hn : 1 ≤ n) (x : ℚ) :
    (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval x =
      ∑ k ∈ Finset.range (n + 1), chebyshevTerm (F := ℚ) n k * (1 - x) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [Finset.sum_range_succ, chebyshevTerm]
  | one =>
    have hcast : ((2 : ℕ) : ℤ) = (1 : ℤ) + 1 := rfl
    rw [hcast, Polynomial.Chebyshev.T_add_one]
    simp [Finset.sum_range_succ, chebyshevTerm]
    ring
  | more k ih0 ih1 =>
    have hcast2 : ((k + 3 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 := by push_cast; ring
    have hcast0 : ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [hcast2, Polynomial.Chebyshev.T_add_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [← hcast0, ih1 (by omega), ih0 (by omega)]
    set n := k + 2
    have hn2 : 2 ≤ n := by omega
    have hn1 : k + 1 = n - 1 := by omega
    rw [hn1]
    have hsum_succ :
        (∑ j ∈ Finset.range (n + 2), chebyshevTerm (F := ℚ) (n + 1) j * (1 - x) ^ j) =
          chebyshevTerm (F := ℚ) (n + 1) 0 +
            (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) (n + 1) j * (1 - x) ^ j) +
            chebyshevTerm (F := ℚ) (n + 1) n * (1 - x) ^ n +
            chebyshevTerm (F := ℚ) (n + 1) (n + 1) * (1 - x) ^ (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsplit0 :
          (∑ j ∈ Finset.range n, chebyshevTerm (F := ℚ) (n + 1) j * (1 - x) ^ j) =
            chebyshevTerm (F := ℚ) (n + 1) 0 +
              ∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) (n + 1) j * (1 - x) ^ j := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        simp
      rw [hsplit0]
    have hsum_pred :
        (∑ j ∈ Finset.range n, chebyshevTerm (F := ℚ) (n - 1) j * (1 - x) ^ j) =
          chebyshevTerm (F := ℚ) (n - 1) 0 +
            ∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) (n - 1) j * (1 - x) ^ j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
    have hsum_mid :
        (∑ j ∈ Finset.range (n + 1), chebyshevTerm (F := ℚ) n j * (1 - x) ^ j) =
          chebyshevTerm (F := ℚ) n 0 +
            (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ j) +
            chebyshevTerm (F := ℚ) n n * (1 - x) ^ n := by
      rw [Finset.sum_range_succ]
      have hsplit0 :
          (∑ j ∈ Finset.range n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ j) =
            chebyshevTerm (F := ℚ) n 0 +
              ∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ j := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        simp
      rw [hsplit0]
    have hsum_shift :
        (∑ j ∈ Finset.range (n + 1), chebyshevTerm (F := ℚ) n j * (1 - x) ^ (j + 1)) =
          (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n (j - 1) * (1 - x) ^ j) +
            chebyshevTerm (F := ℚ) n (n - 1) * (1 - x) ^ n +
            chebyshevTerm (F := ℚ) n n * (1 - x) ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      have hshift :
          (∑ j ∈ Finset.range n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ (j + 1)) =
            (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n (j - 1) * (1 - x) ^ j) +
              chebyshevTerm (F := ℚ) n (n - 1) * (1 - x) ^ n := by
        have h1 :
            (∑ j ∈ Finset.Ico 1 (n + 1), chebyshevTerm (F := ℚ) n (j - 1) * (1 - x) ^ j) =
              ∑ j ∈ Finset.range n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ (j + 1) := by
          rw [Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_right, Nat.add_sub_cancel_left]
          refine Finset.sum_congr (by simp) fun j _ ↦ ?_
          rw [add_comm 1 j]
        rw [← h1, Finset.sum_Ico_succ_top (by omega)]
      rw [hshift]
    rw [hsum_succ, hsum_pred, hsum_mid]
    have h2x :
        2 * x * (chebyshevTerm (F := ℚ) n 0 +
          (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ j) +
          chebyshevTerm (F := ℚ) n n * (1 - x) ^ n) =
        2 * (chebyshevTerm (F := ℚ) n 0 +
          (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ j) +
          chebyshevTerm (F := ℚ) n n * (1 - x) ^ n) -
        2 * (∑ j ∈ Finset.range (n + 1), chebyshevTerm (F := ℚ) n j * (1 - x) ^ (j + 1)) := by
      rw [← hsum_mid]
      have hterm :
          (∑ j ∈ Finset.range (n + 1), chebyshevTerm (F := ℚ) n j * (1 - x) ^ (j + 1)) =
            (1 - x) * ∑ j ∈ Finset.range (n + 1), chebyshevTerm (F := ℚ) n j * (1 - x) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring
      rw [hterm]
      ring
    rw [h2x, hsum_shift]
    have h0_succ : chebyshevTerm (F := ℚ) (n + 1) 0 = 1 := chebyshevTerm_zero (by omega)
    have h0_pred : chebyshevTerm (F := ℚ) (n - 1) 0 = 1 := chebyshevTerm_zero (by omega)
    have h0_cur : chebyshevTerm (F := ℚ) n 0 = 1 := chebyshevTerm_zero (by omega)
    rw [h0_succ, h0_pred, h0_cur, chebyshevTerm_rat_recurrence_top hn2,
      chebyshevTerm_rat_recurrence_last hn2]
    have hico :
        (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) (n + 1) j * (1 - x) ^ j) +
          (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) (n - 1) j * (1 - x) ^ j) =
        2 * (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n j * (1 - x) ^ j) -
          2 * (∑ j ∈ Finset.Ico 1 n, chebyshevTerm (F := ℚ) n (j - 1) * (1 - x) ^ j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      simp only [← add_mul]
      rw [chebyshevTerm_rat_recurrence_inner hn2 hj.1 (by omega)]
      ring
    linear_combination -hico

/-- **Explicit Chebyshev polynomial formula** (Section 4): for any characteristic-zero field $F$,
any $n \ge 1$, and any $x \in F$,
$$T_n(x) = n \sum_{k=0}^n (-2)^k \frac{(n + k - 1)!}{(n - k)!(2k)!} (1 - x)^k.$$ -/
theorem chebyshevT_eq_sum_one_sub {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n)
    (x : F) :
    (Polynomial.Chebyshev.T F (n : ℤ)).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n : F) * (-2 : F) ^ k * ((Nat.factorial (n + k - 1) : F) /
          ((Nat.factorial (n - k) : F) * (Nat.factorial (2 * k) : F))) * (1 - x) ^ k := by
  let P : ℚ[X] :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (chebyshevTerm (F := ℚ) n k) * (1 - Polynomial.X) ^ k
  have hpolyQ : Polynomial.Chebyshev.T ℚ (n : ℤ) = P := by
    refine Polynomial.eq_of_infinite_eval_eq (Polynomial.Chebyshev.T ℚ (n : ℤ)) P ?_
    have heval_sum (q : ℚ) (S : Finset ℕ) (f : ℕ → ℚ[X]) :
        Polynomial.eval q (∑ k ∈ S, f k) = ∑ k ∈ S, Polynomial.eval q (f k) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    refine Set.infinite_univ.mono fun q _ ↦ ?_
    change (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval q = P.eval q
    dsimp only [P]
    rw [chebyshevT_rat_eq_sum_one_sub hn q, heval_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hmap := congrArg (Polynomial.map (Rat.castHom F)) hpolyQ
  rw [Polynomial.Chebyshev.map_T (Rat.castHom F) (n : ℤ)] at hmap
  have heval := congrArg (fun p : F[X] ↦ p.eval x) hmap
  have heval_sum (S : Finset ℕ) (f : ℕ → F[X]) :
      Polynomial.eval x (∑ k ∈ S, f k) = ∑ k ∈ S, Polynomial.eval x (f k) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha, ih]
  dsimp only [P] at heval
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, heval_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [chebyshevTerm]

/-! ### 3. Explicit Coefficients $\alpha_{n,k}$ of $\Delta_{W(3,n)}(s)$ -/

/-- The integer coefficient $\alpha_{n,k}$ in Theorem 1.2(1):
$$\alpha_{n,k} = \sum_{i=0}^{n-1} (-1)^{k - n + i + 1} \frac{2n (n + i)!}{(n - i - 1)! (2i + 2)!}
  \binom{i; 3}{k + i - n + 1},$$
using the identity $\frac{2n(n+i)!}{(n-i-1)!(2i+2)!} = \binom{n+i+1}{2i+2} + \binom{n+i}{2i+2}
\in \mathbb{N}$ for $0 \le i \le n - 1$. -/
noncomputable def weavingAlexanderCoeff (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n,
    (-1 : ℤ) ^ Int.natAbs ((k : ℤ) - (n : ℤ) + (i : ℤ) + 1) *
      (((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : ℤ) *
        if (k + i + 1 : ℤ) < n then 0
        else (trinomialCoeff i (k + i + 1 - n) : ℤ))

lemma weavingAlexanderCoeff_eq_zero_of_gt {n k : ℕ} (hk : 2 * n - 2 < k) :
    weavingAlexanderCoeff n k = 0 := by
  rw [weavingAlexanderCoeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  split_ifs with hlt
  · simp
  · have htri : trinomialCoeff i (k + i + 1 - n) = 0 :=
      trinomialCoeff_eq_zero_of_gt (by omega)
    simp [htri]

private lemma binom_sum_eq_factorial_rat {n i : ℕ} (hin : i < n) :
    ((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : ℚ) =
      (2 * (n : ℚ) * (Nat.factorial (n + i) : ℚ)) /
        ((Nat.factorial (n - i - 1) : ℚ) * (Nat.factorial (2 * i + 2) : ℚ)) := by
  have hle1 : 2 * i + 2 ≤ n + i + 1 := by omega
  have hsub1 : n + i + 1 - (2 * i + 2) = n - i - 1 := by omega
  have hf2 : (Nat.factorial (2 * i + 2) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc1 :
      (Nat.choose (n + i + 1) (2 * i + 2) : ℚ) =
        (Nat.factorial (n + i + 1) : ℚ) /
          ((Nat.factorial (2 * i + 2) : ℚ) * (Nat.factorial (n - i - 1) : ℚ)) := by
    rw [← hsub1]
    exact Nat.cast_choose ℚ hle1
  by_cases hle2 : 2 * i + 2 ≤ n + i
  · have hsub2 : n + i - (2 * i + 2) = n - i - 2 := by omega
    have hfac_sub : n - i - 1 = (n - i - 2) + 1 := by omega
    have hc2 :
        (Nat.choose (n + i) (2 * i + 2) : ℚ) =
          (Nat.factorial (n + i) : ℚ) /
            ((Nat.factorial (2 * i + 2) : ℚ) * (Nat.factorial (n - i - 2) : ℚ)) := by
      rw [← hsub2]
      exact Nat.cast_choose ℚ hle2
    have hf3 : (Nat.factorial (n - i - 2) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcast_sub : ((n - i - 2 : ℕ) : ℚ) = (n : ℚ) - (i : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast
    rw [hc1, hc2, hfac_sub, Nat.factorial_succ (n + i), Nat.factorial_succ (n - i - 2)]
    push_cast
    rw [hcast_sub]
    have hd : (n : ℚ) - (i : ℚ) - 2 + 1 ≠ 0 := by
      have : (i : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hin
      linarith
    field_simp [hf2, hf3, hd]
    ring
  · have hc2 : Nat.choose (n + i) (2 * i + 2) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have hsub0 : n - i - 1 = 0 := by omega
    push_cast
    rw [hc1, hc2, hsub0, Nat.factorial_succ (n + i)]
    push_cast
    have hni : (n : ℚ) = (i : ℚ) + 1 := by
      have : n = i + 1 := by omega
      exact_mod_cast this
    rw [hni]
    field_simp [hf2]
    ring

private lemma neg_one_pow_natAbs_eq_zpow {R : Type*} [Field R] (z : ℤ) :
    (-1 : R) ^ Int.natAbs z = (-1 : R) ^ z := by
  rcases le_total 0 z with hz0 | hz0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
    simp
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hz0
    subst hm
    have hinv : ((-1 : R) ^ m)⁻¹ = (-1 : R) ^ m := by
      induction m with
      | zero => simp
      | succ m ih => simp [pow_succ, ih]
    simp [zpow_neg, hinv]

/-- Verification that `(weavingAlexanderCoeff n k : ℚ)` coincides with the rational factorial
formula of Theorem 1.2(1). -/
theorem weavingAlexanderCoeff_eq_rat (n k : ℕ) :
    (weavingAlexanderCoeff n k : ℚ) =
      ∑ i ∈ Finset.range n,
        (-1 : ℚ) ^ ((k : ℤ) - (n : ℤ) + (i : ℤ) + 1) *
          ((2 * (n : ℚ) * (Nat.factorial (n + i) : ℚ)) /
            ((Nat.factorial (n - i - 1) : ℚ) * (Nat.factorial (2 * i + 2) : ℚ))) *
          (if (k + i + 1 : ℤ) < n then 0 else (trinomialCoeff i (k + i + 1 - n) : ℚ)) := by
  rw [weavingAlexanderCoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hbinom := binom_sum_eq_factorial_rat hin
  push_cast at hbinom ⊢
  rw [hbinom]
  split_ifs <;> simp [mul_assoc, neg_one_pow_natAbs_eq_zpow]

/-! ### 4. Algebraic Chebyshev–Trinomial Identity (Section 4 Calculation) -/

/-- The algebraic identity in Section 4 (lines 418–455): for $n \ge 1$ and any $s \ne 0$ in a
characteristic-zero field $F$,
$$2 - 2 T_n\!\left(\frac{1 + s + s^2}{2s}\right)
  = -\frac{1 - s + s^2}{s} \sum_{l = 0}^{2n - 2} \alpha_{n, l} s^{l - (n - 1)}.$$ -/
theorem two_sub_two_mul_chebyshevT_eq_sum {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) {s : F} (hs : s ≠ 0) :
    2 - 2 * (Polynomial.Chebyshev.T F (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) =
      -((1 - s + s ^ 2) / s) *
        ∑ l ∈ Finset.range (2 * n - 1),
          (weavingAlexanderCoeff n l : F) * s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h2s : 2 * s ≠ 0 := mul_ne_zero h2 hs
  have h1x : 1 - (1 + s + s ^ 2) / (2 * s) = -((1 - s + s ^ 2) / (2 * s)) := by
    field_simp [h2s]
    ring
  rw [chebyshevT_eq_sum_one_sub hn, Finset.sum_range_succ' _ n]
  have hk0 :
      (n : F) * (-2 : F) ^ 0 * ((Nat.factorial (n + 0 - 1) : F) /
        ((Nat.factorial (n - 0) : F) * (Nat.factorial (2 * 0) : F))) *
        (1 - (1 + s + s ^ 2) / (2 * s)) ^ 0 = 1 := by
    simpa [chebyshevTerm] using chebyshevTerm_zero (F := F) hn
  rw [hk0]
  have hshift_k :
      2 * (∑ k ∈ Finset.range n,
        (n : F) * (-2 : F) ^ (k + 1) * ((Nat.factorial (n + (k + 1) - 1) : F) /
          ((Nat.factorial (n - (k + 1)) : F) * (Nat.factorial (2 * (k + 1)) : F))) *
          (1 - (1 + s + s ^ 2) / (2 * s)) ^ (k + 1)) =
      ((1 - s + s ^ 2) / s) *
        ∑ i ∈ Finset.range n,
          ((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : F) *
            ((1 - s + s ^ 2) / s) ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hbinom_F :
        ((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : F) =
          (2 * (n : F) * (Nat.factorial (n + i) : F)) /
            ((Nat.factorial (n - i - 1) : F) * (Nat.factorial (2 * i + 2) : F)) := by
      have hq := congrArg (Rat.castHom F) (binom_sum_eq_factorial_rat hin)
      simpa using hq
    rw [h1x, hbinom_F]
    have hidx1 : n + (i + 1) - 1 = n + i := by omega
    have hidx2 : n - (i + 1) = n - i - 1 := by omega
    have hidx3 : 2 * (i + 1) = 2 * i + 2 := by ring
    rw [hidx1, hidx2, hidx3]
    have hpow_comb :
        (-2 : F) ^ (i + 1) * (-((1 - s + s ^ 2) / (2 * s))) ^ (i + 1) =
          ((1 - s + s ^ 2) / s) ^ (i + 1) := by
      rw [← mul_pow]
      congr 1
      field_simp [h2s]
    calc 2 * ((n : F) * (-2 : F) ^ (i + 1) *
          ((Nat.factorial (n + i) : F) /
            ((Nat.factorial (n - i - 1) : F) * (Nat.factorial (2 * i + 2) : F))) *
          (-((1 - s + s ^ 2) / (2 * s))) ^ (i + 1))
        = 2 * (n : F) *
            ((Nat.factorial (n + i) : F) /
              ((Nat.factorial (n - i - 1) : F) * (Nat.factorial (2 * i + 2) : F))) *
            ((-2 : F) ^ (i + 1) * (-((1 - s + s ^ 2) / (2 * s))) ^ (i + 1)) := by ring
      _ = 2 * (n : F) *
            ((Nat.factorial (n + i) : F) /
              ((Nat.factorial (n - i - 1) : F) * (Nat.factorial (2 * i + 2) : F))) *
            ((1 - s + s ^ 2) / s) ^ (i + 1) := by rw [hpow_comb]
      _ = ((1 - s + s ^ 2) / s) *
            ((2 * (n : F) * (Nat.factorial (n + i) : F)) /
              ((Nat.factorial (n - i - 1) : F) * (Nat.factorial (2 * i + 2) : F)) *
              ((1 - s + s ^ 2) / s) ^ i) := by
          rw [pow_succ ((1 - s + s ^ 2) / s) i]
          ring
  have htrinom_sum :
      (∑ i ∈ Finset.range n,
        ((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : F) *
          ((1 - s + s ^ 2) / s) ^ i) =
      ∑ l ∈ Finset.range (2 * n - 1),
        (weavingAlexanderCoeff n l : F) * s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
    have hinner (i : ℕ) (hi : i < n) :
        ((1 - s + s ^ 2) / s) ^ i =
          ∑ l ∈ Finset.range (2 * n - 1),
            (-1 : F) ^ Int.natAbs ((l : ℤ) - (n : ℤ) + (i : ℤ) + 1) *
              (if (l + i + 1 : ℤ) < n then 0 else (trinomialCoeff i (l + i + 1 - n) : F)) *
              s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
      rw [div_pow, one_sub_add_sq_pow_eq_sum, Finset.sum_div]
      have hsub_sum :
          (∑ l ∈ Finset.range (2 * n - 1),
            (-1 : F) ^ Int.natAbs ((l : ℤ) - (n : ℤ) + (i : ℤ) + 1) *
              (if (l + i + 1 : ℤ) < n then 0 else (trinomialCoeff i (l + i + 1 - n) : F)) *
              s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ))) =
          ∑ l ∈ Finset.Ico (n - 1 - i) (n + i),
            (-1 : F) ^ (l + i + 1 - n) * (trinomialCoeff i (l + i + 1 - n) : F) *
              s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
        rw [Finset.range_eq_Ico]
        have hsub : Finset.Ico (n - 1 - i) (n + i) ⊆ Finset.Ico 0 (2 * n - 1) := by
          intro x hx
          simp only [Finset.mem_Ico] at hx ⊢
          omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp only [Finset.mem_Ico] at hl
          have hnotlt : ¬((l + i + 1 : ℤ) < n) := by omega
          have habs : Int.natAbs ((l : ℤ) - (n : ℤ) + (i : ℤ) + 1) = l + i + 1 - n := by omega
          simp [hnotlt, habs]
        · intro l hl hnot
          simp only [Finset.mem_Ico] at hl hnot
          by_cases hlt : (l + i + 1 : ℤ) < n
          · simp [hlt]
          · have htri : trinomialCoeff i (l + i + 1 - n) = 0 :=
              trinomialCoeff_eq_zero_of_gt (by omega)
            simp [hlt, htri]
      rw [hsub_sum, Finset.sum_Ico_eq_sum_range]
      have hlen : n + i - (n - 1 - i) = 2 * i + 1 := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < 2 * i + 1 := Finset.mem_range.mp hm
      have hidx : n - 1 - i + m + i + 1 - n = m := by omega
      rw [hidx]
      have hexp : (((n - 1 - i + m : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) = (m : ℤ) - (i : ℤ) := by
        omega
      rw [hexp, sub_eq_add_neg, zpow_add₀ hs, zpow_neg, zpow_natCast, zpow_natCast]
      ring
    calc (∑ i ∈ Finset.range n,
          ((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : F) *
            ((1 - s + s ^ 2) / s) ^ i)
        = ∑ i ∈ Finset.range n,
            ((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : F) *
              ∑ l ∈ Finset.range (2 * n - 1),
                (-1 : F) ^ Int.natAbs ((l : ℤ) - (n : ℤ) + (i : ℤ) + 1) *
                  (if (l + i + 1 : ℤ) < n then 0 else (trinomialCoeff i (l + i + 1 - n) : F)) *
                  s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hinner i (Finset.mem_range.mp hi)]
      _ = ∑ l ∈ Finset.range (2 * n - 1),
            (weavingAlexanderCoeff n l : F) * s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [weavingAlexanderCoeff, Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hlt : (l + i + 1 : ℤ) < n
          · simp [hlt]
          · simp [hlt]; ring
  calc 2 - 2 * ((∑ k ∈ Finset.range n,
          (n : F) * (-2 : F) ^ (k + 1) * ((Nat.factorial (n + (k + 1) - 1) : F) /
            ((Nat.factorial (n - (k + 1)) : F) * (Nat.factorial (2 * (k + 1)) : F))) *
            (1 - (1 + s + s ^ 2) / (2 * s)) ^ (k + 1)) + 1)
      = -(2 * ∑ k ∈ Finset.range n,
          (n : F) * (-2 : F) ^ (k + 1) * ((Nat.factorial (n + (k + 1) - 1) : F) /
            ((Nat.factorial (n - (k + 1)) : F) * (Nat.factorial (2 * (k + 1)) : F))) *
            (1 - (1 + s + s ^ 2) / (2 * s)) ^ (k + 1)) := by ring
    _ = -(((1 - s + s ^ 2) / s) *
          ∑ i ∈ Finset.range n,
            ((Nat.choose (n + i + 1) (2 * i + 2) + Nat.choose (n + i) (2 * i + 2) : ℕ) : F) *
              ((1 - s + s ^ 2) / s) ^ i) := by rw [hshift_k]
    _ = -((1 - s + s ^ 2) / s) *
          ∑ l ∈ Finset.range (2 * n - 1),
            (weavingAlexanderCoeff n l : F) * s ^ ((l : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
        rw [htrinom_sum]
        ring

/-! ### 5. Three-Strand Burau–Alexander Relation and Theorem 1.2(1) -/

private lemma burau_mulVec_one {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) (b : BraidGroup n) :
    (burau n t b : Matrix (Fin n) (Fin n) R) *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [burau_sigma, coe_burauGL]
    exact burauMatrix_mulVec_one (t : R) i
  | one =>
    simp
  | mul b c hb hc =>
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hc, hb]
  | inv b hb =>
    calc (burau n t b⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ (fun _ ↦ 1)
        = (burau n t b⁻¹ : Matrix (Fin n) (Fin n) R) *ᵥ
            ((burau n t b : Matrix (Fin n) (Fin n) R) *ᵥ (fun _ ↦ 1)) := by rw [hb]
      _ = ((burau n t b⁻¹ : Matrix (Fin n) (Fin n) R) *
            (burau n t b : Matrix (Fin n) (Fin n) R)) *ᵥ (fun _ ↦ 1) := by
          rw [Matrix.mulVec_mulVec]
      _ = (fun _ ↦ 1) := by
          simp only [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
            Matrix.one_mulVec]

/-- **Three-strand Burau–Alexander determinant relation**: for any commutative ring $R$, unit
$t \in R^\times$, and 3-braid $b \in B_3$,
$$(1 + t + t^2) \cdot \mathrm{burauAlexander}(\langle 2, b \rangle, t)
  = t^2 \cdot \det\bigl(\overline{\beta}_3(t)(b) - 1\bigr).$$ -/
theorem one_add_add_sq_mul_burauAlexander_threeStrand {R : Type*} [CommRing R] (t : Rˣ)
    (b : BraidGroup 3) :
    (1 + (t : R) + (t : R) ^ 2) * (⟨2, b⟩ : MarkovBraid).burauAlexander t =
      (t : R) ^ 2 *
        Matrix.det ((reducedBurauCol 3 t b : Matrix (Fin 2) (Fin 2) R) - 1) := by
  let B : Matrix (Fin 3) (Fin 3) R := (burau 3 t b : Matrix (Fin 3) (Fin 3) R) - 1
  let Bbar : Matrix (Fin 2) (Fin 2) R := (reducedBurauCol 3 t b : Matrix (Fin 2) (Fin 2) R) - 1
  have hcol_rel : B * burauColMatrix 3 (t : R) = burauColMatrix 3 (t : R) * Bbar := by
    simp only [B, Bbar, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      burau_mul_burauColMatrix]
  have hrow_sum (r : Fin 3) : B r 0 + B r 1 + B r 2 = 0 := by
    have h1 := congrFun (burau_mulVec_one 3 t b) r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_one] at h1
    dsimp only [B, Matrix.sub_apply, Matrix.one_apply]
    fin_cases r <;> simp at h1 ⊢ <;> linear_combination h1
  have hc00 : burauColMatrix 3 (t : R) 0 0 = (t : R) := by
    simp [burauColMatrix_apply, burauCol_apply, Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc]
  have hc01 : burauColMatrix 3 (t : R) 0 1 = 0 := by
    simp [burauColMatrix_apply, burauCol_apply, Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc]
  have hc10 : burauColMatrix 3 (t : R) 1 0 = -1 := by
    simp [burauColMatrix_apply, burauCol_apply, Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc]
  have hc11 : burauColMatrix 3 (t : R) 1 1 = (t : R) := by
    simp [burauColMatrix_apply, burauCol_apply, Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc]
  have hc20 : burauColMatrix 3 (t : R) 2 0 = 0 := by
    simp [burauColMatrix_apply, burauCol_apply, Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc]
  have hc21 : burauColMatrix 3 (t : R) 2 1 = -1 := by
    simp [burauColMatrix_apply, burauCol_apply, Fin.ext_iff, BraidGroup.val_strand,
      BraidGroup.val_strandSucc]
  have h00 : B 0 0 * (t : R) + B 0 1 * (-1) = (t : R) * Bbar 0 0 := by
    have h := congrFun (congrFun hcol_rel 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h
    simp only [Fin.isValue, hc00, hc01, hc10, hc20] at h
    linear_combination h
  have h01 : B 0 1 * (t : R) + B 0 2 * (-1) = (t : R) * Bbar 0 1 := by
    have h := congrFun (congrFun hcol_rel 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h
    simp only [Fin.isValue, hc00, hc01, hc11, hc21] at h
    linear_combination h
  have h10 : B 1 0 * (t : R) + B 1 1 * (-1) = (-1) * Bbar 0 0 + (t : R) * Bbar 1 0 := by
    have h := congrFun (congrFun hcol_rel 1) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h
    simp only [Fin.isValue, hc00, hc10, hc11, hc20] at h
    linear_combination h
  have h11 : B 1 1 * (t : R) + B 1 2 * (-1) = (-1) * Bbar 0 1 + (t : R) * Bbar 1 1 := by
    have h := congrFun (congrFun hcol_rel 1) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at h
    simp only [Fin.isValue, hc01, hc10, hc11, hc21] at h
    linear_combination h
  have hr0 := hrow_sum 0
  have hr1 := hrow_sum 1
  have hmat2 :
      B.submatrix Fin.castSucc Fin.castSucc * !![(t : R), 1; -1, (t : R) + 1] =
        !![(t : R), 0; -1, (t : R)] * Bbar := by
    ext r c
    fin_cases r <;> fin_cases c
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.submatrix_apply,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination h00
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.submatrix_apply,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination h01 + hr0
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.submatrix_apply,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination h10
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.submatrix_apply,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination h11 + hr1
  have hdet := congrArg Matrix.det hmat2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two !![(t : R), 1; -1, (t : R) + 1],
    Matrix.det_fin_two !![(t : R), 0; -1, (t : R)]] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hdetL :
      (B.submatrix Fin.castSucc Fin.castSucc).det * ((t : R) * ((t : R) + 1) - 1 * -1) =
        (1 + (t : R) + (t : R) ^ 2) * (⟨2, b⟩ : MarkovBraid).burauAlexander t := by
    rw [MarkovBraid.burauAlexander_def]
    dsimp only [B]
    ring
  have hdetR :
      ((t : R) * (t : R) - 0 * -1) * Bbar.det = (t : R) ^ 2 * Bbar.det := by
    ring
  rw [← hdetL, ← hdetR]
  exact hdet

private noncomputable def laurentTUnit (R : Type*) [CommRing R] : (LaurentPolynomial R)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1 : ℤ)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private theorem normalizedBurauAlexander_weavingLink_eq_sum_rat {n : ℕ} (hn : 1 ≤ n) (u : ℚˣ) :
    (weavingLink n).normalizedBurauAlexander u =
      ∑ k ∈ Finset.range (2 * n - 1),
        (weavingAlexanderCoeff n k : ℚ) *
          (-((u ^ 2 : ℚˣ) : ℚ)) ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
  let t : ℚˣ := u ^ 2
  let s : ℚ := -(t : ℚ)
  have hs : s ≠ 0 := neg_ne_zero.mpr t.ne_zero
  have h1s : 1 - s + s ^ 2 ≠ 0 := by
    have hpos : (0 : ℚ) < (s - 1 / 2) ^ 2 + 3 / 4 := by positivity
    linarith
  have h1t : 1 + (t : ℚ) + (t : ℚ) ^ 2 = 1 - s + s ^ 2 := by
    dsimp only [s]; ring
  have hu2 : ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) * (t : ℚ) = 1 := by
    dsimp only [t]
    rw [← Units.val_mul, ← zpow_natCast u 2, ← zpow_add]
    norm_num
  have hdet2 :
      Matrix.det ((reducedBurauCol 3 t (weavingBraid n) : Matrix (Fin 2) (Fin 2) ℚ) - 1) =
        2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) := by
    let M : Matrix (Fin 2) (Fin 2) ℚ :=
      (reducedBurauCol 3 t (weavingBraid n) : Matrix (Fin 2) (Fin 2) ℚ)
    have hdetM : M.det = 1 := by
      have hd := congrArg Units.val (det_reducedBurauCol t (weavingBraid n))
      rw [exponentSum_weavingBraid] at hd
      simpa [M] using hd
    have htrM : Matrix.trace M =
        2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) := by
      have h := trace_reducedBurauCol_generalizedWeavingBraid_eq_chebyshevT t n 1
      simpa [M, weavingBraid_def, quantumInt_one, s] using h
    have hdet_sub : (M - 1).det = 1 - Matrix.trace M + M.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    rw [hdet_sub, hdetM, htrM]
    ring
  have hburau := one_add_add_sq_mul_burauAlexander_threeStrand t (weavingBraid n)
  rw [h1t, hdet2] at hburau
  have hmul :
      (1 - s + s ^ 2) * (weavingLink n).normalizedBurauAlexander u =
      (1 - s + s ^ 2) *
        ∑ k ∈ Finset.range (2 * n - 1),
          (weavingAlexanderCoeff n k : ℚ) * s ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
    rw [MarkovBraid.normalizedBurauAlexander_def, weavingLink_def]
    dsimp only
    rw [exponentSum_weavingBraid]
    simp only [zero_add]
    calc (1 - s + s ^ 2) *
          ((-1 : ℚ) ^ 2 * ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) *
            (⟨2, weavingBraid n⟩ : MarkovBraid).burauAlexander t)
        = ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) *
            ((1 - s + s ^ 2) * (⟨2, weavingBraid n⟩ : MarkovBraid).burauAlexander t) := by ring
      _ = ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) *
            ((t : ℚ) ^ 2 *
              (2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)))) := by
          rw [hburau]
      _ = (((u ^ (-2 : ℤ) : ℚˣ) : ℚ) * (t : ℚ)) * (t : ℚ) *
            (2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
          ring
      _ = (-s) * (2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
          rw [hu2, one_mul]
          dsimp only [s]
          ring
      _ = (-s) * (-((1 - s + s ^ 2) / s) *
            ∑ k ∈ Finset.range (2 * n - 1),
              (weavingAlexanderCoeff n k : ℚ) * s ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) := by
          rw [two_sub_two_mul_chebyshevT_eq_sum hn hs]
      _ = (1 - s + s ^ 2) *
            ∑ k ∈ Finset.range (2 * n - 1),
              (weavingAlexanderCoeff n k : ℚ) * s ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
          field_simp [hs]
  exact mul_left_cancel₀ h1s hmul

private theorem normalizedBurauAlexander_weavingLink_laurent_rat {n : ℕ} (hn : 1 ≤ n) :
    (weavingLink n).normalizedBurauAlexander (laurentTUnit ℚ) =
      ∑ k ∈ Finset.range (2 * n - 1),
        (weavingAlexanderCoeff n k : LaurentPolynomial ℚ) *
          (-1 : LaurentPolynomial ℚ) ^ Int.natAbs ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) *
          LaurentPolynomial.T (2 * ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) := by
  let L : LaurentPolynomial ℚ := (weavingLink n).normalizedBurauAlexander (laurentTUnit ℚ)
  let RLP : LaurentPolynomial ℚ :=
    ∑ k ∈ Finset.range (2 * n - 1),
      (weavingAlexanderCoeff n k : LaurentPolynomial ℚ) *
        (-1 : LaurentPolynomial ℚ) ^ Int.natAbs ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) *
        LaurentPolynomial.T (2 * ((k : ℤ) - ((n - 1 : ℕ) : ℤ)))
  let D : LaurentPolynomial ℚ := L - RLP
  suffices hD : D = 0 from sub_eq_zero.mp hD
  by_contra hD_ne
  let m : ℕ := D.coeff.support.sup Int.natAbs + 1
  have hD_expand :
      D = ∑ d ∈ D.coeff.support, LaurentPolynomial.C (D.coeff d) * LaurentPolynomial.T d := by
    ext a
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
      AddMonoidAlgebra.coeff_single]
    exact DFunLike.congr_fun (Finsupp.sum_single D.coeff).symm a
  let Qpoly : ℚ[X] :=
    ∑ d ∈ D.coeff.support, Polynomial.C (D.coeff d) * Polynomial.X ^ (d + (m : ℤ)).toNat
  have hshift_eq : D * LaurentPolynomial.T (m : ℤ) = Polynomial.toLaurent Qpoly := by
    dsimp only [Qpoly]
    rw [map_sum]
    conv_lhs => rw [hD_expand, Finset.sum_mul]
    refine Finset.sum_congr (rfl : D.coeff.support = D.coeff.support) fun d hd ↦ ?_
    have hd_ge : -(m : ℤ) ≤ d := by
      have hle := Finset.le_sup (f := Int.natAbs) hd
      omega
    have hnonneg : 0 ≤ d + (m : ℤ) := by omega
    have hcast : ((d + (m : ℤ)).toNat : ℤ) = d + (m : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [Polynomial.toLaurent_C_mul_X_pow, hcast, mul_assoc, ← LaurentPolynomial.T_add]
  have hQ_eval (q : ℚ) (hq : q ≠ 0) : Qpoly.eval q = 0 := by
    let uq : ℚˣ := Units.mk0 q hq
    let φ : LaurentPolynomial ℚ →+* ℚ := LaurentPolynomial.eval₂ (RingHom.id ℚ) uq
    have hφ_u : Units.map φ.toMonoidHom (laurentTUnit ℚ) = uq := by
      ext
      simp [φ, laurentTUnit, uq]
    have hφ_L : φ L = (weavingLink n).normalizedBurauAlexander uq := by
      dsimp only [L]
      rw [TauCeti.MarkovBraid.map_normalizedBurauAlexander φ, hφ_u]
    have hφ_RLP :
        φ RLP =
          ∑ k ∈ Finset.range (2 * n - 1),
            (weavingAlexanderCoeff n k : ℚ) *
              (-((uq ^ 2 : ℚˣ) : ℚ)) ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
      dsimp only [RLP]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, map_intCast, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_T]
      set z : ℤ := (k : ℤ) - ((n - 1 : ℕ) : ℤ)
      have ht2 : (((uq ^ (2 * z) : ℚˣ) : ℚ)) = ((uq ^ 2 : ℚˣ) : ℚ) ^ z := by
        rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, ← zpow_natCast (uq : ℚ) 2,
          ← zpow_mul]
        norm_num
      rw [neg_one_pow_natAbs_eq_zpow, ht2, mul_assoc, ← mul_zpow, neg_one_mul]
    have hφ_D : φ D = 0 := by
      dsimp only [D]
      rw [map_sub, hφ_L, hφ_RLP, normalizedBurauAlexander_weavingLink_eq_sum_rat hn uq, sub_self]
    have hφ_poly : φ (Polynomial.toLaurent Qpoly) = Qpoly.eval q := by
      simp [φ, uq, LaurentPolynomial.eval₂_toLaurent]
    rw [← hφ_poly, ← hshift_eq, map_mul, hφ_D, zero_mul]
  have hQ_zero : Qpoly = 0 := by
    by_contra hQ_ne
    let bound : ℕ := Qpoly.roots.toFinset.sup (fun x : ℚ ↦ Int.natAbs ⌈x⌉) + 1
    let r : ℚ := (bound : ℚ)
    have hr_ne : r ≠ 0 := by
      dsimp only [r, bound]
      positivity
    have hr_mem : r ∈ Qpoly.roots := (Polynomial.mem_roots hQ_ne).mpr (hQ_eval r hr_ne)
    have hr_fin : r ∈ Qpoly.roots.toFinset := Multiset.mem_toFinset.mpr hr_mem
    have hle := Finset.le_sup (f := fun x : ℚ ↦ Int.natAbs ⌈x⌉) hr_fin
    have hceil : ⌈r⌉ = (bound : ℤ) := Int.ceil_natCast bound
    have habs : Int.natAbs ⌈r⌉ = bound := by
      rw [hceil]
      exact Int.natAbs_natCast bound
    dsimp only [bound] at hle habs
    omega
  have hDm : D * LaurentPolynomial.T (m : ℤ) = 0 := by
    rw [hshift_eq, hQ_zero, map_zero]
  have hD0 : D = 0 := by
    calc D = D * (LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T (-(m : ℤ))) := by
          rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = (D * LaurentPolynomial.T (m : ℤ)) * LaurentPolynomial.T (-(m : ℤ)) := by
          rw [mul_assoc]
      _ = 0 := by rw [hDm, zero_mul]
  exact hD_ne hD0

/-- **Theorem 1.2(1) (`\label{main}`, Laurent-polynomial form)**: for every $n \ge 1$, every
characteristic-zero field $F$, and every $u \in F^\times$, setting $s = -u^2$, the normalized
Alexander polynomial of the weaving 3-braid link $W(3,n)$ is given by
$$\Delta_{W(3,n)}(s) = \sum_{k=0}^{2n-2} \alpha_{n,k} s^{k - (n - 1)}.$$ -/
theorem normalizedBurauAlexander_weavingLink_eq_sum
    {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) (u : Fˣ) :
    (weavingLink n).normalizedBurauAlexander u =
      ∑ k ∈ Finset.range (2 * n - 1),
        (weavingAlexanderCoeff n k : F) *
          (-((u ^ 2 : Fˣ) : F)) ^ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
  let ψ : LaurentPolynomial ℚ →+* F := LaurentPolynomial.eval₂ (Rat.castHom F) u
  have hψ_u : Units.map ψ.toMonoidHom (laurentTUnit ℚ) = u := by
    ext
    simp [ψ, laurentTUnit]
  have hmap := congrArg ψ (normalizedBurauAlexander_weavingLink_laurent_rat hn)
  rw [TauCeti.MarkovBraid.map_normalizedBurauAlexander ψ, hψ_u] at hmap
  rw [hmap, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_intCast, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_T]
  set z : ℤ := (k : ℤ) - ((n - 1 : ℕ) : ℤ)
  have hu2 : (((u ^ (2 * z) : Fˣ) : F)) = ((u ^ 2 : Fˣ) : F) ^ z := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, ← zpow_natCast (u : F) 2, ← zpow_mul]
    norm_num
  rw [neg_one_pow_natAbs_eq_zpow, hu2, mul_assoc, ← mul_zpow, neg_one_mul]

/-- **Theorem 1.2(1) (`\label{main}`, shifted polynomial form)**: for every $n \ge 1$, every
characteristic-zero field $F$, and every $u \in F^\times$, setting $s = -u^2$,
$$s^{n-1} \Delta_{W(3,n)}(s) = \sum_{k=0}^{2n-2} \alpha_{n,k} s^k.$$ -/
theorem shift_mul_normalizedBurauAlexander_weavingLink_eq_sum
    {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) (u : Fˣ) :
    (-((u ^ 2 : Fˣ) : F)) ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u =
      ∑ k ∈ Finset.range (2 * n - 1),
        (weavingAlexanderCoeff n k : F) * (-((u ^ 2 : Fˣ) : F)) ^ k := by
  set s : F := -((u ^ 2 : Fˣ) : F)
  have hs : s ≠ 0 := neg_ne_zero.mpr (u ^ 2).ne_zero
  rw [normalizedBurauAlexander_weavingLink_eq_sum hn u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_eq_add_neg, zpow_add₀ hs, zpow_natCast, zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (n - 1) hs]

end Papers.arxiv_2303_11398
