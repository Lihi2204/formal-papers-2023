module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev Polynomial and Trigonometric Binomial Summation Identities

Lean 4 formalization (under standard Lean axioms) of the Chebyshev polynomial binomial expansions
and associated trigonometric summation identities from Section 4 of Kunle Adegoke, Robert Frontczak,
and Taras Goy, *Fibonacci sums modulo 5* (`arXiv:2311.07610v1`).

## Main declarations

- **Chebyshev polynomial binomial expansions**:
  `Papers.arxiv_2311_07610.mul_sum_choose_one_sub_X_pow_eq_T`,
  `Papers.arxiv_2311_07610.mul_sum_choose_one_add_X_pow_eq_neg_one_pow_mul_T`,
  `Papers.arxiv_2311_07610.mul_sum_choose_one_sub_pow_eq_T_eval`,
  `Papers.arxiv_2311_07610.mul_sum_choose_one_add_pow_eq_neg_one_pow_mul_T_eval`,
  `Papers.arxiv_2311_07610.sum_choose_one_sub_X_pow_eq_neg_one_pow_mul_U`,
  `Papers.arxiv_2311_07610.sum_choose_one_add_X_pow_eq_U`,
  `Papers.arxiv_2311_07610.sum_choose_one_sub_pow_eq_neg_one_pow_mul_U_eval`,
  `Papers.arxiv_2311_07610.sum_choose_one_add_pow_eq_U_eval`,
  `Papers.arxiv_2311_07610.sum_choose_X_odd_pow_eq_U`,
  `Papers.arxiv_2311_07610.sum_choose_odd_pow_eq_U_eval`,
  `Papers.arxiv_2311_07610.sum_choose_X_even_pow_eq_U`,
  `Papers.arxiv_2311_07610.sum_choose_even_pow_eq_U_eval`.
- **Complex and real trigonometric binomial sums**:
  `Papers.arxiv_2311_07610.complex_mul_sum_choose_sin_half_even_pow_eq_cos_mul`,
  `Papers.arxiv_2311_07610.complex_mul_sum_choose_cos_half_even_pow_eq_cos_mul`,
  `Papers.arxiv_2311_07610.complex_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul`,
  `Papers.arxiv_2311_07610.complex_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul_div_sin`,
  `Papers.arxiv_2311_07610.complex_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul`,
  `Papers.arxiv_2311_07610.complex_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul_div_sin`,
  `Papers.arxiv_2311_07610.complex_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul`,
  `Papers.arxiv_2311_07610.complex_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul_div_sin`,
  `Papers.arxiv_2311_07610.real_mul_sum_choose_sin_half_even_pow_eq_cos_mul`,
  `Papers.arxiv_2311_07610.real_mul_sum_choose_cos_half_even_pow_eq_cos_mul`,
  `Papers.arxiv_2311_07610.real_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul`,
  `Papers.arxiv_2311_07610.real_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul_div_sin`,
  `Papers.arxiv_2311_07610.real_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul`,
  `Papers.arxiv_2311_07610.real_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul_div_sin`,
  `Papers.arxiv_2311_07610.real_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul`,
  `Papers.arxiv_2311_07610.real_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul_div_sin`.

## Source correspondence

- `arXiv:2311.07610v1`, Section 4:
  - Lemma 6 proof identity (`\label{eq.krxoelz}`, line 468):
    `Papers.arxiv_2311_07610.mul_sum_choose_one_sub_X_pow_eq_T`,
    `Papers.arxiv_2311_07610.mul_sum_choose_one_add_X_pow_eq_neg_one_pow_mul_T`,
    `Papers.arxiv_2311_07610.mul_sum_choose_one_sub_pow_eq_T_eval`,
    `Papers.arxiv_2311_07610.mul_sum_choose_one_add_pow_eq_neg_one_pow_mul_T_eval`.
  - Lemma 6 (`\label{eq.n1t72km}`, lines 458–464):
    `Papers.arxiv_2311_07610.complex_mul_sum_choose_sin_half_even_pow_eq_cos_mul`,
    `Papers.arxiv_2311_07610.complex_mul_sum_choose_cos_half_even_pow_eq_cos_mul`,
    `Papers.arxiv_2311_07610.real_mul_sum_choose_sin_half_even_pow_eq_cos_mul`,
    `Papers.arxiv_2311_07610.real_mul_sum_choose_cos_half_even_pow_eq_cos_mul`.
  - Lemma 8 proof identities (lines 598–599):
    `Papers.arxiv_2311_07610.sum_choose_one_sub_X_pow_eq_neg_one_pow_mul_U`,
    `Papers.arxiv_2311_07610.sum_choose_one_add_X_pow_eq_U`,
    `Papers.arxiv_2311_07610.sum_choose_one_sub_pow_eq_neg_one_pow_mul_U_eval`,
    `Papers.arxiv_2311_07610.sum_choose_one_add_pow_eq_U_eval`,
    `Papers.arxiv_2311_07610.sum_choose_X_odd_pow_eq_U`,
    `Papers.arxiv_2311_07610.sum_choose_odd_pow_eq_U_eval`.
  - Lemma 8 (`\label{eq.jphe5qh}`, lines 587–593):
    `Papers.arxiv_2311_07610.complex_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul`,
    `Papers.arxiv_2311_07610.complex_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul_div_sin`,
    `Papers.arxiv_2311_07610.complex_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul`,
    `Papers.arxiv_2311_07610.complex_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul_div_sin`,
    `Papers.arxiv_2311_07610.real_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul`,
    `Papers.arxiv_2311_07610.real_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul_div_sin`,
    `Papers.arxiv_2311_07610.real_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul`,
    `Papers.arxiv_2311_07610.real_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul_div_sin`.
  - Lemma 9 proof identity (line 704):
    `Papers.arxiv_2311_07610.sum_choose_X_even_pow_eq_U`,
    `Papers.arxiv_2311_07610.sum_choose_even_pow_eq_U_eval`.
  - Lemma 9 (`\label{lem9}`, lines 695–700):
    `Papers.arxiv_2311_07610.complex_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul`,
    `Papers.arxiv_2311_07610.complex_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul_div_sin`,
    `Papers.arxiv_2311_07610.real_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul`,
    `Papers.arxiv_2311_07610.real_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul_div_sin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_07610

section
open scoped Polynomial
open Polynomial.Chebyshev

private lemma neg_one_pow_mul_self {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← mul_pow]; norm_num

private lemma add_sum_two_mul {R : Type*} [CommRing R] {a2 a0 a1 s2 s0 s1 t1 : R}
    (h0 : a2 + a0 = 2 * a1) (hsucc : s2 + s0 = 2 * s1 + t1) :
    (s2 + a2) + (s0 + a0) = 2 * (s1 + a1) + t1 := by linear_combination h0 + hsucc

private lemma choose_second_diff (m r : ℕ) :
    (m + 2).choose (r + 2) + m.choose (r + 2) = 2 * (m + 1).choose (r + 2) + m.choose r := by
  have h1 : (m + 2).choose (r + 2) = (m + 1).choose (r + 1) + (m + 1).choose (r + 2) :=
    Nat.choose_succ_succ (m + 1) (r + 1)
  have h2 : (m + 1).choose (r + 2) = m.choose (r + 1) + m.choose (r + 2) :=
    Nat.choose_succ_succ m (r + 1)
  have h3 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ m r
  omega

private def chebyshevTCoeff (n k : ℕ) : ℕ :=
  (n + k).choose (2 * k) + (n + k - 1).choose (2 * k)

private lemma chebyshevTCoeff_of_lt {n k : ℕ} (h : n < k) : chebyshevTCoeff n k = 0 := by
  simp [chebyshevTCoeff, Nat.choose_eq_zero_of_lt (by omega : n + k < 2 * k),
    Nat.choose_eq_zero_of_lt (by omega : n + k - 1 < 2 * k)]

private lemma chebyshevTCoeff_zero (n : ℕ) : chebyshevTCoeff n 0 = 2 := by simp [chebyshevTCoeff]

private lemma chebyshevTCoeff_rec {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    chebyshevTCoeff (n + 2) (k + 1) + chebyshevTCoeff n (k + 1) =
      2 * chebyshevTCoeff (n + 1) (k + 1) + chebyshevTCoeff (n + 1) k := by
  have ha := choose_second_diff (n + k + 1) (2 * k)
  have hb := choose_second_diff (n + k) (2 * k)
  rw [show n + k + 1 + 2 = n + k + 3 by omega, show n + k + 1 + 1 = n + k + 2 by omega] at ha
  dsimp only [chebyshevTCoeff]
  rw [show n + 2 + (k + 1) = n + k + 3 by omega, show n + k + 3 - 1 = n + k + 2 by omega,
    show n + (k + 1) = n + k + 1 by omega, show n + k + 1 - 1 = n + k by omega,
    show n + 1 + (k + 1) = n + k + 2 by omega, show n + k + 2 - 1 = n + k + 1 by omega,
    show n + 1 + k = n + k + 1 by omega, show n + k + 1 - 1 = n + k by omega,
    show 2 * (k + 1) = 2 * k + 2 by omega]
  omega

private lemma two_mul_choose_eq_mul_chebyshevTCoeff {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    2 * n * (n + k).choose (n - k) = (n + k) * chebyshevTCoeff n k := by
  have hsymm : (n + k).choose (n - k) = (n + k).choose (2 * k) := by
    rw [← Nat.choose_symm (by omega : 2 * k ≤ n + k), show n + k - 2 * k = n - k by omega]
  have habs : (n - k) * (n + k).choose (2 * k) = (n + k) * (n + k - 1).choose (2 * k) := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [Nat.choose_eq_zero_of_lt (by omega : k + k - 1 < 2 * k)]
    · have h1 := Nat.add_one_mul_choose_eq (n + k - 1) (n - k - 1)
      rw [show n + k - 1 + 1 = n + k by omega, show n - k - 1 + 1 = n - k by omega] at h1
      have hs1 : (n + k - 1).choose (n - k - 1) = (n + k - 1).choose (2 * k) := by
        rw [← Nat.choose_symm (by omega : 2 * k ≤ n + k - 1),
          show n + k - 1 - 2 * k = n - k - 1 by omega]
      rw [hs1, hsymm] at h1; linarith
  rw [hsymm, chebyshevTCoeff, show 2 * n = (n + k) + (n - k) by omega, Nat.add_mul, habs,
    Nat.mul_add]

private noncomputable def chebyshevTSum (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (chebyshevTCoeff n k : R) * (-2 * (1 - Polynomial.X)) ^ k

private lemma chebyshevTSum_eq_of_le {R : Type*} [CommRing R] {n N : ℕ} (hN : n ≤ N) :
    chebyshevTSum R n = ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (chebyshevTCoeff n k : R) * (-2 * (1 - Polynomial.X)) ^ k := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnk ↦ ?_
  simp only [Finset.mem_range] at hk hnk; simp [chebyshevTCoeff_of_lt (by omega : n < k)]

private lemma chebyshevTSum_add_two {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    chebyshevTSum R (n + 2) = 2 * Polynomial.X * chebyshevTSum R (n + 1) - chebyshevTSum R n := by
  set Y : R[X] := -2 * (1 - Polynomial.X)
  have hY : (2 * Polynomial.X : R[X]) = 2 + Y := by dsimp only [Y]; ring
  have hmul : Y * chebyshevTSum R (n + 1) =
      ∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff (n + 1) k : R) * Y ^ (k + 1) := by
    unfold chebyshevTSum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Y * (Polynomial.C (chebyshevTCoeff (n + 1) k : R) * Y ^ k) =
      Polynomial.C (chebyshevTCoeff (n + 1) k : R) * Y ^ (k + 1); ring
  have h0 : Polynomial.C (chebyshevTCoeff (n + 2) 0 : R) * Y ^ 0 +
      Polynomial.C (chebyshevTCoeff n 0 : R) * Y ^ 0 =
      2 * (Polynomial.C (chebyshevTCoeff (n + 1) 0 : R) * Y ^ 0) := by
    simp only [chebyshevTCoeff_zero, pow_zero, mul_one, Nat.cast_ofNat, map_ofNat]; ring
  have hsucc :
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff (n + 2) (k + 1) : R) *
          Y ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff n (k + 1) : R) *
          Y ^ (k + 1)) =
      2 * (∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff (n + 1) (k + 1) : R) *
          Y ^ (k + 1)) +
        ∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff (n + 1) k : R) *
          Y ^ (k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hr : (chebyshevTCoeff (n + 2) (k + 1) : R) + (chebyshevTCoeff n (k + 1) : R) =
        2 * (chebyshevTCoeff (n + 1) (k + 1) : R) + (chebyshevTCoeff (n + 1) k : R) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → R) (chebyshevTCoeff_rec hn k)
    have hC : Polynomial.C (chebyshevTCoeff (n + 2) (k + 1) : R) +
        Polynomial.C (chebyshevTCoeff n (k + 1) : R) =
        2 * Polynomial.C (chebyshevTCoeff (n + 1) (k + 1) : R) +
          Polynomial.C (chebyshevTCoeff (n + 1) k : R) := by
      rw [← map_add, hr, map_add, map_mul, map_ofNat]
    linear_combination hC * Y ^ (k + 1)
  have hs2 : chebyshevTSum R (n + 2) =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff (n + 2) (k + 1) : R) *
        Y ^ (k + 1)) + Polynomial.C (chebyshevTCoeff (n + 2) 0 : R) * Y ^ 0 :=
    Finset.sum_range_succ' _ (n + 2)
  have hs1 : chebyshevTSum R (n + 1) =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff (n + 1) (k + 1) : R) *
        Y ^ (k + 1)) + Polynomial.C (chebyshevTCoeff (n + 1) 0 : R) * Y ^ 0 := by
    rw [chebyshevTSum_eq_of_le (R := R) (n := n + 1) (N := n + 2) (by omega)]
    exact Finset.sum_range_succ' _ (n + 2)
  have hs0 : chebyshevTSum R n =
      (∑ k ∈ Finset.range (n + 2), Polynomial.C (chebyshevTCoeff n (k + 1) : R) *
        Y ^ (k + 1)) + Polynomial.C (chebyshevTCoeff n 0 : R) * Y ^ 0 := by
    rw [chebyshevTSum_eq_of_le (R := R) (n := n) (N := n + 2) (by omega)]
    exact Finset.sum_range_succ' _ (n + 2)
  have hsum : chebyshevTSum R (n + 2) + chebyshevTSum R n =
      2 * chebyshevTSum R (n + 1) + Y * chebyshevTSum R (n + 1) := by
    rw [hmul, hs2, hs1, hs0]
    exact add_sum_two_mul h0 hsucc
  calc
    chebyshevTSum R (n + 2) =
        (chebyshevTSum R (n + 2) + chebyshevTSum R n) - chebyshevTSum R n := by abel
    _ = (2 * chebyshevTSum R (n + 1) + Y * chebyshevTSum R (n + 1)) - chebyshevTSum R n := by
      rw [hsum]
    _ = 2 * Polynomial.X * chebyshevTSum R (n + 1) - chebyshevTSum R n := by rw [hY, add_mul]

private lemma chebyshevTSum_eq_two_mul_T {R : Type*} [CommRing R] (m : ℕ) :
    chebyshevTSum R (m + 1) = 2 * Polynomial.Chebyshev.T R (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    unfold chebyshevTSum chebyshevTCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [T_one, map_ofNat]
    ring
  | one =>
    unfold chebyshevTSum chebyshevTCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [show ((1 : ℕ) : ℤ) + 1 = 2 by rfl, T_two, map_ofNat]
    ring
  | more m ih1 ih2 =>
    have hrec := chebyshevTSum_add_two (R := R) (n := m + 1) (by omega)
    have hT := T_add_two R ((m : ℤ) + 1)
    rw [show m + 2 + 1 = m + 1 + 2 by omega, hrec, ih2, ih1,
      show ((m + 2 : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + 2 by push_cast; ring, hT]
    push_cast
    ring

private lemma T_natCast_comp_neg_X {R : Type*} [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.T R n).comp (-Polynomial.X) =
      (-1 : R[X]) ^ n * Polynomial.Chebyshev.T R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    push_cast at ih2 ⊢
    rw [T_add_two, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp, ih1, ih2]
    ring

private lemma U_natCast_comp_neg_X {R : Type*} [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.U R n).comp (-Polynomial.X) =
      (-1 : R[X]) ^ n * Polynomial.Chebyshev.U R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    push_cast at ih2 ⊢
    rw [U_add_two, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.ofNat_comp, Polynomial.X_comp, ih1, ih2]
    ring

private lemma neg_one_pow_sub_mul_pow {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n) (a : R) :
    (-1 : R) ^ n * (-a) ^ k = (-1 : R) ^ (n - k) * a ^ k := by
  have hn : (-1 : R) ^ n = (-1 : R) ^ (n - k) * (-1 : R) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have ha : (-a) ^ k = (-1 : R) ^ k * a ^ k := by rw [← mul_pow]; ring_nf
  rw [hn, ha, mul_assoc ((-1 : R) ^ (n - k)), ← mul_assoc ((-1 : R) ^ k),
    neg_one_pow_mul_self, one_mul]

private lemma neg_one_pow_sub_mul_two_pow {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n) :
    (-1 : K) ^ n * (-2 : K) ^ k = (-1 : K) ^ (n - k) * (2 : K) ^ k :=
  neg_one_pow_sub_mul_pow hk 2

/-- Binomial expansion of the $n$-th Chebyshev polynomial of the first kind $T_n(X)$ in powers of
$1 - X$ over any field of characteristic zero, for every integer $n \ge 1$. -/
theorem mul_sum_choose_one_sub_X_pow_eq_T {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    Polynomial.C (n : K) * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K)) *
        (1 - Polynomial.X) ^ k =
      Polynomial.Chebyshev.T K n := by
  have hmain : chebyshevTSum K n = 2 * Polynomial.Chebyshev.T K n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_comm] using chebyshevTSum_eq_two_mul_T (R := K) m
  have hlhs :
      Polynomial.C (2 : K) * (Polynomial.C (n : K) * ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K)) *
          (1 - Polynomial.X) ^ k) =
      chebyshevTSum K n := by
    unfold chebyshevTSum
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnk_ne : ((n + k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hid : (2 : K) * (n : K) * (((n + k).choose (n - k) : ℕ) : K) =
        ((n + k : ℕ) : K) * (chebyshevTCoeff n k : K) := by
      exact_mod_cast two_mul_choose_eq_mul_chebyshevTCoeff hn hle
    have hdiv : (2 : K) * (n : K) * ((-2 : K) ^ k / ((n + k : ℕ) : K) *
          ((n + k).choose (n - k) : K)) = (chebyshevTCoeff n k : K) * (-2 : K) ^ k := by
      rw [show (2 : K) * (n : K) * ((-2 : K) ^ k / ((n + k : ℕ) : K) *
            ((n + k).choose (n - k) : K)) =
          ((2 : K) * (n : K) * ((n + k).choose (n - k) : K)) / ((n + k : ℕ) : K) * (-2 : K) ^ k by
        ring, hid, mul_div_cancel_left₀ _ hnk_ne]
    rw [← mul_assoc, ← map_mul, ← map_mul, hdiv, map_mul, mul_pow,
      show (-2 : K[X]) = Polynomial.C (-2 : K) by rw [map_neg, map_ofNat], ← map_pow, mul_assoc]
  have h2 : Polynomial.C (2⁻¹ : K) * (2 : K[X]) = 1 := by
    rw [show (2 : K[X]) = Polynomial.C (2 : K) by rw [map_ofNat], ← map_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one]
  calc
    Polynomial.C (n : K) * ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K)) *
          (1 - Polynomial.X) ^ k =
        Polynomial.C (2⁻¹ : K) * (2 * Polynomial.Chebyshev.T K n) := by
      rw [← hmain, ← hlhs, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one, one_mul]
    _ = Polynomial.Chebyshev.T K n := by rw [← mul_assoc, h2, one_mul]

/-- Binomial expansion of $(-1)^n T_n(X)$ in powers of $1 + X$ over any field of characteristic
zero, for every integer $n \ge 1$. -/
theorem mul_sum_choose_one_add_X_pow_eq_neg_one_pow_mul_T {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.C (n : K) * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K)) *
        (1 + Polynomial.X) ^ k =
      (-1 : K[X]) ^ n * Polynomial.Chebyshev.T K n := by
  have h := congrArg (fun p : K[X] ↦ p.comp (-Polynomial.X))
    (mul_sum_choose_one_sub_X_pow_eq_T (K := K) hn)
  rw [T_natCast_comp_neg_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sum_comp] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp, sub_neg_eq_add]

/-- Pointwise evaluation of the $(1 - x)^k$ binomial expansion of the $n$-th Chebyshev polynomial
of the first kind $T_n(x)$ over any field of characteristic zero, for $n \ge 1$. -/
theorem mul_sum_choose_one_sub_pow_eq_T_eval {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (x : K) :
    (n : K) * ∑ k ∈ Finset.range (n + 1),
      (-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K) * (1 - x) ^ k =
      (Polynomial.Chebyshev.T K n).eval x := by
  have h := congrArg (Polynomial.eval x) (mul_sum_choose_one_sub_X_pow_eq_T (K := K) hn)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] using h

/-- Pointwise evaluation of the $(1 + x)^k$ binomial expansion of $(-1)^n T_n(x)$ over any field
of characteristic zero, for $n \ge 1$. -/
theorem mul_sum_choose_one_add_pow_eq_neg_one_pow_mul_T_eval {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (n : K) * ∑ k ∈ Finset.range (n + 1),
      (-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K) * (1 + x) ^ k =
      (-1 : K) ^ n * (Polynomial.Chebyshev.T K n).eval x := by
  have h := congrArg (Polynomial.eval x)
    (mul_sum_choose_one_add_X_pow_eq_neg_one_pow_mul_T (K := K) hn)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_neg] using h

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext k
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

/-- Binomial expansion of the Chebyshev polynomial of the second kind $U_{n - 1}(X)$ in powers of
$1 + X$ over any field of characteristic zero, for $n \ge 1$. -/
theorem sum_choose_one_add_X_pow_eq_U {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
      Polynomial.C ((-1 : K) ^ (n - k) * (2 : K) ^ k * (k : K) / ((n + k : ℕ) : K) *
        ((n + k).choose (n - k) : K)) * (1 + Polynomial.X) ^ (k - 1) =
      Polynomial.Chebyshev.U K (n - 1) := by
  have h0 := mul_sum_choose_one_add_X_pow_eq_neg_one_pow_mul_T (K := K) hn
  rw [show (-1 : K[X]) ^ n = Polynomial.C ((-1 : K) ^ n) by simp] at h0
  have hd := congrArg Polynomial.derivative h0
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, T_derivative_eq_U,
    map_sum] at hd
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)] at hd
  have hzero : Polynomial.derivative
      (Polynomial.C ((-2 : K) ^ 0 / ((n + 0 : ℕ) : K) * ((n + 0).choose (n - 0) : K)) *
        (1 + Polynomial.X) ^ 0) = 0 := by
    simp
  rw [hzero, zero_add] at hd
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale := congrArg (fun p : K[X] ↦ Polynomial.C ((-1 : K) ^ n * (n : K)⁻¹) * p) hd
  have hrhs : Polynomial.C ((-1 : K) ^ n * (n : K)⁻¹) *
      (Polynomial.C ((-1 : K) ^ n) * (((n : ℤ) : K[X]) * Polynomial.Chebyshev.U K (n - 1))) =
      Polynomial.Chebyshev.U K (n - 1) := by
    rw [show ((n : ℤ) : K[X]) = Polynomial.C (n : K) by
      rw [Int.cast_natCast, Polynomial.C_eq_natCast], ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul]
    have h1 : (-1 : K) ^ n * (n : K)⁻¹ * (-1 : K) ^ n * (n : K) = 1 := by
      linear_combination (norm := ring)
        ((n : K)⁻¹ * (n : K)) * neg_one_pow_mul_self (R := K) n + inv_mul_cancel₀ hn_ne
    rw [h1, map_one, one_mul]
  rw [hrhs, ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one,
    Finset.mul_sum] at hscale
  rw [← hscale]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  linear_combination ((k : K) / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K)) *
    (neg_one_pow_sub_mul_two_pow (K := K) hle).symm

/-- Binomial expansion of $(-1)^{n - 1} U_{n - 1}(X)$ in powers of $1 - X$ over any field of
characteristic zero, for $n \ge 1$. -/
theorem sum_choose_one_sub_X_pow_eq_neg_one_pow_mul_U {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
      Polynomial.C ((-1 : K) ^ (n - k) * (2 : K) ^ k * (k : K) / ((n + k : ℕ) : K) *
        ((n + k).choose (n - k) : K)) * (1 - Polynomial.X) ^ (k - 1) =
      (-1 : K[X]) ^ (n - 1) * Polynomial.Chebyshev.U K (n - 1) := by
  have h := congrArg (fun p : K[X] ↦ p.comp (-Polynomial.X))
    (sum_choose_one_add_X_pow_eq_U (K := K) hn)
  have hidx : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hidx, U_natCast_comp_neg_X, ← hidx, Polynomial.sum_comp] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.X_comp, sub_eq_add_neg]

/-- Pointwise evaluation of the $(1 - x)^{k - 1}$ binomial expansion of
$(-1)^{n - 1} U_{n - 1}(x)$ over any field of characteristic zero, for $n \ge 1$. -/
theorem sum_choose_one_sub_pow_eq_neg_one_pow_mul_U_eval {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (x : K) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : K) ^ (n - k) * (2 : K) ^ k * (k : K) / ((n + k : ℕ) : K) *
        ((n + k).choose (n - k) : K) * (1 - x) ^ (k - 1) =
      (-1 : K) ^ (n - 1) * (Polynomial.Chebyshev.U K (n - 1)).eval x := by
  have h := congrArg (Polynomial.eval x)
    (sum_choose_one_sub_X_pow_eq_neg_one_pow_mul_U (K := K) hn)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_neg] using h

/-- Pointwise evaluation of the $(1 + x)^{k - 1}$ binomial expansion of $U_{n - 1}(x)$ over any
field of characteristic zero, for $n \ge 1$. -/
theorem sum_choose_one_add_pow_eq_U_eval {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (x : K) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : K) ^ (n - k) * (2 : K) ^ k * (k : K) / ((n + k : ℕ) : K) *
        ((n + k).choose (n - k) : K) * (1 + x) ^ (k - 1) =
      (Polynomial.Chebyshev.U K (n - 1)).eval x := by
  have h := congrArg (Polynomial.eval x) (sum_choose_one_add_X_pow_eq_U (K := K) hn)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] using h

/-- Odd-degree monomial expansion of the Chebyshev polynomial of the second kind $U_{2n - 1}(X)$
over any field of characteristic zero, for $n \ge 1$. -/
theorem sum_choose_X_odd_pow_eq_U {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
      Polynomial.C ((-1 : K) ^ (n - k) * (4 : K) ^ k * (k : K) / ((n + k : ℕ) : K) *
        ((n + k).choose (n - k) : K)) * Polynomial.X ^ (2 * k - 1) =
      Polynomial.Chebyshev.U K (2 * n - 1) := by
  have h0 := congrArg (fun p : K[X] ↦ p.comp (Polynomial.Chebyshev.T K 2))
    (mul_sum_choose_one_add_X_pow_eq_neg_one_pow_mul_T (K := K) hn)
  rw [show (-1 : K[X]) ^ n = Polynomial.C ((-1 : K) ^ n) by simp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.sum_comp, ← T_mul K n 2, show (n : ℤ) * 2 = 2 * (n : ℤ) by ring] at h0
  have h0' :
      Polynomial.C (n : K) * ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K) *
          (2 : K) ^ k) * Polynomial.X ^ (2 * k) =
      Polynomial.C ((-1 : K) ^ n) * Polynomial.Chebyshev.T K (2 * n) := by
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp, T_two,
      show (1 + (2 * Polynomial.X ^ 2 - 1) : K[X]) = Polynomial.C (2 : K) * Polynomial.X ^ 2 by
        rw [map_ofNat]; ring,
      mul_pow, ← pow_mul, ← map_pow, ← mul_assoc, ← map_mul]
  have hd := congrArg Polynomial.derivative h0'
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, T_derivative_eq_U,
    map_sum, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)] at hd
  have hzero : Polynomial.derivative
      (Polynomial.C ((-2 : K) ^ 0 / ((n + 0 : ℕ) : K) * ((n + 0).choose (n - 0) : K) *
        (2 : K) ^ 0) * Polynomial.X ^ (2 * 0)) = 0 := by
    simp
  rw [hzero, zero_add] at hd
  have h2n_ne : (2 * (n : K)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hscale := congrArg (fun p : K[X] ↦ Polynomial.C ((-1 : K) ^ n * (2 * (n : K))⁻¹) * p) hd
  have hrhs : Polynomial.C ((-1 : K) ^ n * (2 * (n : K))⁻¹) *
      (Polynomial.C ((-1 : K) ^ n) *
        (((2 * (n : ℤ) : ℤ) : K[X]) * Polynomial.Chebyshev.U K (2 * n - 1))) =
      Polynomial.Chebyshev.U K (2 * n - 1) := by
    rw [show ((2 * (n : ℤ) : ℤ) : K[X]) = Polynomial.C (2 * (n : K)) by
      rw [← Polynomial.C_eq_intCast]; push_cast; rfl, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
    have h1 : (-1 : K) ^ n * (2 * (n : K))⁻¹ * (-1 : K) ^ n * (2 * (n : K)) = 1 := by
      linear_combination (norm := ring)
        ((2 * (n : K))⁻¹ * (2 * (n : K))) * neg_one_pow_mul_self (R := K) n +
          inv_mul_cancel₀ h2n_ne
    rw [h1, map_one, one_mul]
  rw [hrhs, ← mul_assoc, ← map_mul, Finset.mul_sum] at hscale
  rw [← hscale]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  have hsign := neg_one_pow_sub_mul_two_pow (K := K) hle
  have h4 : (2 : K) ^ k * (2 : K) ^ k = (4 : K) ^ k := by rw [← mul_pow]; norm_num
  have hinv : (2 * (n : K))⁻¹ * (n : K) * ((2 * k : ℕ) : K) = (k : K) := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      show (2 * (n : K))⁻¹ * (n : K) * (2 * (k : K)) =
        ((2 * (n : K))⁻¹ * (2 * (n : K))) * (k : K) by ring,
      inv_mul_cancel₀ h2n_ne, one_mul]
  calc
    (-1 : K) ^ (n - k) * (4 : K) ^ k * (k : K) / ((n + k : ℕ) : K) *
        ((n + k).choose (n - k) : K) =
        ((-1 : K) ^ (n - k) * (2 : K) ^ k) * (2 : K) ^ k / ((n + k : ℕ) : K) *
          ((n + k).choose (n - k) : K) * ((2 * (n : K))⁻¹ * (n : K) * ((2 * k : ℕ) : K)) := by
      rw [← h4, hinv]; ring
    _ = (-1 : K) ^ n * (2 * (n : K))⁻¹ * (n : K) *
        ((-2 : K) ^ k / ((n + k : ℕ) : K) * ((n + k).choose (n - k) : K) * (2 : K) ^ k) *
          ((2 * k : ℕ) : K) := by rw [← hsign]; ring

/-- Pointwise evaluation of the odd-power binomial expansion of $U_{2n - 1}(x)$ over any field of
characteristic zero, for $n \ge 1$. -/
theorem sum_choose_odd_pow_eq_U_eval {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (x : K) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : K) ^ (n - k) * (4 : K) ^ k * (k : K) / ((n + k : ℕ) : K) *
        ((n + k).choose (n - k) : K) * x ^ (2 * k - 1) =
      (Polynomial.Chebyshev.U K (2 * n - 1)).eval x := by
  have h := congrArg (Polynomial.eval x) (sum_choose_X_odd_pow_eq_U (K := K) hn)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] using h

private lemma U_two_mul_add_two {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (2 * (n + 2 : ℕ)) =
      (4 * Polynomial.X ^ 2 - 2) * Polynomial.Chebyshev.U R (2 * (n + 1 : ℕ)) -
        Polynomial.Chebyshev.U R (2 * n) := by
  have h1 := U_add_two R (2 * (n : ℤ) + 2)
  have h2 := U_add_two R (2 * (n : ℤ) + 1)
  have h3 := U_add_two R (2 * (n : ℤ))
  push_cast
  rw [show 2 * ((n : ℤ) + 2) = 2 * (n : ℤ) + 2 + 2 by ring,
    show 2 * ((n : ℤ) + 1) = 2 * (n : ℤ) + 2 by ring]
  rw [show 2 * (n : ℤ) + 1 + 2 = 2 * (n : ℤ) + 2 + 1 by ring,
    show 2 * (n : ℤ) + 1 + 1 = 2 * (n : ℤ) + 2 by ring] at h2
  linear_combination h1 + 2 * (Polynomial.X : R[X]) * h2 + h3

private noncomputable def chebyshevUSum (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((n + k).choose (2 * k) : ℕ) : R) * (-4 * Polynomial.X ^ 2) ^ k

private lemma chebyshevUSum_eq_of_le {R : Type*} [CommRing R] {n N : ℕ} (hN : n ≤ N) :
    chebyshevUSum R n =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (((n + k).choose (2 * k) : ℕ) : R) * (-4 * Polynomial.X ^ 2) ^ k := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnk ↦ ?_
  simp only [Finset.mem_range] at hk hnk
  simp [Nat.choose_eq_zero_of_lt (by omega : n + k < 2 * k)]

private lemma chebyshevUSum_add_two {R : Type*} [CommRing R] (n : ℕ) :
    chebyshevUSum R (n + 2) =
      (2 - 4 * Polynomial.X ^ 2) * chebyshevUSum R (n + 1) - chebyshevUSum R n := by
  set Z : R[X] := -4 * Polynomial.X ^ 2
  have hZ : (2 - 4 * Polynomial.X ^ 2 : R[X]) = 2 + Z := by
    dsimp only [Z]
    ring
  have hmul : Z * chebyshevUSum R (n + 1) =
      ∑ k ∈ Finset.range (n + 2),
        Polynomial.C (((n + 1 + k).choose (2 * k) : ℕ) : R) * Z ^ (k + 1) := by
    unfold chebyshevUSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change Z * (Polynomial.C (((n + 1 + k).choose (2 * k) : ℕ) : R) * Z ^ k) =
      Polynomial.C (((n + 1 + k).choose (2 * k) : ℕ) : R) * Z ^ (k + 1)
    ring
  have h0 : Polynomial.C (((n + 2 + 0).choose (2 * 0) : ℕ) : R) * Z ^ 0 +
      Polynomial.C (((n + 0).choose (2 * 0) : ℕ) : R) * Z ^ 0 =
      2 * (Polynomial.C (((n + 1 + 0).choose (2 * 0) : ℕ) : R) * Z ^ 0) := by
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, mul_one]
    ring
  have hsucc :
      (∑ k ∈ Finset.range (n + 2),
          Polynomial.C (((n + 2 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) * Z ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 2),
          Polynomial.C (((n + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) * Z ^ (k + 1)) =
      2 * (∑ k ∈ Finset.range (n + 2),
          Polynomial.C (((n + 1 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) * Z ^ (k + 1)) +
        ∑ k ∈ Finset.range (n + 2),
          Polynomial.C (((n + 1 + k).choose (2 * k) : ℕ) : R) * Z ^ (k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnat : (n + 2 + (k + 1)).choose (2 * (k + 1)) + (n + (k + 1)).choose (2 * (k + 1)) =
        2 * (n + 1 + (k + 1)).choose (2 * (k + 1)) + (n + 1 + k).choose (2 * k) := by
      have hc := choose_second_diff (n + k + 1) (2 * k)
      rw [show n + 2 + (k + 1) = n + k + 1 + 2 by omega, show n + (k + 1) = n + k + 1 by omega,
        show n + 1 + (k + 1) = n + k + 1 + 1 by omega, show n + 1 + k = n + k + 1 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega]
      exact hc
    have hr : (((n + 2 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) +
        (((n + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) =
        2 * (((n + 1 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) +
          (((n + 1 + k).choose (2 * k) : ℕ) : R) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → R) hnat
    have hC : Polynomial.C (((n + 2 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) +
        Polynomial.C (((n + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) =
        2 * Polynomial.C (((n + 1 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) +
          Polynomial.C (((n + 1 + k).choose (2 * k) : ℕ) : R) := by
      rw [← map_add, hr, map_add, map_mul, map_ofNat]
    linear_combination hC * Z ^ (k + 1)
  have hs2 : chebyshevUSum R (n + 2) =
      (∑ k ∈ Finset.range (n + 2),
        Polynomial.C (((n + 2 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) * Z ^ (k + 1)) +
      Polynomial.C (((n + 2 + 0).choose (2 * 0) : ℕ) : R) * Z ^ 0 :=
    Finset.sum_range_succ' _ (n + 2)
  have hs1 : chebyshevUSum R (n + 1) =
      (∑ k ∈ Finset.range (n + 2),
        Polynomial.C (((n + 1 + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) * Z ^ (k + 1)) +
      Polynomial.C (((n + 1 + 0).choose (2 * 0) : ℕ) : R) * Z ^ 0 := by
    rw [chebyshevUSum_eq_of_le (R := R) (n := n + 1) (N := n + 2) (by omega)]
    exact Finset.sum_range_succ' _ (n + 2)
  have hs0 : chebyshevUSum R n =
      (∑ k ∈ Finset.range (n + 2),
        Polynomial.C (((n + (k + 1)).choose (2 * (k + 1)) : ℕ) : R) * Z ^ (k + 1)) +
      Polynomial.C (((n + 0).choose (2 * 0) : ℕ) : R) * Z ^ 0 := by
    rw [chebyshevUSum_eq_of_le (R := R) (n := n) (N := n + 2) (by omega)]
    exact Finset.sum_range_succ' _ (n + 2)
  have hsum : chebyshevUSum R (n + 2) + chebyshevUSum R n =
      2 * chebyshevUSum R (n + 1) + Z * chebyshevUSum R (n + 1) := by
    rw [hmul, hs2, hs1, hs0]; exact add_sum_two_mul h0 hsucc
  calc
    chebyshevUSum R (n + 2) =
        (chebyshevUSum R (n + 2) + chebyshevUSum R n) - chebyshevUSum R n := by abel
    _ = (2 * chebyshevUSum R (n + 1) + Z * chebyshevUSum R (n + 1)) - chebyshevUSum R n := by
      rw [hsum]
    _ = (2 - 4 * Polynomial.X ^ 2) * chebyshevUSum R (n + 1) - chebyshevUSum R n := by
      rw [hZ, add_mul]

private lemma neg_one_pow_mul_chebyshevUSum_eq_U {R : Type*} [CommRing R] (n : ℕ) :
    (-1 : R[X]) ^ n * chebyshevUSum R n = Polynomial.Chebyshev.U R (2 * n) := by
  induction n using Nat.twoStepInduction with
  | zero => unfold chebyshevUSum; simp
  | one =>
    unfold chebyshevUSum
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      mul_zero, Nat.choose_zero_right, mul_one, Nat.choose_self, Nat.cast_one, map_one, pow_zero,
      pow_one]
    rw [U_two]
    ring
  | more n ih1 ih2 =>
    rw [chebyshevUSum_add_two, U_two_mul_add_two]
    have hsign : (-1 : R[X]) ^ (n + 2) *
        ((2 - 4 * Polynomial.X ^ 2) * chebyshevUSum R (n + 1) - chebyshevUSum R n) =
        (4 * Polynomial.X ^ 2 - 2) * ((-1 : R[X]) ^ (n + 1) * chebyshevUSum R (n + 1)) -
          (-1 : R[X]) ^ n * chebyshevUSum R n := by
      ring
    rw [hsign, ih2, ih1]

/-- Even-degree monomial expansion of the Chebyshev polynomial of the second kind $U_{2n}(X)$ over
an arbitrary commutative ring, valid for every nonnegative integer $n$. -/
theorem sum_choose_X_even_pow_eq_U {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : R) ^ (n - k) * (4 : R) ^ k * ((n + k).choose (n - k) : R)) *
        Polynomial.X ^ (2 * k) =
      Polynomial.Chebyshev.U R (2 * n) := by
  rw [← neg_one_pow_mul_chebyshevUSum_eq_U (R := R) n]
  unfold chebyshevUSum
  rw [show (-1 : R[X]) ^ n = Polynomial.C ((-1 : R) ^ n) by simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsymm : (n + k).choose (n - k) = (n + k).choose (2 * k) := by
    rw [← Nat.choose_symm (by omega : 2 * k ≤ n + k), show n + k - 2 * k = n - k by omega]
  have hpow : (-1 : R) ^ (n - k) * (4 : R) ^ k = (-1 : R) ^ n * (-4 : R) ^ k :=
    (neg_one_pow_sub_mul_pow hle 4).symm
  have hX : (-4 * Polynomial.X ^ 2 : R[X]) = Polynomial.C (-4 : R) * Polynomial.X ^ 2 := by
    rw [map_neg, map_ofNat, neg_mul]
  rw [hsymm, hpow, hX, mul_pow, ← pow_mul, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul]
  congr 2
  ring

/-- Pointwise evaluation of the even-power binomial expansion of $U_{2n}(x)$ over an arbitrary
commutative ring, valid for every nonnegative integer $n$. -/
theorem sum_choose_even_pow_eq_U_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ (n - k) * (4 : R) ^ k * ((n + k).choose (n - k) : R) * x ^ (2 * k) =
      (Polynomial.Chebyshev.U R (2 * n)).eval x := by
  have h := congrArg (Polynomial.eval x) (sum_choose_X_even_pow_eq_U (R := R) n)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] using h

end

section

private lemma one_sub_cos_eq_two_mul_sin_half_sq (x : ℂ) :
    1 - Complex.cos x = 2 * Complex.sin (x / 2) ^ 2 := by
  have h := Complex.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linear_combination -h

private lemma one_add_cos_eq_two_mul_cos_half_sq (x : ℂ) :
    1 + Complex.cos x = 2 * Complex.cos (x / 2) ^ 2 := by
  have h := Complex.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linear_combination h

private lemma two_mul_two_pow_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 : ℂ) ^ k * (2 : ℂ) ^ (k - 1) = (4 : ℂ) ^ k := by
  calc
    2 * (2 : ℂ) ^ k * (2 : ℂ) ^ (k - 1) = (2 : ℂ) ^ k * ((2 : ℂ) ^ (k - 1) * 2) := by ring
    _ = (2 : ℂ) ^ k * (2 : ℂ) ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    _ = (4 : ℂ) ^ k := by rw [← mul_pow]; norm_num

/-- Finite binomial sum of even powers of $\sin(x / 2)$ evaluating to $\cos(n x)$ for every
complex number $x$ and positive integer $n$. -/
theorem complex_mul_sum_choose_sin_half_even_pow_eq_cos_mul {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    (n : ℂ) * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * (4 : ℂ) ^ k / ((n + k : ℕ) : ℂ) *
        ((n + k).choose (n - k) : ℂ) * Complex.sin (x / 2) ^ (2 * k) =
      Complex.cos ((n : ℂ) * x) := by
  have h := mul_sum_choose_one_sub_pow_eq_T_eval hn (Complex.cos x)
  rw [Polynomial.Chebyshev.T_complex_cos, Int.cast_natCast] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_sub_cos_eq_two_mul_sin_half_sq, mul_pow, ← pow_mul]
  have h4 : (-2 : ℂ) ^ k * (2 : ℂ) ^ k = (-1 : ℂ) ^ k * (4 : ℂ) ^ k := by
    rw [← mul_pow, ← mul_pow]; norm_num
  linear_combination -(((n + k).choose (n - k) : ℂ) / ((n + k : ℕ) : ℂ) *
    Complex.sin (x / 2) ^ (2 * k)) * h4

/-- Finite binomial sum of even powers of $\cos(x / 2)$ evaluating to $\cos(n x)$ for every
complex number $x$ and positive integer $n$. -/
theorem complex_mul_sum_choose_cos_half_even_pow_eq_cos_mul {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    (n : ℂ) * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k / ((n + k : ℕ) : ℂ) *
        ((n + k).choose (n - k) : ℂ) * Complex.cos (x / 2) ^ (2 * k) =
      Complex.cos ((n : ℂ) * x) := by
  have h := congrArg ((-1 : ℂ) ^ n * ·)
    (mul_sum_choose_one_add_pow_eq_neg_one_pow_mul_T_eval hn (Complex.cos x))
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [Polynomial.Chebyshev.T_complex_cos, Int.cast_natCast,
    ← mul_assoc ((-1 : ℂ) ^ n) ((-1 : ℂ) ^ n), hsq, one_mul,
    ← mul_assoc, mul_comm ((-1 : ℂ) ^ n) (n : ℂ), mul_assoc, Finset.mul_sum] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [one_add_cos_eq_two_mul_cos_half_sq, mul_pow, ← pow_mul]
  have hpow : (-1 : ℂ) ^ n * (-2 : ℂ) ^ k * (2 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k := by
    have hn_eq : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have h4 : (-2 : ℂ) ^ k * (2 : ℂ) ^ k = (-1 : ℂ) ^ k * (4 : ℂ) ^ k := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have hksq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-2 : ℂ) ^ k * (2 : ℂ) ^ k * hn_eq +
      (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k * h4 + (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k * hksq
  linear_combination -(((n + k).choose (n - k) : ℂ) / ((n + k : ℕ) : ℂ) *
    Complex.cos (x / 2) ^ (2 * k)) * hpow

/-- Cleared-denominator binomial sum of even powers of $\sin(x / 2)$ multiplied by $\sin x$,
evaluating to $2 \sin(n x)$ unconditionally for every complex number $x$ and positive integer
$n$. -/
theorem complex_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul {n : ℕ} (hn : 1 ≤ n)
    (x : ℂ) :
    Complex.sin x * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k - 1) * (4 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
        ((n + k).choose (n - k) : ℂ) * Complex.sin (x / 2) ^ (2 * k - 2) =
      2 * Complex.sin ((n : ℂ) * x) := by
  have hU := sum_choose_one_sub_pow_eq_neg_one_pow_mul_U_eval hn (Complex.cos x)
  have hsum :
      (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k - 1) * (4 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
          ((n + k).choose (n - k) : ℂ) * Complex.sin (x / 2) ^ (2 * k - 2)) =
      2 * (-1 : ℂ) ^ (n - 1) *
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
            ((n + k).choose (n - k) : ℂ) * (1 - Complex.cos x) ^ (k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [one_sub_cos_eq_two_mul_sin_half_sq, mul_pow, ← pow_mul,
      show 2 * (k - 1) = 2 * k - 2 by omega]
    have hsign : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ (k - 1) := by
      have hsplit : (-1 : ℂ) ^ (n - 1) = (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ (k - 1) := by
        rw [← pow_add, show n - k + (k - 1) = n - 1 by omega]
      have hsq : (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ (n - k) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (-1 : ℂ) ^ (n - k) * hsplit + (-1 : ℂ) ^ (k - 1) * hsq
    rw [← hsign, ← two_mul_two_pow_mul_sub_one hk1]
    ring
  have hpow2 : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
  have hcos := Polynomial.Chebyshev.U_complex_cos x ((n : ℤ) - 1)
  push_cast at hcos
  rw [sub_add_cancel] at hcos
  rw [hsum, hU]
  linear_combination
    2 * ((Polynomial.Chebyshev.U ℂ (n - 1)).eval (Complex.cos x) * Complex.sin x) * hpow2 +
      2 * hcos

/-- Finite binomial sum of even powers of $\sin(x / 2)$ evaluating to $2 \sin(n x) / \sin x$ for
every positive integer $n$ and every complex number $x$ with $\sin x \neq 0$. -/
theorem complex_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul_div_sin {n : ℕ} (hn : 1 ≤ n)
    {x : ℂ} (hx : Complex.sin x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k - 1) * (4 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
        ((n + k).choose (n - k) : ℂ) * Complex.sin (x / 2) ^ (2 * k - 2) =
      2 * Complex.sin ((n : ℂ) * x) / Complex.sin x := by
  rw [eq_div_iff hx, mul_comm]
  exact complex_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul hn x

/-- Cleared-denominator binomial sum of even powers of $\cos(x / 2)$ multiplied by $\sin x$,
evaluating to $2 \sin(n x)$ unconditionally for every complex number $x$ and positive integer
$n$. -/
theorem complex_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul {n : ℕ} (hn : 1 ≤ n)
    (x : ℂ) :
    Complex.sin x * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
        ((n + k).choose (n - k) : ℂ) * Complex.cos (x / 2) ^ (2 * k - 2) =
      2 * Complex.sin ((n : ℂ) * x) := by
  have hU := sum_choose_one_add_pow_eq_U_eval hn (Complex.cos x)
  have hsum :
      (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
          ((n + k).choose (n - k) : ℂ) * Complex.cos (x / 2) ^ (2 * k - 2)) =
      2 * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (n - k) * (2 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
          ((n + k).choose (n - k) : ℂ) * (1 + Complex.cos x) ^ (k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [one_add_cos_eq_two_mul_cos_half_sq, mul_pow, ← pow_mul,
      show 2 * (k - 1) = 2 * k - 2 by omega, ← two_mul_two_pow_mul_sub_one hk1]
    ring
  have hcos := Polynomial.Chebyshev.U_complex_cos x ((n : ℤ) - 1)
  push_cast at hcos
  rw [sub_add_cancel] at hcos
  rw [hsum, hU]
  linear_combination 2 * hcos

/-- Finite binomial sum of even powers of $\cos(x / 2)$ evaluating to $2 \sin(n x) / \sin x$ for
every positive integer $n$ and every complex number $x$ with $\sin x \neq 0$. -/
theorem complex_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul_div_sin {n : ℕ} (hn : 1 ≤ n)
    {x : ℂ} (hx : Complex.sin x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k * (k : ℂ) / ((n + k : ℕ) : ℂ) *
        ((n + k).choose (n - k) : ℂ) * Complex.cos (x / 2) ^ (2 * k - 2) =
      2 * Complex.sin ((n : ℂ) * x) / Complex.sin x := by
  rw [eq_div_iff hx, mul_comm]
  exact complex_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul hn x

/-- Cleared-denominator binomial sum of even powers of $\cos x$ multiplied by $\sin x$,
evaluating to $\sin((2n + 1) x)$ unconditionally for every nonnegative integer $n$ and every
complex number $x$. -/
theorem complex_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul (n : ℕ) (x : ℂ) :
    Complex.sin x * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k * ((n + k).choose (n - k) : ℂ) *
        Complex.cos x ^ (2 * k) =
      Complex.sin ((2 * (n : ℂ) + 1) * x) := by
  rw [sum_choose_even_pow_eq_U_eval n (Complex.cos x), mul_comm]
  have hcos := Polynomial.Chebyshev.U_complex_cos x (2 * (n : ℤ))
  push_cast at hcos
  exact hcos

/-- Finite binomial sum of even powers of $\cos x$ evaluating to $\sin((2n + 1) x) / \sin x$ for
every nonnegative integer $n$ and every complex number $x$ with $\sin x \neq 0$. -/
theorem complex_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul_div_sin (n : ℕ) {x : ℂ}
    (hx : Complex.sin x ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - k) * (4 : ℂ) ^ k * ((n + k).choose (n - k) : ℂ) *
        Complex.cos x ^ (2 * k) =
      Complex.sin ((2 * (n : ℂ) + 1) * x) / Complex.sin x := by
  rw [eq_div_iff hx, mul_comm]
  exact complex_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul n x

end

section

private lemma complex_ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnotmem ih => simp [Finset.sum_insert hnotmem, ih]

/-- Finite binomial sum of even powers of $\sin(x / 2)$ evaluating to $\cos(n x)$ for every real
number $x$ and positive integer $n$. -/
theorem real_mul_sum_choose_sin_half_even_pow_eq_cos_mul {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (4 : ℝ) ^ k / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * Real.sin (x / 2) ^ (2 * k) =
      Real.cos ((n : ℝ) * x) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, complex_ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_sin, Complex.ofReal_cos] using
    complex_mul_sum_choose_sin_half_even_pow_eq_cos_mul hn (x : ℂ)

/-- Finite binomial sum of even powers of $\cos(x / 2)$ evaluating to $\cos(n x)$ for every real
number $x$ and positive integer $n$. -/
theorem real_mul_sum_choose_cos_half_even_pow_eq_cos_mul {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (4 : ℝ) ^ k / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * Real.cos (x / 2) ^ (2 * k) =
      Real.cos ((n : ℝ) * x) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, complex_ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_cos] using
    complex_mul_sum_choose_cos_half_even_pow_eq_cos_mul hn (x : ℂ)

/-- Cleared-denominator binomial sum of even powers of $\sin(x / 2)$ multiplied by $\sin x$,
evaluating to $2 \sin(n x)$ unconditionally for every real number $x$ and positive integer $n$. -/
theorem real_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    Real.sin x * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * (4 : ℝ) ^ k * (k : ℝ) / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * Real.sin (x / 2) ^ (2 * k - 2) =
      2 * Real.sin ((n : ℝ) * x) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, complex_ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_sin] using
    complex_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul hn (x : ℂ)

/-- Finite binomial sum of even powers of $\sin(x / 2)$ evaluating to $2 \sin(n x) / \sin x$ for
every positive integer $n$ and every real number $x$ with $\sin x \neq 0$. -/
theorem real_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul_div_sin {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : Real.sin x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * (4 : ℝ) ^ k * (k : ℝ) / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * Real.sin (x / 2) ^ (2 * k - 2) =
      2 * Real.sin ((n : ℝ) * x) / Real.sin x := by
  rw [eq_div_iff hx, mul_comm]
  exact real_sin_mul_sum_choose_sin_half_even_pow_eq_two_mul_sin_mul hn x

/-- Cleared-denominator binomial sum of even powers of $\cos(x / 2)$ multiplied by $\sin x$,
evaluating to $2 \sin(n x)$ unconditionally for every real number $x$ and positive integer $n$. -/
theorem real_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    Real.sin x * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (n - k) * (4 : ℝ) ^ k * (k : ℝ) / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * Real.cos (x / 2) ^ (2 * k - 2) =
      2 * Real.sin ((n : ℝ) * x) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, complex_ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_sin, Complex.ofReal_cos] using
    complex_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul hn (x : ℂ)

/-- Finite binomial sum of even powers of $\cos(x / 2)$ evaluating to $2 \sin(n x) / \sin x$ for
every positive integer $n$ and every real number $x$ with $\sin x \neq 0$. -/
theorem real_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul_div_sin {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : Real.sin x ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (n - k) * (4 : ℝ) ^ k * (k : ℝ) / ((n + k : ℕ) : ℝ) *
        ((n + k).choose (n - k) : ℝ) * Real.cos (x / 2) ^ (2 * k - 2) =
      2 * Real.sin ((n : ℝ) * x) / Real.sin x := by
  rw [eq_div_iff hx, mul_comm]
  exact real_sin_mul_sum_choose_cos_half_even_pow_eq_two_mul_sin_mul hn x

/-- Cleared-denominator binomial sum of even powers of $\cos x$ multiplied by $\sin x$,
evaluating to $\sin((2n + 1) x)$ unconditionally for every nonnegative integer $n$ and every real
number $x$. -/
theorem real_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul (n : ℕ) (x : ℝ) :
    Real.sin x * ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (4 : ℝ) ^ k * ((n + k).choose (n - k) : ℝ) *
        Real.cos x ^ (2 * k) =
      Real.sin ((2 * (n : ℝ) + 1) * x) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, complex_ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sin,
    Complex.ofReal_cos, Complex.ofReal_add] using
    complex_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul n (x : ℂ)

/-- Finite binomial sum of even powers of $\cos x$ evaluating to $\sin((2n + 1) x) / \sin x$ for
every nonnegative integer $n$ and every real number $x$ with $\sin x \neq 0$. -/
theorem real_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul_div_sin (n : ℕ) {x : ℝ}
    (hx : Real.sin x ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (4 : ℝ) ^ k * ((n + k).choose (n - k) : ℝ) *
        Real.cos x ^ (2 * k) =
      Real.sin ((2 * (n : ℝ) + 1) * x) / Real.sin x := by
  rw [eq_div_iff hx, mul_comm]
  exact real_sin_mul_sum_choose_cos_even_pow_eq_sin_two_mul_add_one_mul n x

end

end Papers.arxiv_2311_07610
