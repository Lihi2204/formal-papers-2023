module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, "Closed-form
   expressions for the pure time delay in terms of the input and output Laguerre spectra",
   arXiv:2306.11805, https://arxiv.org/abs/2306.11805. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11805.HankelRank

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Repaired Discrete-Time Shifted Hankel Matrix Rank Theorem (`\label{th:Markov}`)

This module proves the repaired discrete-time rank theorem in Proposition `\label{th:Markov}`
(`closed_delay.tex`, lines 223--270):

* `Papers.«arxiv-2306.11805».rank_shiftedHankelMatrix_discDelayMarkov`: for all `0 < p < 1`,
  `1 ≤ τ`, and `n : ℕ`, the shifted `n × n` Hankel matrix `(ℋ_n^{(1)})_{i,j} = h_{i+j+1}`
  starting at `h_1 = H G` has rank `min n τ`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11805

open Finset Matrix

private lemma poly_one_add_X_pow_dvd_iterate_derivative {τ k : ℕ} (hkτ : k ≤ τ) :
    (1 + Polynomial.X : Polynomial ℝ) ^ (τ - k) ∣
      Polynomial.derivative^[k] ((1 + Polynomial.X : Polynomial ℝ) ^ τ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', hq, Polynomial.derivative_mul]
    refine dvd_add ?_ ?_
    · rw [Polynomial.derivative_pow]
      have hexp : τ - k - 1 = τ - (k + 1) := by omega
      rw [hexp]
      simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
        zero_add, mul_one]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · have hpow : (1 + Polynomial.X : Polynomial ℝ) ^ (τ - k) =
          (1 + Polynomial.X : Polynomial ℝ) ^ (τ - (k + 1)) * (1 + Polynomial.X) := by
        have hexp : τ - k = (τ - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ]
      rw [hpow]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma poly_X_pow_dvd_iterate_derivative {n k : ℕ} (hkn : k ≤ n) (B : Polynomial ℝ) :
    (Polynomial.X : Polynomial ℝ) ^ (2 * n - k) ∣
      Polynomial.derivative^[k] ((Polynomial.X : Polynomial ℝ) ^ (2 * n) * B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', hq, Polynomial.derivative_mul]
    refine dvd_add ?_ ?_
    · rw [Polynomial.derivative_pow]
      have hexp : 2 * n - k - 1 = 2 * n - (k + 1) := by omega
      rw [hexp]
      simp only [Polynomial.derivative_X, mul_one]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · have hpow : (Polynomial.X : Polynomial ℝ) ^ (2 * n - k) =
          (Polynomial.X : Polynomial ℝ) ^ (2 * n - (k + 1)) * Polynomial.X := by
        have hexp : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
        rw [hexp, pow_succ]
      rw [hpow]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma natDegree_iterate_derivative_eq_of_le {P : Polynomial ℝ} (hP0 : P ≠ 0) {k : ℕ}
    (hk : k ≤ P.natDegree) :
    (Polynomial.derivative^[k] P).natDegree = P.natDegree - k ∧
      Polynomial.derivative^[k] P ≠ 0 := by
  set d := P.natDegree with hd
  clear_value d
  revert hk
  induction k with
  | zero =>
    intro hk
    exact ⟨by simp [hd], hP0⟩
  | succ k ih =>
    intro hk
    obtain ⟨hdeg, _⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hdeg1 : (Polynomial.derivative (Polynomial.derivative^[k] P)).natDegree =
        d - k - 1 := by
      rw [Polynomial.natDegree_derivative, hdeg]
    have hne1 : Polynomial.derivative (Polynomial.derivative^[k] P) ≠ 0 := by
      intro h0
      have hdeg0 : (Polynomial.derivative^[k] P).natDegree = 0 :=
        Polynomial.derivative_eq_zero.mp h0
      rw [hdeg0] at hdeg
      exact absurd hdeg.symm (Nat.ne_of_gt (Nat.sub_pos_iff_lt.mpr hk))
    refine ⟨?_, hne1⟩
    rw [hdeg1, Nat.sub_sub]

private lemma vandermonde_binom_hankel_det_ne_zero {τ n : ℕ} (hnτ : n ≤ τ) :
    (Matrix.of fun a b : Fin n ↦ (τ.choose (a.1 + b.1 + 1) : ℝ)).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hw0 (Subsingleton.elim _ _)
  let W : Polynomial ℝ := ∑ b : Fin n, Polynomial.C (w b) * Polynomial.X ^ (n - 1 - b.1)
  let S : Polynomial ℝ := ∑ k ∈ range τ, Polynomial.C (τ.choose (k + 1) : ℝ) * Polynomial.X ^ k
  have hXS : Polynomial.X * S = (1 + Polynomial.X : Polynomial ℝ) ^ τ - 1 := by
    rw [add_comm (1 : Polynomial ℝ), add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ' _ τ, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      add_sub_cancel_right]
    simp only [S, Finset.mul_sum, Polynomial.C_eq_natCast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  have hW_coeff : ∀ m : ℕ, W.coeff m =
      if hm : m < n then w ⟨n - 1 - m, by omega⟩ else 0 := by
    intro m
    simp only [W, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hm : m < n
    · simp only [hm, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨n - 1 - m, by omega⟩]
      · simp [show n - 1 - (n - 1 - m) = m by omega]
      · intro b _ hb
        have hne : n - 1 - b.1 ≠ m := by
          intro heq
          apply hb
          ext
          dsimp
          omega
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : n - 1 - b.1 ≠ m := by omega
      simp [Ne.symm hne]
  have hS_coeff : ∀ r : ℕ, S.coeff r = (τ.choose (r + 1) : ℝ) := by
    intro r
    simp only [S, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hr : r < τ
    · rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr
        simp [Ne.symm hkr]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hr) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega : τ < r + 1), Nat.cast_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkt : k < τ := Finset.mem_range.mp hk
      have hrk : r ≠ k := by omega
      simp [hrk]
  have hSW_mid : ∀ a : Fin n, (S * W).coeff (n - 1 + a.1) = 0 := by
    intro a
    rw [Polynomial.coeff_mul]
    have hMa := congrFun hMw a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hMa
    have hsum_eq : (∑ ij ∈ Finset.antidiagonal (n - 1 + a.1), S.coeff ij.1 * W.coeff ij.2) =
        ∑ b : Fin n, (τ.choose (a.1 + b.1 + 1) : ℝ) * w b := by
      have hfilt : (∑ ij ∈ Finset.antidiagonal (n - 1 + a.1), S.coeff ij.1 * W.coeff ij.2) =
          ∑ ij ∈ (Finset.antidiagonal (n - 1 + a.1)).filter (fun ij ↦ ij.2 < n),
            S.coeff ij.1 * W.coeff ij.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        by_cases h2 : ij.2 < n
        · simp [h2]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, hW_coeff,
            dite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
      rw [hfilt]
      refine Finset.sum_nbij' (fun ij ↦ ⟨n - 1 - ij.2, by omega⟩)
        (fun b ↦ (a.1 + b.1, n - 1 - b.1)) ?_ ?_ ?_ ?_ ?_
      · intro ij _
        simp only [Finset.mem_univ]
      · intro b _
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨by omega, by omega⟩
      · intro ij hij
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
        ext <;> dsimp <;> omega
      · intro b _
        ext
        dsimp
        omega
      · intro ij hij
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
        rw [hS_coeff, hW_coeff]
        simp only [hij.2, ↓reduceDIte]
        have hidx : ij.1 + 1 = a.1 + (n - 1 - ij.2) + 1 := by omega
        rw [hidx]
    rw [hsum_eq, hMa]
  have hW_deg : W.natDegree ≤ n - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun b _ ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  have hS_deg : S.natDegree ≤ τ - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkt : k < τ := Finset.mem_range.mp hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le k).trans (by omega))
  have hSW_deg : (S * W).natDegree ≤ τ + n - 2 :=
    (Polynomial.natDegree_mul_le).trans (by omega)
  let A : Polynomial ℝ := ∑ k ∈ range (n - 1), Polynomial.C ((S * W).coeff k) * Polynomial.X ^ k
  let B : Polynomial ℝ := ∑ k ∈ range (τ - n + 1),
    Polynomial.C ((S * W).coeff (2 * n - 1 + k)) * Polynomial.X ^ k
  have hSW_split : S * W = A + Polynomial.X ^ (2 * n - 1) * B := by
    ext m
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    simp only [A, B, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hm1 : m < n - 1
    · have hm2 : ¬ (2 * n - 1 ≤ m) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm2), add_zero, Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        simp [Ne.symm hkm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hm1) hnot
    · have hA0 : (∑ k ∈ range (n - 1), if m = k then (S * W).coeff k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < n - 1 := Finset.mem_range.mp hk
        simp [show m ≠ k by omega]
      rw [hA0, zero_add]
      by_cases hm2 : m < 2 * n - 1
      · have hm3 : ¬ (2 * n - 1 ≤ m) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm3)]
        have ha : m - (n - 1) < n := by omega
        have hzero := hSW_mid ⟨m - (n - 1), ha⟩
        have hidx : n - 1 + (m - (n - 1)) = m := by omega
        rw [hidx] at hzero
        exact hzero
      · simp only [show 2 * n - 1 ≤ m by omega, ↓reduceIte]
        by_cases hm3 : m - (2 * n - 1) < τ - n + 1
        · rw [Finset.sum_eq_single (m - (2 * n - 1))]
          · simp [show 2 * n - 1 + (m - (2 * n - 1)) = m by omega]
          · intro k _ hk
            simp [Ne.symm hk]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hm3) hnot
        · have hB0 : (∑ k ∈ range (τ - n + 1),
              if m - (2 * n - 1) = k then (S * W).coeff (2 * n - 1 + k) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkt : k < τ - n + 1 := Finset.mem_range.mp hk
            simp [show m - (2 * n - 1) ≠ k by omega]
          rw [hB0]
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          omega
  have hmain : (1 + Polynomial.X : Polynomial ℝ) ^ τ * W =
      (W + Polynomial.X * A) + Polynomial.X ^ (2 * n) * B := by
    have hmul := congrArg (Polynomial.X * ·) hSW_split
    have hmul_lhs : Polynomial.X * (S * W) = (1 + Polynomial.X : Polynomial ℝ) ^ τ * W - W := by
      rw [← mul_assoc, hXS]
      ring
    have hmul_rhs : Polynomial.X * (A + Polynomial.X ^ (2 * n - 1) * B) =
        Polynomial.X * A + Polynomial.X ^ (2 * n) * B := by
      have hexp : Polynomial.X * (Polynomial.X ^ (2 * n - 1) * B) =
          Polynomial.X ^ (2 * n) * B := by
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
      rw [mul_add, hexp]
    rw [hmul_lhs, hmul_rhs] at hmul
    linear_combination hmul
  have hR0_deg : (W + Polynomial.X * A).natDegree < n := by
    have hXA_deg : (Polynomial.X * A).natDegree < n := by
      rcases eq_or_ne A 0 with hA0 | hAne
      · simp only [hA0, mul_zero, Polynomial.natDegree_zero]
        omega
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n - 1 = 0 := by omega
          apply hAne
          simp [A, hn1]
        refine (Polynomial.natDegree_mul_le).trans_lt ?_
        have hA_deg : A.natDegree < n - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨by omega, fun k hk ↦ ?_⟩
          have hkn : k < n - 1 := Finset.mem_range.mp hk
          exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
            ((Polynomial.natDegree_X_pow_le k).trans_lt hkn)
        rw [Polynomial.natDegree_X]
        omega
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by omega) hXA_deg)
  have hderiv_add (m : ℕ) (P R : Polynomial ℝ) :
      Polynomial.derivative^[m] (P + R) =
        Polynomial.derivative^[m] P + Polynomial.derivative^[m] R := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_add]
  have hderiv_eq : Polynomial.derivative^[n] ((1 + Polynomial.X : Polynomial ℝ) ^ τ * W) =
      Polynomial.derivative^[n] ((Polynomial.X : Polynomial ℝ) ^ (2 * n) * B) := by
    rw [hmain, hderiv_add, Polynomial.iterate_derivative_eq_zero hR0_deg, zero_add]
  have hdvd_left : (1 + Polynomial.X : Polynomial ℝ) ^ (τ - n) ∣
      Polynomial.derivative^[n] ((1 + Polynomial.X : Polynomial ℝ) ^ τ * W) := by
    rw [Polynomial.iterate_derivative_mul]
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [nsmul_eq_mul]
    have hdvd_k : (1 + Polynomial.X : Polynomial ℝ) ^ (τ - n) ∣
        Polynomial.derivative^[n - k] ((1 + Polynomial.X : Polynomial ℝ) ^ τ) :=
      (pow_dvd_pow _ (by omega)).trans
        (poly_one_add_X_pow_dvd_iterate_derivative (by omega : n - k ≤ τ))
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd_k _) _
  have hdvd_right : (Polynomial.X : Polynomial ℝ) ^ n ∣
      Polynomial.derivative^[n] ((1 + Polynomial.X : Polynomial ℝ) ^ τ * W) := by
    rw [hderiv_eq]
    have h2n : 2 * n - n = n := by omega
    have hdvdB := @poly_X_pow_dvd_iterate_derivative n n le_rfl B
    rwa [h2n] at hdvdB
  have hcoprime : IsCoprime ((1 + Polynomial.X : Polynomial ℝ) ^ (τ - n))
      ((Polynomial.X : Polynomial ℝ) ^ n) := by
    refine IsCoprime.pow ?_
    refine ⟨1, -1, ?_⟩
    ring
  obtain ⟨U, hU⟩ := hdvd_left
  have hXdvdU : (Polynomial.X : Polynomial ℝ) ^ n ∣ U := by
    rw [hU] at hdvd_right
    exact hcoprime.symm.dvd_of_dvd_mul_left hdvd_right
  have hW_ne : W ≠ 0 := by
    intro hW0
    apply hw0
    ext b
    have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff (n - 1 - b.1)) hW0
    simp only [Polynomial.coeff_zero, hW_coeff, show n - 1 - b.1 < n by omega,
      ↓reduceDIte] at hcoeff
    convert hcoeff using 2
    ext
    dsimp
    omega
  have hmonic1X_base : (1 + Polynomial.X : Polynomial ℝ).Monic := by
    rw [add_comm]
    exact Polynomial.monic_X_add_C 1
  have hmonic1X : ((1 + Polynomial.X : Polynomial ℝ) ^ τ).Monic := hmonic1X_base.pow τ
  have hprod_deg : ((1 + Polynomial.X : Polynomial ℝ) ^ τ * W).natDegree = τ + W.natDegree := by
    rw [Polynomial.natDegree_mul hmonic1X.ne_zero hW_ne, hmonic1X_base.natDegree_pow,
      add_comm (1 : Polynomial ℝ) Polynomial.X, ← Polynomial.C_1,
      Polynomial.natDegree_X_add_C, mul_one]
  obtain ⟨hdeg_deriv, hne_deriv⟩ :=
    natDegree_iterate_derivative_eq_of_le (mul_ne_zero hmonic1X.ne_zero hW_ne)
      (by omega : n ≤ ((1 + Polynomial.X : Polynomial ℝ) ^ τ * W).natDegree)
  have hU_ne : U ≠ 0 := by
    intro hU0
    rw [hU0, mul_zero] at hU
    exact hne_deriv hU
  have hmonic_pow : ((1 + Polynomial.X : Polynomial ℝ) ^ (τ - n)).Monic :=
    hmonic1X_base.pow (τ - n)
  have hU_deg : U.natDegree = W.natDegree := by
    have hdeg_eq := congrArg Polynomial.natDegree hU
    rw [hdeg_deriv, hprod_deg, Polynomial.natDegree_mul hmonic_pow.ne_zero hU_ne,
      hmonic1X_base.natDegree_pow, add_comm (1 : Polynomial ℝ) Polynomial.X, ← Polynomial.C_1,
      Polynomial.natDegree_X_add_C, mul_one] at hdeg_eq
    omega
  have hXn_le_U : n ≤ U.natDegree := by
    have hdvd_deg := Polynomial.natDegree_le_of_dvd hXdvdU hU_ne
    rw [Polynomial.natDegree_X_pow] at hdvd_deg
    exact hdvd_deg
  omega

private lemma chu_vandermonde_nat (τ r s : ℕ) :
    ∑ j ∈ range τ, j.choose r * (τ - 1 - j).choose s = τ.choose (r + s + 1) := by
  induction τ generalizing r s with
  | zero => simp
  | succ m ih =>
    cases s with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      by_cases hrm : r + 1 ≤ m + 1
      · have hfilt : (∑ j ∈ range (m + 1), j.choose r) =
            ∑ j ∈ Finset.Ico r (m + 1), j.choose r := by
          have hsub : Finset.Ico r (m + 1) ⊆ range (m + 1) := by
            intro x hx; rw [Finset.mem_Ico] at hx; exact Finset.mem_range.mpr hx.2
          symm
          refine Finset.sum_subset_zero_on_sdiff (fun _ hx ↦ hsub hx) (fun x hx ↦ ?_)
            (fun _ _ ↦ rfl)
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_and,
            not_lt] at hx
          exact Nat.choose_eq_zero_of_lt (by omega : x < r)
        rw [hfilt]
        exact sum_Ico_choose_eq' (by omega : 1 ≤ r + 1) hrm
      · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < r + 1)]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        exact Nat.choose_eq_zero_of_lt (by omega : j < r)
    | succ s' =>
      rw [Finset.sum_range_succ]
      have hm_top : m + 1 - 1 - m = 0 := by omega
      have hm_sub : ∀ j : ℕ, m + 1 - 1 - j = m - j := fun j ↦ by omega
      rw [hm_top, Nat.choose_zero_succ, mul_zero, add_zero]
      simp_rw [hm_sub]
      have hstep : (∑ j ∈ range m, j.choose r * (m - j).choose (s' + 1)) =
          (∑ j ∈ range m, j.choose r * (m - 1 - j).choose (s' + 1)) +
            ∑ j ∈ range m, j.choose r * (m - 1 - j).choose s' := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hexp : m - j = (m - 1 - j) + 1 := by omega
        rw [hexp, Nat.choose_succ_succ, mul_add, add_comm]
      rw [hstep, ih r (s' + 1), ih r s',
        show r + (s' + 1) + 1 = (r + s' + 1) + 1 by omega, Nat.choose_succ_succ, add_comm]

/-- **Proposition `\label{th:Markov}`, Discrete time (repaired shifted Hankel matrix)**:
for all `0 < p < 1`, `1 ≤ τ`, and `n : ℕ`, the shifted Hankel matrix
`(ℋ_n^{(1)})_{i,j} = h_{i+j+1}` starting at `h_1 = H G` has rank `min n τ`. -/
theorem rank_shiftedHankelMatrix_discDelayMarkov {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {τ : ℕ} (hτ : 1 ≤ τ) (n : ℕ) :
    (shiftedHankelMatrix (discDelayMarkov p τ) n).rank = min n τ := by
  have hξ_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hξ_lt_one : Real.sqrt p < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hp0.le hp1
  have hξ_ne : Real.sqrt p ≠ 0 := hξ_pos.ne'
  have hc_pos : 0 < (Real.sqrt p)⁻¹ - Real.sqrt p := by
    have hmul : ((Real.sqrt p)⁻¹ - Real.sqrt p) * Real.sqrt p = 1 - p := by
      rw [sub_mul, inv_mul_cancel₀ hξ_ne, Real.mul_self_sqrt hp0.le]
    nlinarith
  have hp_sub_ne : 1 - p ≠ 0 := by linarith
  let c : ℝ := (Real.sqrt p)⁻¹ - Real.sqrt p
  let N : Matrix (Fin τ) (Fin τ) ℝ := Matrix.of fun i j ↦ if i.1 < j.1 then 1 else 0
  let tildeF : Matrix (Fin τ) (Fin τ) ℝ := (-Real.sqrt p) • 1 + c • N
  have hN_pow : ∀ (r : ℕ) (i j : Fin τ),
      (N ^ r) i j = if r = 0 then (if i = j then 1 else 0)
        else if i.1 + r ≤ j.1 then ((j.1 - i.1 - 1).choose (r - 1) : ℝ) else 0 := by
    intro r
    induction r with
    | zero => intro i j; simp [Matrix.one_apply]
    | succ r ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      cases r with
      | zero =>
        simp only [pow_zero, Matrix.one_apply, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
        have hsum : (∑ m : Fin τ, N i m * (if m = j then (1 : ℝ) else 0)) = N i j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro m _ hmj; simp [hmj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hsum]
        simp only [N, Matrix.of_apply]
        by_cases hij : i.1 + 1 ≤ j.1
        · simp [hij, show i.1 < j.1 by omega]
        · simp [hij, show ¬ i.1 < j.1 by omega]
      | succ r' =>
        simp only [Nat.add_sub_cancel]
        by_cases hij : i.1 + (r' + 1 + 1) ≤ j.1
        · simp only [hij, ↓reduceIte]
          have hfilt : (∑ m : Fin τ, N i m * (N ^ (r' + 1)) m j) =
              ∑ m ∈ Finset.univ.filter (fun m : Fin τ ↦ i.1 < m.1 ∧ m.1 + (r' + 1) ≤ j.1),
                ((j.1 - m.1 - 1).choose r' : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [ih m j]
            simp only [N, Matrix.of_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel]
            by_cases hm1 : i.1 < m.1 <;> by_cases hm2 : m.1 + (r' + 1) ≤ j.1 <;>
              simp [hm1, hm2]
          have hbij : (∑ m ∈ Finset.univ.filter (fun m : Fin τ ↦ i.1 < m.1 ∧ m.1 + (r' + 1) ≤ j.1),
                ((j.1 - m.1 - 1).choose r' : ℝ)) =
              ∑ s ∈ Finset.Ico r' (j.1 - i.1 - 1), (s.choose r' : ℝ) := by
            refine Finset.sum_bij (fun (m : Fin τ) _ ↦ j.1 - m.1 - 1) ?_ ?_ ?_ ?_
            · intro m hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              rw [Finset.mem_Ico]; omega
            · intro m₁ hm₁ m₂ hm₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
              ext; omega
            · intro s hs
              rw [Finset.mem_Ico] at hs
              have hj' : j.1 < τ := j.2
              refine ⟨⟨j.1 - s - 1, by omega⟩, ?_, by dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · intro _ _; rfl
          rw [hfilt, hbij]
          exact_mod_cast sum_Ico_choose_eq'
            (by omega : 1 ≤ r' + 1) (by omega : r' + 1 ≤ j.1 - i.1 - 1)
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [ih m j]
          simp only [N, Matrix.of_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          by_cases hm1 : i.1 < m.1 <;> by_cases hm2 : m.1 + (r' + 1) ≤ j.1
          · omega
          · simp [hm1, hm2]
          · simp [hm1, hm2]
          · simp [hm1, hm2]
  have hcol_sum : ∀ (r : ℕ) (j : Fin τ), ∑ i : Fin τ, (N ^ r) i j = (j.1.choose r : ℝ) := by
    intro r j
    cases r with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, Nat.choose_zero_right, Nat.cast_one]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    | succ r' =>
      by_cases hrj : r' + 1 ≤ j.1
      · have hfilt : (∑ i : Fin τ, (N ^ (r' + 1)) i j) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
              ((j.1 - i.1 - 1).choose r' : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hN_pow]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
              ((j.1 - i.1 - 1).choose r' : ℝ)) =
            ∑ s ∈ Finset.Ico r' j.1, (s.choose r' : ℝ) := by
          refine Finset.sum_bij (fun (i : Fin τ) _ ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_Ico]; omega
          · intro i₁ hi₁ i₂ hi₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            ext; omega
          · intro s hs
            rw [Finset.mem_Ico] at hs
            have hj' : j.1 < τ := j.2
            refine ⟨⟨j.1 - s - 1, by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro _ _; rfl
        rw [hfilt, hbij]
        exact_mod_cast sum_Ico_choose_eq' (by omega : 1 ≤ r' + 1) hrj
      · rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < r' + 1), Nat.cast_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hN_pow]
        simp [show ¬ i.1 + (r' + 1) ≤ j.1 by omega]
  have hrow_sum : ∀ (r : ℕ) (i : Fin τ),
      ∑ j : Fin τ, (N ^ r) i j = ((τ - 1 - i.1).choose r : ℝ) := by
    intro r i
    cases r with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, Nat.choose_zero_right, Nat.cast_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | succ r' =>
      by_cases hri : r' + 1 ≤ τ - 1 - i.1
      · have hfilt : (∑ j : Fin τ, (N ^ (r' + 1)) i j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
              ((j.1 - i.1 - 1).choose r' : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hN_pow]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
              ((j.1 - i.1 - 1).choose r' : ℝ)) =
            ∑ s ∈ Finset.Ico r' (τ - 1 - i.1), (s.choose r' : ℝ) := by
          refine Finset.sum_bij (fun (j : Fin τ) _ ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_Ico]
            have hj' : j.1 < τ := j.2
            omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
            ext; omega
          · intro s hs
            rw [Finset.mem_Ico] at hs
            have hi' : i.1 < τ := i.2
            refine ⟨⟨i.1 + s + 1, by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro _ _; rfl
        rw [hfilt, hbij]
        exact_mod_cast sum_Ico_choose_eq' (by omega : 1 ≤ r' + 1) hri
      · rw [Nat.choose_eq_zero_of_lt (by omega : τ - 1 - i.1 < r' + 1), Nat.cast_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hN_pow]
        simp [show ¬ i.1 + (r' + 1) ≤ j.1 by omega]
  have hconj : ∀ (k : ℕ) (i j : Fin τ),
      (Real.sqrt p) ^ i.1 * ((discStateF p τ ^ k) i j) =
        (tildeF ^ k) i j * (Real.sqrt p) ^ j.1 := by
    have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
    have h1 : ∀ i j : Fin τ,
        (Real.sqrt p) ^ i.1 * discStateF p τ i j = tildeF i j * (Real.sqrt p) ^ j.1 := by
      intro i j
      simp only [discStateF_apply, tildeF, N, c, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, lt_self_iff_false, mul_zero, add_zero]
        ring
      · have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        simp only [hij, ↓reduceIte, mul_zero, zero_add]
        by_cases hlt : i.1 < j.1
        · simp only [hlt, ↓reduceIte, mul_one]
          have hexp : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
          have hpow : (Real.sqrt p) ^ j.1 =
              (Real.sqrt p) ^ i.1 * (Real.sqrt p) ^ (j.1 - i.1 - 1) * Real.sqrt p := by
            rw [← pow_add, ← pow_succ, hexp]
          rw [hpow]
          have h1p : 1 - p = 1 - Real.sqrt p * Real.sqrt p := by linarith [hsq]
          rw [h1p]
          field_simp [hξ_ne]
        · simp [hlt]
    intro k
    induction k with
    | zero => intro i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply, pow_succ', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      calc
        (Real.sqrt p) ^ i.1 * (discStateF p τ i m * (discStateF p τ ^ k) m j)
          = ((Real.sqrt p) ^ i.1 * discStateF p τ i m) * (discStateF p τ ^ k) m j := by ring
        _ = (tildeF i m * (Real.sqrt p) ^ m.1) * (discStateF p τ ^ k) m j := by rw [h1 i m]
        _ = tildeF i m * ((Real.sqrt p) ^ m.1 * (discStateF p τ ^ k) m j) := by ring
        _ = tildeF i m * ((tildeF ^ k) m j * (Real.sqrt p) ^ j.1) := by rw [ih m j]
        _ = tildeF i m * (tildeF ^ k) m j * (Real.sqrt p) ^ j.1 := by ring
  let obsMat : Matrix (Fin n) (Fin τ) ℝ :=
    Matrix.of fun a j ↦ ∑ i : Fin τ, (tildeF ^ a.1) i j
  let ctrlMat : Matrix (Fin τ) (Fin n) ℝ :=
    Matrix.of fun i b ↦ (1 - p) * (Real.sqrt p) ^ (τ - 1) * ∑ j : Fin τ, (tildeF ^ b.1) i j
  have hfac : shiftedHankelMatrix (discDelayMarkov p τ) n = obsMat * ctrlMat := by
    ext a b
    simp only [shiftedHankelMatrix_apply, obsMat, ctrlMat, Matrix.of_apply, Matrix.mul_apply]
    have hmp := markovParam_discState hp0 hτ (a.1 + b.1)
    rw [Matrix.markovParam_def, dotProduct] at hmp
    simp only [Matrix.mulVec, dotProduct, discStateH_apply, discStateG_apply] at hmp
    have hpow_add : tildeF ^ (a.1 + b.1) = tildeF ^ a.1 * tildeF ^ b.1 := pow_add _ _ _
    have hsum1 : (∑ j : Fin τ, (∑ i : Fin τ, (tildeF ^ a.1) i j) *
          ((1 - p) * (Real.sqrt p) ^ (τ - 1) * ∑ m : Fin τ, (tildeF ^ b.1) j m)) =
        (1 - p) * (Real.sqrt p) ^ (τ - 1) *
          ∑ i : Fin τ, ∑ m : Fin τ, (tildeF ^ (a.1 + b.1)) i m := by
      rw [hpow_add]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ m : Fin τ,
          (∑ j : Fin τ, ∑ i : Fin τ,
            (tildeF ^ a.1) i j * ((1 - p) * (Real.sqrt p) ^ (τ - 1) * (tildeF ^ b.1) j m)) =
          ∑ i : Fin τ, ∑ j : Fin τ,
            (tildeF ^ a.1) i j * ((1 - p) * (Real.sqrt p) ^ (τ - 1) * (tildeF ^ b.1) j m) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum2 : (∑ i : Fin τ, (Real.sqrt p) ^ i.1 *
          ∑ m : Fin τ, (discStateF p τ ^ (a.1 + b.1)) i m *
            ((1 - p) * (Real.sqrt p) ^ (τ - 1 - m.1))) =
        (1 - p) * (Real.sqrt p) ^ (τ - 1) *
          ∑ i : Fin τ, ∑ m : Fin τ, (tildeF ^ (a.1 + b.1)) i m := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp : m.1 + (τ - 1 - m.1) = τ - 1 := by omega
      calc
        (Real.sqrt p) ^ i.1 *
            ((discStateF p τ ^ (a.1 + b.1)) i m * ((1 - p) * (Real.sqrt p) ^ (τ - 1 - m.1)))
          = ((Real.sqrt p) ^ i.1 * (discStateF p τ ^ (a.1 + b.1)) i m) *
              ((1 - p) * (Real.sqrt p) ^ (τ - 1 - m.1)) := by ring
        _ = ((tildeF ^ (a.1 + b.1)) i m * (Real.sqrt p) ^ m.1) *
              ((1 - p) * (Real.sqrt p) ^ (τ - 1 - m.1)) := by rw [hconj]
        _ = (1 - p) * ((Real.sqrt p) ^ m.1 * (Real.sqrt p) ^ (τ - 1 - m.1)) *
              (tildeF ^ (a.1 + b.1)) i m := by ring
        _ = (1 - p) * (Real.sqrt p) ^ (τ - 1) * (tildeF ^ (a.1 + b.1)) i m := by
            rw [← pow_add, hexp]
    rw [hsum1, ← hsum2, hmp]
  have hle_min : (shiftedHankelMatrix (discDelayMarkov p τ) n).rank ≤ min n τ := by
    rw [hfac]
    refine (Matrix.rank_mul_le _ _).trans (min_le_min ?_ ?_)
    · rw [← Matrix.rank_transpose]
      exact Matrix.rank_le_width obsMatᵀ
    · rw [← Matrix.rank_transpose]
      exact Matrix.rank_le_width ctrlMatᵀ
  have hobs_entry : ∀ (a : ℕ) (j : Fin τ),
      (∑ i : Fin τ, (tildeF ^ a) i j) =
        ∑ r ∈ range (a + 1), (a.choose r : ℝ) * (-Real.sqrt p) ^ (a - r) *
          c ^ r * (j.1.choose r : ℝ) := by
    intro a j
    have hcomm : Commute ((-Real.sqrt p) • (1 : Matrix (Fin τ) (Fin τ) ℝ)) (c • N) :=
      Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _
    have hpow_t : tildeF ^ a =
        ∑ r ∈ range (a + 1),
          (a.choose r : ℝ) • (((-Real.sqrt p) ^ (a - r) * c ^ r) • (N ^ r)) := by
      dsimp only [tildeF]
      rw [add_comm, hcomm.symm.add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ext i m
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.natCast_apply,
        smul_eq_mul, smul_pow, one_pow, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hpow_t]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpull : (∑ i : Fin τ,
          (a.choose r : ℝ) * (-Real.sqrt p) ^ (a - r) * c ^ r * (N ^ r) i j) =
        (a.choose r : ℝ) * (-Real.sqrt p) ^ (a - r) * c ^ r * ∑ i : Fin τ, (N ^ r) i j := by
      simp_rw [← Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [hpull, hcol_sum]
  have hctrl_entry : ∀ (i : Fin τ) (b : ℕ),
      ((1 - p) * (Real.sqrt p) ^ (τ - 1) * ∑ j : Fin τ, (tildeF ^ b) i j) =
        (1 - p) * (Real.sqrt p) ^ (τ - 1) *
          ∑ r ∈ range (b + 1), (b.choose r : ℝ) * (-Real.sqrt p) ^ (b - r) *
            c ^ r * ((τ - 1 - i.1).choose r : ℝ) := by
    intro i b
    congr 1
    have hcomm : Commute ((-Real.sqrt p) • (1 : Matrix (Fin τ) (Fin τ) ℝ)) (c • N) :=
      Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _
    have hpow_t : tildeF ^ b =
        ∑ r ∈ range (b + 1),
          (b.choose r : ℝ) • (((-Real.sqrt p) ^ (b - r) * c ^ r) • (N ^ r)) := by
      dsimp only [tildeF]
      rw [add_comm, hcomm.symm.add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ext m j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.natCast_apply,
        smul_eq_mul, smul_pow, one_pow, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hpow_t]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpull : (∑ j : Fin τ,
          (b.choose r : ℝ) * (-Real.sqrt p) ^ (b - r) * c ^ r * (N ^ r) i j) =
        (b.choose r : ℝ) * (-Real.sqrt p) ^ (b - r) * c ^ r * ∑ j : Fin τ, (N ^ r) i j := by
      simp_rw [← Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [hpull, hrow_sum]
  rcases le_total n τ with hnτ | hτn
  · rw [min_eq_left hnτ, matrix_rank_eq_iff_det_ne_zero']
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a r ↦
      if r.1 ≤ a.1 then (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 else 0
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s ↦
      (τ.choose (r.1 + s.1 + 1) : ℝ)
    have hchu : ∀ r s : ℕ,
        (∑ j : Fin τ, (j.1.choose r : ℝ) * ((τ - 1 - j.1).choose s : ℝ)) =
          (τ.choose (r + s + 1) : ℝ) := by
      intro r s
      have hfin : (∑ j : Fin τ, (j.1.choose r : ℝ) * ((τ - 1 - j.1).choose s : ℝ)) =
          ∑ j ∈ range τ, (j.choose r : ℝ) * ((τ - 1 - j).choose s : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j.choose r : ℝ) * ((τ - 1 - j).choose s : ℝ)) τ
      rw [hfin]
      exact_mod_cast chu_vandermonde_nat τ r s
    have hmat_eq : shiftedHankelMatrix (discDelayMarkov p τ) n =
        ((1 - p) * (Real.sqrt p) ^ (τ - 1)) • (L * M * Lᵀ) := by
      rw [hfac]
      ext a b
      simp only [obsMat, ctrlMat, L, M, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul]
      simp_rw [hobs_entry, hctrl_entry]
      have hL_row : ∀ r : Fin n,
          (if r.1 ≤ a.1 then (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 else 0) =
            (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 := by
        intro r
        by_cases hra : r.1 ≤ a.1
        · simp [hra]
        · simp [hra, Nat.choose_eq_zero_of_lt (by omega : a.1 < r.1)]
      have hL_col : ∀ s : Fin n,
          (if s.1 ≤ b.1 then (b.1.choose s.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - s.1) * c ^ s.1 else 0) =
            (b.1.choose s.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - s.1) * c ^ s.1 := by
        intro s
        by_cases hsb : s.1 ≤ b.1
        · simp [hsb]
        · simp [hsb, Nat.choose_eq_zero_of_lt (by omega : b.1 < s.1)]
      have htrunc_a : ∀ x : Fin τ,
          (∑ r ∈ range (a.1 + 1), (a.1.choose r : ℝ) * (-Real.sqrt p) ^ (a.1 - r) * c ^ r *
            (x.1.choose r : ℝ)) =
          ∑ r : Fin n, (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 *
            (x.1.choose r.1 : ℝ) := by
        intro x
        rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (a.1.choose r : ℝ) *
          (-Real.sqrt p) ^ (a.1 - r) * c ^ r * (x.1.choose r : ℝ)) n]
        refine Finset.sum_subset_zero_on_sdiff (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_range] at hr ⊢; have ha1 : a.1 < n := a.2; omega
        · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hr
          simp [Nat.choose_eq_zero_of_lt (by omega : a.1 < r)]
      have htrunc_b : ∀ x : Fin τ,
          (∑ s ∈ range (b.1 + 1), (b.1.choose s : ℝ) * (-Real.sqrt p) ^ (b.1 - s) * c ^ s *
            ((τ - 1 - x.1).choose s : ℝ)) =
          ∑ s : Fin n, (b.1.choose s.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - s.1) * c ^ s.1 *
            ((τ - 1 - x.1).choose s.1 : ℝ) := by
        intro x
        rw [Fin.sum_univ_eq_sum_range (fun s : ℕ ↦ (b.1.choose s : ℝ) *
          (-Real.sqrt p) ^ (b.1 - s) * c ^ s * ((τ - 1 - x.1).choose s : ℝ)) n]
        refine Finset.sum_subset_zero_on_sdiff (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_range] at hs ⊢; have hb1 : b.1 < n := b.2; omega
        · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hs
          simp [Nat.choose_eq_zero_of_lt (by omega : b.1 < s)]
      simp_rw [hL_row, hL_col, htrunc_a, htrunc_b]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin τ)))
        (t := (Finset.univ : Finset (Fin n)))]
      have hinner_xs : ∀ r : Fin n,
          (∑ x : Fin τ, ∑ s : Fin n,
            (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 * (x.1.choose r.1 : ℝ) *
              ((1 - p) * (Real.sqrt p) ^ (τ - 1) *
                ((b.1.choose s.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - s.1) * c ^ s.1 *
                  ((τ - 1 - x.1).choose s.1 : ℝ)))) =
          ∑ s : Fin n, ∑ x : Fin τ,
            (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 * (x.1.choose r.1 : ℝ) *
              ((1 - p) * (Real.sqrt p) ^ (τ - 1) *
                ((b.1.choose s.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - s.1) * c ^ s.1 *
                  ((τ - 1 - x.1).choose s.1 : ℝ))) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hinner_xs]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpull_j : (∑ j : Fin τ,
            (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 * (j.1.choose r.1 : ℝ) *
              ((1 - p) * (Real.sqrt p) ^ (τ - 1) *
                ((b.1.choose s.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - s.1) * c ^ s.1 *
                  ((τ - 1 - j.1).choose s.1 : ℝ)))) =
          ((1 - p) * (Real.sqrt p) ^ (τ - 1) *
            ((a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 *
              ((b.1.choose s.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - s.1) * c ^ s.1))) *
            ∑ j : Fin τ, (j.1.choose r.1 : ℝ) * ((τ - 1 - j.1).choose s.1 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpull_j, hchu]
      ring
    have hL_tri : L.IsLowerTriangular := by
      intro a r har
      have hlt : a.1 < r.1 := har
      simp only [L, Matrix.of_apply]
      simp [show ¬ r.1 ≤ a.1 by omega]
    have hL_det : L.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ hL_tri]
      refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
      simp only [L, Matrix.of_apply, le_refl, ↓reduceIte, Nat.choose_self,
        Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      exact pow_ne_zero _ hc_pos.ne'
    have hM_det : M.det ≠ 0 := vandermonde_binom_hankel_det_ne_zero hnτ
    rw [hmat_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hp_sub_ne (pow_ne_zero _ hξ_ne)))
      (mul_ne_zero (mul_ne_zero hL_det hM_det) hL_det)
  · rw [min_eq_right hτn] at hle_min ⊢
    refine le_antisymm hle_min ?_
    let Oτ : Matrix (Fin τ) (Fin τ) ℝ := Matrix.of fun a j ↦
      ∑ i : Fin τ, (tildeF ^ a.1) i j
    let Cτ : Matrix (Fin τ) (Fin τ) ℝ := Matrix.of fun i b ↦
      (1 - p) * (Real.sqrt p) ^ (τ - 1) * ∑ j : Fin τ, (tildeF ^ b.1) i j
    have hsub_eq : (shiftedHankelMatrix (discDelayMarkov p τ) n).submatrix
        (Fin.castLE hτn) (Fin.castLE hτn) = Oτ * Cτ := by
      rw [hfac]
      ext a b
      simp [obsMat, ctrlMat, Oτ, Cτ, Matrix.submatrix_apply, Matrix.mul_apply]
    let Lτ : Matrix (Fin τ) (Fin τ) ℝ := Matrix.of fun a r ↦
      if r.1 ≤ a.1 then (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 else 0
    let Uτ : Matrix (Fin τ) (Fin τ) ℝ := Matrix.of fun r j ↦
      (j.1.choose r.1 : ℝ)
    let Vτ : Matrix (Fin τ) (Fin τ) ℝ := Matrix.of fun i r ↦
      ((τ - 1 - i.1).choose r.1 : ℝ)
    have hLτ_tri : Lτ.IsLowerTriangular := by
      intro a r har
      have hlt : a.1 < r.1 := har
      simp only [Lτ, Matrix.of_apply]
      simp [show ¬ r.1 ≤ a.1 by omega]
    have hLτ_det : Lτ.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ hLτ_tri]
      refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
      simp only [Lτ, Matrix.of_apply, le_refl, ↓reduceIte, Nat.choose_self,
        Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      exact pow_ne_zero _ hc_pos.ne'
    have hUτ_det : Uτ.det ≠ 0 := by
      have hUτ_tri : (Uτᵀ).IsLowerTriangular := by
        intro j r hjr
        simp only [Matrix.transpose_apply, Uτ, Matrix.of_apply]
        have hjr' : j.1 < r.1 := hjr
        rw [Nat.choose_eq_zero_of_lt hjr', Nat.cast_zero]
      rw [← Matrix.det_transpose, Matrix.det_of_isLowerTriangular _ hUτ_tri]
      refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
      simp [Uτ]
    have hOτ_eq : Oτ = Lτ * Uτ := by
      ext a j
      simp only [Oτ, Lτ, Uτ, Matrix.of_apply, Matrix.mul_apply]
      rw [hobs_entry]
      have hL_row : ∀ r : Fin τ,
          (if r.1 ≤ a.1 then (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 else 0) =
            (a.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (a.1 - r.1) * c ^ r.1 := by
        intro r
        by_cases hra : r.1 ≤ a.1
        · simp [hra]
        · simp [hra, Nat.choose_eq_zero_of_lt (by omega : a.1 < r.1)]
      simp_rw [hL_row]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ (a.1.choose r : ℝ) * (-Real.sqrt p) ^ (a.1 - r) *
        c ^ r * (j.1.choose r : ℝ)) τ]
      refine Finset.sum_subset_zero_on_sdiff (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_range] at hr ⊢; have ha1 : a.1 < τ := a.2; omega
      · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hr
        rw [Nat.choose_eq_zero_of_lt (by omega : a.1 < r), Nat.cast_zero, zero_mul, zero_mul,
          zero_mul]
    have hO_det : Oτ.det ≠ 0 := by
      rw [hOτ_eq, Matrix.det_mul]
      exact mul_ne_zero hLτ_det hUτ_det
    have hCτ_eq : Cτ = ((1 - p) * (Real.sqrt p) ^ (τ - 1)) • (Vτ * Lτᵀ) := by
      ext i b
      simp only [Cτ, Vτ, Lτ, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul]
      rw [hctrl_entry]
      congr 1
      have hL_col : ∀ r : Fin τ,
          (if r.1 ≤ b.1 then (b.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - r.1) * c ^ r.1 else 0) =
            (b.1.choose r.1 : ℝ) * (-Real.sqrt p) ^ (b.1 - r.1) * c ^ r.1 := by
        intro r
        by_cases hrb : r.1 ≤ b.1
        · simp [hrb]
        · simp [hrb, Nat.choose_eq_zero_of_lt (by omega : b.1 < r.1)]
      simp_rw [hL_col]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((τ - 1 - i.1).choose r : ℝ) *
        ((b.1.choose r : ℝ) * (-Real.sqrt p) ^ (b.1 - r) * c ^ r)) τ]
      refine Finset.sum_subset_zero_on_sdiff (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        (fun _ _ ↦ by ring)
      · simp only [Finset.mem_range] at hr ⊢; have hb1 : b.1 < τ := b.2; omega
      · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hr
        rw [Nat.choose_eq_zero_of_lt (by omega : b.1 < r), Nat.cast_zero, zero_mul, zero_mul,
          mul_zero]
    have hVτ_det : Vτ.det ≠ 0 := by
      have hVrev : Vτ.submatrix Fin.rev id = Uτᵀ := by
        ext i r
        simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, Vτ, Uτ, Matrix.of_apply]
        have hrev : τ - 1 - (Fin.rev i).1 = i.1 := by
          rw [Fin.val_rev]
          have hi1 : i.1 < τ := i.2
          omega
        rw [hrev]
      have hsub_mul : Vτ.submatrix Fin.rev id =
          (Matrix.of fun i j : Fin τ ↦ if Fin.rev i = j then (1 : ℝ) else 0) * Vτ := by
        ext i j
        simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (Fin.rev i)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      intro hV0
      have hU0 : (Uτᵀ).det = 0 := by
        rw [← hVrev, hsub_mul, Matrix.det_mul, hV0, mul_zero]
      rw [Matrix.det_transpose] at hU0
      exact hUτ_det hU0
    have hC_det : Cτ.det ≠ 0 := by
      rw [hCτ_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hp_sub_ne (pow_ne_zero _ hξ_ne)))
        (mul_ne_zero hVτ_det hLτ_det)
    have hOC_rank : (Oτ * Cτ).rank = τ := by
      rw [matrix_rank_eq_iff_det_ne_zero', Matrix.det_mul]
      exact mul_ne_zero hO_det hC_det
    calc
      τ = (Oτ * Cτ).rank := hOC_rank.symm
      _ = ((shiftedHankelMatrix (discDelayMarkov p τ) n).submatrix
            (Fin.castLE hτn) (Fin.castLE hτn)).rank := by rw [hsub_eq]
      _ ≤ (shiftedHankelMatrix (discDelayMarkov p τ) n).rank :=
          Matrix.rank_submatrix_le _ _ _

end Papers.arxiv_2306_11805
