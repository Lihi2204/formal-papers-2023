module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Series
   representations for the characteristic function of the multidimensional Markov random
   flight", arXiv:2311.08102 (v1), https://arxiv.org/abs/2311.08102, DOI:
   https://doi.org/10.1007/s10955-024-03290-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_08102/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2311_08102.HypergeometricRecurrence

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

/-!
# Toeplitz–Hessenberg Determinants and Quotient Recurrence Polynomials

This module establishes the Toeplitz–Hessenberg determinantal representations and polynomial
degree and coefficient majorant theorems for the quotient recurrence sequences in A. D. Kolesnik,
*Series representations for the characteristic function of the multidimensional Markov random
flight* (`arXiv:2311.08102v1`).

## Main declarations

* **Toeplitz–Hessenberg determinant representation**:
  * `Papers.arxiv_2311_08102.quotientHessenbergMatrix`,
    `Papers.arxiv_2311_08102.neg_one_pow_mul_det_quotientHessenbergMatrix`.
* **Polynomial recurrence structure, coefficient bounds, and exact degree**:
  * `Papers.arxiv_2311_08102.quotientRecurrencePoly`,
    `Papers.arxiv_2311_08102.eval_quotientRecurrencePoly`,
    `Papers.arxiv_2311_08102.abs_coeff_quotientRecurrencePoly_le`,
    `Papers.arxiv_2311_08102.alternating_coeff_quotientRecurrencePoly_pos`,
    `Papers.arxiv_2311_08102.quotientRecurrencePoly_ne_zero`,
    `Papers.arxiv_2311_08102.natDegree_quotientRecurrencePoly`,
    `Papers.arxiv_2311_08102.degree_quotientRecurrencePoly`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2311.08102v1`):

* Section 3, Remark 2 (`\label{eq19}`) and Section 4, Remark 4 (`\label{eq27}`):
  `quotientHessenbergMatrix`, `neg_one_pow_mul_det_quotientHessenbergMatrix`.
* Section 4, Remark 5: `quotientRecurrencePoly`, `eval_quotientRecurrencePoly`,
  `abs_coeff_quotientRecurrencePoly_le`, `natDegree_quotientRecurrencePoly`,
  `degree_quotientRecurrencePoly`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08102

open Finset
open scoped Matrix

/-! ### 1. Toeplitz–Hessenberg determinant formula -/

section HessenbergDeterminant

/-- The `n × n` lower-Hessenberg Toeplitz-type matrix whose determinant (up to `(-1) ^ (n + 1)`)
computes `quotientRecurrence lam a n` for `1 ≤ n`. -/
def quotientHessenbergMatrix (lam : ℝ) (a : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (j : ℕ) = 0 then a ((i : ℕ) + 1)
    else if (j : ℕ) = (i : ℕ) + 1 then 1
    else if (j : ℕ) ≤ (i : ℕ) then -lam * a ((i : ℕ) + 1 - (j : ℕ))
    else 0

/-- Definitional equation for `quotientHessenbergMatrix`. -/
theorem quotientHessenbergMatrix_def (lam : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    quotientHessenbergMatrix lam a n =
      Matrix.of fun i j : Fin n ↦
        if (j : ℕ) = 0 then a ((i : ℕ) + 1)
        else if (j : ℕ) = (i : ℕ) + 1 then 1
        else if (j : ℕ) ≤ (i : ℕ) then -lam * a ((i : ℕ) + 1 - (j : ℕ))
        else 0 := by
  rw [quotientHessenbergMatrix]

/-- Entrywise evaluation of `quotientHessenbergMatrix`. -/
@[simp, grind =]
theorem quotientHessenbergMatrix_apply (lam : ℝ) (a : ℕ → ℝ) {n : ℕ} (i j : Fin n) :
    quotientHessenbergMatrix lam a n i j =
      if (j : ℕ) = 0 then a ((i : ℕ) + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then 1
      else if (j : ℕ) ≤ (i : ℕ) then -lam * a ((i : ℕ) + 1 - (j : ℕ))
      else 0 := by
  rw [quotientHessenbergMatrix, Matrix.of_apply]

/-- Toeplitz–Hessenberg determinant formula: for `a 1 = 1` and `1 ≤ n`,
`(-1) ^ (n + 1) * det(quotientHessenbergMatrix lam a n) = quotientRecurrence lam a n`. -/
theorem neg_one_pow_mul_det_quotientHessenbergMatrix (lam : ℝ) {a : ℕ → ℝ} (ha1 : a 1 = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n + 1) * (quotientHessenbergMatrix lam a n).det = quotientRecurrence lam a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let d : Fin (m + 1) → ℝ := fun j ↦ if (j : ℕ) = 0 then (1 : ℝ) else -1
  let p : ℕ → ℕ → ℝ := fun j i ↦ if i = 0 then a (j + 1) else lam * a (j + 1 - i)
  have hd_det : (Matrix.diagonal d).det = (-1 : ℝ) ^ (m + 1 + 1) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [d, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_one_ne_zero, one_mul,
      Finset.prod_const, Finset.card_fin]
    rw [show m + 1 + 1 = m + 2 by omega, pow_add]; norm_num
  have hmat : (quotientHessenbergMatrix lam a (m + 1) * Matrix.diagonal d)ᵀ =
      Matrix.unitHessenbergColMatrix p (m + 1) := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.mul_diagonal, quotientHessenbergMatrix_apply,
      Matrix.unitHessenbergColMatrix_apply]
    dsimp only [d, p]; split_ifs <;> first | (exfalso; omega) | ring1
  have hdet_eq : (-1 : ℝ) ^ (m + 1 + 1) * (quotientHessenbergMatrix lam a (m + 1)).det =
      (Matrix.unitHessenbergColMatrix p (m + 1)).det := by
    rw [mul_comm, ← hd_det, ← Matrix.det_mul, ← Matrix.det_transpose, hmat]
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 1 else quotientRecurrence lam a k
  have hu : (Matrix.unitHessenbergColMatrix p (m + 1)).det = u (m + 1) := by
    refine Matrix.det_unitHessenbergColMatrix_eq_of_rec_one rfl fun j _ ↦ ?_
    rcases j with _ | r
    · simp [u, p, ha1]
    · have hu_succ : u (r + 2) = quotientRecurrence lam a (r + 2) := by simp [u]
      rw [hu_succ, quotientRecurrence_of_two_le lam a (by omega), Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r + 2)]
      simp only [p, u, ↓reduceIte, mul_one]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ ↦ r + 2 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨r + 2 - k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_Ico] at hi
        simp only [↓reduceIte, show r + 2 - i ≠ 0 by omega,
          show r + 2 - (r + 2 - i) = i by omega]
        ring
  rw [hdet_eq, hu]; simp [u]

end HessenbergDeterminant

/-! ### 2. Polynomial structure and exact degree theorem -/

section PolynomialStructure

open Polynomial

/-- Polynomial family obtained by specializing `quotientRecurrence` to the odd-indexed monomial
weights `a_{2k} = 0`, `a_{2k+1}(X) = c_k * X ^ k`. -/
def quotientRecurrencePoly (lam : ℝ) (c : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      (if Even (n + 2) then 0 else C (c ((n + 1) / 2)) * X ^ ((n + 1) / 2)) +
        C lam * ∑ k ∈ (Finset.Ico 1 (n + 2)).attach,
          quotientRecurrencePoly lam c (n + 2 - k.1) *
            (if Even k.1 then 0 else C (c ((k.1 - 1) / 2)) * X ^ ((k.1 - 1) / 2))
termination_by n => n
decreasing_by have := Finset.mem_Ico.mp k.2; omega

/-- Definitional equation for `quotientRecurrencePoly`. -/
theorem quotientRecurrencePoly_def (lam : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    quotientRecurrencePoly lam c n = match n with
      | 0 => 0
      | 1 => 1
      | m + 2 =>
          (if Even (m + 2) then 0 else C (c ((m + 1) / 2)) * X ^ ((m + 1) / 2)) +
            C lam * ∑ k ∈ Finset.Ico 1 (m + 2),
              quotientRecurrencePoly lam c (m + 2 - k) *
                (if Even k then 0 else C (c ((k - 1) / 2)) * X ^ ((k - 1) / 2)) := by
  rcases n with _ | _ | k
  · rw [quotientRecurrencePoly]
  · rw [quotientRecurrencePoly]
  · rw [quotientRecurrencePoly]; dsimp only; congr 2
    exact Finset.sum_attach (Finset.Ico 1 (k + 2))
      (fun j ↦ quotientRecurrencePoly lam c (k + 2 - j) *
        (if Even j then 0 else C (c ((j - 1) / 2)) * X ^ ((j - 1) / 2)))

@[simp, grind =]
theorem quotientRecurrencePoly_zero (lam : ℝ) (c : ℕ → ℝ) :
    quotientRecurrencePoly lam c 0 = 0 := by rw [quotientRecurrencePoly_def]

@[simp, grind =]
theorem quotientRecurrencePoly_one (lam : ℝ) (c : ℕ → ℝ) :
    quotientRecurrencePoly lam c 1 = 1 := by rw [quotientRecurrencePoly_def]

/-- Unfolding of `quotientRecurrencePoly` for `2 ≤ n`. -/
theorem quotientRecurrencePoly_of_two_le (lam : ℝ) (c : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    quotientRecurrencePoly lam c n =
      (if Even n then 0 else C (c ((n - 1) / 2)) * X ^ ((n - 1) / 2)) +
        C lam * ∑ k ∈ Finset.Ico 1 n,
          quotientRecurrencePoly lam c (n - k) *
            (if Even k then 0 else C (c ((k - 1) / 2)) * X ^ ((k - 1) / 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact quotientRecurrencePoly_def lam c (m + 2)

/-- Even-index split recurrence for `quotientRecurrencePoly` for `1 ≤ n`. -/
theorem quotientRecurrencePoly_two_mul (lam : ℝ) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    quotientRecurrencePoly lam c (2 * n) =
      C lam * ∑ k ∈ Finset.range n,
        quotientRecurrencePoly lam c (2 * n - 2 * k - 1) * (C (c k) * X ^ k) := by
  rw [quotientRecurrencePoly_of_two_le lam c (by omega)]
  simp only [even_two_mul n, ↓reduceIte, zero_add]; congr 1
  have hsum := sum_Ico_eq_sum_range_odd
    (fun k ↦ quotientRecurrencePoly lam c (2 * n - k) *
      (if Even k then 0 else C (c ((k - 1) / 2)) * X ^ ((k - 1) / 2)))
    (fun k ↦ by simp [even_two_mul k]) (2 * n)
  rw [Nat.mul_div_right n (by omega)] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Nat.not_even_two_mul_add_one k, ↓reduceIte]
  rw [Nat.add_sub_cancel, Nat.mul_div_right k (by omega), Nat.sub_add_eq]

/-- Odd-index split recurrence for `quotientRecurrencePoly` for `1 ≤ n`. -/
theorem quotientRecurrencePoly_two_mul_add_one (lam : ℝ) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    quotientRecurrencePoly lam c (2 * n + 1) =
      C (c n) * X ^ n +
        C lam * ∑ k ∈ Finset.range n,
          quotientRecurrencePoly lam c (2 * n - 2 * k) * (C (c k) * X ^ k) := by
  rw [quotientRecurrencePoly_of_two_le lam c (by omega)]
  simp only [Nat.not_even_two_mul_add_one n, ↓reduceIte, Nat.add_sub_cancel]
  rw [Nat.mul_div_right n (by omega)]; congr 2
  have hsum := sum_Ico_eq_sum_range_odd
    (fun k ↦ quotientRecurrencePoly lam c (2 * n + 1 - k) *
      (if Even k then 0 else C (c ((k - 1) / 2)) * X ^ ((k - 1) / 2)))
    (fun k ↦ by simp [even_two_mul k]) (2 * n + 1)
  rw [show (2 * n + 1) / 2 = n by omega] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Nat.not_even_two_mul_add_one k, ↓reduceIte, Nat.add_sub_cancel]
  rw [Nat.mul_div_right k (by omega), show 2 * n + 1 - (2 * k + 1) = 2 * n - 2 * k by omega]

/-- Evaluation bridge: `(quotientRecurrencePoly lam c n).eval u` equals `quotientRecurrence`
applied to the odd-indexed weight sequence `m ↦ c ((m - 1) / 2) * u ^ ((m - 1) / 2)` (with `0` at
even `m`). -/
theorem eval_quotientRecurrencePoly (lam : ℝ) (c : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    (quotientRecurrencePoly lam c n).eval u =
      quotientRecurrence lam
        (fun m ↦ if Even m then 0 else c ((m - 1) / 2) * u ^ ((m - 1) / 2)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [quotientRecurrencePoly_of_two_le lam c (by omega),
        quotientRecurrence_of_two_le lam _ (by omega)]
      simp only [eval_add, eval_mul, eval_C, eval_finsetSum]
      have heval_term : ∀ j,
          (if Even j then (0 : Polynomial ℝ) else C (c ((j - 1) / 2)) * X ^ ((j - 1) / 2)).eval u =
            if Even j then 0 else c ((j - 1) / 2) * u ^ ((j - 1) / 2) := fun j ↦ by
        split_ifs <;> simp
      rw [heval_term (m + 2)]; congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [ih (m + 2 - k) (by omega), heval_term k]

private lemma coeff_mul_pow_le_eval {P : Polynomial ℝ} (hP : ∀ i, 0 ≤ P.coeff i) {u : ℝ}
    (hu : 0 ≤ u) (r : ℕ) : P.coeff r * u ^ r ≤ P.eval u := by
  rw [eval_eq_sum, sum_def]
  by_cases hr : r ∈ P.support
  · exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hP i) (pow_nonneg hu i)) hr
  · rw [mem_support_iff, not_not] at hr; rw [hr, zero_mul]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP i) (pow_nonneg hu i)

private lemma abs_coeff_quotientRecurrencePoly_le_abs {lam : ℝ} (hlam : 0 ≤ lam) (c : ℕ → ℝ) :
    ∀ n r : ℕ, |(quotientRecurrencePoly lam c n).coeff r| ≤
      (quotientRecurrencePoly lam (fun k ↦ |c k|) n).coeff r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r
    rcases n with _ | _ | m
    · simp
    · rw [quotientRecurrencePoly_one, quotientRecurrencePoly_one, coeff_one]; split_ifs <;> norm_num
    · rw [quotientRecurrencePoly_of_two_le lam c (by omega),
        quotientRecurrencePoly_of_two_le lam (fun k ↦ |c k|) (by omega)]
      simp only [coeff_add, coeff_C_mul, finsetSum_coeff]
      have hhead : |(if Even (m + 2) then (0 : Polynomial ℝ)
            else C (c ((m + 2 - 1) / 2)) * X ^ ((m + 2 - 1) / 2)).coeff r| =
          (if Even (m + 2) then (0 : Polynomial ℝ)
            else C (|c ((m + 2 - 1) / 2)|) * X ^ ((m + 2 - 1) / 2)).coeff r := by
        split_ifs with hev
        · simp
        · rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]; split_ifs <;> simp
      have hterm : ∀ k ∈ Finset.Ico 1 (m + 2),
          |(quotientRecurrencePoly lam c (m + 2 - k) *
              (if Even k then (0 : Polynomial ℝ)
                else C (c ((k - 1) / 2)) * X ^ ((k - 1) / 2))).coeff r| ≤
            (quotientRecurrencePoly lam (fun j ↦ |c j|) (m + 2 - k) *
              (if Even k then (0 : Polynomial ℝ)
                else C (|c ((k - 1) / 2)|) * X ^ ((k - 1) / 2))).coeff r := by
        intro k hk; rw [Finset.mem_Ico] at hk
        split_ifs with hev
        · simp
        · rw [← mul_assoc, ← mul_assoc, coeff_mul_X_pow', coeff_mul_X_pow']
          split_ifs with hle
          · rw [coeff_mul_C, coeff_mul_C, abs_mul]
            exact mul_le_mul_of_nonneg_right (ih (m + 2 - k) (by omega) _) (abs_nonneg _)
          · simp
      refine (abs_add_le _ _).trans ?_
      rw [hhead, abs_mul, abs_of_nonneg hlam]; gcongr
      exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)

/-- Weighted polynomial coefficient majorant bound: if `0 ≤ R`, `0 ≤ lam`, `0 ≤ u`, and
`|c k| * u ^ k ≤ R ^ (2 * k)` for all `k`, then every weighted coefficient
`|(quotientRecurrencePoly lam c n).coeff r| * u ^ r` is bounded by `(R + lam) ^ (n - 1)` for
`1 ≤ n`. -/
theorem abs_coeff_quotientRecurrencePoly_le {lam R u : ℝ} (hR : 0 ≤ R) (hlam : 0 ≤ lam)
    (hu : 0 ≤ u) {c : ℕ → ℝ} (hc : ∀ k : ℕ, |c k| * u ^ k ≤ R ^ (2 * k)) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) :
    |(quotientRecurrencePoly lam c n).coeff r| * u ^ r ≤ (R + lam) ^ (n - 1) := by
  have hle := abs_coeff_quotientRecurrencePoly_le_abs hlam c n
  have hnonneg : ∀ i, 0 ≤ (quotientRecurrencePoly lam (fun k ↦ |c k|) n).coeff i :=
    fun i ↦ (abs_nonneg _).trans (hle i)
  calc |(quotientRecurrencePoly lam c n).coeff r| * u ^ r
      ≤ (quotientRecurrencePoly lam (fun k ↦ |c k|) n).coeff r * u ^ r :=
        mul_le_mul_of_nonneg_right (hle r) (pow_nonneg hu r)
    _ ≤ (quotientRecurrencePoly lam (fun k ↦ |c k|) n).eval u :=
        coeff_mul_pow_le_eval hnonneg hu r
    _ ≤ |(quotientRecurrencePoly lam (fun k ↦ |c k|) n).eval u| := le_abs_self _
    _ = |quotientRecurrence lam
          (fun m ↦ if Even m then 0 else |c ((m - 1) / 2)| * u ^ ((m - 1) / 2)) n| := by
        rw [eval_quotientRecurrencePoly]
    _ ≤ (R + lam) ^ (n - 1) := by
        refine abs_quotientRecurrence_le hR hlam (fun m _ ↦ ?_) hn
        split_ifs with hev
        · rw [abs_zero]; exact pow_nonneg hR (m - 1)
        · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
          rw [Nat.add_sub_cancel, Nat.mul_div_right k (by omega),
            abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hu _))]
          exact hc k

/-- Vanishing of coefficients of `quotientRecurrencePoly` above `(n - 1) / 2`. -/
theorem coeff_quotientRecurrencePoly_eq_zero_of_lt (lam : ℝ) (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {d : ℕ} (hd : (n - 1) / 2 < d) :
    (quotientRecurrencePoly lam c n).coeff d = 0 := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [quotientRecurrencePoly_one, coeff_one]; simp [show d ≠ 0 by omega]
    · rw [quotientRecurrencePoly_of_two_le lam c hgt, coeff_add, coeff_C_mul, finsetSum_coeff]
      have hhead : (if Even n then (0 : Polynomial ℝ)
          else C (c ((n - 1) / 2)) * X ^ ((n - 1) / 2)).coeff d = 0 := by
        split_ifs with hev
        · simp
        · rw [coeff_C_mul_X_pow]; simp [show d ≠ (n - 1) / 2 by omega]
      have hsum : ∑ k ∈ Finset.Ico 1 n,
          (quotientRecurrencePoly lam c (n - k) *
            (if Even k then (0 : Polynomial ℝ)
              else C (c ((k - 1) / 2)) * X ^ ((k - 1) / 2))).coeff d = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Ico] at hk; split_ifs with hev
          · simp
          · have hk_odd : k = 2 * ((k - 1) / 2) + 1 := by
              obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hev; omega
            rw [← mul_assoc, coeff_mul_X_pow']; split_ifs with hle
            · rw [coeff_mul_C, ih (n - k) (by omega) (by omega) (by omega), zero_mul]
            · rfl
      rw [hhead, hsum, mul_zero, add_zero]

/-- Exact `(n - 1) / 2`-th coefficient at odd indices `2 * r + 1` (`1 ≤ r`). -/
theorem coeff_quotientRecurrencePoly_two_mul_add_one (lam : ℝ) (c : ℕ → ℝ) {r : ℕ}
    (hr : 1 ≤ r) : (quotientRecurrencePoly lam c (2 * r + 1)).coeff r = c r := by
  rw [quotientRecurrencePoly_two_mul_add_one lam c hr, coeff_add, coeff_C_mul_X_pow]
  simp only [↓reduceIte, coeff_C_mul, finsetSum_coeff]
  have hzero : ∑ k ∈ Finset.range r,
      (quotientRecurrencePoly lam c (2 * r - 2 * k) * (C (c k) * X ^ k)).coeff r = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkr : k < r := Finset.mem_range.mp hk
      rw [← mul_assoc, coeff_mul_X_pow']
      simp only [show k ≤ r by omega, ↓reduceIte, coeff_mul_C]
      rw [coeff_quotientRecurrencePoly_eq_zero_of_lt lam c (by omega) (by omega), zero_mul]
  rw [hzero, mul_zero, add_zero]

/-- Exact `(n - 1) / 2`-th coefficient at even indices `2 * r` (`1 ≤ r`). -/
theorem coeff_quotientRecurrencePoly_two_mul (lam : ℝ) (c : ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (quotientRecurrencePoly lam c (2 * r)).coeff (r - 1) =
      lam * ∑ k ∈ Finset.range r, (if k = r - 1 then 1 else c (r - 1 - k)) * c k := by
  rw [quotientRecurrencePoly_two_mul lam c hr, coeff_C_mul, finsetSum_coeff]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k < r := Finset.mem_range.mp hk
  rw [← mul_assoc, coeff_mul_X_pow']
  simp only [show k ≤ r - 1 by omega, ↓reduceIte, coeff_mul_C]
  rw [show 2 * r - 2 * k - 1 = 2 * (r - 1 - k) + 1 by omega]
  by_cases hlast : k = r - 1
  · subst hlast; simp
  · simp only [hlast, ↓reduceIte]
    rw [coeff_quotientRecurrencePoly_two_mul_add_one lam c (by omega)]

/-- Specialized convolution formula for the `(r - 1)`-th coefficient of
`quotientRecurrencePoly lam c (2 * r)` when `c 0 = 1` and `1 ≤ r`. -/
theorem coeff_quotientRecurrencePoly_two_mul_of_eq_one (lam : ℝ) {c : ℕ → ℝ} (hc0 : c 0 = 1)
    {r : ℕ} (hr : 1 ≤ r) :
    (quotientRecurrencePoly lam c (2 * r)).coeff (r - 1) =
      lam * ∑ k ∈ Finset.range r, c (r - 1 - k) * c k := by
  rw [coeff_quotientRecurrencePoly_two_mul lam c hr]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · rw [h, Nat.sub_self, hc0]
  · rfl

/-- Sign-alternating positivity of the `(n - 1) / 2`-th coefficient for `0 < lam`, `1 ≤ n`, and
alternating positive weights `∀ k, 0 < (-1) ^ k * c k`. -/
theorem alternating_coeff_quotientRecurrencePoly_pos {lam : ℝ} (hlam : 0 < lam) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, 0 < (-1 : ℝ) ^ k * c k) {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℝ) ^ ((n - 1) / 2) * (quotientRecurrencePoly lam c n).coeff ((n - 1) / 2) := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr; have hr1 : 1 ≤ r := by omega
    rw [show r + r = 2 * r by omega, show (2 * r - 1) / 2 = r - 1 by omega,
      coeff_quotientRecurrencePoly_two_mul lam c hr1]
    have hsum : 0 < ∑ k ∈ Finset.range r,
        (-1 : ℝ) ^ (r - 1) * ((if k = r - 1 then 1 else c (r - 1 - k)) * c k) := by
      refine Finset.sum_pos (fun k hk ↦ ?_) ⟨0, Finset.mem_range.mpr hr1⟩
      have hkr : k < r := Finset.mem_range.mp hk
      rw [show (-1 : ℝ) ^ (r - 1) = (-1 : ℝ) ^ (r - 1 - k) * (-1 : ℝ) ^ k by
        rw [← pow_add, show r - 1 - k + k = r - 1 by omega]]
      split_ifs with hlast
      · rw [hlast, Nat.sub_self, pow_zero, one_mul, one_mul]; exact hc (r - 1)
      · rw [show (-1 : ℝ) ^ (r - 1 - k) * (-1 : ℝ) ^ k * (c (r - 1 - k) * c k) =
            ((-1 : ℝ) ^ (r - 1 - k) * c (r - 1 - k)) * ((-1 : ℝ) ^ k * c k) by ring]
        exact mul_pos (hc (r - 1 - k)) (hc k)
    calc 0 < lam * ∑ k ∈ Finset.range r,
            (-1 : ℝ) ^ (r - 1) * ((if k = r - 1 then 1 else c (r - 1 - k)) * c k) :=
          mul_pos hlam hsum
      _ = (-1 : ℝ) ^ (r - 1) * (lam * ∑ k ∈ Finset.range r,
            (if k = r - 1 then 1 else c (r - 1 - k)) * c k) := by rw [← Finset.mul_sum]; ring
  · subst hr; rw [show (2 * r + 1 - 1) / 2 = r by omega]
    rcases r with _ | m
    · simp
    · rw [coeff_quotientRecurrencePoly_two_mul_add_one lam c (by omega)]; exact hc (m + 1)

/-- Nonvanishing of `quotientRecurrencePoly lam c n` for `1 ≤ n`, `0 < lam`, and alternating
positive weights. -/
theorem quotientRecurrencePoly_ne_zero {lam : ℝ} (hlam : 0 < lam) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, 0 < (-1 : ℝ) ^ k * c k) {n : ℕ} (hn : 1 ≤ n) :
    quotientRecurrencePoly lam c n ≠ 0 := fun hzero ↦ by
  have hpos := alternating_coeff_quotientRecurrencePoly_pos hlam hc hn
  rw [hzero, coeff_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Exact natural degree `(n - 1) / 2` of `quotientRecurrencePoly lam c n` for `1 ≤ n`,
`0 < lam`, and alternating positive weights. -/
theorem natDegree_quotientRecurrencePoly {lam : ℝ} (hlam : 0 < lam) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, 0 < (-1 : ℝ) ^ k * c k) {n : ℕ} (hn : 1 ≤ n) :
    (quotientRecurrencePoly lam c n).natDegree = (n - 1) / 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    exact fun d hd ↦ coeff_quotientRecurrencePoly_eq_zero_of_lt lam c hn hd
  · exact right_ne_zero_of_mul (alternating_coeff_quotientRecurrencePoly_pos hlam hc hn).ne'

/-- Exact degree `((n - 1) / 2 : ℕ)` of `quotientRecurrencePoly lam c n` for `1 ≤ n`,
`0 < lam`, and alternating positive weights. -/
theorem degree_quotientRecurrencePoly {lam : ℝ} (hlam : 0 < lam) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, 0 < (-1 : ℝ) ^ k * c k) {n : ℕ} (hn : 1 ≤ n) :
    (quotientRecurrencePoly lam c n).degree = ((n - 1) / 2 : ℕ) := by
  rw [degree_eq_natDegree (quotientRecurrencePoly_ne_zero hlam hc hn),
    natDegree_quotientRecurrencePoly hlam hc hn]

end PolynomialStructure

end Papers.arxiv_2311_08102

end
