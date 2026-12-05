module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06106.Defs

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2301_06106.SquareZeroAPI
import Papers.arxiv_2301_06106.ReductionLemmas

/-!
# Characteristic Polynomials and Base Cases for `matT` and `matT'`

This module establishes the characteristic polynomials of `matT n s r` and `matT' n s r` over any
commutative ring `R` in the three base cases `s = 0`, `s = 1`, and `s = 2`, and combines them
with the descending similarity lemmas from `ReductionLemmas.lean` to compute the characteristic
polynomials for all `s = 3 * α + s₀` (`s₀ ∈ {0, 1, 2}`). All results rely only on standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2301_06106.charpoly_matT_zero`, `charpoly_matT'_zero`: base case `s = 0`.
* `Papers.arxiv_2301_06106.charpoly_matT_one`, `charpoly_matT'_one`,
  `charpoly_matT_one_expanded`, `charpoly_matT'_one_expanded`: base case `s = 1`, proved via
  elementary determinant sweeping and first-row Laplace expansion.
* `Papers.arxiv_2301_06106.charpoly_matT_two`, `charpoly_matT'_two`,
  `charpoly_matT_two_expanded`, `charpoly_matT'_two_expanded`: base case `s = 2`, proved via
  block upper-triangularization by signed transposition conjugation.
* `Papers.arxiv_2301_06106.isSimilar_matT_reduce`: inductive similarity reduction of
  `matT n (3 * α + s₀) r` and `matT' n (3 * α + s₀) r` to `s₀` over any ring.
* `Papers.arxiv_2301_06106.charpoly_matT_three_mul`, `charpoly_matT'_three_mul`,
  `charpoly_matT_three_mul_add_one_even`, `charpoly_matT'_three_mul_add_one_even`,
  `charpoly_matT_three_mul_add_one_odd`, `charpoly_matT'_three_mul_add_one_odd`,
  `charpoly_matT_three_mul_add_two_even`, `charpoly_matT'_three_mul_add_two_even`,
  `charpoly_matT_three_mul_add_two_odd`, `charpoly_matT'_three_mul_add_two_odd`: all five parts
  of the characteristic polynomial classification by `s mod 3` and parity of `α`.

## Source correspondence

* Section 3, Remark 3.7 (`\label{case0}`, `main.tex:473-475`): `charpoly_matT_zero`,
  `charpoly_matT'_zero`.
* Section 3, Lemma 3.8 (`\label{case1}`, `main.tex:477-564`): `charpoly_matT_one`,
  `charpoly_matT'_one`, `charpoly_matT_one_expanded`, `charpoly_matT'_one_expanded`.
* Section 3, Lemma 3.9 (`\label{case2}`, `main.tex:568-651`): `charpoly_matT_two`,
  `charpoly_matT'_two`, `charpoly_matT_two_expanded`, `charpoly_matT'_two_expanded`.
* Section 3, Theorem 3.10 (`\label{charpoly}`, `main.tex:655-703`): `isSimilar_matT_reduce`,
  `charpoly_matT_three_mul`, `charpoly_matT'_three_mul`,
  `charpoly_matT_three_mul_add_one_even`, `charpoly_matT'_three_mul_add_one_even`,
  `charpoly_matT_three_mul_add_one_odd`, `charpoly_matT'_three_mul_add_one_odd`,
  `charpoly_matT_three_mul_add_two_even`, `charpoly_matT'_three_mul_add_two_even`,
  `charpoly_matT_three_mul_add_two_odd`, `charpoly_matT'_three_mul_add_two_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open PaperLib Polynomial
open scoped Matrix

section CaseZero

variable {R : Type*} [CommRing R]

/-- Characteristic polynomial of `matT n 0 r` over any commutative ring for `1 ≤ n`. -/
theorem charpoly_matT_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (matT (R := R) n 0 r).charpoly = Polynomial.X ^ n - 1 := by
  rw [matT_zero_eq_companion hn, charpoly_companion_X_pow_sub_one hn]

/-- Characteristic polynomial of `matT' n 0 r` over any commutative ring for `1 ≤ n`. -/
theorem charpoly_matT'_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (matT' (R := R) n 0 r).charpoly = Polynomial.X ^ n - 1 := by
  rw [matT'_zero_eq_companion hn, charpoly_companion_X_pow_sub_one hn]

private lemma charpoly_companion_X_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Matrix.companion n (Polynomial.X ^ n + 1 : R[X])).charpoly = Polynomial.X ^ n + 1 := by
  refine Matrix.charpoly_companion_of_coeff ?_ ?_
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
      ite_eq_right (by omega), add_zero]
  · refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_X_pow_le n) ?_)
    exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (by omega))

private lemma X_pow_split {a b n : ℕ} (h : a + b = n) :
    (Polynomial.X : R[X]) ^ n = Polynomial.X ^ a * Polynomial.X ^ b := by
  rw [← pow_add, h]

end CaseZero

section CaseOneSweep

variable {R : Type*} [CommRing R]

private lemma charmatrix_companion_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix i j =
      (if i = j then Polynomial.X else 0) -
        (if i.1 = j.1 + 1 then 1 else 0) -
        (if i.1 = 0 ∧ j.1 + 1 = n then 1 else 0) := by
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, companion_X_pow_sub_one (by omega),
    Matrix.add_apply, singleJordanAndZeros_apply, eOne_apply, map_add]
  have h1 : (i.1 = j.1 + 1 ∧ j.1 + 1 < n - 0) ↔ i.1 = j.1 + 1 :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
  have h2 : (i.1 + 1 = 1 ∧ j.1 + 1 = n) ↔ (i.1 = 0 ∧ j.1 + 1 = n) := by omega
  simp only [h1, h2]
  split_ifs <;> simp [sub_add_eq_sub_sub]

private lemma elemAdd_mul_apply {n : ℕ} {S : Type*} [Ring S] (r c : Fin n) (a : S)
    (B : Matrix (Fin n) (Fin n) S) (p q : Fin n) :
    (elemAdd r c a * B) p q = B p q + if p = r then a * B c q else 0 := by
  rw [elemAdd_def, add_mul, one_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [Matrix.single_apply]
    by_cases hpr : p = r
    · subst hpr; simp
    · simp [hpr, Ne.symm hpr]
  · intro k _ hkc; rw [Matrix.single_apply, ite_eq_right (fun h ↦ hkc h.2.symm), zero_mul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma mul_elemAdd_apply {n : ℕ} {S : Type*} [CommRing S] (r c : Fin n) (a : S)
    (B : Matrix (Fin n) (Fin n) S) (p q : Fin n) :
    (B * elemAdd r c a) p q = B p q + if q = c then B p r * a else 0 := by
  rw [elemAdd_def, mul_add, mul_one, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.single_apply]
    by_cases hqc : q = c
    · subst hqc; simp [mul_comm]
    · simp [hqc, Ne.symm hqc]
  · intro k _ hkr; rw [Matrix.single_apply, ite_eq_right (fun h ↦ hkr h.1.symm), mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma det_sweep_right_step {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j < n)
    (a : R[X]) (D : Matrix (Fin n) (Fin n) R[X]) (hD : ∀ q, D ⟨j, by omega⟩ q = 0) :
    ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        a • eOne n i j + D).det =
      ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        (a * Polynomial.X) • eOne n i (j + 1) + D).det := by
  set M : Matrix (Fin n) (Fin n) R[X] :=
    (Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix
  set A : Matrix (Fin n) (Fin n) R[X] := M + a • eOne n i j + D
  set E : Matrix (Fin n) (Fin n) R[X] := elemAdd ⟨i - 1, by omega⟩ ⟨j, by omega⟩ a
  have hE : E.det = 1 := det_elemAdd (Fin.ne_of_val_ne (by dsimp; omega)) a
  have hmul : E * A = M + (a * Polynomial.X) • eOne n i (j + 1) + D := by
    refine Matrix.ext fun p q ↦ ?_
    rw [elemAdd_mul_apply]
    by_cases hp : p = ⟨i - 1, by omega⟩
    · rw [ite_eq_left hp]
      have hpi : p.1 + 1 = i := by rw [hp]; dsimp; omega
      have hB : A ⟨j, by omega⟩ q =
          (if (⟨j, by omega⟩ : Fin n) = q then (Polynomial.X : R[X]) else 0) -
            (if j = q.1 + 1 then (1 : R[X]) else 0) := by
        simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hD q, add_zero, eOne_apply,
          ite_eq_right (fun h : j + 1 = i ∧ q.1 + 1 = j ↦ by omega), mul_zero]
        dsimp only [M]
        rw [charmatrix_companion_apply (by omega),
          ite_eq_right (fun h : j = 0 ∧ q.1 + 1 = n ↦ by omega), sub_zero]
      rw [hB]
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eOne_apply]
      by_cases hq1 : q.1 + 1 = j
      · rw [ite_eq_left ⟨hpi, hq1⟩, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_left hq1.symm, ite_eq_right (fun h ↦ by omega)]; ring
      · by_cases hq2 : q.1 = j
        · rw [ite_eq_right (fun h ↦ hq1 h.2), ite_eq_left (Fin.ext (by dsimp; omega)),
            ite_eq_right (by omega), ite_eq_left ⟨hpi, by omega⟩]; ring
        · rw [ite_eq_right (fun h ↦ hq1 h.2), ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
            ite_eq_right (by omega), ite_eq_right (fun h ↦ by omega)]; ring
    · rw [ite_eq_right hp, add_zero]
      have hpi : p.1 + 1 ≠ i := fun h ↦ hp (Fin.ext (by dsimp; omega))
      simp [A, eOne_apply, hpi]
  change A.det = _
  rw [← one_mul A.det, ← hE, ← Matrix.det_mul, hmul]

private lemma det_sweep_right {n i j m : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j + m ≤ n)
    (a : R[X]) (D : Matrix (Fin n) (Fin n) R[X])
    (hD : ∀ t (_ : j ≤ t) (_ : t < j + m) (q : Fin n), D ⟨t, by omega⟩ q = 0) :
    ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        a • eOne n i j + D).det =
      ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        (a * Polynomial.X ^ m) • eOne n i (j + m) + D).det := by
  induction m generalizing j a with
  | zero => simp
  | succ m ih =>
    rw [det_sweep_right_step hi hij (by omega) a D (hD j (le_refl j) (by omega)),
      ih (by omega) (by omega) (a * Polynomial.X) (fun t ht1 ht2 ↦ hD t (by omega) (by omega)),
      mul_assoc, ← pow_succ', show j + 1 + m = j + (m + 1) by omega]

private lemma det_sweep_up_step {n i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hjn : j ≤ n)
    (a : R[X]) (D : Matrix (Fin n) (Fin n) R[X]) (hD : ∀ p, D p ⟨i - 2, by omega⟩ = 0) :
    ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        a • eOne n i j + D).det =
      ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        (a * Polynomial.X) • eOne n (i - 1) j + D).det := by
  set M : Matrix (Fin n) (Fin n) R[X] :=
    (Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix
  set A : Matrix (Fin n) (Fin n) R[X] := M + a • eOne n i j + D
  set E : Matrix (Fin n) (Fin n) R[X] := elemAdd ⟨i - 2, by omega⟩ ⟨j - 1, by omega⟩ a
  have hE : E.det = 1 := det_elemAdd (Fin.ne_of_val_ne (by dsimp; omega)) a
  have hmul : A * E = M + (a * Polynomial.X) • eOne n (i - 1) j + D := by
    refine Matrix.ext fun p q ↦ ?_
    rw [mul_elemAdd_apply]
    by_cases hq : q = ⟨j - 1, by omega⟩
    · rw [ite_eq_left hq]
      have hqj : q.1 + 1 = j := by rw [hq]; dsimp; omega
      have hB : A p ⟨i - 2, by omega⟩ =
          (if p = (⟨i - 2, by omega⟩ : Fin n) then (Polynomial.X : R[X]) else 0) -
            (if p.1 = i - 1 then (1 : R[X]) else 0) := by
        simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hD p, add_zero, eOne_apply,
          ite_eq_right (fun h : p.1 + 1 = i ∧ i - 2 + 1 = j ↦ by omega), mul_zero]
        dsimp only [M]
        rw [charmatrix_companion_apply (by omega),
          ite_eq_right (fun h : p.1 = 0 ∧ i - 2 + 1 = n ↦ by omega), sub_zero]
        simp [show i - 2 + 1 = i - 1 by omega]
      rw [hB]
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eOne_apply]
      by_cases hp1 : p.1 + 1 = i
      · rw [ite_eq_left ⟨hp1, hqj⟩, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_left (by omega), ite_eq_right (fun h ↦ by omega)]; ring
      · by_cases hp2 : p.1 + 1 = i - 1
        · rw [ite_eq_right (fun h ↦ hp1 h.1), ite_eq_left (Fin.ext (by dsimp; omega)),
            ite_eq_right (by omega), ite_eq_left ⟨hp2, hqj⟩]; ring
        · rw [ite_eq_right (fun h ↦ hp1 h.1), ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
            ite_eq_right (by omega), ite_eq_right (fun h ↦ hp2 h.1)]; ring
    · rw [ite_eq_right hq, add_zero]
      have hqj : q.1 + 1 ≠ j := fun h ↦ hq (Fin.ext (by dsimp; omega))
      simp [A, eOne_apply, hqj]
  change A.det = _
  rw [← mul_one A.det, ← hE, ← Matrix.det_mul, hmul]

private lemma det_sweep_up {n i j m : ℕ} (hm : m < i) (hij : i < j) (hjn : j ≤ n)
    (a : R[X]) (D : Matrix (Fin n) (Fin n) R[X])
    (hD : ∀ t (_ : i - m ≤ t) (_ : t < i) (p : Fin n), D p ⟨t - 1, by omega⟩ = 0) :
    ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        a • eOne n i j + D).det =
      ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        (a * Polynomial.X ^ m) • eOne n (i - m) j + D).det := by
  induction m generalizing i a with
  | zero => simp
  | succ m ih =>
    rw [det_sweep_up_step (by omega) hij hjn a D (hD (i - 1) (by omega) (by omega)),
      ih (by omega) (by omega) (a * Polynomial.X) (fun t ht1 ht2 ↦ hD t (by omega) (by omega)),
      mul_assoc, ← pow_succ', show i - 1 - m = i - (m + 1) by omega]

private lemma det_charmatrix_companion_add_corner {n : ℕ} (hn : 2 ≤ n) (p : R[X]) :
    ((Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix +
        p • eOne n 1 n).det = Polynomial.X ^ n - 1 + p := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set A : Matrix (Fin (d + 1)) (Fin (d + 1)) R[X] :=
    (Matrix.companion (d + 1) (Polynomial.X ^ (d + 1) - 1 : R[X])).charmatrix +
      p • eOne (d + 1) 1 (d + 1)
  have hA : ∀ i j : Fin (d + 1), A i j =
      (if i = j then Polynomial.X else 0) - (if i.1 = j.1 + 1 then 1 else 0) -
        (if i.1 = 0 ∧ j.1 + 1 = d + 1 then 1 else 0) +
        if i.1 + 1 = 1 ∧ j.1 + 1 = d + 1 then p else 0 := fun i j ↦ by
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eOne_apply,
      charmatrix_companion_apply (by omega : 2 ≤ d + 1)]
    split_ifs <;> simp
  rw [Matrix.det_succ_row_zero]
  have hne : (0 : Fin (d + 1)) ≠ Fin.last d := Fin.ne_of_val_ne (by dsimp; omega)
  rw [Finset.sum_eq_add (0 : Fin (d + 1)) (Fin.last d) hne]
  · have hA00 : A 0 0 = Polynomial.X := by rw [hA]; simp [show d ≠ 0 by omega]
    have hA0d : A 0 (Fin.last d) = -1 + p := by rw [hA]; simp [hne, sub_eq_add_neg]
    have hsub0 : (A.submatrix Fin.succ (0 : Fin (d + 1)).succAbove).det = Polynomial.X ^ d := by
      rw [Matrix.det_of_isLowerTriangular _ fun a b hab ↦ by
        rw [Matrix.submatrix_apply, Fin.succAbove_zero, hA]
        have hlt : a.1 < b.1 := hab
        simp [Fin.ne_of_val_ne (by dsimp; omega : a.succ.1 ≠ b.succ.1),
          show a.1 ≠ b.1 + 1 by omega]]
      simp [Fin.succAbove_zero,
        fun i : Fin d ↦ show A i.succ i.succ = Polynomial.X by rw [hA]; simp]
    have hsubd : (A.submatrix Fin.succ (Fin.last d).succAbove).det = (-1 : R[X]) ^ d := by
      rw [Matrix.det_of_isUpperTriangular fun a b hab ↦ by
        rw [Matrix.submatrix_apply, Fin.succAbove_last, hA]
        have hlt : b.1 < a.1 := hab
        simp [Fin.ne_of_val_ne (by dsimp; omega : a.succ.1 ≠ b.castSucc.1), hlt.ne']]
      simp [Fin.succAbove_last, fun i : Fin d ↦ show A i.succ i.castSucc = -1 by
        rw [hA]; simp [Fin.ne_of_val_ne (by dsimp; omega : i.succ.1 ≠ i.castSucc.1)]]
    have hsign : (-1 : R[X]) ^ (Fin.last d : ℕ) * (-1 + p) * (-1 : R[X]) ^ d = -1 + p := by
      rw [Fin.val_last, mul_right_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hA00, hA0d, hsub0, hsubd, Fin.val_zero, pow_zero, one_mul, hsign, ← pow_succ']; ring
  · intro j _ hj
    have hjd : j.1 ≠ d := fun h ↦ hj.2 (Fin.ext h)
    have hA0j : A 0 j = 0 := by rw [hA]; simp [hj.1.symm, hjd]
    rw [hA0j, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma singleJordanAndZeros_zero_eq_one_add {n : ℕ} (hn : 2 ≤ n) :
    singleJordanAndZeros (R := R) n 0 =
      singleJordanAndZeros n 1 + eOne n n (n - 1) := by
  rw [singleJordanAndZeros_eq_sum_eOne, singleJordanAndZeros_eq_sum_eOne, tsub_zero,
    show Finset.Ico 1 n = insert (n - 1) (Finset.Ico 1 (n - 1)) by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm, show n - 1 + 1 = n by omega]

private lemma matT_one_eq {n r : ℕ} (hr : r + 3 < n) :
    matT (R := R) n 1 r =
      Matrix.companion n (Polynomial.X ^ n - 1) +
        eOne n (n - r - 2) (n - 1) - eOne n 1 (n - r - 2) := by
  rw [matT_def, matN_of_ne_zero n (by omega) r, companion_X_pow_sub_one (by omega),
    singleJordanAndZeros_zero_eq_one_add (by omega),
    Finset.Icc_eq_empty (by omega : ¬ n - 2 * 1 - r ≤ n - 1 - r - 2),
    Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton,
    show n - 1 + 1 = n by omega, show n - 1 - r - 1 = n - r - 2 by omega]
  abel

private lemma matT'_one_eq {n r : ℕ} (hr : r + 3 < n) :
    matT' (R := R) n 1 r =
      Matrix.companion n (Polynomial.X ^ n - 1) -
        eOne n (n - r - 2) (n - 1) + eOne n 1 (n - r - 2) := by
  rw [matT'_def, matN'_eq_sum (by omega) (by omega) (by omega), companion_X_pow_sub_one (by omega),
    singleJordanAndZeros_zero_eq_one_add (by omega),
    Finset.Icc_eq_empty (by omega : ¬ n - 2 * 1 - r ≤ n - 1 - r - 2),
    Finset.sum_empty, Finset.Icc_self, Finset.sum_singleton,
    show n - 1 + 1 = n by omega, show n - 1 - r - 1 = n - r - 2 by omega]
  abel

private lemma charpoly_companion_perturb_one {n r : ℕ} (hr : r + 3 < n) (ε : R) :
    (Matrix.companion n (Polynomial.X ^ n - 1 : R[X]) +
        ε • eOne n (n - r - 2) (n - 1) - ε • eOne n 1 (n - r - 2)).charpoly =
      Polynomial.X ^ n + C ε * Polynomial.X ^ (r + 2) -
        C ε * Polynomial.X ^ (n - r - 2) - 1 := by
  set M := (Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charmatrix
  set k := n - r - 2 with hk_eq
  have hcharm :
      (Matrix.companion n (Polynomial.X ^ n - 1 : R[X]) +
          ε • eOne n k (n - 1) - ε • eOne n 1 k).charmatrix =
        M + (-C ε) • eOne n k (n - 1) + C ε • eOne n 1 k := by
    ext i j
    simp only [M, Matrix.charmatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, eOne_apply, map_sub, map_add, map_mul]
    split_ifs <;> simp <;> ring
  rw [Matrix.charpoly, hcharm]
  have hD1 : ∀ q : Fin n, (C ε • eOne (R := R[X]) n 1 k) ⟨n - 1, by omega⟩ q = 0 := fun q ↦ by
    simp [eOne_apply, show n - 1 ≠ 0 by omega]
  rw [det_sweep_right_step (by omega) (by omega) (by omega) (-C ε) (C ε • eOne n 1 k) hD1]
  have hD2 : ∀ t (_ : k - (k - 1) ≤ t) (ht2 : t < k) (p : Fin n),
      (C ε • eOne (R := R[X]) n 1 k) p ⟨t - 1, by omega⟩ = 0 := fun t _ ht2 p ↦ by
    simp [eOne_apply, show t - 1 + 1 ≠ k by omega]
  rw [show n - 1 + 1 = n by omega, det_sweep_up (m := k - 1) (by omega) (by omega) (le_refl n)
    (-C ε * Polynomial.X) (C ε • eOne n 1 k) hD2]
  have hpow_k : -C ε * Polynomial.X * Polynomial.X ^ (k - 1) = -C ε * Polynomial.X ^ k := by
    rw [mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]
  rw [show k - (k - 1) = 1 by omega, hpow_k,
    show M + (-C ε * Polynomial.X ^ k) • eOne n 1 n + C ε • eOne n 1 k =
      M + C ε • eOne n 1 k + (-C ε * Polynomial.X ^ k) • eOne n 1 n by abel]
  have hD3 : ∀ t (ht1 : k ≤ t) (_ : t < k + (r + 2)) (q : Fin n),
      ((-C ε * Polynomial.X ^ k) • eOne (R := R[X]) n 1 n) ⟨t, by omega⟩ q = 0 :=
    fun t ht1 _ q ↦ by simp [eOne_apply, show t ≠ 0 by omega]
  rw [det_sweep_right (m := r + 2) (by omega) (by omega) (by omega) (C ε)
    ((-C ε * Polynomial.X ^ k) • eOne n 1 n) hD3,
    show k + (r + 2) = n by omega, add_assoc, ← add_smul,
    det_charmatrix_companion_add_corner (by omega)]
  ring

/-- Expanded characteristic polynomial of `matT n 1 r` over any commutative ring for `r + 3 < n`. -/
theorem charpoly_matT_one_expanded {n r : ℕ} (hr : r + 3 < n) :
    (matT (R := R) n 1 r).charpoly =
      Polynomial.X ^ n + Polynomial.X ^ (r + 2) - Polynomial.X ^ (n - r - 2) - 1 := by
  simpa [matT_one_eq hr] using charpoly_companion_perturb_one (R := R) hr 1

/-- Factored characteristic polynomial of `matT n 1 r` over any commutative ring for `r + 3 < n`. -/
theorem charpoly_matT_one {n r : ℕ} (hr : r + 3 < n) :
    (matT (R := R) n 1 r).charpoly =
      (Polynomial.X ^ (r + 2) - 1) * (Polynomial.X ^ (n - r - 2) + 1) := by
  rw [charpoly_matT_one_expanded hr, X_pow_split (by omega : r + 2 + (n - r - 2) = n)]; ring

/-- Expanded characteristic polynomial of `matT' n 1 r` over any commutative ring for
`r + 3 < n`. -/
theorem charpoly_matT'_one_expanded {n r : ℕ} (hr : r + 3 < n) :
    (matT' (R := R) n 1 r).charpoly =
      Polynomial.X ^ n - Polynomial.X ^ (r + 2) + Polynomial.X ^ (n - r - 2) - 1 := by
  have heq : matT' (R := R) n 1 r =
      Matrix.companion n (Polynomial.X ^ n - 1) +
        (-1 : R) • eOne n (n - r - 2) (n - 1) - (-1 : R) • eOne n 1 (n - r - 2) := by
    rw [matT'_one_eq hr, neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_eq_add_neg]
  rw [heq, charpoly_companion_perturb_one (R := R) hr (-1)]
  simp only [map_neg, map_one]; ring

/-- Factored characteristic polynomial of `matT' n 1 r` over any commutative ring for
`r + 3 < n`. -/
theorem charpoly_matT'_one {n r : ℕ} (hr : r + 3 < n) :
    (matT' (R := R) n 1 r).charpoly =
      (Polynomial.X ^ (r + 2) + 1) * (Polynomial.X ^ (n - r - 2) - 1) := by
  rw [charpoly_matT'_one_expanded hr, X_pow_split (by omega : r + 2 + (n - r - 2) = n)]; ring

end CaseOneSweep

section CaseTwoBlocks

variable {R : Type*} [CommRing R]

private lemma charpoly_of_block_upper {m k n : ℕ} (hmk : m + k = n)
    {B : Matrix (Fin n) (Fin n) R} {A₁₁ : Matrix (Fin m) (Fin m) R}
    {A₂₂ : Matrix (Fin k) (Fin k) R}
    (h₂₁ : ∀ (i : Fin k) (j : Fin m), B ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ = 0)
    (h₁₁ : ∀ i j : Fin m, B ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = A₁₁ i j)
    (h₂₂ : ∀ i j : Fin k, B ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ = A₂₂ i j) :
    B.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  let e : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hmk)
  let C : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R := B.reindex e.symm e.symm
  have hC₂₁ : C.toBlocks₂₁ = 0 := Matrix.ext h₂₁
  have hC₁₁ : C.toBlocks₁₁ = A₁₁ := Matrix.ext h₁₁
  have hC₂₂ : C.toBlocks₂₂ = A₂₂ := Matrix.ext h₂₂
  rw [← Matrix.charpoly_reindex e.symm B]
  change C.charpoly = A₁₁.charpoly * A₂₂.charpoly
  rw [← Matrix.fromBlocks_toBlocks C, hC₂₁, hC₁₁, hC₂₂, Matrix.charpoly_fromBlocks_zero₂₁]

private lemma entry_eq_mulVec_single {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    B i j = (B *ᵥ Pi.single j 1) i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro t _ htj; rw [Pi.single_eq_of_ne htj, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma isSimilar_swap_signDiag {n : ℕ} (a b : Fin n) (q : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.IsSimilar M (signDiag q q * elemSwap a b * M * (elemSwap a b * signDiag q q)) := by
  refine ⟨⟨signDiag q q * elemSwap a b, elemSwap a b * signDiag q q, ?_, ?_⟩, rfl⟩
  · rw [mul_assoc, ← mul_assoc (elemSwap a b), elemSwap_mul_self, one_mul, signDiag_mul_self]
  · rw [mul_assoc, ← mul_assoc (signDiag q q), signDiag_mul_self, one_mul, elemSwap_mul_self]

private lemma swap_signDiag_ne {n : ℕ} {a b j : Fin n} (hja : j.1 ≠ a.1) (hjb : j.1 ≠ b.1) :
    (elemSwap (R := R) a b * signDiag (b.1 + 1) (b.1 + 1)) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  rw [← Matrix.mulVec_mulVec, signDiag_mulVec_single, ite_eq_right (by omega),
    elemSwap_mulVec_single,
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hja) (Fin.ne_of_val_ne hjb)]

private lemma swap_signDiag_eq_a {n : ℕ} {a b j : Fin n} (hab : a ≠ b) (hja : j.1 = a.1) :
    (elemSwap (R := R) a b * signDiag (b.1 + 1) (b.1 + 1)) *ᵥ Pi.single j 1 = Pi.single b 1 := by
  have : j = a := Fin.ext hja; subst this
  rw [← Matrix.mulVec_mulVec, signDiag_mulVec_single,
    ite_eq_right (fun h ↦ hab (Fin.ext (by omega))), elemSwap_mulVec_single, Equiv.swap_apply_left]

private lemma swap_signDiag_eq_b {n : ℕ} {a b j : Fin n} (hjb : j.1 = b.1) :
    (elemSwap (R := R) a b * signDiag (b.1 + 1) (b.1 + 1)) *ᵥ Pi.single j 1 = -Pi.single a 1 := by
  have : j = b := Fin.ext hjb; subst this
  rw [← Matrix.mulVec_mulVec, signDiag_mulVec_single, ite_eq_left (by omega), Matrix.mulVec_neg,
    elemSwap_mulVec_single, Equiv.swap_apply_right]

private lemma signDiag_swap_ne {n : ℕ} {a b j : Fin n} (hja : j.1 ≠ a.1) (hjb : j.1 ≠ b.1) :
    (signDiag (b.1 + 1) (b.1 + 1) * elemSwap (R := R) a b) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  rw [← Matrix.mulVec_mulVec, elemSwap_mulVec_single,
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hja) (Fin.ne_of_val_ne hjb),
    signDiag_mulVec_single, ite_eq_right (by omega)]

private lemma signDiag_swap_eq_a {n : ℕ} {a b j : Fin n} (hja : j.1 = a.1) :
    (signDiag (b.1 + 1) (b.1 + 1) * elemSwap (R := R) a b) *ᵥ Pi.single j 1 = -Pi.single b 1 := by
  have : j = a := Fin.ext hja; subst this
  rw [← Matrix.mulVec_mulVec, elemSwap_mulVec_single, Equiv.swap_apply_left,
    signDiag_mulVec_single, ite_eq_left (by omega)]

private lemma signDiag_swap_eq_b {n : ℕ} {a b j : Fin n} (hab : a ≠ b) (hjb : j.1 = b.1) :
    (signDiag (b.1 + 1) (b.1 + 1) * elemSwap (R := R) a b) *ᵥ Pi.single j 1 = Pi.single a 1 := by
  have : j = b := Fin.ext hjb; subst this
  rw [← Matrix.mulVec_mulVec, elemSwap_mulVec_single, Equiv.swap_apply_right,
    signDiag_mulVec_single, ite_eq_right (fun h ↦ hab (Fin.ext (by omega)))]

private lemma single_apply_eq_shift {m n : ℕ} (a b : Fin m) (x y : Fin n)
    (hiff : x.1 = y.1 ↔ a.1 = b.1 + 1) (hb : b.1 + 1 < m) :
    (Pi.single y (1 : R) : Fin n → R) x =
      if a.1 = b.1 + 1 ∧ b.1 + 1 < m - 0 then 1 else 0 := by
  rw [Pi.single_apply]
  by_cases h : a.1 = b.1 + 1
  · rw [ite_eq_left (Fin.ext (hiff.mpr h)), ite_eq_left ⟨h, by omega⟩]
  · rw [ite_eq_right (fun heq ↦ h (hiff.mp (congrArg Fin.val heq))), ite_eq_right (fun hh ↦ h hh.1)]

private lemma single_apply_eq_corner {m n : ℕ} (a b : Fin m) (x y : Fin n)
    (hiff : x.1 = y.1 ↔ a.1 = 0) (hb : b.1 + 1 = m) :
    (Pi.single y (1 : R) : Fin n → R) x = if a.1 + 1 = 1 ∧ b.1 + 1 = m then 1 else 0 := by
  rw [Pi.single_apply]
  by_cases h : a.1 = 0
  · rw [ite_eq_left (Fin.ext (hiff.mpr h)), ite_eq_left ⟨by omega, hb⟩]
  · rw [ite_eq_right (fun heq ↦ h (hiff.mp (congrArg Fin.val heq))),
      ite_eq_right (fun hh ↦ h (by omega))]

/-- Factored characteristic polynomial of `matT n 2 r` over any commutative ring for `r + 5 < n`. -/
theorem charpoly_matT_two {n r : ℕ} (hr : r + 5 < n) :
    (matT (R := R) n 2 r).charpoly =
      (Polynomial.X ^ (n - r - 3) + 1) * (Polynomial.X ^ (r + 3) - 1) := by
  set m := n - r - 3 with hm_eq
  set k := r + 3 with hk_eq
  have hmk : m + k = n := by omega
  set a : Fin n := ⟨n - 1, by omega⟩
  set b : Fin n := ⟨m - 1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  set P : Matrix (Fin n) (Fin n) R := elemSwap a b * signDiag (b.1 + 1) (b.1 + 1)
  set PInv : Matrix (Fin n) (Fin n) R := signDiag (b.1 + 1) (b.1 + 1) * elemSwap a b
  set B : Matrix (Fin n) (Fin n) R := PInv * matT n 2 r * P
  have hsim : Matrix.IsSimilar (matT (R := R) n 2 r) B := isSimilar_swap_signDiag a b (b.1 + 1) _
  have hBcol1 : ∀ j : Fin n, j.1 < m →
      B *ᵥ Pi.single j 1 =
        if h : j.1 + 1 < m then Pi.single ⟨j.1 + 1, by omega⟩ 1
        else -Pi.single ⟨0, by omega⟩ 1 := fun j hjm ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    by_cases hj1 : j.1 + 1 ≤ m - 2
    · rw [dite_eq_left (by omega), swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
        matT_mulVec_single_of_le_first (by omega) (by omega) (by omega) (by omega),
        signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega)]
    · by_cases hj2 : j.1 + 1 = m - 1
      · rw [dite_eq_left (by omega), swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
          matT_mulVec_single_of_mem_first (by omega) (by omega) (by omega) (by omega) (by omega),
          Matrix.mulVec_neg, signDiag_swap_eq_a (by dsimp [a]; omega), neg_neg]
        exact congrArg (Pi.single · 1) (Fin.ext (by dsimp [b]; omega))
      · rw [dite_eq_right (by omega), swap_signDiag_eq_b (by dsimp [b]; omega), Matrix.mulVec_neg,
          matT_mulVec_single_last (by omega) (by omega) (by omega) (by dsimp [a]; omega),
          Matrix.mulVec_neg, signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega)]
  rw [hsim.charpoly_eq,
    charpoly_of_block_upper hmk (A₁₁ := Matrix.companion m (Polynomial.X ^ m + 1))
      (A₂₂ := Matrix.companion k (Polynomial.X ^ k - 1)),
    charpoly_companion_X_pow_add_one (by omega), charpoly_companion_X_pow_sub_one (by omega)]
  · intro i j
    rw [entry_eq_mulVec_single B, hBcol1 ⟨j.1, by omega⟩ j.2]
    by_cases hj : j.1 + 1 < m
    · rw [dite_eq_left hj, Pi.single_apply, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]
    · rw [dite_eq_right hj, Pi.neg_apply, Pi.single_apply,
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), neg_zero]
  · intro i j
    rw [entry_eq_mulVec_single B, hBcol1 ⟨j.1, by omega⟩ j.2,
      companion_X_pow_add_one (by omega), Matrix.sub_apply, singleJordanAndZeros_apply, eOne_apply]
    by_cases hj : j.1 + 1 < m
    · rw [dite_eq_left hj, ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = m ↦ by omega), sub_zero]
      exact single_apply_eq_shift i j _ _ Iff.rfl hj
    · rw [dite_eq_right hj, Pi.neg_apply,
        ite_eq_right (fun h : i.1 = j.1 + 1 ∧ j.1 + 1 < m - 0 ↦ by omega), zero_sub]
      exact congrArg Neg.neg (single_apply_eq_corner i j _ _ Iff.rfl (by omega))
  · intro i j
    rw [entry_eq_mulVec_single B, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      companion_X_pow_sub_one (by omega), Matrix.add_apply, singleJordanAndZeros_apply, eOne_apply]
    by_cases hj1 : m + j.1 + 1 ≤ n - 3
    · rw [swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
        matT_mulVec_single_of_mem_gap (by omega) (by omega) (by omega)
          (by dsimp; omega) (by dsimp; omega),
        signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
        ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = k ↦ by omega), add_zero]
      exact single_apply_eq_shift i j _ _ (by dsimp; omega) (by omega)
    · by_cases hj2 : m + j.1 + 1 = n - 2
      · rw [swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
          matT_mulVec_single_of_mem_second (by omega) (by omega) (by omega)
            (by dsimp; omega) (by dsimp; omega),
          Matrix.mulVec_add, signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
          signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega), Pi.add_apply,
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega) :
            (⟨m + i.1, by omega⟩ : Fin n) ≠ ⟨(⟨m + j.1, by omega⟩ : Fin n).1 - 2 - r, by omega⟩),
          add_zero, ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = k ↦ by omega), add_zero]
        exact single_apply_eq_shift i j _ _ (by dsimp; omega) (by omega)
      · by_cases hj3 : m + j.1 + 1 = n - 1
        · rw [swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
            matT_mulVec_single_of_mem_second (by omega) (by omega) (by omega)
              (by dsimp; omega) (by dsimp; omega),
            Matrix.mulVec_add, signDiag_swap_eq_a (by dsimp [a]; omega),
            signDiag_swap_eq_b hab (by dsimp [b]; omega), Pi.add_apply, Pi.neg_apply,
            Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp [b]; omega) :
              (⟨m + i.1, by omega⟩ : Fin n) ≠ b),
            neg_zero, zero_add,
            ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = k ↦ by omega), add_zero]
          exact single_apply_eq_shift i j _ _ (by dsimp [a]; omega) (by omega)
        · rw [swap_signDiag_eq_a hab (by dsimp [a]; omega),
            matT_mulVec_single_mid (by omega) (by omega) (by omega) (by dsimp [b]; omega),
            Matrix.mulVec_sub, signDiag_swap_ne (by dsimp [a, b]; omega) (by dsimp [b]; omega),
            signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega), Pi.sub_apply,
            Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega) :
              (⟨m + i.1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
            sub_zero, ite_eq_right (fun h : i.1 = j.1 + 1 ∧ j.1 + 1 < k - 0 ↦ by omega), zero_add]
          exact single_apply_eq_corner i j _ _ (by dsimp [b]; omega) (by omega)

/-- Expanded characteristic polynomial of `matT n 2 r` over any commutative ring for `r + 5 < n`. -/
theorem charpoly_matT_two_expanded {n r : ℕ} (hr : r + 5 < n) :
    (matT (R := R) n 2 r).charpoly =
      Polynomial.X ^ n + Polynomial.X ^ (r + 3) - Polynomial.X ^ (n - r - 3) - 1 := by
  have hpow : (Polynomial.X : R[X]) ^ n =
      Polynomial.X ^ (n - r - 3) * Polynomial.X ^ (r + 3) := by
    rw [← pow_add, show n - r - 3 + (r + 3) = n by omega]
  rw [charpoly_matT_two hr, hpow]; ring

/-- Factored characteristic polynomial of `matT' n 2 r` over any commutative ring for
`r + 5 < n`. -/
theorem charpoly_matT'_two {n r : ℕ} (hr : r + 5 < n) :
    (matT' (R := R) n 2 r).charpoly =
      (Polynomial.X ^ (n - r - 3) - 1) * (Polynomial.X ^ (r + 3) + 1) := by
  set m := n - r - 3 with hm_eq
  set k := r + 3 with hk_eq
  have hmk : m + k = n := by omega
  set a : Fin n := ⟨m - 1, by omega⟩
  set b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
  set P : Matrix (Fin n) (Fin n) R := elemSwap a b * signDiag (b.1 + 1) (b.1 + 1)
  set PInv : Matrix (Fin n) (Fin n) R := signDiag (b.1 + 1) (b.1 + 1) * elemSwap a b
  set B : Matrix (Fin n) (Fin n) R := PInv * matT' n 2 r * P
  have hsim : Matrix.IsSimilar (matT' (R := R) n 2 r) B := isSimilar_swap_signDiag a b (b.1 + 1) _
  have hBcol1 : ∀ j : Fin n, j.1 < m →
      B *ᵥ Pi.single j 1 =
        if h : j.1 + 1 < m then Pi.single ⟨j.1 + 1, by omega⟩ 1
        else Pi.single ⟨0, by omega⟩ 1 := fun j hjm ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    by_cases hj1 : j.1 + 1 ≤ m - 2
    · rw [dite_eq_left (by omega), swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
        matT'_mulVec_single_of_le_first (by omega) (by omega) (by omega) (by omega),
        signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega)]
    · by_cases hj2 : j.1 + 1 = m - 1
      · rw [dite_eq_left (by omega), swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
          matT'_mulVec_single_of_mem_first (by omega) (by omega) (by omega) (by omega) (by omega),
          signDiag_swap_eq_b hab (by dsimp [b]; omega)]
        exact congrArg (Pi.single · 1) (Fin.ext (by dsimp [a]; omega))
      · rw [dite_eq_right (by omega), swap_signDiag_eq_a hab (by dsimp [a]; omega),
          matT'_mulVec_single_last (by omega) (by omega) (by omega) (by dsimp [b]; omega),
          signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega)]
  rw [hsim.charpoly_eq,
    charpoly_of_block_upper hmk (A₁₁ := Matrix.companion m (Polynomial.X ^ m - 1))
      (A₂₂ := Matrix.companion k (Polynomial.X ^ k + 1)),
    charpoly_companion_X_pow_sub_one (by omega), charpoly_companion_X_pow_add_one (by omega)]
  · intro i j
    rw [entry_eq_mulVec_single B, hBcol1 ⟨j.1, by omega⟩ j.2]
    by_cases hj : j.1 + 1 < m
    · rw [dite_eq_left hj, Pi.single_apply, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]
    · rw [dite_eq_right hj, Pi.single_apply, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]
  · intro i j
    rw [entry_eq_mulVec_single B, hBcol1 ⟨j.1, by omega⟩ j.2,
      companion_X_pow_sub_one (by omega), Matrix.add_apply, singleJordanAndZeros_apply, eOne_apply]
    by_cases hj : j.1 + 1 < m
    · rw [dite_eq_left hj, ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = m ↦ by omega), add_zero]
      exact single_apply_eq_shift i j _ _ Iff.rfl hj
    · rw [dite_eq_right hj, ite_eq_right (fun h : i.1 = j.1 + 1 ∧ j.1 + 1 < m - 0 ↦ by omega),
        zero_add]
      exact single_apply_eq_corner i j _ _ Iff.rfl (by omega)
  · intro i j
    rw [entry_eq_mulVec_single B, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      companion_X_pow_add_one (by omega), Matrix.sub_apply, singleJordanAndZeros_apply, eOne_apply]
    by_cases hj1 : m + j.1 + 1 ≤ n - 3
    · rw [swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
        matT'_mulVec_single_of_mem_gap (by omega) (by omega) (by omega)
          (by dsimp; omega) (by dsimp; omega),
        signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
        ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = k ↦ by omega), sub_zero]
      exact single_apply_eq_shift i j _ _ (by dsimp; omega) (by omega)
    · by_cases hj2 : m + j.1 + 1 = n - 2
      · rw [swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
          matT'_mulVec_single_of_mem_second (by omega) (by omega) (by omega)
            (by dsimp; omega) (by dsimp; omega),
          Matrix.mulVec_sub, signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
          signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega), Pi.sub_apply,
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega) :
            (⟨m + i.1, by omega⟩ : Fin n) ≠ ⟨(⟨m + j.1, by omega⟩ : Fin n).1 - 2 - r, by omega⟩),
          sub_zero, ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = k ↦ by omega), sub_zero]
        exact single_apply_eq_shift i j _ _ (by dsimp; omega) (by omega)
      · by_cases hj3 : m + j.1 + 1 = n - 1
        · rw [swap_signDiag_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
            matT'_mulVec_single_of_mem_second (by omega) (by omega) (by omega)
              (by dsimp; omega) (by dsimp; omega),
            Matrix.mulVec_sub, signDiag_swap_eq_b hab (by dsimp [b]; omega),
            signDiag_swap_eq_a (by dsimp [a]; omega), sub_neg_eq_add, Pi.add_apply,
            Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp [a]; omega) :
              (⟨m + i.1, by omega⟩ : Fin n) ≠ a),
            zero_add, ite_eq_right (fun h : i.1 + 1 = 1 ∧ j.1 + 1 = k ↦ by omega), sub_zero]
          exact single_apply_eq_shift i j _ _ (by dsimp [b]; omega) (by omega)
        · rw [swap_signDiag_eq_b (by dsimp [b]; omega), Matrix.mulVec_neg,
            matT'_mulVec_single_mid (by omega) (by omega) (by omega) (by dsimp [a]; omega),
            Matrix.mulVec_neg, Matrix.mulVec_add,
            signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [a, b]; omega),
            signDiag_swap_ne (by dsimp [a]; omega) (by dsimp [b]; omega),
            Pi.neg_apply, Pi.add_apply,
            Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega) :
              (⟨m + i.1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
            add_zero, ite_eq_right (fun h : i.1 = j.1 + 1 ∧ j.1 + 1 < k - 0 ↦ by omega), zero_sub]
          exact congrArg Neg.neg (single_apply_eq_corner i j _ _ (by dsimp [a]; omega) (by omega))

/-- Expanded characteristic polynomial of `matT' n 2 r` over any commutative ring for
`r + 5 < n`. -/
theorem charpoly_matT'_two_expanded {n r : ℕ} (hr : r + 5 < n) :
    (matT' (R := R) n 2 r).charpoly =
      Polynomial.X ^ n - Polynomial.X ^ (r + 3) + Polynomial.X ^ (n - r - 3) - 1 := by
  have hpow : (Polynomial.X : R[X]) ^ n =
      Polynomial.X ^ (n - r - 3) * Polynomial.X ^ (r + 3) := by
    rw [← pow_add, show n - r - 3 + (r + 3) = n by omega]
  rw [charpoly_matT'_two hr, hpow]; ring

end CaseTwoBlocks

section GeneralCharpoly

/-- Inductive similarity reduction of `matT n (3 * α + s₀) r` and `matT' n (3 * α + s₀) r` to
base index `s₀` with shifted parameter `r + 3 * α`, alternating parity with `α`. -/
theorem isSimilar_matT_reduce {R : Type*} [Ring R] (α s₀ r : ℕ) {n : ℕ}
    (hns : 2 * (3 * α + s₀ + 1) ≤ n) (hnr : 1 + 2 * (3 * α + s₀) + r < n) :
    (Even α →
      Matrix.IsSimilar (matT (R := R) n (3 * α + s₀) r) (matT n s₀ (r + 3 * α)) ∧
      Matrix.IsSimilar (matT' (R := R) n (3 * α + s₀) r) (matT' n s₀ (r + 3 * α))) ∧
    (Odd α →
      Matrix.IsSimilar (matT (R := R) n (3 * α + s₀) r) (matT' n s₀ (r + 3 * α)) ∧
      Matrix.IsSimilar (matT' (R := R) n (3 * α + s₀) r) (matT n s₀ (r + 3 * α))) := by
  induction α generalizing r with
  | zero =>
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun h ↦ absurd h Nat.not_odd_zero⟩
    · simpa using Matrix.IsSimilar.refl (matT (R := R) n s₀ r)
    · simpa using Matrix.IsSimilar.refl (matT' (R := R) n s₀ r)
  | succ α ih =>
    have hstepT : Matrix.IsSimilar (matT (R := R) n (3 * (α + 1) + s₀) r)
        (matT' n (3 * α + s₀) (r + 3)) := by
      have h := isSimilar_matT_matT'_sub_three (R := R) (n := n) (s := 3 * (α + 1) + s₀) (r := r)
        (by omega) hns hnr
      simpa [show 3 * (α + 1) + s₀ - 3 = 3 * α + s₀ by omega] using h
    have hstepT' : Matrix.IsSimilar (matT' (R := R) n (3 * (α + 1) + s₀) r)
        (matT n (3 * α + s₀) (r + 3)) := by
      have h := isSimilar_matT'_matT_sub_three (R := R) (n := n) (s := 3 * (α + 1) + s₀) (r := r)
        (by omega) hns hnr
      simpa [show 3 * (α + 1) + s₀ - 3 = 3 * α + s₀ by omega] using h
    have hih := ih (r + 3) (by omega) (by omega)
    rw [show r + 3 + 3 * α = r + 3 * (α + 1) by omega] at hih
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hoddα : Odd α := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      exact ⟨hstepT.trans (hih.2 hoddα).2, hstepT'.trans (hih.2 hoddα).1⟩
    · have hevα : Even α := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      exact ⟨hstepT.trans (hih.1 hevα).2, hstepT'.trans (hih.1 hevα).1⟩

variable {R : Type*} [CommRing R]

/-- Characteristic polynomial of `matT n (3 * α) r` over any commutative ring. -/
theorem charpoly_matT_three_mul {n α r : ℕ} (hns : 2 * (3 * α + 1) ≤ n)
    (hnr : 1 + 2 * (3 * α) + r < n) :
    (matT (R := R) n (3 * α) r).charpoly = Polynomial.X ^ n - 1 := by
  have hred := isSimilar_matT_reduce (R := R) α 0 r (by simpa using hns) (by simpa using hnr)
  simp only [add_zero] at hred
  rcases Nat.even_or_odd α with hev | hodd
  · rw [(hred.1 hev).1.charpoly_eq, charpoly_matT_zero (by omega)]
  · rw [(hred.2 hodd).1.charpoly_eq, charpoly_matT'_zero (by omega)]

/-- Characteristic polynomial of `matT' n (3 * α) r` over any commutative ring. -/
theorem charpoly_matT'_three_mul {n α r : ℕ} (hns : 2 * (3 * α + 1) ≤ n)
    (hnr : 1 + 2 * (3 * α) + r < n) :
    (matT' (R := R) n (3 * α) r).charpoly = Polynomial.X ^ n - 1 := by
  have hred := isSimilar_matT_reduce (R := R) α 0 r (by simpa using hns) (by simpa using hnr)
  simp only [add_zero] at hred
  rcases Nat.even_or_odd α with hev | hodd
  · rw [(hred.1 hev).2.charpoly_eq, charpoly_matT'_zero (by omega)]
  · rw [(hred.2 hodd).2.charpoly_eq, charpoly_matT_zero (by omega)]

/-- Characteristic polynomial of `matT n (3 * α + 1) r` for even `α`. -/
theorem charpoly_matT_three_mul_add_one_even {n α r : ℕ} (hα : Even α)
    (hns : 2 * (3 * α + 2) ≤ n) (hnr : 1 + 2 * (3 * α + 1) + r < n) :
    (matT (R := R) n (3 * α + 1) r).charpoly =
      (Polynomial.X ^ (r + 3 * α + 2) - 1) * (Polynomial.X ^ (n - r - 3 * α - 2) + 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 1 r (by omega) hnr
  rw [(hred.1 hα).1.charpoly_eq, charpoly_matT_one (by omega),
    show n - (r + 3 * α) - 2 = n - r - 3 * α - 2 by omega]

/-- Characteristic polynomial of `matT' n (3 * α + 1) r` for even `α`. -/
theorem charpoly_matT'_three_mul_add_one_even {n α r : ℕ} (hα : Even α)
    (hns : 2 * (3 * α + 2) ≤ n) (hnr : 1 + 2 * (3 * α + 1) + r < n) :
    (matT' (R := R) n (3 * α + 1) r).charpoly =
      (Polynomial.X ^ (r + 3 * α + 2) + 1) * (Polynomial.X ^ (n - r - 3 * α - 2) - 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 1 r (by omega) hnr
  rw [(hred.1 hα).2.charpoly_eq, charpoly_matT'_one (by omega),
    show n - (r + 3 * α) - 2 = n - r - 3 * α - 2 by omega]

/-- Characteristic polynomial of `matT n (3 * α + 1) r` for odd `α`. -/
theorem charpoly_matT_three_mul_add_one_odd {n α r : ℕ} (hα : Odd α)
    (hns : 2 * (3 * α + 2) ≤ n) (hnr : 1 + 2 * (3 * α + 1) + r < n) :
    (matT (R := R) n (3 * α + 1) r).charpoly =
      (Polynomial.X ^ (r + 3 * α + 2) + 1) * (Polynomial.X ^ (n - r - 3 * α - 2) - 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 1 r (by omega) hnr
  rw [(hred.2 hα).1.charpoly_eq, charpoly_matT'_one (by omega),
    show n - (r + 3 * α) - 2 = n - r - 3 * α - 2 by omega]

/-- Characteristic polynomial of `matT' n (3 * α + 1) r` for odd `α`. -/
theorem charpoly_matT'_three_mul_add_one_odd {n α r : ℕ} (hα : Odd α)
    (hns : 2 * (3 * α + 2) ≤ n) (hnr : 1 + 2 * (3 * α + 1) + r < n) :
    (matT' (R := R) n (3 * α + 1) r).charpoly =
      (Polynomial.X ^ (r + 3 * α + 2) - 1) * (Polynomial.X ^ (n - r - 3 * α - 2) + 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 1 r (by omega) hnr
  rw [(hred.2 hα).2.charpoly_eq, charpoly_matT_one (by omega),
    show n - (r + 3 * α) - 2 = n - r - 3 * α - 2 by omega]

/-- Characteristic polynomial of `matT n (3 * α + 2) r` for even `α`. -/
theorem charpoly_matT_three_mul_add_two_even {n α r : ℕ} (hα : Even α)
    (hns : 2 * (3 * α + 3) ≤ n) (hnr : 1 + 2 * (3 * α + 2) + r < n) :
    (matT (R := R) n (3 * α + 2) r).charpoly =
      (Polynomial.X ^ (n - r - 3 * α - 3) + 1) * (Polynomial.X ^ (r + 3 * α + 3) - 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 2 r (by omega) hnr
  rw [(hred.1 hα).1.charpoly_eq, charpoly_matT_two (by omega),
    show n - (r + 3 * α) - 3 = n - r - 3 * α - 3 by omega]

/-- Characteristic polynomial of `matT' n (3 * α + 2) r` for even `α`. -/
theorem charpoly_matT'_three_mul_add_two_even {n α r : ℕ} (hα : Even α)
    (hns : 2 * (3 * α + 3) ≤ n) (hnr : 1 + 2 * (3 * α + 2) + r < n) :
    (matT' (R := R) n (3 * α + 2) r).charpoly =
      (Polynomial.X ^ (n - r - 3 * α - 3) - 1) * (Polynomial.X ^ (r + 3 * α + 3) + 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 2 r (by omega) hnr
  rw [(hred.1 hα).2.charpoly_eq, charpoly_matT'_two (by omega),
    show n - (r + 3 * α) - 3 = n - r - 3 * α - 3 by omega]

/-- Characteristic polynomial of `matT n (3 * α + 2) r` for odd `α`. -/
theorem charpoly_matT_three_mul_add_two_odd {n α r : ℕ} (hα : Odd α)
    (hns : 2 * (3 * α + 3) ≤ n) (hnr : 1 + 2 * (3 * α + 2) + r < n) :
    (matT (R := R) n (3 * α + 2) r).charpoly =
      (Polynomial.X ^ (n - r - 3 * α - 3) - 1) * (Polynomial.X ^ (r + 3 * α + 3) + 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 2 r (by omega) hnr
  rw [(hred.2 hα).1.charpoly_eq, charpoly_matT'_two (by omega),
    show n - (r + 3 * α) - 3 = n - r - 3 * α - 3 by omega]

/-- Characteristic polynomial of `matT' n (3 * α + 2) r` for odd `α`. -/
theorem charpoly_matT'_three_mul_add_two_odd {n α r : ℕ} (hα : Odd α)
    (hns : 2 * (3 * α + 3) ≤ n) (hnr : 1 + 2 * (3 * α + 2) + r < n) :
    (matT' (R := R) n (3 * α + 2) r).charpoly =
      (Polynomial.X ^ (n - r - 3 * α - 3) + 1) * (Polynomial.X ^ (r + 3 * α + 3) - 1) := by
  have hred := isSimilar_matT_reduce (R := R) α 2 r (by omega) hnr
  rw [(hred.2 hα).2.charpoly_eq, charpoly_matT_two (by omega),
    show n - (r + 3 * α) - 3 = n - r - 3 * α - 3 by omega]

end GeneralCharpoly

end Papers.arxiv_2301_06106
