module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Plücker and Jacobi Determinantal Identities

This module formalizes Lemma 1 (`\eqref{plu}` and `\eqref{jco}`) of Wu and Li
(`arXiv:2301.02495v1`):

1. **General 2-row/2-column Jacobi determinantal identity (`jacobi_two_row_col_det`, Lemma 1(2))**:
   proved over any commutative ring `R` by conjugating arbitrary deletion pairs `i₁ < i₂` and
   `j₁ < j₂` to the boundary `(0, n + 1)` and applying `Matrix.det_interiorCore_mul_det`.
2. **Three-term Plücker relation (`plucker_three_term_det`, Lemma 1(1))**:
   `det [π | χ₁ | χ₂] * det [π | χ₃ | χ₄] - det [π | χ₁ | χ₃] * det [π | χ₂ | χ₄] +
    det [π | χ₁ | χ₄] * det [π | χ₂ | χ₃] = 0` over any commutative ring `R`, derived from
   `jacobi_two_row_col_det` applied to the `(m + 4) × (m + 4)` bordered matrix
   `[[I₂, 0, I₂], [χ₁, χ₂, π, χ₃, χ₄]]`.

## Main declarations

* `del2`, `del2_zero_one`, `jacobi_two_row_col_det`: Lemma 1(2) (`\eqref{jco}`).
* `pluckerMatrix`, `pluckerMatrix_det_skew`, `pluckerMatrix_det_add_right`,
  `pluckerMatrix_det_add_left`, `pluckerMatrix_det_sub_left`, `pluckerMatrix_det_sub_right`,
  `plucker_three_term_det`: Lemma 1(1) (`\eqref{plu}`).

## Source correspondence

* Section 3, Lemma 1(1)–(2), Eq. `\eqref{jco}`: `plucker_three_term_det`,
  `jacobi_two_row_col_det`.

## Formalization Notes

None.
-/

@[expose] public section

open Equiv Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. General 2-row/2-column Jacobi identity (Lemma 1(2), `\eqref{jco}`) -/

section JacobiAndPlucker

/-- Strictly increasing deletion map `Fin m → Fin (m + 2)` omitting `a < b`. -/
def del2 {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) : Fin m → Fin (m + 2) :=
  fun k ↦ a.succAbove ((b.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab))).succAbove k)

@[simp]
theorem del2_zero_one {m : ℕ} (k : Fin m) :
    del2 (0 : Fin (m + 2)) (1 : Fin (m + 2)) Nat.zero_lt_one k = k.succ.succ := by
  ext; simp [del2, Fin.succAbove]

theorem del2_apply {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) (k : Fin m) :
    del2 a b hab k =
      a.succAbove ((b.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab))).succAbove k) :=
  rfl

/-- Reversal permutation on `Fin m`. -/
private def finRevPerm (m : ℕ) : Perm (Fin m) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private theorem sign_finRevPerm_mul_self (m : ℕ) :
    Perm.sign (finRevPerm m) * Perm.sign (finRevPerm m) = 1 := by
  rw [← Perm.sign_mul]
  have h1 : finRevPerm m * finRevPerm m = 1 := by
    ext x
    simp [finRevPerm]
  rw [h1, Perm.sign_one]

/-- Permutation of `Fin (m + 1)` sending `k ↦ Fin.last m` and `k.succAbove r ↦ r.castSucc`. -/
private def moveToLast {m : ℕ} (k : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  (finRevPerm (m + 1)).trans ((Fin.cycleRange k.rev).trans (finRevPerm (m + 1)))

private theorem moveToLast_self {m : ℕ} (k : Fin (m + 1)) :
    moveToLast k k = Fin.last m := by
  simp [moveToLast, finRevPerm]

private theorem moveToLast_succAbove {m : ℕ} (k : Fin (m + 1)) (r : Fin m) :
    moveToLast k (k.succAbove r) = r.castSucc := by
  simp only [moveToLast, Equiv.trans_apply, finRevPerm, Equiv.coe_fn_mk]
  rw [Fin.rev_succAbove, Fin.cycleRange_succAbove, Fin.rev_succ, Fin.rev_rev]

private theorem sign_moveToLast {m : ℕ} (k : Fin (m + 1)) :
    Perm.sign (moveToLast k) = (-1 : ℤˣ) ^ (k.rev : ℕ) := by
  simp only [moveToLast, Perm.sign_trans, Fin.sign_cycleRange]
  rw [mul_right_comm, sign_finRevPerm_mul_self, one_mul]

/-- Permutation of `Fin (m + 2)` sending `i₁ ↦ 0`, `i₂ ↦ Fin.last (m + 1)`, and
`del2 i₁ i₂ hi k ↦ k.castSucc.succ`. -/
private def pushTwoToEnds {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hi : i₁ < i₂) : Perm (Fin (m + 2)) :=
  let i₂' : Fin (m + 1) := i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi))
  (Fin.cycleRange i₁).trans (moveToLast i₂'.succ)

private theorem pushTwoToEnds_fst {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hi : i₁ < i₂) :
    pushTwoToEnds i₁ i₂ hi i₁ = 0 := by
  dsimp only [pushTwoToEnds]
  rw [Equiv.trans_apply, Fin.cycleRange_self]
  have h0 : (0 : Fin (m + 2)) =
      (i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi))).succ.succAbove 0 := by
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.castSucc_lt_succ_iff.mpr (Fin.zero_le _)
  rw [h0, moveToLast_succAbove]
  rfl

private theorem pushTwoToEnds_snd {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hi : i₁ < i₂) :
    pushTwoToEnds i₁ i₂ hi i₂ = Fin.last (m + 1) := by
  dsimp only [pushTwoToEnds]
  let i₂' : Fin (m + 1) := i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi))
  have hi₂ : i₁.succAbove i₂' = i₂ := by
    rw [Fin.succAbove_of_le_castSucc]
    · exact Fin.succ_pred i₂ _
    · exact Fin.le_castSucc_iff.mpr (by simpa [i₂'] using hi)
  have hcyc : Fin.cycleRange i₁ i₂ = i₂'.succ := by
    rw [← hi₂, Fin.cycleRange_succAbove]
  rw [Equiv.trans_apply, hcyc, moveToLast_self]

private theorem pushTwoToEnds_del2 {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hi : i₁ < i₂) (k : Fin m) :
    pushTwoToEnds i₁ i₂ hi (del2 i₁ i₂ hi k) = k.castSucc.succ := by
  dsimp only [pushTwoToEnds, del2]
  rw [Equiv.trans_apply, Fin.cycleRange_succAbove]
  have hsucc :
      ((i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi))).succAbove k).succ =
        (i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi))).succ.succAbove
          k.succ := by
    ext
    dsimp only [Fin.succAbove]
    split_ifs with h1 h2 <;> simp_all [Fin.lt_def] <;> omega
  rw [hsucc, moveToLast_succAbove]
  ext
  rfl

private theorem sign_pushTwoToEnds {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hi : i₁ < i₂) :
    Perm.sign (pushTwoToEnds i₁ i₂ hi) = (-1 : ℤˣ) ^ (i₁ : ℕ) * (-1 : ℤˣ) ^ (i₂.rev : ℕ) := by
  dsimp only [pushTwoToEnds]
  rw [Perm.sign_trans, Fin.sign_cycleRange, sign_moveToLast, mul_comm]
  congr 2
  have h1 : (i₂ : ℕ) - 1 + 1 = (i₂ : ℕ) := Nat.sub_add_cancel (by
    have : (i₁ : ℕ) < (i₂ : ℕ) := hi; omega)
  simp only [Fin.val_rev, Fin.val_succ, Fin.val_pred, h1]

private theorem pushTwoToEnds_symm_castSucc {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hi : i₁ < i₂)
    (r : Fin (m + 1)) :
    (pushTwoToEnds i₁ i₂ hi).symm r.castSucc =
      i₂.succAbove ((Fin.cycleRange (i₁.castPred (Fin.ne_last_of_lt hi))).symm r) := by
  apply (pushTwoToEnds i₁ i₂ hi).injective
  rw [Equiv.apply_symm_apply]
  set i₁' : Fin (m + 1) := i₁.castPred (Fin.ne_last_of_lt hi)
  set s : Fin (m + 1) := (Fin.cycleRange i₁').symm r
  have hs : Fin.cycleRange i₁' s = r := Equiv.apply_symm_apply _ r
  rcases eq_or_ne s i₁' with h | hne
  · rw [h] at hs ⊢
    rw [Fin.cycleRange_self] at hs
    subst hs
    have hi₁ : i₂.succAbove i₁' = i₁ := by
      rw [Fin.succAbove_of_castSucc_lt]
      · exact Fin.castSucc_castPred i₁ _
      · rw [Fin.castSucc_lt_iff_succ_le]
        exact hi
    rw [hi₁, pushTwoToEnds_fst]
    rfl
  · obtain ⟨k, hk_eq⟩ := Fin.exists_succAbove_eq hne
    rw [← hk_eq] at hs ⊢
    rw [Fin.cycleRange_succAbove] at hs
    subst hs
    have hcomm : i₂.succAbove (i₁'.succAbove k) = del2 i₁ i₂ hi k := by
      ext
      dsimp only [del2, Fin.succAbove]
      rw [Fin.lt_def] at hi
      have hi1' : (i₁' : ℕ) = (i₁ : ℕ) := rfl
      have hi2' : ((i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi)) :
          Fin (m + 1)) : ℕ) = (i₂ : ℕ) - 1 := rfl
      split_ifs <;>
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hi1', hi2'] at * <;>
        omega
    rw [hcomm, pushTwoToEnds_del2]
    rfl

private theorem pushTwoToEnds_symm_succ {m : ℕ} (i₁ i₂ : Fin (m + 2)) (hi : i₁ < i₂)
    (r : Fin (m + 1)) :
    (pushTwoToEnds i₁ i₂ hi).symm r.succ =
      i₁.succAbove
        ((moveToLast (i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi)))).symm r) := by
  apply (pushTwoToEnds i₁ i₂ hi).injective
  rw [Equiv.apply_symm_apply]
  set i₂' : Fin (m + 1) := i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi))
  set s : Fin (m + 1) := (moveToLast i₂').symm r
  have hs : moveToLast i₂' s = r := Equiv.apply_symm_apply _ r
  rcases eq_or_ne s i₂' with h | hne
  · rw [h] at hs ⊢
    rw [moveToLast_self] at hs
    subst hs
    have hi₂ : i₁.succAbove i₂' = i₂ := by
      rw [Fin.succAbove_of_le_castSucc]
      · exact Fin.succ_pred i₂ _
      · exact Fin.le_castSucc_iff.mpr (by simpa [i₂'] using hi)
    rw [hi₂, pushTwoToEnds_snd]
    rfl
  · obtain ⟨k, hk_eq⟩ := Fin.exists_succAbove_eq hne
    rw [← hk_eq] at hs ⊢
    rw [moveToLast_succAbove] at hs
    subst hs
    exact (pushTwoToEnds_del2 i₁ i₂ hi k).symm

/-- **Lemma 1(2) (General 2-row/2-column Jacobi determinantal identity, `\eqref{jco}`)**:
for every `(n + 2) × (n + 2)` matrix `J` over a commutative ring `R` and indices
`i₁ < i₂`, `j₁ < j₂`,
`det J * det J[i₁, i₂; j₁, j₂] = det J[i₁; j₁] * det J[i₂; j₂] - det J[i₁; j₂] * det J[i₂; j₁]`. -/
theorem jacobi_two_row_col_det {R : Type*} [CommRing R] {n : ℕ}
    (J : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    {i₁ i₂ j₁ j₂ : Fin (n + 2)} (hi : i₁ < i₂) (hj : j₁ < j₂) :
    J.det * (J.submatrix (del2 i₁ i₂ hi) (del2 j₁ j₂ hj)).det =
      (J.submatrix i₁.succAbove j₁.succAbove).det *
          (J.submatrix i₂.succAbove j₂.succAbove).det -
        (J.submatrix i₁.succAbove j₂.succAbove).det *
          (J.submatrix i₂.succAbove j₁.succAbove).det := by
  let σ : Perm (Fin (n + 2)) := (pushTwoToEnds i₁ i₂ hi).symm
  let τ : Perm (Fin (n + 2)) := (pushTwoToEnds j₁ j₂ hj).symm
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) R := J.submatrix σ τ
  have hcond := Matrix.det_interiorCore_mul_det A
  have hcore : Matrix.interiorCore A = J.submatrix (del2 i₁ i₂ hi) (del2 j₁ j₂ hj) := by
    ext k l
    simp only [Matrix.interiorCore_apply, submatrix_apply, A, σ, τ]
    have hk : (pushTwoToEnds i₁ i₂ hi).symm k.castSucc.succ = del2 i₁ i₂ hi k := by
      apply (pushTwoToEnds i₁ i₂ hi).injective
      rw [Equiv.apply_symm_apply, pushTwoToEnds_del2]
    have hl : (pushTwoToEnds j₁ j₂ hj).symm l.castSucc.succ = del2 j₁ j₂ hj l := by
      apply (pushTwoToEnds j₁ j₂ hj).injective
      rw [Equiv.apply_symm_apply, pushTwoToEnds_del2]
    rw [hk, hl]
  have det_submatrix_perm : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) R) (p q : Perm (Fin k)),
      (M.submatrix p q).det = (Perm.sign p : R) * (Perm.sign q : R) * M.det := by
    intro k M p q
    have hsplit : M.submatrix p q = (M.submatrix id q).submatrix p id := by ext a b; rfl
    rw [hsplit, Matrix.det_permute, Matrix.det_permute', mul_assoc]
  have hdetA : A.det = (Perm.sign σ : R) * (Perm.sign τ : R) * J.det :=
    det_submatrix_perm J σ τ
  let σ_last : Perm (Fin (n + 1)) :=
    (Fin.cycleRange (i₁.castPred (Fin.ne_last_of_lt hi))).symm
  let τ_last : Perm (Fin (n + 1)) :=
    (Fin.cycleRange (j₁.castPred (Fin.ne_last_of_lt hj))).symm
  let σ_zero : Perm (Fin (n + 1)) :=
    (moveToLast (i₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i₁) hi)))).symm
  let τ_zero : Perm (Fin (n + 1)) :=
    (moveToLast (j₂.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j₁) hj)))).symm
  have hlast :
      (A.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det =
        (Perm.sign σ_last : R) * (Perm.sign τ_last : R) *
          (J.submatrix i₂.succAbove j₂.succAbove).det := by
    have hsub : A.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove =
        (J.submatrix i₂.succAbove j₂.succAbove).submatrix σ_last τ_last := by
      ext r s
      simp only [submatrix_apply, Fin.succAbove_last, A, σ, τ, σ_last, τ_last]
      rw [pushTwoToEnds_symm_castSucc, pushTwoToEnds_symm_castSucc]
    rw [hsub, det_submatrix_perm]
  have hzero :
      (A.submatrix (0 : Fin (n + 2)).succAbove (0 : Fin (n + 2)).succAbove).det =
        (Perm.sign σ_zero : R) * (Perm.sign τ_zero : R) *
          (J.submatrix i₁.succAbove j₁.succAbove).det := by
    have hsub : A.submatrix (0 : Fin (n + 2)).succAbove (0 : Fin (n + 2)).succAbove =
        (J.submatrix i₁.succAbove j₁.succAbove).submatrix σ_zero τ_zero := by
      ext r s
      simp only [submatrix_apply, Fin.zero_succAbove, A, σ, τ, σ_zero, τ_zero]
      rw [pushTwoToEnds_symm_succ, pushTwoToEnds_symm_succ]
    rw [hsub, det_submatrix_perm]
  have hlast_zero :
      (A.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove).det =
        (Perm.sign σ_last : R) * (Perm.sign τ_zero : R) *
          (J.submatrix i₂.succAbove j₁.succAbove).det := by
    have hsub : A.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove =
        (J.submatrix i₂.succAbove j₁.succAbove).submatrix σ_last τ_zero := by
      ext r s
      simp only [submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove, A, σ, τ, σ_last, τ_zero]
      rw [pushTwoToEnds_symm_castSucc, pushTwoToEnds_symm_succ]
    rw [hsub, det_submatrix_perm]
  have hzero_last :
      (A.submatrix (0 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove).det =
        (Perm.sign σ_zero : R) * (Perm.sign τ_last : R) *
          (J.submatrix i₁.succAbove j₂.succAbove).det := by
    have hsub : A.submatrix (0 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove =
        (J.submatrix i₁.succAbove j₂.succAbove).submatrix σ_zero τ_last := by
      ext r s
      simp only [submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last, A, σ, τ, σ_zero, τ_last]
      rw [pushTwoToEnds_symm_succ, pushTwoToEnds_symm_castSucc]
    rw [hsub, det_submatrix_perm]
  have hsign_σ : Perm.sign σ = Perm.sign σ_last * Perm.sign σ_zero := by
    dsimp only [σ, σ_last, σ_zero]
    rw [Perm.sign_symm, Perm.sign_symm, Perm.sign_symm, sign_pushTwoToEnds,
        Fin.sign_cycleRange, sign_moveToLast]
    simp
    congr 1
    rw [Fin.lt_def] at hi
    omega
  have hsign_τ : Perm.sign τ = Perm.sign τ_last * Perm.sign τ_zero := by
    dsimp only [τ, τ_last, τ_zero]
    rw [Perm.sign_symm, Perm.sign_symm, Perm.sign_symm, sign_pushTwoToEnds,
        Fin.sign_cycleRange, sign_moveToLast]
    simp
    congr 1
    rw [Fin.lt_def] at hj
    omega
  have hsign_sq (u : ℤˣ) : (u : R) * (u : R) = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  rw [hcore, hdetA, hlast, hzero, hlast_zero, hzero_last, hsign_σ, hsign_τ] at hcond
  push_cast at hcond
  have hmul := congrArg (fun x ↦ (Perm.sign σ_last : R) * (Perm.sign σ_zero : R) *
    (Perm.sign τ_last : R) * (Perm.sign τ_zero : R) * x) hcond
  calc
    J.det * (J.submatrix (del2 i₁ i₂ hi) (del2 j₁ j₂ hj)).det
        = ((Perm.sign σ_last : R) * (Perm.sign σ_last : R)) *
            ((Perm.sign σ_zero : R) * (Perm.sign σ_zero : R)) *
            ((Perm.sign τ_last : R) * (Perm.sign τ_last : R)) *
            ((Perm.sign τ_zero : R) * (Perm.sign τ_zero : R)) *
            (J.det * (J.submatrix (del2 i₁ i₂ hi) (del2 j₁ j₂ hj)).det) := by
          rw [hsign_sq, hsign_sq, hsign_sq, hsign_sq]; ring
    _ = (Perm.sign σ_last : R) * (Perm.sign σ_zero : R) *
          (Perm.sign τ_last : R) * (Perm.sign τ_zero : R) *
          ((J.submatrix (del2 i₁ i₂ hi) (del2 j₁ j₂ hj)).det *
            ((Perm.sign σ_last : R) * (Perm.sign σ_zero : R) *
              ((Perm.sign τ_last : R) * (Perm.sign τ_zero : R)) * J.det)) := by
          ring
    _ = (Perm.sign σ_last : R) * (Perm.sign σ_zero : R) *
          (Perm.sign τ_last : R) * (Perm.sign τ_zero : R) *
          ((Perm.sign σ_last : R) * (Perm.sign τ_last : R) *
              (J.submatrix i₂.succAbove j₂.succAbove).det *
            ((Perm.sign σ_zero : R) * (Perm.sign τ_zero : R) *
              (J.submatrix i₁.succAbove j₁.succAbove).det) -
           (Perm.sign σ_last : R) * (Perm.sign τ_zero : R) *
              (J.submatrix i₂.succAbove j₁.succAbove).det *
            ((Perm.sign σ_zero : R) * (Perm.sign τ_last : R) *
              (J.submatrix i₁.succAbove j₂.succAbove).det)) := hmul
    _ = ((Perm.sign σ_last : R) * (Perm.sign σ_last : R)) *
          ((Perm.sign σ_zero : R) * (Perm.sign σ_zero : R)) *
          ((Perm.sign τ_last : R) * (Perm.sign τ_last : R)) *
          ((Perm.sign τ_zero : R) * (Perm.sign τ_zero : R)) *
          ((J.submatrix i₁.succAbove j₁.succAbove).det *
              (J.submatrix i₂.succAbove j₂.succAbove).det -
            (J.submatrix i₁.succAbove j₂.succAbove).det *
              (J.submatrix i₂.succAbove j₁.succAbove).det) := by
          ring
    _ = (J.submatrix i₁.succAbove j₁.succAbove).det *
          (J.submatrix i₂.succAbove j₂.succAbove).det -
        (J.submatrix i₁.succAbove j₂.succAbove).det *
          (J.submatrix i₂.succAbove j₁.succAbove).det := by
          rw [hsign_sq, hsign_sq, hsign_sq, hsign_sq]; ring

/-! ### 2. Three-term Plücker relation (Lemma 1(1), `\eqref{plu}`) -/

/-- `(m + 2) × (m + 2)` matrix `[π | χ₁ | χ₂]` formed by bordering an `(m + 2) × m` matrix `π`
with two `(m + 2)`-component column vectors `χ₁, χ₂`. -/
def pluckerMatrix {R : Type*} {m : ℕ} (π : Matrix (Fin (m + 2)) (Fin m) R)
    (χ₁ χ₂ : Fin (m + 2) → R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  of fun i j ↦
    if h : (j : ℕ) < m then π i ⟨j, h⟩
    else if (j : ℕ) = m then χ₁ i
    else χ₂ i

@[simp]
theorem pluckerMatrix_apply {R : Type*} {m : ℕ} (π : Matrix (Fin (m + 2)) (Fin m) R)
    (χ₁ χ₂ : Fin (m + 2) → R) (i j : Fin (m + 2)) :
    pluckerMatrix π χ₁ χ₂ i j =
      if h : (j : ℕ) < m then π i ⟨j, h⟩
      else if (j : ℕ) = m then χ₁ i
      else χ₂ i :=
  rfl

theorem pluckerMatrix_det_skew {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ : Fin (m + 2) → R) :
    (pluckerMatrix π χ₁ χ₂).det = -(pluckerMatrix π χ₂ χ₁).det := by
  let s : Perm (Fin (m + 2)) := Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))
  have hsub : pluckerMatrix π χ₁ χ₂ = (pluckerMatrix π χ₂ χ₁).submatrix id s := by
    ext i j
    simp only [pluckerMatrix, submatrix_apply, id_eq, of_apply, s]
    by_cases h : (j : ℕ) < m
    · have hj1 : j ≠ (Fin.last m).castSucc := by intro h'; subst h'; simp at h
      have hj2 : j ≠ Fin.last (m + 1) := by intro h'; subst h'; simp at h
      rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      split_ifs
      rfl
    · by_cases h2 : (j : ℕ) = m
      · have hj1 : j = (Fin.last m).castSucc := by ext; simpa using h2
        rw [hj1, Equiv.swap_apply_left]
        simp
      · have hj2 : j = Fin.last (m + 1) := by ext; simp; omega
        rw [hj2, Equiv.swap_apply_right]
        simp
  rw [hsub, Matrix.det_permute', Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
  simp

theorem pluckerMatrix_det_add_right {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ : Fin (m + 2) → R) :
    (pluckerMatrix π χ₁ (χ₂ + χ₃)).det =
      (pluckerMatrix π χ₁ χ₂).det + (pluckerMatrix π χ₁ χ₃).det := by
  have hrow : (pluckerMatrix π χ₁ (χ₂ + χ₃))ᵀ =
      (pluckerMatrix π χ₁ χ₂)ᵀ.updateRow (Fin.last (m + 1)) (χ₂ + χ₃) := by
    ext j i
    simp only [transpose_apply, updateRow_apply, pluckerMatrix, of_apply, Pi.add_apply]
    by_cases hm : j = Fin.last (m + 1)
    · subst j
      simp [show ¬ (m + 1 < m) by omega]
    · have hne : (j : ℕ) ≠ m + 1 := fun h ↦ hm (Fin.ext (by simpa using h))
      have hjlt := j.isLt
      simp only [hm, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  have hrow2 : (pluckerMatrix π χ₁ χ₂)ᵀ.updateRow (Fin.last (m + 1)) χ₂ =
      (pluckerMatrix π χ₁ χ₂)ᵀ := by
    ext j i
    simp only [transpose_apply, updateRow_apply, pluckerMatrix, of_apply]
    by_cases hm : j = Fin.last (m + 1)
    · subst j
      simp [show ¬ (m + 1 < m) by omega]
    · simp [hm]
  have hrow3 : (pluckerMatrix π χ₁ χ₂)ᵀ.updateRow (Fin.last (m + 1)) χ₃ =
      (pluckerMatrix π χ₁ χ₃)ᵀ := by
    ext j i
    simp only [transpose_apply, updateRow_apply, pluckerMatrix, of_apply]
    by_cases hm : j = Fin.last (m + 1)
    · subst j
      simp [show ¬ (m + 1 < m) by omega]
    · have hne : (j : ℕ) ≠ m + 1 := fun h ↦ hm (Fin.ext (by simpa using h))
      have hjlt := j.isLt
      simp only [hm, ↓reduceIte]
      split_ifs <;> first | rfl | omega
  rw [← det_transpose, hrow, Matrix.det_updateRow_add, hrow2, hrow3, det_transpose, det_transpose]

theorem pluckerMatrix_det_add_left {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ : Fin (m + 2) → R) :
    (pluckerMatrix π (χ₁ + χ₂) χ₃).det =
      (pluckerMatrix π χ₁ χ₃).det + (pluckerMatrix π χ₂ χ₃).det := by
  rw [pluckerMatrix_det_skew, pluckerMatrix_det_add_right,
      pluckerMatrix_det_skew π χ₃ χ₁, pluckerMatrix_det_skew π χ₃ χ₂]
  ring

theorem pluckerMatrix_det_sub_left {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ : Fin (m + 2) → R) :
    (pluckerMatrix π (χ₁ - χ₂) χ₃).det =
      (pluckerMatrix π χ₁ χ₃).det - (pluckerMatrix π χ₂ χ₃).det := by
  have h := pluckerMatrix_det_add_left π (χ₁ - χ₂) χ₂ χ₃
  rw [sub_add_cancel] at h
  linear_combination -h

theorem pluckerMatrix_det_sub_right {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ : Fin (m + 2) → R) :
    (pluckerMatrix π χ₁ (χ₂ - χ₃)).det =
      (pluckerMatrix π χ₁ χ₂).det - (pluckerMatrix π χ₁ χ₃).det := by
  have h := pluckerMatrix_det_add_right π χ₁ (χ₂ - χ₃) χ₃
  rw [sub_add_cancel] at h
  linear_combination -h

/-- Natural-number indexed entry function for the `(m + 4) × (m + 4)` bordered matrix
`[[I₂, 0, I₂], [χ₁, χ₂, π, χ₃, χ₄]]`. -/
private def pluckerBorderedNat {R : Type*} [Zero R] [One R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) (i j : ℕ) : R :=
  if hi0 : i = 0 then
    if j = 0 ∨ j = m + 2 then 1 else 0
  else if hi1 : i = 1 then
    if j = 1 ∨ j = m + 3 then 1 else 0
  else if hi : i < m + 4 then
    let r : Fin (m + 2) := ⟨i - 2, by omega⟩
    if hj0 : j = 0 then χ₁ r
    else if hj1 : j = 1 then χ₂ r
    else if hj : j < m + 2 then π r ⟨j - 2, by omega⟩
    else if j = m + 2 then χ₃ r
    else if j = m + 3 then χ₄ r
    else 0
  else 0

private lemma pluckerBorderedNat_zero {R : Type*} [Zero R] [One R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) (j : ℕ) :
    pluckerBorderedNat π χ₁ χ₂ χ₃ χ₄ 0 j = if j = 0 ∨ j = m + 2 then 1 else 0 := rfl

private lemma pluckerBorderedNat_one {R : Type*} [Zero R] [One R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) (j : ℕ) :
    pluckerBorderedNat π χ₁ χ₂ χ₃ χ₄ 1 j = if j = 1 ∨ j = m + 3 then 1 else 0 := rfl

private lemma pluckerBorderedNat_add_two {R : Type*} [Zero R] [One R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R)
    (r : Fin (m + 2)) (j : ℕ) (hj_lt : j < m + 4) :
    pluckerBorderedNat π χ₁ χ₂ χ₃ χ₄ ((r : ℕ) + 2) j =
      if hj0 : j = 0 then χ₁ r
      else if hj1 : j = 1 then χ₂ r
      else if hj : j < m + 2 then π r ⟨j - 2, by omega⟩
      else if j = m + 2 then χ₃ r
      else χ₄ r := by
  dsimp only [pluckerBorderedNat]
  have hr_eq : (⟨(r : ℕ) + 2 - 2, by omega⟩ : Fin (m + 2)) = r := by ext; simp
  split_ifs <;> first | contradiction | omega | rw [hr_eq]

/-- Auxiliary `(m + 4) × (m + 4)` bordered matrix `[[I₂, 0, I₂], [χ₁, χ₂, π, χ₃, χ₄]]` used to
derive the 3-term Plücker relation from `jacobi_two_row_col_det`. -/
private def pluckerBordered {R : Type*} [Zero R] [One R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) :
    Matrix (Fin (m + 4)) (Fin (m + 4)) R :=
  of fun i j ↦ pluckerBorderedNat π χ₁ χ₂ χ₃ χ₄ (i : ℕ) (j : ℕ)

private lemma det_elim_one_pair {R : Type*} [CommRing R] {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (c : Fin (k + 1)) (hc : c ≠ 0)
    (hrow : ∀ j : Fin (k + 1), B 0 j = if j = 0 ∨ j = c then 1 else 0) :
    B.det = ((B.updateCol c (B.col c - B.col 0)).submatrix
      (0 : Fin (k + 1)).succAbove (0 : Fin (k + 1)).succAbove).det := by
  let B' := B.updateCol c (B.col c + (-1 : R) • B.col 0)
  have hB' : B'.det = B.det := Matrix.det_updateCol_add_smul_self B hc (-1)
  have hrow' : ∀ j : Fin (k + 1), B' 0 j = if j = 0 then 1 else 0 := by
    intro j
    simp only [B', updateCol_apply, col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hjc : j = c
    · subst j
      simp [hrow c, hrow 0, hc]
    · simp [hjc, hrow j]
  have hcol_eq : B.updateCol c (B.col c - B.col 0) = B' := by
    ext a b
    simp only [B', updateCol_apply, col_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hcol_eq, ← hB', Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp [hrow']
  · intro j _ hj0
    simp [hrow', hj0]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma det_single_one_row {R : Type*} [CommRing R] {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (c : Fin (k + 1))
    (hrow : ∀ j : Fin (k + 1), B 0 j = if j = c then 1 else 0) :
    B.det = (-1 : R) ^ (c : ℕ) *
      (B.submatrix (0 : Fin (k + 1)).succAbove c.succAbove).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single c]
  · simp [hrow]
  · intro j _ hjc
    simp [hrow, hjc]
  · intro h; exact absurd (Finset.mem_univ c) h

private lemma pluckerBordered_det {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) :
    (pluckerBordered π χ₁ χ₂ χ₃ χ₄).det =
      (pluckerMatrix π χ₁ χ₂).det - (pluckerMatrix π χ₁ χ₄).det +
        (pluckerMatrix π χ₂ χ₃).det + (pluckerMatrix π χ₃ χ₄).det := by
  let M := pluckerBordered π χ₁ χ₂ χ₃ χ₄
  let cm2 : Fin (m + 4) := ⟨m + 2, by omega⟩
  have hstep1 := det_elim_one_pair M cm2
    (by intro h; have hv := congrArg Fin.val h; simp [cm2] at hv)
    (fun j ↦ by
      simp only [M, pluckerBordered, of_apply, Fin.val_zero, pluckerBorderedNat_zero, cm2,
        Fin.ext_iff])
  let M1 := (M.updateCol cm2 (M.col cm2 - M.col 0)).submatrix
    (0 : Fin (m + 4)).succAbove (0 : Fin (m + 4)).succAbove
  let cm2' : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hstep2 := det_elim_one_pair M1 cm2'
    (by intro h; have hv := congrArg Fin.val h; simp [cm2'] at hv)
    (fun j ↦ by
      have hj := j.isLt
      simp only [M1, submatrix_apply, Fin.zero_succAbove, updateCol_apply, col_apply, Pi.sub_apply,
        M, pluckerBordered, of_apply, Fin.val_zero, Fin.val_succ, zero_add,
        pluckerBorderedNat_one, Fin.ext_iff, cm2, cm2']
      split_ifs <;> simp_all)
  have hbot : ((M1.updateCol cm2' (M1.col cm2' - M1.col 0)).submatrix
      (0 : Fin (m + 3)).succAbove (0 : Fin (m + 3)).succAbove) =
      pluckerMatrix π (χ₃ - χ₁) (χ₄ - χ₂) := by
    ext r s
    have hs := s.isLt
    simp only [M1, M, pluckerBordered, pluckerMatrix, submatrix_apply, Fin.zero_succAbove,
      updateCol_apply, col_apply, Pi.sub_apply, of_apply, Fin.val_succ, Fin.val_zero]
    by_cases hsm : (s : ℕ) < m
    · have h1 : s.succ ≠ cm2' := by
        intro h; have hv := congrArg Fin.val h; simp [cm2'] at hv; omega
      have h2 : s.succ.succ ≠ cm2 := by
        intro h; have hv := congrArg Fin.val h; simp [cm2] at hv; omega
      simp only [h1, h2, ↓reduceIte, hsm, ↓reduceDIte]
      rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
      simp [hsm]
    · by_cases hsm1 : (s : ℕ) = m
      · have h1 : s.succ ≠ cm2' := by
          intro h; have hv := congrArg Fin.val h; simp [cm2'] at hv; omega
        have h2 : s.succ.succ = cm2 := by ext; simp [cm2, hsm1]
        simp only [h1, h2, ↓reduceIte, hsm1]
        rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega),
            pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
        simp [cm2]
      · have h1 : (s : ℕ) = m + 1 := by omega
        have h2 : s.succ = cm2' := by ext; simp [cm2', h1]
        have h3 : cm2'.succ ≠ cm2 := by
          intro h; have hv := congrArg Fin.val h; simp [cm2, cm2'] at hv
        have h4 : (0 : Fin (m + 3)).succ ≠ cm2 := by
          intro h; have hv := congrArg Fin.val h; simp [cm2] at hv
        simp only [h1, h2, h3, h4, ↓reduceIte]
        rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega),
            pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
        simp [cm2']
  rw [hstep1, hstep2, hbot, pluckerMatrix_det_sub_left, pluckerMatrix_det_sub_right,
      pluckerMatrix_det_sub_right, pluckerMatrix_det_skew π χ₃ χ₂]
  ring

private lemma pluckerBordered_minor00 {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) :
    ((pluckerBordered π χ₁ χ₂ χ₃ χ₄).submatrix
      (0 : Fin (m + 4)).succAbove (0 : Fin (m + 4)).succAbove).det =
      (pluckerMatrix π χ₃ χ₄).det + (pluckerMatrix π χ₂ χ₃).det := by
  let M := pluckerBordered π χ₁ χ₂ χ₃ χ₄
  let B := M.submatrix (0 : Fin (m + 4)).succAbove (0 : Fin (m + 4)).succAbove
  let cm2' : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hstep := det_elim_one_pair B cm2'
    (by intro h; have hv := congrArg Fin.val h; simp [cm2'] at hv)
    (fun j ↦ by
      by_cases hj0 : j = 0
      · subst j; simp [B, M, pluckerBordered, pluckerBorderedNat, cm2']
      · by_cases hjc : j = cm2'
        · subst j; simp [B, M, pluckerBordered, pluckerBorderedNat, cm2']
        · have hj := j.isLt
          have hj0' : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hjc' : (j : ℕ) ≠ m + 2 := fun h ↦ hjc (Fin.ext h)
          simp [B, M, pluckerBordered, pluckerBorderedNat, hj0, hjc, hj0', hjc'])
  have hbot : ((B.updateCol cm2' (B.col cm2' - B.col 0)).submatrix
      (0 : Fin (m + 3)).succAbove (0 : Fin (m + 3)).succAbove) =
      pluckerMatrix π χ₃ (χ₄ - χ₂) := by
    ext r s
    have hs := s.isLt
    simp only [B, M, pluckerBordered, pluckerMatrix, submatrix_apply, Fin.zero_succAbove,
      updateCol_apply, col_apply, Pi.sub_apply, of_apply, Fin.val_succ, Fin.val_zero]
    by_cases hsm : (s : ℕ) < m
    · have h1 : s.succ ≠ cm2' := by
        intro h; have hv := congrArg Fin.val h; simp [cm2'] at hv; omega
      simp only [h1, ↓reduceIte, hsm, ↓reduceDIte]
      rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
      simp [hsm]
    · by_cases hsm1 : (s : ℕ) = m
      · have h1 : s.succ ≠ cm2' := by
          intro h; have hv := congrArg Fin.val h; simp [cm2'] at hv; omega
        simp only [h1, ↓reduceIte, hsm1]
        rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
        simp
      · have h1 : (s : ℕ) = m + 1 := by omega
        have h2 : s.succ = cm2' := by ext; simp [cm2', h1]
        simp only [h1, h2, ↓reduceIte]
        rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega),
            pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
        simp [cm2']
  rw [hstep, hbot, pluckerMatrix_det_sub_right, pluckerMatrix_det_skew π χ₃ χ₂]
  ring

private lemma pluckerBordered_minor11 {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) :
    ((pluckerBordered π χ₁ χ₂ χ₃ χ₄).submatrix
      (1 : Fin (m + 4)).succAbove (1 : Fin (m + 4)).succAbove).det =
      (pluckerMatrix π χ₃ χ₄).det - (pluckerMatrix π χ₁ χ₄).det := by
  let M := pluckerBordered π χ₁ χ₂ χ₃ χ₄
  let B := M.submatrix (1 : Fin (m + 4)).succAbove (1 : Fin (m + 4)).succAbove
  let cm1' : Fin (m + 3) := ⟨m + 1, by omega⟩
  have hstep := det_elim_one_pair B cm1'
    (by intro h; have hv := congrArg Fin.val h; simp [cm1'] at hv)
    (fun j ↦ by
      by_cases hj0 : j = 0
      · subst j; simp [B, M, pluckerBordered, pluckerBorderedNat, cm1', Fin.succAbove]
      · by_cases hjc : j = cm1'
        · subst j; simp [B, M, pluckerBordered, pluckerBorderedNat, cm1', Fin.succAbove]
        · have hj := j.isLt
          have hj0' : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hjc' : (j : ℕ) ≠ m + 1 := fun h ↦ hjc (Fin.ext h)
          simp [B, M, pluckerBordered, pluckerBorderedNat, hj0, hjc, hj0', hjc',
            Fin.succAbove, Fin.lt_def])
  have hbot : ((B.updateCol cm1' (B.col cm1' - B.col 0)).submatrix
      (0 : Fin (m + 3)).succAbove (0 : Fin (m + 3)).succAbove) =
      pluckerMatrix π (χ₃ - χ₁) χ₄ := by
    ext r s
    have hs := s.isLt
    have hr : (((1 : Fin (m + 4)).succAbove ((0 : Fin (m + 3)).succAbove r) : Fin (m + 4)) : ℕ) =
        (r : ℕ) + 2 := by
      simp [Fin.succAbove, Fin.lt_def]
    simp only [B, M, pluckerBordered, pluckerMatrix, submatrix_apply,
      updateCol_apply, col_apply, Pi.sub_apply, of_apply]
    rw [hr]
    by_cases hsm : (s : ℕ) < m
    · have h1 : (0 : Fin (m + 3)).succAbove s ≠ cm1' := by
        intro h; have hv := congrArg Fin.val h; simp [cm1'] at hv; omega
      have hcol : (((1 : Fin (m + 4)).succAbove ((0 : Fin (m + 3)).succAbove s) :
          Fin (m + 4)) : ℕ) = (s : ℕ) + 2 := by
        simp [Fin.succAbove, Fin.lt_def]
      simp only [h1, ↓reduceIte, hcol, hsm, ↓reduceDIte]
      rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
      simp [hsm]
    · by_cases hsm1 : (s : ℕ) = m
      · have h1 : (0 : Fin (m + 3)).succAbove s = cm1' := by
          ext; simp [cm1', hsm1]
        have hcol1 : (((1 : Fin (m + 4)).succAbove cm1' : Fin (m + 4)) : ℕ) = m + 2 := by
          simp [cm1', Fin.succAbove, Fin.lt_def]
        have hcol0 : (((1 : Fin (m + 4)).succAbove 0 : Fin (m + 4)) : ℕ) = 0 := rfl
        simp only [h1, ↓reduceIte, hcol1, hcol0, hsm1]
        rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega),
            pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
        simp
      · have h1 : (0 : Fin (m + 3)).succAbove s ≠ cm1' := by
          intro h; have hv := congrArg Fin.val h; simp [cm1'] at hv; omega
        have hcol : (((1 : Fin (m + 4)).succAbove ((0 : Fin (m + 3)).succAbove s) :
            Fin (m + 4)) : ℕ) = m + 3 := by
          simp [Fin.succAbove, Fin.lt_def]; omega
        simp only [h1, ↓reduceIte, hcol, hsm, ↓reduceDIte, hsm1]
        rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
        simp
  rw [hstep, hbot, pluckerMatrix_det_sub_left]

private lemma pluckerBordered_minor01 {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) :
    ((pluckerBordered π χ₁ χ₂ χ₃ χ₄).submatrix
      (0 : Fin (m + 4)).succAbove (1 : Fin (m + 4)).succAbove).det =
      (pluckerMatrix π χ₁ χ₃).det := by
  let M := pluckerBordered π χ₁ χ₂ χ₃ χ₄
  let B := M.submatrix (0 : Fin (m + 4)).succAbove (1 : Fin (m + 4)).succAbove
  let clast : Fin (m + 3) := Fin.last (m + 2)
  have hstep := det_single_one_row B clast (fun j ↦ by
    by_cases hj0 : j = 0
    · subst j; simp [B, M, pluckerBordered, pluckerBorderedNat, clast, Fin.succAbove]
    · by_cases hjc : j = clast
      · subst j; simp [B, M, pluckerBordered, pluckerBorderedNat, clast, Fin.succAbove, Fin.lt_def]
      · have hj := j.isLt
        have hj0' : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hjc' : (j : ℕ) ≠ m + 2 := fun h ↦ hjc (Fin.ext h)
        simp [B, M, pluckerBordered, pluckerBorderedNat, hjc, hj0', hjc',
          Fin.succAbove, Fin.lt_def])
  let cyc : Perm (Fin (m + 2)) := (Fin.cycleRange (Fin.last m).castSucc).symm
  have hperm : B.submatrix (0 : Fin (m + 3)).succAbove clast.succAbove =
      (pluckerMatrix π χ₁ χ₃).submatrix id cyc := by
    ext r s
    simp only [B, M, pluckerBordered, pluckerMatrix, submatrix_apply, Fin.zero_succAbove,
      Fin.succAbove_last, id_eq, of_apply, Fin.val_succ, clast, cyc]
    rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
    refine Fin.cases ?_ ?_ s
    · have hcyc0 : (Fin.cycleRange (Fin.last m).castSucc).symm 0 = (Fin.last m).castSucc := by
        apply (Fin.cycleRange (Fin.last m).castSucc).injective
        rw [Equiv.apply_symm_apply, Fin.cycleRange_self]
      have hcol0 : (((1 : Fin (m + 4)).succAbove (0 : Fin (m + 2)).castSucc : Fin (m + 4)) : ℕ) =
          0 := by
        simp [Fin.succAbove]
      rw [hcyc0, hcol0]
      simp
    · intro k
      rcases lt_or_eq_of_le (Fin.le_last k) with hlt | rfl
      · have hcyc : (Fin.cycleRange (Fin.last m).castSucc).symm k.succ = k.castSucc := by
          apply (Fin.cycleRange (Fin.last m).castSucc).injective
          rw [Equiv.apply_symm_apply, Fin.cycleRange_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
          ext; simp
        have hk : (k : ℕ) < m := hlt
        have hcolk : (((1 : Fin (m + 4)).succAbove k.succ.castSucc : Fin (m + 4)) : ℕ) =
            (k : ℕ) + 2 := by
          simp [Fin.succAbove, Fin.lt_def]
        rw [hcyc, hcolk]
        simp [hk]
      · have hcyc : (Fin.cycleRange (Fin.last m).castSucc).symm (Fin.last m).succ =
            Fin.last (m + 1) := by
          apply (Fin.cycleRange (Fin.last m).castSucc).injective
          rw [Equiv.apply_symm_apply,
              Fin.cycleRange_of_gt (show (Fin.last m).castSucc < Fin.last (m + 1) by
                simp [Fin.lt_def])]
          rfl
        have hcoll : (((1 : Fin (m + 4)).succAbove (Fin.last m).succ.castSucc : Fin (m + 4)) : ℕ) =
            m + 2 := by
          simp [Fin.succAbove, Fin.lt_def]
        rw [hcyc, hcoll]
        simp
  rw [hstep, hperm, Matrix.det_permute', Perm.sign_symm, Fin.sign_cycleRange]
  simp only [clast, Fin.val_last, Fin.val_castSucc]
  push_cast
  rw [← mul_assoc, ← pow_add, show m + 2 + m = 2 * (m + 1) by omega, pow_mul]
  norm_num

private lemma pluckerBordered_minor10 {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) :
    ((pluckerBordered π χ₁ χ₂ χ₃ χ₄).submatrix
      (1 : Fin (m + 4)).succAbove (0 : Fin (m + 4)).succAbove).det =
      -(pluckerMatrix π χ₂ χ₄).det := by
  let M := pluckerBordered π χ₁ χ₂ χ₃ χ₄
  let B := M.submatrix (1 : Fin (m + 4)).succAbove (0 : Fin (m + 4)).succAbove
  let cm1' : Fin (m + 3) := ⟨m + 1, by omega⟩
  have hstep := det_single_one_row B cm1' (fun j ↦ by
    by_cases hjc : j = cm1'
    · subst j; simp [B, M, pluckerBordered, pluckerBorderedNat, cm1', Fin.succAbove]
    · have hj := j.isLt
      have hjc' : (j : ℕ) ≠ m + 1 := fun h ↦ hjc (Fin.ext h)
      simp [B, M, pluckerBordered, pluckerBorderedNat, hjc, hjc', Fin.succAbove])
  let cyc : Perm (Fin (m + 2)) := (Fin.cycleRange (Fin.last m).castSucc).symm
  have hperm : B.submatrix (0 : Fin (m + 3)).succAbove cm1'.succAbove =
      (pluckerMatrix π χ₂ χ₄).submatrix id cyc := by
    ext r s
    have hr : (((1 : Fin (m + 4)).succAbove ((0 : Fin (m + 3)).succAbove r) : Fin (m + 4)) : ℕ) =
        (r : ℕ) + 2 := by
      simp [Fin.succAbove, Fin.lt_def]
    simp only [B, M, pluckerBordered, pluckerMatrix, submatrix_apply,
      id_eq, of_apply, cm1', cyc]
    rw [hr, pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
    refine Fin.cases ?_ ?_ s
    · have hcyc0 : (Fin.cycleRange (Fin.last m).castSucc).symm 0 = (Fin.last m).castSucc := by
        apply (Fin.cycleRange (Fin.last m).castSucc).injective
        rw [Equiv.apply_symm_apply, Fin.cycleRange_self]
      have hcol0 : (((0 : Fin (m + 4)).succAbove (cm1'.succAbove 0) : Fin (m + 4)) : ℕ) =
          1 := by
        simp [cm1', Fin.succAbove, Fin.lt_def]
      rw [hcyc0, hcol0]
      simp
    · intro k
      rcases lt_or_eq_of_le (Fin.le_last k) with hlt | rfl
      · have hcyc : (Fin.cycleRange (Fin.last m).castSucc).symm k.succ = k.castSucc := by
          apply (Fin.cycleRange (Fin.last m).castSucc).injective
          rw [Equiv.apply_symm_apply, Fin.cycleRange_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
          ext; simp
        have hk : (k : ℕ) < m := hlt
        have hcolk : (((0 : Fin (m + 4)).succAbove (cm1'.succAbove k.succ) : Fin (m + 4)) : ℕ) =
            (k : ℕ) + 2 := by
          simp [cm1', Fin.succAbove, Fin.lt_def, hk]
        rw [hcyc, hcolk]
        simp [hk]
      · have hcyc : (Fin.cycleRange (Fin.last m).castSucc).symm (Fin.last m).succ =
            Fin.last (m + 1) := by
          apply (Fin.cycleRange (Fin.last m).castSucc).injective
          rw [Equiv.apply_symm_apply,
              Fin.cycleRange_of_gt (show (Fin.last m).castSucc < Fin.last (m + 1) by
                simp [Fin.lt_def])]
          rfl
        have hcoll : (((0 : Fin (m + 4)).succAbove (cm1'.succAbove (Fin.last m).succ) :
            Fin (m + 4)) : ℕ) = m + 3 := by
          simp [cm1', Fin.succAbove, Fin.lt_def]
        rw [hcyc, hcoll]
        simp
  rw [hstep, hperm, Matrix.det_permute', Perm.sign_symm, Fin.sign_cycleRange]
  simp only [cm1', Fin.val_last, Fin.val_castSucc]
  push_cast
  rw [← mul_assoc, ← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_add, pow_mul]
  norm_num

/-- **Lemma 1(1) (Three-term Plücker relation, `\eqref{plu}`)**:
for every `(m + 2) × m` matrix `π` and four column vectors `χ₁, χ₂, χ₃, χ₄` over any
commutative ring `R`,
`det [π | χ₁ | χ₂] * det [π | χ₃ | χ₄] - det [π | χ₁ | χ₃] * det [π | χ₂ | χ₄] +
 det [π | χ₁ | χ₄] * det [π | χ₂ | χ₃] = 0`. -/
theorem plucker_three_term_det {R : Type*} [CommRing R] {m : ℕ}
    (π : Matrix (Fin (m + 2)) (Fin m) R) (χ₁ χ₂ χ₃ χ₄ : Fin (m + 2) → R) :
    (pluckerMatrix π χ₁ χ₂).det * (pluckerMatrix π χ₃ χ₄).det -
      (pluckerMatrix π χ₁ χ₃).det * (pluckerMatrix π χ₂ χ₄).det +
      (pluckerMatrix π χ₁ χ₄).det * (pluckerMatrix π χ₂ χ₃).det = 0 := by
  let M := pluckerBordered π χ₁ χ₂ χ₃ χ₄
  have h01 : (0 : Fin (m + 4)) < (1 : Fin (m + 4)) := by simp
  have hjac := jacobi_two_row_col_det M h01 h01
  have h01_01 : M.submatrix (del2 0 1 h01) (del2 0 1 h01) = pluckerMatrix π χ₃ χ₄ := by
    ext r s
    have hs := s.isLt
    have hr : ((del2 0 1 h01 r : Fin (m + 4)) : ℕ) = (r : ℕ) + 2 := by simp [del2_zero_one]
    have hs' : ((del2 0 1 h01 s : Fin (m + 4)) : ℕ) = (s : ℕ) + 2 := by simp [del2_zero_one]
    simp only [M, pluckerBordered, submatrix_apply, hr, hs', pluckerMatrix, of_apply]
    rw [pluckerBorderedNat_add_two π χ₁ χ₂ χ₃ χ₄ r _ (by omega)]
    by_cases hsm : (s : ℕ) < m
    · simp [hsm]
    · by_cases hsm1 : (s : ℕ) = m
      · simp [hsm1]
      · simp [hsm]
  rw [pluckerBordered_det, h01_01, pluckerBordered_minor00, pluckerBordered_minor11,
      pluckerBordered_minor01, pluckerBordered_minor10] at hjac
  linear_combination hjac

end JacobiAndPlucker

end Papers.arxiv_2301_02495
