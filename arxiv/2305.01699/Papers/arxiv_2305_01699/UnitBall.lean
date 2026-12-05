module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, "On the Growth of Lebesgue
   Constants for Degree One Fekete Points in terms of the Dimension", arXiv:2305.01699,
   https://arxiv.org/abs/2305.01699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01699.Basic

import Mathlib.Analysis.Real.Sqrt

/-!
# Regular Simplex Fekete/Fejér Points and Lebesgue Constant Growth on the Euclidean Unit Ball

This module formalizes Section 2 ("$K$ the Unit Ball") of Len Bos, *"On the Growth of Lebesgue
Constants for Degree One Fekete Points in terms of the Dimension"* (`arXiv:2305.01699`), proving
all results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main declarations

* `regularSimplexMatrix`: the recursive `(d + 1) × d` coordinate matrix `X_d` of the vertices of
  a regular simplex inscribed in the unit sphere of `EuclideanSpace ℝ (Fin d)`.
* `regularSimplexPoints`: the `d + 1` rows of `regularSimplexMatrix d` as vectors in
  `EuclideanSpace ℝ (Fin d)`.
* `regularSimplexMatrix_transpose_mulVec_one`: centroid property `X_dᵀ 1 = 0`.
* `regularSimplexMatrix_transpose_mul`: column orthogonality `X_dᵀ X_d = ((d + 1) / d) I_d`.
* `regularSimplexMatrix_mul_transpose`: Gram matrix formula
  `X_d X_dᵀ = ((d + 1) / d) I_{d+1} - (1 / d) 1 1ᵀ`.
* `regularSimplexPoints_norm_sq`, `regularSimplexPoints_inner_ne`, and
  `regularSimplexPoints_dist_sq`: unit sphere membership, equiangularity `⟪x_i, x_j⟫ = -1 / d`,
  and pairwise squared distance `‖x_i - x_j‖² = 2 (d + 1) / d` for `i ≠ j`.
* `simplexBarycentric` and `lagrangePoly_regularSimplexPoints`: identification of the degree-one
  Lagrange polynomials `ℓ_i(y)` with the barycentric coordinates
  `λ_i(y) = 1 / (d + 1) + (d / (d + 1)) (X_d y)_i`.
* `sum_sq_lagrangePoly_regularSimplexPoints`, `isFejerSet_unitBall_regularSimplexPoints`, and
  `isFeketeSet_unitBall_regularSimplexPoints`: proof that `regularSimplexPoints d` is a Fejér
  (hence Fekete) set for the Euclidean unit ball `Metric.closedBall 0 1`.
* `lebesgueConstant_unitBall_bounds`: sharp two-sided growth bound
  `√d ≤ Λ_1(X_d; B^d) ≤ √(d + 1)` for all `1 ≤ d`.

## Source correspondence

`Degree1.tex`:
* Section 2 (`Degree1.tex:214-224`): `regularSimplexMatrix`, `regularSimplexPoints`.
* Lemma 1 (`Degree1.tex:226-240`): `regularSimplexMatrix_transpose_mulVec_one`.
* Lemma 2 (`Degree1.tex:242-269`): `regularSimplexMatrix_transpose_mul`.
* Lemma 3 (`Degree1.tex:272-311`): `regularSimplexMatrix_mul_transpose`.
* Remark (`Degree1.tex:313-319`): `regularSimplexPoints_norm_sq`, `regularSimplexPoints_inner_ne`,
  `regularSimplexPoints_dist_sq`.
* Lemma 4a (`Degree1.tex:324-342`): `simplexBarycentric`,
  `regularSimplexMatrix_transpose_mulVec_barycentric`, `sum_simplexBarycentric`,
  `vdmDet_regularSimplexPoints_ne_zero`, `lagrangePoly_regularSimplexPoints`.
* Lemma 4b (`Degree1.tex:350-369`): `sum_sq_lagrangePoly_regularSimplexPoints`,
  `isFejerSet_unitBall_regularSimplexPoints`, `isFeketeSet_unitBall_regularSimplexPoints`.
* Proposition 1 (`Degree1.tex:372-430`): `lebesgueConstant_unitBall_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2305_01699

open Finset Matrix
open scoped BigOperators InnerProductSpace

section SimplexMatrix

/-- Recursive `(d + 1) × d` coordinate matrix `X_d` of the vertices of a regular simplex inscribed
in the unit sphere of `ℝ^d`. For `d = 1`, `X_1 = [-1; 1]`; for `d ≥ 1`, `X_{d+1}` places
`(√((d + 1)² - 1) / (d + 1)) X_d` at height `-1 / (d + 1)` together with the north pole
`(0, ..., 0, 1)`. -/
noncomputable def regularSimplexMatrix : (d : ℕ) → Matrix (Fin (d + 1)) (Fin d) ℝ
  | 0 => 0
  | 1 => Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (-1 : ℝ) else 1
  | d + 2 =>
    let n : ℝ := ((d + 2 : ℕ) : ℝ)
    let r : ℝ := Real.sqrt (n ^ 2 - 1) / n
    Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (-1 / n) (fun j' ↦ r * regularSimplexMatrix (d + 1) i' j') j)
        i

/-- Base case `d = 0` for `regularSimplexMatrix`. -/
theorem regularSimplexMatrix_zero :
    regularSimplexMatrix 0 = 0 := rfl

/-- Base case `d = 1` for `regularSimplexMatrix`. -/
theorem regularSimplexMatrix_one :
    regularSimplexMatrix 1 =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (-1 : ℝ) else 1 := rfl

/-- Top-left block entry of `regularSimplexMatrix (d + 1)` for `1 ≤ d`. -/
theorem regularSimplexMatrix_succ_castSucc_castSucc {d : ℕ} (hd : 1 ≤ d)
    (i : Fin (d + 1)) (j : Fin d) :
    regularSimplexMatrix (d + 1) i.castSucc j.castSucc =
      (Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
        regularSimplexMatrix d i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [regularSimplexMatrix, Matrix.of_apply, Fin.lastCases_castSucc]

/-- Top-right column entry of `regularSimplexMatrix (d + 1)` for `1 ≤ d`. -/
theorem regularSimplexMatrix_succ_castSucc_last {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    regularSimplexMatrix (d + 1) i.castSucc (Fin.last d) = -1 / ((d + 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [regularSimplexMatrix, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

/-- Bottom-left row entry of `regularSimplexMatrix (d + 1)` for `1 ≤ d`. -/
theorem regularSimplexMatrix_succ_last_castSucc {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    regularSimplexMatrix (d + 1) (Fin.last (d + 1)) j.castSucc = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [regularSimplexMatrix]

/-- Bottom-right entry of `regularSimplexMatrix (d + 1)` for `1 ≤ d`. -/
theorem regularSimplexMatrix_succ_last_last {d : ℕ} (hd : 1 ≤ d) :
    regularSimplexMatrix (d + 1) (Fin.last (d + 1)) (Fin.last d) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [regularSimplexMatrix]

private lemma scale_factor_sq {d : ℕ} (hd : 1 ≤ d) :
    (Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) ^ 2 =
      (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hnonneg : 0 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - 1 := by
    push_cast
    nlinarith
  rw [div_pow, Real.sq_sqrt hnonneg]

/-- Centroid identity: the rows of `regularSimplexMatrix d` sum to zero for every `1 ≤ d`,
i.e. `X_dᵀ 1 = 0`. -/
theorem regularSimplexMatrix_transpose_mulVec_one {d : ℕ} (hd : 1 ≤ d) :
    (regularSimplexMatrix d)ᵀ *ᵥ (fun _ ↦ 1) = 0 := by
  induction d, hd using Nat.le_induction with
  | base =>
    ext j
    fin_cases j
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, regularSimplexMatrix]
  | succ d hd ih =>
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, mul_one]
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ ?_ j
    · simp only [regularSimplexMatrix_succ_castSucc_last hd, regularSimplexMatrix_succ_last_last hd,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      field_simp [hn_ne]
      ring
    · intro j'
      simp only [regularSimplexMatrix_succ_castSucc_castSucc hd,
        regularSimplexMatrix_succ_last_castSucc hd, ← Finset.mul_sum, add_zero]
      have hcol : ∑ i' : Fin (d + 1), regularSimplexMatrix d i' j' = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun ih j'
      rw [hcol, mul_zero]

/-- Column orthogonality of `regularSimplexMatrix d`: `X_dᵀ X_d = ((d + 1) / d) I_d` for every
`1 ≤ d`. -/
theorem regularSimplexMatrix_transpose_mul {d : ℕ} (hd : 1 ≤ d) :
    (regularSimplexMatrix d)ᵀ * regularSimplexMatrix d =
      (((d + 1 : ℕ) : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    ext j k
    fin_cases j; fin_cases k
    simp [Matrix.mul_apply, Fin.sum_univ_two, regularSimplexMatrix, Function.swap]
    norm_num
  | succ d hd ih =>
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ ?_ j <;> refine Fin.lastCases ?_ ?_ k
    · simp only [regularSimplexMatrix_succ_castSucc_last hd, regularSimplexMatrix_succ_last_last hd,
        ite_true, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hn_ne]
      ring
    · intro k'
      simp only [regularSimplexMatrix_succ_castSucc_last hd,
        regularSimplexMatrix_succ_castSucc_castSucc hd,
        regularSimplexMatrix_succ_last_last hd,
        regularSimplexMatrix_succ_last_castSucc hd,
        Fin.ne_of_gt (Fin.castSucc_lt_last k'), ite_false, mul_zero, add_zero]
      have hsum : ∑ i' : Fin (d + 1),
          (-1 / ((d + 1 : ℕ) : ℝ)) *
            ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
              regularSimplexMatrix d i' k') =
          ((-1 / ((d + 1 : ℕ) : ℝ)) *
            (Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ))) *
            ∑ i' : Fin (d + 1), regularSimplexMatrix d i' k' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ ↦ by ring
      have hcol : ∑ i' : Fin (d + 1), regularSimplexMatrix d i' k' = 0 := by
        simpa [Matrix.mulVec, dotProduct] using
          congrFun (regularSimplexMatrix_transpose_mulVec_one hd) k'
      rw [hsum, hcol, mul_zero]
    · intro j'
      simp only [regularSimplexMatrix_succ_castSucc_castSucc hd,
        regularSimplexMatrix_succ_castSucc_last hd,
        regularSimplexMatrix_succ_last_castSucc hd,
        regularSimplexMatrix_succ_last_last hd,
        Fin.castSucc_ne_last, ite_false, zero_mul, mul_zero, add_zero]
      have hsum : ∑ i' : Fin (d + 1),
          ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
            regularSimplexMatrix d i' j') * (-1 / ((d + 1 : ℕ) : ℝ)) =
          ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
            (-1 / ((d + 1 : ℕ) : ℝ))) *
            ∑ i' : Fin (d + 1), regularSimplexMatrix d i' j' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ ↦ by ring
      have hcol : ∑ i' : Fin (d + 1), regularSimplexMatrix d i' j' = 0 := by
        simpa [Matrix.mulVec, dotProduct] using
          congrFun (regularSimplexMatrix_transpose_mulVec_one hd) j'
      rw [hsum, hcol, mul_zero]
    · intro k' j'
      simp only [regularSimplexMatrix_succ_castSucc_castSucc hd,
        regularSimplexMatrix_succ_last_castSucc hd,
        Fin.castSucc_inj, mul_zero, add_zero]
      have hih := congrFun (congrFun ih j') k'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hih
      have hcalc : ∑ i' : Fin (d + 1),
          ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
            regularSimplexMatrix d i' j') *
          ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
            regularSimplexMatrix d i' k') =
          (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ) ^ 2 *
            (((d + 1 : ℕ) : ℝ) / (d : ℝ) * if j' = k' then 1 else 0) := by
        calc
          ∑ i' : Fin (d + 1),
              ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
                regularSimplexMatrix d i' j') *
              ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
                regularSimplexMatrix d i' k')
              = (Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) ^ 2 *
                  ∑ i' : Fin (d + 1),
                    regularSimplexMatrix d i' j' * regularSimplexMatrix d i' k' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i' _ ↦ by ring
          _ = (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ) ^ 2 *
                (((d + 1 : ℕ) : ℝ) / (d : ℝ) * if j' = k' then 1 else 0) := by
                rw [scale_factor_sq hd, hih]
      refine hcalc.trans ?_
      by_cases hjk : j' = k'
      · subst hjk
        simp only [ite_true, mul_one]
        push_cast
        field_simp [hd_ne, hn_ne]
        ring
      · simp [hjk]

/-- Gram matrix of the rows of `regularSimplexMatrix d`:
`X_d X_dᵀ = ((d + 1) / d) I_{d+1} - (1 / d) 1 1ᵀ` for every `1 ≤ d`. -/
theorem regularSimplexMatrix_mul_transpose {d : ℕ} (hd : 1 ≤ d) :
    regularSimplexMatrix d * (regularSimplexMatrix d)ᵀ =
      (((d + 1 : ℕ) : ℝ) / (d : ℝ)) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) -
        ((1 : ℝ) / (d : ℝ)) • Matrix.of fun _ _ ↦ 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, regularSimplexMatrix, Function.swap] <;> norm_num
  | succ d hd ih =>
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp only [regularSimplexMatrix_succ_last_castSucc hd, regularSimplexMatrix_succ_last_last hd,
        ite_true, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
      push_cast
      field_simp [hn_ne]
      ring
    · intro j'
      simp only [regularSimplexMatrix_succ_last_castSucc hd,
        regularSimplexMatrix_succ_castSucc_castSucc hd,
        regularSimplexMatrix_succ_last_last hd,
        regularSimplexMatrix_succ_castSucc_last hd,
        Fin.ne_of_gt (Fin.castSucc_lt_last j'), ite_false, zero_mul, Finset.sum_const_zero,
        zero_add, mul_zero, zero_sub]
      ring
    · intro i'
      simp only [regularSimplexMatrix_succ_castSucc_castSucc hd,
        regularSimplexMatrix_succ_last_castSucc hd,
        regularSimplexMatrix_succ_castSucc_last hd,
        regularSimplexMatrix_succ_last_last hd,
        Fin.castSucc_ne_last, ite_false, mul_zero, Finset.sum_const_zero, zero_add,
        mul_one, zero_sub]
      ring
    · intro j' i'
      simp only [regularSimplexMatrix_succ_castSucc_castSucc hd,
        regularSimplexMatrix_succ_castSucc_last hd, Fin.castSucc_inj]
      have hih := congrFun (congrFun ih i') j'
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one] at hih
      have hcalc : ∑ k' : Fin d,
          ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
            regularSimplexMatrix d i' k') *
          ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
            regularSimplexMatrix d j' k') =
          (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ) ^ 2 *
            ((((d + 1 : ℕ) : ℝ) / (d : ℝ) * if i' = j' then 1 else 0) - 1 / (d : ℝ)) := by
        calc
          ∑ k' : Fin d,
              ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
                regularSimplexMatrix d i' k') *
              ((Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) *
                regularSimplexMatrix d j' k')
              = (Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ)) ^ 2 *
                  ∑ k' : Fin d, regularSimplexMatrix d i' k' * regularSimplexMatrix d j' k' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k' _ ↦ by ring
          _ = (((d + 1 : ℕ) : ℝ) ^ 2 - 1) / ((d + 1 : ℕ) : ℝ) ^ 2 *
                ((((d + 1 : ℕ) : ℝ) / (d : ℝ) * if i' = j' then 1 else 0) - 1 / (d : ℝ)) := by
                rw [scale_factor_sq hd, hih]
      rw [hcalc]
      by_cases hij : i' = j'
      · subst hij
        simp only [ite_true, mul_one]
        push_cast
        field_simp [hd_ne, hn_ne]
        ring
      · simp only [hij, ite_false, mul_zero, zero_sub]
        push_cast
        field_simp [hd_ne, hn_ne]
        ring

end SimplexMatrix

section SimplexGeometry

/-- The `d + 1` vertices of the regular simplex in `EuclideanSpace ℝ (Fin d)` given by the rows
of `regularSimplexMatrix d`. -/
noncomputable def regularSimplexPoints (d : ℕ) : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 (fun j ↦ regularSimplexMatrix d i j)

/-- Definitional unfolding of `regularSimplexPoints`. -/
theorem regularSimplexPoints_def (d : ℕ) :
    regularSimplexPoints d = fun i ↦ WithLp.toLp 2 (fun j ↦ regularSimplexMatrix d i j) := rfl

/-- Coordinate evaluation of `regularSimplexPoints`. -/
@[simp]
theorem regularSimplexPoints_apply (d : ℕ) (i : Fin (d + 1)) (j : Fin d) :
    regularSimplexPoints d i j = regularSimplexMatrix d i j := rfl

private lemma regularSimplexPoints_inner {d : ℕ} (hd : 1 ≤ d) (i j : Fin (d + 1)) :
    inner ℝ (regularSimplexPoints d i) (regularSimplexPoints d j) =
      if i = j then 1 else -1 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgram := congrFun (congrFun (regularSimplexMatrix_mul_transpose hd) i) j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one] at hgram
  rw [PiLp.inner_apply]
  have hinner : ∑ k : Fin d, inner ℝ (regularSimplexPoints d i k) (regularSimplexPoints d j k) =
      ∑ k : Fin d, regularSimplexMatrix d i k * regularSimplexMatrix d j k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner, hgram]
  split_ifs with hij
  · push_cast
    field_simp [hd_ne]
    ring
  · ring

/-- Every vertex of `regularSimplexPoints d` lies on the unit sphere (`‖x_i‖² = 1`). -/
theorem regularSimplexPoints_norm_sq {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    ‖regularSimplexPoints d i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, regularSimplexPoints_inner hd i i]
  simp

/-- Every vertex of `regularSimplexPoints d` lies in the closed unit ball. -/
theorem regularSimplexPoints_mem_closedBall {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    regularSimplexPoints d i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
    regularSimplexPoints_norm_sq hd i]

/-- Distinct vertices of `regularSimplexPoints d` have inner product `-1 / d`. -/
theorem regularSimplexPoints_inner_ne {d : ℕ} (hd : 1 ≤ d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    inner ℝ (regularSimplexPoints d i) (regularSimplexPoints d j) = -1 / (d : ℝ) := by
  rw [regularSimplexPoints_inner hd i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]

/-- Distinct vertices of `regularSimplexPoints d` have squared Euclidean distance
`2 (d + 1) / d`. -/
theorem regularSimplexPoints_dist_sq {d : ℕ} (hd : 1 ≤ d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ‖regularSimplexPoints d i - regularSimplexPoints d j‖ ^ 2 =
      2 * ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_sub_sq_real, regularSimplexPoints_norm_sq hd i, regularSimplexPoints_norm_sq hd j,
    regularSimplexPoints_inner_ne hd hij]
  push_cast
  field_simp [hd_ne]
  ring

end SimplexGeometry

section BarycentricAndLagrange

/-- Barycentric coordinates `λ_i(y) = 1 / (d + 1) + (d / (d + 1)) (X_d y)_i` of
`y : EuclideanSpace ℝ (Fin d)` with respect to `regularSimplexPoints d`. -/
noncomputable def simplexBarycentric (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  fun i ↦ 1 / ((d + 1 : ℕ) : ℝ) +
    ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((regularSimplexMatrix d *ᵥ y.ofLp) i)

/-- Definitional unfolding of `simplexBarycentric`. -/
theorem simplexBarycentric_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    simplexBarycentric d y = fun i ↦ 1 / ((d + 1 : ℕ) : ℝ) +
      ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((regularSimplexMatrix d *ᵥ y.ofLp) i) := rfl

/-- Coordinate evaluation of `simplexBarycentric`. -/
@[simp]
theorem simplexBarycentric_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    simplexBarycentric d y i = 1 / ((d + 1 : ℕ) : ℝ) +
      ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ((regularSimplexMatrix d *ᵥ y.ofLp) i) := rfl

/-- Affine reproduction property `X_dᵀ λ(y) = y` of `simplexBarycentric`. -/
theorem regularSimplexMatrix_transpose_mulVec_barycentric {d : ℕ} (hd : 1 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) :
    (regularSimplexMatrix d)ᵀ *ᵥ simplexBarycentric d y = y.ofLp := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hdecomp : simplexBarycentric d y =
      (1 / ((d + 1 : ℕ) : ℝ)) • (fun _ ↦ 1) +
        ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) • (regularSimplexMatrix d *ᵥ y.ofLp) := by
    ext i
    simp [smul_eq_mul]
  rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    regularSimplexMatrix_transpose_mulVec_one hd, smul_zero, zero_add, Matrix.mulVec_mulVec,
    regularSimplexMatrix_transpose_mul hd, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hscalar : ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (((d + 1 : ℕ) : ℝ) / (d : ℝ)) = 1 := by
    field_simp [hd_ne, hn_ne]
  rw [hscalar, one_smul]

/-- Partition-of-unity property `∑ i, λ_i(y) = 1` of `simplexBarycentric`. -/
theorem sum_simplexBarycentric {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), simplexBarycentric d y i = 1 := by
  have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  simp only [simplexBarycentric_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_mulVec : ∑ i : Fin (d + 1), (regularSimplexMatrix d *ᵥ y.ofLp) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcol : ∑ i : Fin (d + 1), regularSimplexMatrix d i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (regularSimplexMatrix_transpose_mulVec_one hd) j
    rw [← Finset.sum_mul, hcol, zero_mul]
  rw [hsum_mulVec, mul_zero, add_zero]
  field_simp [hn_ne]

private noncomputable def simplexVdmInvMatrix (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun k i ↦
    Fin.cases (1 / ((d + 1 : ℕ) : ℝ))
      (fun j ↦ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * regularSimplexMatrix d i j) k

private lemma simplexVdmInvMatrix_mul_vdmMatrix {d : ℕ} (hd : 1 ≤ d) :
    simplexVdmInvMatrix d * vdmMatrix (regularSimplexPoints d) = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  ext k l
  simp only [Matrix.mul_apply, simplexVdmInvMatrix, vdmMatrix_apply, Matrix.of_apply,
    Matrix.one_apply]
  refine Fin.cases ?_ ?_ k <;> refine Fin.cases ?_ ?_ l
  · simp only [Fin.cases_zero, augVec_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ite_true]
    field_simp [hn_ne]
  · intro j
    simp only [Fin.cases_zero, augVec_succ, regularSimplexPoints_apply, ← Finset.mul_sum,
      (Fin.succ_ne_zero j).symm, ite_false]
    have hcol : ∑ i : Fin (d + 1), regularSimplexMatrix d i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (regularSimplexMatrix_transpose_mulVec_one hd) j
    rw [hcol, mul_zero]
  · intro r
    simp only [Fin.cases_succ, augVec_zero, mul_one, ← Finset.mul_sum,
      Fin.succ_ne_zero, ite_false]
    have hcol : ∑ i : Fin (d + 1), regularSimplexMatrix d i r = 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (regularSimplexMatrix_transpose_mulVec_one hd) r
    rw [hcol, mul_zero]
  · intro j r
    simp only [Fin.cases_succ, augVec_succ, regularSimplexPoints_apply, Fin.succ_inj]
    have horth := congrFun (congrFun (regularSimplexMatrix_transpose_mul hd) r) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at horth
    have hcalc : ∑ i : Fin (d + 1),
        (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * regularSimplexMatrix d i r) *
          regularSimplexMatrix d i j =
        ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) *
          (((d + 1 : ℕ) : ℝ) / (d : ℝ) * if r = j then 1 else 0) := by
      calc
        ∑ i : Fin (d + 1),
            (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * regularSimplexMatrix d i r) *
              regularSimplexMatrix d i j
            = ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) *
                ∑ i : Fin (d + 1), regularSimplexMatrix d i r * regularSimplexMatrix d i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) *
              (((d + 1 : ℕ) : ℝ) / (d : ℝ) * if r = j then 1 else 0) := by
              rw [horth]
    refine hcalc.trans ?_
    by_cases hrj : r = j
    · subst hrj
      simp only [ite_true, mul_one]
      field_simp [hd_ne, hn_ne]
    · simp [hrj]

/-- The degree-one Vandermonde determinant of `regularSimplexPoints d` is nonzero for `1 ≤ d`. -/
theorem vdmDet_regularSimplexPoints_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    vdmDet (regularSimplexPoints d) ≠ 0 := by
  intro hzero
  have hdet := congrArg Matrix.det (simplexVdmInvMatrix_mul_vdmMatrix hd)
  rw [Matrix.det_mul, Matrix.det_one, ← vdmDet_def, hzero, mul_zero] at hdet
  exact zero_ne_one hdet

/-- The degree-one fundamental Lagrange polynomials of `regularSimplexPoints d` coincide with
`simplexBarycentric d`. -/
theorem lagrangePoly_regularSimplexPoints {d : ℕ} (hd : 1 ≤ d)
    (i : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) :
    lagrangePoly (regularSimplexPoints d) i y = simplexBarycentric d y i := by
  have hinv : (vdmMatrix (regularSimplexPoints d))⁻¹ = simplexVdmInvMatrix d :=
    Matrix.inv_eq_left_inv (simplexVdmInvMatrix_mul_vdmMatrix hd)
  rw [lagrangePoly_def, hinv, Fin.sum_univ_succ]
  simp only [simplexVdmInvMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    augVec_zero, augVec_succ, one_mul, simplexBarycentric_apply, Matrix.mulVec, dotProduct]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change y j * (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * regularSimplexMatrix d i j) =
    ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (regularSimplexMatrix d i j * y j)
  ring

end BarycentricAndLagrange

section FejerAndLebesgueConstant

/-- Sum-of-squares identity `∑ i, ℓ_i(y)² = (1 + d ‖y‖²) / (d + 1)` for
`regularSimplexPoints d`. -/
theorem sum_sq_lagrangePoly_regularSimplexPoints {d : ℕ} (hd : 1 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), (lagrangePoly (regularSimplexPoints d) i y) ^ 2 =
      (1 + (d : ℝ) * ‖y‖ ^ 2) / ((d + 1 : ℕ) : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  simp_rw [lagrangePoly_regularSimplexPoints hd, simplexBarycentric_apply]
  have hexpand : ∀ i : Fin (d + 1),
      (1 / ((d + 1 : ℕ) : ℝ) +
        ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (regularSimplexMatrix d *ᵥ y.ofLp) i) ^ 2 =
      (1 / ((d + 1 : ℕ) : ℝ)) ^ 2 +
        (2 * (1 / ((d + 1 : ℕ) : ℝ)) * ((d : ℝ) / ((d + 1 : ℕ) : ℝ))) *
          (regularSimplexMatrix d *ᵥ y.ofLp) i +
        ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ 2 * ((regularSimplexMatrix d *ᵥ y.ofLp) i) ^ 2 := by
    intro i
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hlinear : ∑ i : Fin (d + 1), (regularSimplexMatrix d *ᵥ y.ofLp) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcol : ∑ i : Fin (d + 1), regularSimplexMatrix d i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (regularSimplexMatrix_transpose_mulVec_one hd) j
    rw [← Finset.sum_mul, hcol, zero_mul]
  have hquad : ∑ i : Fin (d + 1), ((regularSimplexMatrix d *ᵥ y.ofLp) i) ^ 2 =
      (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * ‖y‖ ^ 2 := by
    have h1 : ∑ i : Fin (d + 1), ((regularSimplexMatrix d *ᵥ y.ofLp) i) ^ 2 =
        ∑ j : Fin d, ∑ k : Fin d,
          y.ofLp j * (((regularSimplexMatrix d)ᵀ * regularSimplexMatrix d) j k * y.ofLp k) := by
      calc
        ∑ i : Fin (d + 1), ((regularSimplexMatrix d *ᵥ y.ofLp) i) ^ 2
            = ∑ i : Fin (d + 1), ∑ j : Fin d, ∑ k : Fin d,
                y.ofLp j * ((regularSimplexMatrix d i j * regularSimplexMatrix d i k) *
                  y.ofLp k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sq, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j : Fin d, ∑ k : Fin d,
              y.ofLp j * (((regularSimplexMatrix d)ᵀ * regularSimplexMatrix d) j k * y.ofLp k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [h1, regularSimplexMatrix_transpose_mul hd, PiLp.norm_sq_eq_of_L2]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Real.norm_eq_abs, sq_abs]
    have hdiag : ∀ j : Fin d,
        y.ofLp j * (((d + 1 : ℕ) : ℝ) / (d : ℝ) * y.ofLp j) =
          ((d + 1 : ℕ) : ℝ) / (d : ℝ) * y j ^ 2 := fun j ↦ by
      ring
    simp_rw [hdiag, ← Finset.mul_sum]
  rw [hlinear, mul_zero, add_zero, hquad]
  field_simp [hd_ne, hn_ne]

/-- The regular simplex `regularSimplexPoints d` is a degree-one Fejér set for the Euclidean unit
ball `Metric.closedBall 0 1` for every `1 ≤ d`. -/
theorem isFejerSet_unitBall_regularSimplexPoints {d : ℕ} (hd : 1 ≤ d) :
    IsFejerSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (regularSimplexPoints d) := by
  have hn_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  refine isFejerSet_iff_forall_sum_sq_le_one.mpr
    ⟨regularSimplexPoints_mem_closedBall hd, vdmDet_regularSimplexPoints_ne_zero hd, fun y hy ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_sq_lagrangePoly_regularSimplexPoints hd y, div_le_one hn_pos]
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hy_sq : ‖y‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg y]
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  push_cast
  nlinarith

/-- The regular simplex `regularSimplexPoints d` is a degree-one Fekete set for the Euclidean unit
ball `Metric.closedBall 0 1` for every `1 ≤ d`. -/
theorem isFeketeSet_unitBall_regularSimplexPoints {d : ℕ} (hd : 1 ≤ d) :
    IsFeketeSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (regularSimplexPoints d) :=
  (isFejerSet_unitBall_regularSimplexPoints hd).isFeketeSet

private lemma norm_sq_transpose_mulVec_sign {d : ℕ} (hd : 1 ≤ d)
    (ε : Fin (d + 1) → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ‖(WithLp.toLp 2 ((regularSimplexMatrix d)ᵀ *ᵥ ε) : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2) / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hε_sq : ∑ i : Fin (d + 1), (ε i) ^ 2 = ((d + 1 : ℕ) : ℝ) := by
    have h1 : ∀ i : Fin (d + 1), (ε i) ^ 2 = 1 := fun i ↦ by
      rcases hε i with hi | hi <;> simp [hi]
    simp [h1]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  have hgram : ∑ j : Fin d, (((regularSimplexMatrix d)ᵀ *ᵥ ε) j) ^ 2 =
      ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
        ε i * ((regularSimplexMatrix d * (regularSimplexMatrix d)ᵀ) i k * ε k) := by
    calc
      ∑ j : Fin d, (((regularSimplexMatrix d)ᵀ *ᵥ ε) j) ^ 2
          = ∑ j : Fin d, ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
              ε i * ((regularSimplexMatrix d i j * regularSimplexMatrix d k j) * ε k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sq, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              simp only [Matrix.transpose_apply]
              ring
      _ = ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
            ε i * ((regularSimplexMatrix d * (regularSimplexMatrix d)ᵀ) i k * ε k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [hgram, regularSimplexMatrix_mul_transpose hd]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    mul_one, mul_ite, mul_zero]
  have hsplit : ∀ i : Fin (d + 1),
      (∑ k : Fin (d + 1),
        ε i * (((if i = k then ((d + 1 : ℕ) : ℝ) / (d : ℝ) else 0) - 1 / (d : ℝ)) * ε k)) =
      (ε i * ((((d + 1 : ℕ) : ℝ) / (d : ℝ)) * ε i)) -
        ∑ k : Fin (d + 1), ε i * ((1 / (d : ℝ)) * ε k) := by
    intro i
    have hterm : ∀ k : Fin (d + 1),
        ε i * (((if i = k then ((d + 1 : ℕ) : ℝ) / (d : ℝ) else 0) - 1 / (d : ℝ)) * ε k) =
        (if i = k then ε i * ((((d + 1 : ℕ) : ℝ) / (d : ℝ)) * ε k) else 0) -
          ε i * ((1 / (d : ℝ)) * ε k) := fun k ↦ by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_sub_distrib]
  have hdiag : ∑ i : Fin (d + 1), ε i * ((((d + 1 : ℕ) : ℝ) / (d : ℝ)) * ε i) =
      (((d + 1 : ℕ) : ℝ) / (d : ℝ)) * ∑ i : Fin (d + 1), (ε i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hoff : ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), ε i * ((1 / (d : ℝ)) * ε k) =
      (1 / (d : ℝ)) * (∑ i : Fin (d + 1), ε i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiag, hoff, hε_sq]
  field_simp [hd_ne]

private lemma exists_unitBall_lebesgueFunction_ge_sign {d : ℕ} (hd : 1 ≤ d)
    (ε : Fin (d + 1) → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((∑ i : Fin (d + 1), ε i) +
        Real.sqrt (d : ℝ) *
          Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2)) /
        ((d + 1 : ℕ) : ℝ) ≤ lebesgueFunction (regularSimplexPoints d) y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn_pos
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((regularSimplexMatrix d)ᵀ *ᵥ ε)
  let y : EuclideanSpace ℝ (Fin d) := if hv : v = 0 then 0 else (‖v‖⁻¹) • v
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [y]
    split_ifs with hv
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hinner : ∑ j : Fin d, ((regularSimplexMatrix d)ᵀ *ᵥ ε) j * y.ofLp j = ‖v‖ := by
    have h1 : inner ℝ v y = ‖v‖ := by
      dsimp [y]
      split_ifs with hv
      · simp [hv]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
    simpa [v, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h1
  have hnorm_v : (d : ℝ) * ‖v‖ =
      Real.sqrt (d : ℝ) *
        Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2) := by
    have hsq := norm_sq_transpose_mulVec_sign hd ε hε
    have hdiff_nonneg :
        0 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2 := by
      have : 0 ≤ (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2) / (d : ℝ) :=
        hsq ▸ sq_nonneg ‖v‖
      exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1)
        (fun h ↦ False.elim (not_lt_of_ge h.2 hd_pos))
    have hv_eq : ‖v‖ =
        Real.sqrt ((((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2) / (d : ℝ)) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
    have hdsq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
      (Real.mul_self_sqrt (le_of_lt hd_pos)).symm
    have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    calc
      (d : ℝ) * ‖v‖
          = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) *
              (Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2) /
                Real.sqrt (d : ℝ)) := by
            rw [hv_eq, Real.sqrt_div hdiff_nonneg]
            nth_rw 1 [hdsq]
      _ = Real.sqrt (d : ℝ) *
            Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2) := by
            field_simp [hsqrt_ne]
  refine ⟨y, hy_mem, ?_⟩
  rw [lebesgueFunction_def]
  have hterm : ∀ i : Fin (d + 1),
      ε i * simplexBarycentric d y i ≤ ‖lagrangePoly (regularSimplexPoints d) i y‖ := by
    intro i
    rw [lagrangePoly_regularSimplexPoints hd i y, Real.norm_eq_abs]
    have habs : |ε i| = 1 := by
      rcases hε i with hi | hi <;> simp [hi]
    calc
      ε i * simplexBarycentric d y i
          ≤ |ε i * simplexBarycentric d y i| := le_abs_self _
      _ = |ε i| * |simplexBarycentric d y i| := abs_mul _ _
      _ = |simplexBarycentric d y i| := by rw [habs, one_mul]
  have hsum_le : ∑ i : Fin (d + 1), ε i * simplexBarycentric d y i ≤
      ∑ i : Fin (d + 1), ‖lagrangePoly (regularSimplexPoints d) i y‖ :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hsum_eq : ∑ i : Fin (d + 1), ε i * simplexBarycentric d y i =
      ((∑ i : Fin (d + 1), ε i) +
        Real.sqrt (d : ℝ) *
          Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2)) /
        ((d + 1 : ℕ) : ℝ) := by
    simp only [simplexBarycentric_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hcomm : ∑ i : Fin (d + 1), ε i * (regularSimplexMatrix d *ᵥ y.ofLp) i =
        ∑ j : Fin d, ((regularSimplexMatrix d)ᵀ *ᵥ ε) j * y.ofLp j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply]
      ring
    have hcomm' : ∑ i : Fin (d + 1),
        ε i * (((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (regularSimplexMatrix d *ᵥ y.ofLp) i) =
        ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) *
          ∑ j : Fin d, ((regularSimplexMatrix d)ᵀ *ᵥ ε) j * y.ofLp j := by
      rw [← hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomm', hinner]
    calc
      (∑ i : Fin (d + 1), ε i) * (1 / ((d + 1 : ℕ) : ℝ)) +
          ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * ‖v‖
          = ((∑ i : Fin (d + 1), ε i) + (d : ℝ) * ‖v‖) / ((d + 1 : ℕ) : ℝ) := by
            field_simp [hn_ne]
      _ = ((∑ i : Fin (d + 1), ε i) +
            Real.sqrt (d : ℝ) *
              Real.sqrt (((d + 1 : ℕ) : ℝ) ^ 2 - (∑ i : Fin (d + 1), ε i) ^ 2)) /
            ((d + 1 : ℕ) : ℝ) := by
          rw [hnorm_v]
  exact hsum_eq ▸ hsum_le

private lemma sum_sign_prefix (n m : ℕ) (hm : m ≤ n) :
    (∑ i : Fin n, if i.val < m then (1 : ℝ) else -1) = (2 * (m : ℝ) - (n : ℝ)) := by
  have hite : ∀ i : Fin n,
      (if i.val < m then (1 : ℝ) else -1) = (if i.val < m then (2 : ℝ) else 0) - 1 := fun i ↦ by
    split_ifs <;> norm_num
  simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hcount : (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = m := by
    have hbij : Finset.univ.filter (fun i : Fin n ↦ i.val < m) =
        (Finset.range m).attach.map
          { toFun := fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩
            inj' := fun a b h ↦ Subtype.ext (Fin.mk.inj h) } := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
      refine ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩, ?_⟩
      rintro ⟨⟨v, hv⟩, rfl⟩
      exact Finset.mem_range.mp hv
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hsum_ite : (∑ i : Fin n, if i.val < m then (2 : ℝ) else 0) = (m : ℝ) * 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, hcount, nsmul_eq_mul]
  rw [hsum_ite]
  ring

/-- Sharp two-sided growth bound for the degree-one Lebesgue constant of the regular simplex
on the Euclidean unit ball: `√d ≤ Λ_1(X_d; B^d) ≤ √(d + 1)` for all `1 ≤ d`. -/
theorem lebesgueConstant_unitBall_bounds {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (d : ℝ) ≤
      lebesgueConstant (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (regularSimplexPoints d) ∧
    lebesgueConstant (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        (regularSimplexPoints d) ≤
      Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  have hfejer := isFejerSet_unitBall_regularSimplexPoints hd
  refine ⟨?_, hfejer.lebesgueConstant_le_sqrt⟩
  have hn_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hbdd : BddAbove
      (lebesgueFunction (regularSimplexPoints d) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    refine ⟨Real.sqrt ((d + 1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [lebesgueFunction_def]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖lagrangePoly (regularSimplexPoints d) i y‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hle := (isFejerSet_iff_forall_sum_sq_le_one.mp hfejer).2.2 y hy
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hle))
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let ε : Fin (k + k + 1) → ℝ := fun i ↦ if i.val < k + 1 then 1 else -1
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by
      dsimp [ε]
      split_ifs <;> simp
    have hs : ∑ i : Fin (k + k + 1), ε i = 1 := by
      rw [sum_sign_prefix (k + k + 1) (k + 1) (by omega)]
      push_cast
      ring
    obtain ⟨y, hy_mem, hy_le⟩ := exists_unitBall_lebesgueFunction_ge_sign hd ε hε
    refine le_trans ?_ (hy_le.trans (le_lebesgueConstant_of_mem hbdd hy_mem))
    rw [hs]
    have hd_nonneg : (0 : ℝ) ≤ ((k + k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd_one : (1 : ℝ) ≤ ((k + k : ℕ) : ℝ) := Nat.one_le_cast.mpr hd
    have hdiff : (((k + k + 1 : ℕ) : ℝ) ^ 2 - 1 ^ 2) =
        ((k + k : ℕ) : ℝ) * (((k + k : ℕ) : ℝ) + 2) := by
      push_cast
      ring
    rw [hdiff, Real.sqrt_mul hd_nonneg, ← mul_assoc, Real.mul_self_sqrt hd_nonneg]
    rw [le_div_iff₀ hn_pos]
    have hnum : ((k + k + 1 : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hnum]
    set x : ℝ := ((k + k : ℕ) : ℝ)
    have hsqrt_x2_ge_one : 1 ≤ Real.sqrt (x + 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq_le : ((x + 1) * Real.sqrt x) ^ 2 ≤ (1 + x * Real.sqrt (x + 2)) ^ 2 := by
      calc
        ((x + 1) * Real.sqrt x) ^ 2
            = (x + 1) ^ 2 * (Real.sqrt x) ^ 2 := by ring
        _ = (x + 1) ^ 2 * x := by rw [Real.sq_sqrt hd_nonneg]
        _ = x ^ 3 + 2 * x ^ 2 + x := by ring
        _ ≤ x ^ 3 + 2 * x ^ 2 + 1 + 2 * x * 1 := by linarith
        _ ≤ x ^ 3 + 2 * x ^ 2 + 1 + 2 * x * Real.sqrt (x + 2) := by nlinarith
        _ = 1 + 2 * x * Real.sqrt (x + 2) + x ^ 2 * (x + 2) := by ring
        _ = 1 + 2 * x * Real.sqrt (x + 2) + x ^ 2 * (Real.sqrt (x + 2)) ^ 2 := by
            rw [Real.sq_sqrt (by linarith)]
        _ = (1 + x * Real.sqrt (x + 2)) ^ 2 := by ring
    rw [mul_comm]
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  · let ε : Fin (2 * k + 1 + 1) → ℝ := fun i ↦ if i.val < k + 1 then 1 else -1
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by
      dsimp [ε]
      split_ifs <;> simp
    have hs : ∑ i : Fin (2 * k + 1 + 1), ε i = 0 := by
      rw [sum_sign_prefix (2 * k + 1 + 1) (k + 1) (by omega)]
      push_cast
      ring
    obtain ⟨y, hy_mem, hy_le⟩ := exists_unitBall_lebesgueFunction_ge_sign hd ε hε
    refine le_trans ?_ (hy_le.trans (le_lebesgueConstant_of_mem hbdd hy_mem))
    simp only [hs, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_sq (le_of_lt hn_pos), mul_div_cancel_right₀ _ hn_ne, le_refl]

end FejerAndLebesgueConstant

end Papers.arxiv_2305_01699
