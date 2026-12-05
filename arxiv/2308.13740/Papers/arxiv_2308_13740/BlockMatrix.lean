module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu,
   Renming Song, "Some new results on Gaussian product inequalities", arXiv:2308.13740,
   https://arxiv.org/abs/2308.13740, DOI: https://doi.org/10.1016/j.jmaa.2023.127907. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Block Matrix Inverses, Schur Complements, and Gaussian Standardization (`arXiv:2308.13740`)

This module formalizes Subsection 2.1 (`lem_1`, `lem_2`, `lem-3`) of
`main.tex` together with the exact block-Schur tilted covariance
and determinant identities used in the proofs of Theorems 1.1 and 1.3 and Proposition 1.7 of
`arXiv:2308.13740`, as well as Gaussian bridge lemmas for `ProbabilityTheory.pearsonCorr` and
unit-variance coordinate standardization (`stdCoord`).

## Main declarations

- `Papers.arxiv_2308_13740.inv_fromBlocks₁₁` (`lem_1`, Bernstein Fact 2.8.16): block matrix
  inversion via the lower-right Schur complement `D - C * A⁻¹ * B`.
- `Papers.arxiv_2308_13740.inv_fromBlocks₂₂` (`lem_2`, Bernstein Fact 2.8.17): block matrix
  inversion via the upper-left Schur complement `A - B * D⁻¹ * C`.
- `Papers.arxiv_2308_13740.schur_posDef_of_fromBlocks_posDef₂₂` (`lem-3`) and
  `Papers.arxiv_2308_13740.schur_posDef_of_fromBlocks_posDef₁₁`: positive definiteness of the
  rank-one Schur complement `Σ₁ - vecMulVec t t` for bordered positive definite matrices.
- `Papers.arxiv_2308_13740.tilt_cov_lowerRight_diag`,
  `Papers.arxiv_2308_13740.tilt_cov_lowerRight_diag_bounds`, and
  `Papers.arxiv_2308_13740.det_one_add_two_smul_cons_zero`: tilted covariance and determinant
  identities for `T = diag(s, 0, …, 0)` (Theorem 1.1).
- `Papers.arxiv_2308_13740.tilt_cov_last_diag_eq`,
  `Papers.arxiv_2308_13740.tilt_cov_last_diag_le_one`, and
  `Papers.arxiv_2308_13740.det_one_add_two_smul_snoc_zero`: tilted last-entry variance formula,
  unit upper bound, and Sylvester determinant reduction for `T = diag(d₁, …, dₙ, 0)` (Theorem 1.3
  and Proposition 1.7).
- `Papers.arxiv_2308_13740.pearsonCorr_coord_of_hasGaussianLaw` and
  `Papers.arxiv_2308_13740.stdCoord` (with `standardizeGaussian`): Gaussian `pearsonCorr`
  formulas and unit-variance coordinate standardization for centered Gaussian random vectors.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2308_13740

/-! ### Section 1: Block Matrix Inverses and Schur Complement Positivity (Subsection 2.1) -/

section BlockPreliminaries

/-- Block matrix inversion via the lower-right Schur complement `D - C * A⁻¹ * B`
(Bernstein Fact 2.8.16; Lemma `lem_1` of `arXiv:2308.13740`). -/
theorem inv_fromBlocks₁₁ {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {C : Matrix β α ℝ} {D : Matrix β β ℝ}
    (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks
        (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹))
        (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹))
        (D - C * A⁻¹ * B)⁻¹ := by
  let : Invertible A := hA.invertible
  have hS' : IsUnit (D - C * ⅟A * B) := by
    rwa [Matrix.invOf_eq_nonsing_inv]
  let : Invertible (D - C * ⅟A * B) := hS'.invertible
  let : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₁₁Invertible A B C D
  rw [← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks A B C D),
    Matrix.invOf_fromBlocks₁₁_eq A B C D]
  simp only [Matrix.invOf_eq_nonsing_inv]

/-- Block matrix inversion via the upper-left Schur complement `A - B * D⁻¹ * C`
(Bernstein Fact 2.8.17; Lemma `lem_2` of `arXiv:2308.13740`, stated with the intended hypothesis
that `D` and `A - B * D⁻¹ * C` are invertible). -/
theorem inv_fromBlocks₂₂ {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {C : Matrix β α ℝ} {D : Matrix β β ℝ}
    (hD : IsUnit D) (hS : IsUnit (A - B * D⁻¹ * C)) :
    (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks
        (A - B * D⁻¹ * C)⁻¹
        (-((A - B * D⁻¹ * C)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹))
        (D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹) := by
  let : Invertible D := hD.invertible
  have hS' : IsUnit (A - B * ⅟D * C) := by
    rwa [Matrix.invOf_eq_nonsing_inv]
  let : Invertible (A - B * ⅟D * C) := hS'.invertible
  let : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₂₂Invertible A B C D
  rw [← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks A B C D),
    Matrix.invOf_fromBlocks₂₂_eq A B C D]
  simp only [Matrix.invOf_eq_nonsing_inv]

/-- Schur complement positivity for a lower-right unit-bordered positive definite matrix
(Lemma `lem-3` of `arXiv:2308.13740`): if `fromBlocks S₁ (col t) (row t) 1` is positive definite,
then `S₁ - vecMulVec t t` is positive definite. -/
theorem schur_posDef_of_fromBlocks_posDef₂₂ {n : ℕ}
    {S₁ : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    (h : (Matrix.fromBlocks S₁ (Matrix.replicateCol (Fin 1) t)
      (Matrix.replicateRow (Fin 1) t) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef) :
    (S₁ - Matrix.vecMulVec t t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    have hH := congr_fun (congr_fun h.isHermitian.eq (Sum.inl i)) (Sum.inl j)
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Matrix.fromBlocks_apply₁₁, star_trivial] at hH ⊢
    rw [hH, mul_comm (t j) (t i)]
  · let M := Matrix.fromBlocks S₁ (Matrix.replicateCol (Fin 1) t)
      (Matrix.replicateRow (Fin 1) t) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let y : Fin n ⊕ Fin 1 → ℝ := Sum.elim x (fun _ ↦ -(t ⬝ᵥ x))
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      ext i
      have hi := congr_fun hy0 (Sum.inl i)
      simpa [y] using hi
    have hpos : 0 < star y ⬝ᵥ (M *ᵥ y) := h.dotProduct_mulVec_pos hy
    have hval : star y ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ ((S₁ - Matrix.vecMulVec t t) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type, Fin.sum_univ_one]
      have htop : ∀ i : Fin n,
          (∑ j : Fin n, M (Sum.inl i) (Sum.inl j) * y (Sum.inl j)) +
            M (Sum.inl i) (Sum.inr 0) * y (Sum.inr 0) =
          ∑ j : Fin n, (S₁ i j - t i * t j) * x j := by
        intro i
        simp only [M, y, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.replicateCol_apply, Sum.elim_inl, Sum.elim_inr, dotProduct,
          Finset.sum_sub_distrib, sub_mul, mul_neg, Finset.mul_sum]
        rw [sub_eq_add_neg]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
      have hbot :
          (∑ j : Fin n, M (Sum.inr 0) (Sum.inl j) * y (Sum.inl j)) +
            M (Sum.inr 0) (Sum.inr 0) * y (Sum.inr 0) = 0 := by
        simp [M, y, dotProduct]
      simp_rw [htop, hbot]
      simp only [y, Sum.elim_inl, mul_zero, add_zero, Matrix.sub_apply, Matrix.vecMulVec_apply]
    rwa [hval] at hpos

/-- Symmetric upper-left unit-bordered version of Schur complement positivity: if
`fromBlocks 1 (row t) (col t) S₁` is positive definite, then `S₁ - vecMulVec t t` is positive
definite. -/
theorem schur_posDef_of_fromBlocks_posDef₁₁ {n : ℕ}
    {S₁ : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    (h : (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.replicateRow (Fin 1) t)
      (Matrix.replicateCol (Fin 1) t) S₁).PosDef) :
    (S₁ - Matrix.vecMulVec t t).PosDef := by
  have hswap := h.submatrix (Equiv.sumComm (Fin n) (Fin 1)).injective
  have heq :
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.replicateRow (Fin 1) t)
        (Matrix.replicateCol (Fin 1) t) S₁).submatrix
        (Equiv.sumComm (Fin n) (Fin 1)) (Equiv.sumComm (Fin n) (Fin 1)) =
      Matrix.fromBlocks S₁ (Matrix.replicateCol (Fin 1) t)
        (Matrix.replicateRow (Fin 1) t) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [heq] at hswap
  exact schur_posDef_of_fromBlocks_posDef₂₂ hswap

end BlockPreliminaries

/-! ### Section 2: Block-Schur Tilted Covariance and Determinant Formulas -/

section BlockTilting

private def finSuccEquivSumLeft (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv := by
    rintro (i | i)
    · fin_cases i; rfl
    · rfl
  right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

private def finSuccEquivSumRight (n : ℕ) : Fin n ⊕ Fin 1 ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (Sum.inr 0) Sum.inl
  left_inv := by
    rintro (i | i)
    · simp
    · fin_cases i; simp
  right_inv := by
    intro i
    refine Fin.lastCases ?_ ?_ i <;> simp

private lemma replicateCol_mul_replicateRow {n : ℕ} (t : Fin n → ℝ) :
    Matrix.replicateCol (Fin 1) t * Matrix.replicateRow (Fin 1) t = Matrix.vecMulVec t t := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma replicateRow_mul_mul_replicateCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) :
    Matrix.replicateRow (Fin 1) t * A * Matrix.replicateCol (Fin 1) t =
      (t ⬝ᵥ A *ᵥ t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma isUnit_smul_one_fin1 {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [hc]

private lemma inv_smul_one_fin1 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Tilted lower-right diagonal variance formula for `T = diag(s, 0, …, 0)` (Theorem 1.1 of
`arXiv:2308.13740`, equations `p-th-2-c`–`p-th-2-d`): for positive definite `S` with `S 0 0 = 1`
and `s ≥ 0`, the `(i.succ, i.succ)` entry of `(S⁻¹ + 2 • T)⁻¹` equals
`S i.succ i.succ - (1 - (1 + 2 * s)⁻¹) * (S 0 i.succ) ^ 2`. -/
theorem tilt_cov_lowerRight_diag {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef) (hS0 : S 0 0 = 1)
    {s : ℝ} (hs : 0 ≤ s) (i : Fin n) :
    (S⁻¹ + (2 : ℝ) • Matrix.diagonal (Fin.cons s (fun _ : Fin n ↦ (0 : ℝ))))⁻¹ i.succ i.succ =
      S i.succ i.succ - (1 - (1 + 2 * s)⁻¹) * (S 0 i.succ) ^ 2 := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSuccEquivSumLeft n
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (Fin.cons s (fun _ : Fin n ↦ (0 : ℝ)))
  let S₁ : Matrix (Fin n) (Fin n) ℝ := S.submatrix Fin.succ Fin.succ
  let t : Fin n → ℝ := fun j ↦ S 0 j.succ
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.replicateRow (Fin 1) t
  let C : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) t
  have hS_symm : ∀ j : Fin n, S j.succ 0 = t j := by
    intro j
    have hH := congr_fun (congr_fun hS.isHermitian.eq 0) j.succ
    simpa [Matrix.conjTranspose_apply, t] using hH
  have hS_sub : S.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) B C S₁ := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; simp [e, finSuccEquivSumLeft, hS0]
    · fin_cases a; simp [e, finSuccEquivSumLeft, B, t]
    · fin_cases b; simp [e, finSuccEquivSumLeft, C, hS_symm]
    · rfl
  have hW_pd : (S₁ - Matrix.vecMulVec t t).PosDef := by
    have hsub_pd : (S.submatrix e e).PosDef := hS.submatrix e.injective
    rw [hS_sub] at hsub_pd
    exact schur_posDef_of_fromBlocks_posDef₁₁ hsub_pd
  let W : Matrix (Fin n) (Fin n) ℝ := S₁ - Matrix.vecMulVec t t
  have hW_unit : IsUnit W := hW_pd.isUnit
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_unit
  have hCB : C * B = Matrix.vecMulVec t t := replicateCol_mul_replicateRow t
  have hS_inv :
      (S.submatrix e e)⁻¹ =
        Matrix.fromBlocks (1 + B * W⁻¹ * C) (-(B * W⁻¹)) (-(W⁻¹ * C)) W⁻¹ := by
    rw [hS_sub]
    have hschur : S₁ - C * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * B = W := by
      simp [W, hCB]
    have hinv := inv_fromBlocks₁₁ (A := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (B := B) (C := C)
      (D := S₁) isUnit_one (by rwa [hschur])
    rw [hschur] at hinv
    simpa only [inv_one, Matrix.one_mul, Matrix.mul_one] using hinv
  have hT_sub :
      T.submatrix e e =
        Matrix.fromBlocks (s • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 0 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; simp [T, e, finSuccEquivSumLeft]
    · fin_cases a; simp [T, e, finSuccEquivSumLeft, Matrix.diagonal, (Fin.succ_ne_zero b).symm]
    · fin_cases b; simp [T, e, finSuccEquivSumLeft, Matrix.diagonal, Fin.succ_ne_zero a]
    · simp [T, e, finSuccEquivSumLeft, Matrix.diagonal]
  have hsum_sub :
      (S⁻¹ + (2 : ℝ) • T).submatrix e e =
        Matrix.fromBlocks
          (1 + B * W⁻¹ * C + (2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (-(B * W⁻¹)) (-(W⁻¹ * C)) W⁻¹ := by
    change S⁻¹.submatrix e e + (2 : ℝ) • T.submatrix e e = _
    rw [← Matrix.inv_submatrix_equiv S e e, hS_inv, hT_sub]
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [mul_assoc]
    · simp
    · simp
    · simp
  have hW_inv_unit : IsUnit W⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hW_unit
  have hW_inv_inv : W⁻¹⁻¹ = W := Matrix.nonsing_inv_nonsing_inv W hW_det
  have hschur2 :
      (1 + B * W⁻¹ * C + (2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
        (-(B * W⁻¹)) * W⁻¹⁻¹ * (-(W⁻¹ * C)) =
      (1 + 2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hW_inv_inv, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    have hmid : B * W⁻¹ * W * (W⁻¹ * C) = B * W⁻¹ * C := by
      rw [Matrix.mul_assoc B W⁻¹ W, Matrix.nonsing_inv_mul W hW_det, Matrix.mul_one,
        ← Matrix.mul_assoc]
    rw [hmid]
    ext a b
    fin_cases a
    fin_cases b
    simp
    ring
  have hpos_c : (1 + 2 * s : ℝ) ≠ 0 := by linarith
  have hschur2_unit :
      IsUnit ((1 + B * W⁻¹ * C + (2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
        (-(B * W⁻¹)) * W⁻¹⁻¹ * (-(W⁻¹ * C))) := by
    rw [hschur2]
    exact isUnit_smul_one_fin1 hpos_c
  have hbig :
      ((S⁻¹ + (2 : ℝ) • T)⁻¹).submatrix e e =
        Matrix.fromBlocks
          ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (-(((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (-(B * W⁻¹)) * W))
          (-(W * (-(W⁻¹ * C)) * ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))))
          (W + W * (-(W⁻¹ * C)) * ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            (-(B * W⁻¹)) * W) := by
    rw [← Matrix.inv_submatrix_equiv (S⁻¹ + (2 : ℝ) • T) e e, hsum_sub]
    have hinv2 := inv_fromBlocks₂₂ hW_inv_unit hschur2_unit
    rw [hschur2, inv_smul_one_fin1 hpos_c, hW_inv_inv] at hinv2
    exact hinv2
  have hD_simp :
      W + W * (-(W⁻¹ * C)) * ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (-(B * W⁻¹)) * W =
      S₁ - (1 - (1 + 2 * s)⁻¹) • Matrix.vecMulVec t t := by
    have hleft : W * (-(W⁻¹ * C)) = -C := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul]
    have hright : (-(B * W⁻¹)) * W = -B := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul W hW_det, Matrix.mul_one]
    have hmid :
        W * (-(W⁻¹ * C)) * ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (-(B * W⁻¹)) * W =
        (1 + 2 * s)⁻¹ • (C * B) := by
      calc
        W * (-(W⁻¹ * C)) * ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            (-(B * W⁻¹)) * W
            = (W * (-(W⁻¹ * C))) * ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
                ((-(B * W⁻¹)) * W) := by
          simp only [Matrix.mul_assoc]
        _ = (-C) * ((1 + 2 * s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (-B) := by
          rw [hleft, hright]
        _ = (1 + 2 * s)⁻¹ • (C * B) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.neg_mul,
            Matrix.mul_neg, neg_neg]
    rw [hmid, hCB]
    ext a b
    simp only [W, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hentry := congr_fun (congr_fun hbig (Sum.inr i)) (Sum.inr i)
  simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, finSuccEquivSumLeft,
    Equiv.coe_fn_mk, Sum.elim_inr] at hentry
  rw [hD_simp] at hentry
  simpa [S₁, t, Matrix.vecMulVec_apply, sq] using hentry

/-- Unit-diagonal bounds for the tilted lower-right variances of Theorem 1.1: when `S 0 0 = 1`,
`S i.succ i.succ = 1`, and `s ≥ 0`, the tilted variance lies in `[1 - (S 0 i.succ) ^ 2, 1]`. -/
theorem tilt_cov_lowerRight_diag_bounds {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef) (hS0 : S 0 0 = 1)
    {s : ℝ} (hs : 0 ≤ s) {i : Fin n} (hSi : S i.succ i.succ = 1) :
    1 - (S 0 i.succ) ^ 2 ≤
      (S⁻¹ + (2 : ℝ) • Matrix.diagonal (Fin.cons s (fun _ : Fin n ↦ (0 : ℝ))))⁻¹ i.succ i.succ ∧
    (S⁻¹ + (2 : ℝ) • Matrix.diagonal (Fin.cons s (fun _ : Fin n ↦ (0 : ℝ))))⁻¹ i.succ i.succ ≤
      1 := by
  rw [tilt_cov_lowerRight_diag hS hS0 hs i, hSi]
  have hpos : 0 < 1 + 2 * s := by linarith
  have hinv_pos : 0 < (1 + 2 * s)⁻¹ := inv_pos.mpr hpos
  have hinv_le : (1 + 2 * s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsq : 0 ≤ (S 0 i.succ) ^ 2 := sq_nonneg _
  constructor <;> nlinarith

/-- Determinant identity for the rank-one diagonal tilt `T = diag(s, 0, …, 0)` (Theorem 1.1 of
`arXiv:2308.13740`): when `S 0 0 = 1`, `(1 + 2 • (T * S)).det = 1 + 2 * s`. -/
theorem det_one_add_two_smul_cons_zero {n : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hS0 : S 0 0 = 1) (s : ℝ) :
    (1 + (2 : ℝ) • (Matrix.diagonal (Fin.cons s (fun _ : Fin n ↦ (0 : ℝ))) * S)).det =
      1 + 2 * s := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSuccEquivSumLeft n
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    1 + (2 : ℝ) • (Matrix.diagonal (Fin.cons s (fun _ : Fin n ↦ (0 : ℝ))) * S)
  rw [← Matrix.det_submatrix_equiv_self e M]
  have hsub :
      M.submatrix e e =
        Matrix.fromBlocks
          ((1 + 2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ 2 * s * S 0 j.succ)
          0
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b
      simp [M, e, finSuccEquivSumLeft, Matrix.diagonal_mul, hS0]
    · fin_cases a
      simp [M, e, finSuccEquivSumLeft, Matrix.diagonal_mul, (Fin.succ_ne_zero b).symm, mul_assoc]
    · fin_cases b
      simp [M, e, finSuccEquivSumLeft, Matrix.diagonal_mul]
    · simp [M, e, finSuccEquivSumLeft, Matrix.diagonal_mul, Matrix.one_apply]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁]
  simp

/-- Tilted last-entry variance formula for `T = diag(d₁, …, dₙ, 0)` (Theorem 1.3 and
Proposition 1.7 of `arXiv:2308.13740`, equation `proo-th-1-c`): for positive definite `S` with
`S (Fin.last n) (Fin.last n) = 1` and strictly positive `d : Fin n → ℝ`, the last diagonal entry
of `(S⁻¹ + 2 • diag(Fin.snoc d 0))⁻¹` equals
`(1 + 2 * (t ⬝ᵥ ((diag d)⁻¹ + 2 • (S₁ - vecMulVec t t))⁻¹ *ᵥ t))⁻¹`. -/
theorem tilt_cov_last_diag_eq {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef)
    (hSlast : S (Fin.last n) (Fin.last n) = 1)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (S⁻¹ + (2 : ℝ) • Matrix.diagonal (Fin.snoc d 0))⁻¹ (Fin.last n) (Fin.last n) =
      (1 + 2 * ((fun i : Fin n ↦ S i.castSucc (Fin.last n)) ⬝ᵥ
        ((Matrix.diagonal d)⁻¹ + (2 : ℝ) • (S.submatrix Fin.castSucc Fin.castSucc -
          Matrix.vecMulVec (fun i : Fin n ↦ S i.castSucc (Fin.last n))
            (fun i : Fin n ↦ S i.castSucc (Fin.last n))))⁻¹ *ᵥ
        (fun i : Fin n ↦ S i.castSucc (Fin.last n))))⁻¹ := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSuccEquivSumRight n
  let T₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal (Fin.snoc d 0)
  let S₁ : Matrix (Fin n) (Fin n) ℝ := S.submatrix Fin.castSucc Fin.castSucc
  let t : Fin n → ℝ := fun i ↦ S i.castSucc (Fin.last n)
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) t
  let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.replicateRow (Fin 1) t
  have hS_symm : ∀ i : Fin n, S (Fin.last n) i.castSucc = t i := by
    intro i
    have hH := congr_fun (congr_fun hS.isHermitian.eq i.castSucc) (Fin.last n)
    simpa [Matrix.conjTranspose_apply, t] using hH
  have hS_sub : S.submatrix e e = Matrix.fromBlocks S₁ B C (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · fin_cases b; simp [e, finSuccEquivSumRight, B, t]
    · fin_cases a; simp [e, finSuccEquivSumRight, C, hS_symm]
    · fin_cases a; fin_cases b; simp [e, finSuccEquivSumRight, hSlast]
  let W : Matrix (Fin n) (Fin n) ℝ := S₁ - Matrix.vecMulVec t t
  have hW_pd : W.PosDef := by
    have hsub_pd : (S.submatrix e e).PosDef := hS.submatrix e.injective
    rw [hS_sub] at hsub_pd
    exact schur_posDef_of_fromBlocks_posDef₂₂ hsub_pd
  have hW_unit : IsUnit W := hW_pd.isUnit
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW_unit
  have hBC : B * C = Matrix.vecMulVec t t := replicateCol_mul_replicateRow t
  have hS_inv :
      (S.submatrix e e)⁻¹ =
        Matrix.fromBlocks W⁻¹ (-(W⁻¹ * B)) (-(C * W⁻¹)) (1 + C * W⁻¹ * B) := by
    rw [hS_sub]
    have hschur : S₁ - B * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * C = W := by
      simp [W, hBC]
    have hinv := inv_fromBlocks₂₂ (A := S₁) (B := B) (C := C)
      (D := (1 : Matrix (Fin 1) (Fin 1) ℝ)) isUnit_one (by rwa [hschur])
    rw [hschur] at hinv
    simpa only [inv_one, Matrix.one_mul, Matrix.mul_one] using hinv
  have hT_sub : T.submatrix e e = Matrix.fromBlocks T₁ 0 0 0 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [T, T₁, e, finSuccEquivSumRight, Matrix.diagonal]
    · fin_cases b
      simp [T, e, finSuccEquivSumRight, Matrix.diagonal, Fin.castSucc_ne_last]
    · fin_cases a
      simp [T, e, finSuccEquivSumRight, Matrix.diagonal, (Fin.castSucc_ne_last b).symm]
    · fin_cases a; fin_cases b
      simp [T, e, finSuccEquivSumRight, Matrix.diagonal]
  let A' : Matrix (Fin n) (Fin n) ℝ := W⁻¹ + (2 : ℝ) • T₁
  have hsum_sub :
      (S⁻¹ + (2 : ℝ) • T).submatrix e e =
        Matrix.fromBlocks A' (-(W⁻¹ * B)) (-(C * W⁻¹)) (1 + C * W⁻¹ * B) := by
    change S⁻¹.submatrix e e + (2 : ℝ) • T.submatrix e e = _
    rw [← Matrix.inv_submatrix_equiv S e e, hS_inv, hT_sub]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [A']
  have hT₁_pd : T₁.PosDef := Matrix.PosDef.diagonal hd
  have hT₁_unit : IsUnit T₁ := hT₁_pd.isUnit
  have hT₁_det : IsUnit T₁.det := (Matrix.isUnit_iff_isUnit_det T₁).mp hT₁_unit
  have hA'_pd : A'.PosDef := hW_pd.inv.add (hT₁_pd.smul (by norm_num : (0 : ℝ) < 2))
  have hA'_unit : IsUnit A' := hA'_pd.isUnit
  have hA'_det : IsUnit A'.det := (Matrix.isUnit_iff_isUnit_det A').mp hA'_unit
  let K : Matrix (Fin n) (Fin n) ℝ := T₁⁻¹ + (2 : ℝ) • W
  have hK_pd : K.PosDef := hT₁_pd.inv.add (hW_pd.smul (by norm_num : (0 : ℝ) < 2))
  have hK_eq : T₁⁻¹ * A' * W = K := by
    calc
      T₁⁻¹ * A' * W = T₁⁻¹ * (W⁻¹ + (2 : ℝ) • T₁) * W := rfl
      _ = T₁⁻¹ * (W⁻¹ * W) + (2 : ℝ) • ((T₁⁻¹ * T₁) * W) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
      _ = K := by
        rw [Matrix.nonsing_inv_mul W hW_det, Matrix.mul_one,
          Matrix.nonsing_inv_mul T₁ hT₁_det, Matrix.one_mul]
  have hK_inv : K⁻¹ = W⁻¹ * A'⁻¹ * T₁ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      K * (W⁻¹ * A'⁻¹ * T₁) = (T₁⁻¹ * A' * W) * (W⁻¹ * A'⁻¹ * T₁) := by rw [hK_eq]
      _ = T₁⁻¹ * (A' * ((W * W⁻¹) * A'⁻¹)) * T₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv W hW_det, Matrix.one_mul,
          Matrix.mul_nonsing_inv A' hA'_det, Matrix.mul_one, Matrix.nonsing_inv_mul T₁ hT₁_det]
  have hwoodbury : W⁻¹ - W⁻¹ * A'⁻¹ * W⁻¹ = (2 : ℝ) • K⁻¹ := by
    have h1 : W⁻¹ = W⁻¹ * A'⁻¹ * A' := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A' hA'_det, Matrix.mul_one]
    calc
      W⁻¹ - W⁻¹ * A'⁻¹ * W⁻¹ = W⁻¹ * A'⁻¹ * A' - W⁻¹ * A'⁻¹ * W⁻¹ := by nth_rw 1 [h1]
      _ = W⁻¹ * A'⁻¹ * (A' - W⁻¹) := by rw [Matrix.mul_sub]
      _ = W⁻¹ * A'⁻¹ * ((2 : ℝ) • T₁) := by simp [A']
      _ = (2 : ℝ) • (W⁻¹ * A'⁻¹ * T₁) := by rw [Matrix.mul_smul]
      _ = (2 : ℝ) • K⁻¹ := by rw [hK_inv]
  let q : ℝ := t ⬝ᵥ K⁻¹ *ᵥ t
  have hschur1 :
      (1 + C * W⁻¹ * B) - (-(C * W⁻¹)) * A'⁻¹ * (-(W⁻¹ * B)) =
        (1 + 2 * q) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    have hre :
        (1 + C * W⁻¹ * B) - C * W⁻¹ * A'⁻¹ * (W⁻¹ * B) =
          1 + C * (W⁻¹ - W⁻¹ * A'⁻¹ * W⁻¹) * B := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [hre, hwoodbury, Matrix.mul_smul, Matrix.smul_mul,
      replicateRow_mul_mul_replicateCol K⁻¹ t]
    ext a b
    fin_cases a
    fin_cases b
    simp [q]
  have hq_nonneg : 0 ≤ q := by
    simpa [q, star_trivial] using hK_pd.inv.posSemidef.dotProduct_mulVec_nonneg t
  have hdenom_ne : 1 + 2 * q ≠ 0 := by linarith
  have hschur1_unit :
      IsUnit ((1 + C * W⁻¹ * B) - (-(C * W⁻¹)) * A'⁻¹ * (-(W⁻¹ * B))) := by
    rw [hschur1]
    exact isUnit_smul_one_fin1 hdenom_ne
  have hbig :
      ((S⁻¹ + (2 : ℝ) • T)⁻¹).submatrix e e =
        Matrix.fromBlocks
          (A'⁻¹ + A'⁻¹ * (-(W⁻¹ * B)) * ((1 + 2 * q)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            (-(C * W⁻¹)) * A'⁻¹)
          (-(A'⁻¹ * (-(W⁻¹ * B)) * ((1 + 2 * q)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))))
          (-(((1 + 2 * q)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (-(C * W⁻¹)) * A'⁻¹))
          ((1 + 2 * q)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [← Matrix.inv_submatrix_equiv (S⁻¹ + (2 : ℝ) • T) e e, hsum_sub]
    have hinv1 := inv_fromBlocks₁₁ hA'_unit hschur1_unit
    rw [hschur1, inv_smul_one_fin1 hdenom_ne] at hinv1
    exact hinv1
  have hentry := congr_fun (congr_fun hbig (Sum.inr 0)) (Sum.inr 0)
  simpa [e, finSuccEquivSumRight, q, K, T₁, W, S₁, t] using hentry

/-- Positivity and unit upper bound for the tilted last-entry variance of Theorem 1.3 and
Proposition 1.7: `0 < S_tilt (Fin.last n) (Fin.last n) ≤ 1`. -/
theorem tilt_cov_last_diag_le_one {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef)
    (hSlast : S (Fin.last n) (Fin.last n) = 1)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    0 < (S⁻¹ + (2 : ℝ) • Matrix.diagonal (Fin.snoc d 0))⁻¹ (Fin.last n) (Fin.last n) ∧
    (S⁻¹ + (2 : ℝ) • Matrix.diagonal (Fin.snoc d 0))⁻¹ (Fin.last n) (Fin.last n) ≤ 1 := by
  rw [tilt_cov_last_diag_eq hS hSlast hd]
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSuccEquivSumRight n
  let S₁ : Matrix (Fin n) (Fin n) ℝ := S.submatrix Fin.castSucc Fin.castSucc
  let t : Fin n → ℝ := fun i ↦ S i.castSucc (Fin.last n)
  have hS_symm : ∀ i : Fin n, S (Fin.last n) i.castSucc = t i := by
    intro i
    have hH := congr_fun (congr_fun hS.isHermitian.eq i.castSucc) (Fin.last n)
    simpa [Matrix.conjTranspose_apply, t] using hH
  have hS_sub :
      S.submatrix e e =
        Matrix.fromBlocks S₁ (Matrix.replicateCol (Fin 1) t) (Matrix.replicateRow (Fin 1) t)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · fin_cases b; simp [e, finSuccEquivSumRight, t]
    · fin_cases a; simp [e, finSuccEquivSumRight, hS_symm]
    · fin_cases a; fin_cases b; simp [e, finSuccEquivSumRight, hSlast]
  have hW_pd : (S₁ - Matrix.vecMulVec t t).PosDef := by
    have hsub_pd : (S.submatrix e e).PosDef := hS.submatrix e.injective
    rw [hS_sub] at hsub_pd
    exact schur_posDef_of_fromBlocks_posDef₂₂ hsub_pd
  have hK_pd : ((Matrix.diagonal d)⁻¹ + (2 : ℝ) • (S₁ - Matrix.vecMulVec t t)).PosDef :=
    (Matrix.PosDef.diagonal hd).inv.add (hW_pd.smul (by norm_num : (0 : ℝ) < 2))
  have hq : 0 ≤ t ⬝ᵥ ((Matrix.diagonal d)⁻¹ + (2 : ℝ) • (S₁ - Matrix.vecMulVec t t))⁻¹ *ᵥ t := by
    simpa [star_trivial] using hK_pd.inv.posSemidef.dotProduct_mulVec_nonneg t
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- Sylvester determinant reduction for `T = diag(d₁, …, dₙ, 0)` (equation `proo-th-1-d` of
`arXiv:2308.13740`): for any matrix `S` and any vector `d : Fin n → ℝ`,
`(1 + 2 • (diag(Fin.snoc d 0) * S)).det = (1 + 2 • (diag d * S₁)).det`. -/
theorem det_one_add_two_smul_snoc_zero {n : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (d : Fin n → ℝ) :
    (1 + (2 : ℝ) • (Matrix.diagonal (Fin.snoc d 0) * S)).det =
      (1 + (2 : ℝ) • (Matrix.diagonal d * S.submatrix Fin.castSucc Fin.castSucc)).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSuccEquivSumRight n
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    1 + (2 : ℝ) • (Matrix.diagonal (Fin.snoc d 0) * S)
  rw [← Matrix.det_submatrix_equiv_self e M]
  have hsub :
      M.submatrix e e =
        Matrix.fromBlocks
          (1 + (2 : ℝ) • (Matrix.diagonal d * S.submatrix Fin.castSucc Fin.castSucc))
          (Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ 2 * d i * S i.castSucc (Fin.last n))
          0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · simp [M, e, finSuccEquivSumRight, Matrix.diagonal_mul, Matrix.one_apply]
    · fin_cases b
      simp [M, e, finSuccEquivSumRight, Matrix.diagonal_mul, Fin.castSucc_ne_last, mul_assoc]
    · fin_cases a
      simp [M, e, finSuccEquivSumRight, Matrix.diagonal_mul, (Fin.castSucc_ne_last b).symm]
    · fin_cases a; fin_cases b
      simp [M, e, finSuccEquivSumRight, Matrix.diagonal_mul]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

end BlockTilting

/-! ### Section 3: Correlation Coefficient and Unit-Variance Gaussian Standardization -/

section CorrelationAndStandardization

/-- Coordinate Pearson correlation of a multivariate Gaussian measure `multivariateGaussian μ S`. -/
theorem pearsonCorr_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    pearsonCorr (fun x : EuclideanSpace ℝ ι ↦ x i) (fun x ↦ x j) (multivariateGaussian μ S) =
      S i j / Real.sqrt (S i i * S j j) := by
  rw [pearsonCorr_def, covariance_eval_multivariateGaussian hS,
    variance_eval_multivariateGaussian hS, variance_eval_multivariateGaussian hS,
    Real.sqrt_mul hS.diag_nonneg]

/-- Coordinate Pearson correlation of a Gaussian random vector `X : Ω → EuclideanSpace ℝ ι`
in terms of its covariance matrix `TauCeti.covMatrix (P.map X)`. -/
theorem pearsonCorr_coord_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) (i j : ι) :
    pearsonCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P =
      TauCeti.covMatrix (P.map X) i j /
        Real.sqrt (TauCeti.covMatrix (P.map X) i i * TauCeti.covMatrix (P.map X) j j) := by
  have hm : ∀ k : ι, Measurable (fun x : EuclideanSpace ℝ ι ↦ x k) := fun _ ↦ by fun_prop
  have hcov : ∀ a b : ι,
      cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P] = TauCeti.covMatrix (P.map X) a b := by
    intro a b
    rw [TauCeti.covMatrix_apply,
      covariance_map_fun (hm a).aestronglyMeasurable (hm b).aestronglyMeasurable hX.aemeasurable]
  have hvar : ∀ a : ι, Var[fun ω ↦ X ω a; P] = TauCeti.covMatrix (P.map X) a a := by
    intro a
    rw [← hcov a a]
    exact (covariance_self ((hm a).comp_aemeasurable hX.aemeasurable)).symm
  rw [pearsonCorr_def, hcov i j, hvar i, hvar j,
    ← Real.sqrt_mul (by rw [← hvar i]; exact variance_nonneg _ P)]

/-- Coordinate Pearson correlations of a Gaussian random vector satisfy `|ρᵢⱼ| ≤ 1`. -/
theorem abs_pearsonCorr_le_one_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) (i j : ι) :
    |pearsonCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P| ≤ 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let : Fintype ι := Fintype.ofFinite ι
  have hi : MemLp (fun ω ↦ X ω i) 2 P := (hX.map (EuclideanSpace.proj i)).memLp_two
  have hj : MemLp (fun ω ↦ X ω j) 2 P := (hX.map (EuclideanSpace.proj j)).memLp_two
  exact abs_pearsonCorr_le_one hi hj

/-- Coordinate Pearson correlations of a Gaussian random vector satisfy `ρᵢⱼ² ≤ 1`. -/
theorem sq_pearsonCorr_le_one_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) (i j : ι) :
    (pearsonCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P) ^ 2 ≤ 1 := by
  have habs := abs_pearsonCorr_le_one_of_hasGaussianLaw hX i j
  rw [← sq_abs]
  nlinarith [abs_nonneg (pearsonCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P)]

/-- Unit-variance coordinate standardization of a random vector `X : Ω → EuclideanSpace ℝ ι`:
divides each coordinate `X ω i` by its standard deviation `√Var[Xᵢ; P]`. -/
noncomputable def stdCoord {Ω ι : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ X ω i / Real.sqrt Var[fun ω' ↦ X ω' i; P])

/-- Definitional unfolding of `stdCoord`. -/
theorem stdCoord_def {Ω ι : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) :
    stdCoord X P =
      fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ X ω i / Real.sqrt Var[fun ω' ↦ X ω' i; P]) :=
  rfl

/-- Coordinatewise evaluation of `stdCoord`. -/
@[simp]
theorem stdCoord_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) (ω : Ω) (i : ι) :
    stdCoord X P ω i = X ω i / Real.sqrt Var[fun ω' ↦ X ω' i; P] :=
  rfl

private noncomputable def stdScaleCLM {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.diagonal fun i : ι ↦ (Real.sqrt Var[fun ω' ↦ X ω' i; P])⁻¹)

private lemma stdCoord_eq_comp_stdScaleCLM {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (X : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) :
    stdCoord X P = stdScaleCLM X P ∘ X := by
  ext ω i
  simp only [stdCoord_apply, Function.comp_apply, stdScaleCLM,
    Matrix.toEuclideanCLM_apply_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, div_eq_inv_mul]

/-- Standardization preserves Gaussianity: if `X` has Gaussian law under `P`, then so does
`stdCoord X P`. -/
theorem hasGaussianLaw_stdCoord {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) :
    HasGaussianLaw (stdCoord X P) P := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [stdCoord_eq_comp_stdScaleCLM]
  exact hX.map (stdScaleCLM X P)

/-- Standardization preserves zero mean. -/
theorem integral_stdCoord_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) :
    ∫ ω, stdCoord X P ω ∂P = 0 := by
  classical
  rw [stdCoord_eq_comp_stdScaleCLM]
  change ∫ ω, (stdScaleCLM X P) (X ω) ∂P = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hX.integrable, hmean, map_zero]

/-- Each coordinate of `stdCoord X P` has unit variance when `0 < Var[Xᵢ; P]`. -/
theorem variance_stdCoord_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {i : ι}
    (hvar : 0 < Var[fun ω ↦ X ω i; P]) :
    Var[fun ω ↦ stdCoord X P ω i; P] = 1 := by
  have hrew :
      (fun ω ↦ stdCoord X P ω i) =
      fun ω ↦ (Real.sqrt Var[fun ω' ↦ X ω' i; P])⁻¹ * X ω i := by
    ext ω
    simp [div_eq_inv_mul]
  rw [hrew, variance_const_mul, inv_pow, Real.sq_sqrt hvar.le, inv_mul_cancel₀ hvar.ne']

/-- The covariance matrix of `stdCoord X P` is the correlation matrix of `X`. -/
theorem covMatrix_map_stdCoord_apply {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P) (i j : ι) :
    TauCeti.covMatrix (P.map (stdCoord X P)) i j =
      pearsonCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P := by
  have hstd := hasGaussianLaw_stdCoord hX
  have hm : ∀ k : ι, Measurable (fun x : EuclideanSpace ℝ ι ↦ x k) := fun _ ↦ by fun_prop
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable hstd.aemeasurable]
  simp only [stdCoord_apply, covariance_fun_div_left, covariance_fun_div_right, div_div,
    pearsonCorr_def]

/-- Recovering `X ω i` from `stdCoord X P ω i` by multiplying by the standard deviation. -/
theorem mul_stdCoord_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {i : ι}
    (hvar : 0 < Var[fun ω' ↦ X ω' i; P]) (ω : Ω) :
    Real.sqrt Var[fun ω' ↦ X ω' i; P] * stdCoord X P ω i = X ω i := by
  have hne : Real.sqrt Var[fun ω' ↦ X ω' i; P] ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  simp [stdCoord_apply, mul_div_cancel₀ _ hne]

/-- Bundled unit-variance standardization theorem for a centered Gaussian random vector `X` with
strictly positive coordinate variances. -/
theorem standardizeGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) (hvar : ∀ i : ι, 0 < Var[fun ω ↦ X ω i; P]) :
    HasGaussianLaw (stdCoord X P) P ∧
    (∫ ω, stdCoord X P ω ∂P = 0) ∧
    (∀ i : ι, Var[fun ω ↦ stdCoord X P ω i; P] = 1) ∧
    (∀ i j : ι, TauCeti.covMatrix (P.map (stdCoord X P)) i j =
      pearsonCorr (fun ω ↦ X ω i) (fun ω ↦ X ω j) P) ∧
    (∀ (ω : Ω) (i : ι), X ω i = Real.sqrt Var[fun ω' ↦ X ω' i; P] * stdCoord X P ω i) :=
  ⟨hasGaussianLaw_stdCoord hX,
   integral_stdCoord_eq_zero hX hmean,
   fun i ↦ variance_stdCoord_eq_one (hvar i),
   fun i j ↦ covMatrix_map_stdCoord_apply hX i j,
   fun ω i ↦ (mul_stdCoord_eq (hvar i) ω).symm⟩

end CorrelationAndStandardization

end Papers.arxiv_2308_13740
