module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Sun, Brian D. O. Anderson, Wei
   Chen, "A note on real similarity to a diagonal dominant matrix", arXiv:2302.11678v1,
   https://arxiv.org/abs/2302.11678. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11678.Defs

import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Special Cases: Hurwitz Metzler Matrices and Hurwitz H-Matrices (`arXiv:2302.11678`, Section 6)

This module formalizes Section 6 (Lemmas 5 and 6) of Zhiyong Sun, Brian D. O. Anderson, and Wei
Chen, *"A note on real similarity to a diagonal dominant matrix"* (`arXiv:2302.11678v1`), together
with the Section 1 spectral characterization of nonsingular M-matrices (`Hurwitz.tex:145`) and
concrete $2 \times 2$ non-vacuity and separation witnesses:

1. **Section 1 M-Matrix Spectral Equivalence (`Hurwitz.tex:145`)**:
   - `isNonsingularMMatrix_iff_isZMatrix_and_neg_isHurwitzStable`: a real square matrix `M` is a
     nonsingular M-matrix (`Matrix.IsNonsingularMMatrix`) if and only if `M` is a Z-matrix
     (`Matrix.IsZMatrix`) and `-M` is Hurwitz (`Matrix.IsHurwitzStable`), i.e., all eigenvalues of
     `M` have positive real parts.
   - `isNonsingularMMatrix_neg_iff_isMetzler_and_isHurwitzStable`: for a real square matrix `A`,
     `-A` is a nonsingular M-matrix if and only if `A` is both Metzler (`Matrix.IsMetzler`) and
     Hurwitz (`Matrix.IsHurwitzStable`).

2. **Lemma 5 (`Hurwitz.tex:386-388`, Hurwitz Metzler Matrices)**:
   - `diag_neg_of_isHurwitzStable_of_isMetzler`: every Hurwitz Metzler matrix has strictly negative
     diagonal entries.
   - `lemma_special_case_metzler`: if `A` is a real Hurwitz Metzler matrix, then `-A` is a
     nonsingular M-matrix and there exist positive diagonal matrices `K = Matrix.diagonal d` such
     that `K * A * K⁻¹` is strictly row-diagonal dominant (respectively strictly column-diagonal
     dominant) with strictly negative diagonal entries; in particular, `A` is real similar to a
     strictly diagonal dominant matrix.

3. **Lemma 6 (`Hurwitz.tex:390-392`, Hurwitz H-Matrices)**:
   - `diag_neg_of_isHurwitzStable_of_isStrictlyRowDiagDominant`: every real Hurwitz matrix that is
     strictly row-diagonal dominant has strictly negative diagonal entries, proved via a Gershgorin
     off-diagonal scaling homotopy and Rouché's theorem (`TauCeti.rouche_exists_eq_zero_iff`).
   - `diag_neg_of_isHurwitzStable_of_isHMatrix`: every real Hurwitz H-matrix has strictly negative
     diagonal entries.
   - `lemma_special_case_hMatrix`: if `A` is a real Hurwitz H-matrix, then there exist positive
     diagonal matrices `K = Matrix.diagonal d` such that `K * A * K⁻¹` is strictly row-diagonal
     dominant (respectively strictly column-diagonal dominant) with strictly negative diagonal
     entries.

4. **Concrete $2 \times 2$ Witnesses**:
   - `hurwitzMetzlerWitness` and `hurwitzHMatrixNotMetzlerWitness` witness that Lemmas 5 and 6 apply
     non-vacuously to matrices that are not already row- or column-diagonal dominant.
-/

public section

namespace Papers.arxiv_2302_11678

open Matrix Polynomial

/-! ### 1. Section 1 M-Matrix Spectral Equivalence (`Hurwitz.tex:145`) -/

section MMatrixSpectralEquivalence

private lemma perronRoot_zero_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ] :
    perronRoot (0 : Matrix κ κ ℝ) = 0 := by
  rw [perronRoot_def]
  have hspec : spectrum ℂ ((0 : Matrix κ κ ℝ).map Complex.ofReal) = ∅ := by
    ext μ; simp [Subsingleton.elim _ (1 : Matrix κ κ ℂ)]
  rw [spectralRadius_eq_of_unital, hspec]
  simp

private lemma exists_shift_nonneg_of_isZMatrix {κ : Type*} [Finite κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hZ : M.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (α • (1 : Matrix κ κ ℝ) - M).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite κ
  let α : ℝ := 1 + ∑ i : κ, max (M i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : κ, max (M i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : κ, M i i < α := fun i ↦ by
    have hle : M i i ≤ ∑ j : κ, max (M j j) 0 :=
      (le_max_left (M i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (M j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, ?_⟩
  rw [isEntrywiseNonneg_iff]
  intro i j
  change 0 ≤ α * (1 : Matrix κ κ ℝ) i j - M i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
    exact (sub_pos.mpr (hα_gt i)).le
  · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]
    exact hZ.offDiag_nonpos hij

/-- Negation interchanges Z-matrices and Metzler matrices (`Hurwitz.tex:143-144`). -/
theorem isZMatrix_neg_iff_isMetzler {ι : Type*} (A : Matrix ι ι ℝ) :
    (-A).IsZMatrix ↔ A.IsMetzler := by
  simp [Matrix.isZMatrix_iff, Matrix.isMetzler_iff]

/-- Negation interchanges Metzler matrices and Z-matrices (`Hurwitz.tex:143-144`). -/
theorem isMetzler_neg_iff_isZMatrix {ι : Type*} (M : Matrix ι ι ℝ) :
    (-M).IsMetzler ↔ M.IsZMatrix := by
  rw [← isZMatrix_neg_iff_isMetzler, neg_neg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 1 M-matrix spectral equivalence (`Hurwitz.tex:145`)**: a real square matrix `M` is a
nonsingular M-matrix (`M = α • 1 - N` with `N ≥ 0` and `perronRoot N < α`) if and only if `M` is a
Z-matrix and `-M` is Hurwitz (i.e., every eigenvalue of `M` has strictly positive real part). -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_neg_isHurwitzStable (M : Matrix ι ι ℝ) :
    M.IsNonsingularMMatrix ↔ M.IsZMatrix ∧ (-M).IsHurwitzStable := by
  constructor
  · intro hM
    refine ⟨hM.isZMatrix, ?_⟩
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv hMv
    obtain ⟨α, N, _, _, hρ, rfl⟩ := Matrix.isNonsingularMMatrix_iff.mp hM
    have hmap : ((N - α • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ)) =
        N.map Complex.ofReal - (α : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hNv : N.map Complex.ofReal *ᵥ v = (z + (α : ℂ)) • v := by
      rw [neg_sub, hmap, sub_mulVec, smul_mulVec, one_mulVec] at hMv
      rw [sub_eq_iff_eq_add.mp hMv, ← add_smul]
    have hmem : z + (α : ℂ) ∈ spectrum ℂ (N.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hNv⟩
    have hle : (‖z + (α : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (N.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le (z + (α : ℂ)) hmem le_rfl
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot N,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
    have hnorm : ‖z + (α : ℂ)‖ ≤ perronRoot N :=
      (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg N)).mp hle
    have hre : z.re + α ≤ ‖z + (α : ℂ)‖ := by
      simpa [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm (z + (α : ℂ))
    linarith
  · rintro ⟨hZ, hHur⟩
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · exact Matrix.isNonsingularMMatrix_iff.mpr ⟨1, 0, zero_le_one, Matrix.isEntrywiseNonneg_zero,
        by rw [perronRoot_zero_of_isEmpty]; exact zero_lt_one, Subsingleton.elim _ _⟩
    · obtain ⟨α, hα_pos, hN⟩ := exists_shift_nonneg_of_isZMatrix hZ
      let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - M
      obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
        Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
      have hρeq : perronRoot N = r := by
        rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      have hMv : (-M) *ᵥ v = (r - α) • v := by
        have hMN : -M = N - α • (1 : Matrix ι ι ℝ) := by simp [N]
        rw [hMN, sub_mulVec, hNv, smul_mulVec, one_mulVec, sub_smul]
      let vC : ι → ℂ := fun i ↦ (v i : ℂ)
      have hvC : vC ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hvne
        exact fun h0 ↦ hi (by simpa [vC] using congrFun h0 i)
      have hMvC : ((-M).map (algebraMap ℝ ℂ)) *ᵥ vC = ((r - α : ℝ) : ℂ) • vC := by
        ext i
        simpa [vC, Matrix.mulVec, dotProduct] using
          congrArg (algebraMap ℝ ℂ) (congrFun hMv i)
      have hre_neg := (Matrix.isHurwitzStable_iff_forall_eigenvector (-M)).mp hHur
        ((r - α : ℝ) : ℂ) vC hvC hMvC
      simp only [Complex.ofReal_re] at hre_neg
      exact Matrix.isNonsingularMMatrix_iff.mpr
        ⟨α, N, hα_pos.le, hN, by linarith, by simp [N]⟩

/-- For any real square matrix `A`, `-A` is a nonsingular M-matrix if and only if `A` is Metzler
and Hurwitz (`Hurwitz.tex:144-145, 386-387`). -/
theorem isNonsingularMMatrix_neg_iff_isMetzler_and_isHurwitzStable (A : Matrix ι ι ℝ) :
    (-A).IsNonsingularMMatrix ↔ A.IsMetzler ∧ A.IsHurwitzStable := by
  rw [isNonsingularMMatrix_iff_isZMatrix_and_neg_isHurwitzStable, neg_neg,
    isZMatrix_neg_iff_isMetzler]

end MMatrixSpectralEquivalence

/-! ### 2. Positive Diagonal Similarity Scaling for H-Matrices and Lemma 5 (Hurwitz Metzler) -/

section PositiveDiagonalScalingAndLemma5

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse of a positive diagonal matrix `Matrix.diagonal d` (`∀ i, 0 < d i`) is
`Matrix.diagonal (fun i ↦ (d i)⁻¹)`. -/
theorem inv_diagonal_of_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext i
  exact mul_inv_cancel₀ (hd i).ne'

/-- Conjugating a matrix `A` by a positive diagonal matrix `Matrix.diagonal d` (`∀ i, 0 < d i`)
preserves every diagonal entry `(Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹) i i = A i i`. -/
theorem diagonal_mul_mul_inv_diagonal_diag {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (A : Matrix ι ι ℝ) (i : ι) :
    (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹) i i = A i i := by
  simp only [inv_diagonal_of_pos hd, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_comm (d i) (A i i), mul_inv_cancel_right₀ (hd i).ne']

/-- Every diagonal matrix `Matrix.diagonal d` with positive entries `∀ i, 0 < d i` is a unit, and
`Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹` is real similar to `A`. -/
theorem isUnit_and_isSimilar_diagonal_conj {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (A : Matrix ι ι ℝ) :
    IsUnit (Matrix.diagonal d) ∧
      A.IsSimilar (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹) := by
  have hunit : IsUnit (Matrix.diagonal d) :=
    ((Matrix.isStrictlyRowDiagDominant_diagonal_iff d).mpr fun i ↦ (hd i).ne').isUnit
  exact ⟨hunit, (isSimilar_iff_exists_isUnit_mul_inv A _).mpr ⟨Matrix.diagonal d, hunit, rfl⟩⟩

/-- For any real H-matrix `A`, there exists a positive diagonal vector `d : ι → ℝ` such that
`Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹` is strictly row-diagonal dominant. -/
theorem exists_pos_diagonal_conj_isStrictlyRowDiagDominant_of_isHMatrix {A : Matrix ι ι ℝ}
    (hH : A.IsHMatrix) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsUnit (Matrix.diagonal d) ∧
      (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹).IsStrictlyRowDiagDominant := by
  obtain ⟨v, hv, hrow⟩ :=
    (Matrix.isHMatrix_iff_exists_pos_mul_diagonal_isStrictlyRowDiagDominant A).mp hH
  let d : ι → ℝ := fun i ↦ (v i)⁻¹
  have hd : ∀ i, 0 < d i := fun i ↦ inv_pos.mpr (hv i)
  refine ⟨d, hd, (isUnit_and_isSimilar_diagonal_conj hd A).1, ?_⟩
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal v := by
    rw [inv_diagonal_of_pos hd]
    congr 1
    ext i
    exact inv_inv (v i)
  rw [hinv, Matrix.mul_assoc]
  exact hrow.diagonal_mul fun i ↦ (hd i).ne'

/-- For any real H-matrix `A`, there exists a positive diagonal vector `d : ι → ℝ` such that
`Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹` is strictly column-diagonal dominant. -/
theorem exists_pos_diagonal_conj_isStrictlyColDiagDominant_of_isHMatrix {A : Matrix ι ι ℝ}
    (hH : A.IsHMatrix) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsUnit (Matrix.diagonal d) ∧
      (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹).IsStrictlyColDiagDominant := by
  obtain ⟨u, hu, hcol⟩ :=
    (Matrix.isHMatrix_iff_exists_pos_diagonal_mul_isStrictlyColDiagDominant A).mp hH
  refine ⟨u, hu, (isUnit_and_isSimilar_diagonal_conj hu A).1, ?_⟩
  rw [Matrix.isStrictlyColDiagDominant_iff_transpose]
  have hT : (Matrix.diagonal u * A * (Matrix.diagonal u)⁻¹)ᵀ =
      Matrix.diagonal (fun i ↦ (u i)⁻¹) * (Matrix.diagonal u * A)ᵀ := by
    rw [inv_diagonal_of_pos hu, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [hT]
  exact (Matrix.isStrictlyColDiagDominant_iff_transpose.mp hcol).diagonal_mul
    fun i ↦ inv_ne_zero (hu i).ne'

/-- Every real Hurwitz Metzler matrix has strictly negative diagonal entries
(`Hurwitz.tex:386-388`). -/
theorem diag_neg_of_isHurwitzStable_of_isMetzler {A : Matrix ι ι ℝ}
    (hHur : A.IsHurwitzStable) (hMetz : A.IsMetzler) (i : ι) :
    A i i < 0 := by
  have hM : (-A).IsNonsingularMMatrix :=
    (isNonsingularMMatrix_neg_iff_isMetzler_and_isHurwitzStable A).mpr ⟨hMetz, hHur⟩
  exact neg_pos.mp (hM.isPMatrix.diag_pos i)

/-- **Lemma 5 (`Hurwitz.tex:386-388`, Hurwitz Metzler special case)**: if `A` is a real Hurwitz
matrix with nonnegative off-diagonal entries (`A.IsMetzler`), then `-A` is a nonsingular M-matrix,
and there exist positive diagonal matrices `K = Matrix.diagonal d` such that `K * A * K⁻¹` is
strictly row-diagonal dominant (and likewise strictly column-diagonal dominant) with strictly
negative diagonal entries. -/
theorem lemma_special_case_metzler {A : Matrix ι ι ℝ}
    (hHur : A.IsHurwitzStable) (hMetz : A.IsMetzler) :
    (-A).IsNonsingularMMatrix ∧
      (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsUnit (Matrix.diagonal d) ∧
        (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹).IsStrictlyRowDiagDominant ∧
        ∀ i, (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹) i i < 0) ∧
      (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsUnit (Matrix.diagonal d) ∧
        (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹).IsStrictlyColDiagDominant ∧
        ∀ i, (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹) i i < 0) := by
  have hM : (-A).IsNonsingularMMatrix :=
    (isNonsingularMMatrix_neg_iff_isMetzler_and_isHurwitzStable A).mpr ⟨hMetz, hHur⟩
  have hH : A.IsHMatrix := Matrix.isHMatrix_neg_iff.mp hM.isHMatrix
  have hdiag : ∀ i, A i i < 0 := diag_neg_of_isHurwitzStable_of_isMetzler hHur hMetz
  obtain ⟨d₁, hd₁, hu₁, hrow⟩ := exists_pos_diagonal_conj_isStrictlyRowDiagDominant_of_isHMatrix hH
  obtain ⟨d₂, hd₂, hu₂, hcol⟩ := exists_pos_diagonal_conj_isStrictlyColDiagDominant_of_isHMatrix hH
  refine ⟨hM, ⟨d₁, hd₁, hu₁, hrow, fun i ↦ ?_⟩, ⟨d₂, hd₂, hu₂, hcol, fun i ↦ ?_⟩⟩
  · rw [diagonal_mul_mul_inv_diagonal_diag hd₁]
    exact hdiag i
  · rw [diagonal_mul_mul_inv_diagonal_diag hd₂]
    exact hdiag i

/-- Every real Hurwitz Metzler matrix is real similar to both a strictly row-diagonal dominant
real matrix and a strictly column-diagonal dominant real matrix (`Hurwitz.tex:386-388`). -/
theorem isRealSimilarToStrictlyDiagDominant_of_isHurwitzStable_of_isMetzler {A : Matrix ι ι ℝ}
    (hHur : A.IsHurwitzStable) (hMetz : A.IsMetzler) :
    IsRealSimilarToStrictlyRowDiagDominant A ∧
      IsRealSimilarToStrictlyColDiagDominant A ∧
      IsRealSimilarToStrictlyDiagDominant A := by
  obtain ⟨_, ⟨d₁, hd₁, _, hrow, _⟩, ⟨d₂, hd₂, _, hcol, _⟩⟩ :=
    lemma_special_case_metzler hHur hMetz
  have hsim₁ : IsRealSimilarToStrictlyRowDiagDominant A :=
    isRealSimilarToStrictlyRowDiagDominant_iff.mpr
      ⟨_, (isUnit_and_isSimilar_diagonal_conj hd₁ A).2, hrow⟩
  have hsim₂ : IsRealSimilarToStrictlyColDiagDominant A :=
    isRealSimilarToStrictlyColDiagDominant_iff.mpr
      ⟨_, (isUnit_and_isSimilar_diagonal_conj hd₂ A).2, hcol⟩
  exact ⟨hsim₁, hsim₂, (isRealSimilarToStrictlyDiagDominant_iff_or A).mpr (Or.inl hsim₁)⟩

end PositiveDiagonalScalingAndLemma5

/-! ### 3. Gershgorin Homotopy and Lemma 6 (`Hurwitz.tex:390-392`, Hurwitz H-Matrices) -/

section GershgorinHomotopyAndLemma6

open Metric

section HomotopyEntrywise

variable {ι : Type*} [DecidableEq ι]

private def gershgorinHomotopyReal (B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun r s ↦ if r = s then (B r r : ℂ) else (t : ℂ) * (B r s : ℂ)

private lemma gershgorinHomotopyReal_zero (B : Matrix ι ι ℝ) :
    gershgorinHomotopyReal B 0 = Matrix.diagonal fun r ↦ (B r r : ℂ) := by
  ext r s
  by_cases hrs : r = s <;> simp [gershgorinHomotopyReal, hrs]

private lemma gershgorinHomotopyReal_one (B : Matrix ι ι ℝ) :
    gershgorinHomotopyReal B 1 = B.map (algebraMap ℝ ℂ) := by
  ext r s
  by_cases hrs : r = s <;> simp [gershgorinHomotopyReal, hrs]

private lemma gershgorinHomotopyReal_diag (B : Matrix ι ι ℝ) (t : ℝ) (r : ι) :
    gershgorinHomotopyReal B t r r = (B r r : ℂ) := by
  simp [gershgorinHomotopyReal]

end HomotopyEntrywise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma offDiagRowSum_gershgorinHomotopyReal (B : Matrix ι ι ℝ) (t : ℝ) (r : ι) :
    (gershgorinHomotopyReal B t).offDiagRowSum r = |t| * B.offDiagRowSum r := by
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [gershgorinHomotopyReal, (Finset.mem_erase.mp hs).1.symm,
    Complex.norm_real, Real.norm_eq_abs]

private lemma continuous_eval_charpoly_gershgorinHomotopyReal (B : Matrix ι ι ℝ) :
    Continuous fun q : ℝ × ℂ ↦ (gershgorinHomotopyReal B q.1).charpoly.eval q.2 := by
  have heq : (fun q : ℝ × ℂ ↦ (gershgorinHomotopyReal B q.1).charpoly.eval q.2) =
      fun q : ℝ × ℂ ↦ (Matrix.scalar ι q.2 - gershgorinHomotopyReal B q.1).det :=
    funext fun q ↦ Matrix.eval_charpoly (gershgorinHomotopyReal B q.1) q.2
  rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun r s ↦ ?_)
  by_cases hrs : r = s
  · subst hrs
    have hentry :
        (fun q : ℝ × ℂ ↦ (Matrix.scalar ι q.2 - gershgorinHomotopyReal B q.1) r r) =
          fun q : ℝ × ℂ ↦ q.2 - (B r r : ℂ) := by
      ext q; simp [gershgorinHomotopyReal]
    exact hentry ▸ continuous_snd.sub continuous_const
  · have hentry :
        (fun q : ℝ × ℂ ↦ (Matrix.scalar ι q.2 - gershgorinHomotopyReal B q.1) r s) =
          fun q : ℝ × ℂ ↦ -((q.1 : ℂ) * (B r s : ℂ)) := by
      ext q; simp [gershgorinHomotopyReal, hrs]
    exact hentry ▸ ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).neg

private lemma exists_root_homotopy_iff {B : Matrix ι ι ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ sphere c R,
      (gershgorinHomotopyReal B t).charpoly.eval z ≠ 0) :
    (∃ z ∈ ball c R, (gershgorinHomotopyReal B 1).charpoly.eval z = 0) ↔
      ∃ z ∈ ball c R, (gershgorinHomotopyReal B 0).charpoly.eval z = 0 := by
  let f : ℝ × ℂ → ℂ := fun q ↦ (gershgorinHomotopyReal B q.1).charpoly.eval q.2
  have hf_cont : Continuous f := continuous_eval_charpoly_gershgorinHomotopyReal B
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ sphere c R
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere c R)
  have hpt_sphere : c + (R : ℂ) ∈ sphere c R := by
    rw [mem_sphere_iff_norm]
    simp [Complex.norm_real, abs_of_pos hR]
  have hK_ne : K.Nonempty := ⟨(0, c + (R : ℂ)), ⟨Set.left_mem_Icc.mpr zero_le_one, hpt_sphere⟩⟩
  obtain ⟨q₀, hq₀K, hq₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_norm.comp hf_cont).continuousOn
  set m : ℝ := ‖f q₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hne q₀.1 hq₀K.1 q₀.2 hq₀K.2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hf_cont.continuousOn) m hm_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  have hstep_lt : 1 / (N : ℝ) < δ := by simpa [N] using hN₀
  let HasZero : ℝ → Prop := fun t ↦
    ∃ z ∈ ball c R, (gershgorinHomotopyReal B t).charpoly.eval z = 0
  have hstep : ∀ k : ℕ, k < N →
      (HasZero ((k : ℝ) / N) ↔ HasZero (((k + 1 : ℕ) : ℝ) / N)) := by
    intro k hk
    set t₁ : ℝ := (k : ℝ) / N
    set t₂ : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk.le)⟩
    have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hk))⟩
    have hdist_t : dist t₁ t₂ < δ := by
      have heq : dist t₁ t₂ = 1 / (N : ℝ) := by
        rw [Real.dist_eq, show t₁ - t₂ = -(1 / (N : ℝ)) by
          dsimp [t₁, t₂]; push_cast; ring, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]
      exact heq.trans_lt hstep_lt
    refine TauCeti.rouche_exists_eq_zero_iff
      ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _))
      ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)) fun z hz ↦ ?_
    have hq₁ : (t₁, z) ∈ K := ⟨ht₁, hz⟩
    have hq₂ : (t₂, z) ∈ K := ⟨ht₂, hz⟩
    have hdist_q : dist (t₁, z) (t₂, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist_t
    have hlt_m : ‖f (t₁, z) - f (t₂, z)‖ < m := by
      simpa [dist_eq_norm] using hδ (t₁, z) hq₁ (t₂, z) hq₂ hdist_q
    exact hlt_m.trans_le (hq₀_min hq₁)
  have hind : ∀ k : ℕ, k ≤ N → (HasZero ((k : ℝ) / N) ↔ HasZero 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih => exact (hstep k (Nat.lt_of_succ_le hk)).symm.trans (ih (Nat.le_of_succ_le hk))
  have hN_eq : HasZero 1 ↔ HasZero 0 := by
    have h := hind N le_rfl
    rwa [div_self hN_pos.ne'] at h
  exact hN_eq

/-- Every real Hurwitz matrix `B` that is strictly row-diagonal dominant has strictly negative
diagonal entries (`∀ i, B i i < 0`). -/
theorem diag_neg_of_isHurwitzStable_of_isStrictlyRowDiagDominant {B : Matrix ι ι ℝ}
    (hHur : B.IsHurwitzStable) (hDom : B.IsStrictlyRowDiagDominant) (i₀ : ι) :
    B i₀ i₀ < 0 := by
  by_contra hnot_neg
  have hi₀_nonneg : 0 ≤ B i₀ i₀ := not_lt.mp hnot_neg
  let M : ℝ := 1 + ∑ i : ι, |B i i|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : ι, |B i i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (B i i)
    linarith
  have hle_M : ∀ k : ι, B k k ≤ M := fun k ↦ by
    have h1 : B k k ≤ |B k k| := le_abs_self (B k k)
    have h2 : |B k k| ≤ ∑ i : ι, |B i i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (B i i)) (Finset.mem_univ k)
    linarith
  have hmem_ball_of_nonneg : ∀ (k : ι) (z : ℂ),
      0 ≤ B k k → ‖z - (B k k : ℂ)‖ ≤ B.offDiagRowSum k → z ∈ ball (M : ℂ) M := by
    intro k z hk_nonneg hrad
    rw [mem_ball]
    have hstrict : B.offDiagRowSum k < B k k := by
      have h := Matrix.isStrictlyRowDiagDominant_iff.mp hDom k
      rwa [Real.norm_eq_abs, abs_of_nonneg hk_nonneg] at h
    have hdist_center : dist (B k k : ℂ) (M : ℂ) = M - B k k := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle_M k))]
    calc dist z (M : ℂ)
        ≤ dist z (B k k : ℂ) + dist (B k k : ℂ) (M : ℂ) := dist_triangle z (B k k : ℂ) (M : ℂ)
      _ ≤ B.offDiagRowSum k + (M - B k k) := by
          rw [dist_eq_norm, hdist_center]
          linarith
      _ < M := by linarith
  have hre_pos_of_mem_ball : ∀ z ∈ ball (M : ℂ) M, 0 < z.re := by
    intro z hz
    rw [mem_ball, dist_comm, dist_eq_norm] at hz
    have hre : M - z.re ≤ ‖(M : ℂ) - z‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm ((M : ℂ) - z)
    linarith
  have hre_nonneg_of_mem_sphere : ∀ z ∈ sphere (M : ℂ) M, 0 ≤ z.re := by
    intro z hz
    rw [mem_sphere, dist_comm, dist_eq_norm] at hz
    have hre : M - z.re ≤ ‖(M : ℂ) - z‖ := by
      simpa [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm ((M : ℂ) - z)
    linarith
  have hne_sphere : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ sphere (M : ℂ) M,
      (gershgorinHomotopyReal B t).charpoly.eval z ≠ 0 := by
    intro t ht z hz hroot
    obtain ⟨k, hk⟩ := Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly hroot
    rw [Matrix.mem_gershgorinDisc_iff, gershgorinHomotopyReal_diag,
      offDiagRowSum_gershgorinHomotopyReal, abs_of_nonneg ht.1] at hk
    have hrad : ‖z - (B k k : ℂ)‖ ≤ B.offDiagRowSum k :=
      hk.trans (mul_le_of_le_one_left (B.offDiagRowSum_nonneg k) ht.2)
    rcases lt_or_ge (B k k) 0 with hk_neg | hk_nonneg
    · have hstrict : B.offDiagRowSum k < -B k k := by
        have h := Matrix.isStrictlyRowDiagDominant_iff.mp hDom k
        rwa [Real.norm_eq_abs, abs_of_neg hk_neg] at h
      have hre_diff : z.re - B k k ≤ ‖z - (B k k : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm (z - (B k k : ℂ))
      have hz_re_neg : z.re < 0 := by linarith
      exact (not_le_of_gt hz_re_neg) (hre_nonneg_of_mem_sphere z hz)
    · have hz_ball := hmem_ball_of_nonneg k z hk_nonneg hrad
      rw [mem_ball] at hz_ball
      rw [mem_sphere] at hz
      exact hz_ball.ne hz
  have hzero0 : ∃ z ∈ ball (M : ℂ) M, (gershgorinHomotopyReal B 0).charpoly.eval z = 0 := by
    refine ⟨(B i₀ i₀ : ℂ), ?_, ?_⟩
    · refine hmem_ball_of_nonneg i₀ (B i₀ i₀ : ℂ) hi₀_nonneg ?_
      rw [sub_self, norm_zero]
      exact B.offDiagRowSum_nonneg i₀
    · rw [gershgorinHomotopyReal_zero, Matrix.charpoly_diagonal, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  obtain ⟨z, hz_ball, hz_root1⟩ := (exists_root_homotopy_iff hM_pos hne_sphere).mpr hzero0
  rw [gershgorinHomotopyReal_one, Matrix.charpoly_map] at hz_root1
  have haeval : aeval z B.charpoly = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hz_neg := Matrix.isHurwitzStable_iff.mp hHur z haeval
  exact (not_lt_of_gt (hre_pos_of_mem_ball z hz_ball)) hz_neg

/-- Every real Hurwitz matrix `B` that is strictly column-diagonal dominant has strictly negative
diagonal entries (`∀ i, B i i < 0`). -/
theorem diag_neg_of_isHurwitzStable_of_isStrictlyColDiagDominant {B : Matrix ι ι ℝ}
    (hHur : B.IsHurwitzStable) (hDom : B.IsStrictlyColDiagDominant) (i : ι) :
    B i i < 0 :=
  diag_neg_of_isHurwitzStable_of_isStrictlyRowDiagDominant
    ((isHurwitzStable_transpose_iff B).mpr hHur)
    (Matrix.isStrictlyColDiagDominant_iff_transpose.mp hDom) i

/-- Every real Hurwitz H-matrix has strictly negative diagonal entries
(`Hurwitz.tex:390-392`). -/
theorem diag_neg_of_isHurwitzStable_of_isHMatrix {A : Matrix ι ι ℝ}
    (hHur : A.IsHurwitzStable) (hH : A.IsHMatrix) (i : ι) :
    A i i < 0 := by
  obtain ⟨d, hd, _, hrow⟩ := exists_pos_diagonal_conj_isStrictlyRowDiagDominant_of_isHMatrix hH
  have hsim := (isUnit_and_isSimilar_diagonal_conj hd A).2
  have hHur_conj : (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹).IsHurwitzStable :=
    (isHurwitzStable_iff_of_isSimilar hsim).mp hHur
  have hneg := diag_neg_of_isHurwitzStable_of_isStrictlyRowDiagDominant hHur_conj hrow i
  rwa [diagonal_mul_mul_inv_diagonal_diag hd] at hneg

/-- **Lemma 6 (`Hurwitz.tex:390-392`, Hurwitz H-matrix special case)**: if `A` is a real Hurwitz
H-matrix, then there exist positive diagonal matrices `K = Matrix.diagonal d` such that
`K * A * K⁻¹` is strictly row-diagonal dominant (and likewise strictly column-diagonal dominant)
with strictly negative diagonal entries. -/
theorem lemma_special_case_hMatrix {A : Matrix ι ι ℝ}
    (hHur : A.IsHurwitzStable) (hH : A.IsHMatrix) :
    (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsUnit (Matrix.diagonal d) ∧
      (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹).IsStrictlyRowDiagDominant ∧
      ∀ i, (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹) i i < 0) ∧
    (∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ IsUnit (Matrix.diagonal d) ∧
      (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹).IsStrictlyColDiagDominant ∧
      ∀ i, (Matrix.diagonal d * A * (Matrix.diagonal d)⁻¹) i i < 0) := by
  have hdiag : ∀ i, A i i < 0 := diag_neg_of_isHurwitzStable_of_isHMatrix hHur hH
  obtain ⟨d₁, hd₁, hu₁, hrow⟩ := exists_pos_diagonal_conj_isStrictlyRowDiagDominant_of_isHMatrix hH
  obtain ⟨d₂, hd₂, hu₂, hcol⟩ := exists_pos_diagonal_conj_isStrictlyColDiagDominant_of_isHMatrix hH
  refine ⟨⟨d₁, hd₁, hu₁, hrow, fun i ↦ ?_⟩, ⟨d₂, hd₂, hu₂, hcol, fun i ↦ ?_⟩⟩
  · rw [diagonal_mul_mul_inv_diagonal_diag hd₁]
    exact hdiag i
  · rw [diagonal_mul_mul_inv_diagonal_diag hd₂]
    exact hdiag i

/-- Every real Hurwitz H-matrix is real similar to both a strictly row-diagonal dominant real
matrix and a strictly column-diagonal dominant real matrix (`Hurwitz.tex:390-392`). -/
theorem isRealSimilarToStrictlyDiagDominant_of_isHurwitzStable_of_isHMatrix {A : Matrix ι ι ℝ}
    (hHur : A.IsHurwitzStable) (hH : A.IsHMatrix) :
    IsRealSimilarToStrictlyRowDiagDominant A ∧
      IsRealSimilarToStrictlyColDiagDominant A ∧
      IsRealSimilarToStrictlyDiagDominant A := by
  obtain ⟨⟨d₁, hd₁, _, hrow, _⟩, ⟨d₂, hd₂, _, hcol, _⟩⟩ :=
    lemma_special_case_hMatrix hHur hH
  have hsim₁ : IsRealSimilarToStrictlyRowDiagDominant A :=
    isRealSimilarToStrictlyRowDiagDominant_iff.mpr
      ⟨_, (isUnit_and_isSimilar_diagonal_conj hd₁ A).2, hrow⟩
  have hsim₂ : IsRealSimilarToStrictlyColDiagDominant A :=
    isRealSimilarToStrictlyColDiagDominant_iff.mpr
      ⟨_, (isUnit_and_isSimilar_diagonal_conj hd₂ A).2, hcol⟩
  exact ⟨hsim₁, hsim₂, (isRealSimilarToStrictlyDiagDominant_iff_or A).mpr (Or.inl hsim₁)⟩

end GershgorinHomotopyAndLemma6

/-! ### 4. Concrete $2 \times 2$ Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses

/-- A concrete $2 \times 2$ Hurwitz Metzler matrix `![![-2, 3], ![1 / 2, -2]]` that is not row-
diagonal dominant (`|-2| < |3|`), witnessing non-vacuity of Lemma 5 (`Hurwitz.tex:386-388`). -/
noncomputable def hurwitzMetzlerWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2, 3], ![1 / 2, -2]]

/-- Definitional expansion of `hurwitzMetzlerWitness`. -/
theorem hurwitzMetzlerWitness_def :
    hurwitzMetzlerWitness = Matrix.of ![![-2, 3], ![1 / 2, -2]] := by
  rfl

/-- Entrywise expansion of `hurwitzMetzlerWitness`. -/
@[simp, grind =]
theorem hurwitzMetzlerWitness_apply (i j : Fin 2) :
    hurwitzMetzlerWitness i j = ![![-2, 3], ![1 / 2, -2]] i j := by
  rw [hurwitzMetzlerWitness_def]
  rfl

/-- `hurwitzMetzlerWitness` is a Metzler matrix. -/
theorem isMetzler_hurwitzMetzlerWitness : hurwitzMetzlerWitness.IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `hurwitzMetzlerWitness` is an H-matrix (`3 * (1 / 2) < 2 * 2`). -/
theorem isHMatrix_hurwitzMetzlerWitness : hurwitzMetzlerWitness.IsHMatrix := by
  rw [Matrix.isHMatrix_finTwo_iff]
  simp
  norm_num

/-- `-hurwitzMetzlerWitness` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_neg_hurwitzMetzlerWitness :
    (-hurwitzMetzlerWitness).IsNonsingularMMatrix := by
  have hZ : (-hurwitzMetzlerWitness).IsZMatrix :=
    (isZMatrix_neg_iff_isMetzler hurwitzMetzlerWitness).mpr isMetzler_hurwitzMetzlerWitness
  have hdiag : ∀ i : Fin 2, 0 ≤ (-hurwitzMetzlerWitness) i i := by
    intro i
    fin_cases i <;> simp
  exact (Matrix.isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hZ hdiag).mp
    (Matrix.isHMatrix_neg_iff.mpr isHMatrix_hurwitzMetzlerWitness)

/-- `hurwitzMetzlerWitness` is Hurwitz stable. -/
theorem isHurwitzStable_hurwitzMetzlerWitness : hurwitzMetzlerWitness.IsHurwitzStable :=
  ((isNonsingularMMatrix_neg_iff_isMetzler_and_isHurwitzStable hurwitzMetzlerWitness).mp
    isNonsingularMMatrix_neg_hurwitzMetzlerWitness).2

/-- `hurwitzMetzlerWitness` is not row-diagonal dominant (`|3| > |-2|` in row `0`). -/
theorem not_isRowDiagDominant_hurwitzMetzlerWitness :
    ¬ hurwitzMetzlerWitness.IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]
  push Not
  refine ⟨0, ?_⟩
  simp [Matrix.offDiagRowSum_def, Fin.univ_succ]
  norm_num

/-- Non-vacuity witness for Lemma 5: `hurwitzMetzlerWitness` is Hurwitz and Metzler, is not
row-diagonal dominant before scaling, and becomes strictly row- and column-diagonal dominant with
negative diagonal entries under positive diagonal similarity scaling. -/
theorem hurwitzMetzlerWitness_spec :
    hurwitzMetzlerWitness.IsHurwitzStable ∧
      hurwitzMetzlerWitness.IsMetzler ∧
      ¬ hurwitzMetzlerWitness.IsRowDiagDominant ∧
      IsRealSimilarToStrictlyDiagDominant hurwitzMetzlerWitness :=
  ⟨isHurwitzStable_hurwitzMetzlerWitness, isMetzler_hurwitzMetzlerWitness,
    not_isRowDiagDominant_hurwitzMetzlerWitness,
    (isRealSimilarToStrictlyDiagDominant_of_isHurwitzStable_of_isMetzler
      isHurwitzStable_hurwitzMetzlerWitness isMetzler_hurwitzMetzlerWitness).2.2⟩

/-- A concrete $2 \times 2$ Hurwitz H-matrix `![![-2, -3], ![-1 / 2, -2]]` with negative
off-diagonal entries (hence not Metzler) that is not row-diagonal dominant, witnessing that
Lemma 6 strictly extends Lemma 5 (`Hurwitz.tex:390-392`). -/
noncomputable def hurwitzHMatrixNotMetzlerWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2, -3], ![-1 / 2, -2]]

/-- Definitional expansion of `hurwitzHMatrixNotMetzlerWitness`. -/
theorem hurwitzHMatrixNotMetzlerWitness_def :
    hurwitzHMatrixNotMetzlerWitness = Matrix.of ![![-2, -3], ![-1 / 2, -2]] := by
  rfl

/-- Entrywise expansion of `hurwitzHMatrixNotMetzlerWitness`. -/
@[simp, grind =]
theorem hurwitzHMatrixNotMetzlerWitness_apply (i j : Fin 2) :
    hurwitzHMatrixNotMetzlerWitness i j = ![![-2, -3], ![-1 / 2, -2]] i j := by
  rw [hurwitzHMatrixNotMetzlerWitness_def]
  rfl

/-- `hurwitzHMatrixNotMetzlerWitness` is an H-matrix (`3 * (1 / 2) < 2 * 2`). -/
theorem isHMatrix_hurwitzHMatrixNotMetzlerWitness :
    hurwitzHMatrixNotMetzlerWitness.IsHMatrix := by
  rw [Matrix.isHMatrix_finTwo_iff]
  simp
  norm_num

/-- `hurwitzHMatrixNotMetzlerWitness` has the same characteristic polynomial as
`hurwitzMetzlerWitness`, and is therefore Hurwitz stable. -/
theorem isHurwitzStable_hurwitzHMatrixNotMetzlerWitness :
    hurwitzHMatrixNotMetzlerWitness.IsHurwitzStable := by
  have hchar : hurwitzHMatrixNotMetzlerWitness.charpoly = hurwitzMetzlerWitness.charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    have htr : hurwitzHMatrixNotMetzlerWitness.trace = hurwitzMetzlerWitness.trace := by
      simp [Matrix.trace, Fin.sum_univ_two]
    have hdet : hurwitzHMatrixNotMetzlerWitness.det = hurwitzMetzlerWitness.det := by
      simp [Matrix.det_fin_two]
      norm_num
    rw [htr, hdet]
  rw [Matrix.isHurwitzStable_iff, hchar, ← Matrix.isHurwitzStable_iff]
  exact isHurwitzStable_hurwitzMetzlerWitness

/-- `hurwitzHMatrixNotMetzlerWitness` is not a Metzler matrix (`A 0 1 = -3 < 0`). -/
theorem not_isMetzler_hurwitzHMatrixNotMetzlerWitness :
    ¬ hurwitzHMatrixNotMetzlerWitness.IsMetzler := by
  rw [Matrix.isMetzler_iff]
  push Not
  refine ⟨0, 1, by decide, ?_⟩
  simp

/-- `hurwitzHMatrixNotMetzlerWitness` is not row-diagonal dominant (`|-3| > |-2|` in row `0`). -/
theorem not_isRowDiagDominant_hurwitzHMatrixNotMetzlerWitness :
    ¬ hurwitzHMatrixNotMetzlerWitness.IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]
  push Not
  refine ⟨0, ?_⟩
  simp [Matrix.offDiagRowSum_def, Fin.univ_succ]
  norm_num

/-- Non-vacuity and separation witness for Lemma 6: `hurwitzHMatrixNotMetzlerWitness` is Hurwitz
and an H-matrix, is neither Metzler nor row-diagonal dominant, and is real similar via positive
diagonal scaling to a strictly diagonal dominant matrix with negative diagonal entries. -/
theorem hurwitzHMatrixNotMetzlerWitness_spec :
    hurwitzHMatrixNotMetzlerWitness.IsHurwitzStable ∧
      hurwitzHMatrixNotMetzlerWitness.IsHMatrix ∧
      ¬ hurwitzHMatrixNotMetzlerWitness.IsMetzler ∧
      ¬ hurwitzHMatrixNotMetzlerWitness.IsRowDiagDominant ∧
      IsRealSimilarToStrictlyDiagDominant hurwitzHMatrixNotMetzlerWitness :=
  ⟨isHurwitzStable_hurwitzHMatrixNotMetzlerWitness,
    isHMatrix_hurwitzHMatrixNotMetzlerWitness,
    not_isMetzler_hurwitzHMatrixNotMetzlerWitness,
    not_isRowDiagDominant_hurwitzHMatrixNotMetzlerWitness,
    (isRealSimilarToStrictlyDiagDominant_of_isHurwitzStable_of_isHMatrix
      isHurwitzStable_hurwitzHMatrixNotMetzlerWitness
      isHMatrix_hurwitzHMatrixNotMetzlerWitness).2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2302_11678
