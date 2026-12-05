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

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Eigenspace.Defective
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler

/-!
# Definitions, Notations, and Gershgorin Circles (`arXiv:2302.11678`, Sections 1, 2, 4)

This module formalizes the foundational definitions, problem formulations, and Gershgorin circle
interpretations from Sections 1, 2, and 4 of Zhiyong Sun, Brian D. O. Anderson, and Wei Chen,
*"A note on real similarity to a diagonal dominant matrix"* (`arXiv:2302.11678v1`), built on
canonical shared `PaperLib` matrix carriers:
- Hurwitz matrices: `Matrix.IsHurwitzStable` (`PaperLib.Analysis.ODE.Observability`).
- Row and column diagonal dominance (non-strict and strict): `Matrix.IsRowDiagDominant`,
  `Matrix.IsStrictlyRowDiagDominant`, `Matrix.IsColDiagDominant`,
  `Matrix.IsStrictlyColDiagDominant` (`PaperLib.LinearAlgebra.Matrix.DiagDominant`), together
  with the paper's combined row-or-column predicates `IsDiagDominant` and `IsStrictlyDiagDominant`.
- Z-matrices, Metzler matrices, M-matrices, comparison matrices, and H-matrices:
  `Matrix.IsZMatrix`, `Matrix.IsMetzler`, `Matrix.IsNonsingularMMatrix`,
  `Matrix.IsSingularMMatrix`, `Matrix.comparisonMatrix`, and `Matrix.IsHMatrix`.
- Real and complex matrix similarity to diagonally dominant matrices (Section 2):
  `Matrix.IsSimilar`, `IsRealSimilarToRowDiagDominant`,
  `IsRealSimilarToStrictlyRowDiagDominant`, `IsRealSimilarToColDiagDominant`,
  `IsRealSimilarToStrictlyColDiagDominant`, `IsRealSimilarToDiagDominant`,
  `IsRealSimilarToStrictlyDiagDominant`, `IsComplexSimilar`,
  `IsComplexSimilarToStrictlyRowDiagDominant`, `IsComplexSimilarToStrictlyColDiagDominant`, and
  `IsComplexSimilarToStrictlyDiagDominant`.
- Gershgorin circle analysis (Section 4) for $2 \times 2$ real modal blocks
  `Matrix.realModalBlock α β` and diagonally dominant matrices via `Matrix.gershgorinDisc`.

## Main declarations

- `Papers.arxiv_2302_11678.IsDiagDominant`,
  `Papers.arxiv_2302_11678.IsStrictlyDiagDominant`: row-or-column diagonal dominance (Section 1).
- `Papers.arxiv_2302_11678.IsRealSimilarToRowDiagDominant`,
  `Papers.arxiv_2302_11678.IsRealSimilarToStrictlyRowDiagDominant`,
  `Papers.arxiv_2302_11678.IsRealSimilarToDiagDominant`,
  `Papers.arxiv_2302_11678.IsRealSimilarToStrictlyDiagDominant`: real similarity to diagonal
  dominant real matrices (Section 2).
- `Papers.arxiv_2302_11678.IsComplexSimilar`,
  `Papers.arxiv_2302_11678.IsComplexSimilarToStrictlyRowDiagDominant`,
  `Papers.arxiv_2302_11678.IsComplexSimilarToStrictlyDiagDominant`: complex similarity of a real
  matrix to a complex strictly diagonal dominant matrix (Sections 3 and 5).
- `Papers.arxiv_2302_11678.isHurwitzStable_iff_of_isSimilar`,
  `Papers.arxiv_2302_11678.isHurwitzStable_transpose_iff`: invariance of
  `Matrix.IsHurwitzStable` under real similarity and matrix transposition (Section 3).
- `Papers.arxiv_2302_11678.isRowDiagDominant_realModalBlock_iff`,
  `Papers.arxiv_2302_11678.isColDiagDominant_realModalBlock_iff`,
  `Papers.arxiv_2302_11678.isStrictlyRowDiagDominant_realModalBlock_iff`,
  `Papers.arxiv_2302_11678.isStrictlyColDiagDominant_realModalBlock_iff`,
  `Papers.arxiv_2302_11678.gershgorinDisc_realModalBlock`,
  `Papers.arxiv_2302_11678.smallest_real_centered_circle_containing_conjugate_pair`: diagonal
  dominance and Section 4 Gershgorin circle properties of $B_1 = \begin{bmatrix} \alpha & \beta \\
  -\beta & \alpha \end{bmatrix}$.
-/

public section

namespace Papers.arxiv_2302_11678

open Matrix Polynomial

/-! ### 1. Combined Row-or-Column Diagonal Dominance (Section 1, `Hurwitz.tex:135-142`) -/

section DiagDominantDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [Norm R]

/-- In Section 1 (`Hurwitz.tex:141`), a square matrix `A` is called **(non-strict) diagonal
dominant** if it is either row-diagonal dominant or column-diagonal dominant. -/
def IsDiagDominant (A : Matrix n n R) : Prop :=
  A.IsRowDiagDominant ∨ A.IsColDiagDominant

/-- Definitional expansion of `IsDiagDominant`. -/
theorem isDiagDominant_def (A : Matrix n n R) :
    IsDiagDominant A ↔ A.IsRowDiagDominant ∨ A.IsColDiagDominant := Iff.rfl

/-- `IsDiagDominant A` holds iff `A.IsRowDiagDominant ∨ A.IsColDiagDominant`. -/
@[simp, grind =]
theorem isDiagDominant_iff {A : Matrix n n R} :
    IsDiagDominant A ↔ A.IsRowDiagDominant ∨ A.IsColDiagDominant := Iff.rfl

/-- Every row-diagonal dominant matrix is diagonal dominant. -/
theorem IsDiagDominant.row_of {A : Matrix n n R} (hA : A.IsRowDiagDominant) :
    IsDiagDominant A := Or.inl hA

/-- Every column-diagonal dominant matrix is diagonal dominant. -/
theorem IsDiagDominant.of_col {A : Matrix n n R} (hA : A.IsColDiagDominant) :
    IsDiagDominant A := Or.inr hA

/-- `Aᵀ` is diagonal dominant iff `A` is diagonal dominant. -/
theorem isDiagDominant_transpose_iff {A : Matrix n n R} :
    IsDiagDominant Aᵀ ↔ IsDiagDominant A := by
  rw [isDiagDominant_iff, isDiagDominant_iff, ← isColDiagDominant_iff_transpose,
    isColDiagDominant_iff_transpose (A := Aᵀ), Matrix.transpose_transpose, or_comm]

/-- In Section 1 (`Hurwitz.tex:138-142`), a square matrix `A` is **strictly diagonal dominant**
if it is either strictly row-diagonal dominant or strictly column-diagonal dominant. -/
def IsStrictlyDiagDominant (A : Matrix n n R) : Prop :=
  A.IsStrictlyRowDiagDominant ∨ A.IsStrictlyColDiagDominant

/-- Definitional expansion of `IsStrictlyDiagDominant`. -/
theorem isStrictlyDiagDominant_def (A : Matrix n n R) :
    IsStrictlyDiagDominant A ↔ A.IsStrictlyRowDiagDominant ∨ A.IsStrictlyColDiagDominant :=
  Iff.rfl

/-- `IsStrictlyDiagDominant A` holds iff
`A.IsStrictlyRowDiagDominant ∨ A.IsStrictlyColDiagDominant`. -/
@[simp, grind =]
theorem isStrictlyDiagDominant_iff {A : Matrix n n R} :
    IsStrictlyDiagDominant A ↔ A.IsStrictlyRowDiagDominant ∨ A.IsStrictlyColDiagDominant :=
  Iff.rfl

/-- Every strictly row-diagonal dominant matrix is strictly diagonal dominant. -/
theorem IsStrictlyDiagDominant.row_of {A : Matrix n n R} (hA : A.IsStrictlyRowDiagDominant) :
    IsStrictlyDiagDominant A := Or.inl hA

/-- Every strictly column-diagonal dominant matrix is strictly diagonal dominant. -/
theorem IsStrictlyDiagDominant.of_col {A : Matrix n n R} (hA : A.IsStrictlyColDiagDominant) :
    IsStrictlyDiagDominant A := Or.inr hA

/-- Every strictly diagonal dominant matrix is non-strictly diagonal dominant. -/
theorem IsStrictlyDiagDominant.isDiagDominant {A : Matrix n n R}
    (hA : IsStrictlyDiagDominant A) : IsDiagDominant A := by
  rcases hA with hrow | hcol
  · exact Or.inl hrow.isRowDiagDominant
  · exact Or.inr hcol.isColDiagDominant

/-- `Aᵀ` is strictly diagonal dominant iff `A` is strictly diagonal dominant. -/
theorem isStrictlyDiagDominant_transpose_iff {A : Matrix n n R} :
    IsStrictlyDiagDominant Aᵀ ↔ IsStrictlyDiagDominant A := by
  rw [isStrictlyDiagDominant_iff, isStrictlyDiagDominant_iff,
    ← isStrictlyColDiagDominant_iff_transpose,
    isStrictlyColDiagDominant_iff_transpose (A := Aᵀ), Matrix.transpose_transpose, or_comm]

end DiagDominantDefs

/-! ### 2. Real and Complex Similarity to Diagonal Dominant Matrices (Section 2) -/

section SimilarityPredicates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `A` is real similar to a real matrix `B` iff there exists an invertible
real matrix `P` such that `B = P * A * P⁻¹` (`Hurwitz.tex:169`), which coincides with the
canonical predicate `Matrix.IsSimilar A B`. -/
theorem isSimilar_iff_exists_isUnit_mul_inv (A B : Matrix n n ℝ) :
    A.IsSimilar B ↔ ∃ P : Matrix n n ℝ, IsUnit P ∧ B = P * A * P⁻¹ := by
  rw [Matrix.isSimilar_iff]
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.val, P.isUnit, ?_⟩
    rw [Matrix.inv_eq_right_inv P.val_inv]
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨u, rfl⟩ := hP
    refine ⟨u, ?_⟩
    rw [Matrix.inv_eq_right_inv u.val_inv]

/-- `A` is real similar to a (non-strict) row-diagonal dominant real matrix `B`. -/
def IsRealSimilarToRowDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsRowDiagDominant

/-- Definitional expansion of `IsRealSimilarToRowDiagDominant`. -/
theorem isRealSimilarToRowDiagDominant_def (A : Matrix n n ℝ) :
    IsRealSimilarToRowDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsRowDiagDominant := Iff.rfl

/-- `IsRealSimilarToRowDiagDominant A` holds iff `∃ B, A.IsSimilar B ∧ B.IsRowDiagDominant`. -/
@[simp, grind =]
theorem isRealSimilarToRowDiagDominant_iff {A : Matrix n n ℝ} :
    IsRealSimilarToRowDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsRowDiagDominant := Iff.rfl

/-- `A` is real similar to a strictly row-diagonal dominant real matrix `B`. -/
def IsRealSimilarToStrictlyRowDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsStrictlyRowDiagDominant

/-- Definitional expansion of `IsRealSimilarToStrictlyRowDiagDominant`. -/
theorem isRealSimilarToStrictlyRowDiagDominant_def (A : Matrix n n ℝ) :
    IsRealSimilarToStrictlyRowDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsStrictlyRowDiagDominant := Iff.rfl

/-- `IsRealSimilarToStrictlyRowDiagDominant A` holds iff
`∃ B, A.IsSimilar B ∧ B.IsStrictlyRowDiagDominant`. -/
@[simp, grind =]
theorem isRealSimilarToStrictlyRowDiagDominant_iff {A : Matrix n n ℝ} :
    IsRealSimilarToStrictlyRowDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsStrictlyRowDiagDominant := Iff.rfl

/-- `A` is real similar to a (non-strict) column-diagonal dominant real matrix `B`. -/
def IsRealSimilarToColDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsColDiagDominant

/-- Definitional expansion of `IsRealSimilarToColDiagDominant`. -/
theorem isRealSimilarToColDiagDominant_def (A : Matrix n n ℝ) :
    IsRealSimilarToColDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsColDiagDominant := Iff.rfl

/-- `IsRealSimilarToColDiagDominant A` holds iff `∃ B, A.IsSimilar B ∧ B.IsColDiagDominant`. -/
@[simp, grind =]
theorem isRealSimilarToColDiagDominant_iff {A : Matrix n n ℝ} :
    IsRealSimilarToColDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsColDiagDominant := Iff.rfl

/-- `A` is real similar to a strictly column-diagonal dominant real matrix `B`. -/
def IsRealSimilarToStrictlyColDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsStrictlyColDiagDominant

/-- Definitional expansion of `IsRealSimilarToStrictlyColDiagDominant`. -/
theorem isRealSimilarToStrictlyColDiagDominant_def (A : Matrix n n ℝ) :
    IsRealSimilarToStrictlyColDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsStrictlyColDiagDominant := Iff.rfl

/-- `IsRealSimilarToStrictlyColDiagDominant A` holds iff
`∃ B, A.IsSimilar B ∧ B.IsStrictlyColDiagDominant`. -/
@[simp, grind =]
theorem isRealSimilarToStrictlyColDiagDominant_iff {A : Matrix n n ℝ} :
    IsRealSimilarToStrictlyColDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ B.IsStrictlyColDiagDominant := Iff.rfl

/-- `A` is real similar to a (row or column) diagonal dominant real matrix `B`. -/
def IsRealSimilarToDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ IsDiagDominant B

/-- Definitional expansion of `IsRealSimilarToDiagDominant`. -/
theorem isRealSimilarToDiagDominant_def (A : Matrix n n ℝ) :
    IsRealSimilarToDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ IsDiagDominant B := Iff.rfl

/-- `IsRealSimilarToDiagDominant A` holds iff `∃ B, A.IsSimilar B ∧ IsDiagDominant B`. -/
@[simp, grind =]
theorem isRealSimilarToDiagDominant_iff {A : Matrix n n ℝ} :
    IsRealSimilarToDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ IsDiagDominant B := Iff.rfl

/-- `A` is real similar to a diagonal dominant matrix iff it is real similar to a row-diagonal
dominant matrix or a column-diagonal dominant matrix. -/
theorem isRealSimilarToDiagDominant_iff_or (A : Matrix n n ℝ) :
    IsRealSimilarToDiagDominant A ↔
      IsRealSimilarToRowDiagDominant A ∨ IsRealSimilarToColDiagDominant A := by
  simp only [isRealSimilarToDiagDominant_iff, isRealSimilarToRowDiagDominant_iff,
    isRealSimilarToColDiagDominant_iff, isDiagDominant_iff, and_or_left, exists_or]

/-- `A` is real similar to a strictly (row or column) diagonal dominant real matrix `B`. -/
def IsRealSimilarToStrictlyDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ IsStrictlyDiagDominant B

/-- Definitional expansion of `IsRealSimilarToStrictlyDiagDominant`. -/
theorem isRealSimilarToStrictlyDiagDominant_def (A : Matrix n n ℝ) :
    IsRealSimilarToStrictlyDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ IsStrictlyDiagDominant B := Iff.rfl

/-- `IsRealSimilarToStrictlyDiagDominant A` holds iff
`∃ B, A.IsSimilar B ∧ IsStrictlyDiagDominant B`. -/
@[simp, grind =]
theorem isRealSimilarToStrictlyDiagDominant_iff {A : Matrix n n ℝ} :
    IsRealSimilarToStrictlyDiagDominant A ↔
      ∃ B : Matrix n n ℝ, A.IsSimilar B ∧ IsStrictlyDiagDominant B := Iff.rfl

/-- `A` is real similar to a strictly diagonal dominant matrix iff it is real similar to a
strictly row-diagonal dominant matrix or a strictly column-diagonal dominant matrix. -/
theorem isRealSimilarToStrictlyDiagDominant_iff_or (A : Matrix n n ℝ) :
    IsRealSimilarToStrictlyDiagDominant A ↔
      IsRealSimilarToStrictlyRowDiagDominant A ∨ IsRealSimilarToStrictlyColDiagDominant A := by
  simp only [isRealSimilarToStrictlyDiagDominant_iff, isRealSimilarToStrictlyRowDiagDominant_iff,
    isRealSimilarToStrictlyColDiagDominant_iff, isStrictlyDiagDominant_iff, and_or_left, exists_or]

/-- Every matrix real similar to a strictly diagonal dominant matrix is real similar to a
non-strictly diagonal dominant matrix. -/
theorem IsRealSimilarToStrictlyDiagDominant.isRealSimilarToDiagDominant {A : Matrix n n ℝ}
    (hA : IsRealSimilarToStrictlyDiagDominant A) : IsRealSimilarToDiagDominant A := by
  rcases hA with ⟨B, hAB, hB⟩
  exact ⟨B, hAB, hB.isDiagDominant⟩

/-- A real matrix `A` is **complex similar** to a complex matrix `B` (`Hurwitz.tex:289-291`) if
`A.map (algebraMap ℝ ℂ)` is similar to `B` over `ℂ`. -/
def IsComplexSimilar (A : Matrix n n ℝ) (B : Matrix n n ℂ) : Prop :=
  (A.map (algebraMap ℝ ℂ)).IsSimilar B

/-- Definitional expansion of `IsComplexSimilar`. -/
theorem isComplexSimilar_def (A : Matrix n n ℝ) (B : Matrix n n ℂ) :
    IsComplexSimilar A B ↔ (A.map (algebraMap ℝ ℂ)).IsSimilar B := Iff.rfl

/-- `IsComplexSimilar A B` holds iff `(A.map (algebraMap ℝ ℂ)).IsSimilar B`. -/
@[simp, grind =]
theorem isComplexSimilar_iff {A : Matrix n n ℝ} {B : Matrix n n ℂ} :
    IsComplexSimilar A B ↔ (A.map (algebraMap ℝ ℂ)).IsSimilar B := Iff.rfl

/-- Real similarity between real matrices `A` and `B` implies complex similarity between `A` and
`B.map (algebraMap ℝ ℂ)`. -/
theorem isComplexSimilar_of_isSimilar {A B : Matrix n n ℝ} (h : A.IsSimilar B) :
    IsComplexSimilar A (B.map (algebraMap ℝ ℂ)) := by
  rcases h with ⟨P, rfl⟩
  refine ⟨Units.map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom P, ?_⟩
  change (RingHom.mapMatrix (algebraMap ℝ ℂ)) P.val *
      (RingHom.mapMatrix (algebraMap ℝ ℂ)) A *
      (RingHom.mapMatrix (algebraMap ℝ ℂ)) P.inv =
    (RingHom.mapMatrix (algebraMap ℝ ℂ)) (P.val * A * P.inv)
  rw [← map_mul, ← map_mul]

/-- If `A` is real similar to `B` and `B` is complex similar to `C`, then `A` is complex similar
to `C`. -/
theorem IsComplexSimilar.of_isSimilar_left {A B : Matrix n n ℝ} {C : Matrix n n ℂ}
    (hAB : A.IsSimilar B) (hBC : IsComplexSimilar B C) : IsComplexSimilar A C :=
  (isComplexSimilar_of_isSimilar hAB).trans hBC

/-- `A` is complex similar to a strictly row-diagonal dominant complex matrix `B`. -/
def IsComplexSimilarToStrictlyRowDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ B.IsStrictlyRowDiagDominant

/-- Definitional expansion of `IsComplexSimilarToStrictlyRowDiagDominant`. -/
theorem isComplexSimilarToStrictlyRowDiagDominant_def (A : Matrix n n ℝ) :
    IsComplexSimilarToStrictlyRowDiagDominant A ↔
      ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ B.IsStrictlyRowDiagDominant := Iff.rfl

/-- `IsComplexSimilarToStrictlyRowDiagDominant A` holds iff
`∃ B, IsComplexSimilar A B ∧ B.IsStrictlyRowDiagDominant`. -/
@[simp, grind =]
theorem isComplexSimilarToStrictlyRowDiagDominant_iff {A : Matrix n n ℝ} :
    IsComplexSimilarToStrictlyRowDiagDominant A ↔
      ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ B.IsStrictlyRowDiagDominant := Iff.rfl

/-- `A` is complex similar to a strictly column-diagonal dominant complex matrix `B`. -/
def IsComplexSimilarToStrictlyColDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ B.IsStrictlyColDiagDominant

/-- Definitional expansion of `IsComplexSimilarToStrictlyColDiagDominant`. -/
theorem isComplexSimilarToStrictlyColDiagDominant_def (A : Matrix n n ℝ) :
    IsComplexSimilarToStrictlyColDiagDominant A ↔
      ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ B.IsStrictlyColDiagDominant := Iff.rfl

/-- `IsComplexSimilarToStrictlyColDiagDominant A` holds iff
`∃ B, IsComplexSimilar A B ∧ B.IsStrictlyColDiagDominant`. -/
@[simp, grind =]
theorem isComplexSimilarToStrictlyColDiagDominant_iff {A : Matrix n n ℝ} :
    IsComplexSimilarToStrictlyColDiagDominant A ↔
      ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ B.IsStrictlyColDiagDominant := Iff.rfl

/-- `A` is complex similar to a strictly (row or column) diagonal dominant complex matrix `B`. -/
def IsComplexSimilarToStrictlyDiagDominant (A : Matrix n n ℝ) : Prop :=
  ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ IsStrictlyDiagDominant B

/-- Definitional expansion of `IsComplexSimilarToStrictlyDiagDominant`. -/
theorem isComplexSimilarToStrictlyDiagDominant_def (A : Matrix n n ℝ) :
    IsComplexSimilarToStrictlyDiagDominant A ↔
      ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ IsStrictlyDiagDominant B := Iff.rfl

/-- `IsComplexSimilarToStrictlyDiagDominant A` holds iff
`∃ B, IsComplexSimilar A B ∧ IsStrictlyDiagDominant B`. -/
@[simp, grind =]
theorem isComplexSimilarToStrictlyDiagDominant_iff {A : Matrix n n ℝ} :
    IsComplexSimilarToStrictlyDiagDominant A ↔
      ∃ B : Matrix n n ℂ, IsComplexSimilar A B ∧ IsStrictlyDiagDominant B := Iff.rfl

end SimilarityPredicates

/-! ### 3. Hurwitz Matrix Properties and Transpose Duality (Sections 1 & 3, Remark 1) -/

section HurwitzAndTranspose

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real similarity preserves the Hurwitz property `Matrix.IsHurwitzStable`. -/
theorem isHurwitzStable_iff_of_isSimilar {A B : Matrix n n ℝ} (h : A.IsSimilar B) :
    A.IsHurwitzStable ↔ B.IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, h.charpoly_eq]

/-- `Aᵀ` is Hurwitz iff `A` is Hurwitz. -/
theorem isHurwitzStable_transpose_iff (A : Matrix n n ℝ) :
    Aᵀ.IsHurwitzStable ↔ A.IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, Matrix.charpoly_transpose]

/-- Every real Hurwitz matrix has nonzero determinant. -/
theorem det_ne_zero_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    A.det ≠ 0 := by
  intro hdet
  have heval0 : A.charpoly.eval 0 = 0 := by
    rw [Matrix.eval_charpoly]
    simp only [Matrix.scalar_apply, Matrix.diagonal_zero, zero_sub, Matrix.det_neg, hdet, mul_zero]
  have haeval0 : aeval (0 : ℂ) A.charpoly = 0 := by
    have hmap : aeval (0 : ℂ) A.charpoly = algebraMap ℝ ℂ (A.charpoly.eval 0) := by
      simpa using Polynomial.aeval_algebraMap_apply ℂ (0 : ℝ) A.charpoly
    rw [hmap, heval0, map_zero]
  have hlt := (Matrix.isHurwitzStable_iff.mp hA) 0 haeval0
  simp at hlt

/-- Every real Hurwitz matrix is non-singular (`IsUnit A`). -/
theorem isUnit_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (det_ne_zero_of_isHurwitzStable hA))

/-- If `A` is similar to `B`, then `Aᵀ` is similar to `Bᵀ`. -/
theorem isSimilar_transpose {R : Type*} [CommRing R] {A B : Matrix n n R} (h : A.IsSimilar B) :
    Aᵀ.IsSimilar Bᵀ := by
  rcases h with ⟨P, rfl⟩
  let PT : (Matrix n n R)ˣ :=
    { val := P.invᵀ
      inv := P.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, P.val_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one] }
  refine ⟨PT, ?_⟩
  dsimp [PT]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Remark 1 duality (`Hurwitz.tex:307-309`)**: if a real matrix `A` is real similar to `Aᵀ`,
then `A` is real similar to a row-diagonal dominant matrix iff `A` is real similar to a
column-diagonal dominant matrix. -/
theorem isRealSimilarToRowDiagDominant_iff_col_of_isSimilar_transpose {A : Matrix n n ℝ}
    (hAT : A.IsSimilar Aᵀ) :
    IsRealSimilarToRowDiagDominant A ↔ IsRealSimilarToColDiagDominant A := by
  constructor
  · rintro ⟨B, hAB, hBrow⟩
    exact ⟨Bᵀ, hAT.trans (isSimilar_transpose hAB), isColDiagDominant_iff_transpose.mpr hBrow⟩
  · rintro ⟨B, hAB, hBcol⟩
    exact ⟨Bᵀ, hAT.trans (isSimilar_transpose hAB), isColDiagDominant_iff_transpose.mp hBcol⟩

/-- **Remark 1 strict duality (`Hurwitz.tex:307-309`)**: if a real matrix `A` is real similar to
`Aᵀ`, then `A` is real similar to a strictly row-diagonal dominant matrix iff `A` is real similar
to a strictly column-diagonal dominant matrix. -/
theorem isRealSimilarToStrictlyRowDiagDominant_iff_col_of_isSimilar_transpose {A : Matrix n n ℝ}
    (hAT : A.IsSimilar Aᵀ) :
    IsRealSimilarToStrictlyRowDiagDominant A ↔ IsRealSimilarToStrictlyColDiagDominant A := by
  constructor
  · rintro ⟨B, hAB, hBrow⟩
    exact ⟨Bᵀ, hAT.trans (isSimilar_transpose hAB),
      isStrictlyColDiagDominant_iff_transpose.mpr hBrow⟩
  · rintro ⟨B, hAB, hBcol⟩
    exact ⟨Bᵀ, hAT.trans (isSimilar_transpose hAB),
      isStrictlyColDiagDominant_iff_transpose.mp hBcol⟩

end HurwitzAndTranspose

/-! ### 4. The $2 \times 2$ Real Modal Block $B_1$ and Section 4 Gershgorin Circles -/

section ModalBlockAndGershgorin

/-- Off-diagonal row sum of `Matrix.realModalBlock α β` at row `i : Fin 2` equals `|β|`. -/
theorem offDiagRowSum_realModalBlock (α β : ℝ) (i : Fin 2) :
    (Matrix.realModalBlock α β).offDiagRowSum i = |β| := by
  fin_cases i <;>
    simp [Matrix.offDiagRowSum_def, Fin.univ_succ]

/-- Off-diagonal column sum of `Matrix.realModalBlock α β` at column `j : Fin 2` equals `|β|`. -/
theorem offDiagColSum_realModalBlock (α β : ℝ) (j : Fin 2) :
    (Matrix.realModalBlock α β).offDiagColSum j = |β| := by
  fin_cases j <;>
    simp [Matrix.offDiagColSum_def, Fin.univ_succ]

/-- Diagonal entry of `Matrix.realModalBlock α β` at `(i, i)` equals `α`. -/
theorem realModalBlock_diag (α β : ℝ) (i : Fin 2) :
    Matrix.realModalBlock α β i i = α := by
  fin_cases i <;> rfl

/-- Trace of `Matrix.realModalBlock α β` equals `2 * α`. -/
theorem trace_realModalBlock (α β : ℝ) :
    (Matrix.realModalBlock α β).trace = 2 * α := by
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Characteristic polynomial of `Matrix.realModalBlock α β` is `(X - C α) ^ 2 + C (β ^ 2)`. -/
theorem charpoly_realModalBlock (α β : ℝ) :
    (Matrix.realModalBlock α β).charpoly = (X - C α) ^ 2 + C (β ^ 2) := by
  rw [Matrix.charpoly_fin_two, trace_realModalBlock, Matrix.det_realModalBlock]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- `Matrix.realModalBlock α β` is row-diagonal dominant iff `|β| ≤ |α|`. -/
theorem isRowDiagDominant_realModalBlock_iff (α β : ℝ) :
    (Matrix.realModalBlock α β).IsRowDiagDominant ↔ |β| ≤ |α| := by
  simp [Matrix.isRowDiagDominant_iff, offDiagRowSum_realModalBlock]

/-- `Matrix.realModalBlock α β` is column-diagonal dominant iff `|β| ≤ |α|`. -/
theorem isColDiagDominant_realModalBlock_iff (α β : ℝ) :
    (Matrix.realModalBlock α β).IsColDiagDominant ↔ |β| ≤ |α| := by
  simp [Matrix.isColDiagDominant_iff, offDiagColSum_realModalBlock]

/-- `Matrix.realModalBlock α β` is diagonal dominant iff `|β| ≤ |α|`. -/
theorem isDiagDominant_realModalBlock_iff (α β : ℝ) :
    IsDiagDominant (Matrix.realModalBlock α β) ↔ |β| ≤ |α| := by
  simp [isDiagDominant_iff, isRowDiagDominant_realModalBlock_iff,
    isColDiagDominant_realModalBlock_iff]

/-- `Matrix.realModalBlock α β` is strictly row-diagonal dominant iff `|β| < |α|`. -/
theorem isStrictlyRowDiagDominant_realModalBlock_iff (α β : ℝ) :
    (Matrix.realModalBlock α β).IsStrictlyRowDiagDominant ↔ |β| < |α| := by
  simp [Matrix.isStrictlyRowDiagDominant_iff, offDiagRowSum_realModalBlock]

/-- `Matrix.realModalBlock α β` is strictly column-diagonal dominant iff `|β| < |α|`. -/
theorem isStrictlyColDiagDominant_realModalBlock_iff (α β : ℝ) :
    (Matrix.realModalBlock α β).IsStrictlyColDiagDominant ↔ |β| < |α| := by
  simp [Matrix.isStrictlyColDiagDominant_iff, offDiagColSum_realModalBlock]

/-- `Matrix.realModalBlock α β` is strictly diagonal dominant iff `|β| < |α|`. -/
theorem isStrictlyDiagDominant_realModalBlock_iff (α β : ℝ) :
    IsStrictlyDiagDominant (Matrix.realModalBlock α β) ↔ |β| < |α| := by
  simp [isStrictlyDiagDominant_iff, isStrictlyRowDiagDominant_realModalBlock_iff,
    isStrictlyColDiagDominant_realModalBlock_iff]

/-- **Section 4 Gershgorin circle property (`Hurwitz.tex:313`)**: for any strictly row-diagonal
dominant matrix `B`, no Gershgorin row disc of `B` contains the origin `0`. -/
theorem zero_notMem_gershgorinDisc_of_isStrictlyRowDiagDominant
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {B : Matrix n n 𝕜}
    (hB : B.IsStrictlyRowDiagDominant) (i : n) :
    (0 : 𝕜) ∉ B.gershgorinDisc i := by
  rw [Matrix.mem_gershgorinDisc_iff, zero_sub, norm_neg]
  exact not_le_of_gt (Matrix.isStrictlyRowDiagDominant_iff.mp hB i)

/-- **Section 4 Gershgorin circle of `B₁` (`Hurwitz.tex:315`)**: each row Gershgorin disc of the
complexified modal matrix `Matrix.realModalBlock α β` is the closed disc in `ℂ` centered at
`(α : ℂ)` on the real axis with radius `|β|`. -/
theorem gershgorinDisc_realModalBlock (α β : ℝ) (i : Fin 2) :
    ((Matrix.realModalBlock α β).map (algebraMap ℝ ℂ)).gershgorinDisc i =
      Metric.closedBall (α : ℂ) |β| := by
  rw [Matrix.gershgorinDisc_def]
  congr 1
  · fin_cases i <;> rfl
  · fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.univ_succ, Complex.norm_real]

/-- **Section 4 smallest real-centered Gershgorin circle (`Hurwitz.tex:315`)**: any closed disc in
`ℂ` with center `(c : ℂ)` on the real line (`c : ℝ`) and radius `r : ℝ` that contains the complex
eigenvalue `(α : ℂ) + (β : ℂ) * Complex.I` has radius at least `|β|`, with `(α : ℂ) ± (β : ℂ) * I`
both contained in `Metric.closedBall (α : ℂ) |β|`; furthermore, when `|α| < |β|`, the disc
`Metric.closedBall (α : ℂ) |β|` strictly encircles the origin `0` (`‖(0 : ℂ) - (α : ℂ)‖ < |β|`). -/
theorem smallest_real_centered_circle_containing_conjugate_pair (α β : ℝ) :
    ((α : ℂ) + (β : ℂ) * Complex.I ∈ Metric.closedBall (α : ℂ) |β| ∧
      (α : ℂ) - (β : ℂ) * Complex.I ∈ Metric.closedBall (α : ℂ) |β|) ∧
    (∀ c r : ℝ, (α : ℂ) + (β : ℂ) * Complex.I ∈ Metric.closedBall (c : ℂ) r → |β| ≤ r) ∧
    (|α| < |β| → (0 : ℂ) ∈ Metric.ball (α : ℂ) |β|) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs]
  · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  · intro c r hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have him : |((α : ℂ) + (β : ℂ) * Complex.I - (c : ℂ)).im| ≤
        ‖(α : ℂ) + (β : ℂ) * Complex.I - (c : ℂ)‖ := Complex.abs_im_le_norm _
    have him_eq : ((α : ℂ) + (β : ℂ) * Complex.I - (c : ℂ)).im = β := by simp
    rw [him_eq] at him
    exact him.trans hmem
  · intro hlt
    rw [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_eq_abs]
    exact hlt

end ModalBlockAndGershgorin

end Papers.arxiv_2302_11678
