module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.CrossLaplacian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Matrix Representations of Weighted Cross-Laplacians

Matrix representations of `topOutLaplacian`, `topInLaplacian`, `topCrossLaplacian`, and their
bottom duals with respect to elementary and orthonormal cross-form bases, formal operator and
elementary-form expansions (`SI_matrices.tex`), universal `∂² = 0` opposite-orientation lemma,
Eq. (17) entrywise formulas (plus the `(0, -1)` boundary discrepancy), weighted symmetry and
symmetric orthonormal `LinearMap.toMatrix` formulas, and unit-weight `(0, 0)` matrices Eq. (9)–(10).

## Main declarations

- `Papers.arxiv_2305_05860.topOutLaplacianMatrix`,
  `Papers.arxiv_2305_05860.topInLaplacianMatrix`,
  `Papers.arxiv_2305_05860.topCrossLaplacianMatrix`,
  `Papers.arxiv_2305_05860.botOutLaplacianMatrix`,
  `Papers.arxiv_2305_05860.botInLaplacianMatrix`,
  `Papers.arxiv_2305_05860.botCrossLaplacianMatrix`.
- `Papers.arxiv_2305_05860.topBoundaryCell_mul_opposite_of_adj`,
  `Papers.arxiv_2305_05860.botBoundaryCell_mul_opposite_of_adj`.
- `Papers.arxiv_2305_05860.topCrossLaplacianMatrix_of_ne_of_adj`,
  `Papers.arxiv_2305_05860.topCrossLaplacianMatrix_zero_neg_one_of_adj`,
  `Papers.arxiv_2305_05860.compiledEq17TopLaplacianMatrix`,
  `Papers.arxiv_2305_05860.topCrossLaplacianMatrix_eq_compiledEq17_of_ne`,
  `Papers.arxiv_2305_05860.k2TopBicomplex`,
  `Papers.arxiv_2305_05860.topCrossLaplacianMatrix_k2_ne_compiledEq17`.
- `Papers.arxiv_2305_05860.weight_mul_topCrossLaplacianMatrix_comm`,
  `Papers.arxiv_2305_05860.toMatrix_topCrossLaplacian_orthonormalFormBasis`,
  `Papers.arxiv_2305_05860.isSymm_toMatrix_topCrossLaplacian`.
- `Papers.arxiv_2305_05860.topCrossLaplacianMatrix_unitWeight_zero_zero_eq`,
  `Papers.arxiv_2305_05860.botCrossLaplacianMatrix_unitWeight_zero_zero_eq`,
  `Papers.arxiv_2305_05860.eq10_literal_second_branch_overlap`.

## Source correspondence

- `SI_matrices.tex:3-90`: operator expansions (`SI_matrices.tex:8-19`), elementary cross-form
  evaluations (`SI_matrices.tex:25-52`), and Eq. (17).
- `hodge.tex:127-164`: Eq. (9) and Eq. (10).

## Formalization Notes

- In `SI_matrices.tex:58-88`, Eq. (17) omits the `a ≠ b`,
  top-outer adjacent, non-top-inner-adjacent case; at `(k, l) = (0, -1)` the true matrix entry on
  adjacent vertices is `-w c / w a` whereas compiled Eq. (17) gives `0` (`k2TopBicomplex`,
  `topCrossLaplacianMatrix_k2_ne_compiledEq17`).
- In `hodge.tex:153`, the second branch of Eq. (10) omits `a_i ≠ a_j`, overlapping the diagonal
  case `i = j` since `{v^1_{i₀}, v^2_i} ∉ X_{0,1}`
  (`botCrossLaplacianMatrix_unitWeight_zero_zero_eq`, `eq10_literal_second_branch_overlap`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2305_05860

/-! ### 1. Matrix representations and operator expansion formulas -/

section MatrixDefs

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

omit [Finite V₁] [Finite V₂] in
/-- Every weighted cross-form expands as `∑ b, φ b • e_b` in the elementary basis. -/
theorem eq_sum_smul_elemForm {k l : ℤ} [Fintype (X.Cell k l)]
    (φ : WeightedCrossForm X w hw k l) :
    φ = ∑ b : X.Cell k l, φ b • WeightedCrossForm.elemForm X w hw b := by
  classical
  ext a
  rw [WeightedCrossForm.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    rw [WeightedCrossForm.smul_apply, WeightedCrossForm.elemForm_apply_of_ne X w hw hba.symm,
      mul_zero]
  · simp

/-- `swapFormEquiv` maps `elemForm a` to `elemForm (Cell.swap a)`. -/
@[simp]
theorem swapFormEquiv_elemForm {k l : ℤ} (a : X.Cell k l) :
    WeightedCrossForm.swapFormEquiv X w hw k l (WeightedCrossForm.elemForm X w hw a) =
      WeightedCrossForm.elemForm X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) (CrossBicomplex.Cell.swap a) := by
  classical
  ext b
  rw [WeightedCrossForm.swapFormEquiv_apply, WeightedCrossForm.elemForm_apply,
    WeightedCrossForm.elemForm_apply]
  simp [(CrossBicomplex.Cell.swapEquiv X k l).symm_apply_eq]

/-- Matrix representation of `L^{TO}_{k,l}` in the elementary basis `{e_a}`. -/
def topOutLaplacianMatrix [LinearOrder V₁] (k l : ℤ) : Matrix (X.Cell k l) (X.Cell k l) ℝ :=
  Matrix.of fun a b ↦ topOutLaplacian X w hw k l (WeightedCrossForm.elemForm X w hw b) a

/-- Matrix representation of `L^{TI}_{k,l}` in the elementary basis `{e_a}`. -/
def topInLaplacianMatrix [LinearOrder V₁] (k l : ℤ) : Matrix (X.Cell k l) (X.Cell k l) ℝ :=
  Matrix.of fun a b ↦ topInLaplacian X w hw k l (WeightedCrossForm.elemForm X w hw b) a

/-- Matrix representation of `L^T_{k,l}` in the elementary basis `{e_a}`. -/
def topCrossLaplacianMatrix [LinearOrder V₁] (k l : ℤ) : Matrix (X.Cell k l) (X.Cell k l) ℝ :=
  Matrix.of fun a b ↦ topCrossLaplacian X w hw k l (WeightedCrossForm.elemForm X w hw b) a

/-- Matrix representation of `L^{BO}_{k,l}` in the elementary basis `{e_a}`. -/
def botOutLaplacianMatrix [LinearOrder V₂] (k l : ℤ) : Matrix (X.Cell k l) (X.Cell k l) ℝ :=
  Matrix.of fun a b ↦ botOutLaplacian X w hw k l (WeightedCrossForm.elemForm X w hw b) a

/-- Matrix representation of `L^{BI}_{k,l}` in the elementary basis `{e_a}`. -/
def botInLaplacianMatrix [LinearOrder V₂] (k l : ℤ) : Matrix (X.Cell k l) (X.Cell k l) ℝ :=
  Matrix.of fun a b ↦ botInLaplacian X w hw k l (WeightedCrossForm.elemForm X w hw b) a

/-- Matrix representation of `L^B_{k,l}` in the elementary basis `{e_a}`. -/
def botCrossLaplacianMatrix [LinearOrder V₂] (k l : ℤ) : Matrix (X.Cell k l) (X.Cell k l) ℝ :=
  Matrix.of fun a b ↦ botCrossLaplacian X w hw k l (WeightedCrossForm.elemForm X w hw b) a

/-- `topCrossLaplacianMatrix` decomposes as `topOutLaplacianMatrix + topInLaplacianMatrix`. -/
theorem topCrossLaplacianMatrix_eq_add [LinearOrder V₁] (k l : ℤ) :
    topCrossLaplacianMatrix X w hw k l =
      topOutLaplacianMatrix X w hw k l + topInLaplacianMatrix X w hw k l := by
  ext a b
  simp only [topCrossLaplacianMatrix, topOutLaplacianMatrix, topInLaplacianMatrix,
    Matrix.add_apply, Matrix.of_apply, topCrossLaplacian_eq_add, add_apply,
    WeightedCrossForm.add_apply]

/-- `botCrossLaplacianMatrix` decomposes as `botOutLaplacianMatrix + botInLaplacianMatrix`. -/
theorem botCrossLaplacianMatrix_eq_add [LinearOrder V₂] (k l : ℤ) :
    botCrossLaplacianMatrix X w hw k l =
      botOutLaplacianMatrix X w hw k l + botInLaplacianMatrix X w hw k l := by
  ext a b
  simp only [botCrossLaplacianMatrix, botOutLaplacianMatrix, botInLaplacianMatrix,
    Matrix.add_apply, Matrix.of_apply, botCrossLaplacian_eq_add, add_apply,
    WeightedCrossForm.add_apply]

/-- `botCrossLaplacianMatrix` on `X` matches `topCrossLaplacianMatrix` on `X.swap`. -/
theorem botCrossLaplacianMatrix_eq_topCrossLaplacianMatrix_swap [LinearOrder V₂]
    (k l : ℤ) (a b : X.Cell k l) :
    botCrossLaplacianMatrix X w hw k l a b =
      topCrossLaplacianMatrix X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (CrossBicomplex.Cell.swap a) (CrossBicomplex.Cell.swap b) := by
  simp only [botCrossLaplacianMatrix, topCrossLaplacianMatrix, Matrix.of_apply]
  rw [← WeightedCrossForm.swapFormEquiv_apply_swap, swapFormEquiv_botCrossLaplacian,
    swapFormEquiv_elemForm]

/-- `botOutLaplacianMatrix` on `X` matches `topOutLaplacianMatrix` on `X.swap`. -/
theorem botOutLaplacianMatrix_eq_topOutLaplacianMatrix_swap [LinearOrder V₂]
    (k l : ℤ) (a b : X.Cell k l) :
    botOutLaplacianMatrix X w hw k l a b =
      topOutLaplacianMatrix X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (CrossBicomplex.Cell.swap a) (CrossBicomplex.Cell.swap b) := by
  simp only [botOutLaplacianMatrix, topOutLaplacianMatrix, Matrix.of_apply]
  rw [← WeightedCrossForm.swapFormEquiv_apply_swap, swapFormEquiv_botOutLaplacian,
    swapFormEquiv_elemForm]

/-- `botInLaplacianMatrix` on `X` matches `topInLaplacianMatrix` on `X.swap`. -/
theorem botInLaplacianMatrix_eq_topInLaplacianMatrix_swap [LinearOrder V₂]
    (k l : ℤ) (a b : X.Cell k l) :
    botInLaplacianMatrix X w hw k l a b =
      topInLaplacianMatrix X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) l k
        (CrossBicomplex.Cell.swap a) (CrossBicomplex.Cell.swap b) := by
  simp only [botInLaplacianMatrix, topInLaplacianMatrix, Matrix.of_apply]
  rw [← WeightedCrossForm.swapFormEquiv_apply_swap, swapFormEquiv_botInLaplacian,
    swapFormEquiv_elemForm]

/-- `topCrossLaplacian` acts as matrix-vector multiplication by `topCrossLaplacianMatrix`. -/
theorem topCrossLaplacian_apply_eq_mulVec [LinearOrder V₁] {k l : ℤ} [Fintype (X.Cell k l)]
    (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    topCrossLaplacian X w hw k l φ a =
      (topCrossLaplacianMatrix X w hw k l *ᵥ (φ : X.Cell k l → ℝ)) a := by
  conv_lhs => rw [eq_sum_smul_elemForm X w hw φ]
  simp only [map_sum, map_smul, WeightedCrossForm.sum_apply, WeightedCrossForm.smul_apply,
    Matrix.mulVec, dotProduct, topCrossLaplacianMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- `botCrossLaplacian` acts as matrix-vector multiplication by `botCrossLaplacianMatrix`. -/
theorem botCrossLaplacian_apply_eq_mulVec [LinearOrder V₂] {k l : ℤ} [Fintype (X.Cell k l)]
    (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    botCrossLaplacian X w hw k l φ a =
      (botCrossLaplacianMatrix X w hw k l *ᵥ (φ : X.Cell k l → ℝ)) a := by
  conv_lhs => rw [eq_sum_smul_elemForm X w hw φ]
  simp only [map_sum, map_smul, WeightedCrossForm.sum_apply, WeightedCrossForm.smul_apply,
    Matrix.mulVec, dotProduct, botCrossLaplacianMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Operator expansion for `L^{TO}_{k,l}` (`SI_matrices.tex:8-11`). -/
theorem topOutLaplacian_apply [LinearOrder V₁] {k l : ℤ} [Fintype (X.Cell k l)]
    [Fintype (X.Cell (k + 1) l)] (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    topOutLaplacian X w hw k l φ a =
      (w a)⁻¹ * X.degTO w a * φ a +
        ∑ b : X.Cell k l,
          (by
            classical
            exact
              if b = a then 0 else
                ∑ c : X.Cell (k + 1) l,
                  (w c / w a) *
                    topBoundaryCell X ℝ c
                      (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) *
                    topBoundaryCell X ℝ c
                      (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) *
                    φ b) := by
  classical
  change ContinuousLinearMap.adjoint (topCoboundary X w hw k l)
      (topCoboundary X w hw k l φ) a = _
  rw [adjoint_topCoboundary_apply]
  simp_rw [topCoboundary_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∀ b : X.Cell k l,
      (∑ c : X.Cell (k + 1) l,
        (w c / w a) *
          topBoundaryCell X ℝ c (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) *
          (topBoundaryCell X ℝ c
            (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) * φ b)) =
      (if b = a then (w a)⁻¹ * X.degTO w a * φ a else 0) +
        (if b = a then 0 else ∑ c : X.Cell (k + 1) l,
          (w c / w a) *
            topBoundaryCell X ℝ c
              (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) *
            topBoundaryCell X ℝ c
              (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) * φ b) := by
    intro b
    by_cases hba : b = a
    · subst hba
      rw [ite_eq_left rfl, ite_eq_left rfl, add_zero, CrossBicomplex.degTO_eq_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      let a' := CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b
      by_cases hmem : a' ∈ CrossBicomplex.topFaces c
      · have hcond : b.1.2 = c.1.2 ∧ b.1.1 ⊆ c.1.1 := hmem
        rw [ite_eq_left hcond]
        rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ c hmem with hs | hs <;>
          [rw [hs]; rw [hs]] <;> ring
      · have hcond : ¬ (b.1.2 = c.1.2 ∧ b.1.1 ⊆ c.1.1) := hmem
        rw [ite_eq_right hcond, topBoundaryCell_apply_eq_zero_of_not_mem X ℝ c a' hmem]
        ring
    · rw [ite_eq_right hba, zero_add, ite_eq_right hba]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [Finset.sum_congr rfl fun b _ ↦ hsplit b, Finset.sum_add_distrib, Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b _ hba; rw [ite_eq_right hba]
  · simp

/-- Operator expansion for `L^{TI}_{k,l}` (`SI_matrices.tex:15-18`). -/
theorem topInLaplacian_apply [LinearOrder V₁] {k l : ℤ} [Fintype (X.Cell k l)]
    [Fintype (X.Cell (k - 1) l)] (φ : WeightedCrossForm X w hw k l) (a : X.Cell k l) :
    topInLaplacian X w hw k l φ a =
      w a * X.degTI w a * φ a +
        ∑ b : X.Cell k l,
          (by
            classical
            exact
              if b = a then 0 else
                ∑ d : X.Cell (k - 1) l,
                  (w b / w d) * topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d * φ b) := by
  classical
  change (topInCoboundary X w hw k l
      (ContinuousLinearMap.adjoint (topInCoboundary X w hw k l) φ)) a = _
  rw [topInCoboundary_apply]
  simp_rw [adjoint_topInCoboundary_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∀ b : X.Cell k l,
      (∑ d : X.Cell (k - 1) l,
        topBoundaryCell X ℝ a d * ((w b / w d) * topBoundaryCell X ℝ b d * φ b)) =
      (if b = a then w a * X.degTI w a * φ a else 0) +
        (if b = a then 0 else ∑ d : X.Cell (k - 1) l,
          (w b / w d) * topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d * φ b) := by
    intro b
    by_cases hba : b = a
    · subst hba
      rw [ite_eq_left rfl, ite_eq_left rfl, add_zero, CrossBicomplex.degTI_eq_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hmem : d ∈ CrossBicomplex.topFaces b
      · rw [ite_eq_left hmem]
        rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ b hmem with hs | hs <;>
          [rw [hs]; rw [hs]] <;> ring
      · rw [ite_eq_right hmem, topBoundaryCell_apply_eq_zero_of_not_mem X ℝ b d hmem]
        ring
    · rw [ite_eq_right hba, zero_add, ite_eq_right hba]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [Finset.sum_congr rfl fun b _ ↦ hsplit b, Finset.sum_add_distrib, Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b _ hba; rw [ite_eq_right hba]
  · simp

end MatrixDefs

/-! ### 2. Elementary-form entries, universal `∂² = 0` sign relation, and Eq. (17) -/

section EntryFormulas

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Diagonal entry of `topOutLaplacianMatrix` (`SI_matrices.tex:27`). -/
@[simp]
theorem topOutLaplacianMatrix_diag [LinearOrder V₁] (k l : ℤ) (a : X.Cell k l) :
    topOutLaplacianMatrix X w hw k l a a = (w a)⁻¹ * X.degTO w a := by
  classical
  let := Fintype.ofFinite (X.Cell k l)
  let := Fintype.ofFinite (X.Cell (k + 1) l)
  dsimp only [topOutLaplacianMatrix, Matrix.of_apply]
  rw [topOutLaplacian_apply, WeightedCrossForm.elemForm_apply_self, mul_one,
    Finset.sum_eq_zero, add_zero]
  intro b _
  by_cases hba : b = a
  · rw [ite_eq_left hba]
  · rw [ite_eq_right hba, Finset.sum_eq_zero]
    intro c _
    rw [WeightedCrossForm.elemForm_apply_of_ne X w hw hba, mul_zero]

/-- Diagonal entry of `topInLaplacianMatrix` (`SI_matrices.tex:42`). -/
@[simp]
theorem topInLaplacianMatrix_diag [LinearOrder V₁] (k l : ℤ) (a : X.Cell k l) :
    topInLaplacianMatrix X w hw k l a a = w a * X.degTI w a := by
  classical
  let := Fintype.ofFinite (X.Cell k l)
  let := Fintype.ofFinite (X.Cell (k - 1) l)
  dsimp only [topInLaplacianMatrix, Matrix.of_apply]
  rw [topInLaplacian_apply, WeightedCrossForm.elemForm_apply_self, mul_one,
    Finset.sum_eq_zero, add_zero]
  intro b _
  by_cases hba : b = a
  · rw [ite_eq_left hba]
  · rw [ite_eq_right hba, Finset.sum_eq_zero]
    intro d _
    rw [WeightedCrossForm.elemForm_apply_of_ne X w hw hba, mul_zero]

/-- Diagonal entry of `topCrossLaplacianMatrix` (`SI_matrices.tex:60`). -/
@[simp]
theorem topCrossLaplacianMatrix_diag [LinearOrder V₁] (k l : ℤ) (a : X.Cell k l) :
    topCrossLaplacianMatrix X w hw k l a a = (w a)⁻¹ * X.degTO w a + w a * X.degTI w a := by
  rw [topCrossLaplacianMatrix_eq_add, Matrix.add_apply, topOutLaplacianMatrix_diag,
    topInLaplacianMatrix_diag]

/-- Diagonal entry of `botOutLaplacianMatrix`. -/
@[simp]
theorem botOutLaplacianMatrix_diag [LinearOrder V₂] (k l : ℤ) (a : X.Cell k l) :
    botOutLaplacianMatrix X w hw k l a a = (w a)⁻¹ * X.degBO w a := by
  rw [botOutLaplacianMatrix_eq_topOutLaplacianMatrix_swap, topOutLaplacianMatrix_diag,
    CrossBicomplex.degBO_eq_degTO_swap]
  rfl

/-- Diagonal entry of `botInLaplacianMatrix`. -/
@[simp]
theorem botInLaplacianMatrix_diag [LinearOrder V₂] (k l : ℤ) (a : X.Cell k l) :
    botInLaplacianMatrix X w hw k l a a = w a * X.degBI w a := by
  rw [botInLaplacianMatrix_eq_topInLaplacianMatrix_swap, topInLaplacianMatrix_diag,
    CrossBicomplex.degBI_eq_degTI_swap]
  rfl

/-- Diagonal entry of `botCrossLaplacianMatrix`. -/
@[simp]
theorem botCrossLaplacianMatrix_diag [LinearOrder V₂] (k l : ℤ) (a : X.Cell k l) :
    botCrossLaplacianMatrix X w hw k l a a = (w a)⁻¹ * X.degBO w a + w a * X.degBI w a := by
  rw [botCrossLaplacianMatrix_eq_add, Matrix.add_apply, botOutLaplacianMatrix_diag,
    botInLaplacianMatrix_diag]

/-- Off-diagonal entry of `topOutLaplacianMatrix` (`SI_matrices.tex:29-35`). -/
theorem topOutLaplacianMatrix_of_ne [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) :
    topOutLaplacianMatrix X w hw k l a b =
      ∑ᶠ c : X.Cell (k + 1) l,
        (by
          classical
          exact
            if X.IsTopOuterAdjAt c a b then
              (w c / w a) *
                topBoundaryCell X ℝ c
                  (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) *
                topBoundaryCell X ℝ c
                  (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b)
            else 0) := by
  classical
  let := Fintype.ofFinite (X.Cell k l)
  let := Fintype.ofFinite (X.Cell (k + 1) l)
  dsimp only [topOutLaplacianMatrix, Matrix.of_apply]
  rw [topOutLaplacian_apply, WeightedCrossForm.elemForm_apply_of_ne X w hw hab, mul_zero,
    zero_add, Finset.sum_eq_single b]
  · rw [ite_eq_right hab.symm, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [WeightedCrossForm.elemForm_apply_self, mul_one]
    by_cases hc : X.IsTopOuterAdjAt c a b
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      rw [CrossBicomplex.isTopOuterAdjAt_iff, not_and_or] at hc
      rcases hc with ha | hb
      · rw [topBoundaryCell_apply_eq_zero_of_not_mem X ℝ c _ ha]; ring
      · rw [topBoundaryCell_apply_eq_zero_of_not_mem X ℝ c _ hb]; ring
  · intro x _ hxb
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]
    · rw [ite_eq_right hxa, Finset.sum_eq_zero]
      intro c _; rw [WeightedCrossForm.elemForm_apply_of_ne X w hw hxb, mul_zero]
  · simp

/-- When `a ≠ b` are top-outer adjacent via `c`, `topOutLaplacianMatrix X w hw k l a b` equals
`(w c / w a) * sgn(a, ∂c) * sgn(b, ∂c)`. -/
theorem topOutLaplacianMatrix_of_isTopOuterAdjAt [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {c : X.Cell (k + 1) l} (hc : X.IsTopOuterAdjAt c a b) :
    topOutLaplacianMatrix X w hw k l a b =
      (w c / w a) *
        topBoundaryCell X ℝ c (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) *
        topBoundaryCell X ℝ c (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) := by
  classical
  rw [topOutLaplacianMatrix_of_ne X w hw hab, finsum_eq_single _ c]
  · rw [ite_eq_left hc]
  · intro c' hc'
    rw [ite_eq_right (fun h ↦ hc' (X.eq_of_isTopOuterAdjAt hab h hc))]

/-- When `a ≠ b` are not top-outer adjacent, `topOutLaplacianMatrix X w hw k l a b = 0`. -/
theorem topOutLaplacianMatrix_of_not_isTopOuterAdj [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) (hnot : ¬ X.IsTopOuterAdj a b) :
    topOutLaplacianMatrix X w hw k l a b = 0 := by
  classical
  rw [topOutLaplacianMatrix_of_ne X w hw hab]
  refine finsum_eq_zero_of_forall_eq_zero fun c ↦ ?_
  exact ite_eq_right (fun hc ↦ hnot ⟨c, hc⟩)

/-- Off-diagonal entry of `topInLaplacianMatrix` (`SI_matrices.tex:44-50`). -/
theorem topInLaplacianMatrix_of_ne [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) :
    topInLaplacianMatrix X w hw k l a b =
      ∑ᶠ d : X.Cell (k - 1) l,
        (by
          classical
          exact
            if X.IsTopInnerAdjAt d a b then
              (w b / w d) * topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d
            else 0) := by
  classical
  let := Fintype.ofFinite (X.Cell k l)
  let := Fintype.ofFinite (X.Cell (k - 1) l)
  dsimp only [topInLaplacianMatrix, Matrix.of_apply]
  rw [topInLaplacian_apply, WeightedCrossForm.elemForm_apply_of_ne X w hw hab, mul_zero,
    zero_add, Finset.sum_eq_single b]
  · rw [ite_eq_right hab.symm, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [WeightedCrossForm.elemForm_apply_self, mul_one]
    by_cases hd : X.IsTopInnerAdjAt d a b
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]
      rw [CrossBicomplex.isTopInnerAdjAt_iff, not_and_or] at hd
      rcases hd with ha | hb
      · rw [topBoundaryCell_apply_eq_zero_of_not_mem X ℝ a d ha]; ring
      · rw [topBoundaryCell_apply_eq_zero_of_not_mem X ℝ b d hb]; ring
  · intro x _ hxb
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]
    · rw [ite_eq_right hxa, Finset.sum_eq_zero]
      intro d _; rw [WeightedCrossForm.elemForm_apply_of_ne X w hw hxb, mul_zero]
  · simp

/-- When `a ≠ b` are top-inner adjacent via `d`, `topInLaplacianMatrix X w hw k l a b` equals
`(w b / w d) * sgn(d, ∂a) * sgn(d, ∂b)`. -/
theorem topInLaplacianMatrix_of_isTopInnerAdjAt [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {d : X.Cell (k - 1) l} (hd : X.IsTopInnerAdjAt d a b) :
    topInLaplacianMatrix X w hw k l a b =
      (w b / w d) * topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d := by
  classical
  rw [topInLaplacianMatrix_of_ne X w hw hab, finsum_eq_single _ d]
  · rw [ite_eq_left hd]
  · intro d' hd'
    rw [ite_eq_right (fun h ↦ hd' (X.eq_of_isTopInnerAdjAt hab h hd))]

/-- When `a ≠ b` are not top-inner adjacent, `topInLaplacianMatrix X w hw k l a b = 0`. -/
theorem topInLaplacianMatrix_of_not_isTopInnerAdj [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) (hnot : ¬ X.IsTopInnerAdj a b) :
    topInLaplacianMatrix X w hw k l a b = 0 := by
  classical
  rw [topInLaplacianMatrix_of_ne X w hw hab]
  refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
  exact ite_eq_right (fun hd ↦ hnot ⟨d, hd⟩)

omit [Finite V₁] [Finite V₂] in
private theorem topBoundaryCell_cast_apply_eq [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    {k k' l l' : ℤ} (hk : k = k') (hl : l = l') (a : X.Cell k l)
    (b : X.Cell (k - 1) l) (b' : X.Cell (k' - 1) l') (hb : b.1 = b'.1) :
    topBoundaryCell X ℝ (CrossBicomplex.Cell.cast hk hl a) b' = topBoundaryCell X ℝ a b := by
  subst hk; subst hl
  exact congrArg (topBoundaryCell X ℝ a) (CrossBicomplex.Cell.ext hb.symm)

omit [Finite V₁] [Finite V₂] in
/-- Universal `∂² = 0` sign relation: whenever distinct `a ≠ b` share a top coface `c` and a top
face `d`, the outer sign product `sgn(a, ∂c) * sgn(b, ∂c)` is opposite to the inner sign product
`sgn(d, ∂a) * sgn(d, ∂b)`. -/
theorem topBoundaryCell_mul_opposite_of_adj [LinearOrder V₁] (X : CrossBicomplex V₁ V₂)
    {k l : ℤ} {a b : X.Cell k l} (hab : a ≠ b) {c : X.Cell (k + 1) l} {d : X.Cell (k - 1) l}
    (hc : X.IsTopOuterAdjAt c a b) (hd : X.IsTopInnerAdjAt d a b) :
    topBoundaryCell X ℝ c (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a) *
        topBoundaryCell X ℝ c (CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b) =
      -(topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d) := by
  classical
  have hc_a : CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a ∈
      CrossBicomplex.topFaces c := (CrossBicomplex.isTopOuterAdjAt_iff.mp hc).1
  have hc_b : CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b ∈
      CrossBicomplex.topFaces c := (CrossBicomplex.isTopOuterAdjAt_iff.mp hc).2
  have hd_a : d ∈ CrossBicomplex.topFaces a := hd.1
  have hd_b : d ∈ CrossBicomplex.topFaces b := hd.2
  have ha1_ne : a.1.1 ≠ b.1.1 :=
    fun h ↦ hab (CrossBicomplex.Cell.ext (Prod.ext h (hc.1.trans hc.2.2.1.symm)))
  have ha_sub_d_card : (a.1.1 \ d.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hd_a.2]; have := a.card_fst; have := d.card_fst; omega
  have hb_sub_d_card : (b.1.1 \ d.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hd_b.2]; have := b.card_fst; have := d.card_fst; omega
  obtain ⟨va, hva_eq⟩ := Finset.card_eq_one.mp ha_sub_d_card
  obtain ⟨vb, hvb_eq⟩ := Finset.card_eq_one.mp hb_sub_d_card
  have hva_mem : va ∈ c.1.1 \ d.1.1 :=
    Finset.sdiff_subset_sdiff hc.2.1 (Finset.Subset.refl _) (hva_eq ▸ Finset.mem_singleton_self va)
  have hvb_mem : vb ∈ c.1.1 \ d.1.1 :=
    Finset.sdiff_subset_sdiff hc.2.2.2 (Finset.Subset.refl _)
      (hvb_eq ▸ Finset.mem_singleton_self vb)
  have hvab_ne : va ≠ vb := by
    rintro rfl
    have ha_eq : a.1.1 = {va} ∪ d.1.1 := by rw [← hva_eq, Finset.sdiff_union_of_subset hd_a.2]
    have hb_eq : b.1.1 = {va} ∪ d.1.1 := by rw [← hvb_eq, Finset.sdiff_union_of_subset hd_b.2]
    exact ha1_ne (ha_eq.trans hb_eq.symm)
  have hcd_eq : c.1.1 \ d.1.1 = {va, vb} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hva_mem,
      Finset.singleton_subset_iff.mpr hvb_mem⟩) ?_).symm
    rw [Finset.card_pair hvab_ne, Finset.card_sdiff_of_subset (hd_a.2.trans hc.2.1)]
    have := c.card_fst; have := d.card_fst; omega
  let a' : X.Cell ((k + 1) - 1) l :=
    CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl a
  let b' : X.Cell ((k + 1) - 1) l :=
    CrossBicomplex.Cell.cast (add_sub_cancel_right k 1).symm rfl b
  let d' : X.Cell (((k + 1) - 1) - 1) l := CrossBicomplex.Cell.cast (by omega) rfl d
  have ha'b'_ne : a' ≠ b' := fun h ↦ hab (CrossBicomplex.Cell.ext (congrArg (fun x ↦ x.1) h))
  have hbb := congrArg (fun f ↦ (f (Finsupp.single c (1 : ℝ))) d')
    (topBoundary_comp_topBoundary X ℝ (k + 1) l)
  dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply] at hbb
  rw [topBoundary_single, one_smul] at hbb
  conv_lhs at hbb =>
    rw [← (topBoundaryCell X ℝ c).sum_single]
    simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  have hsum_eq : ∑ x ∈ (topBoundaryCell X ℝ c).support,
      (topBoundary X ℝ ((k + 1) - 1) l (Finsupp.single x (topBoundaryCell X ℝ c x))) d' =
      ∑ x ∈ ({a', b'} : Finset (X.Cell ((k + 1) - 1) l)),
        (topBoundary X ℝ ((k + 1) - 1) l (Finsupp.single x (topBoundaryCell X ℝ c x))) d' := by
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finsupp.mem_support_iff]
      rcases hx with rfl | rfl
      · rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ c hc_a with h | h
        · change topBoundaryCell X ℝ c a' = 1 at h; rw [h]; norm_num
        · change topBoundaryCell X ℝ c a' = -1 at h; rw [h]; norm_num
      · rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ c hc_b with h | h
        · change topBoundaryCell X ℝ c b' = 1 at h; rw [h]; norm_num
        · change topBoundaryCell X ℝ c b' = -1 at h; rw [h]; norm_num
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      by_cases hxc : x ∈ CrossBicomplex.topFaces c
      · by_cases hxd : d' ∈ CrossBicomplex.topFaces x
        · exfalso
          have hxd_sub : d.1.1 ⊆ x.1.1 := hxd.2
          have hx_sub_d_card : (x.1.1 \ d.1.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hxd_sub]; have := x.card_fst; have := d.card_fst; omega
          obtain ⟨vx, hvx_eq⟩ := Finset.card_eq_one.mp hx_sub_d_card
          have hvx_mem : vx ∈ ({va, vb} : Finset V₁) := by
            rw [← hcd_eq]
            exact Finset.sdiff_subset_sdiff hxc.2 (Finset.Subset.refl _)
              (hvx_eq ▸ Finset.mem_singleton_self vx)
          rw [Finset.mem_insert, Finset.mem_singleton] at hvx_mem
          have hx_eq : x.1.1 = {vx} ∪ d.1.1 := by
            rw [← hvx_eq, Finset.sdiff_union_of_subset hxd_sub]
          rcases hvx_mem with hvx | hvx
          · have ha_eq : a'.1.1 = {va} ∪ d.1.1 := by
              change a.1.1 = {va} ∪ d.1.1
              rw [← hva_eq, Finset.sdiff_union_of_subset hd_a.2]
            rw [hvx] at hx_eq
            exact hx.2.1 (CrossBicomplex.Cell.ext (Prod.ext (hx_eq.trans ha_eq.symm)
              (hxc.1.trans hc_a.1.symm)))
          · have hb_eq : b'.1.1 = {vb} ∪ d.1.1 := by
              change b.1.1 = {vb} ∪ d.1.1
              rw [← hvb_eq, Finset.sdiff_union_of_subset hd_b.2]
            rw [hvx] at hx_eq
            exact hx.2.2 (CrossBicomplex.Cell.ext (Prod.ext (hx_eq.trans hb_eq.symm)
              (hxc.1.trans hc_b.1.symm)))
        · rw [show Finsupp.single x (topBoundaryCell X ℝ c x) =
              topBoundaryCell X ℝ c x • Finsupp.single x 1 by simp,
            map_smul, topBoundary_single, one_smul, Finsupp.smul_apply,
            topBoundaryCell_apply_eq_zero_of_not_mem X ℝ x d' hxd, smul_zero]
      · exfalso
        exact (Finsupp.mem_support_iff.mp hx.1)
          (topBoundaryCell_apply_eq_zero_of_not_mem X ℝ c x hxc)
    · intro _ _; rfl
  rw [hsum_eq, Finset.sum_pair ha'b'_ne] at hbb
  simp only [show ∀ x : X.Cell ((k + 1) - 1) l, Finsupp.single x (topBoundaryCell X ℝ c x) =
      topBoundaryCell X ℝ c x • Finsupp.single x 1 by intro x; simp,
    map_smul, topBoundary_single, one_smul, Finsupp.smul_apply, smul_eq_mul] at hbb
  have ha'_eq : topBoundaryCell X ℝ a' d' = topBoundaryCell X ℝ a d :=
    topBoundaryCell_cast_apply_eq X (add_sub_cancel_right k 1).symm rfl a d d' rfl
  have hb'_eq : topBoundaryCell X ℝ b' d' = topBoundaryCell X ℝ b d :=
    topBoundaryCell_cast_apply_eq X (add_sub_cancel_right k 1).symm rfl b d d' rfl
  rw [ha'_eq, hb'_eq] at hbb
  have hsum : topBoundaryCell X ℝ c a' * topBoundaryCell X ℝ a d +
      topBoundaryCell X ℝ c b' * topBoundaryCell X ℝ b d = 0 := hbb
  rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ c hc_a with h1 | h1 <;>
    rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ c hc_b with h2 | h2 <;>
    rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ a hd_a with h3 | h3 <;>
    rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ b hd_b with h4 | h4 <;>
    { simp only [h1, h2, h3, h4] at hsum ⊢; linarith }

omit [Finite V₁] [Finite V₂] in
/-- Bottom dual of `topBoundaryCell_mul_opposite_of_adj`. -/
theorem botBoundaryCell_mul_opposite_of_adj [LinearOrder V₂] (X : CrossBicomplex V₁ V₂)
    {k l : ℤ} {a b : X.Cell k l} (hab : a ≠ b) {c : X.Cell k (l + 1)} {d : X.Cell k (l - 1)}
    (hc : X.IsBotOuterAdjAt c a b) (hd : X.IsBotInnerAdjAt d a b) :
    botBoundaryCell X ℝ c (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm a) *
        botBoundaryCell X ℝ c (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm b) =
      -(botBoundaryCell X ℝ a d * botBoundaryCell X ℝ b d) := by
  have h := topBoundaryCell_mul_opposite_of_adj X.swap
    (fun h ↦ hab (CrossBicomplex.Cell.swap_injective h))
    (c := CrossBicomplex.Cell.swap c) (d := CrossBicomplex.Cell.swap d) hc
    ⟨CrossBicomplex.mem_topFaces_swap_iff.mpr hd.1,
      CrossBicomplex.mem_topFaces_swap_iff.mpr hd.2⟩
  simp only [botBoundaryCell_apply]
  have ha_eq : (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm a).swap =
      CrossBicomplex.Cell.cast (add_sub_cancel_right l 1).symm rfl a.swap :=
    CrossBicomplex.Cell.ext rfl
  have hb_eq : (CrossBicomplex.Cell.cast rfl (add_sub_cancel_right l 1).symm b).swap =
      CrossBicomplex.Cell.cast (add_sub_cancel_right l 1).symm rfl b.swap :=
    CrossBicomplex.Cell.ext rfl
  rw [ha_eq, hb_eq]
  exact h

omit [Finite V₁] [Finite V₂] in
/-- Except at `(k, l) = (0, -1)`, any two distinct top-outer adjacent `(k, l)`-cells are also
top-inner adjacent (`a ⌢_c b` implies `a ⌣_d b`). -/
theorem isTopInnerAdj_of_isTopOuterAdjAt (X : CrossBicomplex V₁ V₂) {k l : ℤ}
    {a b : X.Cell k l} (hab : a ≠ b) {c : X.Cell (k + 1) l} (hc : X.IsTopOuterAdjAt c a b)
    (hkl : k ≠ 0 ∨ l ≠ -1) : X.IsTopInnerAdj a b := by
  classical
  have ha1 : a.1.1 ⊆ c.1.1 := hc.2.1
  have hb1 : b.1.1 ⊆ c.1.1 := hc.2.2.2
  have hca : (c.1.1 \ a.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset ha1]; have := c.card_fst; have := a.card_fst; omega
  have hcb : (c.1.1 \ b.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hb1]; have := c.card_fst; have := b.card_fst; omega
  have ha_sub_b : (a.1.1 \ b.1.1).card ≤ (c.1.1 \ b.1.1).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff ha1 (Finset.Subset.refl _))
  have h1 := Finset.card_sdiff_add_card_inter a.1.1 b.1.1
  have h2 : a.1.1 ≠ b.1.1 :=
    fun h ↦ hab (CrossBicomplex.Cell.ext (Prod.ext h (hc.1.trans hc.2.2.1.symm)))
  have hpos : 0 < (a.1.1 \ b.1.1).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    intro hsub
    exact h2 (Finset.eq_of_subset_of_card_le hsub
      (by have := a.card_fst; have := b.card_fst; omega))
  have hinter : (a.1.1 ∩ b.1.1).card = a.1.1.card - 1 := by omega
  have hcard1 : ((a.1.1 ∩ b.1.1).card : ℤ) = (k - 1) + 1 := by
    have := a.card_fst; omega
  have hcard2 : (c.1.2.card : ℤ) = l + 1 := c.card_snd
  have hne : (a.1.1 ∩ b.1.1).Nonempty ∨ c.1.2.Nonempty := by
    rcases hkl with hk0 | hl1
    · left; rw [← Finset.card_pos]; have := a.card_fst; omega
    · right; rw [← Finset.card_pos]; have := c.neg_one_le_snd; omega
  let d : X.Cell (k - 1) l := ⟨(a.1.1 ∩ b.1.1, c.1.2),
    X.subset_mem a.2.1 Finset.inter_subset_left hc.1.symm.le hne, hcard1, hcard2⟩
  exact ⟨d, ⟨hc.1.symm, Finset.inter_subset_left⟩, ⟨hc.2.2.1.symm, Finset.inter_subset_right⟩⟩

/-- Eq. (17) off-diagonal entry when `a ≠ b` is both top-outer adjacent via `c` and top-inner
adjacent via `d` (`SI_matrices.tex:63-70`): equals `w b / w d - w c / w a` when `a` and `b` induce
the same orientation on `d` (`∂^{(1)}[a](d) = ∂^{(1)}[b](d)`), and `w c / w a - w b / w d` when
opposite. -/
theorem topCrossLaplacianMatrix_of_ne_of_adj [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {c : X.Cell (k + 1) l} {d : X.Cell (k - 1) l}
    (hc : X.IsTopOuterAdjAt c a b) (hd : X.IsTopInnerAdjAt d a b) :
    topCrossLaplacianMatrix X w hw k l a b =
      (topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d) * (w b / w d - w c / w a) := by
  rw [topCrossLaplacianMatrix_eq_add, Matrix.add_apply,
    topOutLaplacianMatrix_of_isTopOuterAdjAt X w hw hab hc,
    topInLaplacianMatrix_of_isTopInnerAdjAt X w hw hab hd, mul_assoc (w c / w a),
    topBoundaryCell_mul_opposite_of_adj X hab hc hd, mul_assoc (w b / w d)]
  ring

/-- When `a ≠ b` are both TO-adjacent via `c` and TI-adjacent via `d` with the same inner sign
`∂a(d) = ∂b(d)`, Eq. (17) gives `w b / w d - w c / w a` (`SI_matrices.tex:63-65`). -/
theorem topCrossLaplacianMatrix_of_ne_of_adj_same [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {c : X.Cell (k + 1) l} {d : X.Cell (k - 1) l}
    (hc : X.IsTopOuterAdjAt c a b) (hd : X.IsTopInnerAdjAt d a b)
    (hsgn : topBoundaryCell X ℝ a d = topBoundaryCell X ℝ b d) :
    topCrossLaplacianMatrix X w hw k l a b = w b / w d - w c / w a := by
  rw [topCrossLaplacianMatrix_of_ne_of_adj X w hw hab hc hd, hsgn]
  rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ b hd.2 with h | h <;> rw [h] <;> ring

/-- When `a ≠ b` are both TO-adjacent via `c` and TI-adjacent via `d` with opposite inner signs
`∂a(d) = -∂b(d)`, Eq. (17) gives `w c / w a - w b / w d` (`SI_matrices.tex:68-70`). -/
theorem topCrossLaplacianMatrix_of_ne_of_adj_opp [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {c : X.Cell (k + 1) l} {d : X.Cell (k - 1) l}
    (hc : X.IsTopOuterAdjAt c a b) (hd : X.IsTopInnerAdjAt d a b)
    (hsgn : topBoundaryCell X ℝ a d = -topBoundaryCell X ℝ b d) :
    topCrossLaplacianMatrix X w hw k l a b = w c / w a - w b / w d := by
  rw [topCrossLaplacianMatrix_of_ne_of_adj X w hw hab hc hd, hsgn]
  rcases topBoundaryCell_apply_eq_one_or_neg_one X ℝ b hd.2 with h | h <;> rw [h] <;> ring

/-- Eq. (17) off-diagonal entry when `a ≠ b` is top-inner adjacent via `d` and not top-outer
adjacent (`SI_matrices.tex:77-83`). -/
theorem topCrossLaplacianMatrix_of_ne_of_not_outer_of_inner [LinearOrder V₁] {k l : ℤ}
    {a b : X.Cell k l} (hab : a ≠ b) (hnot : ¬ X.IsTopOuterAdj a b) {d : X.Cell (k - 1) l}
    (hd : X.IsTopInnerAdjAt d a b) :
    topCrossLaplacianMatrix X w hw k l a b =
      (topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d) * (w b / w d) := by
  rw [topCrossLaplacianMatrix_eq_add, Matrix.add_apply,
    topOutLaplacianMatrix_of_not_isTopOuterAdj X w hw hab hnot, zero_add,
    topInLaplacianMatrix_of_isTopInnerAdjAt X w hw hab hd]
  ring

/-- True `(0, -1)` off-diagonal entry on top-outer adjacent distinct vertices `a ≠ b`: equals
`- w c / w a` (missing from compiled Eq. (17), `SI_matrices.tex:58-88`). -/
theorem topCrossLaplacianMatrix_zero_neg_one_of_adj [LinearOrder V₁] {a b : X.Cell 0 (-1)}
    (hab : a ≠ b) {c : X.Cell (0 + 1) (-1)} (hc : X.IsTopOuterAdjAt c a b) :
    topCrossLaplacianMatrix X w hw 0 (-1) a b = -(w c / w a) := by
  have hEmpty : IsEmpty (X.Cell ((0 : ℤ) - 1) (-1)) :=
    X.isEmpty_cell_of_le (Or.inl ⟨by omega, rfl⟩)
  have hnotTI : ¬ X.IsTopInnerAdj a b := fun ⟨d, _⟩ ↦ isEmptyElim d
  rw [topCrossLaplacianMatrix_eq_add, Matrix.add_apply,
    topOutLaplacianMatrix_of_isTopOuterAdjAt X w hw hab hc,
    topInLaplacianMatrix_of_not_isTopInnerAdj X w hw hab hnotTI, add_zero]
  let c₀ : X.Cell ((0 + 1 : ℕ) : ℤ) (-1) := CrossBicomplex.Cell.cast rfl rfl c
  have hprod :
      topBoundaryCell X ℝ c (CrossBicomplex.Cell.cast (add_sub_cancel_right (0 : ℤ) 1).symm rfl a) *
        topBoundaryCell X ℝ c
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (0 : ℤ) 1).symm rfl b) = -1 := by
    obtain ⟨i, hi⟩ :=
      (CrossBicomplex.mem_topFaces_iff_exists_topFace (a := c₀) (b := a)).mp
        (CrossBicomplex.isTopOuterAdjAt_iff.mp hc).1
    obtain ⟨j, hj⟩ :=
      (CrossBicomplex.mem_topFaces_iff_exists_topFace (a := c₀) (b := b)).mp
        (CrossBicomplex.isTopOuterAdjAt_iff.mp hc).2
    have hij : i ≠ j := by
      rintro rfl
      exact hab (hi.symm.trans hj)
    have hca : topBoundaryCell X ℝ c
        (CrossBicomplex.Cell.cast (add_sub_cancel_right (0 : ℤ) 1).symm rfl a) =
        (-1 : ℝ) ^ (i : ℕ) := by
      have hc_eq : topBoundaryCell X ℝ c
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (0 : ℤ) 1).symm rfl a) =
          topBoundaryCell X ℝ c₀
            (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace c₀ i)) :=
        topBoundaryCell_cast_apply_eq X rfl rfl c₀ _ _ (congrArg (fun x ↦ x.1) hi.symm).symm
      rw [hc_eq, topBoundaryCell_succ_apply_topFace X ℝ c₀ i]
    have hcb : topBoundaryCell X ℝ c
        (CrossBicomplex.Cell.cast (add_sub_cancel_right (0 : ℤ) 1).symm rfl b) =
        (-1 : ℝ) ^ (j : ℕ) := by
      have hc_eq : topBoundaryCell X ℝ c
          (CrossBicomplex.Cell.cast (add_sub_cancel_right (0 : ℤ) 1).symm rfl b) =
          topBoundaryCell X ℝ c₀
            (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace c₀ j)) :=
        topBoundaryCell_cast_apply_eq X rfl rfl c₀ _ _ (congrArg (fun x ↦ x.1) hj.symm).symm
      rw [hc_eq, topBoundaryCell_succ_apply_topFace X ℝ c₀ j]
    rw [hca, hcb]
    fin_cases i <;> fin_cases j <;> simp_all
  rw [mul_assoc, hprod]
  ring

/-- When `a ≠ b` are neither top-outer adjacent nor top-inner adjacent,
`topCrossLaplacianMatrix X w hw k l a b = 0` (`SI_matrices.tex:85`). -/
theorem topCrossLaplacianMatrix_of_ne_of_not_adj [LinearOrder V₁] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) (hnotO : ¬ X.IsTopOuterAdj a b) (hnotI : ¬ X.IsTopInnerAdj a b) :
    topCrossLaplacianMatrix X w hw k l a b = 0 := by
  rw [topCrossLaplacianMatrix_eq_add, Matrix.add_apply,
    topOutLaplacianMatrix_of_not_isTopOuterAdj X w hw hab hnotO,
    topInLaplacianMatrix_of_not_isTopInnerAdj X w hw hab hnotI, add_zero]

/-- Bottom dual: Eq. (17) off-diagonal entry when `a ≠ b` is both bottom-outer adjacent via `c`
and bottom-inner adjacent via `d`. -/
theorem botCrossLaplacianMatrix_of_ne_of_adj [LinearOrder V₂] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {c : X.Cell k (l + 1)} {d : X.Cell k (l - 1)}
    (hc : X.IsBotOuterAdjAt c a b) (hd : X.IsBotInnerAdjAt d a b) :
    botCrossLaplacianMatrix X w hw k l a b =
      (botBoundaryCell X ℝ a d * botBoundaryCell X ℝ b d) * (w b / w d - w c / w a) := by
  rw [botCrossLaplacianMatrix_eq_topCrossLaplacianMatrix_swap,
    topCrossLaplacianMatrix_of_ne_of_adj X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw)
      (fun h ↦ hab (CrossBicomplex.Cell.swap_injective h))
      (c := CrossBicomplex.Cell.swap c) (d := CrossBicomplex.Cell.swap d) hc
      ⟨CrossBicomplex.mem_topFaces_swap_iff.mpr hd.1,
        CrossBicomplex.mem_topFaces_swap_iff.mpr hd.2⟩]
  simp only [botBoundaryCell_apply, WeightedCrossForm.swapWeight_swap]

/-- Bottom dual: Eq. (17) off-diagonal entry when `a ≠ b` is bottom-inner adjacent via `d` and not
bottom-outer adjacent. -/
theorem botCrossLaplacianMatrix_of_ne_of_not_outer_of_inner [LinearOrder V₂] {k l : ℤ}
    {a b : X.Cell k l} (hab : a ≠ b) (hnot : ¬ X.IsBotOuterAdj a b) {d : X.Cell k (l - 1)}
    (hd : X.IsBotInnerAdjAt d a b) :
    botCrossLaplacianMatrix X w hw k l a b =
      (botBoundaryCell X ℝ a d * botBoundaryCell X ℝ b d) * (w b / w d) := by
  rw [botCrossLaplacianMatrix_eq_topCrossLaplacianMatrix_swap,
    topCrossLaplacianMatrix_of_ne_of_not_outer_of_inner X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw)
      (fun h ↦ hab (CrossBicomplex.Cell.swap_injective h))
      (fun h ↦ hnot (CrossBicomplex.isTopOuterAdj_swap_iff.mp h))
      (d := CrossBicomplex.Cell.swap d)
      ⟨CrossBicomplex.mem_topFaces_swap_iff.mpr hd.1,
        CrossBicomplex.mem_topFaces_swap_iff.mpr hd.2⟩]
  simp only [botBoundaryCell_apply, WeightedCrossForm.swapWeight_swap]

/-- Bottom dual: `(-1, 0)` off-diagonal entry on bottom-outer adjacent distinct vertices `a ≠ b`. -/
theorem botCrossLaplacianMatrix_neg_one_zero_of_adj [LinearOrder V₂] {a b : X.Cell (-1) 0}
    (hab : a ≠ b) {c : X.Cell (-1) (0 + 1)} (hc : X.IsBotOuterAdjAt c a b) :
    botCrossLaplacianMatrix X w hw (-1) 0 a b = -(w c / w a) := by
  rw [botCrossLaplacianMatrix_eq_topCrossLaplacianMatrix_swap,
    topCrossLaplacianMatrix_zero_neg_one_of_adj X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw)
      (fun h ↦ hab (CrossBicomplex.Cell.swap_injective h))
      (c := CrossBicomplex.Cell.swap c) hc]
  simp only [WeightedCrossForm.swapWeight_swap]

/-- Bottom dual: off-diagonal entry vanishes when `a ≠ b` is neither BO- nor BI-adjacent. -/
theorem botCrossLaplacianMatrix_of_ne_of_not_adj [LinearOrder V₂] {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) (hnotO : ¬ X.IsBotOuterAdj a b) (hnotI : ¬ X.IsBotInnerAdj a b) :
    botCrossLaplacianMatrix X w hw k l a b = 0 := by
  rw [botCrossLaplacianMatrix_eq_topCrossLaplacianMatrix_swap]
  exact topCrossLaplacianMatrix_of_ne_of_not_adj _ _ _
    (fun h ↦ hab (CrossBicomplex.Cell.swap_injective h))
    (fun h ↦ hnotO (CrossBicomplex.isTopOuterAdj_swap_iff.mp h))
    (fun h ↦ hnotI (CrossBicomplex.isTopInnerAdj_swap_iff.mp h))

/-- Literal compiled formula of Eq. (17) (`SI_matrices.tex:58-88`), which covers the `a = b`,
`TO ∧ TI`, and `¬TO ∧ TI` cases (omitting `TO ∧ ¬TI`). -/
def compiledEq17TopLaplacianMatrix [LinearOrder V₁] (k l : ℤ) (a b : X.Cell k l) : ℝ := by
  classical
  exact if a = b then (w a)⁻¹ * X.degTO w a + w a * X.degTI w a
  else if hI : X.IsTopInnerAdj a b then
    let d := hI.choose
    let sgn := topBoundaryCell X ℝ a d * topBoundaryCell X ℝ b d
    if hO : X.IsTopOuterAdj a b then sgn * (w b / w d - w hO.choose / w a)
    else sgn * (w b / w d)
  else 0

/-- For all `(k, l) ≠ (0, -1)`, `topCrossLaplacianMatrix` coincides with the literal compiled
Eq. (17) formula (`SI_matrices.tex:58-88`). -/
theorem topCrossLaplacianMatrix_eq_compiledEq17_of_ne [LinearOrder V₁] {k l : ℤ}
    (hkl : k ≠ 0 ∨ l ≠ -1) :
    topCrossLaplacianMatrix X w hw k l = compiledEq17TopLaplacianMatrix X w k l := by
  classical
  ext a b
  dsimp only [compiledEq17TopLaplacianMatrix]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, topCrossLaplacianMatrix_diag]
  · rw [ite_eq_right hab]
    by_cases hI : X.IsTopInnerAdj a b
    · rw [dite_eq_left_of_eq_true (eq_true hI)]
      by_cases hO : X.IsTopOuterAdj a b
      · rw [dite_eq_left_of_eq_true (eq_true hO)]
        exact topCrossLaplacianMatrix_of_ne_of_adj X w hw hab hO.choose_spec hI.choose_spec
      · rw [dite_eq_right_of_eq_false (eq_false hO)]
        exact topCrossLaplacianMatrix_of_ne_of_not_outer_of_inner X w hw hab hO hI.choose_spec
    · rw [dite_eq_right_of_eq_false (eq_false hI)]
      have hnotO : ¬ X.IsTopOuterAdj a b := fun ⟨c, hc⟩ ↦
        hI (isTopInnerAdj_of_isTopOuterAdjAt X hab hc hkl)
      exact topCrossLaplacianMatrix_of_ne_of_not_adj X w hw hab hnotO hI

/-- Two-vertex top-graph bicomplex `K_2` on `(Fin 2, Fin 1)` with a single top edge `{0, 1}`. -/
def k2TopBicomplex : CrossBicomplex (Fin 2) (Fin 1) :=
  crossCliqueBicomplex { top := ⊤, bot := ⊥, inter := fun _ _ ↦ False }

/-- At `(k, l) = (0, -1)`, `topCrossLaplacianMatrix` on `k2TopBicomplex` evaluates to `-1` between
vertices `0` and `1`, whereas `compiledEq17TopLaplacianMatrix` evaluates to `0`. -/
theorem topCrossLaplacianMatrix_k2_ne_compiledEq17 :
    let a : k2TopBicomplex.Cell 0 (-1) := (k2TopBicomplex.cellZeroNegOneEquiv).symm 0
    let b : k2TopBicomplex.Cell 0 (-1) := (k2TopBicomplex.cellZeroNegOneEquiv).symm 1
    topCrossLaplacianMatrix k2TopBicomplex k2TopBicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight k2TopBicomplex) 0 (-1) a b = -1 ∧
      compiledEq17TopLaplacianMatrix k2TopBicomplex k2TopBicomplex.unitWeight 0 (-1) a b = 0 := by
  intro a b
  have hab : a ≠ b := fun h ↦ by
    have := congrArg k2TopBicomplex.cellZeroNegOneEquiv h
    simp [a, b] at this
  have hmem : ({0, 1}, ∅) ∈ k2TopBicomplex := by
    refine ⟨Or.inl (Finset.insert_nonempty _ _), ?_, ?_, ?_⟩
    · intro x hx y hy hxy; exact hxy
    · simp
    · intro _ _ _ h; simp at h
  let c : k2TopBicomplex.Cell (0 + 1) (-1) :=
    ⟨({0, 1}, ∅), hmem, by rw [Finset.card_pair (by decide)]; norm_num, by simp⟩
  have hc : k2TopBicomplex.IsTopOuterAdjAt c a b :=
    ⟨rfl, by simp [a, c], rfl, by simp [b, c]⟩
  refine ⟨?_, ?_⟩
  · rw [topCrossLaplacianMatrix_zero_neg_one_of_adj _ _ _ hab hc]
    simp
  · dsimp only [compiledEq17TopLaplacianMatrix]
    have hEmpty : IsEmpty (k2TopBicomplex.Cell ((0 : ℤ) - 1) (-1)) :=
      k2TopBicomplex.isEmpty_cell_of_le (Or.inl ⟨by omega, rfl⟩)
    have hnotTI : ¬ k2TopBicomplex.IsTopInnerAdj a b := fun ⟨d, _⟩ ↦ isEmptyElim d
    rw [ite_eq_right hab, dite_eq_right_of_eq_false (eq_false hnotTI)]

end EntryFormulas

/-! ### 3. Weighted symmetry, orthonormal basis matrix, and unit-weight `(0, 0)` matrices -/

section SymmetryAndZeroZero

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Weighted symmetry of `topCrossLaplacianMatrix`: `w a * M a b = w b * M b a`. -/
theorem weight_mul_topCrossLaplacianMatrix_comm [LinearOrder V₁] (k l : ℤ) (a b : X.Cell k l) :
    w a * topCrossLaplacianMatrix X w hw k l a b =
      w b * topCrossLaplacianMatrix X w hw k l b a := by
  have hsa : IsSelfAdjoint (topCrossLaplacian X w hw k l) :=
    isSelfAdjoint_topCrossLaplacian X w hw k l
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    (WeightedCrossForm.elemForm X w hw b) (WeightedCrossForm.elemForm X w hw a)
  rw [WeightedCrossForm.inner_elemForm_right, WeightedCrossForm.inner_elemForm_left] at h
  exact h

/-- Weighted symmetry of `botCrossLaplacianMatrix`: `w a * M a b = w b * M b a`. -/
theorem weight_mul_botCrossLaplacianMatrix_comm [LinearOrder V₂] (k l : ℤ) (a b : X.Cell k l) :
    w a * botCrossLaplacianMatrix X w hw k l a b =
      w b * botCrossLaplacianMatrix X w hw k l b a := by
  have hsa : IsSelfAdjoint (botCrossLaplacian X w hw k l) :=
    isSelfAdjoint_botCrossLaplacian X w hw k l
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    (WeightedCrossForm.elemForm X w hw b) (WeightedCrossForm.elemForm X w hw a)
  rw [WeightedCrossForm.inner_elemForm_right, WeightedCrossForm.inner_elemForm_left] at h
  exact h

omit [Finite V₁] [Finite V₂] in
private theorem orthonormalForm_eq_smul_elemForm {k l : ℤ} (a : X.Cell k l) :
    WeightedCrossForm.orthonormalForm X w hw a =
      (Real.sqrt (w a))⁻¹ • WeightedCrossForm.elemForm X w hw a := by
  classical
  ext b
  rw [WeightedCrossForm.orthonormalForm_apply, WeightedCrossForm.smul_apply,
    WeightedCrossForm.elemForm_apply]
  split_ifs <;> simp

/-- Matrix of `topCrossLaplacian` with respect to the canonical orthonormal basis `{u_a}` equals
`√(w a / w b) * topCrossLaplacianMatrix a b`. -/
theorem toMatrix_topCrossLaplacian_orthonormalFormBasis [LinearOrder V₁] (k l : ℤ)
    [Fintype (X.Cell k l)] [DecidableEq (X.Cell k l)] (a b : X.Cell k l) :
    LinearMap.toMatrix (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
        (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
        (topCrossLaplacian X w hw k l).toLinearMap a b =
      Real.sqrt (w a / w b) * topCrossLaplacianMatrix X w hw k l a b := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    WeightedCrossForm.orthonormalFormBasis_apply, WeightedCrossForm.orthonormalFormBasis_apply,
    orthonormalForm_eq_smul_elemForm X w hw a, orthonormalForm_eq_smul_elemForm X w hw b,
    ContinuousLinearMap.coe_coe, map_smul, real_inner_smul_left, real_inner_smul_right,
    WeightedCrossForm.inner_elemForm_left, Real.sqrt_div (hw a).le]
  have hne : Real.sqrt (w a) ≠ 0 := (Real.sqrt_pos.mpr (hw a)).ne'
  have hwa_inv : (Real.sqrt (w a))⁻¹ * w a = Real.sqrt (w a) :=
    (inv_mul_eq_iff_eq_mul₀ hne).mpr (Real.mul_self_sqrt (hw a).le).symm
  change (Real.sqrt (w a))⁻¹ * ((Real.sqrt (w b))⁻¹ *
      (w a * topCrossLaplacianMatrix X w hw k l a b)) = _
  calc (Real.sqrt (w a))⁻¹ * ((Real.sqrt (w b))⁻¹ *
        (w a * topCrossLaplacianMatrix X w hw k l a b))
      = ((Real.sqrt (w a))⁻¹ * w a) / Real.sqrt (w b) *
          topCrossLaplacianMatrix X w hw k l a b := by ring
    _ = Real.sqrt (w a) / Real.sqrt (w b) * topCrossLaplacianMatrix X w hw k l a b := by
          rw [hwa_inv]

/-- The matrix of `topCrossLaplacian` in the orthonormal basis `{u_a}` is symmetric. -/
theorem isSymm_toMatrix_topCrossLaplacian [LinearOrder V₁] (k l : ℤ)
    [Fintype (X.Cell k l)] [DecidableEq (X.Cell k l)] :
    (LinearMap.toMatrix (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
      (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
      (topCrossLaplacian X w hw k l).toLinearMap).IsSymm := by
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  rw [toMatrix_topCrossLaplacian_orthonormalFormBasis,
    toMatrix_topCrossLaplacian_orthonormalFormBasis]
  have hwa : 0 < w a := hw a
  have hwb : 0 < w b := hw b
  have hcomm := weight_mul_topCrossLaplacianMatrix_comm X w hw k l a b
  have hdiv : Real.sqrt (w a / w b) * w b = Real.sqrt (w b / w a) * w a := by
    rw [Real.sqrt_div hwa.le, Real.sqrt_div hwb.le]
    have hna : Real.sqrt (w a) ≠ 0 := (Real.sqrt_pos.mpr hwa).ne'
    have hnb : Real.sqrt (w b) ≠ 0 := (Real.sqrt_pos.mpr hwb).ne'
    calc Real.sqrt (w a) / Real.sqrt (w b) * w b
        = (Real.sqrt (w a) / Real.sqrt (w b)) * (Real.sqrt (w b) * Real.sqrt (w b)) := by
          rw [Real.mul_self_sqrt hwb.le]
      _ = Real.sqrt (w a) * Real.sqrt (w b) := by field_simp [hnb]
      _ = (Real.sqrt (w b) / Real.sqrt (w a)) * (Real.sqrt (w a) * Real.sqrt (w a)) := by
          field_simp [hna]
      _ = Real.sqrt (w b) / Real.sqrt (w a) * w a := by rw [Real.mul_self_sqrt hwa.le]
  calc Real.sqrt (w b / w a) * topCrossLaplacianMatrix X w hw k l b a
      = Real.sqrt (w b / w a) * (w a / w b * topCrossLaplacianMatrix X w hw k l a b) := by
          have hb_eq : topCrossLaplacianMatrix X w hw k l b a =
              w a / w b * topCrossLaplacianMatrix X w hw k l a b := by
            field_simp [hwb.ne']; linarith
          rw [hb_eq]
    _ = (Real.sqrt (w b / w a) * w a) / w b * topCrossLaplacianMatrix X w hw k l a b := by ring
    _ = (Real.sqrt (w a / w b) * w b) / w b * topCrossLaplacianMatrix X w hw k l a b := by rw [hdiv]
    _ = Real.sqrt (w a / w b) * topCrossLaplacianMatrix X w hw k l a b := by
          field_simp [hwb.ne']

/-- For unit weights, the orthonormal basis matrix of `topCrossLaplacian` equals
`topCrossLaplacianMatrix`. -/
theorem toMatrix_topCrossLaplacian_unitWeight [LinearOrder V₁] (k l : ℤ)
    [Fintype (X.Cell k l)] [DecidableEq (X.Cell k l)] :
    LinearMap.toMatrix
        (WeightedCrossForm.orthonormalFormBasis X X.unitWeight
          (CrossBicomplex.isPositiveWeight_unitWeight X) k l).toBasis
        (WeightedCrossForm.orthonormalFormBasis X X.unitWeight
          (CrossBicomplex.isPositiveWeight_unitWeight X) k l).toBasis
        (topCrossLaplacian X X.unitWeight
          (CrossBicomplex.isPositiveWeight_unitWeight X) k l).toLinearMap =
      topCrossLaplacianMatrix X X.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X) k l := by
  ext a b
  rw [toMatrix_topCrossLaplacian_orthonormalFormBasis]
  simp

/-- Matrix of `botCrossLaplacian` with respect to `{u_a}` equals
`√(w a / w b) * botCrossLaplacianMatrix a b`. -/
theorem toMatrix_botCrossLaplacian_orthonormalFormBasis [LinearOrder V₂] (k l : ℤ)
    [Fintype (X.Cell k l)] [DecidableEq (X.Cell k l)] (a b : X.Cell k l) :
    LinearMap.toMatrix (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
        (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
        (botCrossLaplacian X w hw k l).toLinearMap a b =
      Real.sqrt (w a / w b) * botCrossLaplacianMatrix X w hw k l a b := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    WeightedCrossForm.orthonormalFormBasis_apply, WeightedCrossForm.orthonormalFormBasis_apply,
    orthonormalForm_eq_smul_elemForm X w hw a, orthonormalForm_eq_smul_elemForm X w hw b,
    ContinuousLinearMap.coe_coe, map_smul, real_inner_smul_left, real_inner_smul_right,
    WeightedCrossForm.inner_elemForm_left, Real.sqrt_div (hw a).le]
  have hne : Real.sqrt (w a) ≠ 0 := (Real.sqrt_pos.mpr (hw a)).ne'
  have hwa_inv : (Real.sqrt (w a))⁻¹ * w a = Real.sqrt (w a) :=
    (inv_mul_eq_iff_eq_mul₀ hne).mpr (Real.mul_self_sqrt (hw a).le).symm
  change (Real.sqrt (w a))⁻¹ * ((Real.sqrt (w b))⁻¹ *
      (w a * botCrossLaplacianMatrix X w hw k l a b)) = _
  calc (Real.sqrt (w a))⁻¹ * ((Real.sqrt (w b))⁻¹ *
        (w a * botCrossLaplacianMatrix X w hw k l a b))
      = ((Real.sqrt (w a))⁻¹ * w a) / Real.sqrt (w b) *
          botCrossLaplacianMatrix X w hw k l a b := by ring
    _ = Real.sqrt (w a) / Real.sqrt (w b) * botCrossLaplacianMatrix X w hw k l a b := by
          rw [hwa_inv]

/-- The matrix of `botCrossLaplacian` in the orthonormal basis `{u_a}` is symmetric. -/
theorem isSymm_toMatrix_botCrossLaplacian [LinearOrder V₂] (k l : ℤ)
    [Fintype (X.Cell k l)] [DecidableEq (X.Cell k l)] :
    (LinearMap.toMatrix (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
      (WeightedCrossForm.orthonormalFormBasis X w hw k l).toBasis
      (botCrossLaplacian X w hw k l).toLinearMap).IsSymm := by
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  rw [toMatrix_botCrossLaplacian_orthonormalFormBasis,
    toMatrix_botCrossLaplacian_orthonormalFormBasis]
  have hwa : 0 < w a := hw a
  have hwb : 0 < w b := hw b
  have hcomm := weight_mul_botCrossLaplacianMatrix_comm X w hw k l a b
  have hdiv : Real.sqrt (w a / w b) * w b = Real.sqrt (w b / w a) * w a := by
    rw [Real.sqrt_div hwa.le, Real.sqrt_div hwb.le]
    have hna : Real.sqrt (w a) ≠ 0 := (Real.sqrt_pos.mpr hwa).ne'
    have hnb : Real.sqrt (w b) ≠ 0 := (Real.sqrt_pos.mpr hwb).ne'
    calc Real.sqrt (w a) / Real.sqrt (w b) * w b
        = (Real.sqrt (w a) / Real.sqrt (w b)) * (Real.sqrt (w b) * Real.sqrt (w b)) := by
          rw [Real.mul_self_sqrt hwb.le]
      _ = Real.sqrt (w a) * Real.sqrt (w b) := by field_simp [hnb]
      _ = (Real.sqrt (w b) / Real.sqrt (w a)) * (Real.sqrt (w a) * Real.sqrt (w a)) := by
          field_simp [hna]
      _ = Real.sqrt (w b) / Real.sqrt (w a) * w a := by rw [Real.mul_self_sqrt hwa.le]
  calc Real.sqrt (w b / w a) * botCrossLaplacianMatrix X w hw k l b a
      = Real.sqrt (w b / w a) * (w a / w b * botCrossLaplacianMatrix X w hw k l a b) := by
          have hb_eq : botCrossLaplacianMatrix X w hw k l b a =
              w a / w b * botCrossLaplacianMatrix X w hw k l a b := by
            field_simp [hwb.ne']; linarith
          rw [hb_eq]
    _ = (Real.sqrt (w b / w a) * w a) / w b * botCrossLaplacianMatrix X w hw k l a b := by ring
    _ = (Real.sqrt (w a / w b) * w b) / w b * botCrossLaplacianMatrix X w hw k l a b := by rw [hdiv]
    _ = Real.sqrt (w a / w b) * botCrossLaplacianMatrix X w hw k l a b := by
          field_simp [hwb.ne']

/-- For unit weights, the orthonormal basis matrix of `botCrossLaplacian` equals
`botCrossLaplacianMatrix`. -/
theorem toMatrix_botCrossLaplacian_unitWeight [LinearOrder V₂] (k l : ℤ)
    [Fintype (X.Cell k l)] [DecidableEq (X.Cell k l)] :
    LinearMap.toMatrix
        (WeightedCrossForm.orthonormalFormBasis X X.unitWeight
          (CrossBicomplex.isPositiveWeight_unitWeight X) k l).toBasis
        (WeightedCrossForm.orthonormalFormBasis X X.unitWeight
          (CrossBicomplex.isPositiveWeight_unitWeight X) k l).toBasis
        (botCrossLaplacian X X.unitWeight
          (CrossBicomplex.isPositiveWeight_unitWeight X) k l).toLinearMap =
      botCrossLaplacianMatrix X X.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X) k l := by
  ext a b
  rw [toMatrix_botCrossLaplacian_orthonormalFormBasis]
  simp

/-- Eq. (9) (`hodge.tex:127-144`): unit-weight top `(0, 0)`-cross-Laplacian matrix entry on
cross-edges `a = [u; v]` and `b = [u'; v']`. -/
theorem topCrossLaplacianMatrix_unitWeight_zero_zero_eq [LinearOrder V₁]
    (a b : X.Cell 0 0) :
    let u := (X.cellZeroZeroEquiv a).1.1
    let v := (X.cellZeroZeroEquiv a).1.2
    let u' := (X.cellZeroZeroEquiv b).1.1
    let v' := (X.cellZeroZeroEquiv b).1.2
    topCrossLaplacianMatrix X X.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 a b =
      (by classical exact
        if a = b then X.degTO X.unitWeight a + 1
        else if v = v' ∧ ({u, u'}, {v}) ∉ X then 1
        else 0) := by
  classical
  intro u v u' v'
  have ha_pair : a.1 = ({u}, {v}) := (X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl
  have hb_pair : b.1 = ({u'}, {v'}) := (X.cellZeroZeroEquiv_apply_eq_iff (a := b)).mp rfl
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, topCrossLaplacianMatrix_diag,
      CrossBicomplex.degTI_unitWeight_zero_nonneg X (le_refl 0)]
    simp
  · rw [ite_eq_right hab]
    by_cases hvv' : v = v'
    · have huu' : u ≠ u' := fun h ↦
        hab (CrossBicomplex.Cell.ext (ha_pair.trans (by rw [h, hvv']; exact hb_pair.symm)))
      let d : X.Cell ((0 : ℤ) - 1) 0 :=
        CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.botHoriz a (le_refl 0))
      have hd_a : d ∈ CrossBicomplex.topFaces a := ⟨by simp [d, ha_pair], Finset.empty_subset _⟩
      have hd_b : d ∈ CrossBicomplex.topFaces b :=
        ⟨by simp [d, ha_pair, hb_pair, hvv'], Finset.empty_subset _⟩
      have hd : X.IsTopInnerAdjAt d a b := ⟨hd_a, hd_b⟩
      have hbad : topBoundaryCell X ℝ a d = 1 ∧ topBoundaryCell X ℝ b d = 1 := by
        have hda : d = CrossBicomplex.Cell.cast (by omega) rfl
            (CrossBicomplex.Cell.botHoriz a (le_refl 0)) := rfl
        have hdb : d = CrossBicomplex.Cell.cast (by omega) rfl
            (CrossBicomplex.Cell.botHoriz b (le_refl 0)) := by
          apply CrossBicomplex.Cell.ext
          refine Prod.ext rfl ?_
          change a.1.2 = b.1.2
          rw [congrArg Prod.snd ha_pair, congrArg Prod.snd hb_pair, hvv']
        constructor
        · rw [hda, topBoundaryCell_zero_of_nonneg X ℝ (le_refl 0), Finsupp.single_eq_same]
        · rw [hdb, topBoundaryCell_zero_of_nonneg X ℝ (le_refl 0), Finsupp.single_eq_same]
      by_cases htri : ({u, u'}, {v}) ∈ X
      · have hc_cond : ¬ (v = v' ∧ ({u, u'}, {v}) ∉ X) := fun h ↦ h.2 htri
        rw [ite_eq_right hc_cond]
        let c : X.Cell (0 + 1) 0 :=
          ⟨({u, u'}, {v}), htri, by rw [Finset.card_pair huu']; norm_num, by simp⟩
        have hc : X.IsTopOuterAdjAt c a b :=
          ⟨by simp [ha_pair, c], by simp [ha_pair, c], by simp [hb_pair, c, hvv'],
            by simp [hb_pair, c]⟩
        rw [topCrossLaplacianMatrix_of_ne_of_adj X _ _ hab hc hd, hbad.1, hbad.2]
        simp
      · have hc_cond : v = v' ∧ ({u, u'}, {v}) ∉ X := ⟨hvv', htri⟩
        rw [ite_eq_left hc_cond]
        have hnotO : ¬ X.IsTopOuterAdj a b := by
          rintro ⟨c, hc⟩
          apply htri
          have hsub : ({u, u'} : Finset V₁) ⊆ c.1.1 := by
            rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hc.2.1 (by simp [ha_pair]), hc.2.2.2 (by simp [hb_pair])⟩
          have hc_eq : ({u, u'} : Finset V₁) = c.1.1 := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair huu']; have := c.card_fst; omega)
          rw [hc_eq, show ({v} : Finset V₂) = c.1.2 from by rw [← hc.1]; simp [ha_pair]]
          exact c.2.1
        rw [topCrossLaplacianMatrix_of_ne_of_not_outer_of_inner X _ _ hab hnotO hd,
          hbad.1, hbad.2]
        simp
    · have hc_cond : ¬ (v = v' ∧ ({u, u'}, {v}) ∉ X) := fun h ↦ hvv' h.1
      rw [ite_eq_right hc_cond]
      have hnotO : ¬ X.IsTopOuterAdj a b := fun ⟨c, hc⟩ ↦
        hvv' (by simpa [ha_pair, hb_pair] using hc.1.trans hc.2.2.1.symm)
      have hnotI : ¬ X.IsTopInnerAdj a b := fun ⟨d, hda, hdb⟩ ↦
        hvv' (by simpa [ha_pair, hb_pair] using hda.1.symm.trans hdb.1)
      exact topCrossLaplacianMatrix_of_ne_of_not_adj X _ _ hab hnotO hnotI

/-- Eq. (10) (`hodge.tex:147-164`): unit-weight bottom `(0, 0)`-cross-Laplacian matrix entry on
cross-edges `a = [u; v]` and `b = [u'; v']` (with `a ≠ b` explicit on the off-diagonal branch). -/
theorem botCrossLaplacianMatrix_unitWeight_zero_zero_eq [LinearOrder V₂]
    (a b : X.Cell 0 0) :
    let u := (X.cellZeroZeroEquiv a).1.1
    let v := (X.cellZeroZeroEquiv a).1.2
    let u' := (X.cellZeroZeroEquiv b).1.1
    let v' := (X.cellZeroZeroEquiv b).1.2
    botCrossLaplacianMatrix X X.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 a b =
      (by classical exact
        if a = b then X.degBO X.unitWeight a + 1
        else if u = u' ∧ ({u}, {v, v'}) ∉ X then 1
        else 0) := by
  classical
  intro u v u' v'
  rw [botCrossLaplacianMatrix_eq_topCrossLaplacianMatrix_swap]
  have hsw : topCrossLaplacianMatrix X.swap (WeightedCrossForm.swapWeight X X.unitWeight)
      (WeightedCrossForm.isPositiveWeight_swap X X.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X)) 0 0
      (CrossBicomplex.Cell.swap a) (CrossBicomplex.Cell.swap b) =
      topCrossLaplacianMatrix X.swap X.swap.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X.swap) 0 0
        (CrossBicomplex.Cell.swap a) (CrossBicomplex.Cell.swap b) := rfl
  rw [hsw, topCrossLaplacianMatrix_unitWeight_zero_zero_eq]
  have h1 : (X.swap.cellZeroZeroEquiv (CrossBicomplex.Cell.swap a)).1 = (v, u) := by
    rw [CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff, CrossBicomplex.Cell.swap_val]
    exact Prod.ext (congrArg Prod.snd ((X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl))
      (congrArg Prod.fst ((X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl))
  have h2 : (X.swap.cellZeroZeroEquiv (CrossBicomplex.Cell.swap b)).1 = (v', u') := by
    rw [CrossBicomplex.cellZeroZeroEquiv_apply_eq_iff, CrossBicomplex.Cell.swap_val]
    exact Prod.ext (congrArg Prod.snd ((X.cellZeroZeroEquiv_apply_eq_iff (a := b)).mp rfl))
      (congrArg Prod.fst ((X.cellZeroZeroEquiv_apply_eq_iff (a := b)).mp rfl))
  have h11 : (X.swap.cellZeroZeroEquiv (CrossBicomplex.Cell.swap a)).1.1 = v :=
    congrArg Prod.fst h1
  have h12 : (X.swap.cellZeroZeroEquiv (CrossBicomplex.Cell.swap a)).1.2 = u :=
    congrArg Prod.snd h1
  have h21 : (X.swap.cellZeroZeroEquiv (CrossBicomplex.Cell.swap b)).1.1 = v' :=
    congrArg Prod.fst h2
  have h22 : (X.swap.cellZeroZeroEquiv (CrossBicomplex.Cell.swap b)).1.2 = u' :=
    congrArg Prod.snd h2
  have hswap_eq : (CrossBicomplex.Cell.swap a = CrossBicomplex.Cell.swap b) ↔ a = b :=
    CrossBicomplex.Cell.swap_injective.eq_iff
  have hdeg : X.swap.degTO X.swap.unitWeight (CrossBicomplex.Cell.swap a) =
      X.degBO X.unitWeight a := by
    rw [CrossBicomplex.degBO_eq_degTO_swap]; rfl
  by_cases hab : a = b
  · rw [ite_eq_left (hswap_eq.mpr hab), ite_eq_left hab, hdeg]
  · have hns : CrossBicomplex.Cell.swap a ≠ CrossBicomplex.Cell.swap b :=
      fun h ↦ hab (hswap_eq.mp h)
    rw [ite_eq_right hns, ite_eq_right hab, h11, h12, h21, h22]
    have hmem : (({v, v'}, {u}) : Finset V₂ × Finset V₁) ∈ X.swap ↔
        (({u}, {v, v'}) : Finset V₁ × Finset V₂) ∈ X := Iff.rfl
    simp only [hmem]

omit [Finite V₁] [Finite V₂] in
/-- In Eq. (10) (`hodge.tex:153`), omitting `a ≠ b` allows the second branch to match on the
diagonal `a = b` (since `{u, v} ∉ X_{0,1}` holds identically when `v = v'`), giving `1` instead of
`X.degBO X.unitWeight a + 1` whenever `0 < X.degBO X.unitWeight a`. -/
theorem eq10_literal_second_branch_overlap {a : X.Cell 0 0}
    (hpos : 0 < X.degBO X.unitWeight a) :
    let p := (X.cellZeroZeroEquiv a).1
    p.1 = p.1 ∧
      (by classical exact (({p.1} : Finset V₁), ({p.2, p.2} : Finset V₂))) ∉
        X.crossimplices 0 1 ∧
      X.degBO X.unitWeight a + 1 ≠ 1 := by
  classical
  intro p
  refine ⟨rfl, fun hmem ↦ ?_, by linarith⟩
  have hc := hmem.2.2
  simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.card_singleton] at hc
  norm_num at hc

end SymmetryAndZeroZero

end Papers.arxiv_2305_05860

end

