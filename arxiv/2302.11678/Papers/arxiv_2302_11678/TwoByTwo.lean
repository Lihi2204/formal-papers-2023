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

/-!
# Real and Complex Similarity for $2 \times 2$ Real Matrices (`arXiv:2302.11678`, Section 3)

This module formalizes all definitions, lemmas, theorems, corollaries, and remarks of Section 3
(*"Real similarity with $2 \times 2$ real matrix"*, `Hurwitz.tex:173-309`) of Zhiyong Sun,
Brian D. O. Anderson, and Wei Chen, *"A note on real similarity to a diagonal dominant matrix"*
(`arXiv:2302.11678v1`):

- **Subsection 3.1 (Case I: real matrix with real eigenvalues, `Hurwitz.tex:174-201`)**:
  - `upperTriangularTwo`: the $2 \times 2$ upper-triangular matrix
    $\begin{bmatrix} \lambda_1 & s \\ 0 & \lambda_2 \end{bmatrix}$ from Eqs. (1)–(2).
  - `exists_isSimilar_upperTriangularTwo_of_charpoly_eq`: real triangularization of any
    $2 \times 2$ real matrix with real eigenvalues $\lambda_1, \lambda_2$.
  - `diagonal_mul_upperTriangularTwo_mul_diagonal_inv`, `isSimilar_upperTriangularTwo_scale`:
    the diagonal scaling step $\bar{P} B_1 \bar{P}^{-1}$ from Eq. (3) (`Hurwitz.tex:191-194`).
  - `lemma_lreal_eigenvalue` (**Lemma 1**, `\label{lemma:lreal_eigenvalue}`): every $2 \times 2$
    real Hurwitz matrix with real eigenvalues $\lambda_1 < 0, \lambda_2 < 0$ is real similar to
    $B_1 = \begin{bmatrix} \lambda_1 & \star \\ 0 & \lambda_2 \end{bmatrix}$ and to a strictly
    diagonal dominant matrix
    $B_2 = \begin{bmatrix} \lambda_1 & \beta \\ 0 & \lambda_2 \end{bmatrix}$
    with $|\beta| < |\lambda_1|$ and $|\beta| < |\lambda_2|$.
  - `real_similar_strictlyDiagDominant_of_real_nonzero_eigenvalues_fin_two`
    (**Unnumbered Bullet Corollary**, `Hurwitz.tex:197-200`): every $2 \times 2$ real matrix with
    non-zero real eigenvalues is real similar to a strictly diagonal dominant real matrix.
- **Subsection 3.2 (Case II: real matrix with complex eigenvalues, `Hurwitz.tex:203-309`)**:
  - `modalSimilarMatrix`: the parameterized $2 \times 2$ matrix $L$ from Eqs. (5) and (7).
  - `isSimilar_realModalBlock_of_trace_and_det`: trace-and-determinant characterization of real
    similarity to $J = \begin{bmatrix} \alpha & \beta \\ -\beta & \alpha \end{bmatrix}$
    (`Matrix.realModalBlock α β`) when $\beta \neq 0$.
  - `lemma_real_2by2_complex`, `lemma_real_2by2_complex_entries` (**Lemma 2**,
    `\label{lemma:real_2by2_complex}`): $J$ and $K$ are real similar iff $K$ is of the form
    Eq. (5) for some $x \in \mathbb{R}$ and $y \neq 0$.
  - `not_isDiagDominant_modalSimilarMatrix`, `lemma_impossible` (**Lemma 3**,
    `\label{lemma:impossible}`): when $|\alpha| < |\beta|$, no matrix of the form Eq. (7) is
    even non-strictly diagonal dominant, so $J$ is not real similar to any diagonal dominant
    real matrix.
  - `thm_2by2`, `thm_2by2_hurwitz`,
    `real_similar_strictlyDiagDominant_of_complex_eigenvalues_abs_gt_fin_two` (**Theorem 1**,
    `\label{thm:2by2}`, and its unnumbered bullet, `Hurwitz.tex:265-286`): complete trichotomy
    ($|\alpha| > |\beta|$, $|\alpha| = |\beta|$, $|\alpha| < |\beta|$) for real similarity of a
    $2 \times 2$ real matrix with complex conjugate eigenvalues $\alpha \pm \beta i$ to a
    strictly or non-strictly diagonal dominant real matrix.
  - `complexModalTransform`, `complexModalTransform_conj_realModalBlock`,
    `lemma_complex_similar` (**Lemma 4**, `\label{lemma:complex_similar}`, `Hurwitz.tex:289-304`):
    every $2 \times 2$ real Hurwitz matrix is complex similar to a strictly diagonal dominant
    complex matrix via $P_3 = \begin{bmatrix} -i & -i \\ 1 & -1 \end{bmatrix}$.
  - `isSimilar_transpose_fin_two`, `remark_one_row_iff_col_fin_two` (**Remark 1**,
    `Hurwitz.tex:307-309`): every $2 \times 2$ real matrix $A$ is real similar to $A^T$,
    identifying real similarity to row-diagonal dominant and column-diagonal dominant matrices.
-/

public section

namespace Papers.arxiv_2302_11678

open Matrix Polynomial

/-! ### 1. Subsection 3.1: Case I — Real Matrix with Real Eigenvalues (`Hurwitz.tex:174-201`) -/

section RealEigenvalues

/-- The $2 \times 2$ real upper-triangular matrix
$\begin{bmatrix} \lambda_1 & s \\ 0 & \lambda_2 \end{bmatrix}$ from Eqs. (1)–(2)
(`Hurwitz.tex:179-185`). -/
def upperTriangularTwo (lam₁ lam₂ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![lam₁, s], ![0, lam₂]]

/-- Definitional expansion of `upperTriangularTwo`. -/
theorem upperTriangularTwo_def (lam₁ lam₂ s : ℝ) :
    upperTriangularTwo lam₁ lam₂ s = Matrix.of ![![lam₁, s], ![0, lam₂]] := by
  rfl

/-- Entrywise evaluation of `upperTriangularTwo`. -/
@[simp, grind =]
theorem upperTriangularTwo_apply (lam₁ lam₂ s : ℝ) (i j : Fin 2) :
    upperTriangularTwo lam₁ lam₂ s i j = ![![lam₁, s], ![0, lam₂]] i j := by
  rfl

/-- Trace of `upperTriangularTwo lam₁ lam₂ s` is `lam₁ + lam₂`. -/
@[simp]
theorem trace_upperTriangularTwo (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).trace = lam₁ + lam₂ := by
  simp [Matrix.trace_fin_two]

/-- Determinant of `upperTriangularTwo lam₁ lam₂ s` is `lam₁ * lam₂`. -/
@[simp]
theorem det_upperTriangularTwo (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).det = lam₁ * lam₂ := by
  simp [Matrix.det_fin_two]

/-- Off-diagonal row sum of `upperTriangularTwo lam₁ lam₂ s` at row `0` is `|s|`. -/
@[simp]
theorem offDiagRowSum_upperTriangularTwo_zero (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).offDiagRowSum 0 = |s| := by
  simp [Matrix.offDiagRowSum_def, Fin.univ_succ]

/-- Off-diagonal row sum of `upperTriangularTwo lam₁ lam₂ s` at row `1` is `0`. -/
@[simp]
theorem offDiagRowSum_upperTriangularTwo_one (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).offDiagRowSum 1 = 0 := by
  simp [Matrix.offDiagRowSum_def, Fin.univ_succ]

/-- Off-diagonal column sum of `upperTriangularTwo lam₁ lam₂ s` at column `0` is `0`. -/
@[simp]
theorem offDiagColSum_upperTriangularTwo_zero (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).offDiagColSum 0 = 0 := by
  simp [Matrix.offDiagColSum_def, Fin.univ_succ]

/-- Off-diagonal column sum of `upperTriangularTwo lam₁ lam₂ s` at column `1` is `|s|`. -/
@[simp]
theorem offDiagColSum_upperTriangularTwo_one (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).offDiagColSum 1 = |s| := by
  simp [Matrix.offDiagColSum_def, Fin.univ_succ]

/-- `upperTriangularTwo lam₁ lam₂ s` is strictly row-diagonal dominant iff
`|s| < |lam₁| ∧ lam₂ ≠ 0`. -/
theorem isStrictlyRowDiagDominant_upperTriangularTwo_iff (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).IsStrictlyRowDiagDominant ↔ |s| < |lam₁| ∧ lam₂ ≠ 0 := by
  rw [Matrix.isStrictlyRowDiagDominant_iff, Fin.forall_fin_two]
  simp [abs_pos]

/-- `upperTriangularTwo lam₁ lam₂ s` is strictly column-diagonal dominant iff
`lam₁ ≠ 0 ∧ |s| < |lam₂|`. -/
theorem isStrictlyColDiagDominant_upperTriangularTwo_iff (lam₁ lam₂ s : ℝ) :
    (upperTriangularTwo lam₁ lam₂ s).IsStrictlyColDiagDominant ↔ lam₁ ≠ 0 ∧ |s| < |lam₂| := by
  rw [Matrix.isStrictlyColDiagDominant_iff, Fin.forall_fin_two]
  simp [abs_pos]

private theorem trace_and_det_of_charpoly_eq_mul (A : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ)
    (hchar : A.charpoly = (X - C lam₁) * (X - C lam₂)) :
    A.trace = lam₁ + lam₂ ∧ A.det = lam₁ * lam₂ := by
  have heval0 := congrArg (Polynomial.eval 0) hchar
  have heval1 := congrArg (Polynomial.eval 1) hchar
  rw [Matrix.charpoly_fin_two] at heval0 heval1
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at heval0 heval1
  constructor <;> linarith

/-- **Real upper-triangularization (`Hurwitz.tex:177-181, 190`)**: every $2 \times 2$ real matrix
`A` whose characteristic polynomial factors over `ℝ` as `(X - C lam₁) * (X - C lam₂)` is real
similar to `upperTriangularTwo lam₁ lam₂ s` for some `s : ℝ`. -/
theorem exists_isSimilar_upperTriangularTwo_of_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam₁ lam₂ : ℝ) (hchar : A.charpoly = (X - C lam₁) * (X - C lam₂)) :
    ∃ s : ℝ, A.IsSimilar (upperTriangularTwo lam₁ lam₂ s) := by
  obtain ⟨htr, hdet⟩ := trace_and_det_of_charpoly_eq_mul A lam₁ lam₂ hchar
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  by_cases h01 : A 0 1 ≠ 0
  · refine ⟨1, ?_⟩
    let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
      { val := Matrix.of ![![(A 0 1)⁻¹, 0], ![(A 0 0 - lam₁) * (A 0 1)⁻¹, 1]]
        inv := Matrix.of ![![A 0 1, 0], ![lam₁ - A 0 0, 1]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring }
    refine ⟨P, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · field_simp
      ring
    · field_simp
    · field_simp
      linear_combination lam₁ * htr - hdet
    · field_simp
      linear_combination htr
  · push Not at h01
    have hfac : (A 0 0 - lam₁) * (A 1 1 - lam₁) = 0 := by
      linear_combination hdet - lam₁ * htr + A 1 0 * h01
    rcases mul_eq_zero.mp hfac with h00 | h11
    · have hA00 : A 0 0 = lam₁ := by linarith
      have hA11 : A 1 1 = lam₂ := by linarith
      by_cases h10 : A 1 0 = 0
      · refine ⟨0, ?_⟩
        have hA : A = upperTriangularTwo lam₁ lam₂ 0 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h01, h10, hA00, hA11]
        rw [hA]
      · refine ⟨A 1 0, ?_⟩
        let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
          { val := Matrix.of ![![0, 1], ![1, (lam₂ - lam₁) * (A 1 0)⁻¹]]
            inv := Matrix.of ![![(lam₁ - lam₂) * (A 1 0)⁻¹, 1], ![1, 0]]
            val_inv := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring
            inv_val := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring }
        refine ⟨P, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01, hA00,
            hA11] <;>
          field_simp <;> ring
    · refine ⟨A 1 0, ?_⟩
      let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
        { val := Matrix.of ![![0, 1], ![1, 0]]
          inv := Matrix.of ![![0, 1], ![1, 0]]
          val_inv := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          inv_val := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
      refine ⟨P, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01] <;>
        linarith

/-- **Equation (3) (`Hurwitz.tex:191-194`)**: conjugating `upperTriangularTwo lam₁ lam₂ s` by
the nonsingular diagonal matrix $\bar{P} = \mathrm{diag}(k_1, k_2)$ scales the superdiagonal
entry $s$ to $(k_1 s) / k_2$. -/
theorem diagonal_mul_upperTriangularTwo_mul_diagonal_inv (lam₁ lam₂ s k₁ k₂ : ℝ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    Matrix.diagonal ![k₁, k₂] * upperTriangularTwo lam₁ lam₂ s *
        Matrix.diagonal ![k₁⁻¹, k₂⁻¹] =
      upperTriangularTwo lam₁ lam₂ (k₁ * s / k₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;> field_simp

/-- `upperTriangularTwo lam₁ lam₂ s` is real similar to
`upperTriangularTwo lam₁ lam₂ (k₁ * s / k₂)` for any nonzero `k₁, k₂ : ℝ`. -/
theorem isSimilar_upperTriangularTwo_scale (lam₁ lam₂ s k₁ k₂ : ℝ)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (upperTriangularTwo lam₁ lam₂ s).IsSimilar
      (upperTriangularTwo lam₁ lam₂ (k₁ * s / k₂)) := by
  let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    { val := Matrix.diagonal ![k₁, k₂]
      inv := Matrix.diagonal ![k₁⁻¹, k₂⁻¹]
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hk₁, hk₂]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hk₁, hk₂] }
  exact ⟨P, diagonal_mul_upperTriangularTwo_mul_diagonal_inv lam₁ lam₂ s k₁ k₂ hk₁ hk₂⟩

/-- For any `lam₁ lam₂ s ε : ℝ` with `0 < ε`, there exists `β : ℝ` with `|β| < ε` such that
`upperTriangularTwo lam₁ lam₂ s` is real similar to `upperTriangularTwo lam₁ lam₂ β`. -/
theorem exists_abs_lt_isSimilar_upperTriangularTwo (lam₁ lam₂ s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, |β| < ε ∧
      (upperTriangularTwo lam₁ lam₂ s).IsSimilar (upperTriangularTwo lam₁ lam₂ β) := by
  let k₁ : ℝ := ε / 2
  let k₂ : ℝ := |s| + 1
  have hk₁_pos : 0 < k₁ := by positivity
  have hk₂_pos : 0 < k₂ := by positivity
  refine ⟨k₁ * s / k₂, ?_,
    isSimilar_upperTriangularTwo_scale lam₁ lam₂ s k₁ k₂ hk₁_pos.ne' hk₂_pos.ne'⟩
  rw [abs_div, abs_mul, abs_of_pos hk₁_pos, abs_of_pos hk₂_pos]
  have hle : (ε / 2) * |s| / (|s| + 1) ≤ ε / 2 := by
    rw [div_le_iff₀ hk₂_pos]
    nlinarith [abs_nonneg s]
  linarith

/-- Any $2 \times 2$ real matrix with characteristic polynomial `(X - C lam₁) * (X - C lam₂)` and
`lam₁ < 0`, `lam₂ < 0` is Hurwitz stable (`Matrix.IsHurwitzStable`). -/
theorem isHurwitzStable_of_charpoly_eq_real_neg (A : Matrix (Fin 2) (Fin 2) ℝ)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0)
    (hchar : A.charpoly = (X - C lam₁) * (X - C lam₂)) :
    A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, hchar]
  intro z hz
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
     Complex.real_smul, mul_one, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with rfl | rfl <;> simp [hlam₁, hlam₂]

/-- **Lemma 1 (`\label{lemma:lreal_eigenvalue}`, `Hurwitz.tex:176-188`)**: for any $2 \times 2$
real matrix `A` with real eigenvalues `lam₁ < 0` and `lam₂ < 0`
(`A.charpoly = (X - C lam₁) * (X - C lam₂)`), `A` is real similar to a real upper-triangular
matrix $B_1 = \begin{bmatrix} \lambda_1 & s \\ 0 & \lambda_2 \end{bmatrix}$ and furthermore real
similar to a strictly row- and column-diagonal dominant real matrix
$B_2 = \begin{bmatrix} \lambda_1 & \beta \\ 0 & \lambda_2 \end{bmatrix}$ with
$|\beta| < |\lambda_1|$ and $|\beta| < |\lambda_2|$. -/
theorem lemma_lreal_eigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) {lam₁ lam₂ : ℝ}
    (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0)
    (hchar : A.charpoly = (X - C lam₁) * (X - C lam₂)) :
    (∃ s : ℝ, A.IsSimilar (upperTriangularTwo lam₁ lam₂ s)) ∧
      (∃ β : ℝ, |β| < |lam₁| ∧ |β| < |lam₂| ∧
        A.IsSimilar (upperTriangularTwo lam₁ lam₂ β) ∧
        (upperTriangularTwo lam₁ lam₂ β).IsStrictlyRowDiagDominant ∧
        (upperTriangularTwo lam₁ lam₂ β).IsStrictlyColDiagDominant) := by
  obtain ⟨s, hs⟩ := exists_isSimilar_upperTriangularTwo_of_charpoly_eq A lam₁ lam₂ hchar
  refine ⟨⟨s, hs⟩, ?_⟩
  have hmin : 0 < min |lam₁| |lam₂| :=
    lt_min (abs_pos.mpr hlam₁.ne) (abs_pos.mpr hlam₂.ne)
  obtain ⟨β, hβ, hsβ⟩ := exists_abs_lt_isSimilar_upperTriangularTwo lam₁ lam₂ s hmin
  rw [lt_min_iff] at hβ
  refine ⟨β, hβ.1, hβ.2, hs.trans hsβ, ?_, ?_⟩
  · exact (isStrictlyRowDiagDominant_upperTriangularTwo_iff lam₁ lam₂ β).mpr ⟨hβ.1, hlam₂.ne⟩
  · exact (isStrictlyColDiagDominant_upperTriangularTwo_iff lam₁ lam₂ β).mpr ⟨hlam₁.ne, hβ.2⟩

/-- **Unnumbered Bullet Corollary (`Hurwitz.tex:197-200`)**: every $2 \times 2$ real matrix with
non-zero real eigenvalues $\lambda_1 \neq 0, \lambda_2 \neq 0$ is real similar to a strictly
row-diagonal dominant, strictly column-diagonal dominant, and strictly diagonal dominant real
matrix. -/
theorem real_similar_strictlyDiagDominant_of_real_nonzero_eigenvalues_fin_two
    (A : Matrix (Fin 2) (Fin 2) ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0)
    (hchar : A.charpoly = (X - C lam₁) * (X - C lam₂)) :
    IsRealSimilarToStrictlyRowDiagDominant A ∧
      IsRealSimilarToStrictlyColDiagDominant A ∧
      IsRealSimilarToStrictlyDiagDominant A := by
  obtain ⟨s, hs⟩ := exists_isSimilar_upperTriangularTwo_of_charpoly_eq A lam₁ lam₂ hchar
  have hmin : 0 < min |lam₁| |lam₂| := lt_min (abs_pos.mpr hlam₁) (abs_pos.mpr hlam₂)
  obtain ⟨β, hβ, hsβ⟩ := exists_abs_lt_isSimilar_upperTriangularTwo lam₁ lam₂ s hmin
  rw [lt_min_iff] at hβ
  have hrow : (upperTriangularTwo lam₁ lam₂ β).IsStrictlyRowDiagDominant :=
    (isStrictlyRowDiagDominant_upperTriangularTwo_iff lam₁ lam₂ β).mpr ⟨hβ.1, hlam₂⟩
  have hcol : (upperTriangularTwo lam₁ lam₂ β).IsStrictlyColDiagDominant :=
    (isStrictlyColDiagDominant_upperTriangularTwo_iff lam₁ lam₂ β).mpr ⟨hlam₁, hβ.2⟩
  have hsim : A.IsSimilar (upperTriangularTwo lam₁ lam₂ β) := hs.trans hsβ
  exact ⟨isRealSimilarToStrictlyRowDiagDominant_iff.mpr ⟨_, hsim, hrow⟩,
    isRealSimilarToStrictlyColDiagDominant_iff.mpr ⟨_, hsim, hcol⟩,
    isRealSimilarToStrictlyDiagDominant_iff.mpr ⟨_, hsim, IsStrictlyDiagDominant.row_of hrow⟩⟩

end RealEigenvalues

/-! ### 2. Subsection 3.2: Case II — Real Matrix with Complex Eigenvalues (`Hurwitz.tex:203-309`) -/

section ComplexEigenvalues

/-- The $2 \times 2$ real matrix parameterized by $(\alpha, \beta, x, y)$ from Eq. (5) of Lemma 2
and Eq. (7) of Lemma 3 (`Hurwitz.tex:217-222, 238-243`):
$$L = \begin{bmatrix} \alpha - x & y^{-1} \sqrt{\beta^2 + x^2} \\
  -y \sqrt{\beta^2 + x^2} & \alpha + x \end{bmatrix}.$$ -/
noncomputable def modalSimilarMatrix (α β x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α - x, y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)],
    ![-y * Real.sqrt (β ^ 2 + x ^ 2), α + x]]

/-- Definitional expansion of `modalSimilarMatrix`. -/
theorem modalSimilarMatrix_def (α β x y : ℝ) :
    modalSimilarMatrix α β x y =
      Matrix.of ![![α - x, y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)],
        ![-y * Real.sqrt (β ^ 2 + x ^ 2), α + x]] := by
  rfl

/-- Entrywise evaluation of `modalSimilarMatrix`. -/
@[simp, grind =]
theorem modalSimilarMatrix_apply (α β x y : ℝ) (i j : Fin 2) :
    modalSimilarMatrix α β x y i j =
      ![![α - x, y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)],
        ![-y * Real.sqrt (β ^ 2 + x ^ 2), α + x]] i j := by
  rfl

/-- Trace of `modalSimilarMatrix α β x y` is `2 * α`. -/
@[simp]
theorem trace_modalSimilarMatrix (α β x y : ℝ) :
    (modalSimilarMatrix α β x y).trace = 2 * α := by
  simp [Matrix.trace_fin_two]
  ring

/-- Determinant of `modalSimilarMatrix α β x y` for `y ≠ 0` is `α ^ 2 + β ^ 2`. -/
theorem det_modalSimilarMatrix (α β x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (modalSimilarMatrix α β x y).det = α ^ 2 + β ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [modalSimilarMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2) = β ^ 2 + x ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  calc
    (α - x) * (α + x) -
        y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2) * (-y * Real.sqrt (β ^ 2 + x ^ 2))
      = (α - x) * (α + x) +
          (y⁻¹ * y) * (Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2)) := by ring
    _ = (α - x) * (α + x) + 1 * (β ^ 2 + x ^ 2) := by rw [inv_mul_cancel₀ hy, hsq]
    _ = α ^ 2 + β ^ 2 := by ring

private noncomputable def lowerTriangularUnitTwo (a c d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := Matrix.of ![![a, 0], ![c, d]]
  inv := Matrix.of ![![a⁻¹, 0], ![-c * (a * d)⁻¹, d⁻¹]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring

/-- **Trace-and-determinant similarity to $J$ (`Hurwitz.tex:226-227`)**: any $2 \times 2$ real
matrix `K` with `K.trace = 2 * α` and `K.det = α ^ 2 + β ^ 2` ($\beta \neq 0$) is real similar
to $J = \begin{bmatrix} \alpha & \beta \\ -\beta & \alpha \end{bmatrix}$
(`Matrix.realModalBlock α β`). -/
theorem isSimilar_realModalBlock_of_trace_and_det {K : Matrix (Fin 2) (Fin 2) ℝ}
    {α β : ℝ} (hβ : β ≠ 0) (htr : K.trace = 2 * α) (hdet : K.det = α ^ 2 + β ^ 2) :
    (Matrix.realModalBlock α β).IsSimilar K := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  let x : ℝ := α - K 0 0
  have hK11 : K 1 1 = α + x := by
    dsimp [x]
    linarith
  have hbc : -K 0 1 * K 1 0 = β ^ 2 + x ^ 2 := by
    dsimp [x]
    linear_combination hdet - K 0 0 * htr
  have hpos : 0 < β ^ 2 + x ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hβ) (sq_nonneg x)
  have hb : K 0 1 ≠ 0 := by
    intro hb0
    rw [hb0] at hbc
    linarith
  refine ⟨lowerTriangularUnitTwo (K 0 1) x β hb hβ, ?_⟩
  dsimp only [x] at hbc hK11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerTriangularUnitTwo, x, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · field_simp
    ring
  · field_simp
  · field_simp
    linear_combination hbc
  · field_simp
    linear_combination -hK11

/-- **Lemma 2 (`\label{lemma:real_2by2_complex}`, `Hurwitz.tex:205-233`)**: for $\beta \neq 0$,
the real modal matrix $J = \begin{bmatrix} \alpha & \beta \\ -\beta & \alpha \end{bmatrix}$
(`Matrix.realModalBlock α β`) and a $2 \times 2$ real matrix `K` are real similar if and only if
there exist $x, y \in \mathbb{R}$ with $y \neq 0$ such that `K = modalSimilarMatrix α β x y`. -/
theorem lemma_real_2by2_complex {α β : ℝ} (hβ : β ≠ 0) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.realModalBlock α β).IsSimilar K ↔
      ∃ x y : ℝ, y ≠ 0 ∧ K = modalSimilarMatrix α β x y := by
  constructor
  · intro hsim
    have htr : K.trace = 2 * α := hsim.symm.trace_eq.trans (trace_realModalBlock α β)
    have hdet : K.det = α ^ 2 + β ^ 2 :=
      hsim.symm.det_eq.trans (Matrix.det_realModalBlock α β)
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdet
    let x : ℝ := α - K 0 0
    have hK00 : K 0 0 = α - x := by dsimp [x]; ring
    have hK11 : K 1 1 = α + x := by dsimp [x]; linarith
    have hbc : -K 0 1 * K 1 0 = β ^ 2 + x ^ 2 := by
      dsimp [x]
      linear_combination hdet - K 0 0 * htr
    have hpos : 0 < β ^ 2 + x ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hβ) (sq_nonneg x)
    have hsqrt_pos : 0 < Real.sqrt (β ^ 2 + x ^ 2) := Real.sqrt_pos.mpr hpos
    have hb : K 0 1 ≠ 0 := by
      intro hb0
      rw [hb0] at hbc
      linarith
    let y : ℝ := Real.sqrt (β ^ 2 + x ^ 2) / K 0 1
    have hy : y ≠ 0 := div_ne_zero hsqrt_pos.ne' hb
    refine ⟨x, y, hy, ?_⟩
    have hsq : Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2) = β ^ 2 + x ^ 2 :=
      Real.mul_self_sqrt hpos.le
    have hK01 : K 0 1 = y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2) := by
      dsimp [y]
      have hne : Real.sqrt (β ^ 2 + x ^ 2) ≠ 0 := hsqrt_pos.ne'
      field_simp
    have hK10 : K 1 0 = -y * Real.sqrt (β ^ 2 + x ^ 2) := by
      dsimp [y]
      calc
        K 1 0 = -(β ^ 2 + x ^ 2) / K 0 1 := by
          rw [eq_div_iff hb]
          linarith
        _ = -(Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2)) / K 0 1 := by rw [hsq]
        _ = -(Real.sqrt (β ^ 2 + x ^ 2) / K 0 1) * Real.sqrt (β ^ 2 + x ^ 2) := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hK00, hK01, hK10, hK11]
  · rintro ⟨x, y, hy, rfl⟩
    exact isSimilar_realModalBlock_of_trace_and_det hβ
      (trace_modalSimilarMatrix α β x y) (det_modalSimilarMatrix α β x hy)

/-- Entrywise formulation of **Lemma 2 (`\label{lemma:real_2by2_complex}`, Eq. (5),
`Hurwitz.tex:216-222`)**. -/
theorem lemma_real_2by2_complex_entries {α β : ℝ} (hβ : β ≠ 0) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.realModalBlock α β).IsSimilar K ↔
      ∃ x y : ℝ, y ≠ 0 ∧
        K 0 0 = α - x ∧
        K 1 1 = α + x ∧
        K 0 1 = y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2) ∧
        K 1 0 = -y * Real.sqrt (β ^ 2 + x ^ 2) := by
  rw [lemma_real_2by2_complex hβ K]
  refine exists_congr fun x ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro rfl
    simp
  · rintro ⟨h00, h11, h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private theorem sq_add_sq_le_abs_sq_sub_sq_of_isDiagDominant_modalSimilarMatrix
    {α β x y : ℝ} (hy : y ≠ 0) (hdom : IsDiagDominant (modalSimilarMatrix α β x y)) :
    β ^ 2 + x ^ 2 ≤ |α ^ 2 - x ^ 2| := by
  have hmul :
      |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| * |-y * Real.sqrt (β ^ 2 + x ^ 2)| ≤
        |α - x| * |α + x| := by
    rcases isDiagDominant_iff.mp hdom with hrow | hcol
    · rw [Matrix.isRowDiagDominant_iff, Fin.forall_fin_two] at hrow
      have h0 : |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| ≤ |α - x| := by
        simpa [Matrix.offDiagRowSum_def, Fin.univ_succ] using hrow.1
      have h1 : |-y * Real.sqrt (β ^ 2 + x ^ 2)| ≤ |α + x| := by
        simpa [Matrix.offDiagRowSum_def, Fin.univ_succ] using hrow.2
      exact mul_le_mul h0 h1 (abs_nonneg _) (abs_nonneg _)
    · rw [Matrix.isColDiagDominant_iff, Fin.forall_fin_two] at hcol
      have h0 : |-y * Real.sqrt (β ^ 2 + x ^ 2)| ≤ |α - x| := by
        simpa [Matrix.offDiagColSum_def, Fin.univ_succ] using hcol.1
      have h1 : |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| ≤ |α + x| := by
        simpa [Matrix.offDiagColSum_def, Fin.univ_succ] using hcol.2
      calc
        |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| * |-y * Real.sqrt (β ^ 2 + x ^ 2)|
          = |-y * Real.sqrt (β ^ 2 + x ^ 2)| * |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| := mul_comm _ _
        _ ≤ |α - x| * |α + x| := mul_le_mul h0 h1 (abs_nonneg _) (abs_nonneg _)
  have hpos : 0 ≤ β ^ 2 + x ^ 2 := by positivity
  have hsq : Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2) = β ^ 2 + x ^ 2 :=
    Real.mul_self_sqrt hpos
  have hlhs :
      |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| * |-y * Real.sqrt (β ^ 2 + x ^ 2)| = β ^ 2 + x ^ 2 := by
    rw [← abs_mul]
    have hprod :
        (y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)) * (-y * Real.sqrt (β ^ 2 + x ^ 2)) =
          -(β ^ 2 + x ^ 2) := by
      calc
        (y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)) * (-y * Real.sqrt (β ^ 2 + x ^ 2))
          = -((y⁻¹ * y) * (Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2))) := by ring
        _ = -(1 * (β ^ 2 + x ^ 2)) := by rw [inv_mul_cancel₀ hy, hsq]
        _ = -(β ^ 2 + x ^ 2) := by ring
    rw [hprod, abs_neg, abs_of_nonneg hpos]
  have hrhs : |α - x| * |α + x| = |α ^ 2 - x ^ 2| := by
    rw [← abs_mul]
    ring_nf
  linarith

/-- **Lemma 3 Part 1 (`\label{lemma:impossible}`, Eqs. (7)–(10), `Hurwitz.tex:236-261`)**:
when $|\alpha| < |\beta|$, there is no choice of $x, y \in \mathbb{R}$ with $y \neq 0$ for which
$L = \mathrm{modalSimilarMatrix}\ \alpha\ \beta\ x\ y$ is (even non-strictly) diagonal dominant. -/
theorem not_isDiagDominant_modalSimilarMatrix {α β : ℝ} (hαβ : |α| < |β|) (x : ℝ) {y : ℝ}
    (hy : y ≠ 0) : ¬ IsDiagDominant (modalSimilarMatrix α β x y) := by
  intro hdom
  have h1 := sq_add_sq_le_abs_sq_sub_sq_of_isDiagDominant_modalSimilarMatrix hy hdom
  have h2 : |α ^ 2 - x ^ 2| ≤ α ^ 2 + x ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg α, sq_nonneg x]
  have h3 : α ^ 2 < β ^ 2 := sq_lt_sq.mpr hαβ
  linarith

/-- **Lemma 3 (`\label{lemma:impossible}`, `Hurwitz.tex:236-262`)**: when $|\alpha| < |\beta|$,
no matrix of the form `modalSimilarMatrix α β x y` ($y \neq 0$) is diagonal dominant, and
therefore the real modal block $J = \begin{bmatrix} \alpha & \beta \\ -\beta & \alpha \end{bmatrix}$
(`Matrix.realModalBlock α β`) is not real similar to any (non-strictly) diagonal dominant,
row-diagonal dominant, or column-diagonal dominant real matrix. -/
theorem lemma_impossible {α β : ℝ} (hαβ : |α| < |β|) :
    (∀ x y : ℝ, y ≠ 0 → ¬ IsDiagDominant (modalSimilarMatrix α β x y)) ∧
      ¬ IsRealSimilarToDiagDominant (Matrix.realModalBlock α β) ∧
      ¬ IsRealSimilarToRowDiagDominant (Matrix.realModalBlock α β) ∧
      ¬ IsRealSimilarToColDiagDominant (Matrix.realModalBlock α β) := by
  have hβ : β ≠ 0 := by
    have hpos : 0 < |β| := lt_of_le_of_lt (abs_nonneg α) hαβ
    exact abs_pos.mp hpos
  have hnot_dd : ¬ IsRealSimilarToDiagDominant (Matrix.realModalBlock α β) := by
    intro hdd
    rcases isRealSimilarToDiagDominant_iff.mp hdd with ⟨K, hsim, hK⟩
    obtain ⟨x, y, hy, rfl⟩ := (lemma_real_2by2_complex hβ K).mp hsim
    exact not_isDiagDominant_modalSimilarMatrix hαβ x hy hK
  refine ⟨fun x y hy ↦ not_isDiagDominant_modalSimilarMatrix hαβ x hy, hnot_dd, ?_, ?_⟩
  · intro hrow
    exact hnot_dd ((isRealSimilarToDiagDominant_iff_or _).mpr (Or.inl hrow))
  · intro hcol
    exact hnot_dd ((isRealSimilarToDiagDominant_iff_or _).mpr (Or.inr hcol))

/-- When $|\alpha| \le |\beta|$ and $\beta \neq 0$, no matrix of the form
`modalSimilarMatrix α β x y` ($y \neq 0$) is strictly diagonal dominant. -/
theorem not_isStrictlyDiagDominant_modalSimilarMatrix_of_abs_le {α β : ℝ} (hαβ : |α| ≤ |β|)
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ¬ IsStrictlyDiagDominant (modalSimilarMatrix α β x y) := by
  intro hstrict
  have hmul :
      |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| * |-y * Real.sqrt (β ^ 2 + x ^ 2)| <
        |α - x| * |α + x| := by
    rcases isStrictlyDiagDominant_iff.mp hstrict with hrow | hcol
    · rw [Matrix.isStrictlyRowDiagDominant_iff, Fin.forall_fin_two] at hrow
      have h0 : |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| < |α - x| := by
        simpa [Matrix.offDiagRowSum_def, Fin.univ_succ] using hrow.1
      have h1 : |-y * Real.sqrt (β ^ 2 + x ^ 2)| < |α + x| := by
        simpa [Matrix.offDiagRowSum_def, Fin.univ_succ] using hrow.2
      exact mul_lt_mul_of_nonneg_of_pos h0 h1.le (abs_nonneg _)
        (lt_of_le_of_lt (abs_nonneg _) h1)
    · rw [Matrix.isStrictlyColDiagDominant_iff, Fin.forall_fin_two] at hcol
      have h0 : |-y * Real.sqrt (β ^ 2 + x ^ 2)| < |α - x| := by
        simpa [Matrix.offDiagColSum_def, Fin.univ_succ] using hcol.1
      have h1 : |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| < |α + x| := by
        simpa [Matrix.offDiagColSum_def, Fin.univ_succ] using hcol.2
      calc
        |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| * |-y * Real.sqrt (β ^ 2 + x ^ 2)|
          = |-y * Real.sqrt (β ^ 2 + x ^ 2)| * |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| := mul_comm _ _
        _ < |α - x| * |α + x| :=
          mul_lt_mul_of_nonneg_of_pos h0 h1.le (abs_nonneg _)
            (lt_of_le_of_lt (abs_nonneg _) h1)
  have h1 :=
    sq_add_sq_le_abs_sq_sub_sq_of_isDiagDominant_modalSimilarMatrix hy hstrict.isDiagDominant
  have hpos : 0 ≤ β ^ 2 + x ^ 2 := by positivity
  have hsq : Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2) = β ^ 2 + x ^ 2 :=
    Real.mul_self_sqrt hpos
  have hlhs :
      |y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)| * |-y * Real.sqrt (β ^ 2 + x ^ 2)| = β ^ 2 + x ^ 2 := by
    rw [← abs_mul]
    have hprod :
        (y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)) * (-y * Real.sqrt (β ^ 2 + x ^ 2)) =
          -(β ^ 2 + x ^ 2) := by
      calc
        (y⁻¹ * Real.sqrt (β ^ 2 + x ^ 2)) * (-y * Real.sqrt (β ^ 2 + x ^ 2))
          = -((y⁻¹ * y) * (Real.sqrt (β ^ 2 + x ^ 2) * Real.sqrt (β ^ 2 + x ^ 2))) := by ring
        _ = -(1 * (β ^ 2 + x ^ 2)) := by rw [inv_mul_cancel₀ hy, hsq]
        _ = -(β ^ 2 + x ^ 2) := by ring
    rw [hprod, abs_neg, abs_of_nonneg hpos]
  have hrhs : |α - x| * |α + x| = |α ^ 2 - x ^ 2| := by
    rw [← abs_mul]
    ring_nf
  have h2 : |α ^ 2 - x ^ 2| ≤ α ^ 2 + x ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg α, sq_nonneg x]
  have h3 : α ^ 2 ≤ β ^ 2 := sq_le_sq.mpr hαβ
  linarith

/-- When $|\alpha| \le |\beta|$ and $\beta \neq 0$, `Matrix.realModalBlock α β` is not real
similar to any strictly diagonal dominant real matrix. -/
theorem not_isRealSimilarToStrictlyDiagDominant_realModalBlock_of_abs_le
    {α β : ℝ} (hβ : β ≠ 0) (hαβ : |α| ≤ |β|) :
    ¬ IsRealSimilarToStrictlyDiagDominant (Matrix.realModalBlock α β) := by
  intro hdd
  rcases isRealSimilarToStrictlyDiagDominant_iff.mp hdd with ⟨K, hsim, hK⟩
  obtain ⟨x, y, hy, rfl⟩ := (lemma_real_2by2_complex hβ K).mp hsim
  exact not_isStrictlyDiagDominant_modalSimilarMatrix_of_abs_le hαβ x hy hK

/-- Any $2 \times 2$ real matrix `A` with characteristic polynomial `(X - C α) ^ 2 + C (β ^ 2)`
and $\beta \neq 0$ is real similar to `Matrix.realModalBlock α β` (`Hurwitz.tex:266-270`). -/
theorem isSimilar_realModalBlock_of_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℝ)
    {α β : ℝ} (hβ : β ≠ 0) (hchar : A.charpoly = (X - C α) ^ 2 + C (β ^ 2)) :
    A.IsSimilar (Matrix.realModalBlock α β) := by
  have heval0 := congrArg (Polynomial.eval 0) hchar
  have heval1 := congrArg (Polynomial.eval 1) hchar
  rw [Matrix.charpoly_fin_two] at heval0 heval1
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at heval0 heval1
  have hdet : A.det = α ^ 2 + β ^ 2 := by linarith
  have htr : A.trace = 2 * α := by linarith
  exact (isSimilar_realModalBlock_of_trace_and_det hβ htr hdet).symm

/-- Any $2 \times 2$ real matrix `A` with characteristic polynomial `(X - C α) ^ 2 + C (β ^ 2)`
and $\alpha < 0$ is Hurwitz stable (`Matrix.IsHurwitzStable`). -/
theorem isHurwitzStable_of_charpoly_eq_complex (A : Matrix (Fin 2) (Fin 2) ℝ)
    {α β : ℝ} (hα : α < 0) (hchar : A.charpoly = (X - C α) ^ 2 + C (β ^ 2)) :
    A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, hchar]
  intro z hz
  simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, mul_one] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.add_im, Complex.mul_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hzim : z.im = 0 ∨ z.re = α := by
    have hfac : 2 * (z.re - α) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl h2
  rcases hzim with hzim | hzre
  · rw [hzim] at hre
    have h0 : z.re - α = 0 := by nlinarith [sq_nonneg (z.re - α), sq_nonneg β]
    linarith
  · linarith

/-- **Theorem 1 (`\label{thm:2by2}`, `Hurwitz.tex:265-281`)**: for any $2 \times 2$ real matrix
`A` with complex conjugate eigenvalues $\alpha \pm \beta i$ ($\beta \neq 0$,
`A.charpoly = (X - C α) ^ 2 + C (β ^ 2)`):
1. `A` is real similar to $B_1 = \begin{bmatrix} \alpha & \beta \\ -\beta & \alpha \end{bmatrix}$
   (`Matrix.realModalBlock α β`);
2. If $|\beta| < |\alpha|$, `A` is real similar to a strictly row-diagonal dominant, strictly
   column-diagonal dominant, and strictly diagonal dominant real matrix;
3. If $|\alpha| = |\beta|$, `A` is real similar to a non-strictly row-diagonal dominant,
   column-diagonal dominant, and diagonal dominant real matrix, and is not real similar to any
   strictly diagonal dominant real matrix;
4. If $|\alpha| < |\beta|$, `A` is not real similar to any (even non-strictly) diagonal dominant,
   row-diagonal dominant, or column-diagonal dominant real matrix. -/
theorem thm_2by2 (A : Matrix (Fin 2) (Fin 2) ℝ) {α β : ℝ} (hβ : β ≠ 0)
    (hchar : A.charpoly = (X - C α) ^ 2 + C (β ^ 2)) :
    A.IsSimilar (Matrix.realModalBlock α β) ∧
      (|β| < |α| →
        IsRealSimilarToStrictlyRowDiagDominant A ∧
          IsRealSimilarToStrictlyColDiagDominant A ∧
          IsRealSimilarToStrictlyDiagDominant A) ∧
      (|α| = |β| →
        IsRealSimilarToRowDiagDominant A ∧
          IsRealSimilarToColDiagDominant A ∧
          IsRealSimilarToDiagDominant A ∧
          ¬ IsRealSimilarToStrictlyDiagDominant A) ∧
      (|α| < |β| →
        ¬ IsRealSimilarToDiagDominant A ∧
          ¬ IsRealSimilarToRowDiagDominant A ∧
          ¬ IsRealSimilarToColDiagDominant A) := by
  have hsim : A.IsSimilar (Matrix.realModalBlock α β) :=
    isSimilar_realModalBlock_of_charpoly_eq A hβ hchar
  refine ⟨hsim, ?_, ?_, ?_⟩
  · intro hgt
    have hrow : (Matrix.realModalBlock α β).IsStrictlyRowDiagDominant :=
      (isStrictlyRowDiagDominant_realModalBlock_iff α β).mpr hgt
    have hcol : (Matrix.realModalBlock α β).IsStrictlyColDiagDominant :=
      (isStrictlyColDiagDominant_realModalBlock_iff α β).mpr hgt
    exact ⟨isRealSimilarToStrictlyRowDiagDominant_iff.mpr ⟨_, hsim, hrow⟩,
      isRealSimilarToStrictlyColDiagDominant_iff.mpr ⟨_, hsim, hcol⟩,
      isRealSimilarToStrictlyDiagDominant_iff.mpr ⟨_, hsim, IsStrictlyDiagDominant.row_of hrow⟩⟩
  · intro heq
    have hrow : (Matrix.realModalBlock α β).IsRowDiagDominant :=
      (isRowDiagDominant_realModalBlock_iff α β).mpr heq.symm.le
    have hcol : (Matrix.realModalBlock α β).IsColDiagDominant :=
      (isColDiagDominant_realModalBlock_iff α β).mpr heq.symm.le
    refine ⟨isRealSimilarToRowDiagDominant_iff.mpr ⟨_, hsim, hrow⟩,
      isRealSimilarToColDiagDominant_iff.mpr ⟨_, hsim, hcol⟩,
      isRealSimilarToDiagDominant_iff.mpr ⟨_, hsim, IsDiagDominant.row_of hrow⟩, ?_⟩
    intro hstrict
    rcases isRealSimilarToStrictlyDiagDominant_iff.mp hstrict with ⟨B, hAB, hB⟩
    exact not_isRealSimilarToStrictlyDiagDominant_realModalBlock_of_abs_le hβ heq.le
      (isRealSimilarToStrictlyDiagDominant_iff.mpr ⟨B, hsim.symm.trans hAB, hB⟩)
  · intro hlt
    obtain ⟨_, hnot_dd, hnot_row, hnot_col⟩ := lemma_impossible hlt
    refine ⟨?_, ?_, ?_⟩
    · intro hdd
      rcases isRealSimilarToDiagDominant_iff.mp hdd with ⟨B, hAB, hB⟩
      exact hnot_dd (isRealSimilarToDiagDominant_iff.mpr ⟨B, hsim.symm.trans hAB, hB⟩)
    · intro hrow
      rcases isRealSimilarToRowDiagDominant_iff.mp hrow with ⟨B, hAB, hB⟩
      exact hnot_row (isRealSimilarToRowDiagDominant_iff.mpr ⟨B, hsim.symm.trans hAB, hB⟩)
    · intro hcol
      rcases isRealSimilarToColDiagDominant_iff.mp hcol with ⟨B, hAB, hB⟩
      exact hnot_col (isRealSimilarToColDiagDominant_iff.mpr ⟨B, hsim.symm.trans hAB, hB⟩)

/-- **Theorem 1 Hurwitz specialization (`\label{thm:2by2}`, `Hurwitz.tex:265-277`)** with the
explicit Hurwitz hypothesis $\alpha < 0, \beta \neq 0$. -/
theorem thm_2by2_hurwitz (A : Matrix (Fin 2) (Fin 2) ℝ) {α β : ℝ} (hα : α < 0) (hβ : β ≠ 0)
    (hchar : A.charpoly = (X - C α) ^ 2 + C (β ^ 2)) :
    A.IsHurwitzStable ∧
      A.IsSimilar (Matrix.realModalBlock α β) ∧
      (|β| < |α| →
        IsRealSimilarToStrictlyRowDiagDominant A ∧
          IsRealSimilarToStrictlyColDiagDominant A ∧
          IsRealSimilarToStrictlyDiagDominant A) ∧
      (|α| = |β| →
        IsRealSimilarToRowDiagDominant A ∧
          IsRealSimilarToColDiagDominant A ∧
          IsRealSimilarToDiagDominant A ∧
          ¬ IsRealSimilarToStrictlyDiagDominant A) ∧
      (|α| < |β| →
        ¬ IsRealSimilarToDiagDominant A ∧
          ¬ IsRealSimilarToRowDiagDominant A ∧
          ¬ IsRealSimilarToColDiagDominant A) :=
  ⟨isHurwitzStable_of_charpoly_eq_complex A hα hchar, thm_2by2 A hβ hchar⟩

/-- **Unnumbered Bullet Corollary of Theorem 1 (`Hurwitz.tex:283-286`)**: every $2 \times 2$ real
matrix with complex eigenvalues $\lambda_{1,2} = \alpha \pm \beta i$ satisfying $|\alpha| > |\beta|$
($\beta \neq 0$) is real similar to a strictly row-diagonal dominant, strictly column-diagonal
dominant, and strictly diagonal dominant real matrix (without requiring `A` to be Hurwitz). -/
theorem real_similar_strictlyDiagDominant_of_complex_eigenvalues_abs_gt_fin_two
    (A : Matrix (Fin 2) (Fin 2) ℝ) {α β : ℝ} (hβ : β ≠ 0) (hgt : |β| < |α|)
    (hchar : A.charpoly = (X - C α) ^ 2 + C (β ^ 2)) :
    IsRealSimilarToStrictlyRowDiagDominant A ∧
      IsRealSimilarToStrictlyColDiagDominant A ∧
      IsRealSimilarToStrictlyDiagDominant A :=
  (thm_2by2 A hβ hchar).2.1 hgt

end ComplexEigenvalues

/-! ### 3. Lemma 4 (Complex Similarity) and Remark 1 (Transpose Duality) (`Hurwitz.tex:288-309`) -/

section ComplexSimilarityAndRemarkOne

/-- The complex transformation matrix
$P_3 = \begin{bmatrix} -i & -i \\ 1 & -1 \end{bmatrix}$ from Eq. (9) (`Hurwitz.tex:295`). -/
def complexModalTransform : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-Complex.I, -Complex.I], ![1, -1]]

/-- Definitional expansion of `complexModalTransform`. -/
theorem complexModalTransform_def :
    complexModalTransform = Matrix.of ![![-Complex.I, -Complex.I], ![1, -1]] := by
  rfl

/-- Entrywise evaluation of `complexModalTransform`. -/
@[simp, grind =]
theorem complexModalTransform_apply (i j : Fin 2) :
    complexModalTransform i j = ![![-Complex.I, -Complex.I], ![1, -1]] i j := by
  rfl

/-- The explicit inverse
$P_3^{-1} = \begin{bmatrix} i/2 & 1/2 \\ i/2 & -1/2 \end{bmatrix}$ of `complexModalTransform`. -/
noncomputable def complexModalTransformInv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.I / 2, (1 : ℂ) / 2], ![Complex.I / 2, -(1 : ℂ) / 2]]

/-- Definitional expansion of `complexModalTransformInv`. -/
theorem complexModalTransformInv_def :
    complexModalTransformInv =
      Matrix.of ![![Complex.I / 2, (1 : ℂ) / 2], ![Complex.I / 2, -(1 : ℂ) / 2]] := by
  rfl

/-- Entrywise evaluation of `complexModalTransformInv`. -/
@[simp, grind =]
theorem complexModalTransformInv_apply (i j : Fin 2) :
    complexModalTransformInv i j =
      ![![Complex.I / 2, (1 : ℂ) / 2], ![Complex.I / 2, -(1 : ℂ) / 2]] i j := by
  rfl

/-- `complexModalTransform * complexModalTransformInv = 1`. -/
theorem complexModalTransform_mul_inv :
    complexModalTransform * complexModalTransformInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; simp
  · ring
  · norm_num

/-- `complexModalTransformInv * complexModalTransform = 1`. -/
theorem complexModalTransformInv_mul :
    complexModalTransformInv * complexModalTransform = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; norm_num
  · ring_nf; simp
  · ring_nf; simp
  · ring_nf; norm_num

/-- **Equation (10) (`Hurwitz.tex:300`)**: conjugating the complexified real modal matrix
$B_1 = \begin{bmatrix} \alpha & \beta \\ -\beta & \alpha \end{bmatrix}$ by
$P_3 = \begin{bmatrix} -i & -i \\ 1 & -1 \end{bmatrix}$ yields the complex diagonal matrix
$\mathrm{diag}(\alpha + \beta i, \alpha - \beta i)$. -/
theorem complexModalTransform_conj_realModalBlock (α β : ℝ) :
    complexModalTransformInv * ((Matrix.realModalBlock α β).map (algebraMap ℝ ℂ)) *
        complexModalTransform =
      Matrix.diagonal ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

/-- `Matrix.realModalBlock α β` is complex similar to
`Matrix.diagonal ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I]`. -/
theorem isComplexSimilar_realModalBlock_diagonal (α β : ℝ) :
    IsComplexSimilar (Matrix.realModalBlock α β)
      (Matrix.diagonal ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I]) := by
  let P₃Inv : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    { val := complexModalTransformInv
      inv := complexModalTransform
      val_inv := complexModalTransformInv_mul
      inv_val := complexModalTransform_mul_inv }
  exact isComplexSimilar_iff.mpr ⟨P₃Inv, complexModalTransform_conj_realModalBlock α β⟩

/-- Spectral dichotomy for any $2 \times 2$ real Hurwitz matrix `A`: either `A` has two negative
real eigenvalues $\lambda_1 < 0, \lambda_2 < 0$
(`A.charpoly = (X - C lam₁) * (X - C lam₂)`), or `A` has a complex conjugate pair of eigenvalues
$\alpha \pm \beta i$ with $\alpha < 0$ and $\beta \neq 0$
(`A.charpoly = (X - C α) ^ 2 + C (β ^ 2)`). -/
theorem charpoly_dichotomy_of_isHurwitzStable_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHurwitzStable) :
    (∃ lam₁ lam₂ : ℝ, lam₁ < 0 ∧ lam₂ < 0 ∧
      A.charpoly = (X - C lam₁) * (X - C lam₂)) ∨
    (∃ α β : ℝ, α < 0 ∧ β ≠ 0 ∧
      A.charpoly = (X - C α) ^ 2 + C (β ^ 2)) := by
  by_cases hdisc : 0 ≤ A.trace ^ 2 - 4 * A.det
  · left
    let r : ℝ := Real.sqrt (A.trace ^ 2 - 4 * A.det)
    let lam₁ : ℝ := (A.trace - r) / 2
    let lam₂ : ℝ := (A.trace + r) / 2
    have hr_sq : r ^ 2 = A.trace ^ 2 - 4 * A.det := Real.sq_sqrt hdisc
    have hchar : A.charpoly = (X - C lam₁) * (X - C lam₂) := by
      rw [Matrix.charpoly_fin_two]
      have hsum : C lam₁ + C lam₂ = C A.trace := by
        rw [← map_add]
        congr 1
        dsimp [lam₁, lam₂]
        ring
      have hprod : C lam₁ * C lam₂ = C A.det := by
        rw [← map_mul]
        congr 1
        dsimp [lam₁, lam₂]
        linear_combination -hr_sq / 4
      calc
        X ^ 2 - C A.trace * X + C A.det
          = X ^ 2 - (C lam₁ + C lam₂) * X + C lam₁ * C lam₂ := by rw [hsum, hprod]
        _ = (X - C lam₁) * (X - C lam₂) := by ring
    have hlam₁ : lam₁ < 0 := by
      have hroot : aeval (lam₁ : ℂ) A.charpoly = 0 := by
        rw [hchar]
        simp
      simpa using (Matrix.isHurwitzStable_iff.mp hA) (lam₁ : ℂ) hroot
    have hlam₂ : lam₂ < 0 := by
      have hroot : aeval (lam₂ : ℂ) A.charpoly = 0 := by
        rw [hchar]
        simp
      simpa using (Matrix.isHurwitzStable_iff.mp hA) (lam₂ : ℂ) hroot
    exact ⟨lam₁, lam₂, hlam₁, hlam₂, hchar⟩
  · right
    push Not at hdisc
    let α : ℝ := A.trace / 2
    let β : ℝ := Real.sqrt (4 * A.det - A.trace ^ 2) / 2
    have hpos : 0 < 4 * A.det - A.trace ^ 2 := by linarith
    have hβ_pos : 0 < β := div_pos (Real.sqrt_pos.mpr hpos) zero_lt_two
    have hβ_sq : β ^ 2 = A.det - α ^ 2 := by
      dsimp [α, β]
      have hsq : Real.sqrt (4 * A.det - A.trace ^ 2) ^ 2 = 4 * A.det - A.trace ^ 2 :=
        Real.sq_sqrt hpos.le
      linear_combination hsq / 4
    have hchar : A.charpoly = (X - C α) ^ 2 + C (β ^ 2) := by
      rw [Matrix.charpoly_fin_two]
      have h2α : C A.trace = C (2 * α) := by
        congr 1
        dsimp [α]
        ring
      have hdet_eq : C A.det = C α ^ 2 + C (β ^ 2) := by
        rw [← map_pow, ← map_add]
        congr 1
        linarith
      rw [h2α, hdet_eq, map_mul, map_ofNat]
      ring
    have hα : α < 0 := by
      let z : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
      have hroot : aeval z A.charpoly = 0 := by
        rw [hchar]
        simp only [z, map_add, map_pow, map_sub, aeval_X, aeval_C,
          Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
        ring_nf
        simp [Complex.I_sq]
      have hre := (Matrix.isHurwitzStable_iff.mp hA) z hroot
      simpa [z] using hre
    exact ⟨α, β, hα, hβ_pos.ne', hchar⟩

private theorem isStrictlyRowDiagDominant_map_real_to_complex {n : Type*} [Fintype n]
    [DecidableEq n] {B : Matrix n n ℝ} (hB : B.IsStrictlyRowDiagDominant) :
    (B.map (algebraMap ℝ ℂ)).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff] at hB ⊢
  intro i
  simpa [Matrix.offDiagRowSum_def, Complex.norm_real] using hB i

private theorem isStrictlyColDiagDominant_map_real_to_complex {n : Type*} [Fintype n]
    [DecidableEq n] {B : Matrix n n ℝ} (hB : B.IsStrictlyColDiagDominant) :
    (B.map (algebraMap ℝ ℂ)).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff] at hB ⊢
  intro j
  simpa [Matrix.offDiagColSum_def, Complex.norm_real] using hB j

/-- **Lemma 4 (`\label{lemma:complex_similar}`, `Hurwitz.tex:289-304`)**: every $2 \times 2$ real
Hurwitz matrix `A` is complex similar to a strictly row-diagonal dominant, strictly
column-diagonal dominant, and strictly diagonal dominant complex matrix. -/
theorem lemma_complex_similar (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHurwitzStable) :
    IsComplexSimilarToStrictlyRowDiagDominant A ∧
      IsComplexSimilarToStrictlyColDiagDominant A ∧
      IsComplexSimilarToStrictlyDiagDominant A := by
  rcases charpoly_dichotomy_of_isHurwitzStable_fin_two hA with
    ⟨lam₁, lam₂, hlam₁, hlam₂, hchar⟩ | ⟨α, β, hα, hβ, hchar⟩
  · obtain ⟨_, β, _, _, hsim, hrow, hcol⟩ := lemma_lreal_eigenvalue A hlam₁ hlam₂ hchar
    have hcsim : IsComplexSimilar A ((upperTriangularTwo lam₁ lam₂ β).map (algebraMap ℝ ℂ)) :=
      isComplexSimilar_of_isSimilar hsim
    have hcrow := isStrictlyRowDiagDominant_map_real_to_complex hrow
    have hccol := isStrictlyColDiagDominant_map_real_to_complex hcol
    exact ⟨isComplexSimilarToStrictlyRowDiagDominant_iff.mpr ⟨_, hcsim, hcrow⟩,
      isComplexSimilarToStrictlyColDiagDominant_iff.mpr ⟨_, hcsim, hccol⟩,
      isComplexSimilarToStrictlyDiagDominant_iff.mpr
        ⟨_, hcsim, IsStrictlyDiagDominant.row_of hcrow⟩⟩
  · have hsim : A.IsSimilar (Matrix.realModalBlock α β) :=
      isSimilar_realModalBlock_of_charpoly_eq A hβ hchar
    let d : Fin 2 → ℂ := ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I]
    have hcsim : IsComplexSimilar A (Matrix.diagonal d) :=
      IsComplexSimilar.of_isSimilar_left hsim (isComplexSimilar_realModalBlock_diagonal α β)
    have hd_ne : ∀ i : Fin 2, d i ≠ 0 := by
      intro i
      fin_cases i
      · intro h0
        have hre := congrArg Complex.re h0
        simp [d] at hre
        linarith
      · intro h0
        have hre := congrArg Complex.re h0
        simp [d] at hre
        linarith
    have hrow : (Matrix.diagonal d).IsStrictlyRowDiagDominant :=
      (Matrix.isStrictlyRowDiagDominant_diagonal_iff d).mpr hd_ne
    have hcol : (Matrix.diagonal d).IsStrictlyColDiagDominant := by
      rw [Matrix.isStrictlyColDiagDominant_iff_transpose, Matrix.diagonal_transpose]
      exact hrow
    exact ⟨isComplexSimilarToStrictlyRowDiagDominant_iff.mpr ⟨_, hcsim, hrow⟩,
      isComplexSimilarToStrictlyColDiagDominant_iff.mpr ⟨_, hcsim, hcol⟩,
      isComplexSimilarToStrictlyDiagDominant_iff.mpr
        ⟨_, hcsim, IsStrictlyDiagDominant.row_of hrow⟩⟩

/-- **Remark 1 (`Hurwitz.tex:307-309`)**: every $2 \times 2$ real matrix `A` is real similar to its
transpose `Aᵀ`. -/
theorem isSimilar_transpose_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.IsSimilar Aᵀ := by
  by_cases h01 : A 0 1 ≠ 0
  · let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
      { val := Matrix.of ![![A 0 0 - A 1 1, A 0 1], ![A 0 1, 0]]
        inv := Matrix.of
          ![![0, (A 0 1)⁻¹], ![(A 0 1)⁻¹, (A 1 1 - A 0 0) * (A 0 1)⁻¹ * (A 0 1)⁻¹]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring }
    refine ⟨P, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> ring
  · push Not at h01
    by_cases h10 : A 1 0 ≠ 0
    · let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
        { val := Matrix.of ![![0, A 1 0], ![A 1 0, A 1 1 - A 0 0]]
          inv := Matrix.of
            ![![(A 0 0 - A 1 1) * (A 1 0)⁻¹ * (A 1 0)⁻¹, (A 1 0)⁻¹], ![(A 1 0)⁻¹, 0]]
          val_inv := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
          inv_val := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring }
      refine ⟨P, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h01] <;>
        field_simp <;> ring
    · push Not at h10
      have hsymm : Aᵀ = A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10]
      rw [hsymm]

/-- **Remark 1 row/column equivalence (`Hurwitz.tex:307-309`)**: for every $2 \times 2$ real
matrix `A`, real similarity to a row-diagonal dominant matrix is equivalent to real similarity to a
column-diagonal dominant matrix (both non-strict and strict). -/
theorem remark_one_row_iff_col_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (IsRealSimilarToRowDiagDominant A ↔ IsRealSimilarToColDiagDominant A) ∧
      (IsRealSimilarToStrictlyRowDiagDominant A ↔ IsRealSimilarToStrictlyColDiagDominant A) :=
  ⟨isRealSimilarToRowDiagDominant_iff_col_of_isSimilar_transpose (isSimilar_transpose_fin_two A),
    isRealSimilarToStrictlyRowDiagDominant_iff_col_of_isSimilar_transpose
      (isSimilar_transpose_fin_two A)⟩

end ComplexSimilarityAndRemarkOne

end Papers.arxiv_2302_11678
