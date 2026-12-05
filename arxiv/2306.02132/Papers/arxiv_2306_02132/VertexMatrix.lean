module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2306_02132.Dynamics
public import Papers.arxiv_2306_02132.LiftedPolytope

/-!
# Half-Difference Vertex Matrices, Nonnegative Factorizations, and Left-Product Error Bounds

Formalization of the vertex/incidence matrices $E_N$ and $\mathcal{E}_N = E_N \otimes I_2$, the
convex-hull nonnegative-matrix factorization principle, pairwise displacement error bounds from
$\mathcal{E}_N^\top \varepsilon_k$, and the left-matrix-product trajectory and telescoping operator
norm estimates of Section III-B of Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, *Formation
Control with Unknown Directions and General Coupling Coefficients* (`arXiv:2306.02132v1`).

1. **Off-diagonal index pairs and half-difference vertex matrices**:
   ordered off-diagonal pairs `Papers.arxiv_2306_02132.OffDiagPair`, vertex matrix
   `Papers.arxiv_2306_02132.diffVertexMatrix` ($E_N$), Kronecker-lifted planar vertex matrix
   `Papers.arxiv_2306_02132.liftedDiffVertexMatrix` ($\mathcal{E}_N = E_N \otimes I_2$), column
   evaluations and injectivity, column-range identities recovering
   `Papers.arxiv_2306_02132.diffHalfVertices` and
   `Papers.arxiv_2306_02132.liftedDiffHalfVertices`, unit induced $\ell_1$ operator norms, and
   the intertwining column $\ell_1$ lower bound
   `Papers.arxiv_2306_02132.vecNormL1_col_le_maxColL1Norm_of_mul_liftedDiffVertexMatrix_eq`.
2. **Pairwise relative displacement extraction from $\mathcal{E}_N^\top \varepsilon$**:
   coordinate evaluation
   `Papers.arxiv_2306_02132.liftedDiffVertexMatrix_transpose_mulVec_apply`, the uniform pairwise
   relative error bound `Papers.arxiv_2306_02132.norm_sub_formationError_le_two_mul`, and
   convergence transfer
   `Papers.arxiv_2306_02132.tendsto_sub_formationError_of_tendsto_liftedDiffVertexMatrix`.
3. **Convex-hull invariance to nonnegative matrix factorization**:
   `Papers.arxiv_2306_02132.exists_nonneg_matrix_mul_liftedDiffVertexMatrix_eq`, turning any
   linear map sending $\overline{\mathcal{V}}$ into $c \cdot \mathrm{conv}(\overline{\mathcal{V}})$
   ($c \ge 0$) into a nonnegative intertwining matrix $M$ with $T \mathcal{E}_N = \mathcal{E}_N M$
   and $\|M\|_1 \le c$.
4. **Left-multiplied discrete-time matrix products and error norm bounds**:
   left transition product `Papers.arxiv_2306_02132.leftStepProd`, closed-form centered
   trajectory formula `Papers.arxiv_2306_02132.formationErrorVec_eq_leftStepProd`, step-matrix
   transpose identity
   `Papers.arxiv_2306_02132.transpose_one_sub_smul_agentRotBlock_outLaplacian`, intertwining
   product estimate
   `Papers.arxiv_2306_02132.transpose_leftStepProd_mul_liftedDiffVertexMatrix`, and telescoping
   formation error norm bounds
   `Papers.arxiv_2306_02132.norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le` and
   `Papers.arxiv_2306_02132.norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le_prod`.

## Main declarations

- `Papers.arxiv_2306_02132.OffDiagPair`, `Papers.arxiv_2306_02132.nonempty_offDiagPair`,
  `Papers.arxiv_2306_02132.card_offDiagPair`, `Papers.arxiv_2306_02132.diffVertexMatrix`,
  `Papers.arxiv_2306_02132.liftedDiffVertexMatrix`,
  `Papers.arxiv_2306_02132.liftedDiffVertexMatrix_col`,
  `Papers.arxiv_2306_02132.mul_liftedDiffVertexMatrix_col`,
  `Papers.arxiv_2306_02132.col_diffVertexMatrix_injective`,
  `Papers.arxiv_2306_02132.col_liftedDiffVertexMatrix_injective`,
  `Papers.arxiv_2306_02132.range_col_diffVertexMatrix`,
  `Papers.arxiv_2306_02132.range_col_liftedDiffVertexMatrix`
- `Papers.arxiv_2306_02132.maxColL1Norm_diffVertexMatrix`,
  `Papers.arxiv_2306_02132.maxColL1Norm_liftedDiffVertexMatrix`,
  `Papers.arxiv_2306_02132.vecNormL1_col_le_maxColL1Norm_of_mul_liftedDiffVertexMatrix_eq`
- `Papers.arxiv_2306_02132.liftedDiffVertexMatrix_transpose_mulVec_apply`,
  `Papers.arxiv_2306_02132.norm_sub_formationError_le_two_mul`,
  `Papers.arxiv_2306_02132.tendsto_sub_formationError_of_tendsto_liftedDiffVertexMatrix`
- `Papers.arxiv_2306_02132.exists_nonneg_matrix_mul_liftedDiffVertexMatrix_eq`
- `Papers.arxiv_2306_02132.leftStepProd`, `Papers.arxiv_2306_02132.transpose_leftStepProd`,
  `Papers.arxiv_2306_02132.formationErrorVec_eq_leftStepProd`,
  `Papers.arxiv_2306_02132.transpose_one_sub_smul_agentRotBlock_outLaplacian`,
  `Papers.arxiv_2306_02132.transpose_leftStepProd_mul_liftedDiffVertexMatrix_eq`,
  `Papers.arxiv_2306_02132.transpose_leftStepProd_mul_liftedDiffVertexMatrix`,
  `Papers.arxiv_2306_02132.norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le`,
  `Papers.arxiv_2306_02132.norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le_prod`

## Source correspondence

- `P2a.tex` (`arXiv:2306.02132v1`), `\label{S32}`:
  - Vertex matrices $E_N$ and $\mathcal{E}_N = E_N \otimes I_2$ (p. 4):
    `Papers.arxiv_2306_02132.OffDiagPair`, `Papers.arxiv_2306_02132.nonempty_offDiagPair`,
    `Papers.arxiv_2306_02132.card_offDiagPair`, `Papers.arxiv_2306_02132.diffVertexMatrix`,
    `Papers.arxiv_2306_02132.liftedDiffVertexMatrix`,
    `Papers.arxiv_2306_02132.liftedDiffVertexMatrix_col`,
    `Papers.arxiv_2306_02132.mul_liftedDiffVertexMatrix_col`,
    `Papers.arxiv_2306_02132.range_col_diffVertexMatrix`,
    `Papers.arxiv_2306_02132.range_col_liftedDiffVertexMatrix`,
    `Papers.arxiv_2306_02132.maxColL1Norm_diffVertexMatrix`,
    `Papers.arxiv_2306_02132.maxColL1Norm_liftedDiffVertexMatrix`,
    `Papers.arxiv_2306_02132.vecNormL1_col_le_maxColL1Norm_of_mul_liftedDiffVertexMatrix_eq`.
  - `\label{lemma6}` (convex-hull nonnegative factorization and centering transpose reduction):
    `Papers.arxiv_2306_02132.exists_nonneg_matrix_mul_liftedDiffVertexMatrix_eq`,
    `Papers.arxiv_2306_02132.transpose_one_sub_smul_agentRotBlock_outLaplacian`.
  - `\label{theorem1}`, `\label{eq11}` (left-product error trajectory, telescoping
    norm estimate, and pairwise relative displacement extraction):
    `Papers.arxiv_2306_02132.leftStepProd`, `Papers.arxiv_2306_02132.transpose_leftStepProd`,
    `Papers.arxiv_2306_02132.formationErrorVec_eq_leftStepProd`,
    `Papers.arxiv_2306_02132.transpose_leftStepProd_mul_liftedDiffVertexMatrix_eq`,
    `Papers.arxiv_2306_02132.transpose_leftStepProd_mul_liftedDiffVertexMatrix`,
    `Papers.arxiv_2306_02132.norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le`,
    `Papers.arxiv_2306_02132.norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le_prod`,
    `Papers.arxiv_2306_02132.liftedDiffVertexMatrix_transpose_mulVec_apply`,
    `Papers.arxiv_2306_02132.norm_sub_formationError_le_two_mul`,
    `Papers.arxiv_2306_02132.tendsto_sub_formationError_of_tendsto_liftedDiffVertexMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02132

open Finset Function Set Convex Matrix PaperLib.Matrix
open scoped Kronecker Pointwise

private lemma maxColL1Norm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    maxColL1Norm (A * B) ≤ maxColL1Norm A * maxColL1Norm B := by
  refine (maxColL1Norm_le_iff _).mpr
    ⟨mul_nonneg (maxColL1Norm_nonneg A) (maxColL1Norm_nonneg B), fun j ↦ ?_⟩
  rw [colL1Norm_def]
  calc ∑ i : l, ‖(A * B) i j‖
      = ∑ i : l, |∑ k : m, A i k * B k j| := by
        simp_rw [Matrix.mul_apply, Real.norm_eq_abs]
    _ ≤ ∑ i : l, ∑ k : m, |A i k| * |B k j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun k ↦ A i k * B k j) Finset.univ
    _ = ∑ k : m, (∑ i : l, |A i k|) * |B k j| := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
    _ ≤ ∑ k : m, maxColL1Norm A * |B k j| := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa only [colL1Norm_def, Real.norm_eq_abs] using colL1Norm_le_maxColL1Norm A k
    _ = maxColL1Norm A * ∑ k : m, |B k j| := (Finset.mul_sum _ _ _).symm
    _ ≤ maxColL1Norm A * maxColL1Norm B := by
        refine mul_le_mul_of_nonneg_left ?_ (maxColL1Norm_nonneg A)
        simpa only [colL1Norm_def, Real.norm_eq_abs] using colL1Norm_le_maxColL1Norm B j

/-! ### 1. Off-Diagonal Index Pairs and Half-Difference Vertex Matrices -/

section VertexMatrices

/-- Ordered off-diagonal index pairs `(p, q)` with `p ≠ q` on an agent index type `ι`. -/
abbrev OffDiagPair (ι : Type*) : Type _ := {pq : ι × ι // pq.1 ≠ pq.2}

/-- On a nontrivial index type `ι`, `OffDiagPair ι` is nonempty. -/
theorem nonempty_offDiagPair {ι : Type*} [Nontrivial ι] : Nonempty (OffDiagPair ι) :=
  let ⟨p, q, hpq⟩ := exists_pair_ne ι
  ⟨⟨(p, q), hpq⟩⟩

local instance instNonemptyOffDiagPair {ι : Type*} [Nontrivial ι] : Nonempty (OffDiagPair ι) :=
  nonempty_offDiagPair

/-- Cardinality of `OffDiagPair ι` on a finite index type `ι` equals
`Fintype.card ι * (Fintype.card ι - 1)`. -/
theorem card_offDiagPair (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (OffDiagPair ι) = Fintype.card ι * (Fintype.card ι - 1) := by
  have hfilter :
      (Finset.univ.filter fun pq : ι × ι ↦ pq.1 ≠ pq.2) = Finset.univ.offDiag := by
    ext pq
    simp [Finset.mem_offDiag]
  rw [Fintype.card_subtype, hfilter, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]

/-- Half-difference vertex matrix $E_\iota$ whose column indexed by `pq : OffDiagPair ι` is
`diffHalfVec pq.1.1 pq.1.2`. -/
@[expose] noncomputable def diffVertexMatrix (ι : Type*) [DecidableEq ι] :
    Matrix ι (OffDiagPair ι) ℝ :=
  Matrix.of fun i pq ↦ diffHalfVec pq.1.1 pq.1.2 i

theorem diffVertexMatrix_def (ι : Type*) [DecidableEq ι] :
    diffVertexMatrix ι = Matrix.of fun i pq ↦ diffHalfVec pq.1.1 pq.1.2 i := rfl

@[simp, grind =] theorem diffVertexMatrix_apply {ι : Type*} [DecidableEq ι]
    (i : ι) (pq : OffDiagPair ι) :
    diffVertexMatrix ι i pq = diffHalfVec pq.1.1 pq.1.2 i := rfl

/-- Column `pq` of `diffVertexMatrix ι` is `diffHalfVec pq.1.1 pq.1.2`. -/
theorem diffVertexMatrix_col (ι : Type*) [DecidableEq ι] (pq : OffDiagPair ι) :
    (fun i ↦ diffVertexMatrix ι i pq) = diffHalfVec pq.1.1 pq.1.2 := rfl

/-- Columns of `diffVertexMatrix ι` are pairwise distinct across `OffDiagPair ι`. -/
theorem col_diffVertexMatrix_injective (ι : Type*) [DecidableEq ι] :
    Function.Injective (fun pq : OffDiagPair ι ↦ fun i ↦ diffVertexMatrix ι i pq) := by
  intro pq₁ pq₂ hcol
  obtain ⟨hp, hq⟩ := (diffHalfVec_injOn_offDiag pq₁.2 pq₂.2).mp hcol
  exact Subtype.ext (Prod.ext hp hq)

/-- The set of columns of `diffVertexMatrix ι` equals `diffHalfVertices ι`. -/
theorem range_col_diffVertexMatrix (ι : Type*) [DecidableEq ι] :
    Set.range (fun pq : OffDiagPair ι ↦ fun i ↦ diffVertexMatrix ι i pq) =
      diffHalfVertices ι := by
  ext v
  rw [Set.mem_range, mem_diffHalfVertices_iff]
  exact ⟨fun ⟨pq, hpq⟩ ↦ ⟨pq.1.1, pq.1.2, pq.2, hpq.symm⟩,
    fun ⟨p, q, hpq, hv⟩ ↦ ⟨⟨(p, q), hpq⟩, hv.symm⟩⟩

/-- Lifted planar half-difference vertex matrix $\mathcal{E}_\iota = E_\iota \otimes I_2$ indexed
by `ι × Fin 2` and `OffDiagPair ι × Fin 2`. -/
@[expose] noncomputable def liftedDiffVertexMatrix (ι : Type*) [DecidableEq ι] :
    Matrix (ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ :=
  diffVertexMatrix ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem liftedDiffVertexMatrix_def (ι : Type*) [DecidableEq ι] :
    liftedDiffVertexMatrix ι = diffVertexMatrix ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

@[simp, grind =] theorem liftedDiffVertexMatrix_apply {ι : Type*} [DecidableEq ι]
    (ia : ι × Fin 2) (pqj : OffDiagPair ι × Fin 2) :
    liftedDiffVertexMatrix ι ia pqj =
      if ia.2 = pqj.2 then diffHalfVec pqj.1.1.1 pqj.1.1.2 ia.1 else 0 := by
  simp [liftedDiffVertexMatrix_def, Matrix.one_apply]

/-- Column `(pq, j)` of `liftedDiffVertexMatrix ι` is `liftedDiffHalfVec pq.1.1 pq.1.2 j`. -/
theorem liftedDiffVertexMatrix_col (ι : Type*) [DecidableEq ι]
    (pq : OffDiagPair ι) (j : Fin 2) :
    (fun ia ↦ liftedDiffVertexMatrix ι ia (pq, j)) =
      liftedDiffHalfVec pq.1.1 pq.1.2 j := by
  ext ia
  simp

/-- Columns of `liftedDiffVertexMatrix ι` are pairwise distinct across `OffDiagPair ι × Fin 2`. -/
theorem col_liftedDiffVertexMatrix_injective (ι : Type*) [DecidableEq ι] :
    Function.Injective
      (fun pqj : OffDiagPair ι × Fin 2 ↦ fun ia ↦ liftedDiffVertexMatrix ι ia pqj) := by
  rintro ⟨pq₁, j₁⟩ ⟨pq₂, j₂⟩ hcol
  have hj : j₁ = j₂ := by
    by_contra hne
    have heval := congrFun hcol (pq₁.1.1, j₁)
    simp only [liftedDiffVertexMatrix_apply, ↓reduceIte, hne, diffHalfVec_apply,
      pq₁.2] at heval
    norm_num at heval
  subst hj
  have hdiff : diffHalfVec pq₁.1.1 pq₁.1.2 = diffHalfVec pq₂.1.1 pq₂.1.2 := by
    ext i
    simpa using congrFun hcol (i, j₁)
  exact Prod.ext (col_diffVertexMatrix_injective ι hdiff) rfl

/-- Column `(pq, j)` of `T * liftedDiffVertexMatrix ι` equals
`T *ᵥ liftedDiffHalfVec pq.1.1 pq.1.2 j`. -/
theorem mul_liftedDiffVertexMatrix_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (pq : OffDiagPair ι) (j : Fin 2) :
    (fun ia ↦ (T * liftedDiffVertexMatrix ι) ia (pq, j)) =
      T *ᵥ liftedDiffHalfVec pq.1.1 pq.1.2 j := by
  ext ia
  simp only [Matrix.mul_apply, mulVec, dotProduct, ← liftedDiffVertexMatrix_col]

/-- The set of columns of `liftedDiffVertexMatrix ι` equals `liftedDiffHalfVertices ι`. -/
theorem range_col_liftedDiffVertexMatrix (ι : Type*) [DecidableEq ι] :
    Set.range (fun pqj : OffDiagPair ι × Fin 2 ↦ fun ia ↦ liftedDiffVertexMatrix ι ia pqj) =
      liftedDiffHalfVertices ι := by
  ext w
  rw [Set.mem_range, mem_liftedDiffHalfVertices_iff]
  constructor
  · rintro ⟨⟨pq, j⟩, rfl⟩
    exact ⟨pq.1.1, pq.1.2, pq.2, j, liftedDiffVertexMatrix_col ι pq j⟩
  · rintro ⟨p, q, hpq, j, rfl⟩
    exact ⟨(⟨(p, q), hpq⟩, j), liftedDiffVertexMatrix_col ι ⟨(p, q), hpq⟩ j⟩

/-- On any nontrivial finite index type `ι`, the induced $\ell_1$ operator norm of
`diffVertexMatrix ι` is `1`. -/
theorem maxColL1Norm_diffVertexMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    maxColL1Norm (diffVertexMatrix ι) = 1 := by
  rw [maxColL1Norm_eq_sup']
  have hcol : ∀ pq : OffDiagPair ι, ∑ i : ι, |diffVertexMatrix ι i pq| = 1 := fun pq ↦ by
    rw [← vecNormL1_real_eq]
    exact vecNormL1_diffHalfVec_of_ne pq.2
  simp_rw [hcol]
  exact Finset.sup'_const Finset.univ_nonempty 1

/-- On any nontrivial finite index type `ι`, the induced $\ell_1$ operator norm of
`liftedDiffVertexMatrix ι` is `1`. -/
theorem maxColL1Norm_liftedDiffVertexMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] :
    maxColL1Norm (liftedDiffVertexMatrix ι) = 1 := by
  rw [maxColL1Norm_eq_sup']
  have hcol : ∀ pqj : OffDiagPair ι × Fin 2,
      ∑ ia : ι × Fin 2, |liftedDiffVertexMatrix ι ia pqj| = 1 := fun ⟨pq, j⟩ ↦ by
    rw [← vecNormL1_real_eq, liftedDiffVertexMatrix_col]
    exact vecNormL1_liftedDiffHalfVec_of_ne pq.2 j
  simp_rw [hcol]
  exact Finset.sup'_const Finset.univ_nonempty 1

/-- Lower bound on `maxColL1Norm M` for any intertwining matrix `M` satisfying
`T * liftedDiffVertexMatrix ι = liftedDiffVertexMatrix ι * M`: every transformed vertex column has
vector $\ell_1$ norm at most `maxColL1Norm M`. -/
theorem vecNormL1_col_le_maxColL1Norm_of_mul_liftedDiffVertexMatrix_eq {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {T : Matrix (ι × Fin 2) (ι × Fin 2) ℝ}
    {M : Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ}
    (hTM : T * liftedDiffVertexMatrix ι = liftedDiffVertexMatrix ι * M)
    (pq : OffDiagPair ι) (j : Fin 2) :
    vecNormL1 (T *ᵥ liftedDiffHalfVec pq.1.1 pq.1.2 j) ≤ maxColL1Norm M := by
  calc
    vecNormL1 (T *ᵥ liftedDiffHalfVec pq.1.1 pq.1.2 j)
        = vecNormL1 (fun ia ↦ (T * liftedDiffVertexMatrix ι) ia (pq, j)) := by
          rw [mul_liftedDiffVertexMatrix_col]
    _ = ∑ ia : ι × Fin 2, |(liftedDiffVertexMatrix ι * M) ia (pq, j)| := by
          rw [hTM, vecNormL1_real_eq]
    _ ≤ maxColL1Norm (liftedDiffVertexMatrix ι * M) := by
          simpa only [colL1Norm_def, Real.norm_eq_abs] using
            colL1Norm_le_maxColL1Norm (liftedDiffVertexMatrix ι * M) (pq, j)
    _ ≤ maxColL1Norm (liftedDiffVertexMatrix ι) * maxColL1Norm M :=
          maxColL1Norm_mul_le (liftedDiffVertexMatrix ι) M
    _ = maxColL1Norm M := by
          rw [maxColL1Norm_liftedDiffVertexMatrix, one_mul]

end VertexMatrices

/-! ### 2. Pairwise Relative Displacement Extraction from $\mathcal{E}_\iota^\top \varepsilon$ -/

section PairwiseDisplacements

/-- Coordinate `(pq, j)` of `(liftedDiffVertexMatrix ι)ᵀ *ᵥ x` extracts the half-difference
`2⁻¹ * (x (pq.1.1, j) - x (pq.1.2, j))`. -/
theorem liftedDiffVertexMatrix_transpose_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι × Fin 2 → ℝ) (pq : OffDiagPair ι) (j : Fin 2) :
    ((liftedDiffVertexMatrix ι)ᵀ *ᵥ x) (pq, j) = 2⁻¹ * (x (pq.1.1, j) - x (pq.1.2, j)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, transpose_apply,
    liftedDiffVertexMatrix_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, diffHalfVec_apply]
    have hterm : ∀ i : ι,
        2⁻¹ * ((if i = pq.1.1 then (1 : ℝ) else 0) - (if i = pq.1.2 then 1 else 0)) * x (i, j) =
          2⁻¹ * ((if i = pq.1.1 then x (i, j) else 0) -
            (if i = pq.1.2 then x (i, j) else 0)) := fun i ↦ by
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  · intro b _ hbj
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hbj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Uniform supremum-norm bound recovering every pairwise relative displacement error
`p i - p j - d i + d j` from `(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec p d`. -/
theorem norm_sub_formationError_le_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p d : ι → Fin 2 → ℝ) (i j : ι) :
    ‖p i - p j - d i + d j‖ ≤ 2 * ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec p d‖ := by
  have hrhs : 0 ≤ 2 * ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec p d‖ :=
    mul_nonneg zero_le_two (norm_nonneg _)
  rcases eq_or_ne i j with rfl | hij
  · have hzero : p i - p i - d i + d i = 0 := by abel
    rwa [hzero, norm_zero]
  · let pq : OffDiagPair ι := ⟨(i, j), hij⟩
    refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun a ↦ ?_
    have hcoord :
        (p i - p j - d i + d j) a =
          2 * (((liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec p d) (pq, a)) := by
      rw [liftedDiffVertexMatrix_transpose_mulVec_apply]
      simp only [pq, Pi.add_apply, Pi.sub_apply, formationErrorVec_apply]
      ring
    rw [hcoord, norm_mul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (norm_le_pi_norm ((liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec p d) (pq, a)) zero_le_two

/-- If `‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖` tends to `0` as `k → ∞`, then
every pairwise relative displacement error `‖p k i - p k j - d i + d j‖` tends to `0`. -/
theorem tendsto_sub_formationError_of_tendsto_liftedDiffVertexMatrix {ι : Type*}
    [Fintype ι] [DecidableEq ι] {p : ℕ → ι → Fin 2 → ℝ} {d : ι → Fin 2 → ℝ}
    (htend : Filter.Tendsto
      (fun k ↦ ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖)
      Filter.atTop (nhds 0))
    (i j : ι) :
    Filter.Tendsto (fun k ↦ ‖p k i - p k j - d i + d j‖) Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_sub_formationError_le_two_mul (p k) d i j)
    (by simpa only [mul_zero] using htend.const_mul (2 : ℝ))

end PairwiseDisplacements

/-! ### 3. Convex-Hull Invariance to Nonnegative Matrix Factorization -/

section NonnegativeFactorization

/-- Convex-hull nonnegative-matrix factorization: if `0 ≤ c` and the linear map `x ↦ T *ᵥ x` sends
every lifted vertex in `liftedDiffHalfVertices ι` into
`c • convexHull ℝ (liftedDiffHalfVertices ι)`, then there exists an entrywise nonnegative
matrix `M` satisfying `T * liftedDiffVertexMatrix ι = liftedDiffVertexMatrix ι * M` and
`maxColL1Norm M ≤ c`. -/
theorem exists_nonneg_matrix_mul_liftedDiffVertexMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {T : Matrix (ι × Fin 2) (ι × Fin 2) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hmaps : ∀ w ∈ liftedDiffHalfVertices ι,
      T *ᵥ w ∈ c • convexHull ℝ (liftedDiffHalfVertices ι)) :
    ∃ M : Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ,
      (∀ r s, 0 ≤ M r s) ∧
        T * liftedDiffVertexMatrix ι = liftedDiffVertexMatrix ι * M ∧
        maxColL1Norm M ≤ c := by
  let colFn : OffDiagPair ι × Fin 2 → (ι × Fin 2 → ℝ) :=
    fun r ia ↦ liftedDiffVertexMatrix ι ia r
  have hrange : Set.range colFn = liftedDiffHalfVertices ι :=
    range_col_liftedDiffVertexMatrix ι
  have hcol_decomp : ∀ s : OffDiagPair ι × Fin 2,
      ∃ μ : OffDiagPair ι × Fin 2 → ℝ,
        (∀ r, 0 ≤ μ r) ∧ (∑ r, μ r = 1) ∧
          T *ᵥ colFn s = c • (liftedDiffVertexMatrix ι *ᵥ μ) := fun s ↦ by
    have hs_mem : colFn s ∈ liftedDiffHalfVertices ι := by
      rw [← hrange]
      exact Set.mem_range_self s
    obtain ⟨u, hu, hcu⟩ := Set.mem_smul_set.mp (hmaps (colFn s) hs_mem)
    rw [← hrange, convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at hu
    obtain ⟨t, w, hw₀, hw₁, rfl⟩ := hu
    rw [Finset.affineCombination_eq_linear_combination t colFn w hw₁] at hcu
    let μ : OffDiagPair ι × Fin 2 → ℝ := fun r ↦ if r ∈ t then w r else 0
    have hμ₀ : ∀ r, 0 ≤ μ r := fun r ↦ by
      dsimp [μ]
      split_ifs with hr
      · exact hw₀ r hr
      · exact le_rfl
    have hμ₁ : ∑ r, μ r = 1 := by
      have hsub : ∑ r, μ r = ∑ r ∈ t, w r := by
        rw [← Finset.sum_subset (Finset.subset_univ t)]
        · exact Finset.sum_congr rfl fun r hr ↦ ite_eq_left hr
        · intro r _ hr
          exact ite_eq_right hr
      exact hsub.trans hw₁
    have hmul : liftedDiffVertexMatrix ι *ᵥ μ = ∑ r ∈ t, w r • colFn r := by
      ext ia
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colFn]
      rw [← Finset.sum_subset (Finset.subset_univ t)]
      · exact Finset.sum_congr rfl fun r hr ↦ by simp [μ, hr, mul_comm]
      · intro r _ hr
        simp [μ, hr]
    exact ⟨μ, hμ₀, hμ₁, by rw [hmul, hcu]⟩
  choose μ hμ₀ hμ₁ hTμ using hcol_decomp
  let M : Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ :=
    Matrix.of fun r s ↦ c * μ s r
  refine ⟨M, fun r s ↦ mul_nonneg hc (hμ₀ s r), ?_, ?_⟩
  · ext ia ⟨pq, j⟩
    have h1 := congrFun (hTμ (pq, j)) ia
    simp only [colFn, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum] at h1
    simp only [Matrix.mul_apply, M, of_apply]
    rw [h1]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · let _ : Nonempty (OffDiagPair ι) := nonempty_offDiagPair
    rw [maxColL1Norm_eq_sup']
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    have habs : ∀ r, |M r s| = c * μ s r := fun r ↦
      abs_of_nonneg (mul_nonneg hc (hμ₀ s r))
    simp_rw [habs, ← Finset.mul_sum, hμ₁ s, mul_one]
    exact le_rfl

end NonnegativeFactorization

/-! ### 4. Left Matrix Products and Discrete-Time Error Bounds -/

section LeftStepProd

/-- Left-multiplied discrete-time matrix transition product
$\Phi(k) = B_{k-1} \cdots B_1 B_0$, defined recursively by `leftStepProd B 0 = 1` and
`leftStepProd B (k + 1) = B k * leftStepProd B k`. -/
@[expose] def leftStepProd {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (B : ℕ → Matrix α α R) : ℕ → Matrix α α R
  | 0 => 1
  | k + 1 => B k * leftStepProd B k

@[simp, grind =] theorem leftStepProd_zero {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (B : ℕ → Matrix α α R) :
    leftStepProd B 0 = 1 := rfl

@[simp, grind =] theorem leftStepProd_succ {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (B : ℕ → Matrix α α R) (k : ℕ) :
    leftStepProd B (k + 1) = B k * leftStepProd B k := rfl

/-- One-step transpose recurrence for `leftStepProd`:
`(leftStepProd B (k + 1))ᵀ = (leftStepProd B k)ᵀ * (B k)ᵀ`. -/
theorem transpose_leftStepProd_succ {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (B : ℕ → Matrix α α R) (k : ℕ) :
    (leftStepProd B (k + 1))ᵀ = (leftStepProd B k)ᵀ * (B k)ᵀ := by
  rw [leftStepProd_succ, transpose_mul]

/-- Transpose of `leftStepProd B k` equals the right-ordered list product
`((List.range k).map fun j ↦ (B j)ᵀ).prod`. -/
theorem transpose_leftStepProd {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (B : ℕ → Matrix α α R) (k : ℕ) :
    (leftStepProd B k)ᵀ = ((List.range k).map fun j ↦ (B j)ᵀ).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [transpose_leftStepProd_succ, ih, List.range_succ, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- Closed-form trajectory formula for the stacked formation error vector in terms of the left
matrix product of centered step matrices
`1 - h j • ((agentRotBlock (θ j))ᵀ * ((A j).outLaplacian ⊗ₖ 1) * formationProj ι)`. -/
theorem formationErrorVec_eq_leftStepProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {θ : ℕ → ι → ℝ} {h : ℕ → ℝ}
    {p : ℕ → ι → Fin 2 → ℝ} {d : ι → Fin 2 → ℝ}
    (hp : ∀ j i, p (j + 1) i = p j i + h j • formationControlInput (A j) (θ j) (p j) d i)
    (k : ℕ) :
    formationErrorVec (p k) d =
      leftStepProd
        (fun j ↦ 1 - h j • ((agentRotBlock (θ j))ᵀ *
          ((A j).outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * formationProj ι)) k *ᵥ
        formationErrorVec (p 0) d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [formationErrorVec_succ_eq_outLaplacian A θ h p d k (hp k), ih, leftStepProd_succ,
      ← mulVec_mulVec, Matrix.mul_assoc (agentRotBlock (θ k))ᵀ,
      outLaplacian_kronecker_mul_formationProj]

/-- Transpose of the centered formation step matrix eliminates `formationProj ι`:
`(1 - c • (Rᵀ * (L ⊗ₖ 1) * Λ))ᵀ = 1 - c • ((Lᵀ ⊗ₖ 1) * R)`. -/
theorem transpose_one_sub_smul_agentRotBlock_outLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (θ : ι → ℝ) (c : ℝ) :
    (1 - c • ((agentRotBlock θ)ᵀ *
        (A.outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * formationProj ι))ᵀ =
      1 - c • ((A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * agentRotBlock θ) := by
  calc
    (1 - c • ((agentRotBlock θ)ᵀ *
        (A.outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * formationProj ι))ᵀ
        = 1 - c • ((formationProj ι)ᵀ *
            ((A.outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
              ((agentRotBlock θ)ᵀ)ᵀ)) := by
          simp [transpose_sub, transpose_smul, transpose_mul, Matrix.mul_assoc]
    _ = 1 - c • ((formationProj ι *
          (A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) * agentRotBlock θ) := by
          rw [transpose_formationProj, ← kroneckerMap_transpose, transpose_one,
            transpose_transpose, Matrix.mul_assoc]
    _ = 1 - c • ((A.outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * agentRotBlock θ) := by
          rw [formationProj_mul_outLaplacian_transpose_kronecker]

/-- Exact intertwining identity for `(leftStepProd B m)ᵀ * liftedDiffVertexMatrix ι` when each
transposed factor `(B j)ᵀ` intertwines `liftedDiffVertexMatrix ι` with `M j`. -/
theorem transpose_leftStepProd_mul_liftedDiffVertexMatrix_eq {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {B : ℕ → Matrix (ι × Fin 2) (ι × Fin 2) ℝ}
    {M : ℕ → Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ}
    {m : ℕ}
    (hBM : ∀ j < m, (B j)ᵀ * liftedDiffVertexMatrix ι = liftedDiffVertexMatrix ι * M j) :
    (leftStepProd B m)ᵀ * liftedDiffVertexMatrix ι =
      liftedDiffVertexMatrix ι * ((List.range m).map M).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [transpose_leftStepProd_succ, Matrix.mul_assoc, hBM m (Nat.lt_succ_self m),
      ← Matrix.mul_assoc, ih fun j hj ↦ hBM j (Nat.lt_succ_of_lt hj), Matrix.mul_assoc,
      List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]

/-- Intertwining $\ell_1$ operator-norm bound: if `(B j)ᵀ * liftedDiffVertexMatrix ι =
liftedDiffVertexMatrix ι * M j` for all `j < m`, then
`maxColL1Norm ((leftStepProd B m)ᵀ * liftedDiffVertexMatrix ι)` is bounded by
`maxColL1Norm (liftedDiffVertexMatrix ι) * ∏ j ∈ Finset.range m, maxColL1Norm (M j)`. -/
theorem transpose_leftStepProd_mul_liftedDiffVertexMatrix {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {B : ℕ → Matrix (ι × Fin 2) (ι × Fin 2) ℝ}
    {M : ℕ → Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ}
    {m : ℕ}
    (hBM : ∀ j < m, (B j)ᵀ * liftedDiffVertexMatrix ι = liftedDiffVertexMatrix ι * M j) :
    maxColL1Norm ((leftStepProd B m)ᵀ * liftedDiffVertexMatrix ι) ≤
      maxColL1Norm (liftedDiffVertexMatrix ι) * ∏ j ∈ Finset.range m, maxColL1Norm (M j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (leftStepProd B (m + 1))ᵀ * liftedDiffVertexMatrix ι =
        ((leftStepProd B m)ᵀ * liftedDiffVertexMatrix ι) * M m := by
      rw [transpose_leftStepProd_succ, Matrix.mul_assoc, hBM m (Nat.lt_succ_self m),
        ← Matrix.mul_assoc]
    calc
      maxColL1Norm ((leftStepProd B (m + 1))ᵀ * liftedDiffVertexMatrix ι)
          = maxColL1Norm (((leftStepProd B m)ᵀ * liftedDiffVertexMatrix ι) * M m) := by rw [hstep]
      _ ≤ maxColL1Norm ((leftStepProd B m)ᵀ * liftedDiffVertexMatrix ι) * maxColL1Norm (M m) :=
          maxColL1Norm_mul_le _ _
      _ ≤ (maxColL1Norm (liftedDiffVertexMatrix ι) * ∏ j ∈ Finset.range m, maxColL1Norm (M j)) *
            maxColL1Norm (M m) :=
          mul_le_mul_of_nonneg_right
            (ih fun j hj ↦ hBM j (Nat.lt_succ_of_lt hj)) (maxColL1Norm_nonneg (M m))
      _ = maxColL1Norm (liftedDiffVertexMatrix ι) *
            ∏ j ∈ Finset.range (m + 1), maxColL1Norm (M j) := by
          rw [Finset.prod_range_succ, mul_assoc]

/-- Telescoping supremum-norm bound on `(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d`
under step-by-step vertex-matrix intertwining factors `M j`. -/
theorem norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {θ : ℕ → ι → ℝ} {h : ℕ → ℝ}
    {p : ℕ → ι → Fin 2 → ℝ} {d : ι → Fin 2 → ℝ}
    {M : ℕ → Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ} {k : ℕ}
    (hp : ∀ j i, p (j + 1) i = p j i + h j • formationControlInput (A j) (θ j) (p j) d i)
    (hM : ∀ j < k,
      (1 - h j • (((A j).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        agentRotBlock (θ j))) * liftedDiffVertexMatrix ι =
        liftedDiffVertexMatrix ι * M j) :
    ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
      (∏ j ∈ Finset.range k, maxColL1Norm (M j)) * maxColL1Norm (liftedDiffVertexMatrix ι) *
        ‖formationErrorVec (p 0) d‖ := by
  let B : ℕ → Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
    fun j ↦ 1 - h j • ((agentRotBlock (θ j))ᵀ *
      ((A j).outLaplacian ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) * formationProj ι)
  have hBM : ∀ j < k, (B j)ᵀ * liftedDiffVertexMatrix ι = liftedDiffVertexMatrix ι * M j := by
    intro j hj
    dsimp only [B]
    rw [transpose_one_sub_smul_agentRotBlock_outLaplacian]
    exact hM j hj
  calc
    ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖
        = ‖((liftedDiffVertexMatrix ι)ᵀ * leftStepProd B k) *ᵥ formationErrorVec (p 0) d‖ := by
          rw [formationErrorVec_eq_leftStepProd hp k, mulVec_mulVec]
    _ ≤ maxRowL1Norm ((liftedDiffVertexMatrix ι)ᵀ * leftStepProd B k) *
          ‖formationErrorVec (p 0) d‖ :=
          norm_mulVec_le_maxRowL1Norm _ _
    _ = maxColL1Norm ((leftStepProd B k)ᵀ * liftedDiffVertexMatrix ι) *
          ‖formationErrorVec (p 0) d‖ := by
          rw [← maxColL1Norm_transpose, transpose_mul, transpose_transpose]
    _ ≤ (maxColL1Norm (liftedDiffVertexMatrix ι) * ∏ j ∈ Finset.range k, maxColL1Norm (M j)) *
          ‖formationErrorVec (p 0) d‖ :=
          mul_le_mul_of_nonneg_right
            (transpose_leftStepProd_mul_liftedDiffVertexMatrix hBM) (norm_nonneg _)
    _ = (∏ j ∈ Finset.range k, maxColL1Norm (M j)) * maxColL1Norm (liftedDiffVertexMatrix ι) *
          ‖formationErrorVec (p 0) d‖ := by
          ring

/-- Scalar-product form of `norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le` from
existential step-by-step intertwining bounds `maxColL1Norm M ≤ μ j`. -/
theorem norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le_prod {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {θ : ℕ → ι → ℝ} {h : ℕ → ℝ}
    {p : ℕ → ι → Fin 2 → ℝ} {d : ι → Fin 2 → ℝ}
    {μ : ℕ → ℝ} {k : ℕ}
    (hp : ∀ j i, p (j + 1) i = p j i + h j • formationControlInput (A j) (θ j) (p j) d i)
    (hμ : ∀ j < k,
      ∃ M : Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ,
        (1 - h j • (((A j).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          agentRotBlock (θ j))) * liftedDiffVertexMatrix ι =
          liftedDiffVertexMatrix ι * M ∧ maxColL1Norm M ≤ μ j) :
    ‖(liftedDiffVertexMatrix ι)ᵀ *ᵥ formationErrorVec (p k) d‖ ≤
      (∏ j ∈ Finset.range k, μ j) * maxColL1Norm (liftedDiffVertexMatrix ι) *
        ‖formationErrorVec (p 0) d‖ := by
  let M : ℕ → Matrix (OffDiagPair ι × Fin 2) (OffDiagPair ι × Fin 2) ℝ :=
    fun j ↦ if hj : j < k then (hμ j hj).choose else 0
  have hM_eq : ∀ j < k,
      (1 - h j • (((A j).outLaplacianᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        agentRotBlock (θ j))) * liftedDiffVertexMatrix ι =
        liftedDiffVertexMatrix ι * M j := fun j hj ↦ by
    dsimp only [M]
    rw [dite_eq_left hj]
    exact (hμ j hj).choose_spec.1
  have hprod_le : ∀ m ≤ k,
      ∏ j ∈ Finset.range m, maxColL1Norm (M j) ≤ ∏ j ∈ Finset.range m, μ j := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmk : m < k := Nat.lt_of_succ_le hm
      have hMm : maxColL1Norm (M m) ≤ μ m := by
        dsimp only [M]
        rw [dite_eq_left hmk]
        exact (hμ m hmk).choose_spec.2
      have hμ_nn : 0 ≤ ∏ j ∈ Finset.range m, μ j :=
        (Finset.prod_nonneg fun j _ ↦ maxColL1Norm_nonneg (M j)).trans (ih (Nat.le_of_succ_le hm))
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul (ih (Nat.le_of_succ_le hm)) hMm (maxColL1Norm_nonneg (M m)) hμ_nn
  have hprod : ∏ j ∈ Finset.range k, maxColL1Norm (M j) ≤ ∏ j ∈ Finset.range k, μ j :=
    hprod_le k le_rfl
  exact (norm_liftedDiffVertexMatrix_transpose_formationErrorVec_le hp hM_eq).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (maxColL1Norm_nonneg _)) (norm_nonneg _))

end LeftStepProd

end Papers.arxiv_2306_02132
