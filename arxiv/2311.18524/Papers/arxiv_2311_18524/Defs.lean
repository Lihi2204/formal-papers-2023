module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benny Sudakov, István Tomon, "Matrix
   discrepancy and the log-rank conjecture", arXiv:2311.18524, https://arxiv.org/abs/2311.18524,
   DOI: https://doi.org/10.1007/s10107-024-02117-9. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Positivity

/-!
# Matrix Discrepancy Foundations and Half-Matrix Balancing

Foundational definitions and combinatorial discrepancy equivalences for binary and real matrices,
following Section 2 of Benny Sudakov and István Tomon, *Matrix discrepancy and the log-rank
conjecture* (`arXiv:2311.18524`).

1. **Binary matrices, entry counts, densities, and degrees**: `IsBinaryMatrix`, `onesCount`,
   `submatrixOnesCount`, `density`, `submatrixDensity`, `avgDegree`, `rowDeg`, `colDeg`, and
   `maxDegree`, together with positivity, complement, and degree-sum identities.
2. **Submatrix and global discrepancy**: `submatrixDisc`, `posDisc`, `negDisc`, and `disc`,
   including additivity on disjoint sets, the four-quadrant partition identity, and attainment of
   the discrete extrema.
3. **Positive-vs-negative discrepancy and half-matrix balancing**: equivalence between positive
   and negative discrepancy (`claim_pos_neg`, `claim_pos_neg_theta`) and finite-population
   averaging to balanced half-sized submatrices (`claim_half`, `claim_half_even`,
   `claim_half_floor`).
4. **Bilinear box relaxation and induced submatrices**: `bilinearDisc`, `boxDisc`, sign-vector
   attainment (`exists_sign_eq_boxDisc`), equivalence with `posDisc` and `disc` (`claim_boxDisc`,
   `disc_boxDisc_bounds`), and order-preserving submatrix extraction `submatrixOfFinset` with rank,
   entry-sum, and density preservation.

## Main declarations

- `Papers.arxiv_2311_18524.IsBinaryMatrix`, `Papers.arxiv_2311_18524.onesCount`,
  `Papers.arxiv_2311_18524.submatrixOnesCount`, `Papers.arxiv_2311_18524.density`,
  `Papers.arxiv_2311_18524.submatrixDensity`, `Papers.arxiv_2311_18524.avgDegree`: binary
  matrix predicate,
  entry counts, densities, and bipartite average degree.
- `Papers.arxiv_2311_18524.rowDeg`, `Papers.arxiv_2311_18524.colDeg`,
  `Papers.arxiv_2311_18524.maxDegree`:
  row/column entry sums and maximum degree.
- `Papers.arxiv_2311_18524.submatrixDisc`, `Papers.arxiv_2311_18524.posDisc`,
  `Papers.arxiv_2311_18524.negDisc`,
  `Papers.arxiv_2311_18524.disc`: signed submatrix discrepancy and global positive, negative, and
  two-sided discrepancy.
- `Papers.arxiv_2311_18524.claim_pos_neg`, `Papers.arxiv_2311_18524.claim_pos_neg_theta`:
  constant-factor
  equivalence of `posDisc` and `negDisc`.
- `Papers.arxiv_2311_18524.claim_half`, `Papers.arxiv_2311_18524.claim_half_even`,
  `Papers.arxiv_2311_18524.claim_half_floor`: existence of half-sized submatrices capturing a
  constant
  fraction of `negDisc`.
- `Papers.arxiv_2311_18524.bilinearDisc`, `Papers.arxiv_2311_18524.boxDisc`,
  `Papers.arxiv_2311_18524.exists_sign_eq_boxDisc`, `Papers.arxiv_2311_18524.claim_boxDisc`,
  `Papers.arxiv_2311_18524.disc_boxDisc_bounds`: bilinear relaxation over $[-1, 1]^m \times [-1,
  1]^n$,
  corner attainment in $\{-1, 1\}^m \times \{-1, 1\}^n$, and equivalence with `posDisc` and
  `disc`.
- `Papers.arxiv_2311_18524.submatrixOfFinset`,
  `Papers.arxiv_2311_18524.isBinaryMatrix_submatrixOfFinset`,
  `Papers.arxiv_2311_18524.rank_submatrixOfFinset_le`,
  `Papers.arxiv_2311_18524.onesCount_submatrixOfFinset_eq`,
  `Papers.arxiv_2311_18524.density_submatrixOfFinset_eq`: induced submatrix on row/column
  `Finset`s.

## Source correspondence

Corresponds to `main.tex` (Sections 1–2):
- Abstract & Section 1: `IsBinaryMatrix`,
  `onesCount`, `density`, `disc`, `submatrixOfFinset`.
- Section 2 (`main.tex` lines 135–188):
  - `submatrixOnesCount`, `submatrixDensity`, `avgDegree`, `rowDeg`, `colDeg`, `maxDegree`,
    `submatrixDisc`, `posDisc`, `negDisc`, `disc`.
  - `\label{claim:pos_neg}`: `claim_pos_neg`, `claim_pos_neg_theta`.
  - `\label{claim:half}`: `claim_half`, `claim_half_even`, `claim_half_floor`.
  - Unlabelled bilinear relaxation claim (`main.tex` lines 176–187): `bilinearDisc`, `boxDisc`,
    `exists_sign_eq_boxDisc`, `claim_boxDisc`, `disc_boxDisc_bounds`.

-/

public section

open scoped Matrix

namespace Papers.arxiv_2311_18524

/-! ### 1. Binary Matrices, Entry Counts, Densities, and Degrees -/

section BinaryAndCounts

/-- A real `m × n` matrix is binary if every entry is `0` or `1`. -/
def IsBinaryMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- Definitional formula for `IsBinaryMatrix`. -/
lemma isBinaryMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMatrix M = ∀ i j, M i j = 0 ∨ M i j = 1 := by rfl

/-- Entrywise characterization of `IsBinaryMatrix`. -/
@[simp, grind =]
lemma isBinaryMatrix_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    IsBinaryMatrix M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 := by rfl

/-- Every entry of a binary matrix is nonnegative. -/
lemma IsBinaryMatrix.nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMatrix M)
    (i : Fin m) (j : Fin n) : 0 ≤ M i j := by
  rcases hM i j with h | h <;> linarith

/-- Every entry of a binary matrix is at most `1`. -/
lemma IsBinaryMatrix.le_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMatrix M)
    (i : Fin m) (j : Fin n) : M i j ≤ 1 := by
  rcases hM i j with h | h <;> linarith

/-- Reindexing rows and columns preserves `IsBinaryMatrix`. -/
lemma IsBinaryMatrix.submatrix {m n m' n' : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    IsBinaryMatrix (M.submatrix f g) := fun i j ↦ hM (f i) (g j)

/-- Entrywise `0`–`1` complementation `(Matrix.of fun _ _ ↦ 1) - M` preserves `IsBinaryMatrix`. -/
lemma IsBinaryMatrix.complement {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) :
    IsBinaryMatrix ((Matrix.of fun _ _ ↦ 1) - M) := fun i j ↦ by
  simp only [Matrix.sub_apply, Matrix.of_apply]
  rcases hM i j with h | h <;> simp [h]

/-- Total sum of entries of an `m × n` real matrix (number of `1` entries when binary). -/
def onesCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j

/-- Definitional formula for `onesCount`. -/
lemma onesCount_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    onesCount M = ∑ i : Fin m, ∑ j : Fin n, M i j := by rfl

/-- Sum of entries of `M` over row subset `X` and column subset `Y`. -/
def submatrixOnesCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, M i j

/-- Definitional formula for `submatrixOnesCount`. -/
lemma submatrixOnesCount_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    submatrixOnesCount M X Y = ∑ i ∈ X, ∑ j ∈ Y, M i j := by rfl

/-- `onesCount` is nonnegative for entrywise nonnegative matrices. -/
lemma onesCount_nonneg_of_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : 0 ≤ onesCount M :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM i j

/-- `onesCount` is nonnegative for binary matrices. -/
lemma onesCount_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMatrix M) :
    0 ≤ onesCount M :=
  onesCount_nonneg_of_nonneg hM.nonneg

/-- `onesCount` is at most `(m : ℝ) * (n : ℝ)` when every entry is at most `1`. -/
lemma onesCount_le_mul_of_le_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, M i j ≤ 1) : onesCount M ≤ (m : ℝ) * (n : ℝ) := by
  calc
    onesCount M = ∑ i : Fin m, ∑ j : Fin n, M i j := by rfl
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hM i j
    _ = (m : ℝ) * (n : ℝ) := by simp

/-- `onesCount` of a binary `m × n` matrix is at most `(m : ℝ) * (n : ℝ)`. -/
lemma onesCount_le_mul {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMatrix M) :
    onesCount M ≤ (m : ℝ) * (n : ℝ) :=
  onesCount_le_mul_of_le_one hM.le_one

/-- `submatrixOnesCount` is nonnegative for binary matrices. -/
lemma submatrixOnesCount_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    0 ≤ submatrixOnesCount M X Y :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM.nonneg i j

/-- `submatrixOnesCount` of a binary matrix is at most `(X.card : ℝ) * (Y.card : ℝ)`. -/
lemma submatrixOnesCount_le_mul {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    submatrixOnesCount M X Y ≤ (X.card : ℝ) * (Y.card : ℝ) := by
  calc
    submatrixOnesCount M X Y = ∑ i ∈ X, ∑ j ∈ Y, M i j := by rfl
    _ ≤ ∑ _i ∈ X, ∑ _j ∈ Y, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hM.le_one i j
    _ = (X.card : ℝ) * (Y.card : ℝ) := by simp

/-- `submatrixOnesCount` vanishes when the row set is empty. -/
@[simp, grind =]
lemma submatrixOnesCount_empty_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (Y : Finset (Fin n)) : submatrixOnesCount M ∅ Y = 0 := by
  simp [submatrixOnesCount_def]

/-- `submatrixOnesCount` vanishes when the column set is empty. -/
@[simp, grind =]
lemma submatrixOnesCount_empty_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) : submatrixOnesCount M X ∅ = 0 := by
  simp [submatrixOnesCount_def]

/-- `submatrixOnesCount` on full row and column sets equals `onesCount`. -/
@[simp, grind =]
lemma submatrixOnesCount_univ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    submatrixOnesCount M Finset.univ Finset.univ = onesCount M := by rfl

/-- `submatrixOnesCount` is additive over disjoint unions of row sets. -/
lemma submatrixOnesCount_disjoint_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {X₁ X₂ : Finset (Fin m)} (h : Disjoint X₁ X₂) (Y : Finset (Fin n)) :
    submatrixOnesCount M (X₁ ∪ X₂) Y =
      submatrixOnesCount M X₁ Y + submatrixOnesCount M X₂ Y := by
  simp only [submatrixOnesCount_def, Finset.sum_union h]

/-- `submatrixOnesCount` is additive over disjoint unions of column sets. -/
lemma submatrixOnesCount_disjoint_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) {Y₁ Y₂ : Finset (Fin n)} (h : Disjoint Y₁ Y₂) :
    submatrixOnesCount M X (Y₁ ∪ Y₂) =
      submatrixOnesCount M X Y₁ + submatrixOnesCount M X Y₂ := by
  simp only [submatrixOnesCount_def, Finset.sum_union h, Finset.sum_add_distrib]

/-- `submatrixOnesCount` on a row difference `X₂ \ X₁` when `X₁ ⊆ X₂`. -/
lemma submatrixOnesCount_sdiff_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {X₁ X₂ : Finset (Fin m)} (h : X₁ ⊆ X₂) (Y : Finset (Fin n)) :
    submatrixOnesCount M (X₂ \ X₁) Y =
      submatrixOnesCount M X₂ Y - submatrixOnesCount M X₁ Y := by
  have hadd := submatrixOnesCount_disjoint_left M (disjoint_sdiff_self_left (x := X₁) (y := X₂)) Y
  rw [Finset.sdiff_union_of_subset h] at hadd
  linarith

/-- `submatrixOnesCount` on a column difference `Y₂ \ Y₁` when `Y₁ ⊆ Y₂`. -/
lemma submatrixOnesCount_sdiff_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) {Y₁ Y₂ : Finset (Fin n)} (h : Y₁ ⊆ Y₂) :
    submatrixOnesCount M X (Y₂ \ Y₁) =
      submatrixOnesCount M X Y₂ - submatrixOnesCount M X Y₁ := by
  have hadd := submatrixOnesCount_disjoint_right M X (disjoint_sdiff_self_left (x := Y₁) (y := Y₂))
  rw [Finset.sdiff_union_of_subset h] at hadd
  linarith

/-- `onesCount` of the `0`–`1` complement `(Matrix.of fun _ _ ↦ 1) - M`. -/
lemma onesCount_complement {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    onesCount ((Matrix.of fun _ _ ↦ 1) - M) = (m : ℝ) * (n : ℝ) - onesCount M := by
  simp [onesCount_def, Finset.sum_sub_distrib]

/-- Negating a matrix negates `onesCount`. -/
@[simp]
lemma onesCount_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    onesCount (-M) = -onesCount M := by
  simp [onesCount_def]

/-- Transposing a matrix preserves `onesCount`. -/
@[simp]
lemma onesCount_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    onesCount Mᵀ = onesCount M := by
  simpa [onesCount_def] using Finset.sum_comm

/-- Transposing a matrix swaps the subset arguments of `submatrixOnesCount`. -/
@[simp]
lemma submatrixOnesCount_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    submatrixOnesCount Mᵀ Y X = submatrixOnesCount M X Y := by
  simpa [submatrixOnesCount_def] using Finset.sum_comm

end BinaryAndCounts

section DensityAndDegrees

/-- Entry density `onesCount M / (m * n)` of an `m × n` real matrix. -/
noncomputable def density {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  onesCount M / ((m : ℝ) * (n : ℝ))

/-- Definitional formula for `density`. -/
lemma density_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    density M = onesCount M / ((m : ℝ) * (n : ℝ)) := by rfl

/-- Submatrix entry density `submatrixOnesCount M X Y / (X.card * Y.card)`. -/
noncomputable def submatrixDensity {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) : ℝ :=
  submatrixOnesCount M X Y / ((X.card : ℝ) * (Y.card : ℝ))

/-- Definitional formula for `submatrixDensity`. -/
lemma submatrixDensity_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    submatrixDensity M X Y = submatrixOnesCount M X Y / ((X.card : ℝ) * (Y.card : ℝ)) := by rfl

/-- Scaled row-plus-column average entry sum `2 * onesCount M / (m + n)` (bipartite average
degree when `M` is binary). -/
noncomputable def avgDegree {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  2 * onesCount M / ((m : ℝ) + (n : ℝ))

/-- Definitional formula for `avgDegree`. -/
lemma avgDegree_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    avgDegree M = 2 * onesCount M / ((m : ℝ) + (n : ℝ)) := by rfl

/-- The density of a binary matrix is nonnegative. -/
lemma density_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMatrix M) :
    0 ≤ density M :=
  div_nonneg (onesCount_nonneg hM) (by positivity)

/-- The density of a binary matrix is at most `1`. -/
lemma density_le_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsBinaryMatrix M) :
    density M ≤ 1 := by
  by_cases hmn : (m : ℝ) * (n : ℝ) = 0
  · simp [density_def, hmn]
  · rw [density_def, div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hmn))]
    exact onesCount_le_mul hM

/-- The submatrix density of a binary matrix is nonnegative. -/
lemma submatrixDensity_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    0 ≤ submatrixDensity M X Y :=
  div_nonneg (submatrixOnesCount_nonneg hM X Y) (by positivity)

/-- The submatrix density of a binary matrix is at most `1`. -/
lemma submatrixDensity_le_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    submatrixDensity M X Y ≤ 1 := by
  by_cases hXY : (X.card : ℝ) * (Y.card : ℝ) = 0
  · simp [submatrixDensity_def, hXY]
  · rw [submatrixDensity_def, div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hXY))]
    exact submatrixOnesCount_le_mul hM X Y

/-- For square matrices (`m = n`), `avgDegree M = density M * n`. -/
lemma avgDegree_eq_density_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h : m = n) :
    avgDegree M = density M * n := by
  subst h
  by_cases hm : (m : ℝ) = 0
  · simp [avgDegree_def, density_def, hm]
  · rw [avgDegree_def, density_def]
    field_simp
    ring

/-- Density of the `0`–`1` complement `(Matrix.of fun _ _ ↦ 1) - M` for `0 < m` and `0 < n`. -/
lemma density_complement {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (M : Matrix (Fin m) (Fin n) ℝ) :
    density ((Matrix.of fun _ _ ↦ 1) - M) = 1 - density M := by
  have hmn : (m : ℝ) * (n : ℝ) ≠ 0 := by positivity
  rw [density_def, onesCount_complement, density_def, sub_div, div_self hmn]

/-- Negating a matrix negates `density`. -/
@[simp]
lemma density_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    density (-M) = -density M := by
  simp [density_def, neg_div]

/-- Transposing a matrix preserves `density`. -/
@[simp]
lemma density_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    density Mᵀ = density M := by
  simp [density_def, mul_comm]

/-- Sum of entries in row `i` of `M`. -/
def rowDeg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, M i j

/-- Definitional formula for `rowDeg`. -/
lemma rowDeg_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowDeg M i = ∑ j : Fin n, M i j := by rfl

/-- Sum of entries in column `j` of `M`. -/
def colDeg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, M i j

/-- Definitional formula for `colDeg`. -/
lemma colDeg_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colDeg M j = ∑ i : Fin m, M i j := by rfl

/-- Summing row degrees over all rows yields `onesCount M`. -/
lemma sum_rowDeg_eq_onesCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, rowDeg M i = onesCount M := by rfl

/-- Summing column degrees over all columns yields `onesCount M`. -/
lemma sum_colDeg_eq_onesCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j : Fin n, colDeg M j = onesCount M := by
  simpa [colDeg_def, onesCount_def] using Finset.sum_comm

/-- Maximum over all row degrees and column degrees of `M` (`0` when `m = 0 ∧ n = 0`). -/
noncomputable def maxDegree {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : 0 < m ∨ 0 < n then
    (Finset.univ : Finset (Fin m ⊕ Fin n)).sup'
      (by
        rcases h with hm | hn
        · exact ⟨Sum.inl ⟨0, hm⟩, Finset.mem_univ _⟩
        · exact ⟨Sum.inr ⟨0, hn⟩, Finset.mem_univ _⟩)
      (Sum.elim (rowDeg M) (colDeg M))
  else 0

/-- Definitional formula for `maxDegree`. -/
lemma maxDegree_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    maxDegree M =
      if h : 0 < m ∨ 0 < n then
        (Finset.univ : Finset (Fin m ⊕ Fin n)).sup'
          (by
            rcases h with hm | hn
            · exact ⟨Sum.inl ⟨0, hm⟩, Finset.mem_univ _⟩
            · exact ⟨Sum.inr ⟨0, hn⟩, Finset.mem_univ _⟩)
          (Sum.elim (rowDeg M) (colDeg M))
      else 0 := by rfl

/-- Every row degree is bounded above by `maxDegree M`. -/
lemma rowDeg_le_maxDegree {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowDeg M i ≤ maxDegree M := by
  have hm : 0 < m ∨ 0 < n := Or.inl (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [maxDegree_def]
  split_ifs
  exact Finset.le_sup' (Sum.elim (rowDeg M) (colDeg M)) (Finset.mem_univ (Sum.inl i))

/-- Every column degree is bounded above by `maxDegree M`. -/
lemma colDeg_le_maxDegree {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colDeg M j ≤ maxDegree M := by
  have hn : 0 < m ∨ 0 < n := Or.inr (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  rw [maxDegree_def]
  split_ifs
  exact Finset.le_sup' (Sum.elim (rowDeg M) (colDeg M)) (Finset.mem_univ (Sum.inr j))

/-- `maxDegree M` is nonnegative for any entrywise nonnegative matrix `M`. -/
lemma maxDegree_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ maxDegree M := by
  by_cases h : 0 < m ∨ 0 < n
  · rcases h with hm | hn
    · have h0 : 0 ≤ rowDeg M ⟨0, hm⟩ := Finset.sum_nonneg fun j _ ↦ hM ⟨0, hm⟩ j
      exact le_trans h0 (rowDeg_le_maxDegree M ⟨0, hm⟩)
    · have h0 : 0 ≤ colDeg M ⟨0, hn⟩ := Finset.sum_nonneg fun i _ ↦ hM i ⟨0, hn⟩
      exact le_trans h0 (colDeg_le_maxDegree M ⟨0, hn⟩)
  · simp [maxDegree_def, h]

end DensityAndDegrees

/-! ### 2. Submatrix Discrepancy and Global Discrepancies -/

section DiscrepancyDefs

/-- Signed discrepancy `submatrixOnesCount M X Y - density M * X.card * Y.card` of `M[X × Y]`. -/
noncomputable def submatrixDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) : ℝ :=
  submatrixOnesCount M X Y - density M * (X.card : ℝ) * (Y.card : ℝ)

/-- Definitional formula for `submatrixDisc`. -/
lemma submatrixDisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    submatrixDisc M X Y = submatrixOnesCount M X Y - density M * (X.card : ℝ) * (Y.card : ℝ) := by
  rfl

/-- Entrywise centered sum form of `submatrixDisc`. -/
lemma submatrixDisc_eq_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    submatrixDisc M X Y = ∑ i ∈ X, ∑ j ∈ Y, (M i j - density M) := by
  rw [submatrixDisc_def, submatrixOnesCount_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- `submatrixDisc` vanishes on an empty row set. -/
@[simp, grind =]
lemma submatrixDisc_empty_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (Y : Finset (Fin n)) :
    submatrixDisc M ∅ Y = 0 := by
  simp [submatrixDisc_def]

/-- `submatrixDisc` vanishes on an empty column set. -/
@[simp, grind =]
lemma submatrixDisc_empty_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m)) :
    submatrixDisc M X ∅ = 0 := by
  simp [submatrixDisc_def]

/-- `submatrixDisc` on the full matrix equals `0` for all dimensions `m, n`. -/
@[simp, grind =]
lemma submatrixDisc_univ_univ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    submatrixDisc M Finset.univ Finset.univ = 0 := by
  rw [submatrixDisc_def, submatrixOnesCount_univ, density_def, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  by_cases hmn : (m : ℝ) * (n : ℝ) = 0
  · rcases mul_eq_zero.mp hmn with hm | hn
    · have hm0 : m = 0 := Nat.cast_eq_zero.mp hm
      subst hm0
      simp [onesCount_def]
    · have hn0 : n = 0 := Nat.cast_eq_zero.mp hn
      subst hn0
      simp [onesCount_def]
  · rw [mul_assoc, div_mul_cancel₀ _ hmn, sub_self]

/-- `submatrixDisc` is additive over disjoint unions of row sets. -/
lemma submatrixDisc_disjoint_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {X₁ X₂ : Finset (Fin m)} (h : Disjoint X₁ X₂) (Y : Finset (Fin n)) :
    submatrixDisc M (X₁ ∪ X₂) Y = submatrixDisc M X₁ Y + submatrixDisc M X₂ Y := by
  simp only [submatrixDisc_eq_sum, Finset.sum_union h]

/-- `submatrixDisc` is additive over disjoint unions of column sets. -/
lemma submatrixDisc_disjoint_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) {Y₁ Y₂ : Finset (Fin n)} (h : Disjoint Y₁ Y₂) :
    submatrixDisc M X (Y₁ ∪ Y₂) = submatrixDisc M X Y₁ + submatrixDisc M X Y₂ := by
  simp only [submatrixDisc_eq_sum, Finset.sum_union h, Finset.sum_add_distrib]

/-- `submatrixDisc` on a row difference `X₂ \ X₁` when `X₁ ⊆ X₂`. -/
lemma submatrixDisc_sdiff_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {X₁ X₂ : Finset (Fin m)} (h : X₁ ⊆ X₂) (Y : Finset (Fin n)) :
    submatrixDisc M (X₂ \ X₁) Y = submatrixDisc M X₂ Y - submatrixDisc M X₁ Y := by
  have hadd := submatrixDisc_disjoint_left M (disjoint_sdiff_self_left (x := X₁) (y := X₂)) Y
  rw [Finset.sdiff_union_of_subset h] at hadd
  linarith

/-- `submatrixDisc` on a column difference `Y₂ \ Y₁` when `Y₁ ⊆ Y₂`. -/
lemma submatrixDisc_sdiff_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) {Y₁ Y₂ : Finset (Fin n)} (h : Y₁ ⊆ Y₂) :
    submatrixDisc M X (Y₂ \ Y₁) = submatrixDisc M X Y₂ - submatrixDisc M X Y₁ := by
  have hadd := submatrixDisc_disjoint_right M X (disjoint_sdiff_self_left (x := Y₁) (y := Y₂))
  rw [Finset.sdiff_union_of_subset h] at hadd
  linarith

/-- Four-quadrant partition identity: the discrepancies of `(X, Y)`, `(Xᶜ, Y)`, `(X, Yᶜ)`,
and `(Xᶜ, Yᶜ)` sum to `0`. -/
lemma submatrixDisc_partition_four {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    submatrixDisc M X Y + submatrixDisc M (Finset.univ \ X) Y +
      submatrixDisc M X (Finset.univ \ Y) +
      submatrixDisc M (Finset.univ \ X) (Finset.univ \ Y) = 0 := by
  have hX : X ∪ (Finset.univ \ X) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ X)
  have hY : Y ∪ (Finset.univ \ Y) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ Y)
  have h1 := submatrixDisc_disjoint_right M X
    (disjoint_sdiff_self_right (x := Y) (y := Finset.univ))
  have h2 := submatrixDisc_disjoint_right M (Finset.univ \ X)
    (disjoint_sdiff_self_right (x := Y) (y := Finset.univ))
  have h3 := submatrixDisc_disjoint_left M
    (disjoint_sdiff_self_right (x := X) (y := Finset.univ)) Finset.univ
  rw [hX] at h3
  rw [hY] at h1 h2
  linarith [submatrixDisc_univ_univ M]

/-- Decomposition of `submatrixOnesCount` into expected count plus `submatrixDisc`. -/
lemma submatrixDisc_eq_sub_mul_submatrixDensity {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    submatrixOnesCount M X Y = density M * (X.card : ℝ) * (Y.card : ℝ) + submatrixDisc M X Y := by
  rw [submatrixDisc_def]
  ring

/-- Expression of `submatrixDisc M X Y` via `(submatrixDensity M X Y - density M) * |X| * |Y|`. -/
lemma submatrixDisc_eq_submatrixDensity_sub_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    submatrixDisc M X Y = (submatrixDensity M X Y - density M) * (X.card : ℝ) * (Y.card : ℝ) := by
  rw [submatrixDisc_def, submatrixDensity_def]
  by_cases hXY : (X.card : ℝ) * (Y.card : ℝ) = 0
  · rcases mul_eq_zero.mp hXY with hX | hY
    · have hX0 : X = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hX)
      subst hX0
      simp
    · have hY0 : Y = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hY)
      subst hY0
      simp
  · rw [sub_mul, sub_mul, mul_assoc (submatrixOnesCount M X Y / _), div_mul_cancel₀ _ hXY]

/-- Negating a matrix negates `submatrixDisc`. -/
@[simp]
lemma submatrixDisc_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    submatrixDisc (-M) X Y = -submatrixDisc M X Y := by
  rw [submatrixDisc_eq_sum, submatrixDisc_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.neg_apply, density_neg]
  ring

/-- Transposing a matrix swaps the subset arguments of `submatrixDisc`. -/
@[simp]
lemma submatrixDisc_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    submatrixDisc Mᵀ Y X = submatrixDisc M X Y := by
  simp [submatrixDisc_def, mul_comm (Y.card : ℝ) (X.card : ℝ), mul_assoc]

/-- Positive discrepancy `max_{X, Y} submatrixDisc M X Y`. -/
noncomputable def posDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).sup'
    ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p ↦ submatrixDisc M p.1 p.2)

/-- Definitional formula for `posDisc`. -/
lemma posDisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    posDisc M = (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).sup'
      ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p ↦ submatrixDisc M p.1 p.2) := by rfl

/-- Negative discrepancy `max_{X, Y} (-submatrixDisc M X Y)`. -/
noncomputable def negDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).sup'
    ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p ↦ -submatrixDisc M p.1 p.2)

/-- Definitional formula for `negDisc`. -/
lemma negDisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    negDisc M = (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).sup'
      ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p ↦ -submatrixDisc M p.1 p.2) := by rfl

/-- Discrepancy `max_{X, Y} |submatrixDisc M X Y|`. -/
noncomputable def disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).sup'
    ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p ↦ |submatrixDisc M p.1 p.2|)

/-- Definitional formula for `disc`. -/
lemma disc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    disc M = (Finset.univ : Finset (Finset (Fin m) × Finset (Fin n))).sup'
      ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p ↦ |submatrixDisc M p.1 p.2|) := by rfl

/-- Every `submatrixDisc M X Y` is at most `posDisc M`. -/
lemma submatrixDisc_le_posDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    submatrixDisc M X Y ≤ posDisc M :=
  Finset.le_sup' (fun p : Finset (Fin m) × Finset (Fin n) ↦ submatrixDisc M p.1 p.2)
    (Finset.mem_univ (X, Y))

/-- Every `-submatrixDisc M X Y` is at most `negDisc M`. -/
lemma neg_submatrixDisc_le_negDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    -submatrixDisc M X Y ≤ negDisc M :=
  Finset.le_sup' (fun p : Finset (Fin m) × Finset (Fin n) ↦ -submatrixDisc M p.1 p.2)
    (Finset.mem_univ (X, Y))

/-- Every `|submatrixDisc M X Y|` is at most `disc M`. -/
lemma abs_submatrixDisc_le_disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    |submatrixDisc M X Y| ≤ disc M :=
  Finset.le_sup' (fun p : Finset (Fin m) × Finset (Fin n) ↦ |submatrixDisc M p.1 p.2|)
    (Finset.mem_univ (X, Y))

/-- `posDisc M` is nonnegative. -/
lemma posDisc_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ posDisc M := by
  simpa using submatrixDisc_le_posDisc M ∅ ∅

/-- `negDisc M` is nonnegative. -/
lemma negDisc_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ negDisc M := by
  simpa using neg_submatrixDisc_le_negDisc M ∅ ∅

/-- `disc M` is nonnegative. -/
lemma disc_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ disc M := by
  simpa using abs_submatrixDisc_le_disc M ∅ ∅

/-- `posDisc M` is attained by some pair `(X, Y)`. -/
lemma exists_eq_posDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (X : Finset (Fin m)) (Y : Finset (Fin n)), submatrixDisc M X Y = posDisc M := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' ⟨(∅, ∅), Finset.mem_univ _⟩
    (fun p : Finset (Fin m) × Finset (Fin n) ↦ submatrixDisc M p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

/-- `negDisc M` is attained as `-submatrixDisc M X Y` by some pair `(X, Y)`. -/
lemma exists_eq_negDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (X : Finset (Fin m)) (Y : Finset (Fin n)), -submatrixDisc M X Y = negDisc M := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' ⟨(∅, ∅), Finset.mem_univ _⟩
    (fun p : Finset (Fin m) × Finset (Fin n) ↦ -submatrixDisc M p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

/-- `disc M` is attained as `|submatrixDisc M X Y|` by some pair `(X, Y)`. -/
lemma exists_eq_disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (X : Finset (Fin m)) (Y : Finset (Fin n)), |submatrixDisc M X Y| = disc M := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' ⟨(∅, ∅), Finset.mem_univ _⟩
    (fun p : Finset (Fin m) × Finset (Fin n) ↦ |submatrixDisc M p.1 p.2|)
  exact ⟨p.1, p.2, hp.symm⟩

/-- Global discrepancy equals `max (posDisc M) (negDisc M)`. -/
lemma disc_eq_max_posDisc_negDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    disc M = max (posDisc M) (negDisc M) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hXY⟩ := exists_eq_disc M
    rw [← hXY, le_max_iff]
    rcases le_total 0 (submatrixDisc M X Y) with h | h
    · left
      rw [abs_of_nonneg h]
      exact submatrixDisc_le_posDisc M X Y
    · right
      rw [abs_of_nonpos h]
      exact neg_submatrixDisc_le_negDisc M X Y
  · refine max_le ?_ ?_
    · obtain ⟨X, Y, hXY⟩ := exists_eq_posDisc M
      rw [← hXY]
      exact le_trans (le_abs_self _) (abs_submatrixDisc_le_disc M X Y)
    · obtain ⟨X, Y, hXY⟩ := exists_eq_negDisc M
      rw [← hXY]
      exact le_trans (neg_le_abs _) (abs_submatrixDisc_le_disc M X Y)

/-- Positive discrepancy is at most global discrepancy. -/
lemma posDisc_le_disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : posDisc M ≤ disc M := by
  rw [disc_eq_max_posDisc_negDisc]
  exact le_max_left _ _

/-- Negative discrepancy is at most global discrepancy. -/
lemma negDisc_le_disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : negDisc M ≤ disc M := by
  rw [disc_eq_max_posDisc_negDisc]
  exact le_max_right _ _

end DiscrepancyDefs

/-! ### 3. Equivalence of Positive and Negative Discrepancy, and Half-Matrix Balancing -/

section PosNegAndHalf

/-- Positive and negative discrepancy agree within a factor of `3`:
`(1 / 3) * negDisc M ≤ posDisc M ≤ 3 * negDisc M`. -/
theorem claim_pos_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (1 / 3 : ℝ) * negDisc M ≤ posDisc M ∧ posDisc M ≤ 3 * negDisc M := by
  constructor
  · obtain ⟨X, Y, hXY⟩ := exists_eq_negDisc M
    have hpart := submatrixDisc_partition_four M X Y
    have h1 := submatrixDisc_le_posDisc M (Finset.univ \ X) Y
    have h2 := submatrixDisc_le_posDisc M X (Finset.univ \ Y)
    have h3 := submatrixDisc_le_posDisc M (Finset.univ \ X) (Finset.univ \ Y)
    linarith
  · obtain ⟨X, Y, hXY⟩ := exists_eq_posDisc M
    have hpart := submatrixDisc_partition_four M X Y
    have h1 := neg_submatrixDisc_le_negDisc M (Finset.univ \ X) Y
    have h2 := neg_submatrixDisc_le_negDisc M X (Finset.univ \ Y)
    have h3 := neg_submatrixDisc_le_negDisc M (Finset.univ \ X) (Finset.univ \ Y)
    linarith

/-- Existential constant-factor formulation of positive-vs-negative discrepancy equivalence. -/
theorem claim_pos_neg_theta :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      c₁ * negDisc M ≤ posDisc M ∧ posDisc M ≤ c₂ * negDisc M :=
  ⟨1 / 3, by norm_num, 3, by norm_num, fun _ _ M ↦ claim_pos_neg M⟩

private lemma sum_powersetCard_sum {α : Type*} (U : Finset α) (r : ℕ)
    (hr : r ≤ U.card) (f : α → ℝ) :
    (U.card : ℝ) * ∑ S ∈ U.powersetCard r, ∑ i ∈ S, f i =
      (r : ℝ) * ((U.powersetCard r).card : ℝ) * ∑ i ∈ U, f i := by
  classical
  cases r with
  | zero =>
    simp [Finset.powersetCard_zero]
  | succ k =>
    have hU : 1 ≤ U.card := le_trans (Nat.succ_pos k) hr
    have hswap : ∑ S ∈ U.powersetCard (k + 1), ∑ i ∈ S, f i =
        ∑ i ∈ U, ∑ S ∈ U.powersetCard (k + 1), if i ∈ S then f i else 0 := by
      calc
        ∑ S ∈ U.powersetCard (k + 1), ∑ i ∈ S, f i
            = ∑ S ∈ U.powersetCard (k + 1), ∑ i ∈ U, if i ∈ S then f i else 0 := by
              refine Finset.sum_congr rfl fun S hS ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext i
              simp [(Finset.mem_powersetCard.mp hS).1]
        _ = ∑ i ∈ U, ∑ S ∈ U.powersetCard (k + 1), if i ∈ S then f i else 0 :=
          Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hchoose : (U.card : ℝ) * (Nat.choose (U.card - 1) k : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (Nat.choose U.card (k + 1) : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (U.card - 1) k
      rw [Nat.sub_add_cancel hU, mul_comm (Nat.choose U.card (k + 1)) (k + 1)] at hnat
      exact_mod_cast hnat
    calc
      ∑ i ∈ U, (U.card : ℝ) * ∑ S ∈ U.powersetCard (k + 1), (if i ∈ S then f i else 0)
          = ∑ i ∈ U, (U.card : ℝ) *
              (((U.powersetCard (k + 1)).filter ({i} ⊆ ·)).card : ℝ) * f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hfilt : ∑ S ∈ U.powersetCard (k + 1), (if i ∈ S then f i else 0) =
                (((U.powersetCard (k + 1)).filter ({i} ⊆ ·)).card : ℝ) * f i := by
              rw [← Finset.sum_filter]
              have heq : (U.powersetCard (k + 1)).filter (fun S ↦ i ∈ S) =
                  (U.powersetCard (k + 1)).filter ({i} ⊆ ·) := by
                ext S
                simp [Finset.singleton_subset_iff]
              rw [heq, Finset.sum_const, nsmul_eq_mul]
            rw [hfilt, mul_assoc]
      _ = ∑ i ∈ U, ((k + 1 : ℕ) : ℝ) * ((U.powersetCard (k + 1)).card : ℝ) * f i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.card_filter_powersetCard_subset {i} U (k + 1)
            (Finset.singleton_subset_iff.mpr hi) (by simp),
            Finset.card_singleton, Nat.add_sub_cancel, Finset.card_powersetCard, hchoose]
      _ = ((k + 1 : ℕ) : ℝ) * ((U.powersetCard (k + 1)).card : ℝ) * ∑ i ∈ U, f i := by
          rw [← Finset.mul_sum]

private lemma exists_powersetCard_sum_ge {α : Type*} {U : Finset α} {r : ℕ}
    (hr : r ≤ U.card) (hU : 0 < U.card) (f : α → ℝ) :
    ∃ S ∈ U.powersetCard r, ((r : ℝ) / U.card) * ∑ i ∈ U, f i ≤ ∑ i ∈ S, f i := by
  by_contra! h
  have hne : (U.powersetCard r).Nonempty := Finset.powersetCard_nonempty.mpr hr
  have hlt := Finset.sum_lt_sum_of_nonempty hne h
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hUpos : (0 : ℝ) < U.card := by positivity
  have hmul := mul_lt_mul_of_pos_left hlt hUpos
  rw [sum_powersetCard_sum U r hr f] at hmul
  have hneU : (U.card : ℝ) ≠ 0 := ne_of_gt hUpos
  have hEq : (U.card : ℝ) * (((U.powersetCard r).card : ℝ) *
      (((r : ℝ) / U.card) * ∑ i ∈ U, f i)) =
      (r : ℝ) * ((U.powersetCard r).card : ℝ) * ∑ i ∈ U, f i := by
    field_simp
  linarith

private lemma exists_powersetCard_sum_le {α : Type*} {U : Finset α} {r : ℕ}
    (hr : r ≤ U.card) (hU : 0 < U.card) (f : α → ℝ) :
    ∃ S ∈ U.powersetCard r, ∑ i ∈ S, f i ≤ ((r : ℝ) / U.card) * ∑ i ∈ U, f i := by
  obtain ⟨S, hS, hle⟩ := exists_powersetCard_sum_ge hr hU (fun i ↦ -f i)
  refine ⟨S, hS, ?_⟩
  simp only [Finset.sum_neg_distrib, mul_neg] at hle
  linarith

private lemma exists_half_abs_row_of_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) (hpos : 0 ≤ submatrixDisc M X Y)
    (hmax : ∀ X' : Finset (Fin m), |submatrixDisc M X' Y| ≤ |submatrixDisc M X Y|) :
    ∃ X₁ : Finset (Fin m), (X₁.card = m / 2 ∨ X₁.card = (m + 1) / 2) ∧
      (1 / 2 : ℝ) * |submatrixDisc M X Y| ≤ |submatrixDisc M X₁ Y| := by
  have habs : |submatrixDisc M X Y| = submatrixDisc M X Y := abs_of_nonneg hpos
  by_cases hcard : X.card ≤ m / 2
  · set r : ℕ := m / 2 - X.card
    by_cases hr0 : r = 0
    · refine ⟨X, Or.inl (by omega), ?_⟩
      linarith [le_abs_self (submatrixDisc M X Y)]
    · set U : Finset (Fin m) := Finset.univ \ X
      have hUcard : U.card = m - X.card := by
        simp [U, Finset.card_sdiff, Finset.card_univ]
      have hrle : r ≤ U.card := by omega
      have hUpos : 0 < U.card := by omega
      obtain ⟨S, hS, hSge⟩ := exists_powersetCard_sum_ge hrle hUpos
        (fun i ↦ ∑ j ∈ Y, (M i j - density M))
      rw [Finset.mem_powersetCard] at hS
      have hdisj : Disjoint X S := Finset.disjoint_left.mpr fun i hiX hiS ↦
        (Finset.mem_sdiff.mp (hS.1 hiS)).2 hiX
      have hSdisc : submatrixDisc M S Y = ∑ i ∈ S, ∑ j ∈ Y, (M i j - density M) :=
        submatrixDisc_eq_sum M S Y
      have hUdisc : submatrixDisc M U Y = ∑ i ∈ U, ∑ j ∈ Y, (M i j - density M) :=
        submatrixDisc_eq_sum M U Y
      rw [← hSdisc, ← hUdisc] at hSge
      have hUbound : -submatrixDisc M X Y ≤ submatrixDisc M U Y := by
        have h := hmax U
        rw [habs] at h
        linarith [neg_le_abs (submatrixDisc M U Y)]
      have hratio_nonneg : (0 : ℝ) ≤ (r : ℝ) / U.card := by positivity
      have hratio_le : (r : ℝ) / U.card ≤ 1 / 2 := by
        have h2r : 2 * r ≤ U.card := by omega
        have hUposR : (0 : ℝ) < U.card := by positivity
        rw [div_le_div_iff₀ hUposR (by norm_num)]
        exact_mod_cast by linarith
      have hSbound : -(1 / 2 : ℝ) * submatrixDisc M X Y ≤ submatrixDisc M S Y := by
        have h1 : -((r : ℝ) / U.card) * submatrixDisc M X Y ≤
            ((r : ℝ) / U.card) * submatrixDisc M U Y := by
          have := mul_le_mul_of_nonneg_left hUbound hratio_nonneg
          linarith
        have h2 : -(1 / 2 : ℝ) * submatrixDisc M X Y ≤
            -((r : ℝ) / U.card) * submatrixDisc M X Y := by
          have := mul_le_mul_of_nonneg_right hratio_le hpos
          linarith
        linarith
      refine ⟨X ∪ S, Or.inl ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hS.2]
        omega
      · have hX₁ : submatrixDisc M (X ∪ S) Y = submatrixDisc M X Y + submatrixDisc M S Y :=
          submatrixDisc_disjoint_left M hdisj Y
        rw [habs]
        linarith [le_abs_self (submatrixDisc M (X ∪ S) Y)]
  · set t : ℕ := (m + 1) / 2
    have htle : t ≤ X.card := by omega
    have hXpos : 0 < X.card := by omega
    have hXle : X.card ≤ 2 * t := by
      have hXm : X.card ≤ m := by
        simpa [Finset.card_univ] using Finset.card_le_univ X
      omega
    obtain ⟨X₁, hX₁, hge⟩ := exists_powersetCard_sum_ge htle hXpos
      (fun i ↦ ∑ j ∈ Y, (M i j - density M))
    rw [Finset.mem_powersetCard] at hX₁
    rw [← submatrixDisc_eq_sum, ← submatrixDisc_eq_sum] at hge
    have hratio : (1 / 2 : ℝ) ≤ (t : ℝ) / X.card := by
      have hXposR : (0 : ℝ) < X.card := by positivity
      rw [div_le_div_iff₀ (by norm_num) hXposR]
      exact_mod_cast by linarith
    refine ⟨X₁, Or.inr hX₁.2, ?_⟩
    have hmul : (1 / 2 : ℝ) * submatrixDisc M X Y ≤ ((t : ℝ) / X.card) * submatrixDisc M X Y :=
      mul_le_mul_of_nonneg_right hratio hpos
    rw [habs]
    linarith [le_abs_self (submatrixDisc M X₁ Y)]

private lemma exists_half_abs_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n))
    (hmax : ∀ X' : Finset (Fin m), |submatrixDisc M X' Y| ≤ |submatrixDisc M X Y|) :
    ∃ X₁ : Finset (Fin m), (X₁.card = m / 2 ∨ X₁.card = (m + 1) / 2) ∧
      (1 / 2 : ℝ) * |submatrixDisc M X Y| ≤ |submatrixDisc M X₁ Y| := by
  rcases le_total 0 (submatrixDisc M X Y) with hpos | hneg
  · exact exists_half_abs_row_of_nonneg M X Y hpos hmax
  · have hpos' : 0 ≤ submatrixDisc (-M) X Y := by
      rw [submatrixDisc_neg]
      linarith
    have hmax' : ∀ X' : Finset (Fin m), |submatrixDisc (-M) X' Y| ≤ |submatrixDisc (-M) X Y| := by
      intro X'
      simpa [submatrixDisc_neg, abs_neg] using hmax X'
    obtain ⟨X₁, hcard, hbound⟩ := exists_half_abs_row_of_nonneg (-M) X Y hpos' hmax'
    refine ⟨X₁, hcard, ?_⟩
    simpa [submatrixDisc_neg, abs_neg] using hbound

private lemma exists_half_abs_col {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n))
    (hmax : ∀ Y' : Finset (Fin n), |submatrixDisc M X Y'| ≤ |submatrixDisc M X Y|) :
    ∃ Y₁ : Finset (Fin n), (Y₁.card = n / 2 ∨ Y₁.card = (n + 1) / 2) ∧
      (1 / 2 : ℝ) * |submatrixDisc M X Y| ≤ |submatrixDisc M X Y₁| := by
  have hmaxT : ∀ Y' : Finset (Fin n), |submatrixDisc Mᵀ Y' X| ≤ |submatrixDisc Mᵀ Y X| := by
    intro Y'
    simpa [submatrixDisc_transpose] using hmax Y'
  obtain ⟨Y₁, hcard, hbound⟩ := exists_half_abs_row Mᵀ Y X hmaxT
  exact ⟨Y₁, hcard, by simpa [submatrixDisc_transpose] using hbound⟩

private lemma half_card_compl {m : ℕ} {X : Finset (Fin m)}
    (hX : X.card = m / 2 ∨ X.card = (m + 1) / 2) :
    (Finset.univ \ X).card = m / 2 ∨ (Finset.univ \ X).card = (m + 1) / 2 := by
  have hcard : (Finset.univ \ X).card = m - X.card := by
    simp [Finset.card_sdiff, Finset.card_univ]
  rcases hX with h | h <;> omega

/-- There exist half-sized row and column sets `(X₀, Y₀)` (up to `±1` for odd dimensions) with
`submatrixDisc M X₀ Y₀ ≤ -negDisc M / 12`. -/
theorem claim_half {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (X₀ : Finset (Fin m)) (Y₀ : Finset (Fin n)),
      (X₀.card = m / 2 ∨ X₀.card = (m + 1) / 2) ∧
      (Y₀.card = n / 2 ∨ Y₀.card = (n + 1) / 2) ∧
      submatrixDisc M X₀ Y₀ ≤ -negDisc M / 12 := by
  obtain ⟨X, Y, hdisc⟩ := exists_eq_disc M
  have hmaxRow : ∀ X' : Finset (Fin m), |submatrixDisc M X' Y| ≤ |submatrixDisc M X Y| := by
    intro X'
    rw [hdisc]
    exact abs_submatrixDisc_le_disc M X' Y
  obtain ⟨X₂, hX₂card, hX₂bound⟩ := exists_half_abs_row M X Y hmaxRow
  obtain ⟨Y₁, -, hY₁eq⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ _⟩
    (fun Y' : Finset (Fin n) ↦ |submatrixDisc M X₂ Y'|)
  have hmaxCol : ∀ Y' : Finset (Fin n), |submatrixDisc M X₂ Y'| ≤ |submatrixDisc M X₂ Y₁| := by
    intro Y'
    rw [← hY₁eq]
    exact Finset.le_sup' (fun Y' : Finset (Fin n) ↦ |submatrixDisc M X₂ Y'|) (Finset.mem_univ Y')
  obtain ⟨Y₂, hY₂card, hY₂bound⟩ := exists_half_abs_col M X₂ Y₁ hmaxCol
  have hXY₁ : |submatrixDisc M X₂ Y| ≤ |submatrixDisc M X₂ Y₁| := hmaxCol Y
  have hbound : (1 / 4 : ℝ) * disc M ≤ |submatrixDisc M X₂ Y₂| := by
    linarith [hdisc]
  have hneg_le_disc : negDisc M ≤ disc M := by
    rw [disc_eq_max_posDisc_negDisc]
    exact le_max_right _ _
  rcases le_or_gt (submatrixDisc M X₂ Y₂) 0 with hle | hgt
  · refine ⟨X₂, Y₂, hX₂card, hY₂card, ?_⟩
    rw [abs_of_nonpos hle] at hbound
    linarith
  · set X₃ : Finset (Fin m) := Finset.univ \ X₂
    set Y₃ : Finset (Fin n) := Finset.univ \ Y₂
    have hX₃card := half_card_compl hX₂card
    have hY₃card := half_card_compl hY₂card
    have hpart := submatrixDisc_partition_four M X₂ Y₂
    rw [abs_of_pos hgt] at hbound
    have hsum : submatrixDisc M X₃ Y₂ + submatrixDisc M X₂ Y₃ + submatrixDisc M X₃ Y₃ ≤
        -disc M / 4 := by
      linarith
    rcases le_or_gt (submatrixDisc M X₃ Y₂) (-disc M / 12) with h1 | h1
    · exact ⟨X₃, Y₂, hX₃card, hY₂card, by linarith⟩
    · rcases le_or_gt (submatrixDisc M X₂ Y₃) (-disc M / 12) with h2 | h2
      · exact ⟨X₂, Y₃, hX₂card, hY₃card, by linarith⟩
      · exact ⟨X₃, Y₃, hX₃card, hY₃card, by linarith⟩

/-- For even dimensions `m, n`, there exist exact half-sized `(X₀, Y₀)` with
`submatrixDisc M X₀ Y₀ ≤ -negDisc M / 12`. -/
theorem claim_half_even {m n : ℕ} (hm : Even m) (hn : Even n) (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (X₀ : Finset (Fin m)) (Y₀ : Finset (Fin n)),
      X₀.card = m / 2 ∧ Y₀.card = n / 2 ∧ submatrixDisc M X₀ Y₀ ≤ -negDisc M / 12 := by
  obtain ⟨X₀, Y₀, hX, hY, hdisc⟩ := claim_half M
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hn
  have hX' : X₀.card = (k + k) / 2 := by
    rcases hX with h | h <;> omega
  have hY' : Y₀.card = (l + l) / 2 := by
    rcases hY with h | h <;> omega
  exact ⟨X₀, Y₀, hX', hY', hdisc⟩

private lemma shrink_subset_nonpos_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hm : 2 ≤ m) {X : Finset (Fin m)} (hX : X.card = m / 2 ∨ X.card = (m + 1) / 2)
    (Y : Finset (Fin n)) (hdisc : submatrixDisc M X Y ≤ 0) :
    ∃ X' : Finset (Fin m), X'.card = m / 2 ∧
      submatrixDisc M X' Y ≤ (1 / 2 : ℝ) * submatrixDisc M X Y := by
  by_cases heq : X.card = m / 2
  · exact ⟨X, heq, by linarith⟩
  · have hXsucc : X.card = (m + 1) / 2 := hX.resolve_left heq
    have hm_le : m / 2 ≤ X.card := by omega
    have hXpos : 0 < X.card := by omega
    have hXle2 : X.card ≤ 2 * (m / 2) := by omega
    obtain ⟨X', hX', hle⟩ := exists_powersetCard_sum_le hm_le hXpos
      (fun i ↦ ∑ j ∈ Y, (M i j - density M))
    rw [Finset.mem_powersetCard] at hX'
    rw [← submatrixDisc_eq_sum, ← submatrixDisc_eq_sum] at hle
    have hratio : (1 / 2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) / X.card := by
      have hXposR : (0 : ℝ) < X.card := by positivity
      rw [div_le_div_iff₀ (by norm_num) hXposR]
      exact_mod_cast by linarith
    have hmul : ((m / 2 : ℕ) : ℝ) / X.card * submatrixDisc M X Y ≤
        (1 / 2 : ℝ) * submatrixDisc M X Y :=
      mul_le_mul_of_nonpos_right hratio hdisc
    exact ⟨X', hX'.2, le_trans hle hmul⟩

/-- For dimensions `m, n ≥ 2`, there exist floor-half-sized `(X₀, Y₀)` (`|X₀| = ⌊m/2⌋`,
`|Y₀| = ⌊n/2⌋`) with `submatrixDisc M X₀ Y₀ ≤ -negDisc M / 108`. -/
theorem claim_half_floor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (X₀ : Finset (Fin m)) (Y₀ : Finset (Fin n)),
      X₀.card = m / 2 ∧ Y₀.card = n / 2 ∧ submatrixDisc M X₀ Y₀ ≤ -negDisc M / 108 := by
  obtain ⟨X₁, Y₁, hX₁, hY₁, hdisc₁⟩ := claim_half M
  have hnonpos₁ : submatrixDisc M X₁ Y₁ ≤ 0 := by linarith [negDisc_nonneg M]
  obtain ⟨X₀, hX₀card, hX₀disc⟩ := shrink_subset_nonpos_row M hm hX₁ Y₁ hnonpos₁
  have hnonpos₂ : submatrixDisc Mᵀ Y₁ X₀ ≤ 0 := by
    rw [submatrixDisc_transpose]
    linarith
  obtain ⟨Y₀, hY₀card, hY₀disc⟩ := shrink_subset_nonpos_row Mᵀ hn hY₁ X₀ hnonpos₂
  rw [submatrixDisc_transpose, submatrixDisc_transpose] at hY₀disc
  refine ⟨X₀, Y₀, hX₀card, hY₀card, ?_⟩
  linarith [negDisc_nonneg M]

end PosNegAndHalf

/-! ### 4. Bilinear Discrepancy Relaxation -/

section BilinearBoxDisc

/-- Bilinear discrepancy `xᵀ (M - density M · J) y` of `M` against vectors `x` and `y`. -/
noncomputable def bilinearDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ)
    (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, x i * (M i j - density M) * y j

/-- Definitional formula for `bilinearDisc`. -/
lemma bilinearDisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ)
    (y : Fin n → ℝ) :
    bilinearDisc M x y = ∑ i : Fin m, ∑ j : Fin n, x i * (M i j - density M) * y j := by rfl

/-- Box-relaxed discrepancy `sup {bilinearDisc M x y : x ∈ [-1, 1]^m, y ∈ [-1, 1]^n}`. -/
noncomputable def boxDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
    (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧ r = bilinearDisc M x y}

/-- Definitional formula for `boxDisc`. -/
lemma boxDisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    boxDisc M = sSup {r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧ r = bilinearDisc M x y} := by rfl

/-- The feasible set defining `boxDisc M` is bounded above. -/
lemma boxDisc_bddAbove {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧ r = bilinearDisc M x y} := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, |M i j - density M|, ?_⟩
  rintro r ⟨x, y, hx, hy, rfl⟩
  calc
    bilinearDisc M x y ≤ ∑ i : Fin m, ∑ j : Fin n, |x i * (M i j - density M) * y j| := by
      rw [bilinearDisc_def]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ = ∑ i : Fin m, ∑ j : Fin n, |x i| * |M i j - density M| * |y j| := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_mul]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, 1 * |M i j - density M| * 1 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hxi : |x i| ≤ 1 := abs_le.mpr (hx i)
      have hyj : |y j| ≤ 1 := abs_le.mpr (hy j)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hxi (abs_nonneg _)) hyj
        (abs_nonneg _) (by positivity)
    _ = ∑ i : Fin m, ∑ j : Fin n, |M i j - density M| := by simp

/-- Every bilinear form value on `[-1, 1]^m × [-1, 1]^n` is at most `boxDisc M`. -/
lemma bilinearDisc_le_boxDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {x : Fin m → ℝ}
    {y : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1) 1) (hy : ∀ j, y j ∈ Set.Icc (-1) 1) :
    bilinearDisc M x y ≤ boxDisc M :=
  le_csSup (boxDisc_bddAbove M) ⟨x, y, hx, hy, rfl⟩

/-- `boxDisc M` is nonnegative. -/
lemma boxDisc_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ boxDisc M := by
  have h0 : bilinearDisc M 0 0 = 0 := by simp [bilinearDisc_def]
  rw [← h0]
  exact bilinearDisc_le_boxDisc M (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)

private lemma coord_affine_round_prefix {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (haff : ∀ (x : Fin k → ℝ) (i : Fin k),
      ∃ c d : ℝ, ∀ t : ℝ, f (Function.update x i t) = t * c + d)
    (s : ℕ) (hs : s ≤ k) (x : Fin k → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1) 1) :
    ∃ x' : Fin k → ℝ,
      (∀ i : Fin k, i.val < s → x' i = -1 ∨ x' i = 1) ∧
      (∀ i : Fin k, s ≤ i.val → x' i = x i) ∧
      f x ≤ f x' := by
  induction s generalizing x with
  | zero =>
    exact ⟨x, fun _ h ↦ False.elim (Nat.not_lt_zero _ h), fun _ _ ↦ rfl, le_rfl⟩
  | succ s ih =>
    have hsle : s ≤ k := Nat.le_of_succ_le hs
    obtain ⟨x₁, hlt, hge, hf₁⟩ := ih hsle x hx
    let i₀ : Fin k := ⟨s, hs⟩
    have hi₀ : x₁ i₀ ∈ Set.Icc (-1) 1 := by
      rw [hge i₀ le_rfl]
      exact hx i₀
    obtain ⟨c, d, hc⟩ := haff x₁ i₀
    have hupd : Function.update x₁ i₀ (x₁ i₀) = x₁ := Function.update_eq_self i₀ x₁
    have hx₁_eq : f x₁ = ((1 - x₁ i₀) / 2) * f (Function.update x₁ i₀ (-1)) +
        ((1 + x₁ i₀) / 2) * f (Function.update x₁ i₀ 1) := by
      have hself : f x₁ = x₁ i₀ * c + d := by
        conv_lhs => rw [← hupd]
        exact hc (x₁ i₀)
      rw [hself, hc (-1), hc 1]
      ring
    have hα : 0 ≤ (1 - x₁ i₀) / 2 := by linarith [hi₀.1, hi₀.2]
    have hβ : 0 ≤ (1 + x₁ i₀) / 2 := by linarith [hi₀.1, hi₀.2]
    let sgn : ℝ := if f (Function.update x₁ i₀ (-1)) ≤ f (Function.update x₁ i₀ 1) then 1 else -1
    have hsgn : sgn = -1 ∨ sgn = 1 := by
      dsimp only [sgn]; split_ifs <;> simp
    have hmax_neg : f (Function.update x₁ i₀ (-1)) ≤ f (Function.update x₁ i₀ sgn) := by
      dsimp only [sgn]; split_ifs with h <;> [exact h; exact le_rfl]
    have hmax_pos : f (Function.update x₁ i₀ 1) ≤ f (Function.update x₁ i₀ sgn) := by
      dsimp only [sgn]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]
    refine ⟨Function.update x₁ i₀ sgn, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hieq : i = i₀
      · subst hieq; simpa using hsgn
      · rw [Function.update_of_ne hieq]
        exact hlt i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun heq ↦ hieq (Fin.ext heq)))
    · intro i hi
      have hne : i ≠ i₀ := fun heq ↦ by
        subst heq
        exact absurd hi (Nat.not_le_of_gt (Nat.lt_succ_self s))
      rw [Function.update_of_ne hne]
      exact hge i (Nat.le_of_succ_le hi)
    · have hle : f x₁ ≤ f (Function.update x₁ i₀ sgn) := by
        calc
          f x₁ = ((1 - x₁ i₀) / 2) * f (Function.update x₁ i₀ (-1)) +
              ((1 + x₁ i₀) / 2) * f (Function.update x₁ i₀ 1) := hx₁_eq
          _ ≤ ((1 - x₁ i₀) / 2) * f (Function.update x₁ i₀ sgn) +
              ((1 + x₁ i₀) / 2) * f (Function.update x₁ i₀ sgn) := by gcongr
          _ = f (Function.update x₁ i₀ sgn) := by ring
      exact le_trans hf₁ hle

private lemma bilinearDisc_affine_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℝ) (x : Fin m → ℝ) (i₀ : Fin m) :
    ∃ c d : ℝ, ∀ t : ℝ, bilinearDisc M (Function.update x i₀ t) y = t * c + d := by
  refine ⟨∑ j : Fin n, (M i₀ j - density M) * y j,
    ∑ i ∈ Finset.univ.erase i₀, x i * ∑ j : Fin n, (M i j - density M) * y j, fun t ↦ ?_⟩
  rw [bilinearDisc_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [Function.update_self, mul_assoc, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma bilinearDisc_affine_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (j₀ : Fin n) :
    ∃ c d : ℝ, ∀ t : ℝ, bilinearDisc M x (Function.update y j₀ t) = t * c + d := by
  have hsymm : ∀ z : Fin n → ℝ, bilinearDisc M x z = bilinearDisc Mᵀ z x := fun z ↦ by
    rw [bilinearDisc_def, bilinearDisc_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, density_transpose]
    ring
  obtain ⟨c, d, hcd⟩ := bilinearDisc_affine_left Mᵀ x y j₀
  exact ⟨c, d, fun t ↦ by rw [hsymm, hcd t]⟩

private noncomputable def boolToSign {k : ℕ} (b : Fin k → Bool) : Fin k → ℝ :=
  fun i ↦ if b i then 1 else -1

private lemma boolToSign_mem {k : ℕ} (b : Fin k → Bool) (i : Fin k) :
    boolToSign b i ∈ Set.Icc (-1) 1 := by
  cases hb : b i <;> simp [boolToSign, hb]

/-- `boxDisc M` is attained by `±1` sign vectors `x ∈ {-1, 1}^m` and `y ∈ {-1, 1}^n`. -/
theorem exists_sign_eq_boxDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i = -1 ∨ x i = 1) ∧ (∀ j, y j = -1 ∨ y j = 1) ∧
      bilinearDisc M x y = boxDisc M := by
  let S : Finset ((Fin m → Bool) × (Fin n → Bool)) := Finset.univ
  have hne : S.Nonempty := ⟨(fun _ ↦ true, fun _ ↦ true), Finset.mem_univ _⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' hne
    (fun p : (Fin m → Bool) × (Fin n → Bool) ↦
      bilinearDisc M (boolToSign p.1) (boolToSign p.2))
  let x₀ := boolToSign p.1
  let y₀ := boolToSign p.2
  have hx₀_sign : ∀ i, x₀ i = -1 ∨ x₀ i = 1 := fun i ↦ by
    cases hb : p.1 i <;> simp [x₀, boolToSign, hb]
  have hy₀_sign : ∀ j, y₀ j = -1 ∨ y₀ j = 1 := fun j ↦ by
    cases hc : p.2 j <;> simp [y₀, boolToSign, hc]
  have hbox_eq : boxDisc M = bilinearDisc M x₀ y₀ := by
    refine le_antisymm ?_ ?_
    · rw [boxDisc_def]
      refine csSup_le ⟨bilinearDisc M x₀ y₀, x₀, y₀, fun i ↦ boolToSign_mem p.1 i,
        fun j ↦ boolToSign_mem p.2 j, rfl⟩ ?_
      rintro r ⟨x, y, hx, hy, rfl⟩
      obtain ⟨x', hx', -, hle₁⟩ := coord_affine_round_prefix (fun u ↦ bilinearDisc M u y)
        (fun u i ↦ bilinearDisc_affine_left M y u i) m le_rfl x hx
      obtain ⟨y', hy', -, hle₂⟩ := coord_affine_round_prefix (fun v ↦ bilinearDisc M x' v)
        (fun v j ↦ bilinearDisc_affine_right M x' v j) n le_rfl y hy
      classical
      let b : Fin m → Bool := fun i ↦ decide (x' i = 1)
      let c : Fin n → Bool := fun j ↦ decide (y' j = 1)
      have hb_eq : boolToSign b = x' := funext fun i ↦ by
        rcases hx' i i.isLt with h | h <;> norm_num [b, boolToSign, h]
      have hc_eq : boolToSign c = y' := funext fun j ↦ by
        rcases hy' j j.isLt with h | h <;> norm_num [c, boolToSign, h]
      have hmax : bilinearDisc M (boolToSign b) (boolToSign c) ≤
          S.sup' hne (fun q : (Fin m → Bool) × (Fin n → Bool) ↦
            bilinearDisc M (boolToSign q.1) (boolToSign q.2)) :=
        Finset.le_sup' (fun q : (Fin m → Bool) × (Fin n → Bool) ↦
          bilinearDisc M (boolToSign q.1) (boolToSign q.2)) (Finset.mem_univ (b, c))
      rw [hp, hb_eq, hc_eq] at hmax
      exact le_trans hle₁ (le_trans hle₂ hmax)
    · exact bilinearDisc_le_boxDisc M (fun i ↦ boolToSign_mem p.1 i)
        (fun j ↦ boolToSign_mem p.2 j)
  exact ⟨x₀, y₀, hx₀_sign, hy₀_sign, hbox_eq.symm⟩

private lemma bilinearDisc_sign_partition {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : ∀ i, x i = -1 ∨ x i = 1)
    (hy : ∀ j, y j = -1 ∨ y j = 1) :
    let X₁ := Finset.univ.filter (fun i ↦ x i = 1)
    let X₂ := Finset.univ \ X₁
    let Y₁ := Finset.univ.filter (fun j ↦ y j = 1)
    let Y₂ := Finset.univ \ Y₁
    bilinearDisc M x y = submatrixDisc M X₁ Y₁ - submatrixDisc M X₁ Y₂ -
      submatrixDisc M X₂ Y₁ + submatrixDisc M X₂ Y₂ := by
  classical
  intro X₁ X₂ Y₁ Y₂
  have hXdisj : Disjoint X₁ X₂ := disjoint_sdiff_self_right
  have hXunion : X₁ ∪ X₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hYdisj : Disjoint Y₁ Y₂ := disjoint_sdiff_self_right
  have hYunion : Y₁ ∪ Y₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hsplit_inner : ∀ i : Fin m, ∑ j : Fin n, x i * (M i j - density M) * y j =
      x i * (∑ j ∈ Y₁, (M i j - density M) - ∑ j ∈ Y₂, (M i j - density M)) := by
    intro i
    rw [← hYunion, Finset.sum_union hYdisj]
    have h1 : ∑ j ∈ Y₁, x i * (M i j - density M) * y j =
        x i * ∑ j ∈ Y₁, (M i j - density M) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2, mul_one]
    have h2 : ∑ j ∈ Y₂, x i * (M i j - density M) * y j =
        -(x i * ∑ j ∈ Y₂, (M i j - density M)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : y j ≠ 1 := fun h ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hjneg : y j = -1 := (hy j).resolve_right hjne
      rw [hjneg]
      ring
    rw [h1, h2]
    ring
  rw [bilinearDisc_def]
  simp_rw [hsplit_inner]
  rw [← hXunion, Finset.sum_union hXdisj]
  have hA : ∑ i ∈ X₁, x i * (∑ j ∈ Y₁, (M i j - density M) - ∑ j ∈ Y₂, (M i j - density M)) =
      submatrixDisc M X₁ Y₁ - submatrixDisc M X₁ Y₂ := by
    rw [submatrixDisc_eq_sum, submatrixDisc_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, one_mul]
  have hB : ∑ i ∈ X₂, x i * (∑ j ∈ Y₁, (M i j - density M) - ∑ j ∈ Y₂, (M i j - density M)) =
      -(submatrixDisc M X₂ Y₁ - submatrixDisc M X₂ Y₂) := by
    rw [submatrixDisc_eq_sum, submatrixDisc_eq_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hine : x i ≠ 1 := fun h ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hineg : x i = -1 := (hx i).resolve_right hine
    rw [hineg]
    ring
  rw [hA, hB]
  ring

private lemma bilinearDisc_indicator {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) (s : ℝ) :
    bilinearDisc M (fun i ↦ if i ∈ X then s else 0) (fun j ↦ if j ∈ Y then 1 else 0) =
      s * submatrixDisc M X Y := by
  classical
  rw [bilinearDisc_def, submatrixDisc_eq_sum, Finset.mul_sum]
  calc
    ∑ i : Fin m, ∑ j : Fin n,
        (if i ∈ X then s else 0) * (M i j - density M) * (if j ∈ Y then 1 else 0)
        = ∑ i : Fin m, if i ∈ X then s * ∑ j ∈ Y, (M i j - density M) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ X
          · simp only [hi, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
              Finset.univ_inter, Finset.mul_sum]
          · simp [hi]
    _ = ∑ i ∈ X, s * ∑ j ∈ Y, (M i j - density M) := by
          simp

/-- Global discrepancy and `boxDisc` agree within a factor of `4`:
`disc M ≤ boxDisc M ≤ 4 * disc M`. -/
theorem disc_boxDisc_bounds {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    disc M ≤ boxDisc M ∧ boxDisc M ≤ 4 * disc M := by
  classical
  constructor
  · obtain ⟨X, Y, hdisc⟩ := exists_eq_disc M
    rw [← hdisc]
    have hy : ∀ j : Fin n, (if j ∈ Y then (1 : ℝ) else 0) ∈ Set.Icc (-1) 1 := fun j ↦ by
      by_cases hj : j ∈ Y <;> simp [hj]
    rcases le_total 0 (submatrixDisc M X Y) with h | h
    · rw [abs_of_nonneg h]
      have hx : ∀ i : Fin m, (if i ∈ X then (1 : ℝ) else 0) ∈ Set.Icc (-1) 1 := fun i ↦ by
        by_cases hi : i ∈ X <;> simp [hi]
      have hbil := bilinearDisc_le_boxDisc M hx hy
      rwa [bilinearDisc_indicator M X Y 1, one_mul] at hbil
    · rw [abs_of_nonpos h]
      have hx : ∀ i : Fin m, (if i ∈ X then (-1 : ℝ) else 0) ∈ Set.Icc (-1) 1 := fun i ↦ by
        by_cases hi : i ∈ X <;> simp [hi]
      have hbil := bilinearDisc_le_boxDisc M hx hy
      rwa [bilinearDisc_indicator M X Y (-1), neg_one_mul] at hbil
  · obtain ⟨x, y, hx, hy, hbox⟩ := exists_sign_eq_boxDisc M
    rw [← hbox, bilinearDisc_sign_partition M hx hy]
    set X₁ := Finset.univ.filter (fun i ↦ x i = 1)
    set X₂ := Finset.univ \ X₁
    set Y₁ := Finset.univ.filter (fun j ↦ y j = 1)
    set Y₂ := Finset.univ \ Y₁
    have h1 : submatrixDisc M X₁ Y₁ ≤ disc M :=
      le_trans (le_abs_self _) (abs_submatrixDisc_le_disc M X₁ Y₁)
    have h2 : -submatrixDisc M X₁ Y₂ ≤ disc M :=
      le_trans (neg_le_abs _) (abs_submatrixDisc_le_disc M X₁ Y₂)
    have h3 : -submatrixDisc M X₂ Y₁ ≤ disc M :=
      le_trans (neg_le_abs _) (abs_submatrixDisc_le_disc M X₂ Y₁)
    have h4 : submatrixDisc M X₂ Y₂ ≤ disc M :=
      le_trans (le_abs_self _) (abs_submatrixDisc_le_disc M X₂ Y₂)
    linarith

/-- Positive discrepancy and `boxDisc` agree within a factor of `12`:
`posDisc M ≤ boxDisc M ≤ 12 * posDisc M`. -/
theorem claim_boxDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    posDisc M ≤ boxDisc M ∧ boxDisc M ≤ 12 * posDisc M := by
  obtain ⟨hd1, hd2⟩ := disc_boxDisc_bounds M
  have hpos_le_disc : posDisc M ≤ disc M := by
    rw [disc_eq_max_posDisc_negDisc]
    exact le_max_left _ _
  have hdisc_le_pos : disc M ≤ 3 * posDisc M := by
    rw [disc_eq_max_posDisc_negDisc]
    refine max_le (by linarith [posDisc_nonneg M]) ?_
    linarith [claim_pos_neg M]
  exact ⟨le_trans hpos_le_disc hd1, by linarith⟩

end BilinearBoxDisc

/-! ### 5. Order-Preserving Submatrix Extraction -/

section SubmatrixOfFinset

/-- Induced `X.card × Y.card` submatrix of `M` on row set `X` and column set `Y`. -/
def submatrixOfFinset {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) : Matrix (Fin X.card) (Fin Y.card) ℝ :=
  M.submatrix (X.orderEmbOfFin rfl) (Y.orderEmbOfFin rfl)

/-- Definitional formula for `submatrixOfFinset`. -/
lemma submatrixOfFinset_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) :
    submatrixOfFinset M X Y = M.submatrix (X.orderEmbOfFin rfl) (Y.orderEmbOfFin rfl) := by rfl

/-- Entrywise evaluation of `submatrixOfFinset`. -/
@[simp, grind =]
lemma submatrixOfFinset_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : Finset (Fin m))
    (Y : Finset (Fin n)) (i : Fin X.card) (j : Fin Y.card) :
    submatrixOfFinset M X Y i j = M (X.orderEmbOfFin rfl i) (Y.orderEmbOfFin rfl j) := by rfl

/-- Induced submatrices of binary matrices remain binary. -/
lemma isBinaryMatrix_submatrixOfFinset {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    IsBinaryMatrix (submatrixOfFinset M X Y) :=
  hM.submatrix (X.orderEmbOfFin rfl) (Y.orderEmbOfFin rfl)

/-- Extracting an induced submatrix does not increase matrix rank. -/
lemma rank_submatrixOfFinset_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    (submatrixOfFinset M X Y).rank ≤ M.rank :=
  Matrix.rank_submatrix_le M (X.orderEmbOfFin rfl) (Y.orderEmbOfFin rfl)

/-- `onesCount` of `submatrixOfFinset M X Y` equals `submatrixOnesCount M X Y`. -/
lemma onesCount_submatrixOfFinset_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    onesCount (submatrixOfFinset M X Y) = submatrixOnesCount M X Y := by
  rw [onesCount_def, submatrixOnesCount_def]
  have hX : ∑ i : Fin X.card, (∑ j : Fin Y.card, submatrixOfFinset M X Y i j) =
      ∑ i ∈ X, ∑ j : Fin Y.card, M i (Y.orderEmbOfFin rfl j) := by
    have hmap := Finset.map_orderEmbOfFin_univ X rfl
    conv_rhs => rw [← hmap, Finset.sum_map]
    rfl
  rw [hX]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmap := Finset.map_orderEmbOfFin_univ Y rfl
  conv_rhs => rw [← hmap, Finset.sum_map]
  rfl

/-- `density` of `submatrixOfFinset M X Y` equals `submatrixDensity M X Y`. -/
lemma density_submatrixOfFinset_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin n)) :
    density (submatrixOfFinset M X Y) = submatrixDensity M X Y := by
  rw [density_def, onesCount_submatrixOfFinset_eq, submatrixDensity_def]

end SubmatrixOfFinset

end Papers.arxiv_2311_18524
