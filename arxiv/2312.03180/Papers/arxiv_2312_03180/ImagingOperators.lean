module
/- Source paper attribution (adapted work):
Title: Image reconstructions using sparse dictionary representations and implicit, non-negative
mappings
Authors: Elizabeth Newman, Jack Michael Solomon, Matthias Chung
Source: arXiv:2312.03180 (v1), https://arxiv.org/abs/2312.03180
Copyright: Copyright (c) 2023 Elizabeth Newman, Jack Michael Solomon, Matthias Chung
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2312_03180.DictionaryModel

/-!
# Evaluation Metrics, Generalized Tikhonov NNLS, and Forward/Smoothing Imaging Operators

This module formalizes the mathematical models and experiment setup of Section 4 of *Image
reconstructions using sparse dictionary representations and implicit, non-negative mappings* by
Elizabeth Newman, Jack Michael Solomon, and Matthias Chung (`arXiv:2312.03180v1`):

1. **Reconstruction quality and storage metrics**: relative residual (`relResidual`), relative
   error (`relError`), relative sparsity (`relSparsity`), matrix nonzero count (`nnzMatrix`), and
   matrix density (`matrixDensity`), with zero-metric characterizations, quadratic residual-to-NNLS
   correspondence, and the storage-cost reduction characterization `relSparsity yTrue x < 1`.
2. **Generalized Tikhonov regularization and exact NNLS reduction**: image-space Tikhonov
   objective `tikhonovImageObj`, stacked augmented matrix `tikhonovAugMatrix` and padded right-hand
   side `tikhonovAugRhs`, exact equivalence with `NNLS.primalObj` (both in image space and under
   dictionary synthesis `dictSynthesize`), strict convexity, and unique non-negative minimization
   under the trivial joint kernel condition $\ker C \cap \ker L = \{0\}$.
3. **2D finite-difference smoothing operators**: row predicate `IsFiniteDiffRow` (each row contains
   a single $+1$ and a single $-1$), universal constant-image annihilation and exact nonzero count
   `2 * Fintype.card rowIdx`, together with all three 2D finite-difference regularizers:
   - `pixelSmoother` (all adjacent pixels, with exact constant-image kernel characterization),
   - `patchBorderSmoother` (adjacent pixels across patch boundaries),
   - `patchSmoother` (corresponding pixels of adjacent patches, with exact piecewise-identical-patch
     kernel characterization).
4. **Forward imaging operators and concrete non-vacuity witness**:
   - 1D/2D separable banded Gaussian Toeplitz blur (`bandedToeplitz1D`, `gaussianBlur2D`) with
     symmetry, Toeplitz shift-invariance, non-negativity, unit diagonal, Kronecker separable
     matrix-vector action, and bandwidth sparsity bounds;
   - missing-pixel subsampling (`missingPixelMatrix`) with row-orthonormality, exact nonzero count
     and density, and underdetermined non-uniqueness;
   - stacked multi-frame superresolution (`superresMatrix`, `superresRhs`) reducing directly to
     generalized Tikhonov NNLS;
   - a concrete $2 \times 2$ underdetermined inpainting problem (50% missing pixels) regularized by
     `pixelSmoother 1 1` exhibiting trivial joint kernel and a unique non-negative solution.

## Main declarations

- Metrics & sparsity: `Papers.arxiv_2312_03180.relResidual`,
  `Papers.arxiv_2312_03180.relError`, `Papers.arxiv_2312_03180.relSparsity`,
  `Papers.arxiv_2312_03180.relResidual_sq_eq_primalObj`,
  `Papers.arxiv_2312_03180.relSparsity_lt_one_iff`,
  `Papers.arxiv_2312_03180.nnzMatrix`, `Papers.arxiv_2312_03180.matrixDensity`.
- Generalized Tikhonov NNLS: `Papers.arxiv_2312_03180.tikhonovImageObj`,
  `Papers.arxiv_2312_03180.tikhonovAugMatrix`,
  `Papers.arxiv_2312_03180.tikhonovAugRhs`,
  `Papers.arxiv_2312_03180.primalObj_tikhonovAugMatrix`,
  `Papers.arxiv_2312_03180.primalObj_tikhonovAugMatrix_mul_dict`,
  `Papers.arxiv_2312_03180.injective_mulVec_tikhonovAugMatrix_iff`,
  `Papers.arxiv_2312_03180.strictConvexOn_tikhonovImageObj_of_trivial_joint_kernel`,
  `Papers.arxiv_2312_03180.existsUnique_tikhonovImageObj_minimizer_of_trivial_joint_kernel`.
- Finite-difference regularizers: `Papers.arxiv_2312_03180.IsFiniteDiffRow`,
  `Papers.arxiv_2312_03180.pixelSmoother`,
  `Papers.arxiv_2312_03180.pixelSmoother_row_card`,
  `Papers.arxiv_2312_03180.pixelSmoother_col_card`,
  `Papers.arxiv_2312_03180.pixelSmoother_mulVec_eq_zero_iff`,
  `Papers.arxiv_2312_03180.patchBorderSmoother`,
  `Papers.arxiv_2312_03180.patchBorderSmoother_row_card`,
  `Papers.arxiv_2312_03180.patchBorderSmoother_col_card`,
  `Papers.arxiv_2312_03180.patchSmoother`,
  `Papers.arxiv_2312_03180.patchSmoother_row_card`,
  `Papers.arxiv_2312_03180.patchSmoother_col_card`,
  `Papers.arxiv_2312_03180.patchSmoother_mulVec_eq_zero_iff`.
- Forward imaging operators & witnesses: `Papers.arxiv_2312_03180.bandedToeplitz1D`,
  `Papers.arxiv_2312_03180.gaussianBlur2D`,
  `Papers.arxiv_2312_03180.gaussianBlur2D_mulVec_vec`,
  `Papers.arxiv_2312_03180.missingPixelMatrix`,
  `Papers.arxiv_2312_03180.missingPixelMatrix_mul_transpose`,
  `Papers.arxiv_2312_03180.superresMatrix`, `Papers.arxiv_2312_03180.superresRhs`,
  `Papers.arxiv_2312_03180.superres_obj_eq_two_mul_tikhonovImageObj`,
  `Papers.arxiv_2312_03180.twoByTwo_missingPixel_pixelSmoother_existsUnique`.

## Source correspondence

- Section 4.1: `relResidual`, `relError`, `relSparsity`,
  `nnzMatrix`, `matrixDensity`, `tikhonovImageObj`, `tikhonovAugMatrix`, `tikhonovAugRhs`,
  `IsFiniteDiffRow`, `pixelSmoother`, `pixelSmoother_row_card`, `pixelSmoother_col_card`,
  `patchBorderSmoother`, `patchBorderSmoother_row_card`, `patchBorderSmoother_col_card`,
  `patchSmoother`, `patchSmoother_row_card`, `patchSmoother_col_card`.
- Section 4.2: `bandedToeplitz1D`, `gaussianBlur2D` and properties.
- Section 4.3: `missingPixelMatrix` and properties.
- Section 4.4: `patchSmoother_mulVec_eq_zero_iff` and
  `tikhonovImageObj`.
- Section 4.5: `superresMatrix`, `superresRhs`, and
  superresolution-to-Tikhonov NNLS reduction theorems.

## Formalization Notes

None.
-/

public section

open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_03180

/-! ### Private `nnzVec`, Euclidean norm, and finite-difference helpers -/

private lemma nnzVec_eq_card_support {K : Type*} [Fintype K] (x : K → ℝ)
    [DecidablePred fun k ↦ x k ≠ 0] :
    nnzVec x = (Finset.univ.filter fun k ↦ x k ≠ 0).card := by
  have h0 : ∃ p : DecidablePred (fun k : K ↦ x k ≠ 0),
      nnzVec x = (@Finset.filter K (fun k ↦ x k ≠ 0) p Finset.univ).card := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := h0
  refine hp.trans (congrArg Finset.card ?_)
  ext k
  simp [Finset.mem_filter]

private lemma norm_sq_sum_type_toLp {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℝ) (v : β → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim u v)‖ ^ 2 =
      ‖WithLp.toLp 2 u‖ ^ 2 + ‖WithLp.toLp 2 v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private lemma grid_eq_zero_zero_of_diff_zero {M N : ℕ} (y : Fin (M + 1) → Fin (N + 1) → ℝ)
    (hhor : ∀ i (j : Fin N), y i j.succ - y i j.castSucc = 0)
    (hver : ∀ (i : Fin M) j, y i.succ j - y i.castSucc j = 0)
    (i : Fin (M + 1)) (j : Fin (N + 1)) : y i j = y 0 0 := by
  have hcol : ∀ k : ℕ, ∀ hk : k < M + 1, y ⟨k, hk⟩ 0 = y 0 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < M := Nat.lt_of_succ_lt_succ hk
      have hdiff := hver ⟨k, hk'⟩ 0
      have heq : y ⟨k + 1, hk⟩ 0 = y ⟨k, Nat.lt_succ_of_lt hk'⟩ 0 := sub_eq_zero.mp hdiff
      exact heq.trans (ih (Nat.lt_succ_of_lt hk'))
  have hrow : ∀ l : ℕ, ∀ hl : l < N + 1, y i ⟨l, hl⟩ = y i 0 := by
    intro l
    induction l with
    | zero => intro _; rfl
    | succ l ih =>
      intro hl
      have hl' : l < N := Nat.lt_of_succ_lt_succ hl
      have hdiff := hhor i ⟨l, hl'⟩
      have heq : y i ⟨l + 1, hl⟩ = y i ⟨l, Nat.lt_succ_of_lt hl'⟩ := sub_eq_zero.mp hdiff
      exact heq.trans (ih (Nat.lt_succ_of_lt hl'))
  exact (hrow j.1 j.2).trans (hcol i.1 i.2)

private lemma finiteDiffRow_dotProduct {α : Type*} [Fintype α] {r : α → ℝ}
    {j₁ j₂ : α} (hne : j₁ ≠ j₂) (h1 : r j₁ = 1) (h2 : r j₂ = -1)
    (h0 : ∀ j, j ≠ j₁ → j ≠ j₂ → r j = 0) (y : α → ℝ) :
    r ⬝ᵥ y = y j₁ - y j₂ := by
  classical
  rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, r j * y j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj₂ : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have hj₁ : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [h0 j hj₁ hj₂, zero_mul]
  rw [hrest, add_zero, h1, h2]
  ring

private lemma dotProduct_ite_diff {α : Type*} [Fintype α] [DecidableEq α] {j₁ j₂ : α}
    (hne : j₁ ≠ j₂) (y : α → ℝ) :
    (fun p : α ↦ if p = j₁ then (1 : ℝ) else if p = j₂ then -1 else 0) ⬝ᵥ y = y j₁ - y j₂ :=
  finiteDiffRow_dotProduct hne (ite_eq_left rfl)
    (by rw [ite_eq_right hne.symm, ite_eq_left rfl])
    (fun p h1 h2 ↦ by rw [ite_eq_right h1, ite_eq_right h2]) y

/-! ### 1. Reconstruction quality, relative sparsity, and matrix sparsity metrics -/

section Metrics

variable {m n K : Type*}

/-- Relative residual $\|\mathbf{A}\mathbf{x} - \mathbf{b}\|_2 / \|\mathbf{b}\|_2$ on
`EuclideanSpace`. -/
noncomputable def relResidual [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ K) : ℝ :=
  ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ / ‖b‖

lemma relResidual_def [Fintype m] [Fintype K] (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ K) :
    relResidual A b x = ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ / ‖b‖ := by rfl

/-- Non-negativity of `relResidual A b x`. -/
lemma relResidual_nonneg [Fintype m] [Fintype K] (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ K) : 0 ≤ relResidual A b x := by
  rw [relResidual_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact zero characterization for `relResidual`: when `b ≠ 0`, `relResidual A b x = 0` iff
`A x = b`. -/
theorem relResidual_eq_zero_iff [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    {b : EuclideanSpace ℝ m} (hb : b ≠ 0) (x : EuclideanSpace ℝ K) :
    relResidual A b x = 0 ↔ WithLp.toLp 2 (A *ᵥ x.ofLp) = b := by
  rw [relResidual_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id fun hb0 ↦ absurd hb0 hb, fun h ↦ Or.inl h⟩

/-- Quadratic connection between `relResidual` and `NNLS.primalObj`: when `b ≠ 0`,
`(relResidual A b x) ^ 2 = 2 * NNLS.primalObj A b x / ‖b‖ ^ 2`. -/
theorem relResidual_sq_eq_primalObj [Fintype m] [Fintype K] (A : Matrix m K ℝ)
    {b : EuclideanSpace ℝ m} (hb : b ≠ 0) (x : EuclideanSpace ℝ K) :
    (relResidual A b x) ^ 2 = 2 * NNLS.primalObj A b x / ‖b‖ ^ 2 := by
  have hb_norm : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  rw [relResidual_def, NNLS.primalObj_def, div_pow]
  field_simp [hb_norm]

/-- Relative reconstruction error $\|\mathbf{y}_{\mathrm{true}} - \mathbf{G}\mathbf{x}\|_2 /
\|\mathbf{y}_{\mathrm{true}}\|_2$. -/
noncomputable def relError [Fintype n] [Fintype K] (G : Matrix n K ℝ)
    (yTrue : EuclideanSpace ℝ n) (x : EuclideanSpace ℝ K) : ℝ :=
  ‖yTrue - dictSynthesize G x‖ / ‖yTrue‖

lemma relError_def [Fintype n] [Fintype K] (G : Matrix n K ℝ) (yTrue : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ K) :
    relError G yTrue x = ‖yTrue - dictSynthesize G x‖ / ‖yTrue‖ := by rfl

/-- Non-negativity of `relError G yTrue x`. -/
lemma relError_nonneg [Fintype n] [Fintype K] (G : Matrix n K ℝ) (yTrue : EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ K) : 0 ≤ relError G yTrue x := by
  rw [relError_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact zero characterization for `relError`: when `yTrue ≠ 0`, `relError G yTrue x = 0` iff
`dictSynthesize G x = yTrue`. -/
theorem relError_eq_zero_iff [Fintype n] [Fintype K] (G : Matrix n K ℝ)
    {yTrue : EuclideanSpace ℝ n} (hy : yTrue ≠ 0) (x : EuclideanSpace ℝ K) :
    relError G yTrue x = 0 ↔ dictSynthesize G x = yTrue := by
  rw [relError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ h.elim id fun hy0 ↦ absurd hy0 hy, fun h ↦ Or.inl h⟩

/-- Relative sparsity $\mathrm{nnz}(\mathbf{x}) / \mathrm{nnz}(\mathbf{y}_{\mathrm{true}})$
measuring storage cost of dictionary coefficients relative to the true image. -/
noncomputable def relSparsity [Fintype n] [Fintype K] (yTrue : n → ℝ) (x : K → ℝ) : ℝ :=
  (nnzVec x : ℝ) / (nnzVec yTrue : ℝ)

lemma relSparsity_def [Fintype n] [Fintype K] (yTrue : n → ℝ) (x : K → ℝ) :
    relSparsity yTrue x = (nnzVec x : ℝ) / (nnzVec yTrue : ℝ) := by rfl

/-- Non-negativity of `relSparsity yTrue x`. -/
lemma relSparsity_nonneg [Fintype n] [Fintype K] (yTrue : n → ℝ) (x : K → ℝ) :
    0 ≤ relSparsity yTrue x := by
  rw [relSparsity_def]
  positivity

/-- Exact zero characterization for `relSparsity`: when `yTrue ≠ 0`, `relSparsity yTrue x = 0` iff
`x = 0`. -/
theorem relSparsity_eq_zero_iff [Fintype n] [Fintype K] {yTrue : n → ℝ} (hy : yTrue ≠ 0)
    (x : K → ℝ) : relSparsity yTrue x = 0 ↔ x = 0 := by
  have hy_pos : (0 : ℝ) < (nnzVec yTrue : ℝ) := Nat.cast_pos.mpr (nnzVec_pos_iff.mpr hy)
  rw [relSparsity_def, div_eq_zero_iff, Nat.cast_eq_zero, nnzVec_eq_zero_iff]
  exact ⟨fun h ↦ h.elim id fun hy0 ↦ absurd hy0 hy_pos.ne', fun h ↦ Or.inl h⟩

/-- Storage-cost reduction characterization: for `yTrue ≠ 0`, `relSparsity yTrue x < 1` if and
only if `nnzVec x < nnzVec yTrue`. -/
theorem relSparsity_lt_one_iff [Fintype n] [Fintype K] {yTrue : n → ℝ} (hy : yTrue ≠ 0)
    (x : K → ℝ) : relSparsity yTrue x < 1 ↔ nnzVec x < nnzVec yTrue := by
  have hy_pos : (0 : ℝ) < (nnzVec yTrue : ℝ) := Nat.cast_pos.mpr (nnzVec_pos_iff.mpr hy)
  rw [relSparsity_def, div_lt_one hy_pos, Nat.cast_lt]

/-- Number of nonzero entries $\mathrm{nnz}(\mathbf{C})$ of a real matrix `C : Matrix m n ℝ`. -/
noncomputable def nnzMatrix [Fintype m] [Fintype n] (C : Matrix m n ℝ) : ℕ :=
  nnzVec (fun p : m × n ↦ C p.1 p.2)

lemma nnzMatrix_def [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    nnzMatrix C = nnzVec (fun p : m × n ↦ C p.1 p.2) := by rfl

@[simp, grind =]
lemma nnzMatrix_zero [Fintype m] [Fintype n] : nnzMatrix (0 : Matrix m n ℝ) = 0 := by
  rw [nnzMatrix_def]
  exact nnzVec_zero

@[simp, grind =]
lemma nnzMatrix_eq_zero_iff [Fintype m] [Fintype n] {C : Matrix m n ℝ} :
    nnzMatrix C = 0 ↔ C = 0 := by
  rw [nnzMatrix_def, nnzVec_eq_zero_iff, funext_iff, Prod.forall]
  simp only [Pi.zero_apply]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by simp [h]⟩

/-- The matrix nonzero count never exceeds `Fintype.card m * Fintype.card n`. -/
lemma nnzMatrix_le_card [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    nnzMatrix C ≤ Fintype.card m * Fintype.card n := by
  rw [nnzMatrix_def, ← Fintype.card_prod]
  exact nnzVec_le_card _

/-- Transposing a matrix preserves `nnzMatrix`. -/
@[simp, grind =]
theorem nnzMatrix_transpose [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    nnzMatrix Cᵀ = nnzMatrix C := by
  classical
  rw [nnzMatrix_def, nnzMatrix_def, nnzVec_eq_card_support, nnzVec_eq_card_support,
    Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- Rowwise decomposition of `nnzMatrix`: `nnzMatrix C = ∑ i : m, nnzVec (C i)`. -/
theorem nnzMatrix_eq_sum_rows [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    nnzMatrix C = ∑ i : m, nnzVec (C i) := by
  classical
  rw [nnzMatrix_def, nnzVec_eq_card_support, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nnzVec_eq_card_support, Finset.card_filter]

/-- Multiplicativity of `nnzMatrix` under Kronecker products:
`nnzMatrix (A ⊗ₖ B) = nnzMatrix A * nnzMatrix B`. -/
@[simp, grind =]
theorem nnzMatrix_kronecker {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [Fintype m₂] [Fintype n₂] (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    nnzMatrix (A ⊗ₖ B) = nnzMatrix A * nnzMatrix B := by
  classical
  rw [nnzMatrix_def, nnzMatrix_def, nnzMatrix_def, nnzVec_eq_card_support, nnzVec_eq_card_support,
    nnzVec_eq_card_support, ← Finset.card_product]
  refine Finset.card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.kroneckerMap_apply,
      ne_eq, mul_eq_zero, not_or] at hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp
  · rcases p₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases p₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    cases h
    rfl
  · rcases q with ⟨⟨i, j⟩, ⟨k, l⟩⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨((i, k), (j, l)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.kroneckerMap_apply,
      ne_eq, mul_eq_zero, not_or]
    exact hq

/-- Matrix sparsity density $\mathrm{nnz}(\mathbf{C}) / \mathrm{numel}(\mathbf{C})$. -/
noncomputable def matrixDensity [Fintype m] [Fintype n] (C : Matrix m n ℝ) : ℝ :=
  (nnzMatrix C : ℝ) / (Fintype.card m * Fintype.card n : ℝ)

lemma matrixDensity_def [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    matrixDensity C = (nnzMatrix C : ℝ) / (Fintype.card m * Fintype.card n : ℝ) := by rfl

/-- Non-negativity of `matrixDensity C`. -/
lemma matrixDensity_nonneg [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    0 ≤ matrixDensity C := by
  rw [matrixDensity_def]
  positivity

/-- The sparsity density `matrixDensity C` never exceeds `1`. -/
theorem matrixDensity_le_one [Fintype m] [Fintype n] (C : Matrix m n ℝ) :
    matrixDensity C ≤ 1 := by
  rw [matrixDensity_def]
  by_cases h0 : Fintype.card m * Fintype.card n = 0
  · have hc0 : (Fintype.card m * Fintype.card n : ℝ) = 0 := by exact_mod_cast h0
    rw [hc0, div_zero]
    exact zero_le_one
  · have hpos : (0 : ℝ) < (Fintype.card m * Fintype.card n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one hpos]
    exact_mod_cast nnzMatrix_le_card C

end Metrics

/-! ### 2. Generalized Tikhonov regularization and exact augmented NNLS reduction -/

section TikhonovNNLS

variable {m n ℓ K : Type*}

/-- Generalized Tikhonov variational objective in image space:
$\frac{1}{2}\|C y - b\|_2^2 + \mu \|L y\|_2^2$. -/
noncomputable def tikhonovImageObj [Fintype m] [Fintype n] [Fintype ℓ] (C : Matrix m n ℝ)
    (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) (μ : ℝ) (y : EuclideanSpace ℝ n) : ℝ :=
  NNLS.primalObj C b y + μ * ‖WithLp.toLp 2 (L *ᵥ y.ofLp)‖ ^ 2

lemma tikhonovImageObj_def [Fintype m] [Fintype n] [Fintype ℓ] (C : Matrix m n ℝ)
    (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) (μ : ℝ) (y : EuclideanSpace ℝ n) :
    tikhonovImageObj C L b μ y = NNLS.primalObj C b y + μ * ‖WithLp.toLp 2 (L *ᵥ y.ofLp)‖ ^ 2 := by
  rfl

@[simp, grind =]
lemma tikhonovImageObj_zero_mu [Fintype m] [Fintype n] [Fintype ℓ] (C : Matrix m n ℝ)
    (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    tikhonovImageObj C L b 0 y = NNLS.primalObj C b y := by
  simp [tikhonovImageObj_def]

/-- Non-negativity of `tikhonovImageObj C L b μ y` when `0 ≤ μ`. -/
lemma tikhonovImageObj_nonneg [Fintype m] [Fintype n] [Fintype ℓ] (C : Matrix m n ℝ)
    (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ)
    (y : EuclideanSpace ℝ n) : 0 ≤ tikhonovImageObj C L b μ y := by
  rw [tikhonovImageObj_def]
  exact add_nonneg (NNLS.primalObj_nonneg C b y) (mul_nonneg hμ (sq_nonneg _))

/-- Identification of `tikhonovImageObj` with `variationalObj` using the squared $\ell^2$
discrete gradient penalty `(tvRegularizer L 2 ·) ^ 2`. -/
theorem tikhonovImageObj_eq_variationalObj [Fintype m] [Fintype n] [Fintype ℓ]
    (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) (μ : ℝ)
    (y : EuclideanSpace ℝ n) :
    tikhonovImageObj C L b μ y =
      variationalObj C b (fun z ↦ tvRegularizer L 2 z ^ 2) μ y := by
  rw [tikhonovImageObj_def, variationalObj_def, tvRegularizer_def]

/-- Vertically stacked Tikhonov augmented operator $\begin{bmatrix} C \\ \sqrt{2\mu}\,L
\end{bmatrix}$. -/
noncomputable def tikhonovAugMatrix (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (μ : ℝ) :
    Matrix (m ⊕ ℓ) n ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ C i j) (fun i j ↦ Real.sqrt (2 * μ) * L i j))

lemma tikhonovAugMatrix_def (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (μ : ℝ) :
    tikhonovAugMatrix C L μ =
      Matrix.of (Sum.elim (fun i j ↦ C i j) (fun i j ↦ Real.sqrt (2 * μ) * L i j)) := by rfl

@[simp, grind =]
lemma tikhonovAugMatrix_apply_inl (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (μ : ℝ) (i : m)
    (j : n) : tikhonovAugMatrix C L μ (Sum.inl i) j = C i j := by rfl

@[simp, grind =]
lemma tikhonovAugMatrix_apply_inr (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (μ : ℝ) (k : ℓ)
    (j : n) : tikhonovAugMatrix C L μ (Sum.inr k) j = Real.sqrt (2 * μ) * L k j := by rfl

/-- Zero-padded augmented right-hand side $\begin{bmatrix} b \\ 0 \end{bmatrix}$ for generalized
Tikhonov NNLS reduction. -/
def tikhonovAugRhs (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ (m ⊕ ℓ) :=
  WithLp.toLp 2 (Sum.elim b.ofLp 0)

lemma tikhonovAugRhs_def (b : EuclideanSpace ℝ m) :
    (tikhonovAugRhs b : EuclideanSpace ℝ (m ⊕ ℓ)) = WithLp.toLp 2 (Sum.elim b.ofLp 0) := by rfl

@[simp, grind =]
lemma tikhonovAugRhs_apply_inl (b : EuclideanSpace ℝ m) (i : m) :
    ((tikhonovAugRhs b : EuclideanSpace ℝ (m ⊕ ℓ)).ofLp (Sum.inl i)) = b.ofLp i := by rfl

@[simp, grind =]
lemma tikhonovAugRhs_apply_inr (b : EuclideanSpace ℝ m) (k : ℓ) :
    ((tikhonovAugRhs b : EuclideanSpace ℝ (m ⊕ ℓ)).ofLp (Sum.inr k)) = 0 := by rfl

@[simp, grind =]
lemma tikhonovAugMatrix_mulVec_inl [Fintype n] (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (μ : ℝ)
    (y : n → ℝ) (i : m) : (tikhonovAugMatrix C L μ *ᵥ y) (Sum.inl i) = (C *ᵥ y) i := by
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
lemma tikhonovAugMatrix_mulVec_inr [Fintype n] (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (μ : ℝ)
    (y : n → ℝ) (k : ℓ) :
    (tikhonovAugMatrix C L μ *ᵥ y) (Sum.inr k) = Real.sqrt (2 * μ) * (L *ᵥ y) k := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **Exact NNLS reduction for generalized Tikhonov regularization**: for `0 ≤ μ`,
`NNLS.primalObj (tikhonovAugMatrix C L μ) (tikhonovAugRhs b) y = tikhonovImageObj C L b μ y`. -/
theorem primalObj_tikhonovAugMatrix [Fintype m] [Fintype n] [Fintype ℓ] (C : Matrix m n ℝ)
    (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ)
    (y : EuclideanSpace ℝ n) :
    NNLS.primalObj (tikhonovAugMatrix C L μ) (tikhonovAugRhs b) y =
      tikhonovImageObj C L b μ y := by
  rw [NNLS.primalObj_def, tikhonovImageObj_def, NNLS.primalObj_def]
  have hdiff : WithLp.toLp 2 (tikhonovAugMatrix C L μ *ᵥ y.ofLp) -
        (tikhonovAugRhs b : EuclideanSpace ℝ (m ⊕ ℓ)) =
      WithLp.toLp 2 (Sum.elim (fun i ↦ (C *ᵥ y.ofLp) i - b.ofLp i)
        (fun k ↦ Real.sqrt (2 * μ) * (L *ᵥ y.ofLp) k)) := by
    ext p
    rcases p with i | k <;> simp
  rw [hdiff, norm_sq_sum_type_toLp]
  have hC : ‖WithLp.toLp 2 (fun i ↦ (C *ᵥ y.ofLp) i - b.ofLp i)‖ ^ 2 =
      ‖WithLp.toLp 2 (C *ᵥ y.ofLp) - b‖ ^ 2 := by
    congr 1
  have hL : ‖WithLp.toLp 2 (fun k ↦ Real.sqrt (2 * μ) * (L *ᵥ y.ofLp) k)‖ ^ 2 =
      2 * μ * ‖WithLp.toLp 2 (L *ᵥ y.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * μ),
      ← Finset.mul_sum]
  rw [hC, hL]
  ring

/-- **Augmented NNLS reduction under dictionary synthesis**: for `0 ≤ μ`, evaluating
`NNLS.primalObj` on `tikhonovAugMatrix C L μ * G` and `tikhonovAugRhs b` equals evaluating
`tikhonovImageObj C L b μ` on `dictSynthesize G x`. -/
theorem primalObj_tikhonovAugMatrix_mul_dict [Fintype m] [Fintype n] [Fintype ℓ] [Fintype K]
    (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (G : Matrix n K ℝ) (b : EuclideanSpace ℝ m)
    {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ K) :
    NNLS.primalObj (tikhonovAugMatrix C L μ * G) (tikhonovAugRhs b) x =
      tikhonovImageObj C L b μ (dictSynthesize G x) := by
  rw [primalObj_mul_eq_dictSynthesize, primalObj_tikhonovAugMatrix C L b hμ]

/-- For `0 < μ`, the augmented Tikhonov matrix `tikhonovAugMatrix C L μ` has injective `mulVec`
if and only if `C` and `L` have trivial joint kernel `ker C ∩ ker L = {0}`. -/
theorem injective_mulVec_tikhonovAugMatrix_iff [Fintype n] (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    Function.Injective (tikhonovAugMatrix C L μ).mulVec ↔
      ∀ y : n → ℝ, C *ᵥ y = 0 → L *ᵥ y = 0 → y = 0 := by
  have hsqrt : Real.sqrt (2 * μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  change Function.Injective (tikhonovAugMatrix C L μ).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h y hyC hyL
    refine h y ?_
    ext p
    rcases p with i | k
    · simpa [tikhonovAugMatrix_mulVec_inl] using congrFun hyC i
    · have hk := congrFun hyL k
      simp [tikhonovAugMatrix_mulVec_inr, hk]
  · intro h y hy
    refine h y (funext fun i ↦ ?_) (funext fun k ↦ ?_)
    · simpa [tikhonovAugMatrix_mulVec_inl] using congrFun hy (Sum.inl i)
    · have hk : Real.sqrt (2 * μ) * (L *ᵥ y) k = 0 := by
        simpa [tikhonovAugMatrix_mulVec_inr] using congrFun hy (Sum.inr k)
      exact (mul_eq_zero.mp hk).resolve_left hsqrt

private lemma injective_toEuclideanLin_tikhonovAugMatrix [Fintype n] [DecidableEq n]
    (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hker : ∀ y : n → ℝ, C *ᵥ y = 0 → L *ᵥ y = 0 → y = 0) :
    Function.Injective (tikhonovAugMatrix C L μ).toEuclideanLin := by
  have hinj : Function.Injective (tikhonovAugMatrix C L μ).mulVec :=
    (injective_mulVec_tikhonovAugMatrix_iff C L hμ).mpr hker
  intro y₁ y₂ hy
  exact WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp hy))

/-- Strict convexity of `tikhonovImageObj C L b μ` on `Set.univ` whenever `0 < μ` and
`ker C ∩ ker L = {0}`. -/
theorem strictConvexOn_tikhonovImageObj_of_trivial_joint_kernel [Fintype m] [Fintype n]
    [Fintype ℓ] (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) {μ : ℝ}
    (hμ : 0 < μ) (hker : ∀ y : n → ℝ, C *ᵥ y = 0 → L *ᵥ y = 0 → y = 0) :
    StrictConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ n)) (tikhonovImageObj C L b μ) := by
  have heq : tikhonovImageObj C L b μ =
      NNLS.primalObj (tikhonovAugMatrix C L μ) (tikhonovAugRhs b) :=
    funext fun y ↦ (primalObj_tikhonovAugMatrix C L b hμ.le y).symm
  rw [heq]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨convex_univ, fun x _ y _ hxy _ _ _ _ _ ↦ absurd (Subsingleton.elim x y) hxy⟩
  · have hinj : Function.Injective (tikhonovAugMatrix C L μ).mulVec :=
      (injective_mulVec_tikhonovAugMatrix_iff C L hμ).mpr hker
    have hli : LinearIndependent ℝ (tikhonovAugMatrix C L μ).col :=
      Matrix.mulVec_injective_iff.mp hinj
    have hpos : 0 < NNLS.minSingularValSq (tikhonovAugMatrix C L μ) :=
      (NNLS.minSingularValSq_pos_iff_linearIndependent (tikhonovAugMatrix C L μ)).mpr hli
    exact (NNLS.strongConvexOn_primalObj_minSingularValSq (tikhonovAugMatrix C L μ)
      (tikhonovAugRhs b)).strictConvexOn hpos

/-- **Unique non-negative Tikhonov minimizer under trivial joint kernel**: whenever `0 < μ` and
`∀ y, C *ᵥ y = 0 → L *ᵥ y = 0 → y = 0`, `tikhonovImageObj C L b μ` admits a unique minimizer on
`ProperCone.nonnegOrthant n`. -/
theorem existsUnique_tikhonovImageObj_minimizer_of_trivial_joint_kernel [Fintype m] [Fintype n]
    [Fintype ℓ] (C : Matrix m n ℝ) (L : Matrix ℓ n ℝ) (b : EuclideanSpace ℝ m) {μ : ℝ}
    (hμ : 0 < μ) (hker : ∀ y : n → ℝ, C *ᵥ y = 0 → L *ᵥ y = 0 → y = 0) :
    ∃! y : EuclideanSpace ℝ n, y ∈ ProperCone.nonnegOrthant n ∧
      ∀ z ∈ ProperCone.nonnegOrthant n,
        tikhonovImageObj C L b μ y ≤ tikhonovImageObj C L b μ z := by
  let _ := Classical.decEq n
  have hinj : Function.Injective (tikhonovAugMatrix C L μ).toEuclideanLin :=
    injective_toEuclideanLin_tikhonovAugMatrix C L hμ hker
  have huniq := NNLS.existsUnique_isPrimalOptimal_of_injective hinj (tikhonovAugRhs b)
  refine huniq.imp fun y ↦ ?_
  simp only [NNLS.isPrimalOptimal_iff, primalObj_tikhonovAugMatrix C L b hμ.le]
  exact id

end TikhonovNNLS

/-! ### 3. Two-dimensional finite-difference smoothing operators -/

section FiniteDifferenceOperators

/-- A vector `r : α → ℝ` is a discrete finite-difference row if it contains a single `+1` entry,
a single `-1` entry at a distinct coordinate, and `0` everywhere else. -/
def IsFiniteDiffRow {α : Type*} (r : α → ℝ) : Prop :=
  ∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ r j₁ = 1 ∧ r j₂ = -1 ∧ ∀ j, j ≠ j₁ → j ≠ j₂ → r j = 0

lemma isFiniteDiffRow_def {α : Type*} (r : α → ℝ) :
    IsFiniteDiffRow r =
      (∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ r j₁ = 1 ∧ r j₂ = -1 ∧ ∀ j, j ≠ j₁ → j ≠ j₂ → r j = 0) := by rfl

@[simp, grind =]
lemma isFiniteDiffRow_iff {α : Type*} {r : α → ℝ} :
    IsFiniteDiffRow r ↔
      ∃ j₁ j₂ : α, j₁ ≠ j₂ ∧ r j₁ = 1 ∧ r j₂ = -1 ∧ ∀ j, j ≠ j₁ → j ≠ j₂ → r j = 0 := by rfl

private lemma isFiniteDiffRow_ite {α : Type*} [DecidableEq α] {j₁ j₂ : α} (hne : j₁ ≠ j₂) :
    IsFiniteDiffRow (fun p : α ↦ if p = j₁ then (1 : ℝ) else if p = j₂ then -1 else 0) :=
  ⟨j₁, j₂, hne, ite_eq_left rfl,
    by dsimp only; rw [ite_eq_right hne.symm, ite_eq_left rfl],
    fun p h1 h2 ↦ by dsimp only; rw [ite_eq_right h1, ite_eq_right h2]⟩

/-- Every finite-difference row annihilates constant vectors. -/
theorem IsFiniteDiffRow.dotProduct_const {α : Type*} [Fintype α] {r : α → ℝ}
    (hr : IsFiniteDiffRow r) (c : ℝ) : r ⬝ᵥ (fun _ ↦ c) = 0 := by
  rcases hr with ⟨j₁, j₂, hne, h1, h2, h0⟩
  rw [finiteDiffRow_dotProduct hne h1 h2 h0 (fun _ ↦ c), sub_self]

/-- Every finite-difference row has exactly two nonzero entries. -/
theorem IsFiniteDiffRow.nnzVec_eq_two {α : Type*} [Fintype α] {r : α → ℝ}
    (hr : IsFiniteDiffRow r) : nnzVec r = 2 := by
  classical
  rcases hr with ⟨j₁, j₂, hne, h1, h2, h0⟩
  rw [nnzVec_eq_card_support]
  have hfilt : (Finset.univ.filter fun j : α ↦ r j ≠ 0) = {j₁, j₂} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hnot
      push Not at hnot
      exact hj (h0 j hnot.1 hnot.2)
    · rintro (rfl | rfl)
      · rw [h1]; exact one_ne_zero
      · rw [h2]; norm_num
  rw [hfilt, Finset.card_pair hne]

/-- Every matrix whose rows satisfy `IsFiniteDiffRow` annihilates constant images. -/
theorem mulVec_const_eq_zero_of_isFiniteDiffRow {rowIdx α : Type*} [Fintype α]
    {L : Matrix rowIdx α ℝ} (hL : ∀ i, IsFiniteDiffRow (L i)) (c : ℝ) :
    L *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  exact (hL i).dotProduct_const c

/-- Every finite matrix whose rows satisfy `IsFiniteDiffRow` has `2 * Fintype.card rowIdx` nonzero
entries. -/
theorem nnzMatrix_eq_two_mul_card_of_isFiniteDiffRow {rowIdx α : Type*} [Fintype rowIdx]
    [Fintype α] {L : Matrix rowIdx α ℝ} (hL : ∀ i, IsFiniteDiffRow (L i)) :
    nnzMatrix L = 2 * Fintype.card rowIdx := by
  rw [nnzMatrix_eq_sum_rows]
  simp_rw [fun i ↦ (hL i).nnzVec_eq_two]
  simp [Finset.sum_const, mul_comm]

/-- Density `2 / Fintype.card α` of any finite-difference operator with at least one row. -/
theorem matrixDensity_eq_two_div_of_isFiniteDiffRow {rowIdx α : Type*} [Fintype rowIdx]
    [Fintype α] {L : Matrix rowIdx α ℝ} (hL : ∀ i, IsFiniteDiffRow (L i))
    (hrow : 0 < Fintype.card rowIdx) :
    matrixDensity L = 2 / (Fintype.card α : ℝ) := by
  rw [matrixDensity_def, nnzMatrix_eq_two_mul_card_of_isFiniteDiffRow hL]
  have hpos : (Fintype.card rowIdx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrow.ne'
  push_cast
  field_simp [hpos]

/-- **Pixel smoother**: 2D finite-difference operator computing horizontal and vertical differences
between all adjacent pixels on an `(M + 1) × (N + 1)` grid. -/
def pixelSmoother (M N : ℕ) :
    Matrix ((Fin (M + 1) × Fin N) ⊕ (Fin M × Fin (N + 1))) (Fin (M + 1) × Fin (N + 1)) ℝ :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl (i, j) => if p = (i, j.succ) then 1 else if p = (i, j.castSucc) then -1 else 0
    | Sum.inr (i, j) => if p = (i.succ, j) then 1 else if p = (i.castSucc, j) then -1 else 0

lemma pixelSmoother_def (M N : ℕ) :
    pixelSmoother M N = Matrix.of fun r p ↦ match r with
      | Sum.inl (i, j) => if p = (i, j.succ) then 1 else if p = (i, j.castSucc) then -1 else 0
      | Sum.inr (i, j) => if p = (i.succ, j) then 1 else if p = (i.castSucc, j) then -1 else 0 := by
  rfl

@[simp, grind =]
lemma pixelSmoother_apply_inl (M N : ℕ) (i : Fin (M + 1)) (j : Fin N)
    (p : Fin (M + 1) × Fin (N + 1)) :
    pixelSmoother M N (Sum.inl (i, j)) p =
      if p = (i, j.succ) then 1 else if p = (i, j.castSucc) then -1 else 0 := by rfl

@[simp, grind =]
lemma pixelSmoother_apply_inr (M N : ℕ) (i : Fin M) (j : Fin (N + 1))
    (p : Fin (M + 1) × Fin (N + 1)) :
    pixelSmoother M N (Sum.inr (i, j)) p =
      if p = (i.succ, j) then 1 else if p = (i.castSucc, j) then -1 else 0 := by rfl

/-- Exact row count `(M + 1) * N + M * (N + 1)` of `pixelSmoother M N`. -/
theorem pixelSmoother_row_card (M N : ℕ) :
    Fintype.card ((Fin (M + 1) × Fin N) ⊕ (Fin M × Fin (N + 1))) =
      (M + 1) * N + M * (N + 1) := by
  simp

/-- Exact column count `(M + 1) * (N + 1)` of `pixelSmoother M N`. -/
theorem pixelSmoother_col_card (M N : ℕ) :
    Fintype.card (Fin (M + 1) × Fin (N + 1)) = (M + 1) * (N + 1) := by
  simp

/-- Horizontal difference evaluation of `pixelSmoother M N`. -/
@[simp, grind =]
theorem pixelSmoother_mulVec_inl (M N : ℕ) (y : Fin (M + 1) × Fin (N + 1) → ℝ)
    (i : Fin (M + 1)) (j : Fin N) :
    (pixelSmoother M N *ᵥ y) (Sum.inl (i, j)) = y (i, j.succ) - y (i, j.castSucc) := by
  have hne : (i, j.succ) ≠ (i, j.castSucc) := fun h ↦
    j.castSucc_lt_succ.ne' (congrArg Prod.snd h)
  exact dotProduct_ite_diff hne y

/-- Vertical difference evaluation of `pixelSmoother M N`. -/
@[simp, grind =]
theorem pixelSmoother_mulVec_inr (M N : ℕ) (y : Fin (M + 1) × Fin (N + 1) → ℝ)
    (i : Fin M) (j : Fin (N + 1)) :
    (pixelSmoother M N *ᵥ y) (Sum.inr (i, j)) = y (i.succ, j) - y (i.castSucc, j) := by
  have hne : (i.succ, j) ≠ (i.castSucc, j) := fun h ↦
    i.castSucc_lt_succ.ne' (congrArg Prod.fst h)
  exact dotProduct_ite_diff hne y

/-- Every row of `pixelSmoother M N` is a finite-difference row. -/
theorem isFiniteDiffRow_pixelSmoother (M N : ℕ)
    (r : (Fin (M + 1) × Fin N) ⊕ (Fin M × Fin (N + 1))) :
    IsFiniteDiffRow (pixelSmoother M N r) := by
  rcases r with ⟨i, j⟩ | ⟨i, j⟩
  · exact isFiniteDiffRow_ite fun h ↦ j.castSucc_lt_succ.ne' (congrArg Prod.snd h)
  · exact isFiniteDiffRow_ite fun h ↦ i.castSucc_lt_succ.ne' (congrArg Prod.fst h)

/-- Exact nonzero entry count of `pixelSmoother M N`. -/
theorem nnzMatrix_pixelSmoother (M N : ℕ) :
    nnzMatrix (pixelSmoother M N) = 2 * ((M + 1) * N + M * (N + 1)) := by
  rw [nnzMatrix_eq_two_mul_card_of_isFiniteDiffRow (isFiniteDiffRow_pixelSmoother M N),
    pixelSmoother_row_card]

/-- **Exact kernel characterization of `pixelSmoother`**: a 2D image lies in
`ker (pixelSmoother M N)` if and only if it is globally constant. -/
theorem pixelSmoother_mulVec_eq_zero_iff (M N : ℕ) (y : Fin (M + 1) × Fin (N + 1) → ℝ) :
    pixelSmoother M N *ᵥ y = 0 ↔ ∃ c : ℝ, ∀ p, y p = c := by
  constructor
  · intro hy
    refine ⟨y (0, 0), fun ⟨i, j⟩ ↦ ?_⟩
    exact grid_eq_zero_zero_of_diff_zero (fun a b ↦ y (a, b))
      (fun a b ↦ by simpa [pixelSmoother_mulVec_inl] using congrFun hy (Sum.inl (a, b)))
      (fun a b ↦ by simpa [pixelSmoother_mulVec_inr] using congrFun hy (Sum.inr (a, b)))
      i j
  · rintro ⟨c, hc⟩
    have hy : y = fun _ ↦ c := funext hc
    rw [hy]
    exact mulVec_const_eq_zero_of_isFiniteDiffRow (isFiniteDiffRow_pixelSmoother M N) c

/-- **Patch border smoother**: 2D finite-difference operator computing differences between all
adjacent pixels straddling horizontal and vertical patch boundaries on an
`((mp + 1)(p + 1)) × ((nq + 1)(q + 1))` block-partitioned image. -/
def patchBorderSmoother (mp p nq q : ℕ) :
    Matrix (((Fin (mp + 1) × Fin (p + 1)) × Fin nq) ⊕
        (Fin mp × (Fin (nq + 1) × Fin (q + 1))))
      ((Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) ℝ :=
  Matrix.of fun r idx ↦ match r with
    | Sum.inl ((b₁, u₁), b₂) =>
      if idx = ((b₁, u₁), (b₂.succ, 0)) then 1
      else if idx = ((b₁, u₁), (b₂.castSucc, Fin.last q)) then -1 else 0
    | Sum.inr (b₁, (b₂, u₂)) =>
      if idx = ((b₁.succ, 0), (b₂, u₂)) then 1
      else if idx = ((b₁.castSucc, Fin.last p), (b₂, u₂)) then -1 else 0

lemma patchBorderSmoother_def (mp p nq q : ℕ) :
    patchBorderSmoother mp p nq q =
      Matrix.of fun r idx ↦ match r with
        | Sum.inl ((b₁, u₁), b₂) =>
          if idx = ((b₁, u₁), (b₂.succ, 0)) then 1
          else if idx = ((b₁, u₁), (b₂.castSucc, Fin.last q)) then -1 else 0
        | Sum.inr (b₁, (b₂, u₂)) =>
          if idx = ((b₁.succ, 0), (b₂, u₂)) then 1
          else if idx = ((b₁.castSucc, Fin.last p), (b₂, u₂)) then -1 else 0 := by rfl

@[simp, grind =]
lemma patchBorderSmoother_apply_inl (mp p nq q : ℕ) (b₁ : Fin (mp + 1)) (u₁ : Fin (p + 1))
    (b₂ : Fin nq) (idx : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) :
    patchBorderSmoother mp p nq q (Sum.inl ((b₁, u₁), b₂)) idx =
      if idx = ((b₁, u₁), (b₂.succ, 0)) then 1
      else if idx = ((b₁, u₁), (b₂.castSucc, Fin.last q)) then -1 else 0 := by rfl

@[simp, grind =]
lemma patchBorderSmoother_apply_inr (mp p nq q : ℕ) (b₁ : Fin mp) (b₂ : Fin (nq + 1))
    (u₂ : Fin (q + 1)) (idx : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) :
    patchBorderSmoother mp p nq q (Sum.inr (b₁, (b₂, u₂))) idx =
      if idx = ((b₁.succ, 0), (b₂, u₂)) then 1
      else if idx = ((b₁.castSucc, Fin.last p), (b₂, u₂)) then -1 else 0 := by rfl

/-- Exact row count `(p + 1) * ((mp + 1) * nq) + (q + 1) * ((nq + 1) * mp)` of
`patchBorderSmoother mp p nq q`. -/
theorem patchBorderSmoother_row_card (mp p nq q : ℕ) :
    Fintype.card (((Fin (mp + 1) × Fin (p + 1)) × Fin nq) ⊕
        (Fin mp × (Fin (nq + 1) × Fin (q + 1)))) =
      (p + 1) * ((mp + 1) * nq) + (q + 1) * ((nq + 1) * mp) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact column count `((mp + 1) * (p + 1)) * ((nq + 1) * (q + 1))` of
`patchBorderSmoother mp p nq q`. -/
theorem patchBorderSmoother_col_card (mp p nq q : ℕ) :
    Fintype.card ((Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) =
      ((mp + 1) * (p + 1)) * ((nq + 1) * (q + 1)) := by
  simp

/-- Horizontal patch-border difference evaluation of `patchBorderSmoother mp p nq q`. -/
@[simp, grind =]
theorem patchBorderSmoother_mulVec_inl (mp p nq q : ℕ)
    (y : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1)) → ℝ)
    (b₁ : Fin (mp + 1)) (u₁ : Fin (p + 1)) (b₂ : Fin nq) :
    (patchBorderSmoother mp p nq q *ᵥ y) (Sum.inl ((b₁, u₁), b₂)) =
      y ((b₁, u₁), (b₂.succ, 0)) - y ((b₁, u₁), (b₂.castSucc, Fin.last q)) := by
  have hne : ((b₁, u₁), (b₂.succ, (0 : Fin (q + 1)))) ≠
      ((b₁, u₁), (b₂.castSucc, Fin.last q)) := fun h ↦
    b₂.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.2.1) h)
  exact dotProduct_ite_diff hne y

/-- Vertical patch-border difference evaluation of `patchBorderSmoother mp p nq q`. -/
@[simp, grind =]
theorem patchBorderSmoother_mulVec_inr (mp p nq q : ℕ)
    (y : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1)) → ℝ)
    (b₁ : Fin mp) (b₂ : Fin (nq + 1)) (u₂ : Fin (q + 1)) :
    (patchBorderSmoother mp p nq q *ᵥ y) (Sum.inr (b₁, (b₂, u₂))) =
      y ((b₁.succ, 0), (b₂, u₂)) - y ((b₁.castSucc, Fin.last p), (b₂, u₂)) := by
  have hne : ((b₁.succ, (0 : Fin (p + 1))), (b₂, u₂)) ≠
      ((b₁.castSucc, Fin.last p), (b₂, u₂)) := fun h ↦
    b₁.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.1.1) h)
  exact dotProduct_ite_diff hne y

/-- Every row of `patchBorderSmoother mp p nq q` is a finite-difference row. -/
theorem isFiniteDiffRow_patchBorderSmoother (mp p nq q : ℕ)
    (r : ((Fin (mp + 1) × Fin (p + 1)) × Fin nq) ⊕
      (Fin mp × (Fin (nq + 1) × Fin (q + 1)))) :
    IsFiniteDiffRow (patchBorderSmoother mp p nq q r) := by
  rcases r with ⟨⟨b₁, u₁⟩, b₂⟩ | ⟨b₁, ⟨b₂, u₂⟩⟩
  · exact isFiniteDiffRow_ite (α := (Fin (mp + 1) × Fin (p + 1)) ×
        (Fin (nq + 1) × Fin (q + 1))) fun h ↦
      b₂.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.2.1) h)
  · exact isFiniteDiffRow_ite (α := (Fin (mp + 1) × Fin (p + 1)) ×
        (Fin (nq + 1) × Fin (q + 1))) fun h ↦
      b₁.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.1.1) h)

/-- Exact nonzero entry count of `patchBorderSmoother mp p nq q`. -/
theorem nnzMatrix_patchBorderSmoother (mp p nq q : ℕ) :
    nnzMatrix (patchBorderSmoother mp p nq q) =
      2 * ((p + 1) * ((mp + 1) * nq) + (q + 1) * ((nq + 1) * mp)) := by
  rw [nnzMatrix_eq_two_mul_card_of_isFiniteDiffRow (isFiniteDiffRow_patchBorderSmoother mp p nq q),
    patchBorderSmoother_row_card]

/-- Constant images lie in the kernel of `patchBorderSmoother mp p nq q`. -/
theorem patchBorderSmoother_mulVec_const_eq_zero (mp p nq q : ℕ) (c : ℝ) :
    patchBorderSmoother mp p nq q *ᵥ (fun _ ↦ c) = 0 :=
  mulVec_const_eq_zero_of_isFiniteDiffRow (isFiniteDiffRow_patchBorderSmoother mp p nq q) c

/-- Non-trivial boundary sensitivity across local index `u₁ = 1` on a `2 × 4` image of two `2 × 2`
patches (`mp = 0, p = 1, nq = 1, q = 1`). -/
theorem patchBorderSmoother_two_patch_seam_witness :
    let L := patchBorderSmoother 0 1 1 1
    let y : (Fin 1 × Fin 2) × (Fin 2 × Fin 2) → ℝ :=
      fun idx ↦ if idx = ((0, 1), (1, 0)) then 1 else 0
    Fintype.card (((Fin 1 × Fin 2) × Fin 1) ⊕ (Fin 0 × (Fin 2 × Fin 2))) = 2 ∧
      (L *ᵥ y) (Sum.inl ((0, 1), 0)) = 1 := by
  refine ⟨patchBorderSmoother_row_card 0 1 1 1, ?_⟩
  simp [patchBorderSmoother_mulVec_inl]

/-- **Patch smoother**: 2D finite-difference operator computing differences between corresponding
local pixels `(u₁, u₂)` of horizontally and vertically adjacent patches. -/
def patchSmoother (mp p nq q : ℕ) :
    Matrix ((Fin (p + 1) × Fin (q + 1)) × ((Fin (mp + 1) × Fin nq) ⊕ (Fin mp × Fin (nq + 1))))
      ((Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) ℝ :=
  Matrix.of fun r idx ↦ match r with
    | ((u₁, u₂), Sum.inl (b₁, b₂)) =>
      if idx = ((b₁, u₁), (b₂.succ, u₂)) then 1
      else if idx = ((b₁, u₁), (b₂.castSucc, u₂)) then -1 else 0
    | ((u₁, u₂), Sum.inr (b₁, b₂)) =>
      if idx = ((b₁.succ, u₁), (b₂, u₂)) then 1
      else if idx = ((b₁.castSucc, u₁), (b₂, u₂)) then -1 else 0

lemma patchSmoother_def (mp p nq q : ℕ) :
    patchSmoother mp p nq q =
      Matrix.of fun r idx ↦ match r with
        | ((u₁, u₂), Sum.inl (b₁, b₂)) =>
          if idx = ((b₁, u₁), (b₂.succ, u₂)) then 1
          else if idx = ((b₁, u₁), (b₂.castSucc, u₂)) then -1 else 0
        | ((u₁, u₂), Sum.inr (b₁, b₂)) =>
          if idx = ((b₁.succ, u₁), (b₂, u₂)) then 1
          else if idx = ((b₁.castSucc, u₁), (b₂, u₂)) then -1 else 0 := by rfl

@[simp, grind =]
lemma patchSmoother_apply_inl (mp p nq q : ℕ) (u₁ : Fin (p + 1)) (u₂ : Fin (q + 1))
    (b₁ : Fin (mp + 1)) (b₂ : Fin nq)
    (idx : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) :
    patchSmoother mp p nq q ((u₁, u₂), Sum.inl (b₁, b₂)) idx =
      if idx = ((b₁, u₁), (b₂.succ, u₂)) then 1
      else if idx = ((b₁, u₁), (b₂.castSucc, u₂)) then -1 else 0 := by rfl

@[simp, grind =]
lemma patchSmoother_apply_inr (mp p nq q : ℕ) (u₁ : Fin (p + 1)) (u₂ : Fin (q + 1))
    (b₁ : Fin mp) (b₂ : Fin (nq + 1))
    (idx : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) :
    patchSmoother mp p nq q ((u₁, u₂), Sum.inr (b₁, b₂)) idx =
      if idx = ((b₁.succ, u₁), (b₂, u₂)) then 1
      else if idx = ((b₁.castSucc, u₁), (b₂, u₂)) then -1 else 0 := by rfl

/-- Exact row count `((p + 1) * (q + 1)) * ((mp + 1) * nq + (nq + 1) * mp)` of
`patchSmoother mp p nq q`. -/
theorem patchSmoother_row_card (mp p nq q : ℕ) :
    Fintype.card ((Fin (p + 1) × Fin (q + 1)) ×
        ((Fin (mp + 1) × Fin nq) ⊕ (Fin mp × Fin (nq + 1)))) =
      ((p + 1) * (q + 1)) * ((mp + 1) * nq + (nq + 1) * mp) := by
  simp [mul_comm]

/-- Exact column count `((mp + 1) * (p + 1)) * ((nq + 1) * (q + 1))` of
`patchSmoother mp p nq q`. -/
theorem patchSmoother_col_card (mp p nq q : ℕ) :
    Fintype.card ((Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1))) =
      ((mp + 1) * (p + 1)) * ((nq + 1) * (q + 1)) := by
  simp

/-- Horizontal adjacent-patch difference evaluation of `patchSmoother mp p nq q`. -/
@[simp, grind =]
theorem patchSmoother_mulVec_inl (mp p nq q : ℕ)
    (y : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1)) → ℝ)
    (u₁ : Fin (p + 1)) (u₂ : Fin (q + 1)) (b₁ : Fin (mp + 1)) (b₂ : Fin nq) :
    (patchSmoother mp p nq q *ᵥ y) ((u₁, u₂), Sum.inl (b₁, b₂)) =
      y ((b₁, u₁), (b₂.succ, u₂)) - y ((b₁, u₁), (b₂.castSucc, u₂)) := by
  have hne : ((b₁, u₁), (b₂.succ, u₂)) ≠ ((b₁, u₁), (b₂.castSucc, u₂)) := fun h ↦
    b₂.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.2.1) h)
  exact dotProduct_ite_diff hne y

/-- Vertical adjacent-patch difference evaluation of `patchSmoother mp p nq q`. -/
@[simp, grind =]
theorem patchSmoother_mulVec_inr (mp p nq q : ℕ)
    (y : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1)) → ℝ)
    (u₁ : Fin (p + 1)) (u₂ : Fin (q + 1)) (b₁ : Fin mp) (b₂ : Fin (nq + 1)) :
    (patchSmoother mp p nq q *ᵥ y) ((u₁, u₂), Sum.inr (b₁, b₂)) =
      y ((b₁.succ, u₁), (b₂, u₂)) - y ((b₁.castSucc, u₁), (b₂, u₂)) := by
  have hne : ((b₁.succ, u₁), (b₂, u₂)) ≠ ((b₁.castSucc, u₁), (b₂, u₂)) := fun h ↦
    b₁.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.1.1) h)
  exact dotProduct_ite_diff hne y

/-- Every row of `patchSmoother mp p nq q` is a finite-difference row. -/
theorem isFiniteDiffRow_patchSmoother (mp p nq q : ℕ)
    (r : (Fin (p + 1) × Fin (q + 1)) ×
      ((Fin (mp + 1) × Fin nq) ⊕ (Fin mp × Fin (nq + 1)))) :
    IsFiniteDiffRow (patchSmoother mp p nq q r) := by
  rcases r with ⟨⟨u₁, u₂⟩, ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩⟩
  · exact isFiniteDiffRow_ite (α := (Fin (mp + 1) × Fin (p + 1)) ×
        (Fin (nq + 1) × Fin (q + 1))) fun h ↦
      b₂.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.2.1) h)
  · exact isFiniteDiffRow_ite (α := (Fin (mp + 1) × Fin (p + 1)) ×
        (Fin (nq + 1) × Fin (q + 1))) fun h ↦
      b₁.castSucc_lt_succ.ne' (congrArg (fun x ↦ x.1.1) h)

/-- Exact nonzero entry count of `patchSmoother mp p nq q`. -/
theorem nnzMatrix_patchSmoother (mp p nq q : ℕ) :
    nnzMatrix (patchSmoother mp p nq q) =
      2 * (((p + 1) * (q + 1)) * ((mp + 1) * nq + (nq + 1) * mp)) := by
  rw [nnzMatrix_eq_two_mul_card_of_isFiniteDiffRow (isFiniteDiffRow_patchSmoother mp p nq q),
    patchSmoother_row_card]

/-- **Exact kernel characterization of `patchSmoother`**: an image lies in `ker (patchSmoother)`
if and only if every patch equals a common template patch `P₀`. -/
theorem patchSmoother_mulVec_eq_zero_iff (mp p nq q : ℕ)
    (y : (Fin (mp + 1) × Fin (p + 1)) × (Fin (nq + 1) × Fin (q + 1)) → ℝ) :
    patchSmoother mp p nq q *ᵥ y = 0 ↔
      ∃ P₀ : Fin (p + 1) → Fin (q + 1) → ℝ,
        ∀ b₁ u₁ b₂ u₂, y ((b₁, u₁), (b₂, u₂)) = P₀ u₁ u₂ := by
  constructor
  · intro hy
    refine ⟨fun u₁ u₂ ↦ y ((0, u₁), (0, u₂)), fun b₁ u₁ b₂ u₂ ↦ ?_⟩
    exact grid_eq_zero_zero_of_diff_zero (fun a b ↦ y ((a, u₁), (b, u₂)))
      (fun a b ↦ by
        simpa [patchSmoother_mulVec_inl] using congrFun hy ((u₁, u₂), Sum.inl (a, b)))
      (fun a b ↦ by
        simpa [patchSmoother_mulVec_inr] using congrFun hy ((u₁, u₂), Sum.inr (a, b)))
      b₁ b₂
  · rintro ⟨P₀, hP₀⟩
    ext ⟨⟨u₁, u₂⟩, r⟩
    rcases r with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
    · simp [patchSmoother_mulVec_inl, hP₀]
    · simp [patchSmoother_mulVec_inr, hP₀]

/-- Constant images lie in the kernel of `patchSmoother mp p nq q`. -/
theorem patchSmoother_mulVec_const_eq_zero (mp p nq q : ℕ) (c : ℝ) :
    patchSmoother mp p nq q *ᵥ (fun _ ↦ c) = 0 :=
  mulVec_const_eq_zero_of_isFiniteDiffRow (isFiniteDiffRow_patchSmoother mp p nq q) c

end FiniteDifferenceOperators

/-! ### 4. Forward imaging operators: Gaussian blur, missing pixels, and superresolution -/

section ForwardOperators

/-- 1D banded Gaussian Toeplitz blurring operator of size `N × N`, bandwidth `bw`, and decay
parameter `σ`, matching `toeplitz(exp(-(0:b-1)/(2*sigma*sigma)), zeros(1, n-b))`. -/
noncomputable def bandedToeplitz1D (N bw : ℕ) (σ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if Nat.dist i.1 j.1 < bw then Real.exp (-(Nat.dist i.1 j.1 : ℝ) / (2 * σ ^ 2)) else 0

lemma bandedToeplitz1D_def (N bw : ℕ) (σ : ℝ) :
    bandedToeplitz1D N bw σ = Matrix.of fun i j ↦
      if Nat.dist i.1 j.1 < bw then Real.exp (-(Nat.dist i.1 j.1 : ℝ) / (2 * σ ^ 2)) else 0 := by
  rfl

@[simp, grind =]
lemma bandedToeplitz1D_apply (N bw : ℕ) (σ : ℝ) (i j : Fin N) :
    bandedToeplitz1D N bw σ i j =
      if Nat.dist i.1 j.1 < bw then Real.exp (-(Nat.dist i.1 j.1 : ℝ) / (2 * σ ^ 2)) else 0 := by
  rfl

/-- Entrywise non-negativity of `bandedToeplitz1D`. -/
lemma bandedToeplitz1D_nonneg (N bw : ℕ) (σ : ℝ) (i j : Fin N) :
    0 ≤ bandedToeplitz1D N bw σ i j := by
  rw [bandedToeplitz1D_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Every entry of `bandedToeplitz1D` is at most `1`. -/
lemma bandedToeplitz1D_le_one (N bw : ℕ) (σ : ℝ) (i j : Fin N) :
    bandedToeplitz1D N bw σ i j ≤ 1 := by
  rw [bandedToeplitz1D_apply]
  split_ifs
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)
  · exact zero_le_one

/-- Diagonal entries of `bandedToeplitz1D` equal `1` whenever `0 < bw`. -/
theorem bandedToeplitz1D_diag (N bw : ℕ) (hbw : 0 < bw) (σ : ℝ) (i : Fin N) :
    bandedToeplitz1D N bw σ i i = 1 := by
  simp [bandedToeplitz1D_apply, hbw]

/-- `bandedToeplitz1D` is a real symmetric matrix. -/
theorem isSymm_bandedToeplitz1D (N bw : ℕ) (σ : ℝ) : (bandedToeplitz1D N bw σ).IsSymm := by
  ext i j
  simp [bandedToeplitz1D_apply, Nat.dist_comm]

/-- Toeplitz dependence on index separation `|(i : ℤ) - (j : ℤ)|`. -/
theorem bandedToeplitz1D_eq_of_abs_sub_eq (N bw : ℕ) (σ : ℝ) {i₁ j₁ i₂ j₂ : Fin N}
    (h : |(i₁.1 : ℤ) - (j₁.1 : ℤ)| = |(i₂.1 : ℤ) - (j₂.1 : ℤ)|) :
    bandedToeplitz1D N bw σ i₁ j₁ = bandedToeplitz1D N bw σ i₂ j₂ := by
  have hdist : Nat.dist i₁.1 j₁.1 = Nat.dist i₂.1 j₂.1 := by
    rcases le_total i₁.1 j₁.1 with h₁ | h₁ <;> rcases le_total i₂.1 j₂.1 with h₂ | h₂
    · rw [Nat.dist_eq_sub_of_le h₁, Nat.dist_eq_sub_of_le h₂]
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)] at h
      omega
    · rw [Nat.dist_eq_sub_of_le h₁, Nat.dist_eq_sub_of_le_right h₂]
      rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)] at h
      omega
    · rw [Nat.dist_eq_sub_of_le_right h₁, Nat.dist_eq_sub_of_le h₂]
      rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)] at h
      omega
    · rw [Nat.dist_eq_sub_of_le_right h₁, Nat.dist_eq_sub_of_le_right h₂]
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at h
      omega
  rw [bandedToeplitz1D_apply, bandedToeplitz1D_apply, hdist]

/-- Toeplitz shift-invariance along diagonals of `bandedToeplitz1D`. -/
theorem bandedToeplitz1D_shift (N bw : ℕ) (σ : ℝ) {i j k : ℕ} (hi : i < N) (hj : j < N)
    (hik : i + k < N) (hjk : j + k < N) :
    bandedToeplitz1D N bw σ ⟨i + k, hik⟩ ⟨j + k, hjk⟩ =
      bandedToeplitz1D N bw σ ⟨i, hi⟩ ⟨j, hj⟩ := by
  refine bandedToeplitz1D_eq_of_abs_sub_eq N bw σ ?_
  simp only
  push_cast
  ring_nf

/-- Sharp bandwidth sparsity bound for `bandedToeplitz1D`: `nnzMatrix ≤ N * (2 * bw - 1)`. -/
theorem nnzMatrix_bandedToeplitz1D_le (N bw : ℕ) (σ : ℝ) :
    nnzMatrix (bandedToeplitz1D N bw σ) ≤ N * (2 * bw - 1) := by
  classical
  rw [nnzMatrix_eq_sum_rows]
  have hrow : ∀ i : Fin N, nnzVec (bandedToeplitz1D N bw σ i) ≤ 2 * bw - 1 := fun i ↦ by
    rw [nnzVec_eq_card_support]
    rcases Nat.eq_zero_or_pos bw with rfl | hbw
    · simp [bandedToeplitz1D_apply]
    · have hbd : ∀ j : Fin N, Nat.dist i.1 j.1 < bw →
          j.1 + (bw - 1) - i.1 < 2 * bw - 1 := fun j hj ↦ by
        have h1 : j.1 ≤ i.1 + Nat.dist i.1 j.1 := Nat.dist_tri_right i.1 j.1
        have h2 : i.1 ≤ j.1 + Nat.dist i.1 j.1 := Nat.dist_tri_right' i.1 j.1
        omega
      let f : Fin N → Fin (2 * bw - 1) := fun j ↦
        if h : Nat.dist i.1 j.1 < bw then ⟨j.1 + (bw - 1) - i.1, hbd j h⟩ else ⟨0, by omega⟩
      calc (Finset.univ.filter fun j : Fin N ↦ bandedToeplitz1D N bw σ i j ≠ 0).card
          ≤ (Finset.univ.filter fun j : Fin N ↦ Nat.dist i.1 j.1 < bw).card := by
            refine Finset.card_le_card fun j hj ↦ ?_
            rw [Finset.mem_filter] at hj ⊢
            refine ⟨hj.1, ?_⟩
            by_contra hnot
            exact hj.2 (by simp [bandedToeplitz1D_apply, hnot])
        _ ≤ Fintype.card (Fin (2 * bw - 1)) := by
            refine Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) ?_
            intro j₁ hj₁ j₂ hj₂ heq
            have hd₁ : Nat.dist i.1 j₁.1 < bw := (Finset.mem_filter.mp hj₁).2
            have hd₂ : Nat.dist i.1 j₂.1 < bw := (Finset.mem_filter.mp hj₂).2
            have h1 : i.1 ≤ j₁.1 + (bw - 1) := by
              have := Nat.dist_tri_right' i.1 j₁.1; omega
            have h2 : i.1 ≤ j₂.1 + (bw - 1) := by
              have := Nat.dist_tri_right' i.1 j₂.1; omega
            have hval := congrArg Fin.val heq
            dsimp only [f] at hval
            rw [dite_eq_left hd₁, dite_eq_left hd₂] at hval
            dsimp only at hval
            ext
            omega
        _ = 2 * bw - 1 := Fintype.card_fin _
  calc ∑ i : Fin N, nnzVec (bandedToeplitz1D N bw σ i)
      ≤ ∑ _i : Fin N, (2 * bw - 1) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = N * (2 * bw - 1) := by simp

/-- Coarse bandwidth sparsity bound `nnzMatrix (bandedToeplitz1D N bw σ) ≤ 2 * bw * N`. -/
theorem nnzMatrix_bandedToeplitz1D_le_two_mul (N bw : ℕ) (σ : ℝ) :
    nnzMatrix (bandedToeplitz1D N bw σ) ≤ 2 * bw * N := by
  calc nnzMatrix (bandedToeplitz1D N bw σ)
      ≤ N * (2 * bw - 1) := nnzMatrix_bandedToeplitz1D_le N bw σ
    _ ≤ N * (2 * bw) := Nat.mul_le_mul_left N (Nat.sub_le _ _)
    _ = 2 * bw * N := mul_comm _ _

/-- 2D separable Gaussian blurring operator `C = C₁ ⊗ₖ C₁` on an `N × N` image. -/
noncomputable def gaussianBlur2D (N bw : ℕ) (σ : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  bandedToeplitz1D N bw σ ⊗ₖ bandedToeplitz1D N bw σ

lemma gaussianBlur2D_def (N bw : ℕ) (σ : ℝ) :
    gaussianBlur2D N bw σ = bandedToeplitz1D N bw σ ⊗ₖ bandedToeplitz1D N bw σ := by rfl

@[simp, grind =]
lemma gaussianBlur2D_apply (N bw : ℕ) (σ : ℝ) (p q : Fin N × Fin N) :
    gaussianBlur2D N bw σ p q =
      bandedToeplitz1D N bw σ p.1 q.1 * bandedToeplitz1D N bw σ p.2 q.2 := by rfl

/-- Entrywise non-negativity of `gaussianBlur2D`. -/
lemma gaussianBlur2D_nonneg (N bw : ℕ) (σ : ℝ) (p q : Fin N × Fin N) :
    0 ≤ gaussianBlur2D N bw σ p q :=
  mul_nonneg (bandedToeplitz1D_nonneg N bw σ p.1 q.1) (bandedToeplitz1D_nonneg N bw σ p.2 q.2)

/-- Every entry of `gaussianBlur2D` is at most `1`. -/
lemma gaussianBlur2D_le_one (N bw : ℕ) (σ : ℝ) (p q : Fin N × Fin N) :
    gaussianBlur2D N bw σ p q ≤ 1 := by
  rw [gaussianBlur2D_apply]
  calc bandedToeplitz1D N bw σ p.1 q.1 * bandedToeplitz1D N bw σ p.2 q.2
      ≤ 1 * bandedToeplitz1D N bw σ p.2 q.2 :=
        mul_le_mul_of_nonneg_right (bandedToeplitz1D_le_one N bw σ p.1 q.1)
          (bandedToeplitz1D_nonneg N bw σ p.2 q.2)
    _ = bandedToeplitz1D N bw σ p.2 q.2 := one_mul _
    _ ≤ 1 := bandedToeplitz1D_le_one N bw σ p.2 q.2

/-- Diagonal entries of `gaussianBlur2D` equal `1` whenever `0 < bw`. -/
theorem gaussianBlur2D_diag (N bw : ℕ) (hbw : 0 < bw) (σ : ℝ) (p : Fin N × Fin N) :
    gaussianBlur2D N bw σ p p = 1 := by
  rw [gaussianBlur2D_apply, bandedToeplitz1D_diag N bw hbw, bandedToeplitz1D_diag N bw hbw,
    one_mul]

/-- `gaussianBlur2D` is symmetric. -/
theorem isSymm_gaussianBlur2D (N bw : ℕ) (σ : ℝ) : (gaussianBlur2D N bw σ).IsSymm := by
  rw [Matrix.IsSymm, gaussianBlur2D_def, Matrix.transpose_kronecker,
    (isSymm_bandedToeplitz1D N bw σ).eq]

/-- Separable Kronecker action of `gaussianBlur2D` on a vectorized `N × N` image `Y`:
`gaussianBlur2D N bw σ *ᵥ Y.vec = (C₁ * Y * C₁ᵀ).vec`. -/
theorem gaussianBlur2D_mulVec_vec (N bw : ℕ) (σ : ℝ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    gaussianBlur2D N bw σ *ᵥ Matrix.vec Y =
      Matrix.vec (bandedToeplitz1D N bw σ * Y * (bandedToeplitz1D N bw σ)ᵀ) := by
  rw [gaussianBlur2D_def, Matrix.kronecker_mulVec_vec]

/-- Symmetric simplified separable action `gaussianBlur2D N bw σ *ᵥ Y.vec = (C₁ * Y * C₁).vec`. -/
theorem gaussianBlur2D_mulVec_vec_symm (N bw : ℕ) (σ : ℝ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    gaussianBlur2D N bw σ *ᵥ Matrix.vec Y =
      Matrix.vec (bandedToeplitz1D N bw σ * Y * bandedToeplitz1D N bw σ) := by
  rw [gaussianBlur2D_mulVec_vec, (isSymm_bandedToeplitz1D N bw σ).eq]

/-- Bandwidth sparsity bound for `gaussianBlur2D`: `nnzMatrix ≤ (N * (2 * bw - 1)) ^ 2`. -/
theorem nnzMatrix_gaussianBlur2D_le (N bw : ℕ) (σ : ℝ) :
    nnzMatrix (gaussianBlur2D N bw σ) ≤ (N * (2 * bw - 1)) ^ 2 := by
  rw [gaussianBlur2D_def, nnzMatrix_kronecker, ← sq]
  exact Nat.pow_le_pow_left (nnzMatrix_bandedToeplitz1D_le N bw σ) 2

/-- Missing-pixel subsampling operator selecting `m` pixels from `idx` via an embedding
`sel : Fin m ↪ idx`: each row `r` is the row `sel r` of the identity matrix on `idx`. -/
noncomputable def missingPixelMatrix {m : ℕ} {idx : Type*} (sel : Fin m ↪ idx) :
    Matrix (Fin m) idx ℝ := by
  classical exact Matrix.of fun r j ↦ if sel r = j then 1 else 0

lemma missingPixelMatrix_def {m : ℕ} {idx : Type*} [DecidableEq idx] (sel : Fin m ↪ idx) :
    missingPixelMatrix sel = Matrix.of fun r j ↦ if sel r = j then 1 else 0 := by
  ext r j
  dsimp only [missingPixelMatrix, Matrix.of_apply]
  by_cases h : sel r = j <;> simp [h]

@[simp, grind =]
lemma missingPixelMatrix_apply_eq {m : ℕ} {idx : Type*} (sel : Fin m ↪ idx) (r : Fin m) :
    missingPixelMatrix sel r (sel r) = 1 := by
  classical
  rw [missingPixelMatrix_def, Matrix.of_apply, ite_eq_left rfl]

@[simp, grind =]
lemma missingPixelMatrix_apply_ne {m : ℕ} {idx : Type*} (sel : Fin m ↪ idx)
    {r : Fin m} {j : idx} (h : sel r ≠ j) : missingPixelMatrix sel r j = 0 := by
  classical
  rw [missingPixelMatrix_def, Matrix.of_apply, ite_eq_right h]

/-- Entrywise non-negativity of `missingPixelMatrix`. -/
lemma missingPixelMatrix_nonneg {m : ℕ} {idx : Type*} (sel : Fin m ↪ idx) (r : Fin m)
    (j : idx) : 0 ≤ missingPixelMatrix sel r j := by
  classical
  rw [missingPixelMatrix_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Applying `missingPixelMatrix sel` to an image vector `y` samples `y (sel r)` at each observed
entry `r`. -/
@[simp, grind =]
theorem missingPixelMatrix_mulVec {m : ℕ} {idx : Type*} [Fintype idx] (sel : Fin m ↪ idx)
    (y : idx → ℝ) (r : Fin m) : (missingPixelMatrix sel *ᵥ y) r = y (sel r) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (sel r)]
  · rw [missingPixelMatrix_apply_eq, one_mul]
  · intro j _ hj
    rw [missingPixelMatrix_apply_ne sel hj.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (sel r)) h

/-- Row-orthonormality of `missingPixelMatrix`: `C * Cᵀ = 1`. -/
@[simp, grind =]
theorem missingPixelMatrix_mul_transpose {m : ℕ} {idx : Type*} [Fintype idx] (sel : Fin m ↪ idx) :
    missingPixelMatrix sel * (missingPixelMatrix sel)ᵀ = 1 := by
  ext r₁ r₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (sel r₁)]
  · rw [missingPixelMatrix_apply_eq, one_mul, Matrix.transpose_apply]
    by_cases h : r₁ = r₂
    · subst h
      rw [ite_eq_left rfl, missingPixelMatrix_apply_eq]
    · rw [ite_eq_right h, missingPixelMatrix_apply_ne sel (fun heq ↦ h (sel.injective heq).symm)]
  · intro j _ hj
    rw [missingPixelMatrix_apply_ne sel hj.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (sel r₁)) h

/-- Exact nonzero count `nnzMatrix (missingPixelMatrix sel) = m`. -/
@[simp, grind =]
theorem nnzMatrix_missingPixelMatrix {m : ℕ} {idx : Type*} [Fintype idx] (sel : Fin m ↪ idx) :
    nnzMatrix (missingPixelMatrix sel) = m := by
  classical
  rw [nnzMatrix_eq_sum_rows]
  have hrow : ∀ r : Fin m, nnzVec (missingPixelMatrix sel r) = 1 := fun r ↦ by
    rw [nnzVec_eq_card_support]
    have hfilt : (Finset.univ.filter fun j : idx ↦ missingPixelMatrix sel r j ≠ 0) = {sel r} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hne
        exact hj (missingPixelMatrix_apply_ne sel (Ne.symm hne))
      · rintro rfl
        rw [missingPixelMatrix_apply_eq]
        exact one_ne_zero
    rw [hfilt, Finset.card_singleton]
  simp_rw [hrow]
  simp

/-- Exact sparsity density `1 / Fintype.card idx` of `missingPixelMatrix sel` when `0 < m`. -/
theorem matrixDensity_missingPixelMatrix {m : ℕ} {idx : Type*} [Fintype idx]
    (sel : Fin m ↪ idx) (hm : 0 < m) :
    matrixDensity (missingPixelMatrix sel) = 1 / (Fintype.card idx : ℝ) := by
  rw [matrixDensity_def, nnzMatrix_missingPixelMatrix, Fintype.card_fin]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm_ne]

/-- Underdetermined non-uniqueness of missing-pixel subsampling: when `m < Fintype.card idx`,
there exists a nonzero vector in the kernel of `missingPixelMatrix sel`. -/
theorem exists_ne_zero_missingPixelMatrix_mulVec_eq_zero {m : ℕ} {idx : Type*} [Fintype idx]
    (sel : Fin m ↪ idx) (hm : m < Fintype.card idx) :
    ∃ d : idx → ℝ, d ≠ 0 ∧ missingPixelMatrix sel *ᵥ d = 0 := by
  classical
  have hlt : (Finset.univ.image sel).card < (Finset.univ : Finset idx).card := by
    rw [Finset.card_image_of_injective _ sel.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin]
    exact hm
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hj₀_ne : ∀ r : Fin m, sel r ≠ j₀ := fun r hr ↦
    hj₀ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
  refine ⟨Pi.single j₀ 1, ?_, ?_⟩
  · intro h0
    have := congrFun h0 j₀
    simp at this
  · ext r
    rw [missingPixelMatrix_mulVec, Pi.single_eq_of_ne (hj₀_ne r), Pi.zero_apply]

/-- When `m < Fintype.card idx`, `(missingPixelMatrix sel).mulVec` is not injective. -/
theorem missingPixelMatrix_not_injective_of_card_lt {m : ℕ} {idx : Type*} [Fintype idx]
    (sel : Fin m ↪ idx) (hm : m < Fintype.card idx) :
    ¬ Function.Injective (missingPixelMatrix sel).mulVec := by
  obtain ⟨d, hd_ne, hd0⟩ := exists_ne_zero_missingPixelMatrix_mulVec_eq_zero sel hm
  intro hinj
  exact hd_ne (hinj (hd0.trans (Matrix.mulVec_zero _).symm))

/-- Stacked superresolution forward matrix `[R * S₀; ...; R * S_{M-1}]` mapping a high-resolution
image vector to `M` transformed and downsampled low-resolution observations. -/
def superresMatrix {M : ℕ} {lowIdx highIdx : Type*} [Fintype highIdx]
    (R : Matrix lowIdx highIdx ℝ) (S : Fin M → Matrix highIdx highIdx ℝ) :
    Matrix (Fin M × lowIdx) highIdx ℝ :=
  Matrix.of fun p j ↦ (R * S p.1) p.2 j

lemma superresMatrix_def {M : ℕ} {lowIdx highIdx : Type*} [Fintype highIdx]
    (R : Matrix lowIdx highIdx ℝ) (S : Fin M → Matrix highIdx highIdx ℝ) :
    superresMatrix R S = Matrix.of fun p j ↦ (R * S p.1) p.2 j := by rfl

@[simp, grind =]
lemma superresMatrix_apply {M : ℕ} {lowIdx highIdx : Type*} [Fintype highIdx]
    (R : Matrix lowIdx highIdx ℝ) (S : Fin M → Matrix highIdx highIdx ℝ)
    (p : Fin M × lowIdx) (j : highIdx) :
    superresMatrix R S p j = (R * S p.1) p.2 j := by rfl

/-- Evaluation of `superresMatrix R S *ᵥ y` at frame `k` and low-resolution pixel `i`. -/
@[simp, grind =]
theorem superresMatrix_mulVec {M : ℕ} {lowIdx highIdx : Type*} [Fintype highIdx]
    (R : Matrix lowIdx highIdx ℝ) (S : Fin M → Matrix highIdx highIdx ℝ)
    (y : highIdx → ℝ) (k : Fin M) (i : lowIdx) :
    (superresMatrix R S *ᵥ y) (k, i) = (R *ᵥ (S k *ᵥ y)) i := by
  change ((R * S k) *ᵥ y) i = (R *ᵥ (S k *ᵥ y)) i
  rw [Matrix.mulVec_mulVec]

/-- Stacked vector of low-resolution observed images `bSeq : Fin M → EuclideanSpace ℝ lowIdx`. -/
def superresRhs {M : ℕ} {lowIdx : Type*} (bSeq : Fin M → EuclideanSpace ℝ lowIdx) :
    EuclideanSpace ℝ (Fin M × lowIdx) :=
  WithLp.toLp 2 (fun p ↦ (bSeq p.1).ofLp p.2)

lemma superresRhs_def {M : ℕ} {lowIdx : Type*} (bSeq : Fin M → EuclideanSpace ℝ lowIdx) :
    superresRhs bSeq = WithLp.toLp 2 (fun p ↦ (bSeq p.1).ofLp p.2) := by rfl

@[simp, grind =]
lemma superresRhs_apply {M : ℕ} {lowIdx : Type*} (bSeq : Fin M → EuclideanSpace ℝ lowIdx)
    (p : Fin M × lowIdx) : (superresRhs bSeq).ofLp p = (bSeq p.1).ofLp p.2 := by rfl

/-- Squared residual identity for the stacked superresolution system. -/
theorem norm_sq_superresMatrix_sub_superresRhs {M : ℕ} {lowIdx highIdx : Type*}
    [Fintype lowIdx] [Fintype highIdx] (R : Matrix lowIdx highIdx ℝ)
    (S : Fin M → Matrix highIdx highIdx ℝ) (bSeq : Fin M → EuclideanSpace ℝ lowIdx)
    (y : EuclideanSpace ℝ highIdx) :
    ‖WithLp.toLp 2 (superresMatrix R S *ᵥ y.ofLp) - superresRhs bSeq‖ ^ 2 =
      ∑ k : Fin M, ‖WithLp.toLp 2 (R *ᵥ (S k *ᵥ y.ofLp)) - bSeq k‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [superresMatrix_mulVec]

/-- Half of the generalized-Tikhonov superresolution objective reduces identically to
`tikhonovImageObj (superresMatrix R S) L (superresRhs bSeq) (μ / 2) y`. -/
theorem half_superres_obj_eq_tikhonovImageObj {M : ℕ} {lowIdx highIdx ℓ : Type*}
    [Fintype lowIdx] [Fintype highIdx] [Fintype ℓ] (R : Matrix lowIdx highIdx ℝ)
    (S : Fin M → Matrix highIdx highIdx ℝ) (L : Matrix ℓ highIdx ℝ)
    (bSeq : Fin M → EuclideanSpace ℝ lowIdx) (μ : ℝ) (y : EuclideanSpace ℝ highIdx) :
    (1 / 2 : ℝ) * ((∑ k : Fin M, ‖WithLp.toLp 2 (R *ᵥ (S k *ᵥ y.ofLp)) - bSeq k‖ ^ 2) +
        μ * ‖WithLp.toLp 2 (L *ᵥ y.ofLp)‖ ^ 2) =
      tikhonovImageObj (superresMatrix R S) L (superresRhs bSeq) (μ / 2) y := by
  rw [tikhonovImageObj_def, NNLS.primalObj_def, norm_sq_superresMatrix_sub_superresRhs]
  ring

/-- The unscaled generalized-Tikhonov superresolution objective equals twice
`tikhonovImageObj (superresMatrix R S) L (superresRhs bSeq) (μ / 2) y`. -/
theorem superres_obj_eq_two_mul_tikhonovImageObj {M : ℕ} {lowIdx highIdx ℓ : Type*}
    [Fintype lowIdx] [Fintype highIdx] [Fintype ℓ] (R : Matrix lowIdx highIdx ℝ)
    (S : Fin M → Matrix highIdx highIdx ℝ) (L : Matrix ℓ highIdx ℝ)
    (bSeq : Fin M → EuclideanSpace ℝ lowIdx) (μ : ℝ) (y : EuclideanSpace ℝ highIdx) :
    (∑ k : Fin M, ‖WithLp.toLp 2 (R *ᵥ (S k *ᵥ y.ofLp)) - bSeq k‖ ^ 2) +
        μ * ‖WithLp.toLp 2 (L *ᵥ y.ofLp)‖ ^ 2 =
      2 * tikhonovImageObj (superresMatrix R S) L (superresRhs bSeq) (μ / 2) y := by
  rw [← half_superres_obj_eq_tikhonovImageObj]
  ring

/-- Direct reduction of the generalized-Tikhonov superresolution objective to an augmented NNLS
instance via `tikhonovAugMatrix` and `tikhonovAugRhs` for `0 ≤ μ`. -/
theorem superres_obj_eq_two_mul_primalObj_tikhonovAugMatrix {M : ℕ} {lowIdx highIdx ℓ : Type*}
    [Fintype lowIdx] [Fintype highIdx] [Fintype ℓ] (R : Matrix lowIdx highIdx ℝ)
    (S : Fin M → Matrix highIdx highIdx ℝ) (L : Matrix ℓ highIdx ℝ)
    (bSeq : Fin M → EuclideanSpace ℝ lowIdx) {μ : ℝ} (hμ : 0 ≤ μ)
    (y : EuclideanSpace ℝ highIdx) :
    (∑ k : Fin M, ‖WithLp.toLp 2 (R *ᵥ (S k *ᵥ y.ofLp)) - bSeq k‖ ^ 2) +
        μ * ‖WithLp.toLp 2 (L *ᵥ y.ofLp)‖ ^ 2 =
      2 * NNLS.primalObj (tikhonovAugMatrix (superresMatrix R S) L (μ / 2))
        (tikhonovAugRhs (superresRhs bSeq)) y := by
  rw [primalObj_tikhonovAugMatrix _ _ _ (by linarith), superres_obj_eq_two_mul_tikhonovImageObj]

/-- Dictionary-synthesized superresolution objective reduction to standard NNLS on
`tikhonovAugMatrix (superresMatrix R S) L (μ / 2) * G`. -/
theorem superres_obj_dictSynthesize_eq {M : ℕ} {lowIdx highIdx ℓ K : Type*}
    [Fintype lowIdx] [Fintype highIdx] [Fintype ℓ] [Fintype K]
    (R : Matrix lowIdx highIdx ℝ) (S : Fin M → Matrix highIdx highIdx ℝ)
    (L : Matrix ℓ highIdx ℝ) (G : Matrix highIdx K ℝ)
    (bSeq : Fin M → EuclideanSpace ℝ lowIdx) {μ : ℝ} (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ K) :
    (∑ k : Fin M, ‖WithLp.toLp 2 (R *ᵥ (S k *ᵥ (dictSynthesize G x).ofLp)) - bSeq k‖ ^ 2) +
        μ * ‖WithLp.toLp 2 (L *ᵥ (dictSynthesize G x).ofLp)‖ ^ 2 =
      2 * NNLS.primalObj (tikhonovAugMatrix (superresMatrix R S) L (μ / 2) * G)
        (tikhonovAugRhs (superresRhs bSeq)) x := by
  rw [primalObj_tikhonovAugMatrix_mul_dict _ _ _ _ (by linarith),
    superres_obj_eq_two_mul_tikhonovImageObj]

end ForwardOperators

/-! ### 5. Concrete joint non-vacuity and uniqueness witnesses -/

section Witnesses

/-- Concrete `50%` missing-pixel selection embedding sampling two diagonal pixels `(0, 0)` and
`(1, 1)` of a `2 × 2` image (`Fin 2 × Fin 2`). -/
def twoByTwoSubsampleSel : Fin 2 ↪ Fin 2 × Fin 2 where
  toFun r := if r = 0 then (0, 0) else (1, 1)
  inj' r₁ r₂ h := by fin_cases r₁ <;> fin_cases r₂ <;> simp_all

lemma twoByTwoSubsampleSel_def :
    twoByTwoSubsampleSel = ⟨fun r ↦ if r = 0 then (0, 0) else (1, 1), fun r₁ r₂ h ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all⟩ := by rfl

@[simp, grind =]
lemma twoByTwoSubsampleSel_zero : twoByTwoSubsampleSel 0 = (0, 0) := by rfl

@[simp, grind =]
lemma twoByTwoSubsampleSel_one : twoByTwoSubsampleSel 1 = (1, 1) := by rfl

/-- The `2 × 4` missing-pixel subsampling operator on `Fin 2 × Fin 2` is underdetermined and has
density `1 / 4`. -/
theorem twoByTwo_missingPixel_underdetermined_and_density :
    ¬ Function.Injective (missingPixelMatrix twoByTwoSubsampleSel).mulVec ∧
      nnzMatrix (missingPixelMatrix twoByTwoSubsampleSel) = 2 ∧
      matrixDensity (missingPixelMatrix twoByTwoSubsampleSel) = 1 / 4 := by
  refine ⟨missingPixelMatrix_not_injective_of_card_lt twoByTwoSubsampleSel (by decide),
    nnzMatrix_missingPixelMatrix twoByTwoSubsampleSel, ?_⟩
  rw [matrixDensity_missingPixelMatrix twoByTwoSubsampleSel (by decide)]
  norm_num [Fintype.card_prod]

/-- Joint kernel triviality witness: although `missingPixelMatrix twoByTwoSubsampleSel` alone has a
2-dimensional kernel, its intersection with `ker (pixelSmoother 1 1)` is `{0}`. -/
theorem twoByTwo_missingPixel_pixelSmoother_joint_kernel (y : Fin 2 × Fin 2 → ℝ)
    (hC : missingPixelMatrix twoByTwoSubsampleSel *ᵥ y = 0)
    (hL : pixelSmoother 1 1 *ᵥ y = 0) : y = 0 := by
  obtain ⟨c, hc⟩ := (pixelSmoother_mulVec_eq_zero_iff 1 1 y).mp hL
  have hc0 : c = 0 := by
    have h0 := congrFun hC 0
    rw [missingPixelMatrix_mulVec, twoByTwoSubsampleSel_zero, hc (0, 0)] at h0
    exact h0
  ext p
  exact (hc p).trans hc0

/-- **Uniqueness despite 50% missing pixels**: for every `μ > 0` and observation vector
`b : EuclideanSpace ℝ (Fin 2)`, the Tikhonov-regularized NNLS problem pairing the rank-deficient
`2 × 4` missing-pixel operator with `pixelSmoother 1 1` has a unique non-negative solution. -/
theorem twoByTwo_missingPixel_pixelSmoother_existsUnique {μ : ℝ} (hμ : 0 < μ)
    (b : EuclideanSpace ℝ (Fin 2)) :
    ∃! y : EuclideanSpace ℝ (Fin 2 × Fin 2), y ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2) ∧
      ∀ z ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2),
        tikhonovImageObj (missingPixelMatrix twoByTwoSubsampleSel) (pixelSmoother 1 1) b μ y ≤
          tikhonovImageObj (missingPixelMatrix twoByTwoSubsampleSel) (pixelSmoother 1 1) b μ z :=
  existsUnique_tikhonovImageObj_minimizer_of_trivial_joint_kernel
    (missingPixelMatrix twoByTwoSubsampleSel) (pixelSmoother 1 1) b hμ
    twoByTwo_missingPixel_pixelSmoother_joint_kernel

/-- Concrete quantitative reconstruction witness on `Fin 2 × Fin 2` with `50%` missing pixels,
`μ = 1`, `b = !₂[1, 1]`, and unique non-negative minimizer `y* = 1`, attaining zero residual and
zero Tikhonov objective. -/
theorem twoByTwo_missingPixel_pixelSmoother_concrete_witness :
    let C := missingPixelMatrix twoByTwoSubsampleSel
    let L := pixelSmoother 1 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let yStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    yStar ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2) ∧
      relResidual C b yStar = 0 ∧
      tikhonovImageObj C L b 1 yStar = 0 ∧
      (∀ z ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2),
        tikhonovImageObj C L b 1 z = 0 → z = yStar) := by
  dsimp only
  let C := missingPixelMatrix twoByTwoSubsampleSel
  let L := pixelSmoother 1 1
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hb_ne : b ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [b] at h00
  have hCy : WithLp.toLp 2 (C *ᵥ yStar.ofLp) = b := by
    ext r
    fin_cases r <;> simp [C, yStar, b]
  have hLy : L *ᵥ yStar.ofLp = 0 :=
    (pixelSmoother_mulVec_eq_zero_iff 1 1 yStar.ofLp).mpr ⟨1, fun _ ↦ rfl⟩
  have hobj : tikhonovImageObj C L b 1 yStar = 0 := by
    rw [tikhonovImageObj_def, NNLS.primalObj_def, hCy, hLy]
    simp
  refine ⟨fun _ ↦ zero_le_one, (relResidual_eq_zero_iff C hb_ne yStar).mpr hCy, hobj, ?_⟩
  intro z hz hobj_z
  have huniq := twoByTwo_missingPixel_pixelSmoother_existsUnique (by norm_num : (0 : ℝ) < 1) b
  obtain ⟨w, _, hw_uniq⟩ := huniq
  have hy_opt : yStar ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2) ∧
      ∀ u ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2),
        tikhonovImageObj C L b 1 yStar ≤ tikhonovImageObj C L b 1 u :=
    ⟨fun _ ↦ zero_le_one, fun u _ ↦ hobj.symm ▸ tikhonovImageObj_nonneg C L b zero_le_one u⟩
  have hz_opt : z ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2) ∧
      ∀ u ∈ ProperCone.nonnegOrthant (Fin 2 × Fin 2),
        tikhonovImageObj C L b 1 z ≤ tikhonovImageObj C L b 1 u :=
    ⟨hz, fun u _ ↦ hobj_z.symm ▸ tikhonovImageObj_nonneg C L b zero_le_one u⟩
  exact (hw_uniq z hz_opt).trans (hw_uniq yStar hy_opt).symm

/-- Concrete `3 × 3` banded Gaussian Toeplitz witness (`bw = 2`, `σ = 1`) confirming symmetry,
unit diagonal, strict band decay `exp (-1 / 2)`, off-band zeros, and `nnzMatrix = 7`. -/
theorem bandedToeplitz1D_fin3_witness :
    let T := bandedToeplitz1D 3 2 1
    T.IsSymm ∧ T 0 0 = 1 ∧ T 0 1 = Real.exp (-(1 / 2 : ℝ)) ∧ T 0 2 = 0 ∧
      nnzMatrix T = 7 := by
  dsimp only
  refine ⟨isSymm_bandedToeplitz1D 3 2 1, bandedToeplitz1D_diag 3 2 (by decide) 1 0, ?_, ?_, ?_⟩
  · simp [bandedToeplitz1D_apply, Nat.dist]
    ring_nf
  · simp [bandedToeplitz1D_apply, Nat.dist]
  · classical
    rw [nnzMatrix_def, nnzVec_eq_card_support]
    have hfilt : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        bandedToeplitz1D 3 2 1 p.1 p.2 ≠ 0) =
        {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [bandedToeplitz1D_apply, Nat.dist, Real.exp_ne_zero]
    rw [hfilt]
    decide

end Witnesses

end Papers.arxiv_2312_03180
