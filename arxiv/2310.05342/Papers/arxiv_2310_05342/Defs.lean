module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Definitions for Linear Hyperbolic Relaxation Systems

This module defines the canonical conservative/stiff block partition on
`EuclideanSpace ℝ (Fin n)`, block matrix constructors and subblock extractors on
`Matrix (Fin n) (Fin n) ℝ`, Yong's structural stability condition, canonical block-diagonal
relaxation systems, and the canonical relaxation damping constant under standard Lean axioms,
reusing `Matrix.weightedInner`, `Matrix.weightedNorm`, and `Matrix.IsHermitian` extremal
eigenvalues from `PaperLib`.

## Main declarations

* `Papers.arxiv_2310_05342.finSplitEquiv`: index equivalence `Fin (n - r) ⊕ Fin r ≃ Fin n` for
  `r ≤ n`, separating conservative and stiff components.
* `Papers.arxiv_2310_05342.equilPart`, `Papers.arxiv_2310_05342.stiffPart`,
  `Papers.arxiv_2310_05342.combineParts`: continuous linear projections onto the conservative
  ($V$) and stiff ($W$) components of `EuclideanSpace ℝ (Fin n)` and their inverse block assembly.
* `Papers.arxiv_2310_05342.lowerRightBlock`, `Papers.arxiv_2310_05342.blockDiagMatrix`,
  `Papers.arxiv_2310_05342.upperLeftBlock`, `Papers.arxiv_2310_05342.upperRightBlock`,
  `Papers.arxiv_2310_05342.lowerLeftBlock`, `Papers.arxiv_2310_05342.lowerRightSubblock`:
  block matrix constructors and subblock extractors on `Matrix (Fin n) (Fin n) ℝ`.
* `Papers.arxiv_2310_05342.IsStructurallyStableWith`,
  `Papers.arxiv_2310_05342.IsStructurallyStable`,
  `Papers.arxiv_2310_05342.IsCanonicalRelaxation`: Yong's structural stability condition and its
  canonical block-diagonal form.
* `Papers.arxiv_2310_05342.dampingConst`: the canonical relaxation damping constant
  $\delta_0 > 0$.

## Source correspondence

* `arXiv:2310.05342v1`, Subsection `\label{subsec:ssc}` (`main.tex` lines 142–225): structural
  stability condition (i)–(iii) and canonical transformed relaxation system `\label{eq:PDE}`.
* `arXiv:2310.05342v1`, Subsection `\label{subsec:regularity-estimate}` (`main.tex` lines
  654–706): canonical damping constant $\delta_0 > 0$.

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2310_05342

/-! ### Block Partition and Conservative/Stiff Vector Projections -/

section BlockPartition

/-- Canonical index partition `Fin (n - r) ⊕ Fin r ≃ Fin n` for `r ≤ n`, sending left indices to
the conservative block `0, …, n - r - 1` and right indices to the stiff block `n - r, …, n - 1`. -/
def finSplitEquiv {n r : ℕ} (hr : r ≤ n) : Fin (n - r) ⊕ Fin r ≃ Fin n where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨(n - r) + j.1, by omega⟩)
  invFun k :=
    if hk : k.1 < n - r then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - (n - r), by omega⟩
  left_inv x := by
    rcases x with i | j
    · dsimp
      split_ifs with hk
      · rfl
      · exact False.elim (hk i.2)
    · dsimp
      split_ifs with hk
      · omega
      · congr 1
        apply Fin.ext
        dsimp
        omega
  right_inv k := by
    dsimp
    split_ifs with hk
    · rfl
    · apply Fin.ext
      dsimp
      omega

@[simp, grind =]
theorem finSplitEquiv_apply_inl {n r : ℕ} (hr : r ≤ n) (i : Fin (n - r)) :
    finSplitEquiv hr (Sum.inl i) = ⟨i.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem finSplitEquiv_apply_inr {n r : ℕ} (hr : r ≤ n) (j : Fin r) :
    finSplitEquiv hr (Sum.inr j) = ⟨(n - r) + j.1, by omega⟩ := by
  rfl

theorem finSplitEquiv_symm_apply {n r : ℕ} (hr : r ≤ n) (k : Fin n) :
    (finSplitEquiv hr).symm k =
      if hk : k.1 < n - r then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - (n - r), by omega⟩ := by
  rfl

@[simp, grind =]
theorem finSplitEquiv_symm_apply_of_lt {n r : ℕ} (hr : r ≤ n) {k : Fin n} (hk : k.1 < n - r) :
    (finSplitEquiv hr).symm k = Sum.inl ⟨k.1, hk⟩ := by
  rw [finSplitEquiv_symm_apply, dite_eq_left_of_eq_true (eq_true hk)]

@[simp, grind =]
theorem finSplitEquiv_symm_apply_of_ge {n r : ℕ} (hr : r ≤ n) {k : Fin n} (hk : n - r ≤ k.1) :
    (finSplitEquiv hr).symm k = Sum.inr ⟨k.1 - (n - r), by omega⟩ := by
  rw [finSplitEquiv_symm_apply, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hk))]

/-- Continuous linear projection onto the conservative (equilibrium) component
$V \in \mathbb{R}^{n-r}$ of a state vector $U \in \mathbb{R}^n$. -/
noncomputable def equilPart {n r : ℕ} (hr : r ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - r)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ toLp 2 fun i ↦ u (finSplitEquiv hr (Sum.inl i))
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp }

/-- Continuous linear projection onto the stiff (non-equilibrium) component $W \in \mathbb{R}^r$
of a state vector $U \in \mathbb{R}^n$. -/
noncomputable def stiffPart {n r : ℕ} (hr : r ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ toLp 2 fun j ↦ u (finSplitEquiv hr (Sum.inr j))
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c u ↦ by ext j; simp }

/-- Block assembly combining conservative component $V \in \mathbb{R}^{n-r}$ and stiff component
$W \in \mathbb{R}^r$ into a full state vector $U = (V, W)^T \in \mathbb{R}^n$. -/
def combineParts {n r : ℕ} (hr : r ≤ n)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin n) :=
  toLp 2 (Sum.elim v.ofLp w.ofLp ∘ (finSplitEquiv hr).symm)

theorem equilPart_def {n r : ℕ} (hr : r ≤ n) :
    equilPart hr = LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ toLp 2 fun i ↦ u (finSplitEquiv hr (Sum.inl i))
        map_add' := fun u v ↦ by ext i; simp
        map_smul' := fun c u ↦ by ext i; simp } := by rfl

theorem stiffPart_def {n r : ℕ} (hr : r ≤ n) :
    stiffPart hr = LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ toLp 2 fun j ↦ u (finSplitEquiv hr (Sum.inr j))
        map_add' := fun u v ↦ by ext j; simp
        map_smul' := fun c u ↦ by ext j; simp } := by rfl

theorem combineParts_def {n r : ℕ} (hr : r ≤ n)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) :
    combineParts hr v w = toLp 2 (Sum.elim v.ofLp w.ofLp ∘ (finSplitEquiv hr).symm) := by rfl

@[simp, grind =]
theorem equilPart_apply {n r : ℕ} (hr : r ≤ n) (u : EuclideanSpace ℝ (Fin n)) (i : Fin (n - r)) :
    equilPart hr u i = u (finSplitEquiv hr (Sum.inl i)) := by rfl

@[simp, grind =]
theorem stiffPart_apply {n r : ℕ} (hr : r ≤ n) (u : EuclideanSpace ℝ (Fin n)) (j : Fin r) :
    stiffPart hr u j = u (finSplitEquiv hr (Sum.inr j)) := by rfl

/-- Evaluation of `combineParts` on the conservative block `Sum.inl i`. -/
@[grind =]
theorem combineParts_apply_inl {n r : ℕ} (hr : r ≤ n)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) (i : Fin (n - r)) :
    combineParts hr v w (finSplitEquiv hr (Sum.inl i)) = v i := by
  change (Sum.elim v.ofLp w.ofLp) ((finSplitEquiv hr).symm (finSplitEquiv hr (Sum.inl i))) = v i
  simp

/-- Evaluation of `combineParts` on the stiff block `Sum.inr j`. -/
@[grind =]
theorem combineParts_apply_inr {n r : ℕ} (hr : r ≤ n)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    combineParts hr v w (finSplitEquiv hr (Sum.inr j)) = w j := by
  change (Sum.elim v.ofLp w.ofLp) ((finSplitEquiv hr).symm (finSplitEquiv hr (Sum.inr j))) = w j
  simp

@[simp, grind =]
theorem equilPart_combineParts {n r : ℕ} (hr : r ≤ n)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) :
    equilPart hr (combineParts hr v w) = v := by
  ext i
  rw [equilPart_apply, combineParts_apply_inl]

@[simp, grind =]
theorem stiffPart_combineParts {n r : ℕ} (hr : r ≤ n)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) :
    stiffPart hr (combineParts hr v w) = w := by
  ext j
  rw [stiffPart_apply, combineParts_apply_inr]

@[simp, grind =]
theorem combineParts_equilPart_stiffPart {n r : ℕ} (hr : r ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    combineParts hr (equilPart hr u) (stiffPart hr u) = u := by
  ext k
  obtain ⟨x, rfl⟩ := (finSplitEquiv hr).surjective k
  rcases x with i | j
  · exact combineParts_apply_inl hr (equilPart hr u) (stiffPart hr u) i
  · exact combineParts_apply_inr hr (equilPart hr u) (stiffPart hr u) j

@[simp]
theorem combineParts_zero_zero {n r : ℕ} (hr : r ≤ n) :
    combineParts hr 0 0 = 0 := by
  simpa using combineParts_equilPart_stiffPart hr 0

theorem combineParts_add {n r : ℕ} (hr : r ≤ n)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (n - r))) (w₁ w₂ : EuclideanSpace ℝ (Fin r)) :
    combineParts hr (v₁ + v₂) (w₁ + w₂) = combineParts hr v₁ w₁ + combineParts hr v₂ w₂ := by
  ext k
  obtain ⟨x, rfl⟩ := (finSplitEquiv hr).surjective k
  rcases x with i | j
  · simp only [PiLp.add_apply, combineParts_apply_inl]
  · simp only [PiLp.add_apply, combineParts_apply_inr]

theorem combineParts_smul {n r : ℕ} (hr : r ≤ n) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) :
    combineParts hr (c • v) (c • w) = c • combineParts hr v w := by
  ext k
  obtain ⟨x, rfl⟩ := (finSplitEquiv hr).surjective k
  rcases x with i | j
  · simp only [PiLp.smul_apply, combineParts_apply_inl]
  · simp only [PiLp.smul_apply, combineParts_apply_inr]

theorem combineParts_neg {n r : ℕ} (hr : r ≤ n)
    (v : EuclideanSpace ℝ (Fin (n - r))) (w : EuclideanSpace ℝ (Fin r)) :
    combineParts hr (-v) (-w) = -combineParts hr v w := by
  simpa using combineParts_smul hr (-1) v w

theorem combineParts_sub {n r : ℕ} (hr : r ≤ n)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (n - r))) (w₁ w₂ : EuclideanSpace ℝ (Fin r)) :
    combineParts hr (v₁ - v₂) (w₁ - w₂) = combineParts hr v₁ w₁ - combineParts hr v₂ w₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, combineParts_add, combineParts_neg, sub_eq_add_neg]

/-- Euclidean inner product decomposes orthogonally into conservative and stiff parts. -/
theorem inner_eq_equilPart_add_stiffPart {n r : ℕ} (hr : r ≤ n)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v =
      inner ℝ (equilPart hr u) (equilPart hr v) + inner ℝ (stiffPart hr u) (stiffPart hr v) := by
  simp only [PiLp.inner_apply]
  rw [← (finSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
  rfl

/-- Pythagorean Euclidean norm identity `‖u‖² = ‖equilPart hr u‖² + ‖stiffPart hr u‖²`. -/
theorem norm_sq_eq_equilPart_add_stiffPart {n r : ℕ} (hr : r ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 = ‖equilPart hr u‖ ^ 2 + ‖stiffPart hr u‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [← (finSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
  rfl

/-- The conservative projection is norm-nonexpansive: `‖equilPart hr u‖ ≤ ‖u‖`. -/
theorem norm_equilPart_le {n r : ℕ} (hr : r ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    ‖equilPart hr u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_equilPart_add_stiffPart hr u]
  linarith [sq_nonneg ‖stiffPart hr u‖]

/-- The stiff projection is norm-nonexpansive: `‖stiffPart hr u‖ ≤ ‖u‖`. -/
theorem norm_stiffPart_le {n r : ℕ} (hr : r ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    ‖stiffPart hr u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_equilPart_add_stiffPart hr u]
  linarith [sq_nonneg ‖equilPart hr u‖]

/-! ### Block Matrix Constructors and Subblock Extractors -/

/-- Embeds an $r \times r$ matrix $S$ into the lower-right stiff block
$\begin{pmatrix} 0 & 0 \\ 0 & S \end{pmatrix}$ of `Matrix (Fin n) (Fin n) ℝ`. -/
def lowerRightBlock {n r : ℕ} (hr : r ≤ n) (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.fromBlocks (0 : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) 0 0 S).reindex
    (finSplitEquiv hr) (finSplitEquiv hr)

/-- Forms the block-diagonal $n \times n$ matrix
$\begin{pmatrix} A_1 & 0 \\ 0 & A_2 \end{pmatrix}$ from an $(n - r) \times (n - r)$ block $A_1$
and an $r \times r$ block $A_2$. -/
def blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.fromBlocks A₁ 0 0 A₂).reindex (finSplitEquiv hr) (finSplitEquiv hr)

/-- Extracts the upper-left $(n - r) \times (n - r)$ subblock $A_{11}$ of an $n \times n$ matrix. -/
def upperLeftBlock {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - r)) (Fin (n - r)) ℝ :=
  (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₁₁

/-- Extracts the upper-right $(n - r) \times r$ subblock $A_{12}$ of an $n \times n$ matrix. -/
def upperRightBlock {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - r)) (Fin r) ℝ :=
  (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₁₂

/-- Extracts the lower-left $r \times (n - r)$ subblock $A_{21}$ of an $n \times n$ matrix. -/
def lowerLeftBlock {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin (n - r)) ℝ :=
  (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₂₁

/-- Extracts the lower-right $r \times r$ subblock $A_{22}$ of an $n \times n$ matrix. -/
def lowerRightSubblock {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₂₂

theorem lowerRightBlock_def {n r : ℕ} (hr : r ≤ n) (S : Matrix (Fin r) (Fin r) ℝ) :
    lowerRightBlock hr S =
      (Matrix.fromBlocks (0 : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) 0 0 S).reindex
        (finSplitEquiv hr) (finSplitEquiv hr) := by rfl

theorem blockDiagMatrix_def {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix hr A₁ A₂ =
      (Matrix.fromBlocks A₁ 0 0 A₂).reindex (finSplitEquiv hr) (finSplitEquiv hr) := by rfl

theorem upperLeftBlock_def {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    upperLeftBlock hr A = (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₁₁ := by rfl

theorem upperRightBlock_def {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    upperRightBlock hr A = (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₁₂ := by rfl

theorem lowerLeftBlock_def {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    lowerLeftBlock hr A = (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₂₁ := by rfl

theorem lowerRightSubblock_def {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    lowerRightSubblock hr A =
      (A.submatrix (finSplitEquiv hr) (finSplitEquiv hr)).toBlocks₂₂ := by rfl

theorem lowerRightBlock_eq_blockDiagMatrix {n r : ℕ} (hr : r ≤ n) (S : Matrix (Fin r) (Fin r) ℝ) :
    lowerRightBlock hr S = blockDiagMatrix hr 0 S := by rfl

@[simp]
theorem blockDiagMatrix_one_one {n r : ℕ} (hr : r ≤ n) :
    blockDiagMatrix hr 1 1 = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [blockDiagMatrix, Matrix.reindex_apply, Matrix.fromBlocks_one]

@[simp]
theorem blockDiagMatrix_zero_zero {n r : ℕ} (hr : r ≤ n) :
    blockDiagMatrix hr 0 0 = (0 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [blockDiagMatrix, Matrix.reindex_apply]

@[simp]
theorem lowerRightBlock_zero {n r : ℕ} (hr : r ≤ n) :
    lowerRightBlock hr 0 = (0 : Matrix (Fin n) (Fin n) ℝ) :=
  blockDiagMatrix_zero_zero hr

theorem blockDiagMatrix_add {n r : ℕ} (hr : r ≤ n)
    (A₁ B₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ B₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix hr (A₁ + B₁) (A₂ + B₂) =
      blockDiagMatrix hr A₁ A₂ + blockDiagMatrix hr B₁ B₂ := by
  ext i j
  obtain ⟨x, rfl⟩ := (finSplitEquiv hr).surjective i
  obtain ⟨y, rfl⟩ := (finSplitEquiv hr).surjective j
  rcases x with i | i <;> rcases y with j | j <;> simp [blockDiagMatrix]

theorem blockDiagMatrix_neg {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix hr (-A₁) (-A₂) = -blockDiagMatrix hr A₁ A₂ := by
  ext i j
  obtain ⟨x, rfl⟩ := (finSplitEquiv hr).surjective i
  obtain ⟨y, rfl⟩ := (finSplitEquiv hr).surjective j
  rcases x with i | i <;> rcases y with j | j <;> simp [blockDiagMatrix]

theorem blockDiagMatrix_sub {n r : ℕ} (hr : r ≤ n)
    (A₁ B₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ B₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix hr (A₁ - B₁) (A₂ - B₂) =
      blockDiagMatrix hr A₁ A₂ - blockDiagMatrix hr B₁ B₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, blockDiagMatrix_add, blockDiagMatrix_neg, sub_eq_add_neg]

theorem blockDiagMatrix_smul {n r : ℕ} (hr : r ≤ n) (c : ℝ)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix hr (c • A₁) (c • A₂) = c • blockDiagMatrix hr A₁ A₂ := by
  ext i j
  obtain ⟨x, rfl⟩ := (finSplitEquiv hr).surjective i
  obtain ⟨y, rfl⟩ := (finSplitEquiv hr).surjective j
  rcases x with i | i <;> rcases y with j | j <;> simp [blockDiagMatrix]

theorem blockDiagMatrix_mul {n r : ℕ} (hr : r ≤ n)
    (A₁ B₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ B₂ : Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix hr A₁ A₂ * blockDiagMatrix hr B₁ B₂ =
      blockDiagMatrix hr (A₁ * B₁) (A₂ * B₂) := by
  simp [blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]

theorem blockDiagMatrix_transpose {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiagMatrix hr A₁ A₂)ᵀ = blockDiagMatrix hr A₁ᵀ A₂ᵀ := by
  ext i j
  obtain ⟨x, rfl⟩ := (finSplitEquiv hr).surjective i
  obtain ⟨y, rfl⟩ := (finSplitEquiv hr).surjective j
  rcases x with i | i <;> rcases y with j | j <;> simp [blockDiagMatrix]

theorem lowerRightBlock_transpose {n r : ℕ} (hr : r ≤ n) (S : Matrix (Fin r) (Fin r) ℝ) :
    (lowerRightBlock hr S)ᵀ = lowerRightBlock hr Sᵀ := by
  simpa [lowerRightBlock_eq_blockDiagMatrix] using blockDiagMatrix_transpose hr 0 S

theorem lowerRightBlock_smul {n r : ℕ} (hr : r ≤ n) (c : ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    lowerRightBlock hr (c • S) = c • lowerRightBlock hr S := by
  simpa [lowerRightBlock_eq_blockDiagMatrix] using blockDiagMatrix_smul hr c 0 S

theorem blockDiagMatrix_det {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    (blockDiagMatrix hr A₁ A₂).det = A₁.det * A₂.det := by
  rw [blockDiagMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

@[simp, grind =]
theorem upperLeftBlock_apply {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin (n - r)) :
    upperLeftBlock hr A i j =
      A (finSplitEquiv hr (Sum.inl i)) (finSplitEquiv hr (Sum.inl j)) := by rfl

@[simp, grind =]
theorem upperRightBlock_apply {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (n - r)) (j : Fin r) :
    upperRightBlock hr A i j =
      A (finSplitEquiv hr (Sum.inl i)) (finSplitEquiv hr (Sum.inr j)) := by rfl

@[simp, grind =]
theorem lowerLeftBlock_apply {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin r) (j : Fin (n - r)) :
    lowerLeftBlock hr A i j =
      A (finSplitEquiv hr (Sum.inr i)) (finSplitEquiv hr (Sum.inl j)) := by rfl

@[simp, grind =]
theorem lowerRightSubblock_apply {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin r) :
    lowerRightSubblock hr A i j =
      A (finSplitEquiv hr (Sum.inr i)) (finSplitEquiv hr (Sum.inr j)) := by rfl

@[simp, grind =]
theorem upperLeftBlock_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    upperLeftBlock hr (blockDiagMatrix hr A₁ A₂) = A₁ := by
  ext i j; simp [blockDiagMatrix]

@[simp, grind =]
theorem upperRightBlock_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    upperRightBlock hr (blockDiagMatrix hr A₁ A₂) = 0 := by
  ext i j; simp [blockDiagMatrix]

@[simp, grind =]
theorem lowerLeftBlock_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    lowerLeftBlock hr (blockDiagMatrix hr A₁ A₂) = 0 := by
  ext i j; simp [blockDiagMatrix]

@[simp, grind =]
theorem lowerRightSubblock_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ) :
    lowerRightSubblock hr (blockDiagMatrix hr A₁ A₂) = A₂ := by
  ext i j; simp [blockDiagMatrix]

/-- Every $n \times n$ matrix reconstructs from its four subblocks via `Matrix.fromBlocks` and
`finSplitEquiv`. -/
theorem reindex_fromBlocks_subblocks {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks (upperLeftBlock hr A) (upperRightBlock hr A)
      (lowerLeftBlock hr A) (lowerRightSubblock hr A)).reindex
        (finSplitEquiv hr) (finSplitEquiv hr) = A := by
  rw [upperLeftBlock, upperRightBlock, lowerLeftBlock, lowerRightSubblock,
    Matrix.fromBlocks_toBlocks, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- Block expansion of `equilPart hr (Matrix.toEuclideanLin A u)`. -/
@[grind =]
theorem equilPart_toEuclideanLin {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    equilPart hr (Matrix.toEuclideanLin A u) =
      Matrix.toEuclideanLin (upperLeftBlock hr A) (equilPart hr u) +
        Matrix.toEuclideanLin (upperRightBlock hr A) (stiffPart hr u) := by
  ext i
  simp only [equilPart_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← (finSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
  rfl

/-- Block expansion of `stiffPart hr (Matrix.toEuclideanLin A u)`. -/
@[grind =]
theorem stiffPart_toEuclideanLin {n r : ℕ} (hr : r ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    stiffPart hr (Matrix.toEuclideanLin A u) =
      Matrix.toEuclideanLin (lowerLeftBlock hr A) (equilPart hr u) +
        Matrix.toEuclideanLin (lowerRightSubblock hr A) (stiffPart hr u) := by
  ext i
  simp only [stiffPart_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← (finSplitEquiv hr).sum_comp, Fintype.sum_sum_type]
  rfl

@[simp, grind =]
theorem equilPart_toEuclideanLin_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    equilPart hr (Matrix.toEuclideanLin (blockDiagMatrix hr A₁ A₂) u) =
      Matrix.toEuclideanLin A₁ (equilPart hr u) := by
  rw [equilPart_toEuclideanLin]
  simp

@[simp, grind =]
theorem stiffPart_toEuclideanLin_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    stiffPart hr (Matrix.toEuclideanLin (blockDiagMatrix hr A₁ A₂) u) =
      Matrix.toEuclideanLin A₂ (stiffPart hr u) := by
  rw [stiffPart_toEuclideanLin]
  simp

@[simp, grind =]
theorem equilPart_toEuclideanLin_lowerRightBlock {n r : ℕ} (hr : r ≤ n)
    (S : Matrix (Fin r) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    equilPart hr (Matrix.toEuclideanLin (lowerRightBlock hr S) u) = 0 := by
  rw [lowerRightBlock_eq_blockDiagMatrix, equilPart_toEuclideanLin_blockDiagMatrix, map_zero,
    LinearMap.zero_apply]

@[simp, grind =]
theorem stiffPart_toEuclideanLin_lowerRightBlock {n r : ℕ} (hr : r ≤ n)
    (S : Matrix (Fin r) (Fin r) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    stiffPart hr (Matrix.toEuclideanLin (lowerRightBlock hr S) u) =
      Matrix.toEuclideanLin S (stiffPart hr u) := by
  rw [lowerRightBlock_eq_blockDiagMatrix, stiffPart_toEuclideanLin_blockDiagMatrix]

@[simp, grind =]
theorem inner_toEuclideanLin_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (blockDiagMatrix hr A₁ A₂) v) =
      inner ℝ (equilPart hr u) (Matrix.toEuclideanLin A₁ (equilPart hr v)) +
        inner ℝ (stiffPart hr u) (Matrix.toEuclideanLin A₂ (stiffPart hr v)) := by
  rw [inner_eq_equilPart_add_stiffPart hr u, equilPart_toEuclideanLin_blockDiagMatrix,
    stiffPart_toEuclideanLin_blockDiagMatrix]

@[simp, grind =]
theorem inner_toEuclideanLin_lowerRightBlock {n r : ℕ} (hr : r ≤ n)
    (S : Matrix (Fin r) (Fin r) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin (lowerRightBlock hr S) v) =
      inner ℝ (stiffPart hr u) (Matrix.toEuclideanLin S (stiffPart hr v)) := by
  rw [lowerRightBlock_eq_blockDiagMatrix, inner_toEuclideanLin_blockDiagMatrix, map_zero,
    LinearMap.zero_apply, inner_zero_right, zero_add]

end BlockPartition

/-! ### Structural Stability Predicates and Spectral Constants -/

section StructuralStabilityDefs

/-- Yong's structural stability condition for a linear hyperbolic relaxation system
$U_t + A U_x = \varepsilon^{-1} Q U$ with explicit transformation $P$, SPD symmetrizer $A_0$,
and invertible $r \times r$ stiff block $\hat{S}$ ($0 < r \le n$). -/
def IsStructurallyStableWith {n r : ℕ} (_hr_pos : 0 < r) (hr_le : r ≤ n)
    (A Q P A₀ : Matrix (Fin n) (Fin n) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  IsUnit P.det ∧ IsUnit S_hat.det ∧ P * Q = lowerRightBlock hr_le S_hat * P ∧
    A₀.PosDef ∧ A₀ * A = Aᵀ * A₀ ∧
    (-Pᵀ * lowerRightBlock hr_le 1 * P - (A₀ * Q + Qᵀ * A₀)).PosSemidef

theorem isStructurallyStableWith_def {n r : ℕ} (hr_pos : 0 < r) (hr_le : r ≤ n)
    (A Q P A₀ : Matrix (Fin n) (Fin n) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ) :
    IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat =
      (IsUnit P.det ∧ IsUnit S_hat.det ∧ P * Q = lowerRightBlock hr_le S_hat * P ∧
        A₀.PosDef ∧ A₀ * A = Aᵀ * A₀ ∧
        (-Pᵀ * lowerRightBlock hr_le 1 * P - (A₀ * Q + Qᵀ * A₀)).PosSemidef) := by rfl

@[simp, grind =]
theorem isStructurallyStableWith_iff {n r : ℕ} (hr_pos : 0 < r) (hr_le : r ≤ n)
    (A Q P A₀ : Matrix (Fin n) (Fin n) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ) :
    IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat ↔
      IsUnit P.det ∧ IsUnit S_hat.det ∧ P * Q = lowerRightBlock hr_le S_hat * P ∧
        A₀.PosDef ∧ A₀ * A = Aᵀ * A₀ ∧
        (-Pᵀ * lowerRightBlock hr_le 1 * P - (A₀ * Q + Qᵀ * A₀)).PosSemidef := by rfl

/-- Existentially quantified structural stability condition of stiff rank $r$ for the linear
relaxation system $U_t + A U_x = \varepsilon^{-1} Q U$. -/
def IsStructurallyStable (r : ℕ) {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (hr_pos : 0 < r) (hr_le : r ≤ n) (P A₀ : Matrix (Fin n) (Fin n) ℝ)
    (S_hat : Matrix (Fin r) (Fin r) ℝ),
      IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat

theorem isStructurallyStable_def (r : ℕ) {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    IsStructurallyStable r A Q =
      ∃ (hr_pos : 0 < r) (hr_le : r ≤ n) (P A₀ : Matrix (Fin n) (Fin n) ℝ)
        (S_hat : Matrix (Fin r) (Fin r) ℝ),
          IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat := by rfl

@[simp, grind =]
theorem isStructurallyStable_iff (r : ℕ) {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    IsStructurallyStable r A Q ↔
      ∃ (hr_pos : 0 < r) (hr_le : r ≤ n) (P A₀ : Matrix (Fin n) (Fin n) ℝ)
        (S_hat : Matrix (Fin r) (Fin r) ℝ),
          IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat := by rfl

/-- Canonical transformed linear hyperbolic relaxation structure for
$U_t + A U_x = \varepsilon^{-1} \mathrm{diag}(0, \hat{S}) U$ with block-diagonal SPD symmetrizer
$\mathrm{diag}(A_{01}, A_{02})$, dissipative stiff coupling, and symmetric $A_{02}\hat{S}$. -/
def IsCanonicalRelaxation {n r : ℕ} (_hr_pos : 0 < r) (hr_le : r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
    (A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₀₂ : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  IsUnit S_hat.det ∧ A₀₁.PosDef ∧ A₀₂.PosDef ∧
    blockDiagMatrix hr_le A₀₁ A₀₂ * A = Aᵀ * blockDiagMatrix hr_le A₀₁ A₀₂ ∧
    (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂)).PosSemidef ∧ (A₀₂ * S_hat).IsSymm

theorem isCanonicalRelaxation_def {n r : ℕ} (hr_pos : 0 < r) (hr_le : r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
    (A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₀₂ : Matrix (Fin r) (Fin r) ℝ) :
    IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂ =
      (IsUnit S_hat.det ∧ A₀₁.PosDef ∧ A₀₂.PosDef ∧
        blockDiagMatrix hr_le A₀₁ A₀₂ * A = Aᵀ * blockDiagMatrix hr_le A₀₁ A₀₂ ∧
        (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂)).PosSemidef ∧ (A₀₂ * S_hat).IsSymm) := by rfl

@[simp, grind =]
theorem isCanonicalRelaxation_iff {n r : ℕ} (hr_pos : 0 < r) (hr_le : r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (S_hat : Matrix (Fin r) (Fin r) ℝ)
    (A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₀₂ : Matrix (Fin r) (Fin r) ℝ) :
    IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂ ↔
      IsUnit S_hat.det ∧ A₀₁.PosDef ∧ A₀₂.PosDef ∧
        blockDiagMatrix hr_le A₀₁ A₀₂ * A = Aᵀ * blockDiagMatrix hr_le A₀₁ A₀₂ ∧
        (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂)).PosSemidef ∧ (A₀₂ * S_hat).IsSymm := by rfl

/-- Canonical damping constant
$\delta_0 = 2 \lambda_{\min}(-A_{02}\hat{S}) / \lambda_{\max}(A_{02})$ associated with the SPD
stiff symmetrizer $A_{02}$ and SPD damping matrix $-A_{02}\hat{S}$. -/
noncomputable def dampingConst {r : ℕ} (hr_pos : 0 < r) {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ}
    (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef) : ℝ :=
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  2 * hM.isHermitian.minEigenvalue / hA₀₂.isHermitian.maxEigenvalue

theorem dampingConst_def {r : ℕ} (hr_pos : 0 < r) [Nonempty (Fin r)]
    {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ} (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef) :
    dampingConst hr_pos hA₀₂ hM =
      2 * hM.isHermitian.minEigenvalue / hA₀₂.isHermitian.maxEigenvalue := by rfl

/-- The canonical damping constant $\delta_0$ is strictly positive. -/
theorem dampingConst_pos {r : ℕ} (hr_pos : 0 < r) {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ}
    (hA₀₂ : A₀₂.PosDef) (hM : (-(A₀₂ * S_hat)).PosDef) :
    0 < dampingConst hr_pos hA₀₂ hM := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  rw [dampingConst_def]
  exact div_pos (mul_pos zero_lt_two hM.minEigenvalue_pos)
    (hA₀₂.minEigenvalue_pos.trans_le hA₀₂.isHermitian.minEigenvalue_le_maxEigenvalue)

end StructuralStabilityDefs

end Papers.arxiv_2310_05342
