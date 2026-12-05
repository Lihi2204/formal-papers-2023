module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Porumbel, "Semidefinite Programming
   by Projective Cutting Planes", arXiv:2311.09365 (v1), https://arxiv.org/abs/2311.09365.
   Original paper copyright (c) 2023 Daniel Porumbel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2311_09365.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Congruence, Column-Image, and Block-Matrix Definitions

This module defines column-image inclusion, rectangular congruent matrix expansions, horizontal
block concatenation `[K  N]`, and the reduced `(c ⊕ m) × (c ⊕ m)` projection block matrices from
Daniel Porumbel, *Semidefinite Programming by Projective Cutting Planes* (`arXiv:2311.09365v1`,
Section 3), inside `namespace Papers.arxiv_2311_09365`.

In Property 2, `IsCongruentExpansion` imposes `Function.Injective
M.mulVec` without restricting `r < n'` so that square congruence in Case A and rectangular
congruence in Cases B–D share a single predicate. In `\eqref{eqinner2}`, the upper-right block of
`D_{c+m}` is printed as `G` rather than `G^⊤`; `projBlockD` uses `Gᵀ` matching
`\eqref{decompd}`–`\eqref{decompd2}`.

## Main declarations

* `Papers.arxiv_2311_09365.InColumnImage`: column-space inclusion `range D ≤ range X`.
* `Papers.arxiv_2311_09365.IsCongruentExpansion`: full-column-rank congruence `X' = M X Mᵀ`.
* `Papers.arxiv_2311_09365.colConcat`: horizontal block concatenation `[K  N]`.
* `Papers.arxiv_2311_09365.projBlockX`, `Papers.arxiv_2311_09365.projBlockD`: reduced
  `(c ⊕ m) × (c ⊕ m)` projection block matrices `X_{c+m}` and `D_{c+m}`.

## Source correspondence

* Section 3, Property 1: `InColumnImage`.
* Section 3, Property 2: `IsCongruentExpansion`.
* Section 3, `\eqref{decompx}`, `\eqref{decompd}`, `\eqref{decompd2}`, `\eqref{eqinner}`,
  `\eqref{eqinner2}`: `colConcat`, `projBlockX`, `projBlockD`,
  `colConcat_mul_projBlockX_mul_transpose`, `colConcat_mul_projBlockD_mul_transpose`,
  `projBlockX_add_smul_projBlockD`, `projBlockX_add_smul_projBlockD_zero`.

## Formalization Notes

None in the definitions of this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_09365

open Matrix

section Decompositions

variable {n r n' c m p q : Type*}

/-- `D` belongs to the column image of `X` if `range D.mulVecLin ≤ range X.mulVecLin`. -/
def InColumnImage [Fintype n] (X D : Matrix n n ℝ) : Prop :=
  LinearMap.range D.mulVecLin ≤ LinearMap.range X.mulVecLin

theorem inColumnImage_def [Fintype n] (X D : Matrix n n ℝ) :
    InColumnImage X D = (LinearMap.range D.mulVecLin ≤ LinearMap.range X.mulVecLin) := rfl

/-- Explicit vector characterization of `InColumnImage`: every `D *ᵥ v` lies in the image of
`X *ᵥ ·`. -/
theorem inColumnImage_iff [Fintype n] {X D : Matrix n n ℝ} :
    InColumnImage X D ↔ ∀ v : n → ℝ, ∃ u : n → ℝ, X *ᵥ u = D *ᵥ v := by
  rw [inColumnImage_def]
  constructor
  · intro h v
    exact LinearMap.mem_range.mp (h (LinearMap.mem_range_self D.mulVecLin v))
  · rintro h _ ⟨v, rfl⟩
    exact h v

/-- `X' : Matrix n' n' ℝ` is a congruent expansion of `X : Matrix r r ℝ` if `X' = M * X * Mᵀ` for
some `M : Matrix n' r ℝ` whose column linear map `M.mulVec` is injective. -/
def IsCongruentExpansion [Fintype r] (X : Matrix r r ℝ) (X' : Matrix n' n' ℝ) : Prop :=
  ∃ M : Matrix n' r ℝ, Function.Injective M.mulVec ∧ X' = M * X * Mᵀ

theorem isCongruentExpansion_def [Fintype r] (X : Matrix r r ℝ) (X' : Matrix n' n' ℝ) :
    IsCongruentExpansion X X' =
      (∃ M : Matrix n' r ℝ, Function.Injective M.mulVec ∧ X' = M * X * Mᵀ) := rfl

theorem isCongruentExpansion_iff [Fintype r] {X : Matrix r r ℝ} {X' : Matrix n' n' ℝ} :
    IsCongruentExpansion X X' ↔
      ∃ M : Matrix n' r ℝ, Function.Injective M.mulVec ∧ X' = M * X * Mᵀ := Iff.rfl

/-- Horizontal concatenation `[K  N] : Matrix n (c ⊕ m) ℝ` of two matrices sharing row index `n`. -/
def colConcat (K : Matrix n c ℝ) (N : Matrix n m ℝ) : Matrix n (c ⊕ m) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (K i) (N i) j

theorem colConcat_def (K : Matrix n c ℝ) (N : Matrix n m ℝ) :
    colConcat K N = Matrix.of fun i j ↦ Sum.elim (K i) (N i) j := rfl

@[simp, grind =]
theorem colConcat_apply_inl (K : Matrix n c ℝ) (N : Matrix n m ℝ) (i : n) (j : c) :
    colConcat K N i (Sum.inl j) = K i j := rfl

@[simp, grind =]
theorem colConcat_apply_inr (K : Matrix n c ℝ) (N : Matrix n m ℝ) (i : n) (j : m) :
    colConcat K N i (Sum.inr j) = N i j := rfl

/-- Action of `colConcat K N` on a block vector `w : c ⊕ m → ℝ`. -/
theorem colConcat_mulVec [Fintype c] [Fintype m] (K : Matrix n c ℝ) (N : Matrix n m ℝ)
    (w : c ⊕ m → ℝ) :
    colConcat K N *ᵥ w = K *ᵥ (w ∘ Sum.inl) + N *ᵥ (w ∘ Sum.inr) := by
  ext i
  simp [mulVec, dotProduct]

@[simp, grind =]
theorem transpose_colConcat_mulVec_inl [Fintype n] (K : Matrix n c ℝ) (N : Matrix n m ℝ)
    (v : n → ℝ) (j : c) :
    ((colConcat K N)ᵀ *ᵥ v) (Sum.inl j) = (Kᵀ *ᵥ v) j := by
  simp [mulVec, dotProduct]

@[simp, grind =]
theorem transpose_colConcat_mulVec_inr [Fintype n] (K : Matrix n c ℝ) (N : Matrix n m ℝ)
    (v : n → ℝ) (j : m) :
    ((colConcat K N)ᵀ *ᵥ v) (Sum.inr j) = (Nᵀ *ᵥ v) j := by
  simp [mulVec, dotProduct]

/-- Full block-vector decomposition of `(colConcat K N)ᵀ *ᵥ v`. -/
theorem transpose_colConcat_mulVec [Fintype n] (K : Matrix n c ℝ) (N : Matrix n m ℝ)
    (v : n → ℝ) :
    (colConcat K N)ᵀ *ᵥ v = Sum.elim (Kᵀ *ᵥ v) (Nᵀ *ᵥ v) := by
  ext (j | j) <;> simp

/-- Product of `colConcat` with the transpose of another `colConcat`. -/
theorem colConcat_mul_transpose [Fintype c] [Fintype m] (K₁ K₂ : Matrix n c ℝ)
    (N₁ N₂ : Matrix n m ℝ) :
    colConcat K₁ N₁ * (colConcat K₂ N₂)ᵀ = K₁ * K₂ᵀ + N₁ * N₂ᵀ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Gram matrix `(colConcat K N)ᵀ * colConcat K N` written in `fromBlocks` form. -/
theorem transpose_colConcat_mul_colConcat [Fintype n] (K : Matrix n c ℝ) (N : Matrix n m ℝ) :
    (colConcat K N)ᵀ * colConcat K N = Matrix.fromBlocks (Kᵀ * K) (Kᵀ * N) (Nᵀ * K) (Nᵀ * N) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

/-- When `K.mulVec` is injective, `Nᵀ * N = 1`, and `Kᵀ * N = 0`, `(colConcat K N).mulVec` is
injective. -/
theorem mulVec_injective_colConcat [Fintype n] [Fintype c] [Fintype m] [DecidableEq m]
    {K : Matrix n c ℝ} {N : Matrix n m ℝ} (hK : Function.Injective K.mulVec)
    (hN : Nᵀ * N = 1) (horth : Kᵀ * N = 0) : Function.Injective (colConcat K N).mulVec := by
  intro u v huv
  have hzero : colConcat K N *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  rw [colConcat_mulVec] at hzero
  have hNtK : Nᵀ * K = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have hw2 : (u - v) ∘ Sum.inr = 0 := by
    have hmul := congrArg (Nᵀ *ᵥ ·) hzero
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hNtK, hN, zero_mulVec, zero_add,
      one_mulVec, mulVec_zero] at hmul
    exact hmul
  have hw1 : (u - v) ∘ Sum.inl = 0 := by
    rw [hw2, mulVec_zero, add_zero] at hzero
    exact hK (by simpa using hzero)
  have hsub : u - v = 0 := by
    ext (i | i)
    · exact congrFun hw1 i
    · exact congrFun hw2 i
  exact sub_eq_zero.mp hsub

/-- Right-multiplication of `colConcat K N` by `Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂`. -/
theorem colConcat_mul_fromBlocks [Fintype c] [Fintype m] (K : Matrix n c ℝ) (N : Matrix n m ℝ)
    (B₁₁ : Matrix c p ℝ) (B₁₂ : Matrix c q ℝ) (B₂₁ : Matrix m p ℝ) (B₂₂ : Matrix m q ℝ) :
    colConcat K N * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      colConcat (K * B₁₁ + N * B₂₁) (K * B₁₂ + N * B₂₂) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

/-- Congruence product `colConcat K N * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ * (colConcat K N)ᵀ`. -/
theorem colConcat_mul_fromBlocks_mul_transpose [Fintype c] [Fintype m]
    (K : Matrix n c ℝ) (N : Matrix n m ℝ)
    (B₁₁ : Matrix c c ℝ) (B₁₂ : Matrix c m ℝ) (B₂₁ : Matrix m c ℝ) (B₂₂ : Matrix m m ℝ) :
    colConcat K N * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ * (colConcat K N)ᵀ =
      K * B₁₁ * Kᵀ + N * B₂₂ * Nᵀ + K * B₁₂ * Nᵀ + N * B₂₁ * Kᵀ := by
  rw [colConcat_mul_fromBlocks, colConcat_mul_transpose, Matrix.add_mul, Matrix.add_mul]
  abel

/-- The reduced `(c ⊕ m) × (c ⊕ m)` base block matrix `fromBlocks 1 0 0 0`. -/
def projBlockX (c m : Type*) [DecidableEq c] : Matrix (c ⊕ m) (c ⊕ m) ℝ :=
  Matrix.fromBlocks 1 0 0 0

theorem projBlockX_def (c m : Type*) [DecidableEq c] :
    projBlockX c m = Matrix.fromBlocks 1 0 0 0 := rfl

@[simp]
theorem projBlockX_inl_inl [DecidableEq c] (i j : c) :
    projBlockX c m (Sum.inl i) (Sum.inl j) = (1 : Matrix c c ℝ) i j := rfl

@[simp]
theorem projBlockX_inl_inr [DecidableEq c] (i : c) (j : m) :
    projBlockX c m (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp]
theorem projBlockX_inr_inl [DecidableEq c] (i : m) (j : c) :
    projBlockX c m (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp]
theorem projBlockX_inr_inr [DecidableEq c] (i j : m) :
    projBlockX c m (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- `projBlockX c m` is symmetric. -/
theorem isSymm_projBlockX (c m : Type*) [DecidableEq c] : (projBlockX c m).IsSymm :=
  IsSymm.fromBlocks isSymm_one transpose_zero isSymm_zero

/-- `projBlockX c m` is Hermitian. -/
theorem isHermitian_projBlockX (c m : Type*) [DecidableEq c] : (projBlockX c m).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_projBlockX c m)

/-- `projBlockX c m` is positive semidefinite. -/
theorem posSemidef_projBlockX (c m : Type*) [DecidableEq c] : (projBlockX c m).PosSemidef := by
  classical
  have hdiag : projBlockX c m = diagonal (Sum.elim (1 : c → ℝ) (0 : m → ℝ)) := by
    ext (i | i) (j | j) <;> simp [projBlockX, Matrix.one_apply, diagonal]
  rw [hdiag]
  refine PosSemidef.diagonal ?_
  rintro (i | j) <;> simp

/-- Congruence of `projBlockX c m` by `colConcat K N` recovers `K * Kᵀ`. -/
theorem colConcat_mul_projBlockX_mul_transpose [Fintype c] [DecidableEq c] [Fintype m]
    (K : Matrix n c ℝ) (N : Matrix n m ℝ) :
    colConcat K N * projBlockX c m * (colConcat K N)ᵀ = K * Kᵀ := by
  rw [projBlockX_def, colConcat_mul_fromBlocks_mul_transpose]
  simp

/-- The reduced `(c ⊕ m) × (c ⊕ m)` direction block matrix `fromBlocks F Gᵀ G E`. -/
def projBlockD (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ) :
    Matrix (c ⊕ m) (c ⊕ m) ℝ :=
  Matrix.fromBlocks F Gᵀ G E

theorem projBlockD_def (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ) :
    projBlockD F G E = Matrix.fromBlocks F Gᵀ G E := rfl

@[simp]
theorem projBlockD_inl_inl (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ) (i j : c) :
    projBlockD F G E (Sum.inl i) (Sum.inl j) = F i j := rfl

@[simp]
theorem projBlockD_inl_inr (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ)
    (i : c) (j : m) :
    projBlockD F G E (Sum.inl i) (Sum.inr j) = G j i := rfl

@[simp]
theorem projBlockD_inr_inl (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ)
    (i : m) (j : c) :
    projBlockD F G E (Sum.inr i) (Sum.inl j) = G i j := rfl

@[simp]
theorem projBlockD_inr_inr (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ) (i j : m) :
    projBlockD F G E (Sum.inr i) (Sum.inr j) = E i j := rfl

/-- `projBlockD F G E` is symmetric iff both `F` and `E` are symmetric. -/
theorem isSymm_projBlockD_iff {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ} :
    (projBlockD F G E).IsSymm ↔ F.IsSymm ∧ E.IsSymm := by
  rw [projBlockD_def, isSymm_fromBlocks_iff]
  simp

/-- `projBlockD F G E` is Hermitian iff both `F` and `E` are Hermitian. -/
theorem isHermitian_projBlockD_iff {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ} :
    (projBlockD F G E).IsHermitian ↔ F.IsHermitian ∧ E.IsHermitian := by
  simp [isHermitian_iff_isSymm, isSymm_projBlockD_iff]

/-- Congruence of `projBlockD F G E` by `colConcat K N` expands into the four-term core/active
decomposition `K * F * Kᵀ + N * E * Nᵀ + K * Gᵀ * Nᵀ + N * G * Kᵀ`. -/
theorem colConcat_mul_projBlockD_mul_transpose [Fintype c] [Fintype m]
    (K : Matrix n c ℝ) (N : Matrix n m ℝ)
    (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ) :
    colConcat K N * projBlockD F G E * (colConcat K N)ᵀ =
      K * F * Kᵀ + N * E * Nᵀ + K * Gᵀ * Nᵀ + N * G * Kᵀ := by
  rw [projBlockD_def, colConcat_mul_fromBlocks_mul_transpose]

/-- Block-matrix formula for the reduced pencil `projBlockX c m + t • projBlockD F G E`. -/
theorem projBlockX_add_smul_projBlockD [DecidableEq c] (t : ℝ) (F : Matrix c c ℝ)
    (G : Matrix m c ℝ) (E : Matrix m m ℝ) :
    projBlockX c m + t • projBlockD F G E =
      Matrix.fromBlocks (1 + t • F) (t • Gᵀ) (t • G) (t • E) := by
  rw [projBlockX_def, projBlockD_def, fromBlocks_smul, fromBlocks_add]
  simp

/-- Block-diagonal specialization of `projBlockX c m + t • projBlockD F 0 E` when `G = 0`. -/
theorem projBlockX_add_smul_projBlockD_zero [DecidableEq c] (t : ℝ) (F : Matrix c c ℝ)
    (E : Matrix m m ℝ) :
    projBlockX c m + t • projBlockD F 0 E =
      Matrix.fromBlocks (1 + t • F) 0 0 (t • E) := by
  rw [projBlockX_add_smul_projBlockD]
  simp

end Decompositions

end Papers.arxiv_2311_09365
