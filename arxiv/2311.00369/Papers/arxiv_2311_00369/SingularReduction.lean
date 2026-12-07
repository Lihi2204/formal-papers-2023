module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Victor Galvão da Mata, Anders Hansson,
   Martin S. Andersen, "Direct System Identification of Dynamical Networks with Partial
   Measurements: a Maximum Likelihood Approach", arXiv:2311.00369 (v3),
   https://arxiv.org/abs/2311.00369, DOI: https://doi.org/10.23919/ECC64448.2024.10590797.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockSVD
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Singular Gaussian Reduction via Block Singular Value Decomposition

This module formalizes the reduction of a singular linear-Gaussian model
`A x + b = [e; 0]` with full row-rank `A` and partitioned observed/missing coordinates
`x = [xₒ; xₘ]` to a nonsingular reduced linear-Gaussian system `Φ [x̄ₒ₂; x̄ₘ₂] + Γ = e`
via two orthogonal block compressions (block SVDs of `A₂ₘ` and `Ā₂ₒ₂`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2311_00369

private lemma isUnit_of_left_inv {α : Type*} [Fintype α] [DecidableEq α]
    {M B : Matrix α α ℝ} (h : B * M = 1) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : B.det * M.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  exact right_ne_zero_of_mul_eq_one hdet

private lemma isUnit_of_right_inv {α : Type*} [Fintype α] [DecidableEq α]
    {M B : Matrix α α ℝ} (h : M * B = 1) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : M.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

/-! ### Orthogonal Block Partitions -/

/-- Orthogonal block decomposition `U = [U₁ U₂]` of `ℝᵐ` into complementary orthonormal column
frames of widths `r₁` and `r₂`. -/
structure OrthogonalBlockSplit (m r₁ r₂ : ℕ) where
  /-- First orthonormal column block (`m × r₁`). -/
  U₁ : Matrix (Fin m) (Fin r₁) ℝ
  /-- Second orthonormal column block (`m × r₂`). -/
  U₂ : Matrix (Fin m) (Fin r₂) ℝ
  /-- Orthonormality of the first block: `U₁ᵀ U₁ = I`. -/
  transpose_mul_self₁ : U₁ᵀ * U₁ = 1
  /-- Orthonormality of the second block: `U₂ᵀ U₂ = I`. -/
  transpose_mul_self₂ : U₂ᵀ * U₂ = 1
  /-- Orthogonality between blocks: `U₁ᵀ U₂ = 0`. -/
  transpose_mul_other₁₂ : U₁ᵀ * U₂ = 0
  /-- Orthogonality between blocks: `U₂ᵀ U₁ = 0`. -/
  transpose_mul_other₂₁ : U₂ᵀ * U₁ = 0
  /-- Completeness relation: `U₁ U₁ᵀ + U₂ U₂ᵀ = I`. -/
  mul_transpose_add : U₁ * U₁ᵀ + U₂ * U₂ᵀ = 1

section OrthogonalSplitAPI

variable {m r₁ r₂ : ℕ} (U : OrthogonalBlockSplit m r₁ r₂)

/-- Reconstruction of a vector `x ∈ ℝᵐ` from its orthogonal block projections `U₁ᵀ x` and
`U₂ᵀ x`. -/
theorem OrthogonalBlockSplit.mulVec_reconstruct (x : Fin m → ℝ) :
    U.U₁ *ᵥ (U.U₁ᵀ *ᵥ x) + U.U₂ *ᵥ (U.U₂ᵀ *ᵥ x) = x := by
  calc U.U₁ *ᵥ (U.U₁ᵀ *ᵥ x) + U.U₂ *ᵥ (U.U₂ᵀ *ᵥ x)
      = (U.U₁ * U.U₁ᵀ + U.U₂ * U.U₂ᵀ) *ᵥ x := by
          rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = x := by rw [U.mul_transpose_add, Matrix.one_mulVec]

/-- Vanishing of a vector `x ∈ ℝᵐ` is equivalent to vanishing of both block projections
`U₁ᵀ x` and `U₂ᵀ x`. -/
theorem OrthogonalBlockSplit.mulVec_eq_zero_iff (x : Fin m → ℝ) :
    U.U₁ᵀ *ᵥ x = 0 ∧ U.U₂ᵀ *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun hx ↦ by simp [hx]⟩
  rw [← U.mulVec_reconstruct x, h₁, h₂, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Surjectivity of the orthogonal projection map `x ↦ (U₁ᵀ x, U₂ᵀ x)`. -/
theorem OrthogonalBlockSplit.exists_mulVec_of_proj (y₁ : Fin r₁ → ℝ) (y₂ : Fin r₂ → ℝ) :
    ∃ x : Fin m → ℝ, U.U₁ᵀ *ᵥ x = y₁ ∧ U.U₂ᵀ *ᵥ x = y₂ := by
  refine ⟨U.U₁ *ᵥ y₁ + U.U₂ *ᵥ y₂, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      U.transpose_mul_self₁, U.transpose_mul_other₁₂, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero]
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      U.transpose_mul_other₂₁, U.transpose_mul_self₂, Matrix.zero_mulVec, Matrix.one_mulVec,
      zero_add]

/-- If `M U₂ = 0`, then `M` factors through `U₁` as `M = M U₁ U₁ᵀ`. -/
theorem OrthogonalBlockSplit.eq_mul_mul_transpose_of_mul_eq_zero {k : ℕ}
    {M : Matrix (Fin k) (Fin m) ℝ} (hM : M * U.U₂ = 0) :
    M = M * U.U₁ * U.U₁ᵀ := by
  calc M = M * (U.U₁ * U.U₁ᵀ + U.U₂ * U.U₂ᵀ) := by rw [U.mul_transpose_add, Matrix.mul_one]
    _ = M * U.U₁ * U.U₁ᵀ + (M * U.U₂) * U.U₂ᵀ := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = M * U.U₁ * U.U₁ᵀ := by rw [hM, Matrix.zero_mul, add_zero]

/-- When the complementary block has width `0`, the first block `U₁` is square invertible. -/
theorem OrthogonalBlockSplit.isUnit_U₁_of_zero {r : ℕ} (W : OrthogonalBlockSplit r r 0) :
    IsUnit W.U₁ :=
  isUnit_of_left_inv W.transpose_mul_self₁

/-- Induces an `OrthogonalBlockSplit` from an orthogonal matrix `U₀` and index equivalence
`eRow : Fin r₁ ⊕ Fin r₂ ≃ Fin m`. -/
@[expose] def OrthogonalBlockSplit.ofRowEquiv (eRow : Fin r₁ ⊕ Fin r₂ ≃ Fin m)
    {U₀ : Matrix (Fin m) (Fin m) ℝ} (hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    OrthogonalBlockSplit m r₁ r₂ where
  U₁ := Matrix.colBlockLeft eRow U₀
  U₂ := Matrix.colBlockRight eRow U₀
  transpose_mul_self₁ := by
    have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU₀
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.colBlockLeft_apply]
    have hentry := congrFun (congrFun horth (eRow (Sum.inl i))) (eRow (Sum.inl j))
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry
  transpose_mul_self₂ := by
    have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU₀
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.colBlockRight_apply]
    have hentry := congrFun (congrFun horth (eRow (Sum.inr i))) (eRow (Sum.inr j))
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry
  transpose_mul_other₁₂ := by
    have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU₀
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.colBlockLeft_apply,
      Matrix.colBlockRight_apply, Matrix.zero_apply]
    have hentry := congrFun (congrFun horth (eRow (Sum.inl i))) (eRow (Sum.inr j))
    have hne : eRow (Sum.inl i) ≠ eRow (Sum.inr j) :=
      fun h ↦ Sum.inl_ne_inr (eRow.injective h)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne] using hentry
  transpose_mul_other₂₁ := by
    have horth := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU₀
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.colBlockLeft_apply,
      Matrix.colBlockRight_apply, Matrix.zero_apply]
    have hentry := congrFun (congrFun horth (eRow (Sum.inr i))) (eRow (Sum.inl j))
    have hne : eRow (Sum.inr i) ≠ eRow (Sum.inl j) :=
      fun h ↦ Sum.inr_ne_inl (eRow.injective h)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne] using hentry
  mul_transpose_add := by
    have horth := (Matrix.mem_orthogonalGroup_iff _ _).mp hU₀
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.colBlockLeft_apply, Matrix.colBlockRight_apply]
    have hsum : (∑ a : Fin r₁, U₀ i (eRow (Sum.inl a)) * U₀ j (eRow (Sum.inl a))) +
        (∑ b : Fin r₂, U₀ i (eRow (Sum.inr b)) * U₀ j (eRow (Sum.inr b))) =
        ∑ k : Fin m, U₀ i k * U₀ j k := by
      rw [← eRow.sum_comp (fun k ↦ U₀ i k * U₀ j k), Fintype.sum_sum_type]
    rw [hsum]
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun horth i) j

@[simp]
theorem OrthogonalBlockSplit.ofRowEquiv_U₁ (eRow : Fin r₁ ⊕ Fin r₂ ≃ Fin m)
    {U₀ : Matrix (Fin m) (Fin m) ℝ} (hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (OrthogonalBlockSplit.ofRowEquiv eRow hU₀).U₁ = Matrix.colBlockLeft eRow U₀ := rfl

@[simp]
theorem OrthogonalBlockSplit.ofRowEquiv_U₂ (eRow : Fin r₁ ⊕ Fin r₂ ≃ Fin m)
    {U₀ : Matrix (Fin m) (Fin m) ℝ} (hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (OrthogonalBlockSplit.ofRowEquiv eRow hU₀).U₂ = Matrix.colBlockRight eRow U₀ := rfl

end OrthogonalSplitAPI

/-- Every `Matrix.IsBlockSVD` induces an orthogonal block decomposition `M = U₁ * diagonal d * V₁ᵀ`
with invertible diagonal core `diagonal d`. -/
theorem isUnit_diagonal_and_eq_orth_of_isBlockSVD {m n r₁ r₂ c₂ : ℕ}
    {eRow : Fin r₁ ⊕ Fin r₂ ≃ Fin m} {eCol : Fin r₁ ⊕ Fin c₂ ≃ Fin n}
    {M : Matrix (Fin m) (Fin n) ℝ} {U₀ : Matrix (Fin m) (Fin m) ℝ}
    {d : Fin r₁ → ℝ} {V₀ : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsBlockSVD eRow eCol M U₀ d V₀) :
    M = (OrthogonalBlockSplit.ofRowEquiv eRow h.mem_orthogonalGroup_left).U₁ *
        Matrix.diagonal d *
        (OrthogonalBlockSplit.ofRowEquiv eCol h.mem_orthogonalGroup_right).U₁ᵀ ∧
      IsUnit (Matrix.diagonal d) := by
  refine ⟨?_, ?_⟩
  · have hsum := Matrix.blockReconstruct_eq_sum eCol eRow V₀ U₀ (Matrix.diagonal d) 0 0 0
    rw [Matrix.blockReconstruct_def] at hsum
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hsum
    calc M = U₀ * (Matrix.reindex eRow eCol) (Matrix.fromBlocks (Matrix.diagonal d) 0 0 0) * V₀ᵀ :=
          h.eq_mul
      _ = _ := hsum
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (h.pos i).ne')

/-- Every real matrix `M : Matrix (Fin m) (Fin n) ℝ` admits complementary orthogonal block splits
`U` and `V` of rank `r₁ = M.rank` and an invertible `r₁ × r₁` matrix `Sigma1` such that
`M = U₁ * Sigma1 * V₁ᵀ`. -/
theorem exists_orthogonalBlockSplit_svd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : OrthogonalBlockSplit m M.rank (m - M.rank))
      (V : OrthogonalBlockSplit n M.rank (n - M.rank))
      (Sigma1 : Matrix (Fin M.rank) (Fin M.rank) ℝ),
      IsUnit Sigma1 ∧ M = U.U₁ * Sigma1 * V.U₁ᵀ := by
  obtain ⟨eRow, eCol, U₀, d, V₀, hsvd⟩ := Matrix.exists_isBlockSVD M
  obtain ⟨hM, hSigma⟩ := isUnit_diagonal_and_eq_orth_of_isBlockSVD hsvd
  let eRow' : Fin M.rank ⊕ Fin (m - M.rank) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl _)
      (finCongr (by simp : m - M.rank = Fintype.card (Fin m) - M.rank))).trans eRow
  let eCol' : Fin M.rank ⊕ Fin (n - M.rank) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _)
      (finCongr (by simp : n - M.rank = Fintype.card (Fin n) - M.rank))).trans eCol
  refine ⟨OrthogonalBlockSplit.ofRowEquiv eRow' hsvd.mem_orthogonalGroup_left,
    OrthogonalBlockSplit.ofRowEquiv eCol' hsvd.mem_orthogonalGroup_right,
    Matrix.diagonal d, hSigma, ?_⟩
  calc M = (OrthogonalBlockSplit.ofRowEquiv eRow hsvd.mem_orthogonalGroup_left).U₁ *
        Matrix.diagonal d *
        (OrthogonalBlockSplit.ofRowEquiv eCol hsvd.mem_orthogonalGroup_right).U₁ᵀ := hM
    _ = _ := rfl

/-! ### Singular Linear-Gaussian Model and Step 1 Elimination -/

/-- Singular linear-Gaussian system `A x + b = [e; 0]` partitioned into stochastic (`m₁`) and
deterministic (`m₂`) equations and into observed (`nₒ`) and missing (`nₘ`) variables, with
full row-rank system matrix `A`. -/
structure SingularLinearSystem (m₁ m₂ nₒ nₘ : ℕ) where
  /-- Stochastic-observed block `A₁ₒ`. -/
  A₁ₒ : Matrix (Fin m₁) (Fin nₒ) ℝ
  /-- Stochastic-missing block `A₁ₘ`. -/
  A₁ₘ : Matrix (Fin m₁) (Fin nₘ) ℝ
  /-- Deterministic-observed block `A₂ₒ`. -/
  A₂ₒ : Matrix (Fin m₂) (Fin nₒ) ℝ
  /-- Deterministic-missing block `A₂ₘ`. -/
  A₂ₘ : Matrix (Fin m₂) (Fin nₘ) ℝ
  /-- Stochastic affine offset `b₁`. -/
  b₁ : Fin m₁ → ℝ
  /-- Deterministic affine offset `b₂`. -/
  b₂ : Fin m₂ → ℝ
  /-- Full row-rank assumption `rank(A) = m₁ + m₂`. -/
  fullRowRank : (Matrix.fromBlocks A₁ₒ A₁ₘ A₂ₒ A₂ₘ).rank = m₁ + m₂

section SingularSystemDefs

variable {m₁ m₂ nₒ nₘ : ℕ} (S : SingularLinearSystem m₁ m₂ nₒ nₘ)

/-- Assembled block system matrix `A = [A₁ₒ A₁ₘ; A₂ₒ A₂ₘ]`. -/
@[expose] def SingularLinearSystem.matrix : Matrix (Fin m₁ ⊕ Fin m₂) (Fin nₒ ⊕ Fin nₘ) ℝ :=
  Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ

theorem SingularLinearSystem.matrix_def :
    S.matrix = Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ := rfl

/-- Assembled affine offset vector `b = [b₁; b₂]`. -/
@[expose] def SingularLinearSystem.rhs : Fin m₁ ⊕ Fin m₂ → ℝ :=
  Sum.elim S.b₁ S.b₂

theorem SingularLinearSystem.rhs_def :
    S.rhs = Sum.elim S.b₁ S.b₂ := rfl

/-- Solution relation `A [xₒ; xₘ] + b = [e; 0]`. -/
@[expose] def SingularLinearSystem.IsSolution
    (xₒ : Fin nₒ → ℝ) (xₘ : Fin nₘ → ℝ) (e : Fin m₁ → ℝ) : Prop :=
  S.matrix *ᵥ Sum.elim xₒ xₘ + S.rhs = Sum.elim e 0

theorem SingularLinearSystem.isSolution_def (xₒ : Fin nₒ → ℝ) (xₘ : Fin nₘ → ℝ) (e : Fin m₁ → ℝ) :
    S.IsSolution xₒ xₘ e ↔
      Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ *ᵥ Sum.elim xₒ xₘ + Sum.elim S.b₁ S.b₂ =
        Sum.elim e 0 := Iff.rfl

@[simp]
theorem SingularLinearSystem.isSolution_iff (xₒ : Fin nₒ → ℝ) (xₘ : Fin nₘ → ℝ) (e : Fin m₁ → ℝ) :
    S.IsSolution xₒ xₘ e ↔
      (S.A₁ₒ *ᵥ xₒ + S.A₁ₘ *ᵥ xₘ + S.b₁ = e) ∧ (S.A₂ₒ *ᵥ xₒ + S.A₂ₘ *ᵥ xₘ + S.b₂ = 0) := by
  rw [SingularLinearSystem.isSolution_def, Matrix.fromBlocks_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · exact congrFun h1 i
    · exact congrFun h2 i

end SingularSystemDefs

section Step1Defs

variable {m₁ m₂ nₒ nₘ r₁ r₂ c₂ : ℕ}

/-- Transformed deterministic-observed block `Ā₂ₒ₁ = U₁ᵀ A₂ₒ`. -/
@[expose] def SingularLinearSystem.Abar₂ₒ₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : Matrix (Fin r₁) (Fin nₒ) ℝ := U.U₁ᵀ * S.A₂ₒ
theorem SingularLinearSystem.Abar₂ₒ₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : S.Abar₂ₒ₁ U = U.U₁ᵀ * S.A₂ₒ := rfl

/-- Transformed deterministic-observed block `Ā₂ₒ₂ = U₂ᵀ A₂ₒ`. -/
@[expose] def SingularLinearSystem.Abar₂ₒ₂ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : Matrix (Fin r₂) (Fin nₒ) ℝ := U.U₂ᵀ * S.A₂ₒ
theorem SingularLinearSystem.Abar₂ₒ₂_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : S.Abar₂ₒ₂ U = U.U₂ᵀ * S.A₂ₒ := rfl

/-- Transformed stochastic-missing block `Ā₁ₘ₁ = A₁ₘ V₁`. -/
@[expose] def SingularLinearSystem.Abar₁ₘ₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (V : OrthogonalBlockSplit nₘ r₁ c₂) : Matrix (Fin m₁) (Fin r₁) ℝ := S.A₁ₘ * V.U₁
theorem SingularLinearSystem.Abar₁ₘ₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (V : OrthogonalBlockSplit nₘ r₁ c₂) : S.Abar₁ₘ₁ V = S.A₁ₘ * V.U₁ := rfl

/-- Transformed stochastic-missing block `Ā₁ₘ₂ = A₁ₘ V₂`. -/
@[expose] def SingularLinearSystem.Abar₁ₘ₂ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (V : OrthogonalBlockSplit nₘ r₁ c₂) : Matrix (Fin m₁) (Fin c₂) ℝ := S.A₁ₘ * V.U₂
theorem SingularLinearSystem.Abar₁ₘ₂_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (V : OrthogonalBlockSplit nₘ r₁ c₂) : S.Abar₁ₘ₂ V = S.A₁ₘ * V.U₂ := rfl

/-- Transformed deterministic offset `b̄₂₁ = U₁ᵀ b₂`. -/
@[expose] def SingularLinearSystem.bbar₂₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : Fin r₁ → ℝ := U.U₁ᵀ *ᵥ S.b₂
theorem SingularLinearSystem.bbar₂₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : S.bbar₂₁ U = U.U₁ᵀ *ᵥ S.b₂ := rfl

/-- Transformed deterministic offset `b̄₂₂ = U₂ᵀ b₂`. -/
@[expose] def SingularLinearSystem.bbar₂₂ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : Fin r₂ → ℝ := U.U₂ᵀ *ᵥ S.b₂
theorem SingularLinearSystem.bbar₂₂_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) : S.bbar₂₂ U = U.U₂ᵀ *ᵥ S.b₂ := rfl

/-- Schur-complement block `Ā₁ₒ = A₁ₒ - Ā₁ₘ₁ Sigma1⁻¹ Ā₂ₒ₁` after pivoting on `Sigma1`. -/
@[expose] def SingularLinearSystem.Abar₁ₒ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) : Matrix (Fin m₁) (Fin nₒ) ℝ :=
  S.A₁ₒ - S.Abar₁ₘ₁ V * Sigma1⁻¹ * S.Abar₂ₒ₁ U
theorem SingularLinearSystem.Abar₁ₒ_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) :
    S.Abar₁ₒ U V Sigma1 = S.A₁ₒ - S.Abar₁ₘ₁ V * Sigma1⁻¹ * S.Abar₂ₒ₁ U := rfl

/-- Schur-complement offset `b̄₁ = b₁ - Ā₁ₘ₁ Sigma1⁻¹ b̄₂₁` after pivoting on `Sigma1`. -/
@[expose] def SingularLinearSystem.bbar₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) : Fin m₁ → ℝ :=
  S.b₁ - (S.Abar₁ₘ₁ V * Sigma1⁻¹) *ᵥ S.bbar₂₁ U
theorem SingularLinearSystem.bbar₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) :
    S.bbar₁ U V Sigma1 = S.b₁ - (S.Abar₁ₘ₁ V * Sigma1⁻¹) *ᵥ S.bbar₂₁ U := rfl

variable (S : SingularLinearSystem m₁ m₂ nₒ nₘ)

private lemma mulVec_orth_split {k n s₁ s₂ : ℕ} (M : Matrix (Fin k) (Fin n) ℝ)
    (W : OrthogonalBlockSplit n s₁ s₂) (x : Fin n → ℝ) :
    M *ᵥ x = (M * W.U₁) *ᵥ (W.U₁ᵀ *ᵥ x) + (M * W.U₂) *ᵥ (W.U₂ᵀ *ᵥ x) := by
  conv_lhs => rw [← W.mulVec_reconstruct x]
  rw [Matrix.mulVec_add]
  exact congrArg₂ (· + ·) (Matrix.mulVec_mulVec _ _ _) (Matrix.mulVec_mulVec _ _ _)

private lemma det_eq_iff_step1_det {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ) (xₒ : Fin nₒ → ℝ) (xₘ : Fin nₘ → ℝ) :
    (S.A₂ₒ *ᵥ xₒ + S.A₂ₘ *ᵥ xₘ + S.b₂ = 0) ↔
      (S.Abar₂ₒ₁ U *ᵥ xₒ + Sigma1 *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.bbar₂₁ U = 0) ∧
        (S.Abar₂ₒ₂ U *ᵥ xₒ + S.bbar₂₂ U = 0) := by
  rw [← U.mulVec_eq_zero_iff]
  have h1 : U.U₁ᵀ *ᵥ (S.A₂ₒ *ᵥ xₒ + S.A₂ₘ *ᵥ xₘ + S.b₂) =
      S.Abar₂ₒ₁ U *ᵥ xₒ + Sigma1 *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.bbar₂₁ U := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hA₂ₘ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, U.transpose_mul_self₁, Matrix.one_mul,
      Matrix.mulVec_mulVec]
    rfl
  have h2 : U.U₂ᵀ *ᵥ (S.A₂ₒ *ᵥ xₒ + S.A₂ₘ *ᵥ xₘ + S.b₂) =
      S.Abar₂ₒ₂ U *ᵥ xₒ + S.bbar₂₂ U := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hA₂ₘ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, U.transpose_mul_other₂₁,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mulVec, add_zero]
    rfl
  rw [h1, h2]

private lemma stoch_eq_iff_step1_stoch {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    (hSigma : IsUnit Sigma1) {xₒ : Fin nₒ → ℝ} {xₘ : Fin nₘ → ℝ}
    (hdet1 : S.Abar₂ₒ₁ U *ᵥ xₒ + Sigma1 *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.bbar₂₁ U = 0) (e : Fin m₁ → ℝ) :
    (S.A₁ₒ *ᵥ xₒ + S.A₁ₘ *ᵥ xₘ + S.b₁ = e) ↔
      (S.Abar₁ₒ U V Sigma1 *ᵥ xₒ + S.Abar₁ₘ₂ V *ᵥ (V.U₂ᵀ *ᵥ xₘ) + S.bbar₁ U V Sigma1 = e) := by
  have hxₘ : S.A₁ₘ *ᵥ xₘ =
      S.Abar₁ₘ₁ V *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.Abar₁ₘ₂ V *ᵥ (V.U₂ᵀ *ᵥ xₘ) :=
    mulVec_orth_split S.A₁ₘ V xₘ
  have hpivot : V.U₁ᵀ *ᵥ xₘ = -(Sigma1⁻¹ *ᵥ (S.Abar₂ₒ₁ U *ᵥ xₒ)) - Sigma1⁻¹ *ᵥ S.bbar₂₁ U := by
    have hSdet := (Matrix.isUnit_iff_isUnit_det Sigma1).mp hSigma
    have hmul := congrArg (Sigma1⁻¹ *ᵥ ·) hdet1
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    rw [Matrix.mulVec_mulVec]
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hdiff : S.A₁ₒ *ᵥ xₒ + S.A₁ₘ *ᵥ xₘ + S.b₁ =
      S.Abar₁ₒ U V Sigma1 *ᵥ xₒ + S.Abar₁ₘ₂ V *ᵥ (V.U₂ᵀ *ᵥ xₘ) + S.bbar₁ U V Sigma1 := by
    rw [hxₘ, hpivot, S.Abar₁ₒ_def, S.bbar₁_def, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [hdiff]

/-- **Step 1 equivalence (eqs. (5)–(6))**: given a rank-revealing orthogonal decomposition
`A₂ₘ = U₁ Sigma1 V₁ᵀ` with invertible `Sigma1`, pivoting on `Sigma1` transforms `A x + b = [e; 0]`
equivalently into the triangularized system with Schur complement `(Ā₁ₒ, b̄₁)`. -/
theorem step1_equivalence {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    (hSigma : IsUnit Sigma1) (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ)
    (xₒ : Fin nₒ → ℝ) (xₘ : Fin nₘ → ℝ) (e : Fin m₁ → ℝ) :
    (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ *ᵥ Sum.elim xₒ xₘ + Sum.elim S.b₁ S.b₂ =
        Sum.elim e 0) ↔
      (S.Abar₁ₒ U V Sigma1 *ᵥ xₒ + S.Abar₁ₘ₂ V *ᵥ (V.U₂ᵀ *ᵥ xₘ) + S.bbar₁ U V Sigma1 = e) ∧
        (S.Abar₂ₒ₁ U *ᵥ xₒ + Sigma1 *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.bbar₂₁ U = 0) ∧
        (S.Abar₂ₒ₂ U *ᵥ xₒ + S.bbar₂₂ U = 0) := by
  rw [← S.isSolution_def, S.isSolution_iff, det_eq_iff_step1_det S hA₂ₘ]
  constructor
  · rintro ⟨h1, h21, h22⟩
    exact ⟨(stoch_eq_iff_step1_stoch S hSigma h21 e).mp h1, h21, h22⟩
  · rintro ⟨h1, h21, h22⟩
    exact ⟨(stoch_eq_iff_step1_stoch S hSigma h21 e).mpr h1, h21, h22⟩

end Step1Defs

/-! ### Step 2: Full Row-Rank of `Ā₂ₒ₂` and Orthogonal Compression `W = [W₁ W₂]` -/

section Step2

variable {m₁ m₂ nₒ nₘ r₁ r₂ c₂ : ℕ} (S : SingularLinearSystem m₁ m₂ nₒ nₘ)

private lemma injective_transpose_mulVecLin_of_fullRowRank :
    Function.Injective (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ)ᵀ.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hrank : Module.finrank ℝ
      (LinearMap.range (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ)ᵀ.mulVecLin) = m₁ + m₂ := by
    change (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ)ᵀ.rank = m₁ + m₂
    rw [Matrix.rank_transpose, S.fullRowRank]
  have hsum := LinearMap.finrank_range_add_finrank_ker
    (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ)ᵀ.mulVecLin
  simp only [hrank, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hsum
  omega

/-- **Full row-rank of `Ā₂ₒ₂`**: full row-rank of `A` implies `rank(Ā₂ₒ₂) = r₂`. -/
theorem rank_Abar₂ₒ₂_eq {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ) :
    (S.Abar₂ₒ₂ U).rank = r₂ := by
  apply le_antisymm
  · simpa using (S.Abar₂ₒ₂ U).rank_le_card_height
  · have hinj : Function.Injective (S.Abar₂ₒ₂ U)ᵀ.mulVecLin := by
      intro y₁ y₂ hy
      rw [← sub_eq_zero] at hy ⊢
      rw [← map_sub] at hy
      set y : Fin r₂ → ℝ := y₁ - y₂
      have hyA₂ₒ : S.A₂ₒᵀ *ᵥ (U.U₂ *ᵥ y) = 0 := by
        have htr : (S.Abar₂ₒ₂ U)ᵀ = S.A₂ₒᵀ * U.U₂ := by
          rw [S.Abar₂ₒ₂_def, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [Matrix.mulVecLin_apply, htr, ← Matrix.mulVec_mulVec] at hy
        exact hy
      have hyA₂ₘ : S.A₂ₘᵀ *ᵥ (U.U₂ *ᵥ y) = 0 := by
        calc S.A₂ₘᵀ *ᵥ (U.U₂ *ᵥ y)
            = (V.U₁ * Sigma1ᵀ * U.U₁ᵀ) *ᵥ (U.U₂ *ᵥ y) := by
                rw [hA₂ₘ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                  ← Matrix.mul_assoc]
          _ = (V.U₁ * Sigma1ᵀ) *ᵥ ((U.U₁ᵀ * U.U₂) *ᵥ y) := by
                rw [← Matrix.mulVec_mulVec]
                exact congrArg ((V.U₁ * Sigma1ᵀ) *ᵥ ·) (Matrix.mulVec_mulVec _ _ _)
          _ = 0 := by
                rw [U.transpose_mul_other₁₂, Matrix.zero_mulVec, Matrix.mulVec_zero]
      have hfull : (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ)ᵀ.mulVecLin
          (Sum.elim 0 (U.U₂ *ᵥ y)) =
          (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ)ᵀ.mulVecLin 0 := by
        rw [map_zero, Matrix.mulVecLin_apply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
        ext (i | i) <;> simp [hyA₂ₒ, hyA₂ₘ]
      have hvec : Sum.elim (0 : Fin m₁ → ℝ) (U.U₂ *ᵥ y) = 0 :=
        injective_transpose_mulVecLin_of_fullRowRank S hfull
      have hUy : U.U₂ *ᵥ y = 0 := funext fun i ↦ congrFun hvec (Sum.inr i)
      calc y = (U.U₂ᵀ * U.U₂) *ᵥ y := by rw [U.transpose_mul_self₂, Matrix.one_mulVec]
        _ = U.U₂ᵀ *ᵥ (U.U₂ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hUy, Matrix.mulVec_zero]
    have hcard : r₂ = (S.Abar₂ₒ₂ U).rank := by
      calc r₂ = Module.finrank ℝ (Fin r₂ → ℝ) := by simp
        _ = Module.finrank ℝ (LinearMap.range (S.Abar₂ₒ₂ U)ᵀ.mulVecLin) :=
            (LinearMap.finrank_range_of_inj hinj).symm
        _ = (S.Abar₂ₒ₂ U)ᵀ.rank := rfl
        _ = (S.Abar₂ₒ₂ U).rank := Matrix.rank_transpose _
    exact hcard.le

/-- Consequently `r₂ ≤ nₒ`, so `Ā₂ₒ₂` has at least as many columns as rows. -/
theorem rank_Abar₂ₒ₂_le_obs {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ) :
    r₂ ≤ nₒ := by
  calc r₂ = (S.Abar₂ₒ₂ U).rank := (rank_Abar₂ₒ₂_eq S hA₂ₘ).symm
    _ ≤ nₒ := by simpa using (S.Abar₂ₒ₂ U).rank_le_card_width

/-- **Existence of orthogonal compression `W = [W₁ W₂]` (eq. (7))**: via a block SVD of `Ā₂ₒ₂`,
there exists an orthogonal partition `W : OrthogonalBlockSplit nₒ r₂ (nₒ - r₂)` such that
`Ā₂ₒ₂ W₂ = 0` and `Ã₂ₒ₂₁ := Ā₂ₒ₂ W₁` is square invertible. -/
theorem exists_orthogonal_compression_W {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ) :
    ∃ W : OrthogonalBlockSplit nₒ r₂ (nₒ - r₂),
      S.Abar₂ₒ₂ U * W.U₂ = 0 ∧ IsUnit (S.Abar₂ₒ₂ U * W.U₁) := by
  have hr : (S.Abar₂ₒ₂ U).rank = r₂ := rank_Abar₂ₒ₂_eq S hA₂ₘ
  obtain ⟨U_Abar, W, Sigma2, hSigma2, hAbar⟩ := exists_orthogonalBlockSplit_svd (S.Abar₂ₒ₂ U)
  let U₁sq : Matrix (Fin r₂) (Fin r₂) ℝ := U_Abar.U₁.submatrix id (finCongr hr).symm
  have hU₁ : IsUnit U₁sq := by
    refine isUnit_of_left_inv (B := U₁sqᵀ) ?_
    ext i j
    have hentry := congrFun (congrFun U_Abar.transpose_mul_self₁ ((finCongr hr).symm i))
      ((finCongr hr).symm j)
    simpa [U₁sq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry
  have hW₂ : S.Abar₂ₒ₂ U * W.U₂ = 0 := by
    calc S.Abar₂ₒ₂ U * W.U₂
        = (U_Abar.U₁ * Sigma2 * W.U₁ᵀ) * W.U₂ := congrArg (· * W.U₂) hAbar
      _ = U_Abar.U₁ * Sigma2 * (W.U₁ᵀ * W.U₂) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [W.transpose_mul_other₁₂, Matrix.mul_zero]
  have hW₁ : IsUnit ((S.Abar₂ₒ₂ U * W.U₁).submatrix id (finCongr hr).symm) := by
    have heq : S.Abar₂ₒ₂ U * W.U₁ = U_Abar.U₁ * Sigma2 := by
      calc S.Abar₂ₒ₂ U * W.U₁
          = (U_Abar.U₁ * Sigma2 * W.U₁ᵀ) * W.U₁ := congrArg (· * W.U₁) hAbar
        _ = U_Abar.U₁ * Sigma2 * (W.U₁ᵀ * W.U₁) := by simp only [Matrix.mul_assoc]
        _ = U_Abar.U₁ * Sigma2 := by rw [W.transpose_mul_self₁, Matrix.mul_one]
    have hsub : (S.Abar₂ₒ₂ U * W.U₁).submatrix id (finCongr hr).symm =
        U₁sq * Sigma2.submatrix (finCongr hr).symm (finCongr hr).symm := by
      rw [heq]
      ext i j
      simp only [U₁sq, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rw [← (finCongr hr).symm.sum_comp]
    have hSigma2' : IsUnit (Sigma2.submatrix (finCongr hr).symm (finCongr hr).symm) := by
      rw [Matrix.isUnit_iff_isUnit_det] at hSigma2 ⊢
      have hdet : (Sigma2.submatrix (finCongr hr).symm (finCongr hr).symm).det = Sigma2.det := by
        simp
      rwa [hdet]
    rw [hsub]
    exact hU₁.mul hSigma2'
  have hr_sub : nₒ - (S.Abar₂ₒ₂ U).rank = nₒ - r₂ := by rw [hr]
  refine ⟨?_, ?_, ?_⟩
  · exact
      { U₁ := W.U₁.submatrix id (finCongr hr).symm
        U₂ := W.U₂.submatrix id (finCongr hr_sub).symm
        transpose_mul_self₁ := by
          ext i j
          have hentry := congrFun (congrFun W.transpose_mul_self₁ ((finCongr hr).symm i))
            ((finCongr hr).symm j)
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry
        transpose_mul_self₂ := by
          ext i j
          have hentry := congrFun (congrFun W.transpose_mul_self₂ ((finCongr hr_sub).symm i))
            ((finCongr hr_sub).symm j)
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry
        transpose_mul_other₁₂ := by
          ext i j
          have hentry := congrFun (congrFun W.transpose_mul_other₁₂ ((finCongr hr).symm i))
            ((finCongr hr_sub).symm j)
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using hentry
        transpose_mul_other₂₁ := by
          ext i j
          have hentry := congrFun (congrFun W.transpose_mul_other₂₁ ((finCongr hr_sub).symm i))
            ((finCongr hr).symm j)
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using hentry
        mul_transpose_add := by
          ext i j
          have hentry := congrFun (congrFun W.mul_transpose_add i) j
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hentry ⊢
          rw [← hentry]
          congr 1
          · rw [← (finCongr hr).symm.sum_comp]
          · rw [← (finCongr hr_sub).symm.sum_comp] }
  · ext i j
    exact congrFun (congrFun hW₂ i) ((finCongr hr_sub).symm j)
  · convert hW₁ using 1
    ext i j
    simp [Matrix.mul_apply]

end Step2

/-! ### Step 3: Pivoting on `Ã₂ₒ₂₁` and Decoupling into Eqs. (8) and (9) -/

section Step3Defs

variable {m₁ m₂ nₒ nₘ r₁ r₂ c₂ k₂ : ℕ}

/-- Transformed stochastic-observed block `Ã₁ₒ₁ = Ā₁ₒ W₁`. -/
@[expose] def SingularLinearSystem.Atilde₁ₒ₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    Matrix (Fin m₁) (Fin r₂) ℝ :=
  S.Abar₁ₒ U V Sigma1 * W.U₁
theorem SingularLinearSystem.Atilde₁ₒ₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    S.Atilde₁ₒ₁ U V Sigma1 W = S.Abar₁ₒ U V Sigma1 * W.U₁ := rfl

/-- Transformed stochastic-observed block `Ã₁ₒ₂ = Ā₁ₒ W₂`. -/
@[expose] def SingularLinearSystem.Atilde₁ₒ₂ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    Matrix (Fin m₁) (Fin k₂) ℝ :=
  S.Abar₁ₒ U V Sigma1 * W.U₂
theorem SingularLinearSystem.Atilde₁ₒ₂_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    S.Atilde₁ₒ₂ U V Sigma1 W = S.Abar₁ₒ U V Sigma1 * W.U₂ := rfl

/-- Transformed deterministic-observed block `Ã₂ₒ₁₁ = Ā₂ₒ₁ W₁`. -/
@[expose] def SingularLinearSystem.Atilde₂ₒ₁₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    Matrix (Fin r₁) (Fin r₂) ℝ :=
  S.Abar₂ₒ₁ U * W.U₁
theorem SingularLinearSystem.Atilde₂ₒ₁₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    S.Atilde₂ₒ₁₁ U W = S.Abar₂ₒ₁ U * W.U₁ := rfl

/-- Transformed deterministic-observed block `Ã₂ₒ₁₂ = Ā₂ₒ₁ W₂`. -/
@[expose] def SingularLinearSystem.Atilde₂ₒ₁₂ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    Matrix (Fin r₁) (Fin k₂) ℝ :=
  S.Abar₂ₒ₁ U * W.U₂
theorem SingularLinearSystem.Atilde₂ₒ₁₂_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    S.Atilde₂ₒ₁₂ U W = S.Abar₂ₒ₁ U * W.U₂ := rfl

/-- Invertible pivot block `Ã₂ₒ₂₁ = Ā₂ₒ₂ W₁`. -/
@[expose] def SingularLinearSystem.Atilde₂ₒ₂₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    Matrix (Fin r₂) (Fin r₂) ℝ :=
  S.Abar₂ₒ₂ U * W.U₁
theorem SingularLinearSystem.Atilde₂ₒ₂₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    S.Atilde₂ₒ₂₁ U W = S.Abar₂ₒ₂ U * W.U₁ := rfl

/-- Reduced affine offset `Γ = b̃₁ = b̄₁ - Ã₁ₒ₁ Ã₂ₒ₂₁⁻¹ b̄₂₂` after pivoting on `Ã₂ₒ₂₁`. -/
@[expose] def SingularLinearSystem.btilde₁ (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    Fin m₁ → ℝ :=
  S.bbar₁ U V Sigma1 - (S.Atilde₁ₒ₁ U V Sigma1 W * (S.Atilde₂ₒ₂₁ U W)⁻¹) *ᵥ S.bbar₂₂ U
theorem SingularLinearSystem.btilde₁_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    S.btilde₁ U V Sigma1 W =
      S.bbar₁ U V Sigma1 - (S.Atilde₁ₒ₁ U V Sigma1 W * (S.Atilde₂ₒ₂₁ U W)⁻¹) *ᵥ S.bbar₂₂ U := rfl

/-- Reduced system matrix `Φ = [Ã₁ₒ₂ Ā₁ₘ₂]` of eq. (8). -/
@[expose] def SingularLinearSystem.reducedPhi (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    Matrix (Fin m₁) (Fin k₂ ⊕ Fin c₂) ℝ :=
  Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)
theorem SingularLinearSystem.reducedPhi_def (S : SingularLinearSystem m₁ m₂ nₒ nₘ)
    (U : OrthogonalBlockSplit m₂ r₁ r₂) (V : OrthogonalBlockSplit nₘ r₁ c₂)
    (Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ) (W : OrthogonalBlockSplit nₒ r₂ k₂) :
    S.reducedPhi U V Sigma1 W = Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V) := rfl

variable (S : SingularLinearSystem m₁ m₂ nₒ nₘ)

private lemma fromCols_mulVec (M₁ : Matrix (Fin m₁) (Fin k₂) ℝ)
    (M₂ : Matrix (Fin m₁) (Fin c₂) ℝ) (z₁ : Fin k₂ → ℝ) (z₂ : Fin c₂ → ℝ) :
    Matrix.fromCols M₁ M₂ *ᵥ Sum.elim z₁ z₂ = M₁ *ᵥ z₁ + M₂ *ᵥ z₂ := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Invertibility of the deterministic auxiliary block matrix** in eq. (9), up to swapping
the column blocks `Fin r₂ ⊕ Fin r₁` to `Fin r₁ ⊕ Fin r₂`. -/
theorem isUnit_aux_block {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ} {W : OrthogonalBlockSplit nₒ r₂ k₂}
    (hSigma : IsUnit Sigma1) (hW₁ : IsUnit (S.Atilde₂ₒ₂₁ U W)) :
    IsUnit ((Matrix.fromBlocks (S.Atilde₂ₒ₁₁ U W) Sigma1 (S.Atilde₂ₒ₂₁ U W) 0).submatrix id
      (Equiv.sumComm (Fin r₁) (Fin r₂))) := by
  set M := (Matrix.fromBlocks (S.Atilde₂ₒ₁₁ U W) Sigma1 (S.Atilde₂ₒ₂₁ U W) 0).submatrix id
    (Equiv.sumComm (Fin r₁) (Fin r₂))
  have hM : M = Matrix.fromBlocks Sigma1 (S.Atilde₂ₒ₁₁ U W) 0 (S.Atilde₂ₒ₂₁ U W) := by
    ext (i | i) (j | j) <;> simp [M]
  set Minv : Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) ℝ :=
    Matrix.fromBlocks Sigma1⁻¹ (-Sigma1⁻¹ * S.Atilde₂ₒ₁₁ U W * (S.Atilde₂ₒ₂₁ U W)⁻¹)
      0 (S.Atilde₂ₒ₂₁ U W)⁻¹
  have hSdet := (Matrix.isUnit_iff_isUnit_det Sigma1).mp hSigma
  have hWdet := (Matrix.isUnit_iff_isUnit_det (S.Atilde₂ₒ₂₁ U W)).mp hW₁
  refine isUnit_of_right_inv (B := Minv) ?_
  rw [hM]
  simp only [Minv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_nonsing_inv _ hWdet]
  have h12 : Sigma1 * (-Sigma1⁻¹ * S.Atilde₂ₒ₁₁ U W * (S.Atilde₂ₒ₂₁ U W)⁻¹) +
      S.Atilde₂ₒ₁₁ U W * (S.Atilde₂ₒ₂₁ U W)⁻¹ = 0 := by
    calc Sigma1 * (-Sigma1⁻¹ * S.Atilde₂ₒ₁₁ U W * (S.Atilde₂ₒ₂₁ U W)⁻¹) +
          S.Atilde₂ₒ₁₁ U W * (S.Atilde₂ₒ₂₁ U W)⁻¹
        = -(Sigma1 * Sigma1⁻¹ * S.Atilde₂ₒ₁₁ U W * (S.Atilde₂ₒ₂₁ U W)⁻¹) +
            S.Atilde₂ₒ₁₁ U W * (S.Atilde₂ₒ₂₁ U W)⁻¹ := by
              simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mul, neg_add_cancel]
  rw [h12, Matrix.fromBlocks_one]

/-- **Step 3 decoupling equivalence (eqs. (8) and (9))**: `A x + b = [e; 0]` holds if and only
if the reduced stochastic equation (8) holds for `(W₂ᵀ xₒ, V₂ᵀ xₘ)` and the nonsingular
deterministic equation (9) holds for `(W₁ᵀ xₒ, V₁ᵀ xₘ)`. -/
theorem decoupled_equivalence {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    {W : OrthogonalBlockSplit nₒ r₂ k₂}
    (hSigma : IsUnit Sigma1) (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ)
    (hW₂ : S.Abar₂ₒ₂ U * W.U₂ = 0) (hW₁ : IsUnit (S.Atilde₂ₒ₂₁ U W))
    (xₒ : Fin nₒ → ℝ) (xₘ : Fin nₘ → ℝ) (e : Fin m₁ → ℝ) :
    (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ *ᵥ Sum.elim xₒ xₘ + Sum.elim S.b₁ S.b₂ =
        Sum.elim e 0) ↔
      (Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V) *ᵥ
          Sum.elim (W.U₂ᵀ *ᵥ xₒ) (V.U₂ᵀ *ᵥ xₘ) + S.btilde₁ U V Sigma1 W = e) ∧
        (Matrix.fromBlocks (S.Atilde₂ₒ₁₁ U W) Sigma1 (S.Atilde₂ₒ₂₁ U W) 0 *ᵥ
          Sum.elim (W.U₁ᵀ *ᵥ xₒ) (V.U₁ᵀ *ᵥ xₘ) +
          Sum.elim (S.bbar₂₁ U + S.Atilde₂ₒ₁₂ U W *ᵥ (W.U₂ᵀ *ᵥ xₒ)) (S.bbar₂₂ U) = 0) := by
  rw [step1_equivalence S hSigma hA₂ₘ, Matrix.fromBlocks_mulVec, fromCols_mulVec]
  have helim : ∀ (u₁ w₁ : Fin r₁ → ℝ) (u₂ w₂ : Fin r₂ → ℝ),
      Sum.elim u₁ u₂ + Sum.elim w₁ w₂ = 0 ↔ u₁ + w₁ = 0 ∧ u₂ + w₂ = 0 := by
    intro u₁ w₁ u₂ w₂
    constructor
    · intro h
      exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
    · rintro ⟨h1, h2⟩
      ext (i | i)
      · exact congrFun h1 i
      · exact congrFun h2 i
  rw [helim]
  have h2o2 : S.Abar₂ₒ₂ U *ᵥ xₒ + S.bbar₂₂ U =
      S.Atilde₂ₒ₂₁ U W *ᵥ (W.U₁ᵀ *ᵥ xₒ) + 0 *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.bbar₂₂ U := by
    rw [mulVec_orth_split _ W xₒ, hW₂]
    simp only [Matrix.zero_mulVec, add_zero, SingularLinearSystem.Atilde₂ₒ₂₁_def]
  have h2o1 : S.Abar₂ₒ₁ U *ᵥ xₒ + Sigma1 *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.bbar₂₁ U =
      S.Atilde₂ₒ₁₁ U W *ᵥ (W.U₁ᵀ *ᵥ xₒ) + Sigma1 *ᵥ (V.U₁ᵀ *ᵥ xₘ) +
        (S.bbar₂₁ U + S.Atilde₂ₒ₁₂ U W *ᵥ (W.U₂ᵀ *ᵥ xₒ)) := by
    rw [mulVec_orth_split _ W xₒ, SingularLinearSystem.Atilde₂ₒ₁₁_def,
      SingularLinearSystem.Atilde₂ₒ₁₂_def]
    ext i
    simp only [Pi.add_apply]
    ring
  rw [h2o1, h2o2]
  have hWdet := (Matrix.isUnit_iff_isUnit_det (S.Atilde₂ₒ₂₁ U W)).mp hW₁
  have hxₒ₁_of_h22 :
      S.Atilde₂ₒ₂₁ U W *ᵥ (W.U₁ᵀ *ᵥ xₒ) + 0 *ᵥ (V.U₁ᵀ *ᵥ xₘ) + S.bbar₂₂ U = 0 →
      W.U₁ᵀ *ᵥ xₒ = -((S.Atilde₂ₒ₂₁ U W)⁻¹ *ᵥ S.bbar₂₂ U) := by
    intro h22
    simp only [Matrix.zero_mulVec, add_zero] at h22
    have hmul := congrArg ((S.Atilde₂ₒ₂₁ U W)⁻¹ *ᵥ ·) h22
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hWdet,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    linarith
  have h1' : S.Abar₁ₒ U V Sigma1 *ᵥ xₒ =
      S.Atilde₁ₒ₁ U V Sigma1 W *ᵥ (W.U₁ᵀ *ᵥ xₒ) + S.Atilde₁ₒ₂ U V Sigma1 W *ᵥ (W.U₂ᵀ *ᵥ xₒ) := by
    rw [mulVec_orth_split _ W xₒ, SingularLinearSystem.Atilde₁ₒ₁_def,
      SingularLinearSystem.Atilde₁ₒ₂_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h21, h22⟩
    refine ⟨?_, h21, h22⟩
    rw [h1', hxₒ₁_of_h22 h22, Matrix.mulVec_neg, Matrix.mulVec_mulVec] at h1
    rw [S.btilde₁_def]
    ext i
    have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
    linarith
  · rintro ⟨h1, h21, h22⟩
    refine ⟨?_, h21, h22⟩
    rw [S.btilde₁_def] at h1
    rw [h1', hxₒ₁_of_h22 h22, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    ext i
    have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
    linarith

end Step3Defs

/-! ### Step 4: Rank/Invertibility of `Φ`, Linear Formulas and Gaussian Pushforward -/

section Step4

variable {m₁ m₂ nₒ nₘ r₁ r₂ c₂ k₂ : ℕ} (S : SingularLinearSystem m₁ m₂ nₒ nₘ)

/-- **Full row-rank of `Φ = [Ã₁ₒ₂ Ā₁ₘ₂]`**: `rank(Φ) = m₁`. -/
theorem rank_reducedPhi {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    {W : OrthogonalBlockSplit nₒ r₂ k₂}
    (hSigma : IsUnit Sigma1) (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ)
    (hW₂ : S.Abar₂ₒ₂ U * W.U₂ = 0) (hW₁ : IsUnit (S.Atilde₂ₒ₂₁ U W)) :
    (Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).rank = m₁ := by
  set Φ := Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)
  apply le_antisymm
  · simpa using Φ.rank_le_card_height
  · have hinj : Function.Injective Φᵀ.mulVecLin := by
      intro u₁ u₂ hu
      rw [← sub_eq_zero] at hu ⊢
      rw [← map_sub] at hu
      set y₁ : Fin m₁ → ℝ := u₁ - u₂
      have hy₁_tilde : (S.Atilde₁ₒ₂ U V Sigma1 W)ᵀ *ᵥ y₁ = 0 := funext fun j ↦
        congrFun hu (Sum.inl j)
      have hy₁_bar : (S.Abar₁ₘ₂ V)ᵀ *ᵥ y₁ = 0 := funext fun j ↦
        congrFun hu (Sum.inr j)
      set z₁ : Fin r₁ → ℝ := -((Sigma1⁻¹)ᵀ *ᵥ ((S.Abar₁ₘ₁ V)ᵀ *ᵥ y₁))
      set z₂ : Fin r₂ → ℝ := -(((S.Atilde₂ₒ₂₁ U W)⁻¹)ᵀ *ᵥ ((S.Atilde₁ₒ₁ U V Sigma1 W)ᵀ *ᵥ y₁))
      set y₂ : Fin m₂ → ℝ := U.U₁ *ᵥ z₁ + U.U₂ *ᵥ z₂
      have hz₁ : Sigma1ᵀ *ᵥ z₁ = -((S.Abar₁ₘ₁ V)ᵀ *ᵥ y₁) := by
        have hSdet := (Matrix.isUnit_iff_isUnit_det Sigma1).mp hSigma
        calc Sigma1ᵀ *ᵥ z₁
            = -((Sigma1ᵀ * (Sigma1⁻¹)ᵀ) *ᵥ ((S.Abar₁ₘ₁ V)ᵀ *ᵥ y₁)) := by
                simp only [z₁, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          _ = -((Sigma1⁻¹ * Sigma1)ᵀ *ᵥ ((S.Abar₁ₘ₁ V)ᵀ *ᵥ y₁)) := by
                rw [← Matrix.transpose_mul]
          _ = -((S.Abar₁ₘ₁ V)ᵀ *ᵥ y₁) := by
                rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.transpose_one, Matrix.one_mulVec]
      have hz₂ : (S.Atilde₂ₒ₂₁ U W)ᵀ *ᵥ z₂ = -((S.Atilde₁ₒ₁ U V Sigma1 W)ᵀ *ᵥ y₁) := by
        have hWdet := (Matrix.isUnit_iff_isUnit_det (S.Atilde₂ₒ₂₁ U W)).mp hW₁
        calc (S.Atilde₂ₒ₂₁ U W)ᵀ *ᵥ z₂
            = -(((S.Atilde₂ₒ₂₁ U W)ᵀ * ((S.Atilde₂ₒ₂₁ U W)⁻¹)ᵀ) *ᵥ
                ((S.Atilde₁ₒ₁ U V Sigma1 W)ᵀ *ᵥ y₁)) := by
                simp only [z₂, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          _ = -(((S.Atilde₂ₒ₂₁ U W)⁻¹ * S.Atilde₂ₒ₂₁ U W)ᵀ *ᵥ
                ((S.Atilde₁ₒ₁ U V Sigma1 W)ᵀ *ᵥ y₁)) := by
                rw [← Matrix.transpose_mul]
          _ = -((S.Atilde₁ₒ₁ U V Sigma1 W)ᵀ *ᵥ y₁) := by
                rw [Matrix.nonsing_inv_mul _ hWdet, Matrix.transpose_one, Matrix.one_mulVec]
      have hU₁y₂ : U.U₁ᵀ *ᵥ y₂ = z₁ := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          U.transpose_mul_self₁, U.transpose_mul_other₁₂, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero]
      have hU₂y₂ : U.U₂ᵀ *ᵥ y₂ = z₂ := by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          U.transpose_mul_other₂₁, U.transpose_mul_self₂, Matrix.zero_mulVec, Matrix.one_mulVec,
          zero_add]
      have hcol_m : S.A₁ₘᵀ *ᵥ y₁ + S.A₂ₘᵀ *ᵥ y₂ = 0 := by
        rw [← V.mulVec_eq_zero_iff]
        refine ⟨?_, ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.transpose_mul, ← S.Abar₁ₘ₁_def, hA₂ₘ, Matrix.transpose_mul,
            Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, V.transpose_mul_self₁, Matrix.one_mul,
            ← Matrix.mulVec_mulVec, hU₁y₂, hz₁, add_neg_cancel]
        · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.transpose_mul, ← S.Abar₁ₘ₂_def, hy₁_bar, hA₂ₘ, Matrix.transpose_mul,
            Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc, V.transpose_mul_other₂₁, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.zero_mulVec, add_zero]
      have hcol_o : S.A₁ₒᵀ *ᵥ y₁ + S.A₂ₒᵀ *ᵥ y₂ = 0 := by
        have hbar : S.A₁ₒᵀ *ᵥ y₁ + S.A₂ₒᵀ *ᵥ y₂ =
            (S.Abar₁ₒ U V Sigma1)ᵀ *ᵥ y₁ + (S.Abar₂ₒ₂ U)ᵀ *ᵥ z₂ := by
          have hA₂y₂ : S.A₂ₒᵀ *ᵥ y₂ = (S.Abar₂ₒ₁ U)ᵀ *ᵥ z₁ + (S.Abar₂ₒ₂ U)ᵀ *ᵥ z₂ := by
            conv_lhs => rw [← U.mulVec_reconstruct y₂, hU₁y₂, hU₂y₂]
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              S.Abar₂ₒ₁_def, S.Abar₂ₒ₂_def, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.transpose_transpose]
          have hterm : (S.Abar₂ₒ₁ U)ᵀ *ᵥ ((Sigma1⁻¹)ᵀ *ᵥ ((S.Abar₁ₘ₁ V)ᵀ *ᵥ y₁)) =
              -((S.Abar₂ₒ₁ U)ᵀ *ᵥ z₁) := by
            have hnegz₁ : (Sigma1⁻¹)ᵀ *ᵥ ((S.Abar₁ₘ₁ V)ᵀ *ᵥ y₁) = -z₁ := by simp [z₁]
            rw [hnegz₁, Matrix.mulVec_neg]
          rw [hA₂y₂, S.Abar₁ₒ_def, Matrix.transpose_sub, Matrix.transpose_mul,
            Matrix.transpose_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hterm]
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
          ring
        rw [hbar, ← W.mulVec_eq_zero_iff]
        refine ⟨?_, ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← S.Atilde₁ₒ₁_def,
            ← S.Atilde₂ₒ₂₁_def, hz₂, add_neg_cancel]
        · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← S.Atilde₁ₒ₂_def,
            hy₁_tilde, hW₂, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]
      have hfull : (Matrix.fromBlocks S.A₁ₒ S.A₁ₘ S.A₂ₒ S.A₂ₘ)ᵀ.mulVecLin
          (Sum.elim y₁ y₂) = 0 := by
        rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
        ext (i | i) <;> simp [hcol_o, hcol_m]
      have hy : Sum.elim y₁ y₂ = 0 :=
        injective_transpose_mulVecLin_of_fullRowRank S (hfull.trans (by ext (i | i) <;> simp))
      exact funext fun i ↦ congrFun hy (Sum.inl i)
    have hcard : m₁ = Φ.rank := by
      calc m₁ = Module.finrank ℝ (Fin m₁ → ℝ) := by simp
        _ = Module.finrank ℝ (LinearMap.range Φᵀ.mulVecLin) :=
            (LinearMap.finrank_range_of_inj hinj).symm
        _ = Φᵀ.rank := rfl
        _ = Φ.rank := Matrix.rank_transpose _
    exact hcard.le

/-- **Square-case invertibility of `Φ`**: when `Φ` is square via
`eIdx : Fin k₂ ⊕ Fin c₂ ≃ Fin m₁`, full row-rank implies `IsUnit (Φ.submatrix id eIdx.symm)`. -/
theorem isUnit_reducedPhi_of_square {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    {W : OrthogonalBlockSplit nₒ r₂ k₂}
    (hSigma : IsUnit Sigma1) (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ)
    (hW₂ : S.Abar₂ₒ₂ U * W.U₂ = 0) (hW₁ : IsUnit (S.Atilde₂ₒ₂₁ U W))
    (eIdx : Fin k₂ ⊕ Fin c₂ ≃ Fin m₁) :
    IsUnit
      ((Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).submatrix id eIdx.symm) := by
  set Φ := Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)
  set Φsq : Matrix (Fin m₁) (Fin m₁) ℝ := Φ.submatrix id eIdx.symm
  have hrank : Φsq.rank = m₁ := by
    have hre : Φsq = Matrix.reindex (Equiv.refl (Fin m₁)) eIdx Φ := by
      ext i j; simp [Φsq, Matrix.reindex_apply]
    rw [hre]
    let eR : (Fin m₁ → ℝ) ≃ₗ[ℝ] (Fin m₁ → ℝ) := LinearEquiv.refl ℝ _
    let eC : (Fin k₂ ⊕ Fin c₂ → ℝ) ≃ₗ[ℝ] (Fin m₁ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm
    have hcomp : (Matrix.reindex (Equiv.refl (Fin m₁)) eIdx Φ).mulVecLin =
        eR.toLinearMap ∘ₗ Φ.mulVecLin ∘ₗ eC.symm.toLinearMap := by
      ext x i
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, eR, eC,
        LinearEquiv.refl_apply, LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
        Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.coe_refl, id_eq]
      rw [← eIdx.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    change Module.finrank ℝ
      (LinearMap.range (Matrix.reindex (Equiv.refl _) eIdx Φ).mulVecLin) = m₁
    rw [hcomp, LinearMap.range_comp, LinearEquiv.range_comp, LinearEquiv.finrank_map_eq]
    exact rank_reducedPhi S hSigma hA₂ₘ hW₂ hW₁
  have hsurj : Function.Surjective Φsq.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hrank
  obtain ⟨Minv, hMinv⟩ := LinearMap.exists_rightInverse_of_surjective Φsq.mulVecLin
    (LinearMap.range_eq_top.mpr hsurj)
  refine isUnit_of_right_inv (B := LinearMap.toMatrix' Minv) ?_
  ext i j
  have hcol := congrFun (LinearMap.congr_fun hMinv (Pi.single j 1)) i
  simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hcol

/-- **Parameter-independent linear transformation formula for `Φ` (Section 3)**:
`Φ = [A₁ₒ A₁ₘ] * [W₂ 0; -V₁ Sigma1⁻¹ U₁ᵀ A₂ₒ W₂ V₂]`. -/
theorem reducedPhi_eq_linear_transform {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    {W : OrthogonalBlockSplit nₒ r₂ k₂} :
    Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V) =
      Matrix.fromCols S.A₁ₒ S.A₁ₘ *
        Matrix.fromBlocks W.U₂ 0 (-V.U₁ * Sigma1⁻¹ * U.U₁ᵀ * S.A₂ₒ * W.U₂) V.U₂ := by
  ext i (j | j)
  · simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      SingularLinearSystem.Atilde₁ₒ₂_def, SingularLinearSystem.Abar₁ₒ_def,
      SingularLinearSystem.Abar₁ₘ₁_def, SingularLinearSystem.Abar₂ₒ₁_def, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.add_mul, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_assoc,
      mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, SingularLinearSystem.Abar₁ₘ₂_def]

/-- Gain matrix `H = W₁ (U₂ᵀ A₂ₒ W₁)⁻¹ U₂ᵀ` appearing in the linear formula for `Γ`. -/
@[expose] def SingularLinearSystem.compressionGainH {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {W : OrthogonalBlockSplit nₒ r₂ k₂} : Matrix (Fin nₒ) (Fin m₂) ℝ :=
  W.U₁ * (U.U₂ᵀ * S.A₂ₒ * W.U₁)⁻¹ * U.U₂ᵀ

theorem SingularLinearSystem.compressionGainH_def {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {W : OrthogonalBlockSplit nₒ r₂ k₂} :
    S.compressionGainH (U := U) (W := W) = W.U₁ * (U.U₂ᵀ * S.A₂ₒ * W.U₁)⁻¹ * U.U₂ᵀ := rfl

/-- **Parameter-independent linear transformation formula for `Γ = b̃₁` (Section 3)**:
`Γ = b₁ - [A₁ₒ A₁ₘ] * [H b₂; V₁ Sigma1⁻¹ U₁ᵀ (I - A₂ₒ H) b₂]`. -/
theorem reducedGamma_eq_linear_transform {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    {W : OrthogonalBlockSplit nₒ r₂ k₂} :
    let H := S.compressionGainH (U := U) (W := W)
    S.btilde₁ U V Sigma1 W =
      S.b₁ - Matrix.fromCols S.A₁ₒ S.A₁ₘ *ᵥ
        Sum.elim (H *ᵥ S.b₂) ((V.U₁ * Sigma1⁻¹ * U.U₁ᵀ * (1 - S.A₂ₒ * H)) *ᵥ S.b₂) := by
  dsimp only
  rw [fromCols_mulVec, S.btilde₁_def, S.bbar₁_def, S.Atilde₁ₒ₁_def, S.Abar₁ₒ_def,
    S.Atilde₂ₒ₂₁_def, S.Abar₂ₒ₂_def, S.Abar₂ₒ₁_def, S.Abar₁ₘ₁_def, S.bbar₂₁_def,
    S.bbar₂₂_def, S.compressionGainH_def]
  have h1 : S.A₁ₒ *ᵥ ((W.U₁ * (U.U₂ᵀ * S.A₂ₒ * W.U₁)⁻¹ * U.U₂ᵀ) *ᵥ S.b₂) =
      (S.A₁ₒ * W.U₁ * (U.U₂ᵀ * S.A₂ₒ * W.U₁)⁻¹) *ᵥ (U.U₂ᵀ *ᵥ S.b₂) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : S.A₁ₘ *ᵥ ((V.U₁ * Sigma1⁻¹ * U.U₁ᵀ *
      (1 - S.A₂ₒ * (W.U₁ * (U.U₂ᵀ * S.A₂ₒ * W.U₁)⁻¹ * U.U₂ᵀ))) *ᵥ S.b₂) =
      (S.A₁ₘ * V.U₁ * Sigma1⁻¹) *ᵥ (U.U₁ᵀ *ᵥ S.b₂) -
      (S.A₁ₘ * V.U₁ * Sigma1⁻¹ * (U.U₁ᵀ * S.A₂ₒ) * W.U₁ * (U.U₂ᵀ * S.A₂ₒ * W.U₁)⁻¹) *ᵥ
        (U.U₂ᵀ *ᵥ S.b₂) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mulVec, Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h2]
  simp only [Matrix.sub_mul, Matrix.sub_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Algebraic recovery of the reduced state coordinates `(W₂ᵀ xₒ, V₂ᵀ xₘ)` from `e` when `Φ` is
square invertible. -/
theorem reduced_state_of_isSolution {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    {W : OrthogonalBlockSplit nₒ r₂ k₂}
    (hSigma : IsUnit Sigma1) (hA₂ₘ : S.A₂ₘ = U.U₁ * Sigma1 * V.U₁ᵀ)
    (hW₂ : S.Abar₂ₒ₂ U * W.U₂ = 0) (hW₁ : IsUnit (S.Atilde₂ₒ₂₁ U W))
    (eIdx : Fin k₂ ⊕ Fin c₂ ≃ Fin m₁)
    (hΦ : IsUnit
      ((Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).submatrix id eIdx.symm))
    {xₒ : Fin nₒ → ℝ} {xₘ : Fin nₘ → ℝ} {e : Fin m₁ → ℝ}
    (hsol : S.IsSolution xₒ xₘ e) :
    let Φ := (Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).submatrix id eIdx.symm
    let Γ := WithLp.toLp 2 (S.btilde₁ U V Sigma1 W)
    WithLp.toLp 2 ((Sum.elim (W.U₂ᵀ *ᵥ xₒ) (V.U₂ᵀ *ᵥ xₘ)) ∘ eIdx.symm) =
      Φ⁻¹.toEuclideanLin (WithLp.toLp 2 e) - Φ⁻¹.toEuclideanLin Γ := by
  dsimp only
  set Φ := (Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).submatrix id eIdx.symm
  rw [S.isSolution_def] at hsol
  have heq8 := ((decoupled_equivalence S hSigma hA₂ₘ hW₂ hW₁ xₒ xₘ e).mp hsol).1
  have hΦmul : Φ *ᵥ ((Sum.elim (W.U₂ᵀ *ᵥ xₒ) (V.U₂ᵀ *ᵥ xₘ)) ∘ eIdx.symm) +
      S.btilde₁ U V Sigma1 W = e := by
    rw [← heq8]
    congr 1
    ext i
    simp only [Φ, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [← eIdx.symm.sum_comp]
  have hsolve : (Sum.elim (W.U₂ᵀ *ᵥ xₒ) (V.U₂ᵀ *ᵥ xₘ)) ∘ eIdx.symm =
      Φ⁻¹ *ᵥ e - Φ⁻¹ *ᵥ S.btilde₁ U V Sigma1 W := by
    have hΦdet := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
    have hmul := congrArg (Φ⁻¹ *ᵥ ·) hΦmul
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΦdet,
      Matrix.one_mulVec] at hmul
    ext i
    have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  ext i
  have hi := congrFun hsolve i
  simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using hi

/-- **Gaussian pushforward law for the reduced coordinates (Section 3 → Section 2)**: when
`e ~ 𝒩(0, λ I)` (`0 ≤ λ`) and `Φ = [Ã₁ₒ₂ Ā₁ₘ₂]` is square invertible, pushing `e` forward
under the affine reduction map `e ↦ Φ⁻¹ e - Φ⁻¹ Γ` yields `𝒩(-Φ⁻¹ Γ, λ (Φᵀ Φ)⁻¹)`. -/
theorem reduced_state_gaussian_law {U : OrthogonalBlockSplit m₂ r₁ r₂}
    {V : OrthogonalBlockSplit nₘ r₁ c₂} {Sigma1 : Matrix (Fin r₁) (Fin r₁) ℝ}
    {W : OrthogonalBlockSplit nₒ r₂ k₂}
    (eIdx : Fin k₂ ⊕ Fin c₂ ≃ Fin m₁)
    (hΦ : IsUnit
      ((Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).submatrix id eIdx.symm))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let Φ := (Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).submatrix id eIdx.symm
    let Γ := WithLp.toLp 2 (S.btilde₁ U V Sigma1 W)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m₁))
        (lam • (1 : Matrix (Fin m₁) (Fin m₁) ℝ))).map
      (fun e ↦ Φ⁻¹.toEuclideanLin e - Φ⁻¹.toEuclideanLin Γ) =
    multivariateGaussian (-Φ⁻¹.toEuclideanLin Γ) (lam • (Φᵀ * Φ)⁻¹) := by
  dsimp only
  set Φ := (Matrix.fromCols (S.Atilde₁ₒ₂ U V Sigma1 W) (S.Abar₁ₘ₂ V)).submatrix id eIdx.symm
  set Γ := WithLp.toLp 2 (SingularLinearSystem.btilde₁ S U V Sigma1 W)
  have hS : (lam • (1 : Matrix (Fin m₁) (Fin m₁) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hlam
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m₁)) hS Φ⁻¹ (-Φ⁻¹.toEuclideanLin Γ)
  have hfun : (fun e : EuclideanSpace ℝ (Fin m₁) ↦
      Φ⁻¹.toEuclideanLin e - Φ⁻¹.toEuclideanLin Γ) =
      (fun e : EuclideanSpace ℝ (Fin m₁) ↦
        Φ⁻¹.toEuclideanLin e + (-Φ⁻¹.toEuclideanLin Γ)) := by
    funext e
    rw [sub_eq_add_neg]
  rw [hfun, hmap]
  congr 1
  · rw [map_zero, zero_add]
  · have hΦdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
    have hΦTdet : IsUnit Φᵀ.det := by rwa [Matrix.det_transpose]
    have hinv : (Φᵀ * Φ)⁻¹ = Φ⁻¹ * (Φ⁻¹)ᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (Φᵀ * Φ) * (Φ⁻¹ * (Φ⁻¹)ᵀ)
          = Φᵀ * (Φ * Φ⁻¹) * (Φ⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Φᵀ * (Φᵀ)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hΦdet, Matrix.mul_one, Matrix.transpose_nonsing_inv]
        _ = 1 := Matrix.mul_nonsing_inv _ hΦTdet
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

end Step4

end Papers.arxiv_2311_00369
