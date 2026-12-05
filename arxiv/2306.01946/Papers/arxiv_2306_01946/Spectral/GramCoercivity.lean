/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralStepsize
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2306_01946.Spectral.Loewner
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Kernel–Range Decomposition, Gram Coercivity, and Congruence Contraction Tools

Kernel/range orthogonal decomposition, Gram singular-value spectral identities, rank-one normalized
Loewner sandwiches, congruence and trace monotonicity, and simultaneous diagonalization tools for
`arXiv:2306.01946v2`.

## Main declarations

- **Kernel, range, orthogonal decomposition, and Gram coercivity**:
  `isHermitian_transpose_mul_self_real`, `isHermitian_self_mul_transpose_real`,
  `ker_toEuclideanLin_transpose_mul_self`, `orthogonal_ker_toEuclideanLin`,
  `orthogonal_range_toEuclideanLin`, `orthogonal_ker_toEuclideanLin_transpose`,
  `orthogonal_range_toEuclideanLin_transpose`, `starProjection_range_add_orthogonal`,
  `minEigenvalue_transpose_mul_self_eq_sq_minSingularValue`,
  `maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq`, `posDef_transpose_mul_self_iff_injective`,
  `posDef_transpose_mul_self_iff_rank_eq_card`, `posDef_self_mul_transpose_iff_surjective`,
  `posDef_self_mul_transpose_iff_rank_eq_card`,
  `minPosSingularValue_mul_norm_le_norm_transpose_of_mem_range`,
  `sq_minPosSingularValue_mul_norm_sq_le_norm_transpose_sq_of_mem_range`,
  `minPosSingularValue_mul_norm_le_of_mem_range_transpose`,
  `minEigenvalue_self_mul_transpose_mul_norm_sq_le_norm_transpose_sq`.
- **Gram Rayleigh, congruence, trace monotonicity, and contraction tools**:
  `dotProduct_vecMulVec_self_mulVec`, `mul_vecMulVec_self_transpose`,
  `vecMulVec_div_norm_mulVec_sandwich`, `le_mul_transpose_mul_of_le`,
  `transpose_mul_le_transpose_mul_of_le`, `self_mul_transpose_le_l2_opNorm_sq_smul_one`,
  `mul_transpose_sandwich_of_smul_one_le`, `trace_mul_nonneg_of_posSemidef`,
  `trace_mul_le_trace_mul_of_le`, `isHermitian_mul_mul_transpose`,
  `dotProduct_sub_mul_transpose_le`, `norm_sq_sub_inner_mul_transpose_le_of_mem_range`,
  `mul_normalized_vecMulVec_transpose_le_one`, `mulVec_orthogonal_col_eq_smul`,
  `eq_mul_diagonal_transpose_of_offDiag_eq_zero`.

## Source correspondence

Supports `ip_article.tex`:
- `\label{sec:notation}`, and
  `\label{lem:eigenvalue-estimates-M-coordinate}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

private lemma real_inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp :=
  inner_toEuclideanCLM A x x

private lemma real_norm_sq_eq_dotProduct {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma real_inner_toLp_eq_dotProduct {m : Type*} [Fintype m] (u v : m → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

section KernelRangeGram

private lemma isSymm_transpose_mul_self_rect {m n : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (Aᵀ * A).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma isSymm_self_mul_transpose_rect {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

/-- Real Hermitian witness for `Aᵀ * A`. -/
theorem isHermitian_transpose_mul_self_real {m n : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (Aᵀ * A).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_transpose_mul_self_rect A)

/-- Real Hermitian witness for `A * Aᵀ`. -/
theorem isHermitian_self_mul_transpose_real {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_self_mul_transpose_rect A)

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  rw [← conjTranspose_eq_transpose_of_trivial A, toEuclideanLin_conjTranspose_eq_adjoint]

/-- The kernel of `(Aᵀ * A).toEuclideanLin` equals the kernel of `A.toEuclideanLin`. -/
theorem ker_toEuclideanLin_transpose_mul_self {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    LinearMap.ker (Aᵀ * A).toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
  classical
  have hcomp : (Aᵀ * A).toEuclideanLin =
      LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
    rw [← toEuclideanLin_transpose_eq_adjoint]
    ext x i
    simp [Matrix.mulVec_mulVec]
  rw [hcomp, LinearMap.ker_adjoint_comp_self]

/-- In `EuclideanSpace ℝ n`, the orthogonal complement of `ker A.toEuclideanLin` is
`range Aᵀ.toEuclideanLin`. -/
theorem orthogonal_ker_toEuclideanLin {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (LinearMap.ker A.toEuclideanLin)ᗮ = LinearMap.range Aᵀ.toEuclideanLin := by
  rw [LinearMap.orthogonal_ker, toEuclideanLin_transpose_eq_adjoint]

/-- In `EuclideanSpace ℝ m`, the orthogonal complement of `range A.toEuclideanLin` is
`ker Aᵀ.toEuclideanLin`. -/
theorem orthogonal_range_toEuclideanLin {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (LinearMap.range A.toEuclideanLin)ᗮ = LinearMap.ker Aᵀ.toEuclideanLin := by
  rw [LinearMap.orthogonal_range, toEuclideanLin_transpose_eq_adjoint]

/-- In `EuclideanSpace ℝ m`, the orthogonal complement of `ker Aᵀ.toEuclideanLin` is
`range A.toEuclideanLin`. -/
theorem orthogonal_ker_toEuclideanLin_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ = LinearMap.range A.toEuclideanLin := by
  simpa only [transpose_transpose] using orthogonal_ker_toEuclideanLin Aᵀ

/-- In `EuclideanSpace ℝ n`, the orthogonal complement of `range Aᵀ.toEuclideanLin` is
`ker A.toEuclideanLin`. -/
theorem orthogonal_range_toEuclideanLin_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (LinearMap.range Aᵀ.toEuclideanLin)ᗮ = LinearMap.ker A.toEuclideanLin := by
  simpa only [transpose_transpose] using orthogonal_range_toEuclideanLin Aᵀ

/-- Orthogonal decomposition of a codomain vector `r : EuclideanSpace ℝ m` into
`P_{rg(A)} r + P_{ker(Aᵀ)} r`, giving orthogonality, Pythagorean norm splitting, and
`Aᵀ r = Aᵀ (P_{rg(A)} r)`. -/
theorem starProjection_range_add_orthogonal {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m) :
    let r₁ := (LinearMap.range A.toEuclideanLin).starProjection r
    let r₂ := (LinearMap.range A.toEuclideanLin)ᗮ.starProjection r
    r₁ ∈ LinearMap.range A.toEuclideanLin ∧
      r₂ ∈ LinearMap.ker Aᵀ.toEuclideanLin ∧
      r₁ + r₂ = r ∧
      ⟪r₁, r₂⟫_ℝ = 0 ∧
      ‖r‖ ^ 2 = ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 ∧
      Aᵀ.toEuclideanLin r = Aᵀ.toEuclideanLin r₁ := by
  dsimp only
  set R := LinearMap.range A.toEuclideanLin
  set r₁ := R.starProjection r
  set r₂ := Rᗮ.starProjection r
  have hr₁ : r₁ ∈ R := Submodule.starProjection_apply_mem R r
  have hr₂_orth : r₂ ∈ Rᗮ := Submodule.starProjection_apply_mem Rᗮ r
  have hr₂_ker : r₂ ∈ LinearMap.ker Aᵀ.toEuclideanLin := by
    rwa [← orthogonal_range_toEuclideanLin A]
  have hadd : r₁ + r₂ = r := Submodule.starProjection_add_starProjection_orthogonal r
  have hinner : ⟪r₁, r₂⟫_ℝ = 0 := (Submodule.mem_orthogonal R r₂).mp hr₂_orth r₁ hr₁
  have hpyth : ‖r‖ ^ 2 = ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 := by
    rw [← hadd, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero r₁ r₂ hinner
  have hAT : Aᵀ.toEuclideanLin r = Aᵀ.toEuclideanLin r₁ := by
    rw [← hadd, map_add, LinearMap.mem_ker.mp hr₂_ker, add_zero]
  exact ⟨hr₁, hr₂_ker, hadd, hinner, hpyth, hAT⟩

/-- On a nonempty finite index type, `λ_min(Aᵀ * A) = A.minSingularValue ^ 2`. -/
theorem minEigenvalue_transpose_mul_self_eq_sq_minSingularValue {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) :
    (isHermitian_transpose_mul_self_real A).minEigenvalue = A.minSingularValue ^ 2 := by
  classical
  have hG : (Aᵀ * A).IsHermitian := isHermitian_transpose_mul_self_real A
  rw [A.minSingularValue_def, hG.minEigenvalue_eq_eigenvalues₀_last]
  have hcomp : (Aᵀ * A).toEuclideanLin =
      LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
    rw [← toEuclideanLin_transpose_eq_adjoint]
    ext x i
    simp [Matrix.mulVec_mulVec]
  have hsym1 := isSymmetric_toEuclideanLin_iff.mpr hG
  have hsym2 := A.toEuclideanLin.isSymmetric_adjoint_comp_self
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hcomp hsym1 hsym2 finrank_euclideanSpace
  have h1 : hG.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      hsym2.eigenvalues finrank_euclideanSpace
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    simpa [Matrix.IsHermitian.eigenvalues₀] using congrFun hcongr _
  rw [h1, ← A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace]

/-- On a nonempty finite index type, `λ_max(Aᵀ * A) = ‖A‖ ^ 2`. -/
theorem maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) :
    (isHermitian_transpose_mul_self_real A).maxEigenvalue = ‖A‖ ^ 2 := by
  have hsq : ‖A‖ ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A
  rw [IsHermitian.maxEigenvalue_def, hsq]
  congr 1

/-- `Aᵀ * A` is positive definite if and only if `A.toEuclideanLin` is injective. -/
theorem posDef_transpose_mul_self_iff_injective {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    (Aᵀ * A).PosDef ↔ Function.Injective A.toEuclideanLin := by
  have hlin : Function.Injective A.toEuclideanLin ↔ Function.Injective A.mulVec := by
    refine ⟨fun h x y hxy ↦ congrArg WithLp.ofLp (h (by
      apply WithLp.ofLp_injective 2; simpa using hxy)),
      fun h x y hxy ↦ WithLp.ofLp_injective 2 (h (congrArg WithLp.ofLp hxy))⟩
  rw [hlin]
  refine ⟨fun h x y hxy ↦ h.mulVec_injective (by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]),
    fun h ↦ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self A h⟩

/-- `Aᵀ * A` is positive definite if and only if `A` has full column rank
`A.rank = Fintype.card n`. -/
theorem posDef_transpose_mul_self_iff_rank_eq_card {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (Aᵀ * A).PosDef ↔ A.rank = Fintype.card n := by
  classical
  rw [posDef_transpose_mul_self_iff_injective, A.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.ker_eq_bot.symm]
  have h := A.toEuclideanLin.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace] at h
  exact ⟨fun hker ↦ by rw [hker, finrank_bot ℝ (EuclideanSpace ℝ n), add_zero] at h; exact h,
    fun hr ↦ Submodule.finrank_eq_zero.mp (by omega)⟩

/-- `A * Aᵀ` is positive definite if and only if `A.toEuclideanLin` is surjective. -/
theorem posDef_self_mul_transpose_iff_surjective {m n : Type*}
    [Finite m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    (A * Aᵀ).PosDef ↔ Function.Surjective A.toEuclideanLin := by
  classical
  have := Fintype.ofFinite m
  have hsym : A * Aᵀ = (Aᵀ)ᵀ * Aᵀ := by simp
  rw [hsym, posDef_transpose_mul_self_iff_injective, ← LinearMap.ker_eq_bot,
    ← orthogonal_range_toEuclideanLin A, Submodule.orthogonal_eq_bot_iff,
    LinearMap.range_eq_top]

/-- `A * Aᵀ` is positive definite if and only if `A` has full row rank
`A.rank = Fintype.card m`. -/
theorem posDef_self_mul_transpose_iff_rank_eq_card {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ).PosDef ↔ A.rank = Fintype.card m := by
  have hsym : A * Aᵀ = (Aᵀ)ᵀ * Aᵀ := by simp
  rw [hsym, posDef_transpose_mul_self_iff_rank_eq_card, Matrix.rank_transpose]

/-- Coercivity of `Aᵀ` on `rg(A)`: for every `r ∈ LinearMap.range A.toEuclideanLin`,
`A.minPosSingularValue * ‖r‖ ≤ ‖Aᵀ.toEuclideanLin r‖`. -/
theorem minPosSingularValue_mul_norm_le_norm_transpose_of_mem_range {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    {r : EuclideanSpace ℝ m} (hr : r ∈ LinearMap.range A.toEuclideanLin) :
    A.minPosSingularValue * ‖r‖ ≤ ‖Aᵀ.toEuclideanLin r‖ := by
  rw [← minPosSingularValue_transpose A]
  exact minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker Aᵀ
    (by rwa [orthogonal_ker_toEuclideanLin_transpose])

/-- Squared coercivity of `Aᵀ` on `rg(A)`: for every `r ∈ LinearMap.range A.toEuclideanLin`,
`A.minPosSingularValue ^ 2 * ‖r‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin r‖ ^ 2`. -/
theorem sq_minPosSingularValue_mul_norm_sq_le_norm_transpose_sq_of_mem_range {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    {r : EuclideanSpace ℝ m} (hr : r ∈ LinearMap.range A.toEuclideanLin) :
    A.minPosSingularValue ^ 2 * ‖r‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin r‖ ^ 2 := by
  rw [← minPosSingularValue_transpose A]
  exact sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker Aᵀ
    (by rwa [orthogonal_ker_toEuclideanLin_transpose])

/-- Coercivity of `A` on `rg(Aᵀ)`: for every `u ∈ LinearMap.range Aᵀ.toEuclideanLin`,
`A.minPosSingularValue * ‖u‖ ≤ ‖A.toEuclideanLin u‖`. -/
theorem minPosSingularValue_mul_norm_le_of_mem_range_transpose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    {u : EuclideanSpace ℝ n} (hu : u ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    A.minPosSingularValue * ‖u‖ ≤ ‖A.toEuclideanLin u‖ :=
  minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker A
    (by rwa [orthogonal_ker_toEuclideanLin])

/-- Unconditional lower bound `λ_min(A * Aᵀ) * ‖r‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin r‖ ^ 2` for all
`r : EuclideanSpace ℝ m`. -/
theorem minEigenvalue_self_mul_transpose_mul_norm_sq_le_norm_transpose_sq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [Nonempty m]
    (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m) :
    (isHermitian_self_mul_transpose_real A).minEigenvalue * ‖r‖ ^ 2 ≤
      ‖Aᵀ.toEuclideanLin r‖ ^ 2 := by
  classical
  have hquad : ‖Aᵀ.toEuclideanLin r‖ ^ 2 = ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have hsym : (Aᵀ)ᴴ * (1 : Matrix n n ℝ) * Aᵀ = A * Aᵀ := by
      simp [conjTranspose_eq_transpose_of_trivial]
    have h := (Aᵀ).inner_toEuclideanLin_toEuclideanLin 1 r
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, hsym] using h
  rw [hquad]
  exact (isHermitian_self_mul_transpose_real A).minEigenvalue_mul_norm_sq_le_re_inner r

end KernelRangeGram

section GramAndContraction

/-- The quadratic form of `vecMulVec x x` at `y` equals `(x ⬝ᵥ y) ^ 2`. -/
theorem dotProduct_vecMulVec_self_mulVec {n : Type*} [Fintype n] (x y : n → ℝ) :
    y ⬝ᵥ vecMulVec x x *ᵥ y = (x ⬝ᵥ y) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Conjugation of `vecMulVec x x` by `A` gives `vecMulVec (A *ᵥ x) (A *ᵥ x)`. -/
theorem mul_vecMulVec_self_transpose {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    A * vecMulVec x x * Aᵀ = vecMulVec (A *ᵥ x) (A *ᵥ x) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- Pointwise Loewner sandwich for the normalized rank-one matrix `x xᵀ / ‖A x‖²` when `A` has
full column rank. Holds for every `x : n → ℝ`, including `x = 0` via totalized division. -/
theorem vecMulVec_div_norm_mulVec_sandwich {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    (hinj : Function.Injective A.toEuclideanLin) (x : n → ℝ) :
    ((‖A‖ ^ 2)⁻¹ • ((x ⬝ᵥ x)⁻¹ • vecMulVec x x)) ≤
        ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))⁻¹ • vecMulVec x x ∧
      ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))⁻¹ • vecMulVec x x ≤
        ((A.minSingularValue ^ 2)⁻¹ • ((x ⬝ᵥ x)⁻¹ • vecMulVec x x)) := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx
    let _ : Nonempty n := ⟨i₀⟩
    have hpsd : (vecMulVec x x).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star x
    have hx_pos : 0 < x ⬝ᵥ x := by
      rw [← real_norm_sq_eq_dotProduct (WithLp.toLp 2 x)]
      exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)) 2
    have hG_pd : (Aᵀ * A).PosDef := (posDef_transpose_mul_self_iff_injective A).mpr hinj
    have hG_herm : (Aᵀ * A).IsHermitian := isHermitian_transpose_mul_self_real A
    have hquad_eq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ * A) *ᵥ x := by
      calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
          = (x ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ x) := by rw [vecMul_transpose]
        _ = x ⬝ᵥ Aᵀ *ᵥ (A *ᵥ x) := by rw [← dotProduct_mulVec]
        _ = x ⬝ᵥ (Aᵀ * A) *ᵥ x := by rw [← mulVec_mulVec]
    have hlo_eig : hG_herm.minEigenvalue * (x ⬝ᵥ x) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [hquad_eq]; exact hG_herm.minEigenvalue_mul_dotProduct_le x
    have hhi_eig : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ hG_herm.maxEigenvalue * (x ⬝ᵥ x) := by
      rw [hquad_eq]; exact hG_herm.dotProduct_le_maxEigenvalue_mul x
    rw [minEigenvalue_transpose_mul_self_eq_sq_minSingularValue] at hlo_eig
    rw [maxEigenvalue_transpose_mul_self_eq_l2_opNorm_sq] at hhi_eig
    have hmin_sv_pos : 0 < A.minSingularValue ^ 2 := by
      rw [← minEigenvalue_transpose_mul_self_eq_sq_minSingularValue]
      exact hG_pd.minEigenvalue_pos
    have hAx_pos : 0 < (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := lt_of_lt_of_le (mul_pos hmin_sv_pos hx_pos) hlo_eig
    have h1 : (‖A‖ ^ 2)⁻¹ * (x ⬝ᵥ x)⁻¹ ≤ ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ hAx_pos (by simpa [mul_comm] using hhi_eig)
    have h2 : ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))⁻¹ ≤ (A.minSingularValue ^ 2)⁻¹ * (x ⬝ᵥ x)⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (mul_pos hmin_sv_pos hx_pos) (by simpa [mul_comm] using hlo_eig)
    exact ⟨by rw [Matrix.le_iff, smul_smul, ← sub_smul]; exact hpsd.smul (sub_nonneg.mpr h1),
      by rw [Matrix.le_iff, smul_smul, ← sub_smul]; exact hpsd.smul (sub_nonneg.mpr h2)⟩

/-- Congruence monotonicity in Loewner order: `M₁ ≤ M₂` implies `B * M₁ * Bᵀ ≤ B * M₂ * Bᵀ`. -/
theorem le_mul_transpose_mul_of_le {m n : Type*} [Finite m] [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (hM : M₁ ≤ M₂) (B : Matrix m n ℝ) :
    B * M₁ * Bᵀ ≤ B * M₂ * Bᵀ := by
  rw [Matrix.le_iff] at hM ⊢
  have hdiff : B * M₂ * Bᵀ - B * M₁ * Bᵀ = B * (M₂ - M₁) * Bᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same B

/-- Congruence monotonicity on the right in Loewner order: `M₁ ≤ M₂` implies
`Bᵀ * M₁ * B ≤ Bᵀ * M₂ * B`. -/
theorem transpose_mul_le_transpose_mul_of_le {m n : Type*} [Fintype m] [Finite n]
    {M₁ M₂ : Matrix m m ℝ} (hM : M₁ ≤ M₂) (B : Matrix m n ℝ) :
    Bᵀ * M₁ * B ≤ Bᵀ * M₂ * B := by
  simpa only [transpose_transpose] using le_mul_transpose_mul_of_le hM Bᵀ

/-- Upper Loewner bound `A * Aᵀ ≤ ‖A‖ ^ 2 • 1`. -/
theorem self_mul_transpose_le_l2_opNorm_sq_smul_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    A * Aᵀ ≤ ‖A‖ ^ 2 • (1 : Matrix m m ℝ) := by
  rw [le_smul_one_iff_dotProduct_le (isSymm_self_mul_transpose_rect A)]
  intro x
  have hnorm : ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 = x ⬝ᵥ (A * Aᵀ) *ᵥ x := by
    rw [← real_inner_self_eq_norm_sq]
    have hsym : (Aᵀ)ᴴ * (1 : Matrix n n ℝ) * Aᵀ = A * Aᵀ := by
      simp [conjTranspose_eq_transpose_of_trivial]
    have h := (Aᵀ).inner_toEuclideanLin_toEuclideanLin 1 (WithLp.toLp 2 x)
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, hsym] at h
    rw [h, real_inner_toEuclideanLin_eq_dotProduct]
  rw [← hnorm, ← real_norm_sq_eq_dotProduct (WithLp.toLp 2 x)]
  have hle := Aᵀ.l2_opNorm_mulVec (WithLp.toLp 2 x)
  have hnormT : ‖Aᵀ‖ = ‖A‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have heq : (EuclideanSpace.equiv n ℝ).symm (Aᵀ *ᵥ (WithLp.toLp 2 x).ofLp) =
      Aᵀ.toEuclideanLin (WithLp.toLp 2 x) := rfl
  rw [heq, hnormT] at hle
  calc ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2
      ≤ (‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖A‖ ^ 2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 := by ring

/-- Loewner congruence sandwich: if `α • 1 ≤ M ≤ β • 1` with `0 ≤ β`, then
`α • (A * Aᵀ) ≤ A * M * Aᵀ ≤ β • (A * Aᵀ) ≤ (β * ‖A‖ ^ 2) • 1`. -/
theorem mul_transpose_sandwich_of_smul_one_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {M : Matrix n n ℝ} {α β : ℝ}
    (hlo : α • (1 : Matrix n n ℝ) ≤ M) (hhi : M ≤ β • (1 : Matrix n n ℝ)) (hβ : 0 ≤ β) :
    α • (A * Aᵀ) ≤ A * M * Aᵀ ∧
      A * M * Aᵀ ≤ β • (A * Aᵀ) ∧
      A * M * Aᵀ ≤ (β * ‖A‖ ^ 2) • (1 : Matrix m m ℝ) := by
  have h1 : α • (A * Aᵀ) ≤ A * M * Aᵀ := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using
      le_mul_transpose_mul_of_le hlo A
  have h2 : A * M * Aᵀ ≤ β • (A * Aᵀ) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using
      le_mul_transpose_mul_of_le hhi A
  have h3 : β • (A * Aᵀ) ≤ (β * ‖A‖ ^ 2) • (1 : Matrix m m ℝ) := by
    have hAA := self_mul_transpose_le_l2_opNorm_sq_smul_one A
    rw [Matrix.le_iff] at hAA ⊢
    rw [← smul_smul, ← smul_sub]
    exact hAA.smul hβ
  exact ⟨h1, h2, h2.trans h3⟩

/-- For positive semidefinite real matrices `M` and `G`, `(M * G).trace ≥ 0`. -/
theorem trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {M G : Matrix n n ℝ} (hM : M.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ (M * G).trace := by
  classical
  have hGfac : CFC.sqrt G * (CFC.sqrt G)ᵀ = G := hG.sqrt_mul_transpose_sqrt
  rw [← hGfac, ← Matrix.mul_assoc, trace_mul_comm (M * CFC.sqrt G) (CFC.sqrt G)ᵀ,
    ← Matrix.mul_assoc]
  have hconj : ((CFC.sqrt G)ᵀ * M * CFC.sqrt G).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hM.conjTranspose_mul_mul_same (CFC.sqrt G)
  exact hconj.trace_nonneg

/-- Trace monotonicity against a positive semidefinite matrix: if `0 ≤ G` and `M₁ ≤ M₂`, then
`(M₁ * G).trace ≤ (M₂ * G).trace`. -/
theorem trace_mul_le_trace_mul_of_le {n : Type*} [Fintype n]
    {M₁ M₂ G : Matrix n n ℝ} (hG : 0 ≤ G) (hM : M₁ ≤ M₂) :
    (M₁ * G).trace ≤ (M₂ * G).trace := by
  have hnonneg : 0 ≤ ((M₂ - M₁) * G).trace :=
    trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hM) (Matrix.nonneg_iff_posSemidef.mp hG)
  rwa [Matrix.sub_mul, trace_sub, sub_nonneg] at hnonneg

/-- Real congruence of a symmetric matrix `M` by `A` preserves `IsHermitian`:
`(A * M * Aᵀ).IsHermitian`. -/
theorem isHermitian_mul_mul_transpose {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (A * M * Aᵀ).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isHermitian_mul_mul_conjTranspose A hM

/-- Random-descent quadratic contraction bound via `λ_min(A * M * Aᵀ)`:
`r ⬝ᵥ r - (Aᵀ *ᵥ r) ⬝ᵥ M *ᵥ (Aᵀ *ᵥ r) ≤ (1 - λ_min(A * M * Aᵀ)) * (r ⬝ᵥ r)`. -/
theorem dotProduct_sub_mul_transpose_le {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [Nonempty m]
    (A : Matrix m n ℝ) {M : Matrix n n ℝ} (hM : M.IsHermitian) (r : m → ℝ) :
    r ⬝ᵥ r - (Aᵀ *ᵥ r) ⬝ᵥ M *ᵥ (Aᵀ *ᵥ r) ≤
      (1 - (isHermitian_mul_mul_transpose A hM).minEigenvalue) * (r ⬝ᵥ r) := by
  have hquad : (Aᵀ *ᵥ r) ⬝ᵥ M *ᵥ (Aᵀ *ᵥ r) = r ⬝ᵥ (A * M * Aᵀ) *ᵥ r := by
    calc (Aᵀ *ᵥ r) ⬝ᵥ M *ᵥ (Aᵀ *ᵥ r)
        = (r ᵥ* A) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ r)) := by rw [mulVec_transpose]
      _ = r ⬝ᵥ (A *ᵥ (M *ᵥ (Aᵀ *ᵥ r))) := by rw [← dotProduct_mulVec]
      _ = r ⬝ᵥ (A * M * Aᵀ) *ᵥ r := by simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hmin := (isHermitian_mul_mul_transpose A hM).minEigenvalue_mul_dotProduct_le r
  rw [hquad]; linarith

/-- Range-restricted random-descent contraction bound via `λ_min(M)` and `A.minPosSingularValue`:
for `r ∈ LinearMap.range A.toEuclideanLin` and `M.PosSemidef`,
`‖r‖ ^ 2 - ⟪Aᵀ r, M (Aᵀ r)⟫ ≤ (1 - λ_min(M) * A.minPosSingularValue ^ 2) * ‖r‖ ^ 2`. -/
theorem norm_sq_sub_inner_mul_transpose_le_of_mem_range {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {r : EuclideanSpace ℝ m} (hr : r ∈ LinearMap.range A.toEuclideanLin) :
    ‖r‖ ^ 2 - ⟪Aᵀ.toEuclideanLin r, M.toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ ≤
      (1 - hM.isHermitian.minEigenvalue * A.minPosSingularValue ^ 2) * ‖r‖ ^ 2 := by
  have hmin_nn : 0 ≤ hM.isHermitian.minEigenvalue :=
    hM.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hM
  have hcoerc := sq_minPosSingularValue_mul_norm_sq_le_norm_transpose_sq_of_mem_range A hr
  have hM_lo := hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (Aᵀ.toEuclideanLin r)
  simp only [RCLike.re_to_real] at hM_lo
  have hbound : hM.isHermitian.minEigenvalue * A.minPosSingularValue ^ 2 * ‖r‖ ^ 2 ≤
      ⟪Aᵀ.toEuclideanLin r, M.toEuclideanLin (Aᵀ.toEuclideanLin r)⟫_ℝ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcoerc hmin_nn).trans hM_lo
  linarith

/-- For every `x : n → ℝ`, the normalized rank-one output matrix
`A * (((A *ᵥ x) ⬝ᵥ (A *ᵥ x))⁻¹ • vecMulVec x x) * Aᵀ` is bounded above by `1` in Loewner order.
-/
theorem mul_normalized_vecMulVec_transpose_le_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix m n ℝ) (x : n → ℝ) :
    A * (((A *ᵥ x) ⬝ᵥ (A *ᵥ x))⁻¹ • vecMulVec x x) * Aᵀ ≤ (1 : Matrix m m ℝ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_self_transpose]
  by_cases hAx : A *ᵥ x = 0
  · rw [hAx, zero_vecMulVec, smul_zero, Matrix.le_iff, sub_zero]
    exact PosSemidef.one
  · have hAx_pos : 0 < (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← real_norm_sq_eq_dotProduct (WithLp.toLp 2 (A *ᵥ x))]
      exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hAx (congrArg WithLp.ofLp h0)) 2
    rw [← one_smul ℝ (1 : Matrix m m ℝ), le_smul_one_iff_dotProduct_le]
    · intro y
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec, one_mul]
      have hcs : ((A *ᵥ x) ⬝ᵥ y) ^ 2 ≤ ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ y) := by
        have hin := abs_real_inner_le_norm (WithLp.toLp 2 (A *ᵥ x)) (WithLp.toLp 2 y)
        have hsq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hin 2)
        rwa [mul_pow, real_inner_toLp_eq_dotProduct, real_norm_sq_eq_dotProduct,
          real_norm_sq_eq_dotProduct] at hsq
      exact (inv_mul_le_iff₀ hAx_pos).mpr hcs
    · rw [IsSymm, transpose_smul, transpose_vecMulVec]

/-- For an orthogonal matrix `U` with `M = U * diagonal d * Uᵀ`, each column `U.col i` is an
eigenvector of `M` with eigenvalue `d i`. -/
theorem mulVec_orthogonal_col_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (d : n → ℝ)
    (hM : M = U * diagonal d * Uᵀ) (i : n) :
    M *ᵥ U.col i = d i • U.col i := by
  have hUTcol : Uᵀ *ᵥ U.col i = Pi.single i 1 := by
    ext j; rw [mulVec_apply, row_transpose]
    simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using
      col_dotProduct_col_of_mem_orthogonalGroup hU j i
  rw [hM, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hUTcol]
  have hdiag : diagonal d *ᵥ Pi.single i 1 = d i • Pi.single i 1 := by
    ext j; by_cases hji : j = i <;> simp [hji]
  rw [hdiag, mulVec_smul, mulVec_single_one]

/-- If `U ∈ orthogonalGroup n ℝ` and `(Uᵀ * M * U) i j = 0` for all `i ≠ j`, then `M` is
orthogonally diagonalized as `U * diagonal (fun i ↦ U.col i ⬝ᵥ M *ᵥ U.col i) * Uᵀ`, is
symmetric, has each column `U.col i` as an eigenvector, and has spectrum `Set.range μ`. -/
theorem eq_mul_diagonal_transpose_of_offDiag_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {U M : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ)
    (hoff : ∀ i j, i ≠ j → (Uᵀ * M * U) i j = 0) :
    let μ : n → ℝ := fun i ↦ U.col i ⬝ᵥ M *ᵥ U.col i
    M = U * diagonal μ * Uᵀ ∧ M.IsSymm ∧
      (∀ i, M *ᵥ U.col i = μ i • U.col i) ∧ spectrum ℝ M = Set.range μ := by
  dsimp only
  have hUUT : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hU
  set μ : n → ℝ := fun i ↦ U.col i ⬝ᵥ M *ᵥ U.col i
  have hdiag_entry (i : n) : (Uᵀ * M * U) i i = μ i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, μ, dotProduct, mulVec, col_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hdiag : Uᵀ * M * U = diagonal μ := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hdiag_entry i, diagonal_apply_eq]
    · rw [hoff i j hij, diagonal_apply_ne _ hij]
  have hM_eq : M = U * diagonal μ * Uᵀ := by
    calc M = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * M * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal μ * Uᵀ := by rw [hdiag]
  have hM_sym : M.IsSymm := by
    rw [hM_eq, IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  refine ⟨hM_eq, hM_sym, fun i ↦ mulVec_orthogonal_col_eq_smul hU μ hM_eq i, ?_⟩
  let u : (Matrix n n ℝ)ˣ := ⟨U, Uᵀ, hUUT, (mem_orthogonalGroup_iff' n ℝ).mp hU⟩
  rw [show spectrum ℝ M = spectrum ℝ (diagonal μ) from by
    rw [hM_eq]; exact spectrum.units_conjugate (R := ℝ) (u := u) (a := diagonal μ)]
  ext r
  have halg : algebraMap ℝ (Matrix n n ℝ) r = diagonal (fun _ ↦ r) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]
  rw [spectrum.mem_iff, halg, Matrix.diagonal_sub (fun _ : n ↦ r) μ, isUnit_iff_isUnit_det,
    det_diagonal, isUnit_iff_ne_zero, ne_eq, not_not, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

end GramAndContraction

end Papers.arxiv_2306_01946

end

end
