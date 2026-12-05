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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Entrywise Matrix Expectations and Loewner Spectral Bridges

Supporting entrywise expectation, symmetric/PSD Loewner order characterizations, polynomial
functional calculus bounds, and SGDAS step-matrix contraction norms for `arXiv:2306.01946v2`.

## Main declarations

- **Entrywise matrix expectation tools**: `entryIntegral`, `entryIntegral_def`,
  `entryIntegral_apply`, `dotProduct_entryIntegral_mulVec`, `mul_entryIntegral_mul`,
  `trace_entryIntegral`, `isSymm_entryIntegral`, `posSemidef_entryIntegral`,
  `le_entryIntegral_of_le`, `entryIntegral_le_of_le`.
- **Symmetric, PSD/PD, and Loewner order bridge**: `le_iff_dotProduct_mulVec_le`,
  `le_iff_inner_toEuclideanLin_le`, `le_smul_one_iff_dotProduct_le`,
  `smul_one_le_iff_le_dotProduct`, `le_smul_one_iff_inner_le`, `smul_one_le_iff_le_inner`,
  `smul_one_le_iff_le_minEigenvalue`, `le_smul_one_iff_maxEigenvalue_le`,
  `minEigenvalue_smul_one_le`, `le_maxEigenvalue_smul_one`, `isHermitian_of_le_smul_one`,
  `isHermitian_of_smul_one_le`, `l2_opNorm_le_of_neg_smul_one_le_of_le_smul_one`,
  `l2_opNorm_le_of_nonneg_of_le_smul_one`, `l2_opNorm_le_iff_neg_smul_one_le_and_le_smul_one`,
  `l2_opNorm_pow_le`, `isHermitian_aeval`, `aeval_eq_eigenvectorUnitary_mul_diagonal`,
  `l2_opNorm_aeval_eq_pi_norm`, `dotProduct_aeval_le_of_eval_le`,
  `posSemidef_one_sub_sgdas_step`, `l2_opNorm_one_sub_sgdas_step_eq_max`.
- **Witness**: `spectralTools_loewner_contraction_witness_fin_two`.

## Source correspondence

Supports `ip_article.tex`:
- Section `\label{sec:notation}`, and `\label{prop:expectation-M-AMA}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

section EntrywiseIntegral

/-- Entrywise expectation of a random matrix `X : Ω → Matrix m n ℝ` with respect to `μ`. -/
def entryIntegral {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ ω, X ω i j ∂μ

/-- Definitional expansion of `entryIntegral`. -/
theorem entryIntegral_def {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Matrix m n ℝ) :
    entryIntegral μ X = Matrix.of fun i j ↦ ∫ ω, X ω i j ∂μ := by rfl

@[simp, grind =]
theorem entryIntegral_apply {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → Matrix m n ℝ) (i : m) (j : n) :
    entryIntegral μ X i j = ∫ ω, X ω i j ∂μ := by rfl

/-- Entrywise expectation of a random matrix commutes with bilinear forms:
`u ⬝ᵥ entryIntegral μ X *ᵥ v = ∫ ω, u ⬝ᵥ X ω *ᵥ v ∂μ`. -/
theorem dotProduct_entryIntegral_mulVec {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] (μ : Measure Ω) {X : Ω → Matrix m n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ) (u : m → ℝ) (v : n → ℝ) :
    u ⬝ᵥ entryIntegral μ X *ᵥ v = ∫ ω, u ⬝ᵥ X ω *ᵥ v ∂μ := by
  have hpt (ω : Ω) : u ⬝ᵥ X ω *ᵥ v = ∑ i : m, ∑ j : n, u i * (X ω i j * v j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  simp_rw [hpt]
  have hint (i : m) : Integrable (fun ω ↦ ∑ j : n, u i * (X ω i j * v j)) μ :=
    integrable_finsetSum _ fun j _ ↦ ((hX i j).mul_const (v j)).const_mul (u i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp only [dotProduct, mulVec, entryIntegral_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ ((hX i j).mul_const (v j)).const_mul (u i)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_mul_const]

/-- Entrywise expectation of a random matrix commutes with matrix multiplication:
`A * entryIntegral μ X * B = entryIntegral μ fun ω ↦ A * X ω * B`. -/
theorem mul_entryIntegral_mul {Ω l m n o : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] (μ : Measure Ω) {X : Ω → Matrix m n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ)
    (A : Matrix l m ℝ) (B : Matrix n o ℝ) :
    A * entryIntegral μ X * B = entryIntegral μ fun ω ↦ A * X ω * B := by
  ext r c
  have hentry (M : Matrix m n ℝ) : (A * M * B) r c = (A.row r) ⬝ᵥ M *ᵥ (B.col c) := by
    simp only [Matrix.mul_apply, dotProduct, mulVec, row_apply, col_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [entryIntegral_apply, hentry]
  exact dotProduct_entryIntegral_mulVec μ hX (A.row r) (B.col c)

/-- Entrywise expectation commutes with matrix trace:
`(entryIntegral μ X).trace = ∫ ω, (X ω).trace ∂μ`. -/
theorem trace_entryIntegral {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (μ : Measure Ω) {X : Ω → Matrix n n ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i i) μ) :
    (entryIntegral μ X).trace = ∫ ω, (X ω).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, entryIntegral_apply]
  exact (integral_finsetSum Finset.univ fun i _ ↦ hX i).symm

/-- Entrywise expectation preserves matrix symmetry. -/
theorem isSymm_entryIntegral {Ω n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → Matrix n n ℝ} (hX_sym : ∀ᵐ ω ∂μ, (X ω).IsSymm) :
    (entryIntegral μ X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, entryIntegral_apply]
  exact integral_congr_ae (hX_sym.mono fun ω hω ↦ congrFun (congrFun hω i) j)

/-- Entrywise expectation preserves positive semidefiniteness. -/
theorem posSemidef_entryIntegral {Ω n : Type*} [MeasurableSpace Ω] [Finite n]
    (μ : Measure Ω) {X : Ω → Matrix n n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ) (hX_psd : ∀ᵐ ω ∂μ, (X ω).PosSemidef) :
    (entryIntegral μ X).PosSemidef := by
  have := Fintype.ofFinite n
  have hsym := isSymm_entryIntegral μ
    (hX_psd.mono fun _ hω ↦ isHermitian_iff_isSymm.mp hω.isHermitian)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym) fun x ↦ ?_
  rw [star_trivial, dotProduct_entryIntegral_mulVec μ hX x x]
  refine integral_nonneg_of_ae (hX_psd.mono fun ω hω ↦ ?_)
  exact show (0 : ℝ) ≤ x ⬝ᵥ X ω *ᵥ x from by
    simpa only [star_trivial] using hω.dotProduct_mulVec_nonneg x

/-- Under a probability measure, `∀ᵐ ω, L ≤ X ω` implies `L ≤ entryIntegral μ X`. -/
theorem le_entryIntegral_of_le {Ω n : Type*} [MeasurableSpace Ω] [Finite n]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Matrix n n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ)
    {L : Matrix n n ℝ} (hL : ∀ᵐ ω ∂μ, L ≤ X ω) :
    L ≤ entryIntegral μ X := by
  have := Fintype.ofFinite n
  rw [Matrix.le_iff]
  have hsub : entryIntegral μ X - L = entryIntegral μ fun ω ↦ X ω - L := by
    ext i j
    simp only [Matrix.sub_apply, entryIntegral_apply]
    rw [integral_sub (hX i j) (integrable_const _), integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hsub]
  exact posSemidef_entryIntegral μ (fun i j ↦ (hX i j).sub (integrable_const _))
    (hL.mono fun _ h ↦ Matrix.le_iff.mp h)

/-- Under a probability measure, `∀ᵐ ω, X ω ≤ U` implies `entryIntegral μ X ≤ U`. -/
theorem entryIntegral_le_of_le {Ω n : Type*} [MeasurableSpace Ω] [Finite n]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Matrix n n ℝ}
    (hX : ∀ i j, Integrable (fun ω ↦ X ω i j) μ)
    {U : Matrix n n ℝ} (hU : ∀ᵐ ω ∂μ, X ω ≤ U) :
    entryIntegral μ X ≤ U := by
  have := Fintype.ofFinite n
  rw [Matrix.le_iff]
  have hsub : U - entryIntegral μ X = entryIntegral μ fun ω ↦ U - X ω := by
    ext i j
    simp only [Matrix.sub_apply, entryIntegral_apply]
    rw [integral_sub (integrable_const _) (hX i j), integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hsub]
  exact posSemidef_entryIntegral μ (fun i j ↦ (integrable_const _).sub (hX i j))
    (hU.mono fun _ h ↦ Matrix.le_iff.mp h)

end EntrywiseIntegral

/-! ### Symmetric, PSD/PD, and Loewner Order Bridge -/

section LoewnerBridge

private lemma real_inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp :=
  inner_toEuclideanCLM A x x

private lemma real_norm_sq_eq_dotProduct {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma isHermitian_smul_one_real {n : Type*} [DecidableEq n] (α : ℝ) :
    (α • (1 : Matrix n n ℝ)).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_one]

/-- In the Loewner order on real symmetric matrices, `A ≤ B` iff `x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x`
for all `x`. -/
theorem le_iff_dotProduct_mulVec_le {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    A ≤ B ↔ ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hsub : (B - A).IsHermitian := isHermitian_iff_isSymm.mpr (hB.sub hA)
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hsub, fun x ↦ ?_⟩⟩
  · have hx := h x
    simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hx
    exact hx
  · simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h x

/-- In the Loewner order on real symmetric matrices, `A ≤ B` iff `⟪x, A x⟫ ≤ ⟪x, B x⟫` for all
`x : EuclideanSpace ℝ n`. -/
theorem le_iff_inner_toEuclideanLin_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    A ≤ B ↔ ∀ x : EuclideanSpace ℝ n, ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  rw [le_iff_dotProduct_mulVec_le hA hB]
  exact ⟨fun h x ↦ by simpa only [real_inner_toEuclideanLin_eq_dotProduct] using h x.ofLp,
    fun h x ↦ by simpa only [real_inner_toEuclideanLin_eq_dotProduct] using h (WithLp.toLp 2 x)⟩

/-- For a real symmetric matrix `M`, `M ≤ α • 1` iff `x ⬝ᵥ M *ᵥ x ≤ α * (x ⬝ᵥ x)` for all
`x`. -/
theorem le_smul_one_iff_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (α : ℝ) :
    M ≤ α • (1 : Matrix n n ℝ) ↔ ∀ x : n → ℝ, x ⬝ᵥ M *ᵥ x ≤ α * (x ⬝ᵥ x) := by
  have hI : (α • (1 : Matrix n n ℝ)).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_smul_one_real α)
  rw [le_iff_dotProduct_mulVec_le hM hI]
  simp [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- For a real symmetric matrix `M`, `α • 1 ≤ M` iff `α * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x` for all
`x`. -/
theorem smul_one_le_iff_le_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (α : ℝ) :
    α • (1 : Matrix n n ℝ) ≤ M ↔ ∀ x : n → ℝ, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  have hI : (α • (1 : Matrix n n ℝ)).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_smul_one_real α)
  rw [le_iff_dotProduct_mulVec_le hI hM]
  simp [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- For a real symmetric matrix `M`, `M ≤ α • 1` iff `⟪x, M x⟫ ≤ α * ‖x‖ ^ 2` on
`EuclideanSpace ℝ n`. -/
theorem le_smul_one_iff_inner_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (α : ℝ) :
    M ≤ α • (1 : Matrix n n ℝ) ↔
      ∀ x : EuclideanSpace ℝ n, ⟪x, M.toEuclideanLin x⟫_ℝ ≤ α * ‖x‖ ^ 2 := by
  rw [le_smul_one_iff_dotProduct_le hM α]
  exact ⟨fun h x ↦ by
      simpa only [real_inner_toEuclideanLin_eq_dotProduct, real_norm_sq_eq_dotProduct] using
        h x.ofLp,
    fun h x ↦ by
      simpa only [real_inner_toEuclideanLin_eq_dotProduct, real_norm_sq_eq_dotProduct] using
        h (WithLp.toLp 2 x)⟩

/-- For a real symmetric matrix `M`, `α • 1 ≤ M` iff `α * ‖x‖ ^ 2 ≤ ⟪x, M x⟫` on
`EuclideanSpace ℝ n`. -/
theorem smul_one_le_iff_le_inner {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (α : ℝ) :
    α • (1 : Matrix n n ℝ) ≤ M ↔
      ∀ x : EuclideanSpace ℝ n, α * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [smul_one_le_iff_le_dotProduct hM α]
  exact ⟨fun h x ↦ by
      simpa only [real_inner_toEuclideanLin_eq_dotProduct, real_norm_sq_eq_dotProduct] using
        h x.ofLp,
    fun h x ↦ by
      simpa only [real_inner_toEuclideanLin_eq_dotProduct, real_norm_sq_eq_dotProduct] using
        h (WithLp.toLp 2 x)⟩

private lemma exists_unit_dotProduct_eq_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (i : n) :
    ∃ x : n → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ M *ᵥ x = hM.eigenvalues i := by
  let v := hM.eigenvectorBasis i
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← real_norm_sq_eq_dotProduct v, hM.eigenvectorBasis.norm_eq_one i, one_pow]
  refine ⟨v.ofLp, hnorm, ?_⟩
  have hv := hM.mulVec_eigenvectorBasis i
  rw [hv, dotProduct_smul, smul_eq_mul, hnorm, mul_one]

/-- On a nonempty finite index type, `α • 1 ≤ M` holds for a symmetric real matrix `M` iff
`α ≤ λ_min(M)`. -/
theorem smul_one_le_iff_le_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (α : ℝ) :
    α • (1 : Matrix n n ℝ) ≤ M ↔ α ≤ hM.minEigenvalue := by
  rw [smul_one_le_iff_le_dotProduct (isHermitian_iff_isSymm.mp hM) α]
  refine ⟨fun h ↦ ?_, fun hα x ↦ (mul_le_mul_of_nonneg_right hα
    (dotProduct_self_star_nonneg x)).trans (hM.minEigenvalue_mul_dotProduct_le x)⟩
  obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨x, hx1, hxeig⟩ := exists_unit_dotProduct_eq_eigenvalue hM i
  have hx := h x
  rwa [hx1, mul_one, hxeig, hi] at hx

/-- On a nonempty finite index type, `M ≤ β • 1` holds for a symmetric real matrix `M` iff
`λ_max(M) ≤ β`. -/
theorem le_smul_one_iff_maxEigenvalue_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (β : ℝ) :
    M ≤ β • (1 : Matrix n n ℝ) ↔ hM.maxEigenvalue ≤ β := by
  rw [le_smul_one_iff_dotProduct_le (isHermitian_iff_isSymm.mp hM) β]
  refine ⟨fun h ↦ ?_, fun hβ x ↦ (hM.dotProduct_le_maxEigenvalue_mul x).trans
    (mul_le_mul_of_nonneg_right hβ (dotProduct_self_star_nonneg x))⟩
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨x, hx1, hxeig⟩ := exists_unit_dotProduct_eq_eigenvalue hM i
  have hx := h x
  rwa [hx1, mul_one, hxeig, hi] at hx

/-- A real symmetric matrix is bounded below in Loewner order by `λ_min(M) • 1`. -/
theorem minEigenvalue_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    hM.minEigenvalue • (1 : Matrix n n ℝ) ≤ M :=
  (smul_one_le_iff_le_minEigenvalue hM hM.minEigenvalue).mpr le_rfl

/-- A real symmetric matrix is bounded above in Loewner order by `λ_max(M) • 1`. -/
theorem le_maxEigenvalue_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M ≤ hM.maxEigenvalue • (1 : Matrix n n ℝ) :=
  (le_smul_one_iff_maxEigenvalue_le hM hM.maxEigenvalue).mpr le_rfl

/-- Any matrix satisfying `M ≤ c • 1` in Loewner order is Hermitian. -/
theorem isHermitian_of_le_smul_one {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} {c : ℝ} (hM : M ≤ c • (1 : Matrix n n ℝ)) : M.IsHermitian := by
  have hsub : (c • (1 : Matrix n n ℝ) - M).IsHermitian := (Matrix.le_iff.mp hM).isHermitian
  simpa using (isHermitian_smul_one_real (n := n) c).sub hsub

/-- Any matrix satisfying `c • 1 ≤ M` in Loewner order is Hermitian. -/
theorem isHermitian_of_smul_one_le {n : Type*} [DecidableEq n]
    {M : Matrix n n ℝ} {c : ℝ} (hM : c • (1 : Matrix n n ℝ) ≤ M) : M.IsHermitian := by
  have hsub : (M - c • (1 : Matrix n n ℝ)).IsHermitian := (Matrix.le_iff.mp hM).isHermitian
  simpa using hsub.add (isHermitian_smul_one_real (n := n) c)

/-- On a nonempty finite index type, a symmetric real matrix has Euclidean operator norm at most
`c` iff `-(c • 1) ≤ M` and `M ≤ c • 1`. -/
theorem l2_opNorm_le_iff_neg_smul_one_le_and_le_smul_one
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (c : ℝ) :
    ‖M‖ ≤ c ↔ -(c • (1 : Matrix n n ℝ)) ≤ M ∧ M ≤ c • (1 : Matrix n n ℝ) := by
  rw [hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, max_le_iff, abs_le, abs_le,
    ← neg_smul, smul_one_le_iff_le_minEigenvalue hM (-c),
    le_smul_one_iff_maxEigenvalue_le hM c]
  have hle : hM.minEigenvalue ≤ hM.maxEigenvalue := hM.minEigenvalue_le_maxEigenvalue
  exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨h1, h4⟩, fun ⟨h1, h4⟩ ↦ ⟨⟨h1, hle.trans h4⟩, ⟨h1.trans hle, h4⟩⟩⟩

/-- If `-(c • 1) ≤ M` and `M ≤ c • 1` with `0 ≤ c`, then `‖M‖ ≤ c`. -/
theorem l2_opNorm_le_of_neg_smul_one_le_of_le_smul_one
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (c : ℝ) (hc : 0 ≤ c)
    (hlo : -(c • (1 : Matrix n n ℝ)) ≤ M) (hhi : M ≤ c • (1 : Matrix n n ℝ)) :
    ‖M‖ ≤ c := by
  by_cases hn : Nonempty n
  · exact (l2_opNorm_le_iff_neg_smul_one_le_and_le_smul_one
      (isHermitian_of_le_smul_one hhi) c).mpr ⟨hlo, hhi⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hM0 : M = 0 := Subsingleton.elim _ _
    simpa [hM0] using hc

/-- If `0 ≤ M` and `M ≤ c • 1` with `0 ≤ c`, then `‖M‖ ≤ c`. -/
theorem l2_opNorm_le_of_nonneg_of_le_smul_one
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (c : ℝ) (hc : 0 ≤ c) (h0 : 0 ≤ M) (hhi : M ≤ c • (1 : Matrix n n ℝ)) :
    ‖M‖ ≤ c := by
  have hneg : -(c • (1 : Matrix n n ℝ)) ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_neg, ← Matrix.nonneg_iff_posSemidef]
    exact (PosSemidef.one.smul hc).nonneg
  exact l2_opNorm_le_of_neg_smul_one_le_of_le_smul_one c hc (hneg.trans h0) hhi

/-- Power norm submultiplicativity in the `L2Operator` scope: `‖M ^ k‖ ≤ ‖M‖ ^ k`. -/
theorem l2_opNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : ℕ) : ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero => simpa using l2_opNorm_one_le (n := n) (𝕜 := ℝ)
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- Evaluating a real polynomial on a real symmetric matrix yields a real symmetric matrix. -/
theorem isHermitian_aeval {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : Polynomial ℝ) :
    (Polynomial.aeval M p).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  have hMT : Mᵀ = M := isHermitian_iff_isSymm.mp hM
  refine Polynomial.induction_on' p (fun p q hp hq ↦ by simpa only [map_add] using hp.add hq)
    fun k a ↦ ?_
  simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    IsSymm, transpose_smul, transpose_pow, hMT]

/-- Spectral diagonalization of `Polynomial.aeval M p` in the eigenvector unitary basis of `M`. -/
theorem aeval_eq_eigenvectorUnitary_mul_diagonal
    {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (p : Polynomial ℝ) :
    Polynomial.aeval M p =
      (hM.eigenvectorUnitary : Matrix n n ℝ) *
        diagonal (fun i ↦ p.eval (hM.eigenvalues i)) *
        star (hM.eigenvectorUnitary : Matrix n n ℝ) := by
  let U := hM.eigenvectorUnitary
  have hspec : M = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal hM.eigenvalues) :=
    hM.spectral_theorem
  have hdiag : diagonal hM.eigenvalues = diagonalAlgHom ℝ (n := n) (α := ℝ) hM.eigenvalues := rfl
  let conjAlg : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℝ :=
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U).toAlgEquiv.toAlgHom
  have hconj_app (X : Matrix n n ℝ) :
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U X = conjAlg X := rfl
  have hpi : Polynomial.aeval hM.eigenvalues p = fun i ↦ p.eval (hM.eigenvalues i) := by
    ext i
    simp [Polynomial.aeval_def, Polynomial.eval_eq_sum_range]
  conv_lhs =>
    rw [hspec, hconj_app, Polynomial.aeval_algHom_apply conjAlg, hdiag,
      Polynomial.aeval_algHom_apply (diagonalAlgHom ℝ (n := n) (α := ℝ)), hpi]
  rfl

/-- The Euclidean operator norm of `Polynomial.aeval M p` for a real symmetric matrix `M` equals
the sup norm of `fun i ↦ p.eval (hM.eigenvalues i)`. -/
theorem l2_opNorm_aeval_eq_pi_norm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : Polynomial ℝ) :
    ‖Polynomial.aeval M p‖ = ‖fun i ↦ p.eval (hM.eigenvalues i)‖ := by
  rw [aeval_eq_eigenvectorUnitary_mul_diagonal hM p]
  change ‖(hM.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i ↦ p.eval (hM.eigenvalues i)) *
      ((star hM.eigenvectorUnitary : unitaryGroup n ℝ) : Matrix n n ℝ)‖ = _
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

/-- If `p.eval (hM.eigenvalues i) ≤ ρ` for every eigenvalue of `M`, then
`x ⬝ᵥ (Polynomial.aeval M p) *ᵥ x ≤ ρ * (x ⬝ᵥ x)` for all `x`. -/
theorem dotProduct_aeval_le_of_eval_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (p : Polynomial ℝ) {ρ : ℝ}
    (hρ : ∀ i, p.eval (hM.eigenvalues i) ≤ ρ) (x : n → ℝ) :
    x ⬝ᵥ (Polynomial.aeval M p) *ᵥ x ≤ ρ * (x ⬝ᵥ x) := by
  have hpH : (Polynomial.aeval M p).IsSymm := isHermitian_iff_isSymm.mp (isHermitian_aeval hM p)
  refine (le_smul_one_iff_dotProduct_le hpH ρ).mp ?_ x
  rw [Matrix.le_iff]
  have hU := aeval_eq_eigenvectorUnitary_mul_diagonal hM p
  let U : Matrix n n ℝ := hM.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiff : ρ • (1 : Matrix n n ℝ) - Polynomial.aeval M p =
      (star U)ᴴ * diagonal (fun i ↦ ρ - p.eval (hM.eigenvalues i)) * star U := by
    rw [conjTranspose_eq_transpose_of_trivial]
    have hstarT : (star U)ᵀ = U := by simp [U, star_eq_conjTranspose]
    rw [hstarT, hU]
    calc ρ • (1 : Matrix n n ℝ) - U * diagonal (fun i ↦ p.eval (hM.eigenvalues i)) * star U
        = U * (ρ • (1 : Matrix n n ℝ) - diagonal (fun i ↦ p.eval (hM.eigenvalues i))) *
            star U := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
            hU_mul]
      _ = U * diagonal (fun i ↦ ρ - p.eval (hM.eigenvalues i)) * star U := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  refine PosSemidef.conjTranspose_mul_mul_same ?_ (star U)
  rw [posSemidef_diagonal_iff]
  exact fun i ↦ sub_nonneg.mpr (hρ i)

private lemma sgdas_step_poly_aeval {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) (τ c : ℝ) :
    Polynomial.aeval G
        (1 - Polynomial.C τ * Polynomial.X *
          (Polynomial.C 2 - Polynomial.C (τ * c) * Polynomial.X)) =
      1 - τ • G * ((2 : ℝ) • 1 - (τ * c) • G) := by
  simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]

private lemma sgdas_poly_eval (τ c μ : ℝ) :
    (1 - Polynomial.C τ * Polynomial.X *
        (Polynomial.C 2 - Polynomial.C (τ * c) * Polynomial.X)).eval μ =
      1 - τ * μ * (2 - τ * c * μ) := by
  simp

private lemma sgdas_poly_nonneg_of_one_le {τ c μ : ℝ} (hc : 1 ≤ c) :
    0 ≤ 1 - τ * μ * (2 - τ * c * μ) := by
  have hid : 1 - τ * μ * (2 - τ * c * μ) = (1 - τ * μ) ^ 2 + τ ^ 2 * (c - 1) * μ ^ 2 := by ring
  rw [hid]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc)) (sq_nonneg _))

private lemma quadratic_convex_le_endpoints {τ c a b μ : ℝ} (hc : 0 ≤ c)
    (ha : a ≤ μ) (hb : μ ≤ b) :
    1 - τ * μ * (2 - τ * c * μ) ≤
      max (1 - τ * a * (2 - τ * c * a)) (1 - τ * b * (2 - τ * c * b)) := by
  rcases eq_or_lt_of_le (ha.trans hb) with hab | hab
  · have hμ : μ = a := le_antisymm (hb.trans_eq hab.symm) ha
    subst hμ
    exact le_max_left _ _
  · set M := max (1 - τ * a * (2 - τ * c * a)) (1 - τ * b * (2 - τ * c * b))
    have hdiff : (b - μ) * (1 - τ * a * (2 - τ * c * a)) +
        (μ - a) * (1 - τ * b * (2 - τ * c * b)) -
        (b - a) * (1 - τ * μ * (2 - τ * c * μ)) =
        τ ^ 2 * c * (b - μ) * (μ - a) * (b - a) := by ring
    have hnn : 0 ≤ τ ^ 2 * c * (b - μ) * (μ - a) * (b - a) := by
      have : 0 ≤ τ ^ 2 * c := mul_nonneg (sq_nonneg τ) hc
      have : 0 ≤ b - μ := sub_nonneg.mpr hb
      have : 0 ≤ μ - a := sub_nonneg.mpr ha
      have : 0 ≤ b - a := sub_nonneg.mpr hab.le
      positivity
    have hupper : (b - μ) * (1 - τ * a * (2 - τ * c * a)) +
        (μ - a) * (1 - τ * b * (2 - τ * c * b)) ≤ (b - a) * M := by
      have h1 : (b - μ) * (1 - τ * a * (2 - τ * c * a)) ≤ (b - μ) * M :=
        mul_le_mul_of_nonneg_left
          (le_max_left (1 - τ * a * (2 - τ * c * a)) (1 - τ * b * (2 - τ * c * b)))
          (sub_nonneg.mpr hb)
      have h2 : (μ - a) * (1 - τ * b * (2 - τ * c * b)) ≤ (μ - a) * M :=
        mul_le_mul_of_nonneg_left
          (le_max_right (1 - τ * a * (2 - τ * c * a)) (1 - τ * b * (2 - τ * c * b)))
          (sub_nonneg.mpr ha)
      linarith
    have hba : 0 < b - a := sub_pos.mpr hab
    nlinarith

/-- For a real symmetric matrix `G` and `1 ≤ c`, the SGDAS contraction matrix
`1 - τ • G * (2 • 1 - (τ * c) • G)` is positive semidefinite. -/
theorem posSemidef_one_sub_sgdas_step {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) {τ c : ℝ} (hc : 1 ≤ c) :
    (1 - τ • G * ((2 : ℝ) • 1 - (τ * c) • G)).PosSemidef := by
  let p : Polynomial ℝ :=
    1 - Polynomial.C τ * Polynomial.X * (Polynomial.C 2 - Polynomial.C (τ * c) * Polynomial.X)
  rw [← sgdas_step_poly_aeval G τ c, aeval_eq_eigenvectorUnitary_mul_diagonal hG p]
  have hstar : (star (hG.eigenvectorUnitary : Matrix n n ℝ))ᴴ =
      (hG.eigenvectorUnitary : Matrix n n ℝ) := by simp [star_eq_conjTranspose]
  have hpos : (diagonal (fun i ↦ p.eval (hG.eigenvalues i))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    exact fun i ↦ by rw [sgdas_poly_eval]; exact sgdas_poly_nonneg_of_one_le hc
  simpa only [hstar, Matrix.mul_assoc] using
    hpos.conjTranspose_mul_mul_same (star (hG.eigenvectorUnitary : Matrix n n ℝ))

/-- On a nonempty finite index type, when `1 ≤ c`, the `L2Operator` norm (spectral radius) of
`1 - τ • G * (2 • 1 - (τ * c) • G)` equals the maximum of `1 - τ * μ * (2 - τ * c * μ)` at
`λ_min(G)` and `λ_max(G)`. -/
theorem l2_opNorm_one_sub_sgdas_step_eq_max {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) {τ c : ℝ} (hc : 1 ≤ c) :
    ‖1 - τ • G * ((2 : ℝ) • 1 - (τ * c) • G)‖ =
      max (1 - τ * hG.minEigenvalue * (2 - τ * c * hG.minEigenvalue))
        (1 - τ * hG.maxEigenvalue * (2 - τ * c * hG.maxEigenvalue)) := by
  let p : Polynomial ℝ :=
    1 - Polynomial.C τ * Polynomial.X * (Polynomial.C 2 - Polynomial.C (τ * c) * Polynomial.X)
  have hpi : ‖1 - τ • G * ((2 : ℝ) • 1 - (τ * c) • G)‖ =
      ‖fun i ↦ 1 - τ * hG.eigenvalues i * (2 - τ * c * hG.eigenvalues i)‖ := by
    rw [← sgdas_step_poly_aeval G τ c, l2_opNorm_aeval_eq_pi_norm hG p]
    congr 1; funext i; exact sgdas_poly_eval τ c (hG.eigenvalues i)
  rw [hpi]
  have hrhs_nn : 0 ≤ max (1 - τ * hG.minEigenvalue * (2 - τ * c * hG.minEigenvalue))
      (1 - τ * hG.maxEigenvalue * (2 - τ * c * hG.maxEigenvalue)) :=
    le_max_of_le_left (sgdas_poly_nonneg_of_one_le hc)
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg hrhs_nn]
    intro i
    rw [Real.norm_of_nonneg (sgdas_poly_nonneg_of_one_le hc)]
    exact quadratic_convex_le_endpoints (zero_le_one.trans hc) (hG.minEigenvalue_le_eigenvalues i)
      (hG.eigenvalues_le_maxEigenvalue i)
  · obtain ⟨imin, himin⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨imax, himax⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
    refine max_le ?_ ?_
    · have hle := norm_le_pi_norm
        (fun i ↦ 1 - τ * hG.eigenvalues i * (2 - τ * c * hG.eigenvalues i)) imin
      rwa [himin, Real.norm_of_nonneg (sgdas_poly_nonneg_of_one_le hc)] at hle
    · have hle := norm_le_pi_norm
        (fun i ↦ 1 - τ * hG.eigenvalues i * (2 - τ * c * hG.eigenvalues i)) imax
      rwa [himax, Real.norm_of_nonneg (sgdas_poly_nonneg_of_one_le hc)] at hle

end LoewnerBridge

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete non-diagonal `Fin 2 × Fin 2` Loewner sandwich and contraction witness:
`M = !![2, 1; 1, 2]` satisfies `1 • 1 ≤ M ≤ 3 • 1`, `λ_min(M) = 1`, `λ_max(M) = 3`, and
`‖1 - (1 / 2) • M‖ = 1 / 2`. -/
theorem spectralTools_loewner_contraction_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    ∃ hM : M.IsHermitian,
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M ∧
      M ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      hM.minEigenvalue = 1 ∧ hM.maxEigenvalue = 3 ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • M‖ = 1 / 2 := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hMsym : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM : M.IsHermitian := isHermitian_iff_isSymm.mpr hMsym
  have hlo : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M := by
    rw [smul_one_le_iff_le_dotProduct hMsym]; intro x
    have hq : x ⬝ᵥ M *ᵥ x = (x 0 + x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hq, hx, one_mul]; linarith [sq_nonneg (x 0 + x 1)]
  have hhi : M ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [le_smul_one_iff_dotProduct_le hMsym]; intro x
    have hq : x ⬝ᵥ M *ᵥ x = 3 * (x 0 ^ 2 + x 1 ^ 2) - (x 0 - x 1) ^ 2 := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hq, hx]; linarith [sq_nonneg (x 0 - x 1)]
  have hmin_le : hM.minEigenvalue ≤ 1 := by
    have h := hM.minEigenvalue_mul_dotProduct_le ![1, -1]
    simp [M, dotProduct, mulVec, Fin.sum_univ_two] at h; linarith
  have hmax_ge : 3 ≤ hM.maxEigenvalue := by
    have h := hM.dotProduct_le_maxEigenvalue_mul ![1, 1]
    simp [M, dotProduct, mulVec, Fin.sum_univ_two] at h; linarith
  have hcontr_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • M‖ ≤ 1 / 2 := by
    refine l2_opNorm_le_of_neg_smul_one_le_of_le_smul_one (1 / 2) (by norm_num) ?_ ?_
    · rw [Matrix.le_iff, show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • M -
          (-((1 / 2 : ℝ) • 1)) = (1 / 2 : ℝ) • ((3 : ℝ) • 1 - M) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring]
      exact (Matrix.le_iff.mp hhi).smul (by norm_num)
    · rw [Matrix.le_iff, show (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 - (1 / 2 : ℝ) • M) =
          (1 / 2 : ℝ) • (M - (1 : ℝ) • 1) from by
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring]
      exact (Matrix.le_iff.mp hlo).smul (by norm_num)
  have hcontr_ge : 1 / 2 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • M‖ := by
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    have he_norm : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e]; norm_num
    have he_app : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • M).toEuclideanLin e =
        (-1 / 2 : ℝ) • e := by ext i; fin_cases i <;> simp [e, M] <;> ring
    have hle := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • M).l2_opNorm_mulVec e
    change ‖((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • M).toEuclideanLin e‖ ≤ _ at hle
    rw [he_app, norm_smul, he_norm, mul_one, Real.norm_eq_abs] at hle; norm_num at hle; exact hle
  exact ⟨hM, hlo, hhi, le_antisymm hmin_le ((smul_one_le_iff_le_minEigenvalue hM 1).mp hlo),
    le_antisymm ((le_smul_one_iff_maxEigenvalue_le hM 3).mp hhi) hmax_ge,
    le_antisymm hcontr_le hcontr_ge⟩

end Witness

end Papers.arxiv_2306_01946

end

end
