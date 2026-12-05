module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Khrapov and Nikita Volkov, "Comparative analysis of Jacobi and Gauss-Seidel iterative
methods", arXiv:2307.09809, https://arxiv.org/abs/2307.09809. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# General Jacobi and Gauss–Seidel Convergence Criteria and Degree Reduction (`arXiv:2307.09809`)

This module formalizes Section 2 (`\label{Conditions}`, Eqs. (1)–(3)) and the general Section 5
Gauss–Seidel degree-reduction principle (line 741) of Pavel Khrapov and Nikita Volkov,
*Comparative analysis of Jacobi and Gauss-Seidel iterative methods* (`arXiv:2307.09809`):

1. **Additive `A = L + D + R` matrix decomposition and stationary convergence**:
   `Papers.arxiv_2307_09809.strictLowerPart` (`L`), `Matrix.diagPart` (`D`), and
   `Papers.arxiv_2307_09809.strictUpperPart` (`R`) with `A = L + D + R`, bridging
   `-D⁻¹ * (L + R)` to `Matrix.jacobiMatrix` and `-(L + D)⁻¹ * R` to `Matrix.gaussSeidelMatrix`,
   and defining genuine trajectory convergence predicates
   `Papers.arxiv_2307_09809.ConvergesJacobi` and
   `Papers.arxiv_2307_09809.ConvergesGaussSeidel` via `Matrix.splittingStep` iterates
   converging to `A⁻¹ *ᵥ b` for all right-hand sides `b` and initial vectors `x₀`.
2. **Characteristic determinant pencils and polynomials**:
   `Papers.arxiv_2307_09809.jacobiDetMatrix`, `Papers.arxiv_2307_09809.jacobiDetPoly`,
   `Papers.arxiv_2307_09809.gaussSeidelDetMatrix`, and
   `Papers.arxiv_2307_09809.gaussSeidelDetPoly`, their evaluation identities (`eval 1 = A.det`),
   exact factorizations `C (∏ i, A i i) * charpoly` when `∀ i, A i i ≠ 0`, degree formulas,
   complex unit-disk root convergence equivalences, and real matrix bridges
   (`A.map Complex.ofRealHom`) to `Matrix.IsSchurStable` and `Polynomial.HasRootsInUnitDisk`.
3. **Gauss–Seidel last-row factorization and degree reduction**:
   `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix` and
   `Papers.arxiv_2307_09809.gaussSeidelReducedPoly`, proving
   `gaussSeidelDetPoly A = X * gaussSeidelReducedPoly A` for `1 ≤ n`,
   `(gaussSeidelReducedPoly A).eval 1 = A.det`, exact degree `n - 1` (one less than
   `(jacobiDetPoly A).natDegree = n` when `∀ i, A i i ≠ 0`), and the reduced unit-disk root
   criterion `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots`.
4. **Explicit `2 × 2` and `3 × 3` convergence and divergence witnesses**:
   coupled nonsingular matrices with nonzero diagonals witnessing joint convergence and joint
   divergence on `Fin 2`, as well as mutual independence of `ConvergesJacobi` and
   `ConvergesGaussSeidel` on `Fin 3`.

## Main declarations

- `Papers.arxiv_2307_09809.strictLowerPart`, `Papers.arxiv_2307_09809.strictUpperPart`,
  `Papers.arxiv_2307_09809.eq_strictLowerPart_add_diagPart_add_strictUpperPart`,
  `Papers.arxiv_2307_09809.neg_diagPart_inv_mul_add_eq_jacobiMatrix`,
  `Papers.arxiv_2307_09809.neg_add_inv_mul_strictUpperPart_eq_gaussSeidelMatrix`,
  `Papers.arxiv_2307_09809.splittingStep_jacobi_eq`,
  `Papers.arxiv_2307_09809.splittingStep_gaussSeidel_eq`,
  `Papers.arxiv_2307_09809.ConvergesJacobi`, `Papers.arxiv_2307_09809.ConvergesGaussSeidel`,
  `Papers.arxiv_2307_09809.convergesJacobi_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_spectralRadius_lt_one`.
- `Papers.arxiv_2307_09809.jacobiDetMatrix`, `Papers.arxiv_2307_09809.jacobiDetPoly`,
  `Papers.arxiv_2307_09809.gaussSeidelDetMatrix`,
  `Papers.arxiv_2307_09809.gaussSeidelDetPoly`,
  `Papers.arxiv_2307_09809.jacobiDetPoly_eval`,
  `Papers.arxiv_2307_09809.gaussSeidelDetPoly_eval`,
  `Papers.arxiv_2307_09809.jacobiDetPoly_eval_one`,
  `Papers.arxiv_2307_09809.gaussSeidelDetPoly_eval_one`,
  `Papers.arxiv_2307_09809.jacobiDetPoly_eq_C_prod_mul_charpoly`,
  `Papers.arxiv_2307_09809.gaussSeidelDetPoly_eq_C_prod_mul_charpoly`,
  `Papers.arxiv_2307_09809.convergesJacobi_iff_forall_det_eq_zero_norm_lt_one`,
  `Papers.arxiv_2307_09809.convergesJacobi_iff_jacobiDetPoly_roots`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_forall_det_eq_zero_norm_lt_one`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_gaussSeidelDetPoly_roots`,
  `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_iff_isSchurStable`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_iff_isSchurStable`.
- `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix`,
  `Papers.arxiv_2307_09809.gaussSeidelReducedPoly`,
  `Papers.arxiv_2307_09809.gaussSeidelDetPoly_eq_X_mul_reduced`,
  `Papers.arxiv_2307_09809.gaussSeidelReducedPoly_eval_one`,
  `Papers.arxiv_2307_09809.gaussSeidelReducedPoly_natDegree_le`,
  `Papers.arxiv_2307_09809.gaussSeidelReducedPoly_natDegree_eq`,
  `Papers.arxiv_2307_09809.jacobiDetPoly_natDegree_eq_gaussSeidelReducedPoly_add_one`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots`,
  `Papers.arxiv_2307_09809.exists_converges_and_diverges_fin_two`,
  `Papers.arxiv_2307_09809.exists_convergesGaussSeidel_and_not_convergesJacobi_fin_three`,
  `Papers.arxiv_2307_09809.exists_convergesJacobi_and_not_convergesGaussSeidel_fin_three`.

## Source correspondence

Coverage in `KhrapovVolkovComparativeAnalysis.tex`
(`arXiv:2307.09809`):
- Section 2 (`\label{Conditions}`, lines 85–128):
  - Additive decomposition `A = L + D + R` and iterative forms for `\label{1}` (lines 89–116):
    `Papers.arxiv_2307_09809.strictLowerPart`, `Papers.arxiv_2307_09809.strictUpperPart`,
    `Papers.arxiv_2307_09809.eq_strictLowerPart_add_diagPart_add_strictUpperPart`,
    `Papers.arxiv_2307_09809.neg_diagPart_inv_mul_add_eq_jacobiMatrix`,
    `Papers.arxiv_2307_09809.neg_add_inv_mul_strictUpperPart_eq_gaussSeidelMatrix`,
    `Papers.arxiv_2307_09809.splittingStep_jacobi_eq`,
    `Papers.arxiv_2307_09809.splittingStep_gaussSeidel_eq`,
    `Papers.arxiv_2307_09809.ConvergesJacobi`, `Papers.arxiv_2307_09809.ConvergesGaussSeidel`.
  - Jacobi determinant criterion `\label{2}` (lines 103–112):
    `Papers.arxiv_2307_09809.jacobiDetMatrix`, `Papers.arxiv_2307_09809.jacobiDetPoly`,
    `Papers.arxiv_2307_09809.jacobiDetPoly_eq_C_prod_mul_charpoly`,
    `Papers.arxiv_2307_09809.convergesJacobi_iff_forall_det_eq_zero_norm_lt_one`,
    `Papers.arxiv_2307_09809.convergesJacobi_iff_jacobiDetPoly_roots`,
    `Papers.arxiv_2307_09809.convergesJacobi_map_ofReal_iff_isSchurStable`.
  - Gauss–Seidel determinant criterion `\label{3}` (lines 117–126):
    `Papers.arxiv_2307_09809.gaussSeidelDetMatrix`,
    `Papers.arxiv_2307_09809.gaussSeidelDetPoly`,
    `Papers.arxiv_2307_09809.gaussSeidelDetPoly_eq_C_prod_mul_charpoly`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_forall_det_eq_zero_norm_lt_one`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_gaussSeidelDetPoly_roots`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_map_ofReal_iff_isSchurStable`.
- Section 5 (Gauss–Seidel last-row factorization and degree comparison, line 741) and Section 6
  qualitative mutual-independence conclusions (`\label{Stat}`, lines 743–771):
  - `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix`,
    `Papers.arxiv_2307_09809.gaussSeidelReducedPoly`,
    `Papers.arxiv_2307_09809.gaussSeidelDetPoly_eq_X_mul_reduced`,
    `Papers.arxiv_2307_09809.gaussSeidelReducedPoly_natDegree_eq`,
    `Papers.arxiv_2307_09809.jacobiDetPoly_natDegree_eq_gaussSeidelReducedPoly_add_one`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots`,
    `Papers.arxiv_2307_09809.exists_converges_and_diverges_fin_two`,
    `Papers.arxiv_2307_09809.exists_convergesGaussSeidel_and_not_convergesJacobi_fin_three`,
    `Papers.arxiv_2307_09809.exists_convergesJacobi_and_not_convergesGaussSeidel_fin_three`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Polynomial
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2307_09809

/-! ### 1. Additive Matrix Decomposition `A = L + D + R` and Stationary Iteration Convergence -/

section AdditiveDecomposition
variable {I : Type*} [LinearOrder I]
section AddGroup
variable {R : Type*} [AddGroup R]

/-- The strictly lower-triangular part `L` of a square matrix `A`, with `(strictLowerPart A) i j =
A i j` for `j < i` and `0` otherwise (`-A.strictLowerNegPart`). -/
def strictLowerPart (A : Matrix I I R) : Matrix I I R := -A.strictLowerNegPart

/-- Definitional formula for `Papers.arxiv_2307_09809.strictLowerPart`. -/
theorem strictLowerPart_def (A : Matrix I I R) : strictLowerPart A = -A.strictLowerNegPart := by
  rfl

/-- Entrywise formula for `Papers.arxiv_2307_09809.strictLowerPart`. -/
@[simp, grind =] theorem strictLowerPart_apply (A : Matrix I I R) (i j : I) :
    strictLowerPart A i j = if j < i then A i j else 0 := by
  by_cases h : j < i <;> simp [strictLowerPart_def, h]

/-- The strictly lower-triangular part of `0` is `0`. -/
@[simp, grind =] theorem strictLowerPart_zero : strictLowerPart (0 : Matrix I I R) = 0 := by
  simp [strictLowerPart_def]

/-- The strictly upper-triangular part `R` of a square matrix `A`, with `(strictUpperPart A) i j =
A i j` for `i < j` and `0` otherwise (`-A.strictUpperNegPart`). -/
def strictUpperPart (A : Matrix I I R) : Matrix I I R := -A.strictUpperNegPart

/-- Definitional formula for `Papers.arxiv_2307_09809.strictUpperPart`. -/
theorem strictUpperPart_def (A : Matrix I I R) : strictUpperPart A = -A.strictUpperNegPart := by
  rfl

/-- Entrywise formula for `Papers.arxiv_2307_09809.strictUpperPart`. -/
@[simp, grind =] theorem strictUpperPart_apply (A : Matrix I I R) (i j : I) :
    strictUpperPart A i j = if i < j then A i j else 0 := by
  by_cases h : i < j <;> simp [strictUpperPart_def, h]

/-- The strictly upper-triangular part of `0` is `0`. -/
@[simp, grind =] theorem strictUpperPart_zero : strictUpperPart (0 : Matrix I I R) = 0 := by
  simp [strictUpperPart_def]
end AddGroup

section AddCommGroup
variable {R : Type*} [AddCommGroup R]

/-- Additive subdiagonal–diagonal–superdiagonal decomposition `A = L + D + R`. -/
theorem eq_strictLowerPart_add_diagPart_add_strictUpperPart (A : Matrix I I R) :
    A = strictLowerPart A + A.diagPart + strictUpperPart A := by
  rw [strictLowerPart_def, strictUpperPart_def]
  nth_rw 1 [A.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart]; abel

/-- The sum `L + R` of strict off-diagonal parts equals `A - D`. -/
theorem strictLowerPart_add_strictUpperPart_eq_sub (A : Matrix I I R) :
    strictLowerPart A + strictUpperPart A = A - A.diagPart := by
  have h := congrArg Neg.neg A.diagPart_sub_self_eq_add
  rw [neg_sub, neg_add_rev, add_comm] at h
  rw [strictLowerPart_def, strictUpperPart_def, ← h]

/-- The lower-triangular part `L + D` equals `A.diagPart - A.strictLowerNegPart`. -/
theorem strictLowerPart_add_diagPart_eq_sub (A : Matrix I I R) :
    strictLowerPart A + A.diagPart = A.diagPart - A.strictLowerNegPart := by
  rw [strictLowerPart_def]; abel
end AddCommGroup

section CommRing
variable [Fintype I] {R : Type*} [CommRing R]

/-- Bridge between `-D⁻¹ * (L + R)` and `Matrix.jacobiMatrix`. -/
theorem neg_diagPart_inv_mul_add_eq_jacobiMatrix (A : Matrix I I R) :
    -A.diagPart⁻¹ * (strictLowerPart A + strictUpperPart A) = A.jacobiMatrix := by
  rw [strictLowerPart_def, strictUpperPart_def, A.jacobiMatrix_eq_diagPart_inv_mul_add]
  noncomm_ring

/-- Bridge between `-(L + D)⁻¹ * R` and `Matrix.gaussSeidelMatrix`. -/
theorem neg_add_inv_mul_strictUpperPart_eq_gaussSeidelMatrix (A : Matrix I I R) :
    -(strictLowerPart A + A.diagPart)⁻¹ * strictUpperPart A = A.gaussSeidelMatrix := by
  rw [strictLowerPart_add_diagPart_eq_sub, strictUpperPart_def, A.gaussSeidelMatrix_def,
    neg_mul_neg]

/-- One Jacobi stationary step `splittingStep D (D - A) b x` equals `(-D⁻¹ * (L + R)) *ᵥ x +
D⁻¹ *ᵥ b`. -/
theorem splittingStep_jacobi_eq (A : Matrix I I R) (b x : I → R) :
    Matrix.splittingStep A.diagPart (A.diagPart - A) b x =
      (-A.diagPart⁻¹ * (strictLowerPart A + strictUpperPart A)) *ᵥ x + A.diagPart⁻¹ *ᵥ b := by
  rw [Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, Matrix.splittingIterMatrix_def,
    ← A.jacobiMatrix_def, ← neg_diagPart_inv_mul_add_eq_jacobiMatrix]

/-- One Gauss–Seidel stationary step `splittingStep (D - L_neg) U_neg b x` equals
`(-(L + D)⁻¹ * R) *ᵥ x + (L + D)⁻¹ *ᵥ b`. -/
theorem splittingStep_gaussSeidel_eq (A : Matrix I I R) (b x : I → R) :
    Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x =
      (-(strictLowerPart A + A.diagPart)⁻¹ * strictUpperPart A) *ᵥ x +
        (strictLowerPart A + A.diagPart)⁻¹ *ᵥ b := by
  rw [Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
    ← A.gaussSeidelMatrix_eq_splittingIterMatrix,
    ← neg_add_inv_mul_strictUpperPart_eq_gaussSeidelMatrix, strictLowerPart_add_diagPart_eq_sub]
end CommRing
end AdditiveDecomposition

section StationaryConvergence
/-- Global convergence of the Jacobi iterative method on `A : Matrix (Fin n) (Fin n) ℂ`: `A` is
nonsingular (`A.det ≠ 0`), has nonzero diagonal entries (`∀ i, A i i ≠ 0`), and for every
right-hand side `b` and initial vector `x₀`, the Jacobi iterates converge to `A⁻¹ *ᵥ b`. -/
def ConvergesJacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ ∀ b x₀ : Fin n → ℂ,
    Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
      atTop (nhds (A⁻¹ *ᵥ b))

/-- Definitional unfolding of `Papers.arxiv_2307_09809.ConvergesJacobi`. -/
theorem convergesJacobi_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ConvergesJacobi A ↔ A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ ∀ b x₀ : Fin n → ℂ,
      Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
        atTop (nhds (A⁻¹ *ᵥ b)) := by rfl

/-- Simplification characterization of `Papers.arxiv_2307_09809.ConvergesJacobi`. -/
@[simp, grind =] theorem convergesJacobi_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    ConvergesJacobi A ↔ A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ ∀ b x₀ : Fin n → ℂ,
      Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
        atTop (nhds (A⁻¹ *ᵥ b)) := by rfl

/-- Nonsingularity projection from `Papers.arxiv_2307_09809.ConvergesJacobi`. -/
theorem ConvergesJacobi.det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ConvergesJacobi A) : A.det ≠ 0 := by exact h.1
/-- Nonzero-diagonal projection from `Papers.arxiv_2307_09809.ConvergesJacobi`. -/
theorem ConvergesJacobi.diag_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ConvergesJacobi A) (i : Fin n) : A i i ≠ 0 := by exact h.2.1 i
/-- Trajectory-limit projection from `Papers.arxiv_2307_09809.ConvergesJacobi`. -/
theorem ConvergesJacobi.tendsto {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ConvergesJacobi A) (b x₀ : Fin n → ℂ) :
    Tendsto (fun k : ℕ ↦ (Matrix.splittingStep A.diagPart (A.diagPart - A) b)^[k] x₀)
      atTop (nhds (A⁻¹ *ᵥ b)) := by exact h.2.2 b x₀

/-- Spectral-radius equivalence for `Papers.arxiv_2307_09809.ConvergesJacobi`. -/
theorem convergesJacobi_iff_spectralRadius_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    ConvergesJacobi A ↔
      A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ spectralRadius ℂ A.jacobiMatrix < 1 := by
  rw [convergesJacobi_iff]; refine and_congr_right fun hdet ↦ and_congr_right fun hdiag ↦ ?_
  have hA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (Matrix.isMatrixSplitting_jacobi hdiag) hA, Matrix.splittingIterMatrix_def,
    ← A.jacobiMatrix_def]

/-- Under `A.det ≠ 0` and `∀ i, A i i ≠ 0`, `ConvergesJacobi A` holds iff
`spectralRadius ℂ A.jacobiMatrix < 1`. -/
theorem convergesJacobi_iff_spectralRadius_jacobiMatrix_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesJacobi A ↔ spectralRadius ℂ A.jacobiMatrix < 1 := by
  rw [convergesJacobi_iff_spectralRadius_lt_one]; simp [hdet, hdiag]

/-- Global convergence of the forward Gauss–Seidel iterative method on
`A : Matrix (Fin n) (Fin n) ℂ`: `A` is nonsingular (`A.det ≠ 0`), has nonzero diagonal entries
(`∀ i, A i i ≠ 0`), and for every right-hand side `b` and initial vector `x₀`, the Gauss–Seidel
iterates converge to `A⁻¹ *ᵥ b`. -/
def ConvergesGaussSeidel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ ∀ b x₀ : Fin n → ℂ,
    Tendsto
      (fun k : ℕ ↦
        (Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b)^[k] x₀)
      atTop (nhds (A⁻¹ *ᵥ b))

/-- Definitional unfolding of `Papers.arxiv_2307_09809.ConvergesGaussSeidel`. -/
theorem convergesGaussSeidel_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ConvergesGaussSeidel A ↔ A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ ∀ b x₀ : Fin n → ℂ,
      Tendsto
        (fun k : ℕ ↦
          (Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b)^[k] x₀)
        atTop (nhds (A⁻¹ *ᵥ b)) := by rfl

/-- Simplification characterization of `Papers.arxiv_2307_09809.ConvergesGaussSeidel`. -/
@[simp, grind =] theorem convergesGaussSeidel_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    ConvergesGaussSeidel A ↔ A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ ∀ b x₀ : Fin n → ℂ,
      Tendsto
        (fun k : ℕ ↦
          (Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b)^[k] x₀)
        atTop (nhds (A⁻¹ *ᵥ b)) := by rfl

/-- Nonsingularity projection from `Papers.arxiv_2307_09809.ConvergesGaussSeidel`. -/
theorem ConvergesGaussSeidel.det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ConvergesGaussSeidel A) : A.det ≠ 0 := by exact h.1
/-- Nonzero-diagonal projection from `Papers.arxiv_2307_09809.ConvergesGaussSeidel`. -/
theorem ConvergesGaussSeidel.diag_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ConvergesGaussSeidel A) (i : Fin n) : A i i ≠ 0 := by exact h.2.1 i
/-- Trajectory-limit projection from `Papers.arxiv_2307_09809.ConvergesGaussSeidel`. -/
theorem ConvergesGaussSeidel.tendsto {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ConvergesGaussSeidel A) (b x₀ : Fin n → ℂ) :
    Tendsto
      (fun k : ℕ ↦
        (Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b)^[k] x₀)
      atTop (nhds (A⁻¹ *ᵥ b)) := by exact h.2.2 b x₀

/-- Spectral-radius equivalence for `Papers.arxiv_2307_09809.ConvergesGaussSeidel`. -/
theorem convergesGaussSeidel_iff_spectralRadius_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    ConvergesGaussSeidel A ↔
      A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ spectralRadius ℂ A.gaussSeidelMatrix < 1 := by
  rw [convergesGaussSeidel_iff]; refine and_congr_right fun hdet ↦ and_congr_right fun hdiag ↦ ?_
  have hA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (Matrix.isMatrixSplitting_gaussSeidel hdiag) hA, ← A.gaussSeidelMatrix_eq_splittingIterMatrix]

/-- Under `A.det ≠ 0` and `∀ i, A i i ≠ 0`, `ConvergesGaussSeidel A` holds iff
`spectralRadius ℂ A.gaussSeidelMatrix < 1`. -/
theorem convergesGaussSeidel_iff_spectralRadius_gaussSeidelMatrix_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesGaussSeidel A ↔ spectralRadius ℂ A.gaussSeidelMatrix < 1 := by
  rw [convergesGaussSeidel_iff_spectralRadius_lt_one]; simp [hdet, hdiag]
end StationaryConvergence

/-! ### 2. Characteristic Determinant Matrices, Polynomials, and Convergence Criteria -/

section DeterminantCriteria
open scoped Matrix.Norms.L2Operator in
private lemma spectralRadius_lt_one_iff_charpoly_roots {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    spectralRadius ℂ B < 1 ↔ ∀ lam : ℂ, B.charpoly.eval lam = 0 → ‖lam‖ < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ lam hlam ↦ ?_, fun _ ↦ by simp [spectrum.SpectralRadius.of_subsingleton]⟩
    have h1 := Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic B) (by simp)
    rw [h1, eval_one] at hlam; exact absurd hlam one_ne_zero
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    refine ⟨fun hrho lam hlam ↦ ?_, fun hall ↦ ?_⟩
    · have hle : (‖lam‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ B := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ B) ↦ (‖k‖₊ : ℝ≥0∞)) lam
          (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hlam)
      exact_mod_cast hle.trans_lt hrho
    · have hdeg : B.charpoly.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic B).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact Nat.cast_ne_zero.mpr hn.ne'
      obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits B.charpoly).exists_eval_eq_zero hdeg
      obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
        ⟨μ₁, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₁⟩
      rw [← hμ₀_eq]
      exact_mod_cast hall μ₀ (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ₀_mem)

private lemma det_polyMatrix_natDegree_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ[X])
    (hP : ∀ i j : Fin n, (P i j).natDegree ≤ 1) : P.det.natDegree ≤ n := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ • ∏ i : Fin n, P (σ i) i).natDegree ≤ n := fun σ ↦ by
    have hprod : ∀ s : Finset (Fin n), (∏ i ∈ s, P (σ i) i).natDegree ≤ s.card := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        exact (Polynomial.natDegree_mul_le (p := P (σ a) a) (q := ∏ i ∈ s, P (σ i) i)).trans
          (by have := hP (σ a) a; omega)
    have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, P (σ i) i).natDegree =
        (∏ i : Fin n, P (σ i) i).natDegree := by
      rw [Units.smul_def]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · simp [h1]
      · simp [hm1]
    simpa [hsign] using hprod Finset.univ
  have hsum : ∀ s : Finset (Equiv.Perm (Fin n)),
      (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : Fin n, P (σ i) i).natDegree ≤ n := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert σ s hσ ih =>
      rw [Finset.sum_insert hσ]; exact (Polynomial.natDegree_add_le _ _).trans (max_le (hterm σ) ih)
  exact hsum Finset.univ

/-- Jacobi determinant pencil matrix `jacobiDetMatrix A lam` over `ℂ`, scaling diagonal entries by
`lam` (`lam * A i i`) and leaving off-diagonal entries `A i j` unchanged. -/
def jacobiDetMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = j then lam * A i i else A i j

/-- Definitional formula for `Papers.arxiv_2307_09809.jacobiDetMatrix`. -/
theorem jacobiDetMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    jacobiDetMatrix A lam = Matrix.of fun i j ↦ if i = j then lam * A i i else A i j := by rfl

/-- Entrywise formula for `Papers.arxiv_2307_09809.jacobiDetMatrix`. -/
@[simp, grind =] theorem jacobiDetMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (i j : Fin n) : jacobiDetMatrix A lam i j = if i = j then lam * A i i else A i j := by rfl

/-- At `lam = 1`, `jacobiDetMatrix A 1` equals `A`. -/
@[simp, grind =] theorem jacobiDetMatrix_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    jacobiDetMatrix A 1 = A := by ext i j; by_cases h : i = j <;> simp [h]

/-- Pencil decomposition `jacobiDetMatrix A lam = lam • D + (L + R)`. -/
theorem jacobiDetMatrix_eq_smul_diagPart_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    jacobiDetMatrix A lam = lam • A.diagPart + (strictLowerPart A + strictUpperPart A) := by
  rw [strictLowerPart_add_strictUpperPart_eq_sub]
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Jacobi characteristic determinant polynomial over `ℂ[X]`: the determinant of the matrix with
diagonal entries `C (A i i) * X` and off-diagonal entries `C (A i j)`. -/
noncomputable def jacobiDetPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] :=
  (Matrix.of fun i j ↦ if i = j then C (A i i) * X else C (A i j)).det

/-- Definitional formula for `Papers.arxiv_2307_09809.jacobiDetPoly`. -/
theorem jacobiDetPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    jacobiDetPoly A = (Matrix.of fun i j ↦ if i = j then C (A i i) * X else C (A i j)).det := by
  rfl

/-- Evaluating `jacobiDetPoly A` at `lam : ℂ` computes `(jacobiDetMatrix A lam).det`. -/
@[simp, grind =] theorem jacobiDetPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (jacobiDetPoly A).eval lam = (jacobiDetMatrix A lam).det := by
  rw [jacobiDetPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; by_cases h : i = j
  · subst h
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ↓reduceIte,
      Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_X, jacobiDetMatrix_apply]
    exact mul_comm _ _
  · simp [h]

/-- Evaluating `jacobiDetPoly A` at `1` recovers `A.det`. -/
@[grind =] theorem jacobiDetPoly_eval_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (jacobiDetPoly A).eval 1 = A.det := by rw [jacobiDetPoly_eval, jacobiDetMatrix_one]

/-- Degree bound `(jacobiDetPoly A).natDegree ≤ n` for every `n × n` complex matrix `A`. -/
theorem jacobiDetPoly_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (jacobiDetPoly A).natDegree ≤ n := by
  rw [jacobiDetPoly_def]; refine det_polyMatrix_natDegree_le _ fun i j ↦ ?_
  by_cases h : i = j
  · simp only [Matrix.of_apply, h, ↓reduceIte]
    exact (Polynomial.natDegree_mul_le (p := C (A j j)) (q := X)).trans (by simp)
  · simp [h]

/-- Exact factorization `jacobiDetPoly A = C (∏ i, A i i) * A.jacobiMatrix.charpoly` whenever
every diagonal entry of `A` is nonzero. -/
theorem jacobiDetPoly_eq_C_prod_mul_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    jacobiDetPoly A = C (∏ i : Fin n, A i i) * A.jacobiMatrix.charpoly := by
  have hD_unit : IsUnit A.diagPart.det :=
    A.diagPart.isUnit_iff_isUnit_det.mp (Matrix.isUnit_diagPart_iff.mpr hdiag)
  have hDJ : A.diagPart * A.jacobiMatrix = A.diagPart - A := by
    rw [A.jacobiMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A.diagPart hD_unit,
      Matrix.one_mul]
  have hmat : (Matrix.of fun i j : Fin n ↦ if i = j then C (A i i) * X else C (A i j)) =
      C.mapMatrix A.diagPart * Matrix.charmatrix A.jacobiMatrix := by
    have hmul : C.mapMatrix A.diagPart * Matrix.charmatrix A.jacobiMatrix =
        A.diagPart.map C * Matrix.diagonal (fun _ : Fin n ↦ (X : ℂ[X])) -
          (A.diagPart - A).map C := by
      rw [Matrix.charmatrix, Matrix.scalar_apply, Matrix.mul_sub, ← map_mul C.mapMatrix, hDJ]; rfl
    rw [hmul]; ext i j; by_cases h : i = j
    · subst h; simp [Matrix.mul_diagonal]
    · simp [Matrix.mul_diagonal, h]
  rw [jacobiDetPoly_def, hmat, Matrix.det_mul, ← RingHom.map_det C A.diagPart, Matrix.det_diagPart]
  rfl

/-- When `∀ i, A i i ≠ 0`, `jacobiDetPoly A` is nonzero. -/
theorem jacobiDetPoly_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) : jacobiDetPoly A ≠ 0 := by
  rw [jacobiDetPoly_eq_C_prod_mul_charpoly hdiag]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i))
    (Matrix.charpoly_monic A.jacobiMatrix).ne_zero

/-- When `∀ i, A i i ≠ 0`, `(jacobiDetPoly A).natDegree = n`. -/
theorem jacobiDetPoly_natDegree_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) : (jacobiDetPoly A).natDegree = n := by
  have hc : C (∏ i : Fin n, A i i) ≠ (0 : ℂ[X]) :=
    Polynomial.C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)
  rw [jacobiDetPoly_eq_C_prod_mul_charpoly hdiag,
    Polynomial.natDegree_mul hc (Matrix.charpoly_monic A.jacobiMatrix).ne_zero,
    Polynomial.natDegree_C, zero_add, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- When `∀ i, A i i ≠ 0`, the leading coefficient of `jacobiDetPoly A` is `∏ i, A i i`. -/
theorem jacobiDetPoly_leadingCoeff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) : (jacobiDetPoly A).leadingCoeff = ∏ i : Fin n, A i i := by
  rw [jacobiDetPoly_eq_C_prod_mul_charpoly hdiag, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, (Matrix.charpoly_monic A.jacobiMatrix).leadingCoeff, mul_one]

/-- Gauss–Seidel determinant pencil matrix `gaussSeidelDetMatrix A lam` over `ℂ`, scaling lower
and diagonal entries (`j ≤ i`) by `lam` and leaving strictly upper entries (`i < j`) unchanged. -/
def gaussSeidelDetMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if j ≤ i then lam * A i j else A i j

/-- Definitional formula for `Papers.arxiv_2307_09809.gaussSeidelDetMatrix`. -/
theorem gaussSeidelDetMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    gaussSeidelDetMatrix A lam = Matrix.of fun i j ↦ if j ≤ i then lam * A i j else A i j := by rfl

/-- Entrywise formula for `Papers.arxiv_2307_09809.gaussSeidelDetMatrix`. -/
@[simp, grind =] theorem gaussSeidelDetMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) (i j : Fin n) :
    gaussSeidelDetMatrix A lam i j = if j ≤ i then lam * A i j else A i j := by rfl

/-- At `lam = 1`, `gaussSeidelDetMatrix A 1` equals `A`. -/
@[simp, grind =] theorem gaussSeidelDetMatrix_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    gaussSeidelDetMatrix A 1 = A := by ext i j; by_cases h : j ≤ i <;> simp [h]

/-- Pencil decomposition `gaussSeidelDetMatrix A lam = lam • (L + D) + R`. -/
theorem gaussSeidelDetMatrix_eq_smul_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    gaussSeidelDetMatrix A lam = lam • (strictLowerPart A + A.diagPart) + strictUpperPart A := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, not_le_of_gt hij, not_lt_of_gt hij]
  · simp
  · simp [hji, hji.le, hji.ne', not_lt_of_gt hji]

/-- Gauss–Seidel characteristic determinant polynomial over `ℂ[X]`: the determinant of the matrix
with entries `C (A i j) * X` for `j ≤ i` and `C (A i j)` for `i < j`. -/
noncomputable def gaussSeidelDetPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] :=
  (Matrix.of fun i j ↦ if j ≤ i then C (A i j) * X else C (A i j)).det

/-- Definitional formula for `Papers.arxiv_2307_09809.gaussSeidelDetPoly`. -/
theorem gaussSeidelDetPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    gaussSeidelDetPoly A =
      (Matrix.of fun i j ↦ if j ≤ i then C (A i j) * X else C (A i j)).det := by rfl

/-- Evaluating `gaussSeidelDetPoly A` at `lam : ℂ` computes `(gaussSeidelDetMatrix A lam).det`. -/
@[simp, grind =] theorem gaussSeidelDetPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (gaussSeidelDetPoly A).eval lam = (gaussSeidelDetMatrix A lam).det := by
  rw [gaussSeidelDetPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; by_cases h : j ≤ i
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h, ↓reduceIte,
      Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_X, gaussSeidelDetMatrix_apply]
    exact mul_comm _ _
  · simp [h]

/-- Evaluating `gaussSeidelDetPoly A` at `1` recovers `A.det`. -/
@[grind =] theorem gaussSeidelDetPoly_eval_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (gaussSeidelDetPoly A).eval 1 = A.det := by
  rw [gaussSeidelDetPoly_eval, gaussSeidelDetMatrix_one]

/-- Degree bound `(gaussSeidelDetPoly A).natDegree ≤ n` for every `n × n` complex matrix `A`. -/
theorem gaussSeidelDetPoly_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (gaussSeidelDetPoly A).natDegree ≤ n := by
  rw [gaussSeidelDetPoly_def]; refine det_polyMatrix_natDegree_le _ fun i j ↦ ?_
  by_cases h : j ≤ i
  · simp only [Matrix.of_apply, h, ↓reduceIte]
    exact (Polynomial.natDegree_mul_le (p := C (A i j)) (q := X)).trans (by simp)
  · simp [h]

/-- Exact factorization `gaussSeidelDetPoly A = C (∏ i, A i i) * A.gaussSeidelMatrix.charpoly`
whenever every diagonal entry of `A` is nonzero. -/
theorem gaussSeidelDetPoly_eq_C_prod_mul_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    gaussSeidelDetPoly A = C (∏ i : Fin n, A i i) * A.gaussSeidelMatrix.charpoly := by
  set M : Matrix (Fin n) (Fin n) ℂ := A.diagPart - A.strictLowerNegPart
  have hsplit := Matrix.isMatrixSplitting_gaussSeidel hdiag
  have hM_det : M.det = ∏ i : Fin n, A i i := by
    rw [Matrix.det_of_isLowerTriangular M fun i j hij ↦ by
      change i < j at hij; simp [M, hij.ne, not_lt_of_gt hij]]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [M]
  have hM_unit : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hsplit.isUnit
  have hMG : M * A.gaussSeidelMatrix = M - A := by
    rw [A.gaussSeidelMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit,
      Matrix.one_mul, hsplit.sub_eq]
  have hM_entry : ∀ i j : Fin n, M i j = if j ≤ i then A i j else 0 := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [M, hij.ne, not_le_of_gt hij, not_lt_of_gt hij]
    · simp [M]
    · simp [M, hji, hji.le, hji.ne']
  have hmat : (Matrix.of fun i j : Fin n ↦ if j ≤ i then C (A i j) * X else C (A i j)) =
      C.mapMatrix M * Matrix.charmatrix A.gaussSeidelMatrix := by
    have hmul : C.mapMatrix M * Matrix.charmatrix A.gaussSeidelMatrix =
        M.map C * Matrix.diagonal (fun _ : Fin n ↦ (X : ℂ[X])) - (M - A).map C := by
      rw [Matrix.charmatrix, Matrix.scalar_apply, Matrix.mul_sub, ← map_mul C.mapMatrix, hMG]; rfl
    rw [hmul]; ext i j; by_cases h : j ≤ i
    · simp [Matrix.mul_diagonal, hM_entry i j, h]
    · simp [Matrix.mul_diagonal, hM_entry i j, h]
  rw [gaussSeidelDetPoly_def, hmat, Matrix.det_mul, ← RingHom.map_det C M, hM_det]; rfl

/-- When `∀ i, A i i ≠ 0`, `gaussSeidelDetPoly A` is nonzero. -/
theorem gaussSeidelDetPoly_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) : gaussSeidelDetPoly A ≠ 0 := by
  rw [gaussSeidelDetPoly_eq_C_prod_mul_charpoly hdiag]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i))
    (Matrix.charpoly_monic A.gaussSeidelMatrix).ne_zero

/-- When `∀ i, A i i ≠ 0`, `(gaussSeidelDetPoly A).natDegree = n`. -/
theorem gaussSeidelDetPoly_natDegree_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) : (gaussSeidelDetPoly A).natDegree = n := by
  have hc : C (∏ i : Fin n, A i i) ≠ (0 : ℂ[X]) :=
    Polynomial.C_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)
  rw [gaussSeidelDetPoly_eq_C_prod_mul_charpoly hdiag,
    Polynomial.natDegree_mul hc (Matrix.charpoly_monic A.gaussSeidelMatrix).ne_zero,
    Polynomial.natDegree_C, zero_add, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- When `∀ i, A i i ≠ 0`, the leading coefficient of `gaussSeidelDetPoly A` is `∏ i, A i i`. -/
theorem gaussSeidelDetPoly_leadingCoeff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    (gaussSeidelDetPoly A).leadingCoeff = ∏ i : Fin n, A i i := by
  rw [gaussSeidelDetPoly_eq_C_prod_mul_charpoly hdiag, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, (Matrix.charpoly_monic A.gaussSeidelMatrix).leadingCoeff, mul_one]

/-- **Jacobi determinant convergence criterion**: for nonsingular `A` with nonzero diagonal
entries, the Jacobi method converges if and only if every root `lam : ℂ` of
`(jacobiDetMatrix A lam).det = 0` satisfies `‖lam‖ < 1`. -/
theorem convergesJacobi_iff_forall_det_eq_zero_norm_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesJacobi A ↔ ∀ lam : ℂ, (jacobiDetMatrix A lam).det = 0 → ‖lam‖ < 1 := by
  have hprod : ∏ i : Fin n, A i i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  rw [convergesJacobi_iff_spectralRadius_jacobiMatrix_lt_one hdet hdiag,
    spectralRadius_lt_one_iff_charpoly_roots]; refine forall_congr' fun lam ↦ ?_
  rw [← jacobiDetPoly_eval, jacobiDetPoly_eq_C_prod_mul_charpoly hdiag, eval_mul, eval_C,
    mul_eq_zero, or_iff_right hprod]

/-- **Jacobi polynomial-root convergence criterion**: for nonsingular `A` with nonzero diagonal
entries, the Jacobi method converges if and only if every complex root of `jacobiDetPoly A` lies
strictly inside the open unit disk. -/
theorem convergesJacobi_iff_jacobiDetPoly_roots {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesJacobi A ↔ ∀ lam : ℂ, (jacobiDetPoly A).eval lam = 0 → ‖lam‖ < 1 := by
  simp_rw [jacobiDetPoly_eval]; exact convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdet hdiag

/-- **Gauss–Seidel determinant convergence criterion**: for nonsingular `A` with nonzero diagonal
entries, the Gauss–Seidel method converges if and only if every root `lam : ℂ` of
`(gaussSeidelDetMatrix A lam).det = 0` satisfies `‖lam‖ < 1`. -/
theorem convergesGaussSeidel_iff_forall_det_eq_zero_norm_lt_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesGaussSeidel A ↔ ∀ lam : ℂ, (gaussSeidelDetMatrix A lam).det = 0 → ‖lam‖ < 1 := by
  have hprod : ∏ i : Fin n, A i i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  rw [convergesGaussSeidel_iff_spectralRadius_gaussSeidelMatrix_lt_one hdet hdiag,
    spectralRadius_lt_one_iff_charpoly_roots]; refine forall_congr' fun lam ↦ ?_
  rw [← gaussSeidelDetPoly_eval, gaussSeidelDetPoly_eq_C_prod_mul_charpoly hdiag, eval_mul,
    eval_C, mul_eq_zero, or_iff_right hprod]

/-- **Gauss–Seidel polynomial-root convergence criterion**: for nonsingular `A` with nonzero
diagonal entries, the Gauss–Seidel method converges if and only if every complex root of
`gaussSeidelDetPoly A` lies strictly inside the open unit disk. -/
theorem convergesGaussSeidel_iff_gaussSeidelDetPoly_roots {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesGaussSeidel A ↔ ∀ lam : ℂ, (gaussSeidelDetPoly A).eval lam = 0 → ‖lam‖ < 1 := by
  simp_rw [gaussSeidelDetPoly_eval]
  exact convergesGaussSeidel_iff_forall_det_eq_zero_norm_lt_one hdet hdiag
end DeterminantCriteria

/-! ### 3. Real-Matrix Bridges to `Matrix.IsSchurStable` and `Polynomial.HasRootsInUnitDisk` -/

section RealMatrixBridges
private lemma map_ofReal_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (M.map Complex.ofRealHom).det = Complex.ofRealHom M.det := by
  simpa only [RingHom.mapMatrix_apply] using (RingHom.map_det Complex.ofRealHom M).symm

private lemma map_ofReal_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    (M * N).map Complex.ofRealHom = M.map Complex.ofRealHom * N.map Complex.ofRealHom :=
  map_mul Complex.ofRealHom.mapMatrix M N

private lemma map_ofReal_nonsing_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M⁻¹.map Complex.ofRealHom = (M.map Complex.ofRealHom)⁻¹ := by
  by_cases hM : M.det = 0
  · have hnot : ¬ IsUnit M.det := by simp [hM]
    have hnotC : ¬ IsUnit (M.map Complex.ofRealHom).det := by
      rw [map_ofReal_det, hM, map_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit M hnot,
      Matrix.nonsing_inv_apply_not_isUnit (M.map Complex.ofRealHom) hnotC]; ext i j; simp
  · refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← map_ofReal_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
    exact map_one Complex.ofRealHom.mapMatrix

private lemma isSchurStable_iff_spectralRadius_map_lt_one {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) :
    B.IsSchurStable ↔ spectralRadius ℂ (B.map Complex.ofRealHom) < 1 := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff,
    spectralRadius_lt_one_iff_charpoly_roots]
  refine forall_congr' fun z ↦ imp_congr_left ?_
  have heq : (B.map Complex.ofRealHom).charpoly.eval z = Polynomial.aeval z B.charpoly := by
    rw [Matrix.charpoly_map]; change (B.charpoly.map (algebraMap ℝ ℂ)).eval z = _
    rw [Polynomial.eval_map_algebraMap]
  rw [heq]

/-- Complexification commutes with `Matrix.jacobiMatrix`. -/
@[simp, grind =] theorem jacobiMatrix_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofRealHom).jacobiMatrix = A.jacobiMatrix.map Complex.ofRealHom := by
  have hdiag : (A.map Complex.ofRealHom).diagPart = A.diagPart.map Complex.ofRealHom := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hsub : (A.map Complex.ofRealHom).diagPart - A.map Complex.ofRealHom =
      (A.diagPart - A).map Complex.ofRealHom := by rw [hdiag]; ext i j; simp
  rw [Matrix.jacobiMatrix_def, Matrix.jacobiMatrix_def, hsub, hdiag, ← map_ofReal_nonsing_inv,
    ← map_ofReal_mul]

/-- Complexification commutes with `Matrix.gaussSeidelMatrix`. -/
@[simp, grind =] theorem gaussSeidelMatrix_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofRealHom).gaussSeidelMatrix = A.gaussSeidelMatrix.map Complex.ofRealHom := by
  have hDL : (A.map Complex.ofRealHom).diagPart - (A.map Complex.ofRealHom).strictLowerNegPart =
      (A.diagPart - A.strictLowerNegPart).map Complex.ofRealHom := by
    ext i j; rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.ne, not_lt_of_gt hij]
    · simp
    · simp [hji, hji.ne']
  have hU : (A.map Complex.ofRealHom).strictUpperNegPart =
      A.strictUpperNegPart.map Complex.ofRealHom := by ext i j; by_cases h : i < j <;> simp [h]
  rw [Matrix.gaussSeidelMatrix_def, Matrix.gaussSeidelMatrix_def, hDL, hU,
    ← map_ofReal_nonsing_inv, ← map_ofReal_mul]

/-- Real-matrix bridge for Jacobi convergence: `ConvergesJacobi (A.map Complex.ofRealHom)` holds
iff `A.det ≠ 0`, `∀ i, A i i ≠ 0`, and `A.jacobiMatrix.IsSchurStable`. -/
theorem convergesJacobi_map_ofReal_iff_isSchurStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ConvergesJacobi (A.map Complex.ofRealHom) ↔
      A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ A.jacobiMatrix.IsSchurStable := by
  rw [convergesJacobi_iff_spectralRadius_lt_one, map_ofReal_det,
    map_ne_zero_iff _ Complex.ofRealHom.injective, jacobiMatrix_map_ofReal,
    ← isSchurStable_iff_spectralRadius_map_lt_one]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_; simp

/-- Characteristic-polynomial unit-disk bridge for Jacobi convergence on a real matrix `A`. -/
theorem convergesJacobi_map_ofReal_iff_charpoly_hasRootsInUnitDisk {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesJacobi (A.map Complex.ofRealHom) ↔ A.jacobiMatrix.charpoly.HasRootsInUnitDisk := by
  rw [convergesJacobi_map_ofReal_iff_isSchurStable,
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk]; simp [hdet, hdiag]

/-- Real-matrix bridge for Gauss–Seidel convergence:
`ConvergesGaussSeidel (A.map Complex.ofRealHom)` holds iff `A.det ≠ 0`, `∀ i, A i i ≠ 0`, and
`A.gaussSeidelMatrix.IsSchurStable`. -/
theorem convergesGaussSeidel_map_ofReal_iff_isSchurStable {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ConvergesGaussSeidel (A.map Complex.ofRealHom) ↔
      A.det ≠ 0 ∧ (∀ i : Fin n, A i i ≠ 0) ∧ A.gaussSeidelMatrix.IsSchurStable := by
  rw [convergesGaussSeidel_iff_spectralRadius_lt_one, map_ofReal_det,
    map_ne_zero_iff _ Complex.ofRealHom.injective, gaussSeidelMatrix_map_ofReal,
    ← isSchurStable_iff_spectralRadius_map_lt_one]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_; simp

/-- Characteristic-polynomial unit-disk bridge for Gauss–Seidel convergence on a real matrix `A`. -/
theorem convergesGaussSeidel_map_ofReal_iff_charpoly_hasRootsInUnitDisk {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesGaussSeidel (A.map Complex.ofRealHom) ↔
      A.gaussSeidelMatrix.charpoly.HasRootsInUnitDisk := by
  rw [convergesGaussSeidel_map_ofReal_iff_isSchurStable,
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk]; simp [hdet, hdiag]
end RealMatrixBridges

/-! ### 4. Gauss–Seidel Last-Row Factorization and Degree Reduction -/

section DegreeReduction

/-- Reduced Gauss–Seidel determinant pencil matrix over `ℂ`, obtained from `gaussSeidelDetMatrix`
by factoring `lam` out of the last row `i.val = n - 1`. -/
def gaussSeidelReducedDetMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if i.val = n - 1 then A i j else if j ≤ i then lam * A i j else A i j

/-- Definitional formula for `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix`. -/
theorem gaussSeidelReducedDetMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    gaussSeidelReducedDetMatrix A lam =
      Matrix.of fun i j : Fin n ↦
        if i.val = n - 1 then A i j else if j ≤ i then lam * A i j else A i j := by rfl

/-- Entrywise formula for `Papers.arxiv_2307_09809.gaussSeidelReducedDetMatrix`. -/
@[simp, grind =] theorem gaussSeidelReducedDetMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) (i j : Fin n) : gaussSeidelReducedDetMatrix A lam i j =
      if i.val = n - 1 then A i j else if j ≤ i then lam * A i j else A i j := by rfl

/-- At `lam = 1`, `gaussSeidelReducedDetMatrix A 1` equals `A`. -/
@[simp, grind =] theorem gaussSeidelReducedDetMatrix_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    gaussSeidelReducedDetMatrix A 1 = A := by
  ext i j; by_cases hi : i.val = n - 1
  · simp [hi]
  · by_cases hij : j ≤ i <;> simp [hi, hij]

/-- Reduced Gauss–Seidel characteristic determinant polynomial over `ℂ[X]`, obtained by removing
the factor `X` from the last row `i.val = n - 1` when `1 ≤ n` (and equal to `1` when `n = 0`). -/
noncomputable def gaussSeidelReducedPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℂ[X] :=
  (Matrix.of fun i j : Fin n ↦
    if i.val = n - 1 then C (A i j) else if j ≤ i then C (A i j) * X else C (A i j)).det

/-- Definitional formula for `Papers.arxiv_2307_09809.gaussSeidelReducedPoly`. -/
theorem gaussSeidelReducedPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    gaussSeidelReducedPoly A =
      (Matrix.of fun i j : Fin n ↦
        if i.val = n - 1 then C (A i j) else if j ≤ i then C (A i j) * X else C (A i j)).det := by
  rfl

/-- For `n = 0`, `gaussSeidelReducedPoly A = 1`. -/
@[simp, grind =] theorem gaussSeidelReducedPoly_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    gaussSeidelReducedPoly A = 1 := by simp [gaussSeidelReducedPoly_def]

/-- Evaluating `gaussSeidelReducedPoly A` at `lam : ℂ` computes
`(gaussSeidelReducedDetMatrix A lam).det`. -/
@[simp, grind =] theorem gaussSeidelReducedPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) : (gaussSeidelReducedPoly A).eval lam = (gaussSeidelReducedDetMatrix A lam).det := by
  rw [gaussSeidelReducedPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; by_cases hi : i.val = n - 1
  · simp [hi]
  · by_cases hij : j ≤ i
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hi, ↓reduceIte,
        hij, Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_X,
        gaussSeidelReducedDetMatrix_apply]
      exact mul_comm _ _
    · simp [hi, hij]

/-- Evaluating `gaussSeidelReducedPoly A` at `1` recovers `A.det`. -/
@[grind =] theorem gaussSeidelReducedPoly_eval_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (gaussSeidelReducedPoly A).eval 1 = A.det := by
  rw [gaussSeidelReducedPoly_eval, gaussSeidelReducedDetMatrix_one]

/-- **Gauss–Seidel last-row factorization**: for `1 ≤ n`, factoring `X` out of the last row of the
Gauss–Seidel determinant matrix yields `gaussSeidelDetPoly A = X * gaussSeidelReducedPoly A`. -/
theorem gaussSeidelDetPoly_eq_X_mul_reduced {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hn : 1 ≤ n) :
    gaussSeidelDetPoly A = X * gaussSeidelReducedPoly A := by
  set R : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i j : Fin n ↦
    if i.val = n - 1 then C (A i j) else if j ≤ i then C (A i j) * X else C (A i j)
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hrow : (Matrix.of fun i j : Fin n ↦ if j ≤ i then C (A i j) * X else C (A i j)) =
      R.updateRow i₀ ((X : ℂ[X]) • R i₀) := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hi : i = i₀
    · subst hi
      have hle : j ≤ i₀ := Fin.le_def.mpr (by have := j.isLt; dsimp [i₀]; omega)
      have hR : R i₀ j = C (A i₀ j) := by
        change (if i₀.val = n - 1 then C (A i₀ j) else _) = _; simp [i₀]
      simp only [Matrix.of_apply, hle, ↓reduceIte, Matrix.updateRow_self, Pi.smul_apply, hR,
        smul_eq_mul]; exact mul_comm (C (A i₀ j)) X
    · have hval : i.val ≠ n - 1 := fun hv ↦ hi (Fin.ext hv)
      simp [R, Matrix.updateRow_ne hi, hval]
  rw [gaussSeidelDetPoly_def, gaussSeidelReducedPoly_def, hrow, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self]

/-- When `∀ i, A i i ≠ 0`, `gaussSeidelReducedPoly A` is nonzero. -/
theorem gaussSeidelReducedPoly_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) : gaussSeidelReducedPoly A ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · intro h0
    exact gaussSeidelDetPoly_ne_zero hdiag
      (by rw [gaussSeidelDetPoly_eq_X_mul_reduced A hn, h0, mul_zero])

/-- **Gauss–Seidel reduced degree upper bound**: for `1 ≤ n`,
`(gaussSeidelReducedPoly A).natDegree ≤ n - 1`. -/
theorem gaussSeidelReducedPoly_natDegree_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hn : 1 ≤ n) :
    (gaussSeidelReducedPoly A).natDegree ≤ n - 1 := by
  by_cases h0 : gaussSeidelReducedPoly A = 0
  · simp [h0]
  · have hdeg := gaussSeidelDetPoly_natDegree_le A
    rw [gaussSeidelDetPoly_eq_X_mul_reduced A hn,
      Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X] at hdeg; omega

/-- **Exact degree of `gaussSeidelReducedPoly`**: for `1 ≤ n` and `∀ i, A i i ≠ 0`,
`(gaussSeidelReducedPoly A).natDegree = n - 1`. -/
theorem gaussSeidelReducedPoly_natDegree_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hn : 1 ≤ n)
    (hdiag : ∀ i : Fin n, A i i ≠ 0) : (gaussSeidelReducedPoly A).natDegree = n - 1 := by
  have hdeg := gaussSeidelDetPoly_natDegree_eq hdiag
  rw [gaussSeidelDetPoly_eq_X_mul_reduced A hn,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (gaussSeidelReducedPoly_ne_zero hdiag),
    Polynomial.natDegree_X] at hdeg; omega

/-- **Jacobi vs. Gauss–Seidel stability-polynomial degree comparison**: for `1 ≤ n` and
`∀ i, A i i ≠ 0`, the Jacobi determinant polynomial has degree strictly one greater than the
reduced Gauss–Seidel polynomial. -/
theorem jacobiDetPoly_natDegree_eq_gaussSeidelReducedPoly_add_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hn : 1 ≤ n) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    (jacobiDetPoly A).natDegree = (gaussSeidelReducedPoly A).natDegree + 1 := by
  rw [jacobiDetPoly_natDegree_eq hdiag, gaussSeidelReducedPoly_natDegree_eq hn hdiag]; omega

/-- For `1 ≤ n` and `∀ i, A i i ≠ 0`, `A.gaussSeidelMatrix.charpoly` factors `X` explicitly via
`gaussSeidelReducedPoly A`. -/
theorem charpoly_gaussSeidelMatrix_eq_X_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hn : 1 ≤ n)
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    A.gaussSeidelMatrix.charpoly = X * (C (∏ i : Fin n, A i i)⁻¹ * gaussSeidelReducedPoly A) := by
  have hprod : ∏ i : Fin n, A i i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  have hfac := (gaussSeidelDetPoly_eq_C_prod_mul_charpoly hdiag).symm.trans
    (gaussSeidelDetPoly_eq_X_mul_reduced A hn)
  calc A.gaussSeidelMatrix.charpoly
      = C (∏ i : Fin n, A i i)⁻¹ * (C (∏ i : Fin n, A i i) * A.gaussSeidelMatrix.charpoly) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hprod, C_1, one_mul]
    _ = C (∏ i : Fin n, A i i)⁻¹ * (X * gaussSeidelReducedPoly A) := by rw [hfac]
    _ = X * (C (∏ i : Fin n, A i i)⁻¹ * gaussSeidelReducedPoly A) := by ring

/-- **Reduced Gauss–Seidel convergence criterion**: for nonsingular `A` with nonzero diagonal
entries, `ConvergesGaussSeidel A` holds if and only if every complex root of the degree-`(n - 1)`
polynomial `gaussSeidelReducedPoly A` satisfies `‖lam‖ < 1`. -/
theorem convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesGaussSeidel A ↔ ∀ lam : ℂ, (gaussSeidelReducedPoly A).eval lam = 0 → ‖lam‖ < 1 := by
  rw [convergesGaussSeidel_iff_gaussSeidelDetPoly_roots hdet hdiag]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gaussSeidelDetPoly_def]
  · simp_rw [gaussSeidelDetPoly_eq_X_mul_reduced A hn, eval_mul, eval_X, mul_eq_zero]
    exact ⟨fun h lam hlam ↦ h lam (Or.inr hlam), fun h lam hlam ↦
      hlam.elim (fun h0 ↦ by simp [h0]) (h lam)⟩
end DegreeReduction

/-! ### 5. Explicit `2 × 2` and `3 × 3` Positive and Negative Convergence Witnesses -/

section Witnesses
/-- Explicit `2 × 2` positive and negative witnesses with all entries nonzero:
1. `A = [[2, 1], [1, 2]]` satisfies `A.det ≠ 0`, `∀ i, A i i ≠ 0`, `ConvergesJacobi A`, and
   `ConvergesGaussSeidel A`, with `(jacobiDetPoly A).natDegree = 2` and
   `(gaussSeidelReducedPoly A).natDegree = 1`.
2. `B = [[1, 2], [2, 1]]` satisfies `B.det ≠ 0` and `∀ i, B i i ≠ 0`, while both Jacobi and
   Gauss–Seidel diverge (`¬ ConvergesJacobi B` and `¬ ConvergesGaussSeidel B`). -/
theorem exists_converges_and_diverges_fin_two :
    (∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.det ≠ 0 ∧ (∀ i j : Fin 2, A i j ≠ 0) ∧
      (jacobiDetPoly A).natDegree = 2 ∧ (gaussSeidelReducedPoly A).natDegree = 1 ∧
      ConvergesJacobi A ∧ ConvergesGaussSeidel A) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℂ,
      B.det ≠ 0 ∧ (∀ i j : Fin 2, B i j ≠ 0) ∧
      ¬ ConvergesJacobi B ∧ ¬ ConvergesGaussSeidel B) := by
  constructor
  · let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2
    have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [A]
    have hall : ∀ i j : Fin 2, A i j ≠ 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    have hdiag : ∀ i : Fin 2, A i i ≠ 0 := fun i ↦ hall i i
    refine ⟨A, hdet, hall, jacobiDetPoly_natDegree_eq hdiag,
      gaussSeidelReducedPoly_natDegree_eq (by omega) hdiag, ?_, ?_⟩
    · rw [convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdet hdiag]; intro lam hlam
      have hdet_eq : (jacobiDetMatrix A lam).det = 4 * lam ^ 2 - 1 := by
        rw [Matrix.det_fin_two]; norm_num [A]; ring
      have hsq : lam ^ 2 = (1 / 4 : ℂ) := by
        rw [hdet_eq] at hlam; linear_combination (1 / 4 : ℂ) * hlam
      have hn2 : ‖lam‖ ^ 2 = 1 / 4 := by rw [← Complex.norm_pow, hsq]; norm_num
      nlinarith [norm_nonneg lam]
    · rw [convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hdet hdiag]; intro lam hlam
      have hdet_eq : (gaussSeidelReducedDetMatrix A lam).det = 4 * lam - 1 := by
        rw [Matrix.det_fin_two]; norm_num [A, Fin.le_def]; ring
      have hval : lam = (1 / 4 : ℂ) := by
        rw [gaussSeidelReducedPoly_eval, hdet_eq] at hlam; linear_combination (1 / 4 : ℂ) * hlam
      rw [hval]; norm_num
  · let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 1
    have hdet : B.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [B]
    have hall : ∀ i j : Fin 2, B i j ≠ 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [B]
    have hdiag : ∀ i : Fin 2, B i i ≠ 0 := fun i ↦ hall i i
    refine ⟨B, hdet, hall, ?_, ?_⟩
    · rw [convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdet hdiag]; intro hJ
      have hlt := hJ 2 (by rw [Matrix.det_fin_two]; norm_num [B])
      norm_num at hlt
    · rw [convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hdet hdiag]; intro hGS
      have hlt := hGS 4 (by
        rw [gaussSeidelReducedPoly_eval, Matrix.det_fin_two]; norm_num [B, Fin.le_def])
      norm_num at hlt

/-- Explicit `3 × 3` nonsingular coupled matrix `A = [[3, 2, 2], [2, 3, 2], [2, 2, 3]]` for which
the Gauss–Seidel method converges (`ConvergesGaussSeidel A`) while the Jacobi method diverges
(`¬ ConvergesJacobi A`). -/
theorem exists_convergesGaussSeidel_and_not_convergesJacobi_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      A.det ≠ 0 ∧ (∀ i j : Fin 3, A i j ≠ 0) ∧
      ConvergesGaussSeidel A ∧ ¬ ConvergesJacobi A := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = j then 3 else 2
  have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_three]; norm_num [A, Fin.ext_iff]
  have hall : ∀ i j : Fin 3, A i j ≠ 0 := fun i j ↦ by by_cases h : i = j <;> simp [A, h]
  have hdiag : ∀ i : Fin 3, A i i ≠ 0 := fun i ↦ hall i i
  refine ⟨A, hdet, hall, ?_, ?_⟩
  · rw [convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hdet hdiag]; intro lam hlam
    have hdet_eq : (gaussSeidelReducedDetMatrix A lam).det =
        ((27 : ℝ) : ℂ) * lam ^ 2 + ((-28 : ℝ) : ℂ) * lam + ((8 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_three]; norm_num [A, Fin.ext_iff, Fin.le_def]; ring
    have hquad : ((27 : ℝ) : ℂ) * lam ^ 2 + ((-28 : ℝ) : ℂ) * lam + ((8 : ℝ) : ℂ) = 0 := by
      rwa [gaussSeidelReducedPoly_eval, hdet_eq] at hlam
    exact Polynomial.norm_lt_one_of_pos_quadratic (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hquad
  · rw [convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdet hdiag]; intro hJ
    have hlt := hJ (-4 / 3) (by rw [Matrix.det_fin_three]; norm_num [A, Fin.ext_iff])
    norm_num at hlt

/-- Explicit `3 × 3` nonsingular coupled matrix `A = [[1, 2, -2], [1, 1, 1], [2, 2, 1]]` for which
the Jacobi method converges (`ConvergesJacobi A`, nilpotent Jacobi matrix with `jacobiDetPoly A =
X ^ 3`) while the Gauss–Seidel method diverges (`¬ ConvergesGaussSeidel A`, eigenvalue `2`). -/
theorem exists_convergesJacobi_and_not_convergesGaussSeidel_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      A.det ≠ 0 ∧ (∀ i j : Fin 3, A i j ≠ 0) ∧
      ConvergesJacobi A ∧ ¬ ConvergesGaussSeidel A := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => -2
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 1
  have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_three]; norm_num [A]
  have hall : ∀ i j : Fin 3, A i j ≠ 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hdiag : ∀ i : Fin 3, A i i ≠ 0 := fun i ↦ hall i i
  refine ⟨A, hdet, hall, ?_, ?_⟩
  · rw [convergesJacobi_iff_forall_det_eq_zero_norm_lt_one hdet hdiag]; intro lam hlam
    have hdet_eq : (jacobiDetMatrix A lam).det = lam ^ 3 := by
      rw [Matrix.det_fin_three]; norm_num [A, Fin.ext_iff]; ring
    have hcube : lam ^ 3 = 0 := by rwa [hdet_eq] at hlam
    have hlam0 : lam = 0 := by simpa using hcube
    simp [hlam0]
  · rw [convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hdet hdiag]; intro hGS
    have hlt := hGS 2 (by
      rw [gaussSeidelReducedPoly_eval, Matrix.det_fin_three]; norm_num [A, Fin.le_def])
    norm_num at hlt
end Witnesses
end Papers.arxiv_2307_09809
end
