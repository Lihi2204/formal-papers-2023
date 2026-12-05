module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bharadwaj, Osman Asif Malik, Riley
   Murray, Laura Grigori, Aydin Buluc, James Demmel, "Fast Exact Leverage Score Sampling from
   Khatri-Rao Products with Applications to Tensor Decomposition", arXiv:2301.12584,
   https://arxiv.org/abs/2301.12584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardNumericalRadius
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeverageLeastSquares
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Preliminaries: Matrix Products, Khatri-Rao Gram Identity, and Leverage Score Sampling

This module formalizes the mathematical preliminaries for fast exact leverage-score sampling from
Khatri-Rao products (Bharadwaj, Malik, Murray, Grigori, Buluc, and Demmel, `arXiv:2301.12584`)
under standard Lean axioms:

1. **Generalized inner products (`genInner`, `genInnerFin`)**: three-matrix and `Fin k` entrywise
   summed products, multilinearity, Hadamard associativity, `Matrix.vecMulVec` contractions, and
   nonnegativity `0 ≤ genInner (h hᵀ) (u uᵀ) Y` for positive semidefinite `Y`.
2. **Matrix, Hadamard, Kronecker, and Khatri-Rao products (`paperKronecker`, `hadamardFin`,
   `vecHadamardFin`, `khatriRao`, `krpFin`)**: `N`-fold Hadamard products via
   `Matrix.hadamardFinProd` (empty product = all-ones array), positive semidefiniteness of
   `Matrix.of 1` and `Mᵀ * M`, binary and `N`-fold Khatri-Rao products bridged to
   `Matrix.khatriRao` and `Matrix.piKhatriRao`, and `(krpFin U)ᵀ * krpFin U = ⊛_k (U_kᵀ U_k)`.
3. **Leverage scores, row sampling, and least-squares guarantee (`rowLeverageScore`,
   `rowLeveragePMF`, `leverageSamplingMatrix`, `leverage_score_least_squares_guarantee`)**:
   Moore–Penrose leverage scores `ℓ_i(A) = A[i, :] (Aᵀ A)⁺ A[i, :]ᵀ`, equivalence with
   `Matrix.mpLeverageScore`, bounds `0 ≤ ℓ_i(A) ≤ 1`, trace-rank sum `∑ i, ℓ_i(A) = A.rank`,
   reduced QR orthonormal-column formulas, row-sampling distributions and matrices, and the
   `(1 + ε)` Frobenius least-squares approximation guarantee.
4. **Non-degenerate concrete witnesses**: rank-2 Khatri-Rao factorizations, non-uniform leverage
   scores, and least-squares sampling guarantees.

## Main declarations

- `Papers.arxiv_2301_12584.genInner`, `genInner_def`, `genInner_apply`, `genInner_vecMulVec_left`,
  `genInner_vecMulVec_right`, `genInner_posSemidef_nonneg`, `genInnerFin`, `genInnerFin_def`,
  `genInnerFin_apply`.
- `Papers.arxiv_2301_12584.paperKronecker`, `hadamardFin`, `hadamardFin_eq_hadamardFinProd`,
  `hadamardFin_succ`, `vecHadamardFin`, `vecHadamardFin_succ`,
  `vecMulVec_vecHadamardFin_eq_hadamardFin`, `allOnes_posSemidef`,
  `posSemidef_transpose_mul_self`, `khatriRao`, `khatriRao_eq_matrix_khatriRao`,
  `transpose_khatriRao_mul_self`, `krpFin`, `krpFin_eq_piKhatriRao`, `transpose_krpFin_mul_self`.
- `Papers.arxiv_2301_12584.rowLeverageScore`, `rowLeverageScore_eq_mpLeverageScore`,
  `rowLeverageScore_nonneg`, `rowLeverageScore_le_one`, `sum_rowLeverageScore_eq_rank`,
  `rowLeverageScore_eq_sum_sq_of_qr`, `rowLeveragePMF`, `leverageSamplingMatrix`,
  `leverage_score_least_squares_guarantee`.
- `Papers.arxiv_2301_12584.genInner_posSemidef_witness`, `krpFin_rank_two_witness`,
  `leverage_score_least_squares_witness`.

## Source correspondence

- `neurips_2023.tex`, Section 2 & Appendix A.2
  (`\label{appendix:notation}`, Table 2 `\label{tab:matrix-product-definitions}`):
  `genInner`, `genInnerFin`, `paperKronecker`, `hadamardFin`, `vecHadamardFin`, `khatriRao`,
  `krpFin`, and the Khatri-Rao Gram identity `transpose_krpFin_mul_self`.
- `neurips_2023.tex`, Section 2.1:
  Eq. (300) `leverageSamplingMatrix`, Eq. `\eqref{eq:leverage_definition}` `rowLeverageScore`,
  QR formula `rowLeverageScore_eq_sum_sq_of_qr`, `sum_rowLeverageScore_eq_rank`, `rowLeveragePMF`,
  and Theorem 2.1 `\label{thm:lev_score_lowerbounds}` `leverage_score_least_squares_guarantee`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2301_12584

/-! ### 1. Generalized inner products -/

section GeneralizedInnerProducts

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Three-matrix generalized inner product `⟨A, B, C⟩ = ∑ i, ∑ j, A i j * B i j * C i j`. -/
def genInner (A B C : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j * B i j * C i j

/-- Definitional expansion of `genInner`. -/
theorem genInner_def (A B C : Matrix m n ℝ) :
    genInner A B C = ∑ i : m, ∑ j : n, A i j * B i j * C i j := by rfl

/-- Entrywise sum formula for `genInner`. -/
@[simp, grind =]
theorem genInner_apply (A B C : Matrix m n ℝ) :
    genInner A B C = ∑ i : m, ∑ j : n, A i j * B i j * C i j := by rfl

/-- Additivity of `genInner` in the first matrix argument. -/
theorem genInner_add_left (A₁ A₂ B C : Matrix m n ℝ) :
    genInner (A₁ + A₂) B C = genInner A₁ B C + genInner A₂ B C := by
  simp only [genInner_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `genInner` in the second matrix argument. -/
theorem genInner_add_mid (A B₁ B₂ C : Matrix m n ℝ) :
    genInner A (B₁ + B₂) C = genInner A B₁ C + genInner A B₂ C := by
  simp only [genInner_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Additivity of `genInner` in the third matrix argument. -/
theorem genInner_add_right (A B C₁ C₂ : Matrix m n ℝ) :
    genInner A B (C₁ + C₂) = genInner A B C₁ + genInner A B C₂ := by
  simp only [genInner_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `genInner` in the first matrix argument. -/
theorem genInner_smul_left (c : ℝ) (A B C : Matrix m n ℝ) :
    genInner (c • A) B C = c * genInner A B C := by
  simp only [genInner_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Scalar homogeneity of `genInner` in the second matrix argument. -/
theorem genInner_smul_mid (c : ℝ) (A B C : Matrix m n ℝ) :
    genInner A (c • B) C = c * genInner A B C := by
  simp only [genInner_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm,
    mul_assoc]

/-- Scalar homogeneity of `genInner` in the third matrix argument. -/
theorem genInner_smul_right (c : ℝ) (A B C : Matrix m n ℝ) :
    genInner A B (c • C) = c * genInner A B C := by
  simp only [genInner_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm,
    mul_assoc]

/-- Finite-sum linearity of `genInner` in the first argument. -/
theorem genInner_sum_left {ι : Type*} (s : Finset ι) (A : ι → Matrix m n ℝ)
    (B C : Matrix m n ℝ) :
    genInner (∑ t ∈ s, A t) B C = ∑ t ∈ s, genInner (A t) B C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [genInner_apply]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, genInner_add_left, ih]

/-- Finite-sum linearity of `genInner` in the second argument. -/
theorem genInner_sum_mid {ι : Type*} (s : Finset ι) (A : Matrix m n ℝ) (B : ι → Matrix m n ℝ)
    (C : Matrix m n ℝ) :
    genInner A (∑ t ∈ s, B t) C = ∑ t ∈ s, genInner A (B t) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [genInner_apply]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, genInner_add_mid, ih]

/-- Finite-sum linearity of `genInner` in the third argument. -/
theorem genInner_sum_right {ι : Type*} (s : Finset ι) (A B : Matrix m n ℝ)
    (C : ι → Matrix m n ℝ) :
    genInner A B (∑ t ∈ s, C t) = ∑ t ∈ s, genInner A B (C t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [genInner_apply]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, genInner_add_right, ih]

/-- Symmetry of `genInner` in its first two arguments. -/
theorem genInner_comm_left_mid (A B C : Matrix m n ℝ) : genInner A B C = genInner B A C :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `genInner` in its last two arguments. -/
theorem genInner_comm_mid_right (A B C : Matrix m n ℝ) : genInner A B C = genInner A C B :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Associativity of Hadamard factors across arguments of `genInner`:
`⟨A, B ⊙ C, D⟩ = ⟨A, B, D ⊙ C⟩`. -/
theorem genInner_hadamard_assoc (A B C D : Matrix m n ℝ) :
    genInner A (B ⊙ C) D = genInner A B (D ⊙ C) := by
  simp only [genInner_apply, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contraction of `Matrix.vecMulVec u v` in the first argument of `genInner`:
`⟨u vᵀ, B, C⟩ = u ⬝ᵥ ((B ⊙ C) *ᵥ v)`. -/
theorem genInner_vecMulVec_left (u : m → ℝ) (v : n → ℝ) (B C : Matrix m n ℝ) :
    genInner (Matrix.vecMulVec u v) B C = u ⬝ᵥ ((B ⊙ C) *ᵥ v) := by
  simp only [genInner_apply, dotProduct, Matrix.mulVec, Matrix.hadamard_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contraction of `Matrix.vecMulVec u v` in the second argument of `genInner`:
`⟨A, u vᵀ, C⟩ = u ⬝ᵥ ((A ⊙ C) *ᵥ v)`. -/
theorem genInner_vecMulVec_mid (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) (C : Matrix m n ℝ) :
    genInner A (Matrix.vecMulVec u v) C = u ⬝ᵥ ((A ⊙ C) *ᵥ v) := by
  rw [genInner_comm_left_mid, genInner_vecMulVec_left]

/-- Contraction of `Matrix.vecMulVec u v` in the third argument of `genInner`:
`⟨A, B, u vᵀ⟩ = u ⬝ᵥ ((A ⊙ B) *ᵥ v)`. -/
theorem genInner_vecMulVec_right (A B : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    genInner A B (Matrix.vecMulVec u v) = u ⬝ᵥ ((A ⊙ B) *ᵥ v) := by
  rw [genInner_comm_mid_right, genInner_vecMulVec_mid]

/-- Quadratic contraction of two outer products against `Y`:
`⟨h₁ h₂ᵀ, u₁ u₂ᵀ, Y⟩ = (h₁ * u₁) ⬝ᵥ (Y *ᵥ (h₂ * u₂))`. -/
theorem genInner_vecMulVec_vecMulVec (h₁ u₁ : m → ℝ) (h₂ u₂ : n → ℝ) (Y : Matrix m n ℝ) :
    genInner (Matrix.vecMulVec h₁ h₂) (Matrix.vecMulVec u₁ u₂) Y =
      (h₁ * u₁) ⬝ᵥ (Y *ᵥ (h₂ * u₂)) := by
  simp only [genInner_apply, dotProduct, Matrix.mulVec, Pi.mul_apply, Matrix.vecMulVec_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Fintype m] in
/-- **Nonnegativity of generalized inner products with positive semidefinite matrices**:
`0 ≤ ⟨h hᵀ, u uᵀ, Y⟩` for any `h u : n → ℝ` and positive semidefinite `Y : Matrix n n ℝ`. -/
theorem genInner_posSemidef_nonneg (h u : n → ℝ) {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
    0 ≤ genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec u u) Y := by
  rw [genInner_vecMulVec_vecMulVec]
  simpa only [star_trivial] using hY.dotProduct_mulVec_nonneg (h * u)

/-- `Fin k` generalized inner product `⟨M₀, ..., M_{k-1}⟩ = ∑ i, ∑ j, ∏ a, M a i j`. -/
def genInnerFin {k : ℕ} (M : Fin k → Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, ∏ a : Fin k, M a i j

/-- Definitional expansion of `genInnerFin`. -/
theorem genInnerFin_def {k : ℕ} (M : Fin k → Matrix m n ℝ) :
    genInnerFin M = ∑ i : m, ∑ j : n, ∏ a : Fin k, M a i j := by rfl

/-- Entrywise sum-product formula for `genInnerFin`. -/
@[simp, grind =]
theorem genInnerFin_apply {k : ℕ} (M : Fin k → Matrix m n ℝ) :
    genInnerFin M = ∑ i : m, ∑ j : n, ∏ a : Fin k, M a i j := by rfl

/-- For `k = 0` matrices, `genInnerFin M = card m * card n`. -/
theorem genInnerFin_zero (M : Fin 0 → Matrix m n ℝ) :
    genInnerFin M = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by simp [genInnerFin_apply]

/-- For `k = 3` matrices `![A, B, C]`, `genInnerFin` agrees with `genInner A B C`. -/
theorem genInnerFin_three (A B C : Matrix m n ℝ) :
    genInnerFin ![A, B, C] = genInner A B C := by
  simp [genInnerFin_apply, genInner_apply, Fin.prod_univ_three]

omit [Fintype m] [Fintype n] in
private lemma prod_update_matrix_eq {k : ℕ}
    (M : Fin k → Matrix m n ℝ) (a : Fin k) (X : Matrix m n ℝ) (i : m) (j : n) :
    (∏ b : Fin k, Function.update M a X b i j) =
      X i j * ∏ b ∈ Finset.univ.erase a, M b i j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ Function.update M a X b i j)
    (Finset.mem_univ a), Function.update_self]
  exact congrArg (X i j * ·) (Finset.prod_congr rfl fun b hb ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hb).1 X M])

/-- Additivity of `genInnerFin` in any coordinate `a : Fin k`. -/
theorem genInnerFin_update_add {k : ℕ} (M : Fin k → Matrix m n ℝ) (a : Fin k)
    (X Y : Matrix m n ℝ) :
    genInnerFin (Function.update M a (X + Y)) =
      genInnerFin (Function.update M a X) + genInnerFin (Function.update M a Y) := by
  simp only [genInnerFin_apply]
  have hent (i : m) (j : n) :
      (∏ b : Fin k, Function.update M a (X + Y) b i j) =
        (∏ b : Fin k, Function.update M a X b i j) +
          (∏ b : Fin k, Function.update M a Y b i j) := by
    rw [prod_update_matrix_eq, prod_update_matrix_eq, prod_update_matrix_eq, Matrix.add_apply,
      add_mul]
  simp_rw [hent, Finset.sum_add_distrib]

/-- Scalar homogeneity of `genInnerFin` in any coordinate `a : Fin k`. -/
theorem genInnerFin_update_smul {k : ℕ} (M : Fin k → Matrix m n ℝ) (a : Fin k)
    (c : ℝ) (X : Matrix m n ℝ) :
    genInnerFin (Function.update M a (c • X)) = c * genInnerFin (Function.update M a X) := by
  simp only [genInnerFin_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prod_update_matrix_eq, prod_update_matrix_eq, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Vanishing of `genInnerFin` when any coordinate `a : Fin k` is zero. -/
theorem genInnerFin_update_zero {k : ℕ} (M : Fin k → Matrix m n ℝ) (a : Fin k) :
    genInnerFin (Function.update M a 0) = 0 := by
  simp only [genInnerFin_apply, prod_update_matrix_eq, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero]

/-- Finite-sum linearity of `genInnerFin` in any coordinate `a : Fin k`. -/
theorem genInnerFin_update_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (M : Fin k → Matrix m n ℝ) (a : Fin k) (f : ι → Matrix m n ℝ) :
    genInnerFin (Function.update M a (∑ t ∈ s, f t)) =
      ∑ t ∈ s, genInnerFin (Function.update M a (f t)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, genInnerFin_update_zero, Finset.sum_empty]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, genInnerFin_update_add, ih]

end GeneralizedInnerProducts

/-! ### 2. Matrix, Hadamard, Kronecker, and Khatri-Rao products -/

section MatrixProductsAndKRP

/-- Kronecker product with pair indexing `C[(i₂, i₁), (j₂, j₁)] = A[i₁, j₁] * B[i₂, j₂]`. -/
def paperKronecker {m₁ n₁ m₂ n₂ : Type*} (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    Matrix (m₂ × m₁) (n₂ × n₁) ℝ := B ⊗ₖ A

/-- Definitional expansion of `paperKronecker`. -/
theorem paperKronecker_def {m₁ n₁ m₂ n₂ : Type*} (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    paperKronecker A B = B ⊗ₖ A := by rfl

/-- Entrywise formula `paperKronecker A B (i₂, i₁) (j₂, j₁) = A i₁ j₁ * B i₂ j₂`. -/
@[simp, grind =]
theorem paperKronecker_apply {m₁ n₁ m₂ n₂ : Type*} (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ)
    (i : m₂ × m₁) (j : n₂ × n₁) :
    paperKronecker A B i j = A i.2 j.2 * B i.1 j.1 := by simp [paperKronecker, mul_comm]

/-- Iterated `Fin N` Hadamard product of matrices via `Matrix.hadamardFinProd`
(empty product = `Matrix.of 1`). -/
def hadamardFin {m n : Type*} {N : ℕ} (M : Fin N → Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.hadamardFinProd M

/-- Bridge identifying `hadamardFin` with `Matrix.hadamardFinProd`. -/
theorem hadamardFin_eq_hadamardFinProd {m n : Type*} {N : ℕ} (M : Fin N → Matrix m n ℝ) :
    hadamardFin M = Matrix.hadamardFinProd M := by rfl

/-- Definitional expansion of `hadamardFin`. -/
theorem hadamardFin_def {m n : Type*} {N : ℕ} (M : Fin N → Matrix m n ℝ) :
    hadamardFin M = Matrix.of fun i j ↦ ∏ k : Fin N, M k i j :=
  Matrix.hadamardFinProd_def M

/-- Entrywise product formula for `hadamardFin`. -/
@[simp, grind =]
theorem hadamardFin_apply {m n : Type*} {N : ℕ} (M : Fin N → Matrix m n ℝ) (i : m) (j : n) :
    hadamardFin M i j = ∏ k : Fin N, M k i j :=
  Matrix.hadamardFinProd_apply M i j

/-- Empty `Fin 0` Hadamard product is the all-ones matrix `Matrix.of 1`. -/
@[simp]
theorem hadamardFin_zero {m n : Type*} (M : Fin 0 → Matrix m n ℝ) :
    hadamardFin M = Matrix.of 1 :=
  Matrix.hadamardFinProd_zero M

/-- Inductive splitting of `hadamardFin` at index `0`. -/
theorem hadamardFin_succ {m n : Type*} {N : ℕ} (M : Fin (N + 1) → Matrix m n ℝ) :
    hadamardFin M = M 0 ⊙ hadamardFin fun k : Fin N ↦ M k.succ :=
  Matrix.hadamardFinProd_succ M

/-- Inductive splitting of `hadamardFin` at `Fin.last N`. -/
theorem hadamardFin_castSucc {m n : Type*} {N : ℕ} (M : Fin (N + 1) → Matrix m n ℝ) :
    hadamardFin M = hadamardFin (fun k : Fin N ↦ M k.castSucc) ⊙ M (Fin.last N) := by
  ext i j; simp [Fin.prod_univ_castSucc]

/-- Unary `Fin 1` Hadamard product reduces to `M 0`. -/
@[simp]
theorem hadamardFin_one {m n : Type*} (M : Fin 1 → Matrix m n ℝ) : hadamardFin M = M 0 :=
  Matrix.hadamardFinProd_one M

/-- Binary `Fin 2` Hadamard product agrees with `A ⊙ B`. -/
theorem hadamardFin_two {m n : Type*} (A B : Matrix m n ℝ) : hadamardFin ![A, B] = A ⊙ B :=
  Matrix.hadamardFinProd_two ![A, B]

/-- Any real Gram matrix `Mᵀ * M` is positive semidefinite. -/
theorem posSemidef_transpose_mul_self {m n : Type*} [Fintype m] [Finite n] (M : Matrix m n ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

/-- The `R × R` all-ones matrix `Matrix.of 1` is positive semidefinite. -/
theorem allOnes_posSemidef {R : ℕ} : (Matrix.of 1 : Matrix (Fin R) (Fin R) ℝ).PosSemidef := by
  have heq : (Matrix.of 1 : Matrix (Fin R) (Fin R) ℝ) =
      (Matrix.of fun (_ : Fin 1) (_ : Fin R) ↦ (1 : ℝ))ᵀ *
        Matrix.of fun (_ : Fin 1) (_ : Fin R) ↦ (1 : ℝ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [heq]
  exact posSemidef_transpose_mul_self _

/-- Iterated `Fin N` Hadamard product of vectors `Fin N → Fin R → ℝ` (empty product = `1`). -/
def vecHadamardFin {R : Type*} {N : ℕ} (v : Fin N → R → ℝ) : R → ℝ :=
  fun r ↦ ∏ k : Fin N, v k r

/-- Definitional expansion of `vecHadamardFin`. -/
theorem vecHadamardFin_def {R : Type*} {N : ℕ} (v : Fin N → R → ℝ) :
    vecHadamardFin v = fun r ↦ ∏ k : Fin N, v k r := by rfl

/-- Coordinatewise product formula for `vecHadamardFin`. -/
@[simp, grind =]
theorem vecHadamardFin_apply {R : Type*} {N : ℕ} (v : Fin N → R → ℝ) (r : R) :
    vecHadamardFin v r = ∏ k : Fin N, v k r := by rfl

/-- Empty `Fin 0` vector Hadamard product is the all-ones vector `1`. -/
@[simp]
theorem vecHadamardFin_zero {R : Type*} (v : Fin 0 → R → ℝ) : vecHadamardFin v = 1 := by
  ext r; simp

/-- Inductive splitting of `vecHadamardFin` at index `0`. -/
theorem vecHadamardFin_succ {R : Type*} {N : ℕ} (v : Fin (N + 1) → R → ℝ) :
    vecHadamardFin v = v 0 * vecHadamardFin fun k : Fin N ↦ v k.succ := by
  ext r; simp [Fin.prod_univ_succ]

/-- Inductive splitting of `vecHadamardFin` at `Fin.last N`. -/
theorem vecHadamardFin_castSucc {R : Type*} {N : ℕ} (v : Fin (N + 1) → R → ℝ) :
    vecHadamardFin v = vecHadamardFin (fun k : Fin N ↦ v k.castSucc) * v (Fin.last N) := by
  ext r; simp [Fin.prod_univ_castSucc]

/-- Unary `Fin 1` vector Hadamard product reduces to `v 0`. -/
@[simp]
theorem vecHadamardFin_one {R : Type*} (v : Fin 1 → R → ℝ) : vecHadamardFin v = v 0 := by
  ext r; simp

/-- Outer product of `Fin N` vector Hadamard products equals the `Fin N` matrix Hadamard product
of the factor outer products: `(⊛_k u_k)(⊛_k v_k)ᵀ = ⊛_k (u_k v_kᵀ)`. -/
theorem vecMulVec_vecHadamardFin_eq_hadamardFin {R : Type*} {N : ℕ} (u v : Fin N → R → ℝ) :
    Matrix.vecMulVec (vecHadamardFin u) (vecHadamardFin v) =
      hadamardFin fun k ↦ Matrix.vecMulVec (u k) (v k) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, vecHadamardFin_apply, hadamardFin_apply,
    Finset.prod_mul_distrib]

/-- Binary Khatri-Rao product `A ⊙ B : Matrix (m₂ × m₁) n ℝ` (columnwise Kronecker product
with entries `(khatriRao A B) (i₂, i₁) j = A i₁ j * B i₂ j`), defined via
`Matrix.khatriRao B A`. -/
def khatriRao {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    Matrix (m₂ × m₁) n ℝ :=
  Matrix.khatriRao B A

/-- Equivalence between `khatriRao A B` and `Matrix.khatriRao B A`. -/
theorem khatriRao_eq_matrix_khatriRao {m₁ m₂ n : Type*}
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    khatriRao A B = Matrix.khatriRao B A := by rfl

/-- Definitional expansion of `khatriRao`. -/
theorem khatriRao_def {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    khatriRao A B = Matrix.of fun (i : m₂ × m₁) j ↦ A i.2 j * B i.1 j := by
  ext i j; simp [khatriRao, Matrix.khatriRao_apply, mul_comm]

/-- Entrywise formula for `khatriRao`. -/
@[simp, grind =]
theorem khatriRao_apply {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (i : m₂ × m₁) (j : n) : khatriRao A B i j = A i.2 j * B i.1 j := by
  simp [khatriRao, Matrix.khatriRao_apply, mul_comm]

/-- Row `(i₂, i₁)` of `khatriRao A B` is the pointwise product `A i₁ * B i₂`. -/
theorem khatriRao_row {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (i : m₂ × m₁) :
    khatriRao A B i = A i.2 * B i.1 := by
  ext j; simp

/-- Column `j` of `khatriRao A B` equals the `paperKronecker` product of the `j`-th columns. -/
theorem khatriRao_col_eq_kronecker {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (i : m₂ × m₁) (j : n) :
    khatriRao A B i j =
      paperKronecker (Matrix.of fun (r : m₁) (_ : Unit) ↦ A r j)
        (Matrix.of fun (r : m₂) (_ : Unit) ↦ B r j) i ((), ()) := by simp

/-- **Binary Khatri-Rao Gram identity**:
`(khatriRao A B)ᵀ * khatriRao A B = (Aᵀ * A) ⊙ (Bᵀ * B)`. -/
theorem transpose_khatriRao_mul_self {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    (khatriRao A B)ᵀ * khatriRao A B = (Aᵀ * A) ⊙ (Bᵀ * B) := by
  rw [khatriRao_eq_matrix_khatriRao, Matrix.transpose_khatriRao_mul_khatriRao]
  ext j₁ j₂; simp [mul_comm]

/-- `N`-fold Khatri-Rao product of factor matrices `U k : Matrix (Fin (I k)) (Fin R) ℝ`,
defined as `Matrix.piKhatriRao U`. -/
def krpFin {N R : ℕ} {I : Fin N → ℕ} (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    Matrix (∀ k : Fin N, Fin (I k)) (Fin R) ℝ :=
  Matrix.piKhatriRao U

/-- Equivalence between `krpFin U` and `Matrix.piKhatriRao U`. -/
theorem krpFin_eq_piKhatriRao {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    krpFin U = Matrix.piKhatriRao U := by rfl

/-- Definitional expansion of `krpFin`. -/
theorem krpFin_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    krpFin U = Matrix.of fun i r ↦ ∏ k : Fin N, U k (i k) r := by rfl

/-- Entrywise formula for `krpFin`. -/
@[simp, grind =]
theorem krpFin_apply {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (i : ∀ k : Fin N, Fin (I k)) (r : Fin R) :
    krpFin U i r = ∏ k : Fin N, U k (i k) r := by rfl

/-- Row `i` of `krpFin U` is `vecHadamardFin fun k ↦ U k (i k)`. -/
theorem krpFin_row {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (i : ∀ k : Fin N, Fin (I k)) :
    krpFin U i = vecHadamardFin fun k ↦ U k (i k) := by rfl

/-- Outer product of row `i` of `krpFin U` equals `hadamardFin` of the factor outer products. -/
theorem vecMulVec_krpFin_row {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (i : ∀ k : Fin N, Fin (I k)) :
    Matrix.vecMulVec (krpFin U i) (krpFin U i) =
      hadamardFin fun k ↦ Matrix.vecMulVec (U k (i k)) (U k (i k)) :=
  vecMulVec_vecHadamardFin_eq_hadamardFin (fun k ↦ U k (i k)) (fun k ↦ U k (i k))

/-- **Khatri-Rao Gram identity**: `(krpFin U)ᵀ * krpFin U = hadamardFin fun k ↦ (U k)ᵀ * U k`. -/
theorem transpose_krpFin_mul_self {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) :
    (krpFin U)ᵀ * krpFin U = hadamardFin fun k ↦ (U k)ᵀ * U k := by
  rw [krpFin_eq_piKhatriRao, Matrix.transpose_piKhatriRao_mul_piKhatriRao]
  exact (hadamardFin_def _).symm

end MatrixProductsAndKRP

/-! ### 3. Statistical leverage scores, row sampling, and least-squares guarantees -/

section LeverageSampling

open scoped Matrix.Norms.Frobenius

/-- Statistical leverage score `ℓ_i(A) = A[i, :] (Aᵀ A)⁺ A[i, :]ᵀ` of row `i : m` of `A`. -/
noncomputable def rowLeverageScore {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) : ℝ :=
  (A i) ⬝ᵥ ((Aᵀ * A).pinv *ᵥ A i)

/-- Definitional expansion of `rowLeverageScore`. -/
theorem rowLeverageScore_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i : m) :
    rowLeverageScore A i = (A i) ⬝ᵥ ((Aᵀ * A).pinv *ᵥ A i) := by rfl

/-- Evaluation formula for `rowLeverageScore`. -/
@[simp, grind =]
theorem rowLeverageScore_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i : m) :
    rowLeverageScore A i = (A i) ⬝ᵥ ((Aᵀ * A).pinv *ᵥ A i) := by rfl

/-- Equivalence between `rowLeverageScore A i` and `A.mpLeverageScore i`. -/
theorem rowLeverageScore_eq_mpLeverageScore {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) : rowLeverageScore A i = A.mpLeverageScore i := by
  rw [A.mpLeverageScore_eq_of_real i, rowLeverageScore_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity `0 ≤ rowLeverageScore A i`. -/
theorem rowLeverageScore_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i : m) :
    0 ≤ rowLeverageScore A i := by
  rw [rowLeverageScore_eq_mpLeverageScore]; exact A.mpLeverageScore_nonneg i

/-- Upper bound `rowLeverageScore A i ≤ 1`. -/
theorem rowLeverageScore_le_one {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i : m) :
    rowLeverageScore A i ≤ 1 := by
  rw [rowLeverageScore_eq_mpLeverageScore]; exact A.mpLeverageScore_le_one i

/-- Sum of all row leverage scores of `A` equals `A.rank`. -/
theorem sum_rowLeverageScore_eq_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ∑ i : m, rowLeverageScore A i = (A.rank : ℝ) := by
  simp_rw [rowLeverageScore_eq_mpLeverageScore]; exact A.sum_mpLeverageScore_eq_rank

private lemma toEuclideanLin_mul_apply_loc {p q s : Type*} [Fintype q] [Fintype s]
    [DecidableEq q] [DecidableEq s] (A : Matrix p q ℝ) (B : Matrix q s ℝ)
    (x : EuclideanSpace ℝ s) : (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

/-- **Orthonormal-column basis formula**: if `Qᵀ * Q = 1` and `range Q = range A`, then
`rowLeverageScore A i = ∑ j : r, Q i j ^ 2`. -/
theorem rowLeverageScore_eq_sum_sq_of_orthonormal_range {m n r : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {Q : Matrix m r ℝ} (hQ : Qᵀ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin) (i : m) :
    rowLeverageScore A i = ∑ j : r, Q i j ^ 2 := by
  rw [rowLeverageScore_eq_mpLeverageScore]
  have hQconj : Qᴴ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  simpa only [Real.norm_eq_abs, sq_abs] using A.mpLeverageScore_eq_leverageScore hQconj hrange i

/-- **Reduced QR characterization of leverage scores**: if `A = Q * R` with `Qᵀ * Q = 1` and
`Function.Surjective R.toEuclideanLin`, then `rowLeverageScore A i = ∑ j : r, Q i j ^ 2`. -/
theorem rowLeverageScore_eq_sum_sq_of_qr {m n r : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {Q : Matrix m r ℝ} {R : Matrix r n ℝ}
    (hA : A = Q * R) (hQ : Qᵀ * Q = 1) (hR : Function.Surjective R.toEuclideanLin) (i : m) :
    rowLeverageScore A i = ∑ j : r, Q i j ^ 2 := by
  have hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
    rw [hA]; ext y; simp only [LinearMap.mem_range, toEuclideanLin_mul_apply_loc]
    exact ⟨fun ⟨z, hz⟩ ↦ let ⟨x, hx⟩ := hR z; ⟨x, hx.symm ▸ hz⟩,
      fun ⟨x, hx⟩ ↦ ⟨R.toEuclideanLin x, hx⟩⟩
  exact rowLeverageScore_eq_sum_sq_of_orthonormal_range hQ hrange i

/-- Existence of an orthonormal column basis `Q : Matrix m (Fin A.rank) ℝ` for `range A` whose
squared row norms equal `rowLeverageScore A i`. -/
theorem exists_orthonormal_cols_rowLeverageScore {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    ∃ Q : Matrix m (Fin A.rank) ℝ,
      Qᵀ * Q = 1 ∧
      LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin ∧
      ∀ i : m, rowLeverageScore A i = ∑ j : Fin A.rank, Q i j ^ 2 := by
  obtain ⟨Q, hQ, hrange⟩ := A.exists_orthonormal_range_eq
  have hQT : Qᵀ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  exact ⟨Q, hQT, hrange, fun i ↦ rowLeverageScore_eq_sum_sq_of_orthonormal_range hQT hrange i⟩

private lemma rank_pos_of_ne_zero {m n : Type*} [Fintype n] {A : Matrix m n ℝ} (hA : A ≠ 0) :
    0 < A.rank := by
  classical
  rw [Nat.pos_iff_ne_zero, ne_eq, A.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
  exact hA

/-- Leverage-score row-sampling PMF `q_i = ℓ_i(A) / rank(A)` on the rows of nonzero `A`. -/
noncomputable def rowLeveragePMF {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) : PMF m :=
  PMF.ofFintype (fun i : m ↦ ENNReal.ofReal (rowLeverageScore A i / (A.rank : ℝ))) (by
    have hrank_ne : (A.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (rank_pos_of_ne_zero hA).ne'
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      div_nonneg (rowLeverageScore_nonneg A i) (Nat.cast_nonneg _)), ← Finset.sum_div,
      sum_rowLeverageScore_eq_rank, div_self hrank_ne, ENNReal.ofReal_one])

/-- Probability mass assigned to row `i` by `rowLeveragePMF hA`. -/
@[simp, grind =]
theorem rowLeveragePMF_apply {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) (i : m) :
    rowLeveragePMF hA i = ENNReal.ofReal (rowLeverageScore A i / (A.rank : ℝ)) := by
  simp [rowLeveragePMF]

/-- Real-valued sampling probability `(rowLeveragePMF hA i).toReal = ℓ_i(A) / rank(A)`. -/
theorem rowLeveragePMF_toReal {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) (i : m) :
    (rowLeveragePMF hA i).toReal = rowLeverageScore A i / (A.rank : ℝ) := by
  rw [rowLeveragePMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (rowLeverageScore_nonneg A i) (Nat.cast_nonneg _))]

/-- Agreement of `rowLeveragePMF hA` with `A.mpLeverageScorePMF hA`. -/
theorem rowLeveragePMF_eq_mpLeverageScorePMF {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) : rowLeveragePMF hA = A.mpLeverageScorePMF hA := by
  ext i
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (rowLeveragePMF hA) i),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (A.mpLeverageScorePMF hA) i),
    rowLeveragePMF_toReal, A.mpLeverageScorePMF_toReal, rowLeverageScore_eq_mpLeverageScore]

/-- Row-sampling sketching matrix `S : Matrix (Fin J) m ℝ` with `S[j, i] = 1 / √(J * q i)`
if `x j = i` and `0` otherwise. -/
noncomputable def leverageSamplingMatrix {m : Type*} [DecidableEq m] {J : ℕ}
    (q : m → ℝ) (x : Fin J → m) : Matrix (Fin J) m ℝ :=
  Matrix.of fun j i ↦ if x j = i then 1 / Real.sqrt ((J : ℝ) * q i) else 0

/-- Definitional expansion of `leverageSamplingMatrix`. -/
theorem leverageSamplingMatrix_def {m : Type*} [DecidableEq m] {J : ℕ} (q : m → ℝ) (x : Fin J → m) :
    leverageSamplingMatrix q x =
      Matrix.of fun j i ↦ if x j = i then 1 / Real.sqrt ((J : ℝ) * q i) else 0 := by rfl

/-- Entrywise evaluation of `leverageSamplingMatrix`. -/
@[simp, grind =]
theorem leverageSamplingMatrix_apply {m : Type*} [DecidableEq m] {J : ℕ}
    (q : m → ℝ) (x : Fin J → m) (j : Fin J) (i : m) :
    leverageSamplingMatrix q x j i =
      if x j = i then 1 / Real.sqrt ((J : ℝ) * q i) else 0 := by rfl

/-- Left multiplication by `leverageSamplingMatrix q x` rescales row `x j` by `1 / √(J * q _)`. -/
theorem leverageSamplingMatrix_mul_apply {m n : Type*} [Fintype m] [DecidableEq m] {J : ℕ}
    (q : m → ℝ) (x : Fin J → m) (A : Matrix m n ℝ) (j : Fin J) (r : n) :
    (leverageSamplingMatrix q x * A) j r = (1 / Real.sqrt ((J : ℝ) * q (x j))) * A (x j) r := by
  simp [Matrix.mul_apply, leverageSamplingMatrix_apply]

/-- Equality between `leverageSamplingMatrix q x` and `Matrix.leverageRowSketch q x`. -/
theorem leverageSamplingMatrix_eq_leverageRowSketch {m : Type*} [DecidableEq m] {J : ℕ}
    (q : m → ℝ) (x : Fin J → m) :
    leverageSamplingMatrix q x = Matrix.leverageRowSketch (𝕜 := ℝ) q x := by
  ext j i
  rw [leverageSamplingMatrix_apply, Matrix.leverageRowSketch_apply]
  by_cases h : x j = i <;> simp [h, Ne.symm]

/-- **Leverage-score sketched Frobenius least-squares guarantee**: for nonzero `A : Matrix m n ℝ`,
`B : Matrix m k ℝ`, and `ε, δ ∈ (0, 1)`, if
`36 * (Fintype.card n : ℝ) * max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ)) ≤ J`, then
with probability at least `1 - δ` under `J` i.i.d. draws from `rowLeveragePMF hA`, any minimizer
`X_hat` of `‖S * A * X - S * B‖_F` satisfies `‖A * X_hat - B‖_F ≤ (1 + ε) * ‖A * X - B‖_F`. -/
theorem leverage_score_least_squares_guarantee {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    [MeasurableSpace m] [DiscreteMeasurableSpace m]
    {A : Matrix m n ℝ} (hA : A ≠ 0) (B : Matrix m k ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 36 * (Fintype.card n : ℝ) *
      max (Real.log ((Fintype.card n : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let q : m → ℝ := fun i ↦ (rowLeveragePMF hA i).toReal
    1 - δ ≤ (Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure).real
      {x : Fin J → m | ∀ X_hat : Matrix n k ℝ,
        (leverageSamplingMatrix q x * A).IsMatrixLeastSquaresSol
          (leverageSamplingMatrix q x * B) X_hat →
        ∀ X : Matrix n k ℝ, ‖A * X_hat - B‖ ≤ (1 + ε) * ‖A * X - B‖} := by
  intro q
  have hmain := Matrix.probReal_leverageScore_leastSquares hA B hε0 hε1 hδ0 hδ1 hJ
  have hmeas : (Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure) =
      A.mpLeverageScoreProductMeasure hA J := by
    rw [A.mpLeverageScoreProductMeasure_def hA J, rowLeveragePMF_eq_mpLeverageScorePMF hA]
  have hq : q = fun i ↦ (A.mpLeverageScorePMF hA i).toReal := by
    ext i; simp [q, rowLeveragePMF_eq_mpLeverageScorePMF hA]
  rw [hmeas]
  simpa only [hq, leverageSamplingMatrix_eq_leverageRowSketch] using hmain

end LeverageSampling

/-! ### 4. Non-degenerate concrete witnesses -/

section ConcreteWitnesses

/-- Non-degenerate concrete witness for `genInner_posSemidef_nonneg` on `Y = Bᵀ * B` with
`B = Matrix.of ![![2, 1], ![1, 1]]`, `h = ![3, -1]`, and `u = ![2, 5]`. -/
theorem genInner_posSemidef_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Bᵀ * B
    let h : Fin 2 → ℝ := ![3, -1]
    let u : Fin 2 → ℝ := ![2, 5]
    Y.PosSemidef ∧
      genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec u u) Y = 50 ∧
      0 ≤ genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec u u) Y := by
  intro B Y h u
  have hY : Y.PosSemidef := by
    simpa only [Y, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  have hval : genInner (Matrix.vecMulVec h h) (Matrix.vecMulVec u u) Y = 50 := by
    simp only [genInner_apply, Y, B, h, u, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  exact ⟨hY, hval, genInner_posSemidef_nonneg h u hY⟩

private lemma forall_pi_fin_two (P : (∀ _k : Fin 2, Fin 2) → Prop)
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1]) :
    ∀ i : ∀ _k : Fin 2, Fin 2, P i := by
  intro i
  have huniv : (Finset.univ : Finset (∀ _k : Fin 2, Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  have hmem : i ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset _) :=
    huniv ▸ Finset.mem_univ i
  rcases Finset.mem_insert.mp hmem with rfl | hmem
  · exact h00
  · rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact h01
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact h10
      · rw [Finset.mem_singleton.mp hmem]; exact h11

private lemma sum_pi_fin_two (f : (∀ _k : Fin 2, Fin 2) → ℝ) :
    (∑ i : ∀ _k : Fin 2, Fin 2, f i) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  have huniv : (Finset.univ : Finset (∀ _k : Fin 2, Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [huniv]; simp [add_assoc]

private lemma witnessQ_spec
    (Q : Matrix (∀ _k : Fin 2, Fin 2) (Fin 2) ℝ)
    (hQ : Q = Matrix.of fun i j ↦
      if i 0 = 0 then (if i 1 = 0 then if j = 0 then 4 / 5 else 1 / 5
        else if j = 0 then -2 / 5 else 2 / 5)
      else (if i 1 = 0 then if j = 0 then -2 / 5 else 2 / 5
        else if j = 0 then 1 / 5 else 4 / 5)) :
    Q ![0, 0] = ![4 / 5, 1 / 5] ∧ Q ![0, 1] = ![-2 / 5, 2 / 5] ∧
      Q ![1, 0] = ![-2 / 5, 2 / 5] ∧ Q ![1, 1] = ![1 / 5, 4 / 5] ∧
      Qᵀ * Q = 1 ∧
      krpFin (![Matrix.of ![![1, 2], ![2, -1]], Matrix.of ![![1, 4], ![2, -2]]] :
          ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℝ) =
        Q * Matrix.diagonal (![10, 5] : Fin 2 → ℝ) *
          (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  have h00 : Q ![0, 0] = ![4 / 5, 1 / 5] := by rw [hQ]; ext j; fin_cases j <;> simp
  have h01 : Q ![0, 1] = ![-2 / 5, 2 / 5] := by rw [hQ]; ext j; fin_cases j <;> simp
  have h10 : Q ![1, 0] = ![-2 / 5, 2 / 5] := by rw [hQ]; ext j; fin_cases j <;> simp
  have h11 : Q ![1, 1] = ![1 / 5, 4 / 5] := by rw [hQ]; ext j; fin_cases j <;> simp
  refine ⟨h00, h01, h10, h11, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, sum_pi_fin_two]
    simp only [Matrix.transpose_apply, h00, h01, h10, h11]
    fin_cases a <;> fin_cases b <;> norm_num
  · ext i j; revert i
    refine forall_pi_fin_two _ ?_ ?_ ?_ ?_ <;>
      (fin_cases j <;>
        simp [krpFin_apply, h00, h01, h10, h11, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.prod_univ_two] <;> norm_num)

private lemma witness_surj_loc :
    Function.Surjective
      (Matrix.diagonal (![10, 5] : Fin 2 → ℝ) *
        (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toEuclideanLin := by
  intro y
  refine ⟨WithLp.toLp 2 ![y.ofLp 1 / 5, y.ofLp 0 / 10], WithLp.ofLp_injective 2 ?_⟩
  ext a
  fin_cases a <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- Non-degenerate rank-2 Khatri-Rao product witness on two `2 × 2` integer factor matrices
`U₀ = Matrix.of ![![1, 2], ![2, -1]]` and `U₁ = Matrix.of ![![1, 4], ![2, -2]]`, verifying
the Khatri-Rao Gram identity, `rank = 2`, distinct non-uniform row leverage scores (`17/25` and
`8/25`), and the trace-rank identity `∑ i, rowLeverageScore (krpFin U) i = 2`. -/
theorem krpFin_rank_two_witness :
    let U : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 2], ![2, -1]], Matrix.of ![![1, 4], ![2, -2]]]
    let A := krpFin U
    (Aᵀ * A = hadamardFin fun k ↦ (U k)ᵀ * U k) ∧
      (Aᵀ * A = Matrix.diagonal ![25, 100]) ∧
      A.rank = 2 ∧
      rowLeverageScore A ![0, 0] = 17 / 25 ∧
      rowLeverageScore A ![0, 1] = 8 / 25 ∧
      rowLeverageScore A ![1, 0] = 8 / 25 ∧
      rowLeverageScore A ![1, 1] = 17 / 25 ∧
      ∑ i : ∀ _k : Fin 2, Fin 2, rowLeverageScore A i = 2 := by
  intro U A
  have hgram : Aᵀ * A = hadamardFin fun k ↦ (U k)ᵀ * U k := transpose_krpFin_mul_self U
  have hdiag : Aᵀ * A = Matrix.diagonal ![25, 100] := by
    rw [hgram]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hadamardFin_apply, U, Matrix.mul_apply, Fin.sum_univ_two, Fin.prod_univ_two] <;>
      norm_num
  let Q : Matrix (∀ _k : Fin 2, Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i 0 = 0 then (if i 1 = 0 then if j = 0 then 4 / 5 else 1 / 5
        else if j = 0 then -2 / 5 else 2 / 5)
      else (if i 1 = 0 then if j = 0 then -2 / 5 else 2 / 5
        else if j = 0 then 1 / 5 else 4 / 5)
  obtain ⟨hQ00, hQ01, hQ10, hQ11, hQorth, hsvd0⟩ := witnessQ_spec Q rfl
  let Rmat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (![10, 5] : Fin 2 → ℝ) *
      (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
  have hsvd : A = Q * Rmat := by
    change A = Q * (Matrix.diagonal (![10, 5] : Fin 2 → ℝ) *
      (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
    rw [← Matrix.mul_assoc]; exact hsvd0
  have hrank : A.rank = 2 := by
    have hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
      rw [hsvd]; ext y; simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨z, rfl⟩; obtain ⟨x, rfl⟩ := witness_surj_loc z
        exact ⟨x, toEuclideanLin_mul_apply_loc Q Rmat x⟩
      · rintro ⟨x, rfl⟩; exact ⟨Rmat.toEuclideanLin x, (toEuclideanLin_mul_apply_loc Q Rmat x).symm⟩
    have hQconj : Qᴴ * Q = 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQorth
    rw [A.rank_eq_finrank_range_toEuclideanLin, ← hrange,
      ← Q.rank_eq_finrank_range_toEuclideanLin,
      (Matrix.isUnitaryCols_iff.mpr hQconj).rank_eq_card, Fintype.card_fin]
  have hlev (i : ∀ _k : Fin 2, Fin 2) : rowLeverageScore A i = Q i 0 ^ 2 + Q i 1 ^ 2 := by
    rw [rowLeverageScore_eq_sum_sq_of_qr hsvd hQorth witness_surj_loc i, Fin.sum_univ_two]
  refine ⟨hgram, hdiag, hrank, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlev, hQ00]; norm_num
  · rw [hlev, hQ01]; norm_num
  · rw [hlev, hQ10]; norm_num
  · rw [hlev, hQ11]; norm_num
  · rw [sum_rowLeverageScore_eq_rank, hrank]; norm_num

section LeastSquaresWitness

open scoped Matrix.Norms.Frobenius

/-- Non-vacuity instantiation of `leverage_score_least_squares_guarantee` on the rank-2
Khatri-Rao product `A = krpFin U` with `ε = 1 / 2`, `δ = 1 / 2`, and `J = 288`. -/
theorem leverage_score_least_squares_witness :
    let U : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 2], ![2, -1]], Matrix.of ![![1, 4], ![2, -2]]]
    let A := krpFin U
    have hA : A ≠ 0 := fun h ↦ by
      have h0 : A ![0, 0] 0 = 0 := by simp [h]
      simp [A, krpFin_apply, U] at h0
    let B : Matrix (∀ _k : Fin 2, Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i 0 = 0 then 1 else 0
    let q : (∀ _k : Fin 2, Fin 2) → ℝ := fun i ↦ (rowLeveragePMF hA i).toReal
    1 - (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin 288 ↦ (rowLeveragePMF hA).toMeasure).real
      {x : Fin 288 → (∀ _k : Fin 2, Fin 2) |
        ∀ X_hat : Matrix (Fin 2) (Fin 1) ℝ,
          (leverageSamplingMatrix q x * A).IsMatrixLeastSquaresSol
            (leverageSamplingMatrix q x * B) X_hat →
          ∀ X : Matrix (Fin 2) (Fin 1) ℝ,
            ‖A * X_hat - B‖ ≤ (1 + 1 / 2 : ℝ) * ‖A * X - B‖} := by
  intro U A hA B q
  have hlog : Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 2)) ≤ 4 := by
    norm_num; exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hJ : 36 * (Fintype.card (Fin 2) : ℝ) *
      max (Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 2))) ((1 : ℝ) / ((1 / 2) * (1 / 2))) ≤
      ((288 : ℕ) : ℝ) := by
    have hmax : max (Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 2)))
        ((1 : ℝ) / ((1 / 2) * (1 / 2))) = 4 := by
      rw [max_eq_right]
      · norm_num
      · exact hlog.trans (by norm_num)
    rw [hmax]; norm_num
  exact leverage_score_least_squares_guarantee hA B (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hJ

end LeastSquaresWitness

end ConcreteWitnesses

end Papers.arxiv_2301_12584
