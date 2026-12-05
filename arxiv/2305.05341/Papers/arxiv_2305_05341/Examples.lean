module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bharat Kumar, Deepmala, and A. K. Das, "More on Projected Type Iteration Method and Linear
Complementarity Problem", arXiv:2305.05341 (arXiv:2305.05341v1),
https://arxiv.org/abs/2305.05341. Original paper copyright (c) 2023 Bharat Kumar, Deepmala,
and A. K. Das, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2305_05341.Convergence

import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5 Numerical Examples: Matrix Properties and Unique Solvability

This module formalizes the mathematical structure of Section 5 (Examples 5.1 and 5.2, lines
266–362) of Bharat Kumar, Deepmala, and A. K. Das, *More on Projected Type Iteration Method and
Linear Complementarity Problem* (`arXiv:2305.05341v1`):

1. **Test data and unique LCP construction**: `exampleLambdaStar`, `exampleInitialVec`, and
   `exampleSigma A lamStar = -(A *ᵥ lamStar)`, together with `isLCPSolution_exampleSigma` and
   uniqueness `unique_isLCPSolution_exampleSigma_of_isPMatrix` for every `P`-matrix `A`.
2. **Universal NPGS H-compatibility and relaxation invertibility**:
   `isHCompatibleSplitting_npgs_of_diag_nonneg`,
   `isHCompatibleSplitting_npgs_shifted_of_diag_nonneg`,
   `isUnit_npsor_shifted_of_diag_nonneg`, and `isUnit_npgs_shifted_of_diag_nonneg`, together with
   fixed-point characterizations for `npgsStep` and `npsorStep`.
3. **Block-tridiagonal 5-point matrices for Examples 5.1 and 5.2 (all `m : ℕ` and `0 ≤ δ₁`)**:
   `gridFivePointMatrix`, `example51Grid`, `example52Grid`, `example51MatrixFin`, and
   `example52MatrixFin`. By a unified Taussky reachability and homotopy proof on principal
   submatrices, both families are proved to be Z-matrices, nonsingular M-matrices, `H₊`-matrices,
   and `P`-matrices for all `m : ℕ` and `0 ≤ δ₁` (and symmetric positive definite for Example 5.1),
   yielding unique LCP solvability, well-defined NPGS and NPSOR iterations (`δ₁ = 4`, `α₁ = 1.7`),
   full `m = 1` contraction convergence (`example51_mOne_convergence`,
   `example52_mOne_convergence`) via `convergence_of_isPMatrix`, and a formal refutation of
   `perronRoot < 1` at `m = 2` (`example51_mTwo_not_perronRoot_lt_one`).

Note: The empirical MATLAB iteration counts, CPU timings, and floating-point residuals in Tables 1
and 2 (`n ∈ {100, ..., 10000}`, `n ∈ {100, ..., 3600}`) are numerical benchmarks rather than formal
theorems and are not reproduced as benchmark claims; indeed, for `m ≥ 2` and `δ₁ = 4`, the
sufficient condition `perronRoot (iterationGainMatrix ...) < 1` of Section 4 does not hold even
though the iteration converges empirically. Also, the illustrative middle row of `P₁` in line 280
prints `I₁` rather than `-I₁`; `example51Grid` formalizes the standard symmetric 5-point block
tridiagonal matrix `tridiag(-I₁, L₁, -I₁) + δ₁ I`.

## Main declarations

* `Papers.arxiv_2305_05341.exampleLambdaStar`,
  `Papers.arxiv_2305_05341.exampleInitialVec`,
  `Papers.arxiv_2305_05341.exampleSigma`,
  `Papers.arxiv_2305_05341.isLCPSolution_exampleSigma`,
  `Papers.arxiv_2305_05341.unique_isLCPSolution_exampleSigma_of_isPMatrix`.
* `Papers.arxiv_2305_05341.isHCompatibleSplitting_npgs_of_diag_nonneg`,
  `Papers.arxiv_2305_05341.isHCompatibleSplitting_npgs_shifted_of_diag_nonneg`,
  `Papers.arxiv_2305_05341.isUnit_npsor_shifted_of_diag_nonneg`,
  `Papers.arxiv_2305_05341.isUnit_npgs_shifted_of_diag_nonneg`.
* `Papers.arxiv_2305_05341.gridFivePointMatrix`,
  `Papers.arxiv_2305_05341.example51Grid`,
  `Papers.arxiv_2305_05341.example52Grid`,
  `Papers.arxiv_2305_05341.example51MatrixFin`,
  `Papers.arxiv_2305_05341.example52MatrixFin`.
* `Papers.arxiv_2305_05341.example51MatrixFin_isHPlusMatrix`,
  `Papers.arxiv_2305_05341.example51MatrixFin_posDef`,
  `Papers.arxiv_2305_05341.example52MatrixFin_isHPlusMatrix`,
  `Papers.arxiv_2305_05341.example51_unique_lcp_and_steps`,
  `Papers.arxiv_2305_05341.example52_unique_lcp_and_steps`,
  `Papers.arxiv_2305_05341.example51_mOne_convergence`,
  `Papers.arxiv_2305_05341.example52_mOne_convergence`,
  `Papers.arxiv_2305_05341.example51_mTwo_not_perronRoot_lt_one`.

## Source correspondence

Corresponds to Section 5 (lines 266–362, Example 5.2) of
`main.tex` (`arXiv:2305.05341v1`):
* Lines 267–268 (`ζ^{(0)}`, `λ*`, `σ = -A λ*`): `exampleInitialVec`, `exampleLambdaStar`,
  `exampleSigma`, `isLCPSolution_exampleSigma`, `unique_isLCPSolution_exampleSigma_of_isPMatrix`.
* Lines 272–292 (`\label{ex1}`, Example 5.1): `example51Grid`, `example51MatrixFin`,
  `example51MatrixFin_isSymm`, `example51MatrixFin_posDef`,
  `example51MatrixFin_isHPlusMatrix`, `example51_unique_lcp_and_steps`,
  `example51_mOne_convergence`, `example51_mTwo_not_perronRoot_lt_one`.
* Lines 318–336 (Example 5.2): `example52Grid`, `example52MatrixFin`,
  `example52MatrixFin_isHPlusMatrix`, `example52_unique_lcp_and_steps`,
  `example52_mOne_convergence`.

## Formalization Notes

None (the missing `-` sign in the schematic `I₁` block on line 280 and the Table 1 `IT = 254`
printout for `n = 2500` are minor display/typographical slips in the numerical tables).
-/

public section

namespace Papers.arxiv_2305_05341

open Filter Matrix Complementarity
open scoped Topology

/-! ### 1. Section 5 test vectors and LCP setup -/

section TestVectors

/-- Exact alternating LCP target vector `(1, 2, 1, 2, ...)^T ∈ ℝ^n`. -/
def exampleLambdaStar (n : ℕ) : Fin n → ℝ :=
  fun k ↦ if k.val % 2 = 0 then 1 else 2

/-- Definitional expansion of `exampleLambdaStar`. -/
theorem exampleLambdaStar_def (n : ℕ) :
    exampleLambdaStar n = fun k : Fin n ↦ if k.val % 2 = 0 then 1 else 2 := by
  rfl

/-- Coordinatewise positivity of `exampleLambdaStar n`. -/
theorem exampleLambdaStar_pos (n : ℕ) (k : Fin n) : 0 < exampleLambdaStar n k := by
  rw [exampleLambdaStar_def]
  dsimp only
  split_ifs <;> norm_num

/-- Coordinatewise nonnegativity of `exampleLambdaStar n`. -/
theorem exampleLambdaStar_nonneg (n : ℕ) (k : Fin n) : 0 ≤ exampleLambdaStar n k :=
  (exampleLambdaStar_pos n k).le

/-- Alternating nonnegative initial iterate `(1, 0, 1, 0, ...)^T ∈ ℝ^n`. -/
def exampleInitialVec (n : ℕ) : Fin n → ℝ :=
  fun k ↦ if k.val % 2 = 0 then 1 else 0

/-- Definitional expansion of `exampleInitialVec`. -/
theorem exampleInitialVec_def (n : ℕ) :
    exampleInitialVec n = fun k : Fin n ↦ if k.val % 2 = 0 then 1 else 0 := by
  rfl

/-- Coordinatewise nonnegativity of `exampleInitialVec n`. -/
theorem exampleInitialVec_nonneg (n : ℕ) (k : Fin n) : 0 ≤ exampleInitialVec n k := by
  rw [exampleInitialVec_def]
  dsimp only
  split_ifs <;> norm_num

/-- Since `exampleInitialVec n ≥ 0`, its positive part equals itself. -/
@[simp, grind =]
theorem posPart_exampleInitialVec (n : ℕ) :
    posPart (exampleInitialVec n) = exampleInitialVec n :=
  posPart_eq_self_of_nonneg (exampleInitialVec_nonneg n)

/-- Right-hand side `σ := -(A *ᵥ lamStar)` planted so that `lamStar` solves `LCP(σ, A)`. -/
def exampleSigma {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (lamStar : ι → ℝ) : ι → ℝ :=
  -(A *ᵥ lamStar)

/-- Definitional expansion of `exampleSigma`. -/
theorem exampleSigma_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (lamStar : ι → ℝ) :
    exampleSigma A lamStar = -(A *ᵥ lamStar) := by
  rfl

/-- Any nonnegative vector `lamStar` solves `LCP(-(A *ᵥ lamStar), A)`. -/
theorem isLCPSolution_exampleSigma_of_nonneg {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {lamStar : ι → ℝ} (hnn : ∀ i, 0 ≤ lamStar i) :
    IsLCPSolution A (exampleSigma A lamStar) lamStar := by
  rw [isLCPSolution_iff]
  refine ⟨hnn, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [exampleSigma_def]
  · simp [exampleSigma_def]

/-- `exampleLambdaStar n` solves `LCP(-(A *ᵥ exampleLambdaStar n), A)` for every `A`. -/
theorem isLCPSolution_exampleSigma {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLCPSolution A (exampleSigma A (exampleLambdaStar n)) (exampleLambdaStar n) :=
  isLCPSolution_exampleSigma_of_nonneg A (exampleLambdaStar_nonneg n)

/-- Whenever `A` is a `P`-matrix, `exampleLambdaStar n` is the unique solution of
`LCP(-(A *ᵥ exampleLambdaStar n), A)`. -/
theorem unique_isLCPSolution_exampleSigma_of_isPMatrix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hP : A.IsPMatrix) :
    IsLCPSolution A (exampleSigma A (exampleLambdaStar n)) (exampleLambdaStar n) ∧
      ∀ lam : Fin n → ℝ,
        IsLCPSolution A (exampleSigma A (exampleLambdaStar n)) lam → lam = exampleLambdaStar n :=
  ⟨isLCPSolution_exampleSigma A,
    fun _ hlam ↦ eq_of_isLCPSolution_of_isPMatrix hP hlam (isLCPSolution_exampleSigma A)⟩

end TestVectors

/-! ### 2. Universal NPGS H-compatibility and relaxation shift invertibility -/

section HCompatible

variable {ι : Type*} [LinearOrder ι]

/-- Whenever `∀ i, 0 ≤ A i i`, the NPGS splitting `(npgsM A, npgsN A)` is H-compatible with `A`.
-/
theorem isHCompatibleSplitting_npgs_of_diag_nonneg {A : Matrix ι ι ℝ}
    (hdiag : ∀ i, 0 ≤ A i i) : A.IsHCompatibleSplitting (npgsM A) (npgsN A) := by
  refine ⟨?_, ?_⟩
  · have hdec := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
    ext i j
    have hij := congr_fun₂ hdec i j
    simp only [npgsM_def, npgsN_def, Matrix.sub_apply] at hij ⊢
    linarith
  · ext i j
    rw [Matrix.sub_apply, npgsM_def, npgsN_def, entrywiseAbs_apply, Real.norm_eq_abs]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [comparisonMatrix_apply_ne _ hij.ne, comparisonMatrix_apply_ne _ hij.ne]
      simp [Real.norm_eq_abs, hij, hij.ne, not_lt_of_gt hij]
    · rw [comparisonMatrix_apply_self, comparisonMatrix_apply_self]
      simp [Real.norm_eq_abs, abs_of_nonneg (hdiag i)]
    · rw [comparisonMatrix_apply_ne _ hji.ne', comparisonMatrix_apply_ne _ hji.ne']
      simp [Real.norm_eq_abs, hji, hji.ne', not_lt_of_gt hji]

/-- Whenever `∀ i, 0 ≤ A i i`, the shifted NPGS splitting
`(npgsM A + I + D_A, npgsN A + I + D_A)` is also H-compatible with `A`. -/
theorem isHCompatibleSplitting_npgs_shifted_of_diag_nonneg {A : Matrix ι ι ℝ}
    (hdiag : ∀ i, 0 ≤ A i i) :
    A.IsHCompatibleSplitting (npgsM A + 1 + A.diagPart) (npgsN A + 1 + A.diagPart) := by
  refine ⟨?_, ?_⟩
  · have hdec := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
    ext i j
    have hij := congr_fun₂ hdec i j
    simp only [npgsM_def, npgsN_def, Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  · ext i j
    rw [Matrix.sub_apply, npgsM_def, npgsN_def, entrywiseAbs_apply, Real.norm_eq_abs]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [comparisonMatrix_apply_ne _ hij.ne, comparisonMatrix_apply_ne _ hij.ne]
      simp [Real.norm_eq_abs, hij, hij.ne, not_lt_of_gt hij]
    · rw [comparisonMatrix_apply_self, comparisonMatrix_apply_self, Real.norm_eq_abs,
        Real.norm_eq_abs]
      simp only [Matrix.add_apply, Matrix.sub_apply, diagPart_apply_eq, strictLowerNegPart_apply,
        strictUpperNegPart_apply, lt_self_iff_false, ↓reduceIte, sub_zero, zero_add,
        Matrix.one_apply_eq]
      rw [abs_of_nonneg (hdiag i), abs_of_nonneg (by linarith [hdiag i]),
        abs_of_nonneg (by linarith [hdiag i])]
      ring
    · rw [comparisonMatrix_apply_ne _ hji.ne', comparisonMatrix_apply_ne _ hji.ne']
      simp [Real.norm_eq_abs, hji, hji.ne', not_lt_of_gt hji]

end HCompatible

section SplittingAndUnits

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- For `∀ i, 0 ≤ A i i` and `0 < α₁`, the shifted NPSOR matrix `npsorM A α₁ + 2I + D_A` is
lower triangular with positive diagonal and hence invertible (`IsUnit`). -/
theorem isUnit_npsor_shifted_of_diag_nonneg {A : Matrix ι ι ℝ}
    (hdiag : ∀ i, 0 ≤ A i i) {α₁ : ℝ} (hα : 0 < α₁) :
    IsUnit (npsorM A α₁ + (2 : ℝ) • 1 + A.diagPart) := by
  let Q : Matrix ι ι ℝ := npsorM A α₁ + (2 : ℝ) • 1 + A.diagPart
  have hlow : Q.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    simp [Q, npsorM_def, sorM_def, hij.ne, not_lt_of_gt hij]
  have hdiagQ : ∀ i, 0 < Q i i := fun i ↦ by
    have hinv : 0 < α₁⁻¹ := inv_pos.mpr hα
    have hmul : 0 ≤ α₁⁻¹ * A i i := mul_nonneg hinv.le (hdiag i)
    simp only [Q, npsorM_def, sorM_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      diagPart_apply_eq, strictLowerNegPart_apply, lt_self_iff_false, ↓reduceIte, sub_zero,
      Matrix.one_apply_eq, smul_eq_mul]
    linarith [hdiag i]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular Q hlow]
  exact isUnit_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiagQ i).ne')

/-- For `∀ i, 0 ≤ A i i`, the shifted NPGS matrix `npgsM A + 2I + D_A` is invertible (`IsUnit`).
-/
theorem isUnit_npgs_shifted_of_diag_nonneg {A : Matrix ι ι ℝ} (hdiag : ∀ i, 0 ≤ A i i) :
    IsUnit (npgsM A + (2 : ℝ) • 1 + A.diagPart) := by
  have h := isUnit_npsor_shifted_of_diag_nonneg hdiag one_pos
  simpa [npsorM_def, npgsM_def] using h

end SplittingAndUnits

/-! ### 3. Block-tridiagonal 5-point grid matrices for Examples 5.1 and 5.2 -/

section GridMatrices

/-- General 5-point block-tridiagonal grid matrix on `Fin m × Fin m` with diagonal `4 + δ₁`,
horizontal stencil `-1`, subdiagonal block `-aSub`, and superdiagonal block `-aSup`. -/
noncomputable def gridFivePointMatrix (m : ℕ) (δ₁ aSub aSup : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q ↦
    if p = q then 4 + δ₁
    else if p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) then -1
    else if p.2 = q.2 ∧ q.1.val + 1 = p.1.val then -aSub
    else if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then -aSup
    else 0

/-- Definitional expansion of `gridFivePointMatrix`. -/
theorem gridFivePointMatrix_def (m : ℕ) (δ₁ aSub aSup : ℝ) :
    gridFivePointMatrix m δ₁ aSub aSup =
      Matrix.of fun p q ↦
        if p = q then 4 + δ₁
        else if p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) then -1
        else if p.2 = q.2 ∧ q.1.val + 1 = p.1.val then -aSub
        else if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then -aSup
        else 0 := by
  rfl

/-- Diagonal entry of `gridFivePointMatrix`. -/
@[simp, grind =]
theorem gridFivePointMatrix_apply_eq (m : ℕ) (δ₁ aSub aSup : ℝ) (p : Fin m × Fin m) :
    gridFivePointMatrix m δ₁ aSub aSup p p = 4 + δ₁ := by
  simp [gridFivePointMatrix_def]

/-- Off-diagonal entry of `gridFivePointMatrix` when `p ≠ q`. -/
theorem gridFivePointMatrix_apply_ne (m : ℕ) (δ₁ aSub aSup : ℝ) {p q : Fin m × Fin m}
    (hpq : p ≠ q) :
    gridFivePointMatrix m δ₁ aSub aSup p q =
      if p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) then -1
      else if p.2 = q.2 ∧ q.1.val + 1 = p.1.val then -aSub
      else if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then -aSup
      else 0 := by
  simp [gridFivePointMatrix_def, hpq]

/-- Shifting `δ₁` in `gridFivePointMatrix` adds `c • 1`. -/
theorem gridFivePointMatrix_add_smul_one (m : ℕ) (δ₁ c aSub aSup : ℝ) :
    gridFivePointMatrix m δ₁ aSub aSup + c • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) =
      gridFivePointMatrix m (δ₁ + c) aSub aSup := by
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp [add_assoc]
  · simp [gridFivePointMatrix_apply_ne _ _ _ _ hpq, hpq]

/-- Whenever `0 ≤ aSub` and `0 ≤ aSup`, `gridFivePointMatrix` is a Z-matrix. -/
theorem gridFivePointMatrix_isZMatrix (m : ℕ) (δ₁ : ℝ) {aSub aSup : ℝ}
    (hSub : 0 ≤ aSub) (hSup : 0 ≤ aSup) :
    (gridFivePointMatrix m δ₁ aSub aSup).IsZMatrix := by
  rw [isZMatrix_iff]
  intro p q hpq
  rw [gridFivePointMatrix_apply_ne m δ₁ aSub aSup hpq]
  split_ifs <;> linarith

/-- When `aSub = aSup`, `gridFivePointMatrix` is symmetric. -/
theorem gridFivePointMatrix_isSymm (m : ℕ) (δ₁ a : ℝ) :
    (gridFivePointMatrix m δ₁ a a).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [gridFivePointMatrix_apply_ne m δ₁ a a (Ne.symm hpq),
      gridFivePointMatrix_apply_ne m δ₁ a a hpq]
    by_cases h1 : p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
    · have h1' : q.1 = p.1 ∧ (q.2.val + 1 = p.2.val ∨ p.2.val + 1 = q.2.val) :=
        ⟨h1.1.symm, h1.2.symm⟩
      rw [ite_eq_left_iff.mpr (fun hno ↦ absurd h1' hno),
        ite_eq_left_iff.mpr (fun hno ↦ absurd h1 hno)]
    · have h1' : ¬ (q.1 = p.1 ∧ (q.2.val + 1 = p.2.val ∨ p.2.val + 1 = q.2.val)) :=
        fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h1'),
        ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h1)]
      by_cases h2 : p.2 = q.2 ∧ q.1.val + 1 = p.1.val
      · have hL2 : ¬ (q.2 = p.2 ∧ p.1.val + 1 = q.1.val) := by
          rintro ⟨_, hr⟩; omega
        have hL3 : q.2 = p.2 ∧ q.1.val + 1 = p.1.val := ⟨h2.1.symm, h2.2⟩
        rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hL2),
          ite_eq_left_iff.mpr (fun hno ↦ absurd hL3 hno),
          ite_eq_left_iff.mpr (fun hno ↦ absurd h2 hno)]
      · have hL3 : ¬ (q.2 = p.2 ∧ q.1.val + 1 = p.1.val) :=
          fun h ↦ h2 ⟨h.1.symm, h.2⟩
        rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h2)]
        by_cases h3 : p.2 = q.2 ∧ p.1.val + 1 = q.1.val
        · have hL2 : q.2 = p.2 ∧ p.1.val + 1 = q.1.val := ⟨h3.1.symm, h3.2⟩
          rw [ite_eq_left_iff.mpr (fun hno ↦ absurd hL2 hno),
            ite_eq_left_iff.mpr (fun hno ↦ absurd h3 hno)]
        · have hL2 : ¬ (q.2 = p.2 ∧ p.1.val + 1 = q.1.val) :=
            fun h ↦ h3 ⟨h.1.symm, h.2⟩
          rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hL2),
            ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hL3),
            ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h3)]

private lemma sum_ite_le_of_unique {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (huniq : ∀ q₁ q₂, P q₁ → P q₂ → q₁ = q₂) {w : ℝ} (hw : 0 ≤ w) :
    (∑ q ∈ S, if P q then w else 0) ≤ w := by
  classical
  by_cases h : ∃ q ∈ S, P q
  · obtain ⟨q₀, hq₀, hPq₀⟩ := h
    rw [Finset.sum_eq_single q₀
      (fun q _ hne ↦ ite_eq_right_iff.mpr fun hPq ↦ False.elim (hne (huniq q q₀ hPq hPq₀)))
      (fun hm ↦ absurd hq₀ hm),
      ite_eq_left_iff.mpr fun hno ↦ False.elim (hno hPq₀)]
  · rw [Finset.sum_eq_zero fun q hq ↦
      ite_eq_right_iff.mpr fun hPq ↦ False.elim (h ⟨q, hq, hPq⟩)]
    exact hw

private lemma gridFivePointMatrix_norm_ne_le (m : ℕ) (δ₁ : ℝ) {aSub aSup : ℝ}
    (hSub : 0 ≤ aSub) (hSup : 0 ≤ aSup) {p q : Fin m × Fin m} (hpq : p ≠ q) :
    ‖gridFivePointMatrix m δ₁ aSub aSup p q‖ ≤
      (if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then (1 : ℝ) else 0) +
      (if p.1 = q.1 ∧ p.2.val + 1 = q.2.val then (1 : ℝ) else 0) +
      (if p.2 = q.2 ∧ q.1.val + 1 = p.1.val then aSub else 0) +
      (if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then aSup else 0) := by
  have hL_nn : 0 ≤ if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then (1 : ℝ) else 0 :=
    ite_nonneg zero_le_one le_rfl
  have hR_nn : 0 ≤ if p.1 = q.1 ∧ p.2.val + 1 = q.2.val then (1 : ℝ) else 0 :=
    ite_nonneg zero_le_one le_rfl
  have hU_nn : 0 ≤ if p.2 = q.2 ∧ q.1.val + 1 = p.1.val then aSub else 0 :=
    ite_nonneg hSub le_rfl
  have hD_nn : 0 ≤ if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then aSup else 0 :=
    ite_nonneg hSup le_rfl
  rw [gridFivePointMatrix_apply_ne m δ₁ aSub aSup hpq]
  by_cases h1 : p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
  · rw [ite_eq_left_iff.mpr (fun hno ↦ absurd h1 hno), Real.norm_eq_abs, abs_neg, abs_one]
    rcases h1.2 with hR | hL
    · rw [ite_eq_right_iff.mpr (fun hyes ↦ by omega),
        ite_eq_left_iff.mpr (fun hno ↦ absurd ⟨h1.1, hR⟩ hno)]
      linarith
    · rw [ite_eq_left_iff.mpr (fun hno ↦ absurd ⟨h1.1, hL⟩ hno)]; linarith
  · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h1)]
    by_cases h2 : p.2 = q.2 ∧ q.1.val + 1 = p.1.val
    · rw [ite_eq_left_iff.mpr (fun hno ↦ absurd h2 hno),
        ite_eq_left_iff.mpr (fun hno ↦ absurd h2 hno),
        Real.norm_eq_abs, abs_neg, abs_of_nonneg hSub]
      linarith
    · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h2)]
      by_cases h3 : p.2 = q.2 ∧ p.1.val + 1 = q.1.val
      · rw [ite_eq_left_iff.mpr (fun hno ↦ absurd h3 hno),
          ite_eq_left_iff.mpr (fun hno ↦ absurd h3 hno),
          Real.norm_eq_abs, abs_neg, abs_of_nonneg hSup]
        linarith
      · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes h3), norm_zero]
        linarith

private lemma gridFivePointMatrix_rowSum_le (m : ℕ) (δ₁ : ℝ) {aSub aSup : ℝ}
    (hSub : 0 ≤ aSub) (hSup : 0 ≤ aSup) (p : Fin m × Fin m) (S : Finset (Fin m × Fin m))
    (hS : p ∉ S) :
    (∑ q ∈ S, ‖gridFivePointMatrix m δ₁ aSub aSup p q‖) ≤ 2 + aSub + aSup := by
  classical
  let leftP : Fin m × Fin m → Prop := fun q ↦ p.1 = q.1 ∧ q.2.val + 1 = p.2.val
  let rightP : Fin m × Fin m → Prop := fun q ↦ p.1 = q.1 ∧ p.2.val + 1 = q.2.val
  let upP : Fin m × Fin m → Prop := fun q ↦ p.2 = q.2 ∧ q.1.val + 1 = p.1.val
  let downP : Fin m × Fin m → Prop := fun q ↦ p.2 = q.2 ∧ p.1.val + 1 = q.1.val
  have hterm : ∀ q ∈ S,
      ‖gridFivePointMatrix m δ₁ aSub aSup p q‖ ≤
        (if leftP q then (1 : ℝ) else 0) +
        (if rightP q then (1 : ℝ) else 0) +
        (if upP q then aSub else 0) +
        (if downP q then aSup else 0) := fun q hq ↦ by
    have hpq : p ≠ q := fun heq ↦ hS (heq ▸ hq)
    convert gridFivePointMatrix_norm_ne_le m δ₁ hSub hSup hpq using 2
  have hsum_le : (∑ q ∈ S, ‖gridFivePointMatrix m δ₁ aSub aSup p q‖) ≤
      (∑ q ∈ S, if leftP q then (1 : ℝ) else 0) +
      (∑ q ∈ S, if rightP q then (1 : ℝ) else 0) +
      (∑ q ∈ S, if upP q then aSub else 0) +
      (∑ q ∈ S, if downP q then aSup else 0) := by
    calc
      (∑ q ∈ S, ‖gridFivePointMatrix m δ₁ aSub aSup p q‖)
          ≤ ∑ q ∈ S, ((if leftP q then (1 : ℝ) else 0) +
              (if rightP q then (1 : ℝ) else 0) +
              (if upP q then aSub else 0) +
              (if downP q then aSup else 0)) :=
            Finset.sum_le_sum hterm
      _ = (∑ q ∈ S, if leftP q then (1 : ℝ) else 0) +
            (∑ q ∈ S, if rightP q then (1 : ℝ) else 0) +
            (∑ q ∈ S, if upP q then aSub else 0) +
            (∑ q ∈ S, if downP q then aSup else 0) := by
            simp only [Finset.sum_add_distrib]
  have hL := sum_ite_le_of_unique S leftP
    (fun q₁ q₂ h₁ h₂ ↦ Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext (by omega))) zero_le_one
  have hR := sum_ite_le_of_unique S rightP
    (fun q₁ q₂ h₁ h₂ ↦ Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext (by omega))) zero_le_one
  have hU := sum_ite_le_of_unique S upP
    (fun q₁ q₂ h₁ h₂ ↦ Prod.ext (Fin.ext (by omega)) (h₁.1.symm.trans h₂.1)) hSub
  have hD := sum_ite_le_of_unique S downP
    (fun q₁ q₂ h₁ h₂ ↦ Prod.ext (Fin.ext (by omega)) (h₁.1.symm.trans h₂.1)) hSup
  linarith

private lemma gridFivePointMatrix_rowSum_le_noUp (m : ℕ) (δ₁ : ℝ) {aSub aSup : ℝ}
    (hSub : 0 ≤ aSub) (hSup : 0 ≤ aSup) (p : Fin m × Fin m) (S : Finset (Fin m × Fin m))
    (hS : p ∉ S)
    (hnoU : ¬ ∃ q ∈ S, p.2 = q.2 ∧ q.1.val + 1 = p.1.val) :
    (∑ q ∈ S, ‖gridFivePointMatrix m δ₁ aSub aSup p q‖) ≤ 2 + aSup := by
  classical
  let leftP : Fin m × Fin m → Prop := fun q ↦ p.1 = q.1 ∧ q.2.val + 1 = p.2.val
  let rightP : Fin m × Fin m → Prop := fun q ↦ p.1 = q.1 ∧ p.2.val + 1 = q.2.val
  let downP : Fin m × Fin m → Prop := fun q ↦ p.2 = q.2 ∧ p.1.val + 1 = q.1.val
  have hterm : ∀ q ∈ S,
      ‖gridFivePointMatrix m δ₁ aSub aSup p q‖ ≤
        (if leftP q then (1 : ℝ) else 0) +
        (if rightP q then (1 : ℝ) else 0) +
        (if downP q then aSup else 0) := fun q hq ↦ by
    have hpq : p ≠ q := fun heq ↦ hS (heq ▸ hq)
    have hbase := gridFivePointMatrix_norm_ne_le m δ₁ hSub hSup hpq
    have hnoUq : ¬ (p.2 = q.2 ∧ q.1.val + 1 = p.1.val) := fun h ↦ hnoU ⟨q, hq, h⟩
    rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hnoUq] at hbase
    have heq : (if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then (1 : ℝ) else 0) +
          (if p.1 = q.1 ∧ p.2.val + 1 = q.2.val then (1 : ℝ) else 0) + 0 +
          (if p.2 = q.2 ∧ p.1.val + 1 = q.1.val then aSup else 0) =
        (if leftP q then (1 : ℝ) else 0) +
          (if rightP q then (1 : ℝ) else 0) +
          (if downP q then aSup else 0) := by
      simp only [add_zero]
      rfl
    exact hbase.trans_eq heq
  have hsum_le : (∑ q ∈ S, ‖gridFivePointMatrix m δ₁ aSub aSup p q‖) ≤
      (∑ q ∈ S, if leftP q then (1 : ℝ) else 0) +
      (∑ q ∈ S, if rightP q then (1 : ℝ) else 0) +
      (∑ q ∈ S, if downP q then aSup else 0) := by
    calc
      (∑ q ∈ S, ‖gridFivePointMatrix m δ₁ aSub aSup p q‖)
          ≤ ∑ q ∈ S, ((if leftP q then (1 : ℝ) else 0) +
              (if rightP q then (1 : ℝ) else 0) +
              (if downP q then aSup else 0)) :=
            Finset.sum_le_sum hterm
      _ = (∑ q ∈ S, if leftP q then (1 : ℝ) else 0) +
            (∑ q ∈ S, if rightP q then (1 : ℝ) else 0) +
            (∑ q ∈ S, if downP q then aSup else 0) := by
            simp only [Finset.sum_add_distrib]
  have hL := sum_ite_le_of_unique S leftP
    (fun q₁ q₂ h₁ h₂ ↦ Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext (by omega))) zero_le_one
  have hR := sum_ite_le_of_unique S rightP
    (fun q₁ q₂ h₁ h₂ ↦ Prod.ext (h₁.1.symm.trans h₂.1) (Fin.ext (by omega))) zero_le_one
  have hD := sum_ite_le_of_unique S downP
    (fun q₁ q₂ h₁ h₂ ↦ Prod.ext (Fin.ext (by omega)) (h₁.1.symm.trans h₂.1)) hSup
  linarith

private lemma gridFivePointMatrix_isRowDiagDominant (m : ℕ) {δ₁ aSub aSup : ℝ}
    (hδ : 0 ≤ δ₁) (hSub : 0 ≤ aSub) (hSup : 0 ≤ aSup) (hsum : aSub + aSup = 2) :
    (gridFivePointMatrix m δ₁ aSub aSup).IsRowDiagDominant := by
  intro p
  rw [offDiagRowSum_def]
  have hle := gridFivePointMatrix_rowSum_le m δ₁ hSub hSup p (Finset.univ.erase p)
    (Finset.notMem_erase p Finset.univ)
  have hdiag : ‖gridFivePointMatrix m δ₁ aSub aSup p p‖ = 4 + δ₁ := by
    rw [gridFivePointMatrix_apply_eq, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hdiag]
  linarith

private lemma gridFivePointMatrix_isStrictlyRowDiagDominant (m : ℕ) {δ₁ aSub aSup : ℝ}
    (hδ : 0 < δ₁) (hSub : 0 ≤ aSub) (hSup : 0 ≤ aSup) (hsum : aSub + aSup = 2) :
    (gridFivePointMatrix m δ₁ aSub aSup).IsStrictlyRowDiagDominant := by
  intro p
  rw [offDiagRowSum_def]
  have hle := gridFivePointMatrix_rowSum_le m δ₁ hSub hSup p (Finset.univ.erase p)
    (Finset.notMem_erase p Finset.univ)
  have hdiag : ‖gridFivePointMatrix m δ₁ aSub aSup p p‖ = 4 + δ₁ := by
    rw [gridFivePointMatrix_apply_eq, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hdiag]
  linarith

private lemma gridFivePointMatrix_submatrix_det_ne_zero (m : ℕ) {δ₁ aSub aSup : ℝ}
    (hδ : 0 ≤ δ₁) (hSub : 0 < aSub) (hSup : 0 ≤ aSup) (hsum : aSub + aSup = 2)
    (s : Finset (Fin m × Fin m)) :
    ((gridFivePointMatrix m δ₁ aSub aSup).submatrix
      (Subtype.val : s → Fin m × Fin m) (Subtype.val : s → Fin m × Fin m)).det ≠ 0 := by
  let val : s → Fin m × Fin m := Subtype.val
  let As : Matrix s s ℝ := (gridFivePointMatrix m δ₁ aSub aSup).submatrix val val
  have hdom : As.IsRowDiagDominant := by
    intro i
    rw [offDiagRowSum_def]
    have hbij : (∑ j ∈ Finset.univ.erase i, ‖As i j‖) =
        ∑ q ∈ (Finset.univ.erase i).image val,
          ‖gridFivePointMatrix m δ₁ aSub aSup i.1 q‖ := by
      refine Finset.sum_nbij' (fun j ↦ j.1)
        (fun q ↦ if hq : q ∈ s then ⟨q, hq⟩ else i) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro j hj; exact Finset.mem_image_of_mem _ hj
      · intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        dsimp only [val]
        simp only [j.2, ↓reduceDIte]
        exact (Finset.mem_erase.mp hj).1
      · intro j _; simp [j.2]
      · intro q hq; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq; simp [val, j.2]
    have hnot : i.1 ∉ (Finset.univ.erase i).image val := by
      intro hm
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
    have hle := gridFivePointMatrix_rowSum_le m δ₁ hSub.le hSup i.1
      ((Finset.univ.erase i).image val) hnot
    have hdiag : ‖As i i‖ = 4 + δ₁ := by
      change ‖gridFivePointMatrix m δ₁ aSub aSup i.1 i.1‖ = 4 + δ₁
      rw [gridFivePointMatrix_apply_eq, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [hbij, hdiag]
    linarith
  have hreach : ∀ i : s, ∃ k : s, Relation.ReflTransGen As.OffDiagAdj i k ∧
      As.offDiagRowSum k < ‖As k k‖ := by
    intro i
    classical
    let R : Finset s := Finset.univ.filter fun k ↦ Relation.ReflTransGen As.OffDiagAdj i k
    have hR_ne : R.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
    let key : s → ℕ := fun k ↦ k.1.1.val * m + k.1.2.val
    obtain ⟨k, hkR, hk_min⟩ := R.exists_min_image key hR_ne
    have hk_reach : Relation.ReflTransGen As.OffDiagAdj i k := (Finset.mem_filter.mp hkR).2
    have hk_noU : ¬ ∃ q ∈ (Finset.univ.erase k).image val,
        k.1.2 = q.2 ∧ q.1.val + 1 = k.1.1.val := by
      rintro ⟨q, hq, hq2, hq1⟩
      obtain ⟨q', hq'er, rfl⟩ := Finset.mem_image.mp hq
      have hk_ne_q' : k ≠ q' := (Finset.mem_erase.mp hq'er).1.symm
      have hne_val : k.1 ≠ q'.1 := fun heq ↦ hk_ne_q' (Subtype.ext heq)
      have hadj : As.OffDiagAdj k q' := by
        refine ⟨hk_ne_q', ?_⟩
        change gridFivePointMatrix m δ₁ aSub aSup k.1 q'.1 ≠ 0
        rw [gridFivePointMatrix_apply_ne m δ₁ aSub aSup hne_val]
        have hnot1 : ¬ (k.1.1 = q'.1.1 ∧ (k.1.2.val + 1 = q'.1.2.val ∨
            q'.1.2.val + 1 = k.1.2.val)) := by
          rintro ⟨hr, _⟩
          have hr' : k.1.1.val = q'.1.1.val := congrArg Fin.val hr
          dsimp only [val] at hq1
          omega
        simp only [hnot1, ↓reduceIte]
        simp [val, hq2, hq1, hSub.ne']
      have hq'R : q' ∈ R :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hk_reach hadj⟩
      have hle_key := hk_min q' hq'R
      have hlt_key : key q' < key k := by
        have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) k.1.1.isLt
        dsimp only [key, val] at hle_key ⊢
        have h1' : q'.1.1.val + 1 = k.1.1.val := hq1
        have h2' : q'.1.2.val = k.1.2.val := congrArg Fin.val hq2.symm
        nlinarith
      omega
    have hk_strict : As.offDiagRowSum k < ‖As k k‖ := by
      rw [offDiagRowSum_def]
      have hbij : (∑ j ∈ Finset.univ.erase k, ‖As k j‖) =
          ∑ q ∈ (Finset.univ.erase k).image val,
            ‖gridFivePointMatrix m δ₁ aSub aSup k.1 q‖ := by
        refine Finset.sum_nbij' (fun j ↦ j.1)
          (fun q ↦ if hq : q ∈ s then ⟨q, hq⟩ else k) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro j hj; exact Finset.mem_image_of_mem _ hj
        · intro q hq
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          dsimp only [val]
          simp only [j.2, ↓reduceDIte]
          exact (Finset.mem_erase.mp hj).1
        · intro j _; simp [j.2]
        · intro q hq; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq; simp [val, j.2]
      have hnot : k.1 ∉ (Finset.univ.erase k).image val := by
        intro hm
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
        exact (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
      have hle := gridFivePointMatrix_rowSum_le_noUp m δ₁ hSub.le hSup k.1
        ((Finset.univ.erase k).image val) hnot hk_noU
      have hdiag : ‖As k k‖ = 4 + δ₁ := by
        change ‖gridFivePointMatrix m δ₁ aSub aSup k.1 k.1‖ = 4 + δ₁
        rw [gridFivePointMatrix_apply_eq, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      rw [hbij, hdiag]
      linarith
    exact ⟨k, hk_reach, hk_strict⟩
  exact det_ne_zero_of_isRowDiagDominant_of_reachable hdom hreach

/-- Whenever `0 ≤ δ₁`, `0 < aSub`, `0 ≤ aSup`, and `aSub + aSup = 2`, `gridFivePointMatrix` is
a `P`-matrix, a nonsingular `M`-matrix, and an `H₊`-matrix. -/
theorem gridFivePointMatrix_isHPlusMatrix (m : ℕ) {δ₁ aSub aSup : ℝ}
    (hδ : 0 ≤ δ₁) (hSub : 0 < aSub) (hSup : 0 ≤ aSup) (hsum : aSub + aSup = 2) :
    (gridFivePointMatrix m δ₁ aSub aSup).IsHPlusMatrix ∧
      (gridFivePointMatrix m δ₁ aSub aSup).IsNonsingularMMatrix ∧
      (gridFivePointMatrix m δ₁ aSub aSup).IsPMatrix := by
  have hP : (gridFivePointMatrix m δ₁ aSub aSup).IsPMatrix := by
    rw [isPMatrix_iff]
    intro s _
    let val : s → Fin m × Fin m := Subtype.val
    let M : ℝ → Matrix s s ℝ := fun t ↦
      (gridFivePointMatrix m (δ₁ + (1 - t)) aSub aSup).submatrix val val
    have hcont : Continuous fun t : ℝ ↦ (M t).det := by
      have hsub : Continuous fun t : ℝ ↦ gridFivePointMatrix m (δ₁ + (1 - t)) aSub aSup := by
        refine continuous_matrix fun p q ↦ ?_
        by_cases hpq : p = q
        · subst hpq
          simp_rw [gridFivePointMatrix_apply_eq]
          fun_prop
        · simp_rw [gridFivePointMatrix_apply_ne m _ aSub aSup hpq]
          exact continuous_const
      refine Continuous.matrix_det ?_
      refine continuous_matrix fun r c ↦ ?_
      exact (continuous_apply_apply (val r) (val c)).comp hsub
    have hP0 : (gridFivePointMatrix m (δ₁ + 1) aSub aSup).IsPMatrix :=
      isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
        (gridFivePointMatrix_isStrictlyRowDiagDominant m (by linarith) hSub.le hSup hsum)
        fun p ↦ by rw [gridFivePointMatrix_apply_eq]; linarith
    have hdet0 : 0 < (M 0).det := by
      have h0 : M 0 = (gridFivePointMatrix m (δ₁ + 1) aSub aSup).submatrix val val := by
        ext r c; simp [M]
      rw [h0]
      exact (hP0.submatrix_injective Subtype.val_injective).det_pos
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht ↦
      gridFivePointMatrix_submatrix_det_ne_zero m (by linarith [ht.1, ht.2]) hSub hSup hsum s
    have hdet1 : 0 < (M 1).det := by
      by_contra hle
      push Not at hle
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
        hcont.continuousOn ⟨hle, hdet0.le⟩
      exact hne t ht ht0
    have hM1 : M 1 = (gridFivePointMatrix m δ₁ aSub aSup).submatrix val val := by
      ext r c; simp [M]
    rw [principalMinor_def]
    change 0 < ((gridFivePointMatrix m δ₁ aSub aSup).submatrix
      (Subtype.val : s → Fin m × Fin m) (Subtype.val : s → Fin m × Fin m)).det
    rwa [← hM1]
  have hM : (gridFivePointMatrix m δ₁ aSub aSup).IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨gridFivePointMatrix_isZMatrix m δ₁ hSub.le hSup, hP⟩
  exact ⟨hM.isHPlusMatrix, hM, hP⟩

/-- Symmetric 5-point block-tridiagonal grid matrix on `Fin m × Fin m` (`aSub = 1, aSup = 1`). -/
noncomputable def example51Grid (m : ℕ) (δ₁ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  gridFivePointMatrix m δ₁ 1 1

/-- Definitional expansion of `example51Grid`. -/
theorem example51Grid_def (m : ℕ) (δ₁ : ℝ) :
    example51Grid m δ₁ = gridFivePointMatrix m δ₁ 1 1 := by
  rfl

/-- Non-symmetric 5-point block-tridiagonal grid matrix on `Fin m × Fin m`
(`aSub = 3 / 2, aSup = 1 / 2`). -/
noncomputable def example52Grid (m : ℕ) (δ₁ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  gridFivePointMatrix m δ₁ (3 / 2) (1 / 2)

/-- Definitional expansion of `example52Grid`. -/
theorem example52Grid_def (m : ℕ) (δ₁ : ℝ) :
    example52Grid m δ₁ = gridFivePointMatrix m δ₁ (3 / 2) (1 / 2) := by
  rfl

/-- Symmetric 5-point block-tridiagonal matrix reindexed onto `Fin (m * m)`. -/
noncomputable def example51MatrixFin (m : ℕ) (δ₁ : ℝ) : Matrix (Fin (m * m)) (Fin (m * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (example51Grid m δ₁)

/-- Definitional expansion of `example51MatrixFin`. -/
theorem example51MatrixFin_def (m : ℕ) (δ₁ : ℝ) :
    example51MatrixFin m δ₁ =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (example51Grid m δ₁) := by
  rfl

/-- Non-symmetric 5-point block-tridiagonal matrix (`aSub = 3 / 2, aSup = 1 / 2`) reindexed onto
`Fin (m * m)`. -/
noncomputable def example52MatrixFin (m : ℕ) (δ₁ : ℝ) : Matrix (Fin (m * m)) (Fin (m * m)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (example52Grid m δ₁)

/-- Definitional expansion of `example52MatrixFin`. -/
theorem example52MatrixFin_def (m : ℕ) (δ₁ : ℝ) :
    example52MatrixFin m δ₁ =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (example52Grid m δ₁) := by
  rfl

private lemma isZMatrix_reindex {ι κ : Type*} {A : Matrix ι ι ℝ} (hA : A.IsZMatrix) (e : ι ≃ κ) :
    (Matrix.reindex e e A).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  exact hA.offDiag_nonpos (e.symm.injective.ne hij)

private lemma isPMatrix_reindex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) (e : ι ≃ κ) :
    (Matrix.reindex e e A).IsPMatrix :=
  hA.submatrix_equiv e.symm

/-- `example51MatrixFin m δ₁` is symmetric for every `m` and `δ₁`. -/
theorem example51MatrixFin_isSymm (m : ℕ) (δ₁ : ℝ) : (example51MatrixFin m δ₁).IsSymm := by
  rw [example51MatrixFin_def, example51Grid_def, Matrix.reindex_apply]
  ext i j
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
  have hS := congr_fun₂ (gridFivePointMatrix_isSymm m δ₁ 1)
    (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  rw [Matrix.transpose_apply] at hS
  exact hS

/-- `example51MatrixFin m δ₁` is a Z-matrix for every `m` and `δ₁`. -/
theorem example51MatrixFin_isZMatrix (m : ℕ) (δ₁ : ℝ) : (example51MatrixFin m δ₁).IsZMatrix := by
  rw [example51MatrixFin_def, example51Grid_def]
  exact isZMatrix_reindex (gridFivePointMatrix_isZMatrix m δ₁ zero_le_one zero_le_one) _

/-- `example52MatrixFin m δ₁` is a Z-matrix for every `m` and `δ₁`. -/
theorem example52MatrixFin_isZMatrix (m : ℕ) (δ₁ : ℝ) : (example52MatrixFin m δ₁).IsZMatrix := by
  rw [example52MatrixFin_def, example52Grid_def]
  exact isZMatrix_reindex
    (gridFivePointMatrix_isZMatrix m δ₁ (by norm_num) (by norm_num)) _

/-- `example51MatrixFin m δ₁` is strictly row diagonally dominant whenever `0 < δ₁`. -/
theorem example51MatrixFin_isStrictlyRowDiagDominant (m : ℕ) {δ₁ : ℝ} (hδ : 0 < δ₁) :
    (example51MatrixFin m δ₁).IsStrictlyRowDiagDominant := by
  rw [example51MatrixFin_def, example51Grid_def, Matrix.reindex_apply]
  exact (isStrictlyRowDiagDominant_submatrix_equiv _ _).mpr
    (gridFivePointMatrix_isStrictlyRowDiagDominant m hδ zero_le_one zero_le_one (by norm_num))

/-- `example52MatrixFin m δ₁` is strictly row diagonally dominant whenever `0 < δ₁`. -/
theorem example52MatrixFin_isStrictlyRowDiagDominant (m : ℕ) {δ₁ : ℝ} (hδ : 0 < δ₁) :
    (example52MatrixFin m δ₁).IsStrictlyRowDiagDominant := by
  rw [example52MatrixFin_def, example52Grid_def, Matrix.reindex_apply]
  exact (isStrictlyRowDiagDominant_submatrix_equiv _ _).mpr
    (gridFivePointMatrix_isStrictlyRowDiagDominant m hδ (by norm_num) (by norm_num) (by norm_num))

/-- For all `m : ℕ` and `0 ≤ δ₁`, `example51MatrixFin m δ₁` is an `H₊`-matrix, a nonsingular
`M`-matrix, and a `P`-matrix. -/
theorem example51MatrixFin_isHPlusMatrix (m : ℕ) {δ₁ : ℝ} (hδ : 0 ≤ δ₁) :
    (example51MatrixFin m δ₁).IsHPlusMatrix ∧
      (example51MatrixFin m δ₁).IsNonsingularMMatrix ∧
      (example51MatrixFin m δ₁).IsPMatrix := by
  have hgrid := gridFivePointMatrix_isHPlusMatrix m hδ one_pos zero_le_one (by norm_num)
  have hP : (example51MatrixFin m δ₁).IsPMatrix := by
    rw [example51MatrixFin_def, example51Grid_def]
    exact isPMatrix_reindex hgrid.2.2 _
  have hM : (example51MatrixFin m δ₁).IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨example51MatrixFin_isZMatrix m δ₁, hP⟩
  exact ⟨hM.isHPlusMatrix, hM, hP⟩

/-- For all `m : ℕ` and `0 ≤ δ₁`, `example51MatrixFin m δ₁` is symmetric positive definite. -/
theorem example51MatrixFin_posDef (m : ℕ) {δ₁ : ℝ} (hδ : 0 ≤ δ₁) :
    (example51MatrixFin m δ₁).PosDef :=
  (example51MatrixFin_isSymm m δ₁).posDef_of_isPMatrix
    (example51MatrixFin_isHPlusMatrix m hδ).2.2

/-- For all `m : ℕ` and `0 ≤ δ₁`, `example52MatrixFin m δ₁` is an `H₊`-matrix, a nonsingular
`M`-matrix, and a `P`-matrix. -/
theorem example52MatrixFin_isHPlusMatrix (m : ℕ) {δ₁ : ℝ} (hδ : 0 ≤ δ₁) :
    (example52MatrixFin m δ₁).IsHPlusMatrix ∧
      (example52MatrixFin m δ₁).IsNonsingularMMatrix ∧
      (example52MatrixFin m δ₁).IsPMatrix := by
  have hgrid := gridFivePointMatrix_isHPlusMatrix m (aSub := 3 / 2) (aSup := 1 / 2)
    hδ (by norm_num) (by norm_num) (by norm_num)
  have hP : (example52MatrixFin m δ₁).IsPMatrix := by
    rw [example52MatrixFin_def, example52Grid_def]
    exact isPMatrix_reindex hgrid.2.2 _
  have hM : (example52MatrixFin m δ₁).IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨example52MatrixFin_isZMatrix m δ₁, hP⟩
  exact ⟨hM.isHPlusMatrix, hM, hP⟩

/-- Diagonal positivity of `example51MatrixFin m δ₁` when `0 ≤ δ₁`. -/
theorem example51MatrixFin_diag_pos (m : ℕ) {δ₁ : ℝ} (hδ : 0 ≤ δ₁) (i : Fin (m * m)) :
    0 < example51MatrixFin m δ₁ i i :=
  (example51MatrixFin_isHPlusMatrix m hδ).1.diag_pos i

/-- Diagonal positivity of `example52MatrixFin m δ₁` when `0 ≤ δ₁`. -/
theorem example52MatrixFin_diag_pos (m : ℕ) {δ₁ : ℝ} (hδ : 0 ≤ δ₁) (i : Fin (m * m)) :
    0 < example52MatrixFin m δ₁ i i :=
  (example52MatrixFin_isHPlusMatrix m hδ).1.diag_pos i

end GridMatrices

/-! ### 4. Section 5 structural theorems for Tables 1 and 2 (`δ₁ = 4`, `α₁ = 1.7`) -/

section Section5Properties

/-- For every grid order `m : ℕ` and shift `0 ≤ δ₁`, the symmetric 5-point matrix
`example51MatrixFin m δ₁` is an `H₊`-matrix whose planted LCP `LCP(σ, A)` has
`exampleLambdaStar (m * m)` as its unique solution, with H-compatible NPGS splitting, invertible
NPGS and NPSOR (`α₁ > 0`) shifted operators, and exact fixed-point characterization for both
`npgsStep` and `npsorStep`. -/
theorem example51_unique_lcp_and_steps (m : ℕ) {δ₁ : ℝ} (hδ : 0 ≤ δ₁)
    {α₁ : ℝ} (hα : 0 < α₁) :
    let A := example51MatrixFin m δ₁
    let lamStar := exampleLambdaStar (m * m)
    let σ := exampleSigma A lamStar
    A.IsHPlusMatrix ∧
      A.IsHCompatibleSplitting (npgsM A) (npgsN A) ∧
      IsUnit (npgsM A + (2 : ℝ) • 1 + A.diagPart) ∧
      IsUnit (npsorM A α₁ + (2 : ℝ) • 1 + A.diagPart) ∧
      (IsLCPSolution A σ lamStar ∧
        ∀ lam : Fin (m * m) → ℝ, IsLCPSolution A σ lam → lam = lamStar) ∧
      (lamStar = npgsStep A σ lamStar) ∧
      (lamStar = npsorStep A σ α₁ lamStar) := by
  intro A lamStar σ
  obtain ⟨hHp, _, hP⟩ := example51MatrixFin_isHPlusMatrix m hδ
  have hdiag : ∀ i, 0 ≤ A i i := fun i ↦ (hHp.diag_pos i).le
  have hcompat := isHCompatibleSplitting_npgs_of_diag_nonneg hdiag
  have hunitGS := isUnit_npgs_shifted_of_diag_nonneg hdiag
  have hunitSOR := isUnit_npsor_shifted_of_diag_nonneg hdiag hα
  have huniq := unique_isLCPSolution_exampleSigma_of_isPMatrix hP
  have hsol : IsLCPSolution A σ lamStar := huniq.1
  have hfixGS : lamStar = npgsStep A σ lamStar := by
    rw [← projectedStep_npgs_eq]
    exact (isLCPSolution_iff_eq_projectedStep (splitting_npgs A) hunitGS σ lamStar).mp hsol
  have hfixSOR : lamStar = npsorStep A σ α₁ lamStar := by
    rw [← projectedStep_npsor_eq A σ hα.ne']
    exact (isLCPSolution_iff_eq_projectedStep (splitting_npsor A α₁) hunitSOR σ lamStar).mp hsol
  exact ⟨hHp, hcompat, hunitGS, hunitSOR, huniq, hfixGS, hfixSOR⟩

/-- For every grid order `m : ℕ` and shift `0 ≤ δ₁`, the non-symmetric 5-point matrix
`example52MatrixFin m δ₁` is an `H₊`-matrix whose planted LCP `LCP(σ, A)` has
`exampleLambdaStar (m * m)` as its unique solution, with H-compatible NPGS splitting, invertible
NPGS and NPSOR (`α₁ > 0`) shifted operators, and exact fixed-point characterization for both
`npgsStep` and `npsorStep`. -/
theorem example52_unique_lcp_and_steps (m : ℕ) {δ₁ : ℝ} (hδ : 0 ≤ δ₁)
    {α₁ : ℝ} (hα : 0 < α₁) :
    let A := example52MatrixFin m δ₁
    let lamStar := exampleLambdaStar (m * m)
    let σ := exampleSigma A lamStar
    A.IsHPlusMatrix ∧
      A.IsHCompatibleSplitting (npgsM A) (npgsN A) ∧
      IsUnit (npgsM A + (2 : ℝ) • 1 + A.diagPart) ∧
      IsUnit (npsorM A α₁ + (2 : ℝ) • 1 + A.diagPart) ∧
      (IsLCPSolution A σ lamStar ∧
        ∀ lam : Fin (m * m) → ℝ, IsLCPSolution A σ lam → lam = lamStar) ∧
      (lamStar = npgsStep A σ lamStar) ∧
      (lamStar = npsorStep A σ α₁ lamStar) := by
  intro A lamStar σ
  obtain ⟨hHp, _, hP⟩ := example52MatrixFin_isHPlusMatrix m hδ
  have hdiag : ∀ i, 0 ≤ A i i := fun i ↦ (hHp.diag_pos i).le
  have hcompat := isHCompatibleSplitting_npgs_of_diag_nonneg hdiag
  have hunitGS := isUnit_npgs_shifted_of_diag_nonneg hdiag
  have hunitSOR := isUnit_npsor_shifted_of_diag_nonneg hdiag hα
  have huniq := unique_isLCPSolution_exampleSigma_of_isPMatrix hP
  have hsol : IsLCPSolution A σ lamStar := huniq.1
  have hfixGS : lamStar = npgsStep A σ lamStar := by
    rw [← projectedStep_npgs_eq]
    exact (isLCPSolution_iff_eq_projectedStep (splitting_npgs A) hunitGS σ lamStar).mp hsol
  have hfixSOR : lamStar = npsorStep A σ α₁ lamStar := by
    rw [← projectedStep_npsor_eq A σ hα.ne']
    exact (isLCPSolution_iff_eq_projectedStep (splitting_npsor A α₁) hunitSOR σ lamStar).mp hsol
  exact ⟨hHp, hcompat, hunitGS, hunitSOR, huniq, hfixGS, hfixSOR⟩

/-- Base grid order `m = 1` (`n = 1`, `δ₁ = 4`): `example51MatrixFin 1 4` reduces to the `1 × 1`
matrix `![![8]]`, where the NPGS gain matrix `iterationGainMatrix` has Perron root `< 1` (`8 / 9`)
and `methodSeq` converges globally to `exampleLambdaStar 1`. -/
theorem example51_mOne_convergence :
    let A := example51MatrixFin 1 4
    let σ := exampleSigma A (exampleLambdaStar (1 * 1))
    perronRoot (iterationGainMatrix (npgsM A) (npgsN A) A) < 1 ∧
      ∀ ζ₀ : Fin (1 * 1) → ℝ,
        Tendsto (fun η ↦ methodSeq (npgsM A) (npgsN A) A σ ζ₀ η) atTop
          (𝓝 (exampleLambdaStar (1 * 1))) := by
  intro A σ
  obtain ⟨hHp, _, hP⟩ := example51MatrixFin_isHPlusMatrix 1 (δ₁ := 4) (by norm_num)
  have hdiag : ∀ i, 0 ≤ A i i := fun i ↦ (hHp.diag_pos i).le
  have hunit := isUnit_npgs_shifted_of_diag_nonneg hdiag
  have hρ : perronRoot (iterationGainMatrix (npgsM A) (npgsN A) A) < 1 := by
    refine perronRoot_lt_one_of_pos_mulVec_lt
      (iterationGainMatrix_isEntrywiseNonneg _ _ _) (fun _ ↦ zero_lt_one) fun i ↦ ?_
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    have hA00 : A 0 0 = 8 := by
      simp [A, example51MatrixFin_def, example51Grid_def]
      norm_num
    have hQ : (npgsM A + (2 : ℝ) • 1 + A.diagPart) =
        (18 : ℝ) • (1 : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ) := by
      ext r c
      have hr : r = 0 := Fin.ext (by omega)
      have hc : c = 0 := Fin.ext (by omega)
      subst hr hc
      simp [npgsM_def, hA00]
      norm_num
    have hQinv : (npgsM A + (2 : ℝ) • 1 + A.diagPart)⁻¹ =
        ((18 : ℝ)⁻¹) • (1 : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ) := by
      rw [hQ]
      exact Matrix.inv_eq_right_inv (by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, Matrix.one_mul])
    have hR00 : ((npgsN A + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) 0 0 = 16 := by
      simp [npgsN_def, hA00]
      norm_num
    rw [Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (0 : Fin (1 * 1))
        (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj) (fun hm ↦ absurd (Finset.mem_univ 0) hm),
      iterationGainMatrix_def, hQinv, Matrix.mul_apply,
      Finset.sum_eq_single (0 : Fin (1 * 1))
        (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj) (fun hm ↦ absurd (Finset.mem_univ 0) hm),
      hR00]
    simp only [entrywiseAbs_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    norm_num
  have hconv := convergence_of_isPMatrix hP (splitting_npgs A) hunit hρ σ
  obtain ⟨ζStar, ⟨_, huniq, _, _, hconv_seq, _⟩, _⟩ := hconv
  have heq : ζStar = exampleLambdaStar (1 * 1) :=
    (huniq _ (isLCPSolution_exampleSigma A)).symm
  exact ⟨hρ, heq ▸ hconv_seq⟩

/-- Base grid order `m = 1` (`n = 1`, `δ₁ = 4`) for Example 5.2: `example52MatrixFin 1 4`
reduces to `![![8]]`, where the NPGS gain matrix `iterationGainMatrix` has Perron root
`< 1` and `methodSeq` converges globally to `exampleLambdaStar (1 * 1)`. -/
theorem example52_mOne_convergence :
    let A := example52MatrixFin 1 4
    let σ := exampleSigma A (exampleLambdaStar (1 * 1))
    perronRoot (iterationGainMatrix (npgsM A) (npgsN A) A) < 1 ∧
      ∀ ζ₀ : Fin (1 * 1) → ℝ,
        Tendsto (fun η ↦ methodSeq (npgsM A) (npgsN A) A σ ζ₀ η) atTop
          (𝓝 (exampleLambdaStar (1 * 1))) := by
  have h52 : example52MatrixFin 1 4 = example51MatrixFin 1 4 := by
    ext i j
    simp only [example52MatrixFin_def, example51MatrixFin_def, example52Grid_def,
      example51Grid_def, gridFivePointMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    simp
  dsimp only
  rw [h52]
  exact example51_mOne_convergence

private lemma example51MatrixFin_two_four_eq :
    example51MatrixFin 2 4 =
      Matrix.of
        ![![(8 : ℝ), -1, -1, 0],
          ![-1, 8, 0, -1],
          ![-1, 0, 8, -1],
          ![0, -1, -1, 8]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example51MatrixFin_def, example51Grid_def, gridFivePointMatrix_def,
      finProdFinEquiv, Fin.divNat, Fin.modNat, Fin.ext_iff] <;> norm_num

/-- For grid order `m = 2` (`n = 4`, `δ₁ = 4`) in Example 5.1, the sufficient spectral-radius
contraction condition `perronRoot (iterationGainMatrix (npgsM A) (npgsN A) A) < 1` of
Section 4 fails (`¬ perronRoot (iterationGainMatrix (npgsM A) (npgsN A) A) < 1`). -/
theorem example51_mTwo_not_perronRoot_lt_one :
    let A := example51MatrixFin 2 4
    ¬ perronRoot (iterationGainMatrix (npgsM A) (npgsN A) A) < 1 := by
  dsimp only
  set A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := example51MatrixFin 2 4
  have hA : A =
      Matrix.of
        ![![(8 : ℝ), -1, -1, 0],
          ![-1, 8, 0, -1],
          ![-1, 0, 8, -1],
          ![0, -1, -1, 8]] :=
    example51MatrixFin_two_four_eq
  let M := npgsM A
  let N := npgsN A
  let T := iterationGainMatrix M N A
  let Q := M + (2 : ℝ) • 1 + A.diagPart
  let R := (N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs
  let v : Fin (2 * 2) → ℝ := fun _ ↦ 1
  have hQZ : Q.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Q, M, npgsM_def]
  have hQdom : Q.IsStrictlyRowDiagDominant := by
    intro i
    rw [offDiagRowSum_def]
    fin_cases i <;> simp [Q, M, npgsM_def, hA, Fin.sum_univ_four] <;> norm_num
  have hQdiag : ∀ i, 0 < Q i i := by
    intro i
    fin_cases i <;> simp [Q, M, npgsM_def, hA] <;> norm_num
  have hQM : Q.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hQZ, isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hQdom hQdiag⟩
  have hQinv_nn : Q⁻¹.IsEntrywiseNonneg := hQM.inv_isEntrywiseNonneg
  have hQinv_abs : Q⁻¹.entrywiseAbs = Q⁻¹ :=
    entrywiseAbs_eq_self_iff_isEntrywiseNonneg.mpr hQinv_nn
  have hTv : T *ᵥ v = Q⁻¹ *ᵥ (R *ᵥ v) := by
    dsimp only [T]
    rw [iterationGainMatrix_def]
    change (Q⁻¹.entrywiseAbs * R) *ᵥ v = Q⁻¹ *ᵥ (R *ᵥ v)
    rw [hQinv_abs, Matrix.mulVec_mulVec]
  have hQR : ∀ i : Fin (2 * 2), (Q *ᵥ v) i ≤ (R *ᵥ v) i := by
    intro i
    fin_cases i <;>
      simp [Q, R, M, N, v, npgsM_def, npgsN_def, hA, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four] <;> norm_num
  have hv_le_Tv : ∀ i, v i ≤ (T *ᵥ v) i := by
    have hQinv_sub : ∀ i, 0 ≤ (Q⁻¹ *ᵥ (R *ᵥ v - Q *ᵥ v)) i := fun i ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQinv_nn i j) (sub_nonneg.mpr (hQR j))
    have hdiff : Q⁻¹ *ᵥ (R *ᵥ v - Q *ᵥ v) = T *ᵥ v - v := by
      rw [Matrix.mulVec_sub, ← hTv, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQM.isUnit),
        Matrix.one_mulVec]
    intro i
    have hi := hQinv_sub i
    rw [hdiff, Pi.sub_apply] at hi
    linarith
  have hT_nn : T.IsEntrywiseNonneg := iterationGainMatrix_isEntrywiseNonneg M N A
  have hpow : ∀ k : ℕ, ∀ i, v i ≤ ((T ^ k) *ᵥ v) i := by
    intro k
    induction k with
    | zero =>
      intro i
      simp
    | succ k ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine (hv_le_Tv i).trans ?_
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hT_nn i j)
  intro hρ
  have hlim : Tendsto (fun k : ℕ ↦ ((T ^ k) *ᵥ v) 0) atTop (𝓝 0) := by
    have hmat := Matrix.tendsto_pow_atTop_zero_of_perronRoot_lt_one hρ
    have hent : ∀ j : Fin (2 * 2), Tendsto (fun k : ℕ ↦ (T ^ k) 0 j * v j) atTop (𝓝 0) := by
      intro j
      have h0j : Tendsto (fun k : ℕ ↦ (T ^ k) 0 j) atTop (𝓝 0) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hmat) 0)) j
      simpa using h0j.mul_const (v j)
    have hsum : Tendsto (fun k : ℕ ↦
        (T ^ k) 0 0 * v 0 + (T ^ k) 0 1 * v 1 +
          ((T ^ k) 0 2 * v 2 + (T ^ k) 0 3 * v 3)) atTop (𝓝 0) := by
      simpa using ((hent 0).add (hent 1)).add ((hent 2).add (hent 3))
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc] using hsum
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have h1 : (1 : ℝ) ≤ ((T ^ k) *ᵥ v) 0 := hpow k 0
  linarith

end Section5Properties

end Papers.arxiv_2305_05341
