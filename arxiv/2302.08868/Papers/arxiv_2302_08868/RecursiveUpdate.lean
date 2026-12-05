module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Richardson Approach or
   Direct Methods? What to Apply in the Ill-Conditioned Least Squares Problem",
   arXiv:2302.08868, https://arxiv.org/abs/2302.08868. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BenIsrael
public import Papers.arxiv_2302_08868.MovingWindow
public import Papers.arxiv_2302_08868.WindowWitnesses

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Recursive Moving-Window Matrix Inversion and Coupled Parameter Updates

Formalization of Section 3 (*Recursive Parameter Calculation Algorithm*) of Alexander Stotsky,
*Richardson Approach or Direct Methods? What to Apply in the Ill-Conditioned Least Squares
Problem* (`arXiv:2302.08868`):

1. **Matrix inversion lemma**: Woodbury matrix inverse identity
   `(X + Y * W * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * (W⁻¹ + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹` over any commutative
   ring under invertibility of `X`, `W`, and `W⁻¹ + Z * X⁻¹ * Y`.
2. **Rank-two factorization of the moving-window update**: representation
   `R_k = Q_k * D * Q_kᵀ` via the `2(h + 1) × 2` regressor basis `Q_k = [φ_k  φ_{k-w}]`
   (`windowUpdateBasis`) and `2 × 2` signature matrix `D = diag(1, -1)` (`windowSignatureMatrix`),
   with `D = Dᵀ = D⁻¹` and `det D = -1`.
3. **Recursive inverse update and equivalence of the two parameter update laws**:
   gain matrix `U_k = Γ_{k-1} * Q_k` (`windowGainMatrix`), `2 × 2` Schur matrix
   `S_k = D + Q_kᵀ * Γ_{k-1} * Q_k` (`windowSchurMatrix`), propagation of positive definiteness
   from `A_w` to `A_k` (`k ≥ w`), exact determinant identity `det S_k = -1` (hence unconditional
   invertibility of `S_k` whenever `A_{k-1}` is invertible), recursive inverse update
   `Γ_k = Γ_{k-1} - U_k * S_k⁻¹ * U_kᵀ` (`windowInfoMatrix_inv_update`), and algebraic equivalence
   between direct multiplication `θ_k = Γ_k *ᵥ b_k` and the parallel update law
   `θ_k = (1 - U_k * S_k⁻¹ * Q_kᵀ) *ᵥ (θ_{k-1} + Γ_{k-1} *ᵥ d_k)`
   (`recursiveParam_eq_parallel_form`).
4. **Coupled two-loop parallel recurrence, step-invariance of `S_k`, and Newton–Schulz error
   correction**:
   inductive invariant `recursiveWindowAlgo_spec` proving `Γ_t = A_{w + t}⁻¹` and
   `A_{w + t} *ᵥ θ_t = b_{w + t}` for all `t : ℕ`, time-shift relation `Q_{k+1} = Ω * Q_k`,
   one-step and global step-invariance `S_{k+1} = S_k = S_{w+1}` across the moving window
   (`windowSchurMatrix_succ_eq`, `windowSchurMatrix_eq_initial`), quadratic residual-squaring
   bridge to `Matrix.benIsraelStep` for finite-digit error corrections, and a concrete
   instantiation on `harmonicWindowFourMat` (`h = 0`, `q = π / 3`, `w = 4`).

## Main declarations

- `Papers.arxiv_2302_08868.matrix_inversion_lemma`.
- `Papers.arxiv_2302_08868.windowUpdateBasis`,
  `Papers.arxiv_2302_08868.windowSignatureMatrix`,
  `Papers.arxiv_2302_08868.windowRankTwoUpdate_eq_mul`.
- `Papers.arxiv_2302_08868.windowGainMatrix`,
  `Papers.arxiv_2302_08868.windowSchurMatrix`,
  `Papers.arxiv_2302_08868.recursiveParamParallelStep`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_posDef_of_initial`,
  `Papers.arxiv_2302_08868.det_windowSchurMatrix_eq_neg_one`,
  `Papers.arxiv_2302_08868.isUnit_windowSchurMatrix`,
  `Papers.arxiv_2302_08868.windowInfoMatrix_inv_update`,
  `Papers.arxiv_2302_08868.recursiveParam_eq_parallel_form`.
- `Papers.arxiv_2302_08868.recursiveInverseSeq`,
  `Papers.arxiv_2302_08868.recursiveParamSeq`,
  `Papers.arxiv_2302_08868.recursiveWindowAlgo_spec`,
  `Papers.arxiv_2302_08868.windowUpdateBasis_succ_eq_mul`,
  `Papers.arxiv_2302_08868.windowSchurMatrix_succ_eq`,
  `Papers.arxiv_2302_08868.windowSchurMatrix_eq_initial`,
  `Papers.arxiv_2302_08868.recursiveInverse_benIsrael_residual_sq`,
  `Papers.arxiv_2302_08868.exists_recursiveUpdate_harmonic_witness`.

## Source correspondence

- `ifacconf_10.tex`, Section 3 (*Recursive Parameter Calculation
  Algorithm*, lines 278–322):
  - Footnote 1 (line 286): `matrix_inversion_lemma`.
  - Lines 288–294: `windowUpdateBasis`, `windowSignatureMatrix`, `windowGainMatrix`,
    `windowSchurMatrix`, `windowRankTwoUpdate_eq_mul`.
  - Equation `(7)` (`\label{gk1}`, line 289): `windowInfoMatrix_inv_update`.
  - Equations `(8)`–`(9)` (`\label{tet11}`–`\label{tet12}`, lines 300–301):
    `recursiveParamParallelStep`, `recursiveParam_eq_parallel_form`.
  - Lines 294–295 (invariance of `S` across window steps): `windowUpdateBasis_succ_eq_mul`,
    `det_windowSchurMatrix_eq_neg_one`, `isUnit_windowSchurMatrix`, `windowSchurMatrix_succ_eq`,
    `windowSchurMatrix_eq_initial`.
  - Lines 304–308 (coupled initialization and two-loop parallel update): `recursiveInverseSeq`,
    `recursiveParamSeq`, `recursiveWindowAlgo_spec`.
  - Lines 309–318 (Newton–Schulz correction for finite-digit error accumulation):
    `recursiveInverse_benIsrael_residual_sq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_08868

/-! ### 1. Matrix Inversion Lemma -/

section MatrixInversionLemma

/-- **Matrix inversion lemma** (Woodbury identity) over a commutative ring: if `X`, `W`, and
`W⁻¹ + Z * X⁻¹ * Y` are invertible matrices, then
`(X + Y * W * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * (W⁻¹ + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹`. -/
theorem matrix_inversion_lemma {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (X : Matrix n n R) (Y : Matrix n m R) (W : Matrix m m R) (Z : Matrix m n R)
    (hX : IsUnit X) (hW : IsUnit W) (hS : IsUnit (W⁻¹ + Z * X⁻¹ * Y)) :
    (X + Y * W * Z)⁻¹ = X⁻¹ - X⁻¹ * Y * (W⁻¹ + Z * X⁻¹ * Y)⁻¹ * Z * X⁻¹ :=
  Matrix.woodbury_inv_eq_sub_of_isUnit hX hW ((Matrix.isUnit_add_mul_mul_iff Y Z hX hW).mpr hS)

end MatrixInversionLemma

/-! ### 2. Rank-Two Factorization of the Moving-Window Update -/

section RankTwoFactorization

/-- Two-column update basis matrix `Q_k = [φ_k  φ_{k - w}]` of size `2(h + 1) × 2` whose columns
are the entering harmonic regressor `φ_k` and leaving harmonic regressor `φ_{k - w}`. -/
noncomputable def windowUpdateBasis (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    Matrix (Fin (2 * (h + 1))) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then harmonicRegressorVec h q k i else harmonicRegressorVec h q (k - w) i

/-- Definitional formula for `windowUpdateBasis`. -/
theorem windowUpdateBasis_def (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowUpdateBasis h q w k = Matrix.of fun i j ↦
      if j = 0 then harmonicRegressorVec h q k i else harmonicRegressorVec h q (k - w) i := by
  unfold windowUpdateBasis; rfl

/-- General entry evaluation of `windowUpdateBasis`. -/
theorem windowUpdateBasis_apply (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (i : Fin (2 * (h + 1))) (j : Fin 2) :
    windowUpdateBasis h q w k i j =
      if j = 0 then harmonicRegressorVec h q k i else harmonicRegressorVec h q (k - w) i := by
  rw [windowUpdateBasis_def]; rfl

/-- Column `0` of `windowUpdateBasis h q w k` is the entering regressor `φ_k`. -/
@[simp, grind =]
theorem windowUpdateBasis_apply_zero (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (i : Fin (2 * (h + 1))) :
    windowUpdateBasis h q w k i 0 = harmonicRegressorVec h q k i := by
  rw [windowUpdateBasis_apply]; rfl

/-- Column `1` of `windowUpdateBasis h q w k` is the leaving regressor `φ_{k - w}`. -/
@[simp, grind =]
theorem windowUpdateBasis_apply_one (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (i : Fin (2 * (h + 1))) :
    windowUpdateBasis h q w k i 1 = harmonicRegressorVec h q (k - w) i := by
  rw [windowUpdateBasis_apply]; rfl

/-- Signature matrix `D = diag(1, -1)` of size `2 × 2` weighting the rank-one addition and
rank-one downdate in the moving window. -/
noncomputable def windowSignatureMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Definitional formula for `windowSignatureMatrix`. -/
theorem windowSignatureMatrix_def :
    windowSignatureMatrix = Matrix.diagonal ![1, -1] := by
  unfold windowSignatureMatrix; rfl

/-- Entry evaluation of `windowSignatureMatrix`. -/
@[simp, grind =]
theorem windowSignatureMatrix_apply (i j : Fin 2) :
    windowSignatureMatrix i j = if i = j then (![1, -1] : Fin 2 → ℝ) i else 0 := by
  rw [windowSignatureMatrix_def, Matrix.diagonal_apply]

/-- `(0, 0)` entry of `windowSignatureMatrix`. -/
theorem windowSignatureMatrix_zero_zero : windowSignatureMatrix 0 0 = 1 := by simp

/-- `(0, 1)` entry of `windowSignatureMatrix`. -/
theorem windowSignatureMatrix_zero_one : windowSignatureMatrix 0 1 = 0 := by simp

/-- `(1, 0)` entry of `windowSignatureMatrix`. -/
theorem windowSignatureMatrix_one_zero : windowSignatureMatrix 1 0 = 0 := by simp

/-- `(1, 1)` entry of `windowSignatureMatrix`. -/
theorem windowSignatureMatrix_one_one : windowSignatureMatrix 1 1 = -1 := by simp

/-- The signature matrix `windowSignatureMatrix` is symmetric. -/
theorem windowSignatureMatrix_isSymm : windowSignatureMatrix.IsSymm := by
  rw [windowSignatureMatrix_def]
  exact Matrix.isSymm_diagonal ![1, -1]

/-- The signature matrix `windowSignatureMatrix` is an involution: `D * D = 1`. -/
theorem windowSignatureMatrix_mul_self :
    windowSignatureMatrix * windowSignatureMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The signature matrix `windowSignatureMatrix` is its own inverse: `D⁻¹ = D`. -/
theorem windowSignatureMatrix_inv :
    windowSignatureMatrix⁻¹ = windowSignatureMatrix :=
  Matrix.inv_eq_right_inv windowSignatureMatrix_mul_self

/-- The signature matrix `windowSignatureMatrix` is invertible (`IsUnit`). -/
theorem isUnit_windowSignatureMatrix : IsUnit windowSignatureMatrix :=
  isUnit_iff_exists_inv.mpr ⟨windowSignatureMatrix, windowSignatureMatrix_mul_self⟩

/-- The determinant of `windowSignatureMatrix` is `-1`. -/
theorem det_windowSignatureMatrix : windowSignatureMatrix.det = -1 := by
  rw [windowSignatureMatrix_def, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

/-- **Rank-two factorization** of the moving-window information matrix update:
`R_k = Q_k * D * Q_kᵀ`. -/
theorem windowRankTwoUpdate_eq_mul (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowRankTwoUpdate h q w k =
      windowUpdateBasis h q w k * windowSignatureMatrix * (windowUpdateBasis h q w k)ᵀ := by
  ext i₁ i₂
  rw [windowRankTwoUpdate_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    windowUpdateBasis_apply_zero, windowUpdateBasis_apply_one,
    windowSignatureMatrix_zero_zero, windowSignatureMatrix_zero_one,
    windowSignatureMatrix_one_zero, windowSignatureMatrix_one_one]
  ring

end RankTwoFactorization

/-! ### 3. Recursive Inverse Update and Equivalence of Parameter Update Forms -/

section RecursiveInverseAndParam

/-- Gain matrix `U_k = Γ * Q_k` of size `2(h + 1) × 2` in the recursive Woodbury update. -/
noncomputable def windowGainMatrix {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    Matrix (Fin (2 * (h + 1))) (Fin 2) ℝ :=
  Γ * windowUpdateBasis h q w k

/-- Definitional formula for `windowGainMatrix`. -/
theorem windowGainMatrix_def {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowGainMatrix Γ q w k = Γ * windowUpdateBasis h q w k := by
  unfold windowGainMatrix; rfl

/-- Evaluating `windowGainMatrix` at `Γ = 0` yields `0`. -/
@[simp, grind =]
theorem windowGainMatrix_zero_left {h : ℕ} (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowGainMatrix (0 : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ) q w k = 0 := by
  simp [windowGainMatrix_def]

/-- Evaluating `windowGainMatrix` at `Γ = 1` yields `windowUpdateBasis h q w k`. -/
@[simp, grind =]
theorem windowGainMatrix_one_left {h : ℕ} (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowGainMatrix (1 : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ) q w k =
      windowUpdateBasis h q w k := by
  simp [windowGainMatrix_def]

/-- Column `0` of `windowGainMatrix Γ q w k` is `Γ *ᵥ φ_k`. -/
@[simp, grind =]
theorem windowGainMatrix_apply_zero {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) (i : Fin (2 * (h + 1))) :
    windowGainMatrix Γ q w k i 0 = (Γ *ᵥ harmonicRegressorVec h q k) i := by
  simp [windowGainMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Column `1` of `windowGainMatrix Γ q w k` is `Γ *ᵥ φ_{k - w}`. -/
@[simp, grind =]
theorem windowGainMatrix_apply_one {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) (i : Fin (2 * (h + 1))) :
    windowGainMatrix Γ q w k i 1 = (Γ *ᵥ harmonicRegressorVec h q (k - w)) i := by
  simp [windowGainMatrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Capacitance / Schur matrix `S_k = D + Q_kᵀ * Γ * Q_k` of size `2 × 2` in the recursive
Woodbury inverse update. -/
noncomputable def windowSchurMatrix {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  windowSignatureMatrix + (windowUpdateBasis h q w k)ᵀ * Γ * windowUpdateBasis h q w k

/-- Definitional formula for `windowSchurMatrix`. -/
theorem windowSchurMatrix_def {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowSchurMatrix Γ q w k =
      windowSignatureMatrix + (windowUpdateBasis h q w k)ᵀ * Γ * windowUpdateBasis h q w k := by
  unfold windowSchurMatrix; rfl

/-- Evaluating `windowSchurMatrix` at `Γ = 0` yields `windowSignatureMatrix`. -/
@[simp, grind =]
theorem windowSchurMatrix_zero_left {h : ℕ} (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowSchurMatrix (0 : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ) q w k =
      windowSignatureMatrix := by
  simp [windowSchurMatrix_def]

/-- `(0, 0)` entry of `windowSchurMatrix Γ q w k`: `1 + φ_kᵀ Γ φ_k`. -/
@[simp, grind =]
theorem windowSchurMatrix_apply_zero_zero {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowSchurMatrix Γ q w k 0 0 =
      1 + dotProduct (harmonicRegressorVec h q k) (Γ *ᵥ harmonicRegressorVec h q k) := by
  rw [windowSchurMatrix_def, Matrix.add_apply, windowSignatureMatrix_zero_zero, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- `(0, 1)` entry of `windowSchurMatrix Γ q w k`: `φ_kᵀ Γ φ_{k - w}`. -/
@[simp, grind =]
theorem windowSchurMatrix_apply_zero_one {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowSchurMatrix Γ q w k 0 1 =
      dotProduct (harmonicRegressorVec h q k) (Γ *ᵥ harmonicRegressorVec h q (k - w)) := by
  rw [windowSchurMatrix_def, Matrix.add_apply, windowSignatureMatrix_zero_one, zero_add,
    Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- `(1, 0)` entry of `windowSchurMatrix Γ q w k`: `φ_{k - w}ᵀ Γ φ_k`. -/
@[simp, grind =]
theorem windowSchurMatrix_apply_one_zero {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowSchurMatrix Γ q w k 1 0 =
      dotProduct (harmonicRegressorVec h q (k - w)) (Γ *ᵥ harmonicRegressorVec h q k) := by
  rw [windowSchurMatrix_def, Matrix.add_apply, windowSignatureMatrix_one_zero, zero_add,
    Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- `(1, 1)` entry of `windowSchurMatrix Γ q w k`: `-1 + φ_{k - w}ᵀ Γ φ_{k - w}`. -/
@[simp, grind =]
theorem windowSchurMatrix_apply_one_one {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowSchurMatrix Γ q w k 1 1 =
      -1 + dotProduct (harmonicRegressorVec h q (k - w))
        (Γ *ᵥ harmonicRegressorVec h q (k - w)) := by
  rw [windowSchurMatrix_def, Matrix.add_apply, windowSignatureMatrix_one_one, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Symmetry preservation: if `Γ` is symmetric, then `windowSchurMatrix Γ q w k` is symmetric. -/
theorem windowSchurMatrix_isSymm {h : ℕ}
    {Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ} (hΓ : Γ.IsSymm)
    (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowSchurMatrix Γ q w k).IsSymm := by
  rw [windowSchurMatrix_def]
  refine windowSignatureMatrix_isSymm.add ?_
  change ((windowUpdateBasis h q w k)ᵀ * Γ * windowUpdateBasis h q w k)ᵀ =
    (windowUpdateBasis h q w k)ᵀ * Γ * windowUpdateBasis h q w k
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΓ.eq,
    Matrix.mul_assoc]

/-- Parallel parameter update step
`θ_k = (1 - U * S⁻¹ * Q_kᵀ) *ᵥ (θ_{k - 1} + Γ *ᵥ d_k)`. -/
noncomputable def recursiveParamParallelStep {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (U : Matrix (Fin (2 * (h + 1))) (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ)
    (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ)
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    Fin (2 * (h + 1)) → ℝ :=
  (1 - U * S⁻¹ * (windowUpdateBasis h q w k)ᵀ) *ᵥ
    (θ_prev + Γ *ᵥ windowRhsDiff h q y w k)

/-- Definitional formula for `recursiveParamParallelStep`. -/
theorem recursiveParamParallelStep_def {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (U : Matrix (Fin (2 * (h + 1))) (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ)
    (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ)
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    recursiveParamParallelStep Γ U S q y w k θ_prev =
      (1 - U * S⁻¹ * (windowUpdateBasis h q w k)ᵀ) *ᵥ
        (θ_prev + Γ *ᵥ windowRhsDiff h q y w k) := by
  unfold recursiveParamParallelStep; rfl

/-- With zero gain matrix `U = 0`, `recursiveParamParallelStep` simplifies to
`θ_prev + Γ *ᵥ windowRhsDiff h q y w k`. -/
@[simp, grind =]
theorem recursiveParamParallelStep_zero_gain {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ)
    (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ)
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    recursiveParamParallelStep Γ (0 : Matrix (Fin (2 * (h + 1))) (Fin 2) ℝ) S q y w k θ_prev =
      θ_prev + Γ *ᵥ windowRhsDiff h q y w k := by
  simp [recursiveParamParallelStep_def]

/-- With singular/zero Schur matrix `S = 0`, `recursiveParamParallelStep` simplifies to
`θ_prev + Γ *ᵥ windowRhsDiff h q y w k`. -/
@[simp, grind =]
theorem recursiveParamParallelStep_zero_schur_inv {h : ℕ}
    (Γ : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ)
    (U : Matrix (Fin (2 * (h + 1))) (Fin 2) ℝ)
    (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ)
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    recursiveParamParallelStep Γ U (0 : Matrix (Fin 2) (Fin 2) ℝ) q y w k θ_prev =
      θ_prev + Γ *ᵥ windowRhsDiff h q y w k := by
  simp [recursiveParamParallelStep_def]

/-- With `Γ = 0`, `recursiveParamParallelStep` applies `(1 - U * S⁻¹ * Q_kᵀ)` to `θ_prev`. -/
@[simp, grind =]
theorem recursiveParamParallelStep_zero_gamma {h : ℕ}
    (U : Matrix (Fin (2 * (h + 1))) (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ)
    (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ)
    (θ_prev : Fin (2 * (h + 1)) → ℝ) :
    recursiveParamParallelStep
        (0 : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ) U S q y w k θ_prev =
      (1 - U * S⁻¹ * (windowUpdateBasis h q w k)ᵀ) *ᵥ θ_prev := by
  simp [recursiveParamParallelStep_def]

/-- Positive definiteness of the initial moving-window information matrix `A_w` propagates to `A_k`
for every `k ≥ w` via orthogonal time-shift conjugacy `A_k = Ω * A_{k - 1} * Ωᵀ`. -/
theorem windowInfoMatrix_posDef_of_initial (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k)
    (hInit : (windowInfoMatrix h q w w).PosDef) :
    (windowInfoMatrix h q w k).PosDef := by
  induction k, hk using Nat.le_induction with
  | base => exact hInit
  | succ m hm ih =>
    rw [windowInfoMatrix_succ_eq_conj h q (by omega : w + 1 ≤ m + 1),
      show m + 1 - 1 = m by omega]
    have hstar : (windowShiftMatrix h q)ᵀ = star (windowShiftMatrix h q) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hstar]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_windowShiftMatrix h q)).mpr ih

/-- Exact determinant identity for the `2 × 2` Schur matrix: for `1 ≤ w`, `w + 1 ≤ k`, and
invertible `A_{k - 1}`, `det (D + Q_kᵀ * A_{k - 1}⁻¹ * Q_k) = -1`. -/
theorem det_windowSchurMatrix_eq_neg_one (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    (hPrev : IsUnit (windowInfoMatrix h q w (k - 1))) :
    (windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k).det = -1 := by
  set A := windowInfoMatrix h q w (k - 1)
  set Q := windowUpdateBasis h q w k
  have hD_unit : IsUnit windowSignatureMatrix.det := by
    rw [det_windowSignatureMatrix]
    exact isUnit_one.neg
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hPrev)
  have hdet_one :
      ((windowShiftMatrix h q * A * (windowShiftMatrix h q)ᵀ) * A⁻¹).det = 1 := by
    calc ((windowShiftMatrix h q * A * (windowShiftMatrix h q)ᵀ) * A⁻¹).det
        = (windowShiftMatrix h q).det * (windowShiftMatrix h q)ᵀ.det * (A.det * A⁻¹.det) := by
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; ring
      _ = (windowShiftMatrix h q * (windowShiftMatrix h q)ᵀ).det * (A * A⁻¹).det := by
          rw [← Matrix.det_mul, ← Matrix.det_mul]
      _ = 1 := by
          rw [windowShiftMatrix_mul_transpose_self, hAA, Matrix.det_one, mul_one]
  rw [windowSchurMatrix_def, Matrix.det_add_mul (Qᵀ * A⁻¹) Q hD_unit,
    windowSignatureMatrix_inv]
  have hassoc : Q * windowSignatureMatrix * (Qᵀ * A⁻¹) =
      (Q * windowSignatureMatrix * Qᵀ) * A⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, ← windowRankTwoUpdate_eq_mul, ← hAA, ← Matrix.add_mul,
    ← windowInfoMatrix_succ_eq h q hw hk, windowInfoMatrix_succ_eq_conj h q hk,
    hdet_one, det_windowSignatureMatrix, mul_one]

/-- Whenever `A_{k - 1}` is invertible (`1 ≤ w`, `w + 1 ≤ k`), the `2 × 2` Schur matrix
`windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k` is invertible. -/
theorem isUnit_windowSchurMatrix (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    (hPrev : IsUnit (windowInfoMatrix h q w (k - 1))) :
    IsUnit (windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_windowSchurMatrix_eq_neg_one h q hw hk hPrev]
  exact isUnit_one.neg

/-- **Recursive matrix inverse update**: for `1 ≤ w`, `w + 1 ≤ k`, and invertible `A_{k - 1}`,
`A_k⁻¹ = A_{k - 1}⁻¹ - U_k * S_k⁻¹ * U_kᵀ` where `U_k = A_{k - 1}⁻¹ * Q_k` and
`S_k = D + Q_kᵀ * A_{k - 1}⁻¹ * Q_k`. -/
theorem windowInfoMatrix_inv_update (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    (hPrev : IsUnit (windowInfoMatrix h q w (k - 1))) :
    (windowInfoMatrix h q w k)⁻¹ =
      (windowInfoMatrix h q w (k - 1))⁻¹ -
        windowGainMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k *
          (windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k)⁻¹ *
          (windowGainMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k)ᵀ := by
  let A := windowInfoMatrix h q w (k - 1)
  let Q := windowUpdateBasis h q w k
  have hA_eq : windowInfoMatrix h q w k = A + Q * windowSignatureMatrix * Qᵀ := by
    rw [windowInfoMatrix_succ_eq h q hw hk, windowRankTwoUpdate_eq_mul]
  have hS_unit : IsUnit (windowSignatureMatrix⁻¹ + Qᵀ * A⁻¹ * Q) := by
    rw [windowSignatureMatrix_inv, ← windowSchurMatrix_def]
    exact isUnit_windowSchurMatrix h q hw hk hPrev
  have hwood := matrix_inversion_lemma A Q windowSignatureMatrix Qᵀ
    hPrev isUnit_windowSignatureMatrix hS_unit
  rw [← hA_eq, windowSignatureMatrix_inv, ← windowSchurMatrix_def] at hwood
  have hsymm_inv : (A⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (windowInfoMatrix_isSymm h q w (k - 1)).eq]
  have hU_trans : (windowGainMatrix A⁻¹ q w k)ᵀ = Qᵀ * A⁻¹ := by
    rw [windowGainMatrix_def, Matrix.transpose_mul, hsymm_inv]
  rw [hwood, hU_trans, windowGainMatrix_def]
  change A⁻¹ - A⁻¹ * Q * (windowSchurMatrix A⁻¹ q w k)⁻¹ * Qᵀ * A⁻¹ =
    A⁻¹ - (A⁻¹ * Q) * (windowSchurMatrix A⁻¹ q w k)⁻¹ * (Qᵀ * A⁻¹)
  rw [Matrix.mul_assoc (A⁻¹ * Q * (windowSchurMatrix A⁻¹ q w k)⁻¹) Qᵀ A⁻¹]

/-- **Equivalence of the two recursive parameter update laws**: for `1 ≤ w`, `w + 1 ≤ k`, and
invertible `A_{k - 1}`, the direct product `A_k⁻¹ *ᵥ b_k` equals the parallel update step
`(1 - U_k * S_k⁻¹ * Q_kᵀ) *ᵥ (θ_{k - 1} + Γ_{k - 1} *ᵥ d_k)`. -/
theorem recursiveParam_eq_parallel_form (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ)
    {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k)
    (hPrev : IsUnit (windowInfoMatrix h q w (k - 1))) :
    let Γ_prev := (windowInfoMatrix h q w (k - 1))⁻¹
    let θ_prev := Γ_prev *ᵥ windowRhs h q y w (k - 1)
    (windowInfoMatrix h q w k)⁻¹ *ᵥ windowRhs h q y w k =
      recursiveParamParallelStep Γ_prev (windowGainMatrix Γ_prev q w k)
        (windowSchurMatrix Γ_prev q w k) q y w k θ_prev := by
  intro Γ_prev θ_prev
  have hsymm_inv : Γ_prevᵀ = Γ_prev := by
    dsimp only [Γ_prev]
    rw [Matrix.transpose_nonsing_inv, (windowInfoMatrix_isSymm h q w (k - 1)).eq]
  have hU_trans : (windowGainMatrix Γ_prev q w k)ᵀ =
      (windowUpdateBasis h q w k)ᵀ * Γ_prev := by
    rw [windowGainMatrix_def, Matrix.transpose_mul, hsymm_inv]
  rw [windowInfoMatrix_inv_update h q hw hk hPrev, windowRhs_succ_eq h q y hw hk,
    recursiveParamParallelStep_def]
  change (Γ_prev - windowGainMatrix Γ_prev q w k * (windowSchurMatrix Γ_prev q w k)⁻¹ *
      (windowGainMatrix Γ_prev q w k)ᵀ) *ᵥ
      (windowRhs h q y w (k - 1) + windowRhsDiff h q y w k) =
    (1 - windowGainMatrix Γ_prev q w k * (windowSchurMatrix Γ_prev q w k)⁻¹ *
      (windowUpdateBasis h q w k)ᵀ) *ᵥ
      (Γ_prev *ᵥ windowRhs h q y w (k - 1) + Γ_prev *ᵥ windowRhsDiff h q y w k)
  rw [← Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc (windowGainMatrix Γ_prev q w k * (windowSchurMatrix Γ_prev q w k)⁻¹),
    ← hU_trans]

end RecursiveInverseAndParam

/-! ### 4. Coupled Two-Loop Parallel Recurrence, Step-Invariance of `S`, and Error Correction -/

section CoupledRecurrenceAndInvariance

/-- Coupled recursive inverse matrix sequence `t ↦ Γ_{w + t}`, initialized at `t = 0` by
`(windowInfoMatrix h q w w)⁻¹` and updated at `t + 1` (`k = w + t + 1`) via the rank-two
Woodbury inverse update. -/
noncomputable def recursiveInverseSeq (h : ℕ) (q : Fin (h + 1) → ℝ) (w : ℕ) :
    ℕ → Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ :=
  Nat.rec (windowInfoMatrix h q w w)⁻¹ fun t Γ_prev ↦
    let k := w + t + 1
    Γ_prev - windowGainMatrix Γ_prev q w k *
      (windowSchurMatrix Γ_prev q w k)⁻¹ * (windowGainMatrix Γ_prev q w k)ᵀ

/-- Definitional formula for `recursiveInverseSeq`. -/
theorem recursiveInverseSeq_def (h : ℕ) (q : Fin (h + 1) → ℝ) (w : ℕ) :
    recursiveInverseSeq h q w =
      Nat.rec (windowInfoMatrix h q w w)⁻¹ fun t Γ_prev ↦
        let k := w + t + 1
        Γ_prev - windowGainMatrix Γ_prev q w k *
          (windowSchurMatrix Γ_prev q w k)⁻¹ * (windowGainMatrix Γ_prev q w k)ᵀ := by
  unfold recursiveInverseSeq; rfl

/-- Initial value `t = 0` of `recursiveInverseSeq`: `Γ_w = A_w⁻¹`. -/
@[simp, grind =]
theorem recursiveInverseSeq_zero (h : ℕ) (q : Fin (h + 1) → ℝ) (w : ℕ) :
    recursiveInverseSeq h q w 0 = (windowInfoMatrix h q w w)⁻¹ := by
  rw [recursiveInverseSeq_def]; rfl

/-- Successor recurrence for `recursiveInverseSeq` at step `t + 1` (`k = w + t + 1`). -/
@[simp, grind =]
theorem recursiveInverseSeq_succ (h : ℕ) (q : Fin (h + 1) → ℝ) (w t : ℕ) :
    recursiveInverseSeq h q w (t + 1) =
      let Γ_prev := recursiveInverseSeq h q w t
      let k := w + t + 1
      Γ_prev - windowGainMatrix Γ_prev q w k *
        (windowSchurMatrix Γ_prev q w k)⁻¹ * (windowGainMatrix Γ_prev q w k)ᵀ := by
  rw [recursiveInverseSeq_def]

/-- Coupled parallel parameter estimate sequence `t ↦ θ_{w + t}`, initialized at `t = 0` by
`(windowInfoMatrix h q w w)⁻¹ *ᵥ windowRhs h q y w w` and updated at `t + 1` (`k = w + t + 1`)
via `recursiveParamParallelStep`. -/
noncomputable def recursiveParamSeq (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w : ℕ) :
    ℕ → (Fin (2 * (h + 1)) → ℝ) :=
  Nat.rec ((windowInfoMatrix h q w w)⁻¹ *ᵥ windowRhs h q y w w) fun t θ_prev ↦
    let Γ_prev := recursiveInverseSeq h q w t
    let k := w + t + 1
    recursiveParamParallelStep Γ_prev
      (windowGainMatrix Γ_prev q w k)
      (windowSchurMatrix Γ_prev q w k)
      q y w k θ_prev

/-- Definitional formula for `recursiveParamSeq`. -/
theorem recursiveParamSeq_def (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w : ℕ) :
    recursiveParamSeq h q y w =
      Nat.rec ((windowInfoMatrix h q w w)⁻¹ *ᵥ windowRhs h q y w w) fun t θ_prev ↦
        let Γ_prev := recursiveInverseSeq h q w t
        let k := w + t + 1
        recursiveParamParallelStep Γ_prev
          (windowGainMatrix Γ_prev q w k)
          (windowSchurMatrix Γ_prev q w k)
          q y w k θ_prev := by
  unfold recursiveParamSeq; rfl

/-- Initial value `t = 0` of `recursiveParamSeq`: `θ_w = A_w⁻¹ *ᵥ b_w`. -/
@[simp, grind =]
theorem recursiveParamSeq_zero (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w : ℕ) :
    recursiveParamSeq h q y w 0 = (windowInfoMatrix h q w w)⁻¹ *ᵥ windowRhs h q y w w := by
  rw [recursiveParamSeq_def]; rfl

/-- Successor recurrence for `recursiveParamSeq` at step `t + 1` (`k = w + t + 1`). -/
@[simp, grind =]
theorem recursiveParamSeq_succ (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w t : ℕ) :
    recursiveParamSeq h q y w (t + 1) =
      let Γ_prev := recursiveInverseSeq h q w t
      let k := w + t + 1
      recursiveParamParallelStep Γ_prev
        (windowGainMatrix Γ_prev q w k)
        (windowSchurMatrix Γ_prev q w k)
        q y w k (recursiveParamSeq h q y w t) := by
  rw [recursiveParamSeq_def]

/-- **Correctness of the coupled two-loop parallel moving-window algorithm**: if `1 ≤ w` and the
initial information matrix `A_w` is positive definite, then for every step `t : ℕ`:
1. `recursiveInverseSeq h q w t = (windowInfoMatrix h q w (w + t))⁻¹`,
2. `windowInfoMatrix h q w (w + t) *ᵥ recursiveParamSeq h q y w t = windowRhs h q y w (w + t)`,
3. `recursiveParamSeq h q y w t = recursiveInverseSeq h q w t *ᵥ windowRhs h q y w (w + t)`. -/
theorem recursiveWindowAlgo_spec (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ)
    {w : ℕ} (hw : 1 ≤ w) (hInit : (windowInfoMatrix h q w w).PosDef) (t : ℕ) :
    recursiveInverseSeq h q w t = (windowInfoMatrix h q w (w + t))⁻¹ ∧
      windowInfoMatrix h q w (w + t) *ᵥ recursiveParamSeq h q y w t =
        windowRhs h q y w (w + t) ∧
      recursiveParamSeq h q y w t =
        recursiveInverseSeq h q w t *ᵥ windowRhs h q y w (w + t) := by
  induction t with
  | zero =>
    rw [add_zero, recursiveInverseSeq_zero, recursiveParamSeq_zero]
    refine ⟨rfl, ?_, rfl⟩
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInit.isUnit),
      Matrix.one_mulVec]
  | succ t ih =>
    rcases ih with ⟨ihΓ, _, ihθ_eq⟩
    have hsub : w + t + 1 - 1 = w + t := by omega
    have hadd : w + (t + 1) = w + t + 1 := by omega
    have hUnitPrev : IsUnit (windowInfoMatrix h q w (w + t + 1 - 1)) := by
      rw [hsub]
      exact (windowInfoMatrix_posDef_of_initial h q (Nat.le_add_right w t) hInit).isUnit
    have hUnitCurr : IsUnit (windowInfoMatrix h q w (w + (t + 1))) :=
      (windowInfoMatrix_posDef_of_initial h q (Nat.le_add_right w (t + 1)) hInit).isUnit
    have hΓ : recursiveInverseSeq h q w (t + 1) = (windowInfoMatrix h q w (w + (t + 1)))⁻¹ := by
      rw [recursiveInverseSeq_succ]; dsimp only; rw [hadd, ihΓ]
      have hupd := windowInfoMatrix_inv_update h q hw (by omega : w + 1 ≤ w + t + 1) hUnitPrev
      rw [hsub] at hupd
      rw [← hupd]
    have hθ_eq : recursiveParamSeq h q y w (t + 1) =
        recursiveInverseSeq h q w (t + 1) *ᵥ windowRhs h q y w (w + (t + 1)) := by
      rw [recursiveParamSeq_succ, hΓ]; dsimp only; rw [hadd, ihθ_eq, ihΓ]
      have hpar :=
        recursiveParam_eq_parallel_form h q y hw (by omega : w + 1 ≤ w + t + 1) hUnitPrev
      dsimp only at hpar
      rw [hsub] at hpar
      rw [← hpar]
    have hnorm : windowInfoMatrix h q w (w + (t + 1)) *ᵥ recursiveParamSeq h q y w (t + 1) =
        windowRhs h q y w (w + (t + 1)) := by
      rw [hθ_eq, hΓ, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnitCurr),
        Matrix.one_mulVec]
    exact ⟨hΓ, hnorm, hθ_eq⟩

/-- Every iterate `WithLp.toLp 2 (recursiveParamSeq h q y w t)` is the unique Euclidean
least-squares solution on the moving window `[t + 1, w + t]` whenever `1 ≤ w` and
`(windowInfoMatrix h q w w).PosDef`. -/
theorem recursiveWindowAlgo_isLeastSquaresSol (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ)
    {w : ℕ} (hw : 1 ≤ w) (hInit : (windowInfoMatrix h q w w).PosDef) (t : ℕ) :
    (windowDesignMatrix h q w (w + t)).IsLeastSquaresSol (windowTargetVec y w (w + t))
      (WithLp.toLp 2 (recursiveParamSeq h q y w t)) := by
  rw [windowLeastSquares_iff_normal_eq h q y (Nat.le_add_right w t)]
  exact (recursiveWindowAlgo_spec h q y hw hInit t).2.1

/-- Time-shift evolution of the rank-two update basis: for `w ≤ k`,
`Q_{k + 1} = Ω * Q_k`. -/
theorem windowUpdateBasis_succ_eq_mul (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    windowUpdateBasis h q w (k + 1) = windowShiftMatrix h q * windowUpdateBasis h q w k := by
  ext i j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, windowUpdateBasis_apply_zero, Matrix.mul_apply]
    change harmonicRegressorVec h q (k + 1) i =
      (windowShiftMatrix h q *ᵥ harmonicRegressorVec h q k) i
    rw [windowShiftMatrix_mulVec_harmonicRegressorVec]
  · have hsub : (k + 1) - w = (k - w) + 1 := by omega
    simp only [Fin.mk_one, Fin.isValue, windowUpdateBasis_apply_one, Matrix.mul_apply, hsub]
    change harmonicRegressorVec h q ((k - w) + 1) i =
      (windowShiftMatrix h q *ᵥ harmonicRegressorVec h q (k - w)) i
    rw [windowShiftMatrix_mulVec_harmonicRegressorVec]

private lemma conj_inv_eq_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {U A : Matrix n n R} (hU : IsUnit U) (hA : IsUnit A) :
    (U * A * U⁻¹)⁻¹ = U * A⁻¹ * U⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hU_inv := Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hU_inv' := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU)
  have hA_inv := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  calc (U * A * U⁻¹) * (U * A⁻¹ * U⁻¹)
      = U * A * (U⁻¹ * U) * A⁻¹ * U⁻¹ := by simp only [Matrix.mul_assoc]
    _ = U * (A * A⁻¹) * U⁻¹ := by rw [hU_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA_inv, Matrix.mul_one, hU_inv']

/-- **Step-invariance of the `2 × 2` Schur matrix** across the moving window: for `w + 1 ≤ k`
and invertible `A_{k - 1}`,
`windowSchurMatrix (windowInfoMatrix h q w k)⁻¹ q w (k + 1) =`
`  windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k`. -/
theorem windowSchurMatrix_succ_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w + 1 ≤ k)
    (hPrev : IsUnit (windowInfoMatrix h q w (k - 1))) :
    windowSchurMatrix (windowInfoMatrix h q w k)⁻¹ q w (k + 1) =
      windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k := by
  set Ω := windowShiftMatrix h q
  set A_prev := windowInfoMatrix h q w (k - 1)
  have hΩ_inv : Ω⁻¹ = Ωᵀ := Matrix.inv_eq_right_inv (windowShiftMatrix_mul_transpose_self h q)
  have hA_inv : (windowInfoMatrix h q w k)⁻¹ = Ω * A_prev⁻¹ * Ωᵀ := by
    rw [windowInfoMatrix_succ_eq_conj h q hk, ← hΩ_inv]
    exact conj_inv_eq_of_isUnit (isUnit_windowShiftMatrix h q) hPrev
  have hQ_succ : windowUpdateBasis h q w (k + 1) = Ω * windowUpdateBasis h q w k :=
    windowUpdateBasis_succ_eq_mul h q (by omega : w ≤ k)
  rw [windowSchurMatrix_def, windowSchurMatrix_def, hQ_succ, hA_inv]
  congr 1
  calc (Ω * windowUpdateBasis h q w k)ᵀ * (Ω * A_prev⁻¹ * Ωᵀ) * (Ω * windowUpdateBasis h q w k)
      = (windowUpdateBasis h q w k)ᵀ * (Ωᵀ * Ω) * A_prev⁻¹ * (Ωᵀ * Ω) *
          windowUpdateBasis h q w k := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (windowUpdateBasis h q w k)ᵀ * A_prev⁻¹ * windowUpdateBasis h q w k := by
          rw [windowShiftMatrix_transpose_mul_self h q, Matrix.mul_one, Matrix.mul_one]

private lemma isUnit_windowInfoMatrix_of_initial (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w m : ℕ} (hm : w ≤ m)
    (hInit : IsUnit (windowInfoMatrix h q w w)) :
    IsUnit (windowInfoMatrix h q w m) := by
  induction m, hm using Nat.le_induction with
  | base => exact hInit
  | succ r hr ih =>
    rw [windowInfoMatrix_succ_eq_conj h q (by omega : w + 1 ≤ r + 1),
      show r + 1 - 1 = r by omega]
    have hΩT : IsUnit (windowShiftMatrix h q)ᵀ :=
      isUnit_iff_exists_inv.mpr ⟨windowShiftMatrix h q, windowShiftMatrix_transpose_mul_self h q⟩
    exact ((isUnit_windowShiftMatrix h q).mul ih).mul hΩT

/-- **Global step-invariance of the `2 × 2` Schur matrix** across a moving window of fixed size
`w`: for `w + 1 ≤ k` and invertible initial matrix `A_w`,
`windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k =`
`  windowSchurMatrix (windowInfoMatrix h q w w)⁻¹ q w (w + 1)`. -/
theorem windowSchurMatrix_eq_initial (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w + 1 ≤ k)
    (hInit : IsUnit (windowInfoMatrix h q w w)) :
    windowSchurMatrix (windowInfoMatrix h q w (k - 1))⁻¹ q w k =
      windowSchurMatrix (windowInfoMatrix h q w w)⁻¹ q w (w + 1) := by
  induction k, hk using Nat.le_induction with
  | base => rw [Nat.add_sub_cancel]
  | succ m hm ih =>
    have hPrev : IsUnit (windowInfoMatrix h q w (m - 1)) :=
      isUnit_windowInfoMatrix_of_initial h q (by omega) hInit
    rw [Nat.add_sub_cancel, windowSchurMatrix_succ_eq h q hm hPrev, ih]

/-- **Newton–Schulz residual squaring for inverse error correction**: applying one
Ben-Israel–Cohen Newton–Schulz step `Matrix.benIsraelStep (windowInfoMatrix h q w k) Γ_hat`
to a finite-digit approximate inverse `Γ_hat` squares the inversion residual
`1 - windowInfoMatrix h q w k * Γ_hat`. -/
theorem recursiveInverse_benIsrael_residual_sq (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (Γ_hat : Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ) :
    1 - windowInfoMatrix h q w k * Matrix.benIsraelStep (windowInfoMatrix h q w k) Γ_hat =
      (1 - windowInfoMatrix h q w k * Γ_hat) ^ 2 :=
  Matrix.one_sub_mul_benIsraelStep (windowInfoMatrix h q w k) Γ_hat

/-- **Concrete harmonic moving-window witness** (`h = 0`, `q = π / 3`, `w = 4`): instantiating the
coupled recursive algorithm on `harmonicWindowFourMat` (`A_4`) verifies `det S_5 = -1`,
step-invariance `S_6 = S_5`, exact inverse tracking `recursiveInverseSeq 0 q 4 1 = A_5⁻¹`,
and exact normal-equation satisfaction `A_5 *ᵥ recursiveParamSeq 0 q y 4 1 = b_5` for every signal
`y : ℕ → ℝ`. -/
theorem exists_recursiveUpdate_harmonic_witness :
    let q : Fin 1 → ℝ := fun _ ↦ Real.pi / 3
    (windowInfoMatrix 0 q 4 4).PosDef ∧
      windowInfoMatrix 0 q 4 4 = harmonicWindowFourMat ∧
      (windowSchurMatrix (windowInfoMatrix 0 q 4 4)⁻¹ q 4 5).det = -1 ∧
      windowSchurMatrix (windowInfoMatrix 0 q 4 5)⁻¹ q 4 6 =
        windowSchurMatrix (windowInfoMatrix 0 q 4 4)⁻¹ q 4 5 ∧
      recursiveInverseSeq 0 q 4 1 = (windowInfoMatrix 0 q 4 5)⁻¹ ∧
      ∀ y : ℕ → ℝ,
        windowInfoMatrix 0 q 4 5 *ᵥ recursiveParamSeq 0 q y 4 1 = windowRhs 0 q y 4 5 := by
  intro q
  have h51 : (5 : ℕ) - 1 = 4 := rfl
  have h41 : (4 : ℕ) + 1 = 5 := rfl
  have h51' : (5 : ℕ) + 1 = 6 := rfl
  have hA4_eq : windowInfoMatrix 0 q 4 4 = harmonicWindowFourMat :=
    windowInfoMatrix_pi_div_three_four_eq
  have hInit : (windowInfoMatrix 0 q 4 4).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm 0 q 4 4)) fun x hx ↦ ?_
    have hpos := harmonicWindowFourMat_posDef.dotProduct_mulVec_pos hx
    simpa only [q, windowInfoMatrix_pi_div_three_four_eq] using hpos
  have hUnit4 : IsUnit (windowInfoMatrix 0 q 4 (5 - 1)) := by rw [h51]; exact hInit.isUnit
  have hdet5 : (windowSchurMatrix (windowInfoMatrix 0 q 4 4)⁻¹ q 4 5).det = -1 := by
    have h := det_windowSchurMatrix_eq_neg_one 0 q (by omega : 1 ≤ 4) (by omega : 4 + 1 ≤ 5) hUnit4
    rwa [h51] at h
  have hS6 : windowSchurMatrix (windowInfoMatrix 0 q 4 5)⁻¹ q 4 6 =
      windowSchurMatrix (windowInfoMatrix 0 q 4 4)⁻¹ q 4 5 := by
    have h := windowSchurMatrix_succ_eq 0 q (by omega : 4 + 1 ≤ 5) hUnit4
    rwa [h51, h51'] at h
  have hΓ1 : recursiveInverseSeq 0 q 4 1 = (windowInfoMatrix 0 q 4 5)⁻¹ := by
    have h := (recursiveWindowAlgo_spec 0 q (fun _ ↦ 0) (by omega : 1 ≤ 4) hInit 1).1
    rwa [h41] at h
  have hθ1 : ∀ y : ℕ → ℝ,
      windowInfoMatrix 0 q 4 5 *ᵥ recursiveParamSeq 0 q y 4 1 = windowRhs 0 q y 4 5 := by
    intro y
    have h := (recursiveWindowAlgo_spec 0 q y (by omega : 1 ≤ 4) hInit 1).2.1
    rwa [h41] at h
  exact ⟨hInit, hA4_eq, hdet5, hS6, hΓ1, hθ1⟩

end CoupledRecurrenceAndInvariance

end Papers.arxiv_2302_08868

end
