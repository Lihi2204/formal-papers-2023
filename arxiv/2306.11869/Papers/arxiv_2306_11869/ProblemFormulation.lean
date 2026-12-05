module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaerdan Shataer, Amos S. Lawless, Nancy K.
   Nichols, "The Conditioning of Hybrid Variational Data Assimilation", arXiv:2306.11869,
   https://arxiv.org/abs/2306.11869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Order.Filter.Extr
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-! # Hybrid 4D-Var Problem Formulation, Hessians, and CVT

This module formalizes Section 2 of Shaerdan Shataer, Amos S. Lawless, and
Nancy K. Nichols, *"The Conditioning of Hybrid Variational Data Assimilation"* (`arXiv:2306.11869`).

## Main declarations

* `toQuadraticForm'_nonneg`, `toQuadraticForm'_pos`, `toQuadraticForm'_one`,
  `toQuadraticForm'_transpose_mul_mul`, `toQuadraticForm'_sum`, `toQuadraticForm'_sub_eq`:
  matrix quadratic-form API lemmas on Mathlib/TauCeti `Matrix.toQuadraticForm'`.
* `hybridCov`: the hybrid background error covariance `B = (1 - β) B₀ + β P_f`, with symmetry,
  positive semidefiniteness for `β ∈ [0, 1]`, and positive definiteness for `β ∈ [0, 1)`.
* `composeModel`, `fourDVarCost`: nonlinear model propagation `ℳ_{i,0}`
  and the nonlinear 4D-Var cost function `𝒥(x₀)` (`\label{4d-var}`, Problem 1 `\label{Problem 1}`).
* `composeLinearModel`, `incrementalFourDVarCost`: tangent linear model propagator `M_{i,0}` and
  the incremental 4D-Var cost function `𝒥(δx₀^k)`.
* `stackedObsOp`, `blockDiagObsCov`: the general stacked observation operator `Ĥ` and
  block-diagonal observation error covariance `R̂`, together with the
  block-diagonal inverse and Gramian decomposition `Ĥᵀ R̂⁻¹ Ĥ = ∑ᵢ (Hᵢ M_{i,0})ᵀ Rᵢ⁻¹ Hᵢ M_{i,0}`.
* `hessian4D`, `hessian3D`, `incrementalFourDVarCost_eq_quadratic`, `isMin_incrementalFourDVarCost`:
  the unpreconditioned Hybrid 4D-Var Hessian `S_{4D}` and Hybrid
  3D-Var Hessian `S_{3D}`, exact quadratic expansion, and unique global
  variational optimality `δx_a = S_{4D}⁻¹ g`.
* `cvtTransform`, `cvtIncrementalCost`, `hessianP4D`, `isMin_cvtIncrementalCost`: the Control
  Variable Transformation `U_h = [√(1 - β) U  √β X_f]`, factorization `U_h U_hᵀ = B`,
  preconditioned incremental cost `J(δv₀^k)` (Eq. (20)), preconditioned Hessian
  `S_{P4D} = I_{n+m} + U_hᵀ K U_h`, and unique global variational optimality.

## Source correspondence

* Problem 1, Eq. `(\ref{4d-var})`, Eq. `(\ref{forward 1})`: `composeModel`,
  `fourDVarCost`, `fourDVarCost_nonneg`, `fourDVarCost_zero`.
* Eq. `(\ref{incremental cost function})`: `composeLinearModel`, `incrementalFourDVarCost`,
  `incrementalFourDVarCost_nonneg`, `incrementalFourDVarCost_zero`.
* Notation 1, Eq. `(\ref{Hessian formula})`, Eq. `(\ref{Hessian 3dvar})`:
  `stackedObsOp`, `blockDiagObsCov`, `stackedObsOp_transpose_mul_inv_mul`, `hessian4D`,
  `hessian3D`, `hessian4D_eq_sum`, `hessian4D_zero_eq_hessian3D`,
  `incrementalFourDVarCost_zero_data_eq_hessian4D`, `incrementalFourDVarCost_eq_quadratic`,
  `isMin_incrementalFourDVarCost`.
* Control Variable Transformation (Section 2.2, Eq. (20)): `cvtTransform`,
  `cvtTransform_mul_transpose`, `cvtIncrementalCost`, `cvtIncrementalCost_nonneg`, `hessianP4D`,
  `hessianP4D_posDef`, `hessianP4D_obsGramian_posDef`, `cvtIncrementalCost_eq_quadratic`,
  `cvtIncrementalCost_zero_data_eq_hessianP4D`, `isMin_cvtIncrementalCost`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_11869

open Matrix

section QuadraticFormHelpers

/-- The quadratic form induced by a positive semidefinite real matrix is nonnegative. -/
theorem toQuadraticForm'_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : ι → ℝ) :
    0 ≤ M.toQuadraticForm' v := by
  rw [Matrix.toQuadraticForm'_apply]
  simpa [star_trivial] using hM.dotProduct_mulVec_nonneg v

/-- The quadratic form induced by a positive definite real matrix is strictly positive at any
nonzero vector. -/
theorem toQuadraticForm'_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < M.toQuadraticForm' v :=
  hM.toQuadraticForm' v hv

/-- With the identity matrix, `(1 : Matrix ι ι ℝ).toQuadraticForm' v` is `v ⬝ᵥ v`. -/
theorem toQuadraticForm'_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    (1 : Matrix ι ι ℝ).toQuadraticForm' v = v ⬝ᵥ v := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.one_mulVec]

/-- Pulling a linear map out of a matrix quadratic form:
`(Aᵀ * M * A).toQuadraticForm' v = M.toQuadraticForm' (A *ᵥ v)`. -/
theorem toQuadraticForm'_transpose_mul_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    (Aᵀ * M * A).toQuadraticForm' v = M.toQuadraticForm' (A *ᵥ v) := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Finite additivity of `Matrix.toQuadraticForm'` over a sum of matrices. -/
theorem toQuadraticForm'_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (F : κ → Matrix ι ι ℝ) (v : ι → ℝ) :
    (∑ i ∈ s, F i).toQuadraticForm' v = ∑ i ∈ s, (F i).toQuadraticForm' v := by
  simp [Matrix.toQuadraticForm'_apply, sum_mulVec, dotProduct_sum]

/-- Expansion of `M.toQuadraticForm' (x - b)` for a Hermitian (symmetric) real matrix `M`. -/
theorem toQuadraticForm'_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x b : ι → ℝ) :
    M.toQuadraticForm' (x - b) =
      M.toQuadraticForm' x - 2 * (x ⬝ᵥ (M *ᵥ b)) + M.toQuadraticForm' b := by
  have hsym : Mᵀ = M := (Matrix.conjTranspose_eq_transpose_of_trivial M).symm.trans hM
  have hcross : b ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ b) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  simp only [Matrix.toQuadraticForm'_apply, mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]
  ring

end QuadraticFormHelpers

section HybridCovariance

/-- The hybrid background error covariance matrix `B = (1 - β) B₀ + β P_f` combining a
climatological covariance `B₀` and an ensemble covariance `P_f` with weight `β ∈ ℝ`. -/
@[expose] def hybridCov {n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - β) • B₀ + β • Pf

/-- Unfolding lemma for `hybridCov`. -/
theorem hybridCov_def {n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    hybridCov B₀ Pf β = (1 - β) • B₀ + β • Pf :=
  rfl

/-- At `β = 0`, the hybrid covariance reduces to the climatological covariance `B₀`. -/
@[simp]
theorem hybridCov_zero {n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) :
    hybridCov B₀ Pf 0 = B₀ := by
  simp [hybridCov]

/-- At `β = 1`, the hybrid covariance reduces to the ensemble covariance `P_f`. -/
@[simp]
theorem hybridCov_one {n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) :
    hybridCov B₀ Pf 1 = Pf := by
  simp [hybridCov]

/-- A real linear combination of Hermitian (symmetric) matrices is Hermitian. -/
theorem hybridCov_isHermitian {n : ℕ} {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.IsHermitian) (hPf : Pf.IsHermitian) (β : ℝ) :
    (hybridCov B₀ Pf β).IsHermitian :=
  (IsSelfAdjoint.smul (star_trivial (1 - β)) hB₀).add
    (IsSelfAdjoint.smul (star_trivial β) hPf)

/-- For `0 ≤ β ≤ 1`, a convex combination of positive semidefinite matrices is positive
semidefinite. -/
theorem hybridCov_posSemidef {n : ℕ} {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosSemidef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (hybridCov B₀ Pf β).PosSemidef :=
  (hB₀.smul (sub_nonneg.mpr hβ₁)).add (hPf.smul hβ₀)

/-- For `0 ≤ β < 1`, if `B₀` is positive definite and `P_f` is positive semidefinite, then
`B = (1 - β) B₀ + β P_f` is positive definite. -/
theorem hybridCov_posDef {n : ℕ} {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    (hybridCov B₀ Pf β).PosDef :=
  (hB₀.smul (sub_pos.mpr hβ₁)).add_posSemidef (hPf.smul hβ₀)

end HybridCovariance

section CostFunctions

/-- Recursive composition `ℳ_{i,0} = ℳ_{i,i-1} ∘ ⋯ ∘ ℳ_{1,0}` of nonlinear step-to-step forward
models, with `composeModel M 0 = id`. -/
def composeModel {n : ℕ} (M : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) :
    ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0 => id
  | i + 1 => M (i + 1) ∘ composeModel M i

/-- At index `0`, `composeModel M 0` is the identity map. -/
@[simp]
theorem composeModel_zero {n : ℕ} (M : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) :
    composeModel M 0 = id := by
  rfl

/-- Step recurrence `ℳ_{i+1,0} = ℳ_{i+1,i} ∘ ℳ_{i,0}`. -/
@[simp]
theorem composeModel_succ {n : ℕ} (M : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (i : ℕ) :
    composeModel M (i + 1) = M (i + 1) ∘ composeModel M i := by
  rfl

/-- The nonlinear 4D-Var cost function (`\label{4d-var}`, Problem 1 `\label{Problem 1}`):
`𝒥(x₀) = (1/2) ‖x₀ - x^b‖_{B⁻¹}² + (1/2) ∑_{i=0}^N ‖yᵢ - ℋᵢ(ℳ_{i,0}(x₀))‖_{Rᵢ⁻¹}²`. -/
noncomputable def fourDVarCost {N n p : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) (xb : Fin n → ℝ)
    (y : Fin (N + 1) → (Fin p → ℝ)) (H : Fin (N + 1) → (Fin n → ℝ) → (Fin p → ℝ))
    (M : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * B⁻¹.toQuadraticForm' (x₀ - xb) +
    (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
      (R i)⁻¹.toQuadraticForm' (y i - H i (composeModel M i.1 x₀))

/-- Unfolding lemma for `fourDVarCost`. -/
theorem fourDVarCost_def {N n p : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) (xb : Fin n → ℝ)
    (y : Fin (N + 1) → (Fin p → ℝ)) (H : Fin (N + 1) → (Fin n → ℝ) → (Fin p → ℝ))
    (M : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    fourDVarCost B R xb y H M x₀ =
      (1 / 2 : ℝ) * B⁻¹.toQuadraticForm' (x₀ - xb) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
          (R i)⁻¹.toQuadraticForm' (y i - H i (composeModel M i.1 x₀)) := by
  rfl

/-- Nonnegativity of the nonlinear 4D-Var cost function when `B` and each `Rᵢ` are positive
definite. -/
theorem fourDVarCost_nonneg {N n p : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (xb : Fin n → ℝ) (y : Fin (N + 1) → (Fin p → ℝ))
    (H : Fin (N + 1) → (Fin n → ℝ) → (Fin p → ℝ))
    (M : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    0 ≤ fourDVarCost B R xb y H M x₀ :=
  add_nonneg (mul_nonneg (by norm_num) (hB.inv.toQuadraticForm'.nonneg _))
    (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ (hR i).inv.toQuadraticForm'.nonneg _))

/-- Specializing `fourDVarCost` to `N = 0` yields the nonlinear 3D-Var cost function. -/
theorem fourDVarCost_zero {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin 1 → Matrix (Fin p) (Fin p) ℝ) (xb : Fin n → ℝ)
    (y : Fin 1 → (Fin p → ℝ)) (H : Fin 1 → (Fin n → ℝ) → (Fin p → ℝ))
    (M : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    fourDVarCost B R xb y H M x₀ =
      (1 / 2 : ℝ) * B⁻¹.toQuadraticForm' (x₀ - xb) +
        (1 / 2 : ℝ) * (R 0)⁻¹.toQuadraticForm' (y 0 - H 0 x₀) := by
  simp [fourDVarCost]

/-- Recursive matrix product `M_{i,0} = ∏_{j=1}^i M_j` of tangent linear models, with
`composeLinearModel M 0 = 1`. -/
def composeLinearModel {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | i + 1 => M (i + 1) * composeLinearModel M i

/-- At index `0`, `composeLinearModel M 0` is the identity matrix. -/
@[simp]
theorem composeLinearModel_zero {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    composeLinearModel M 0 = 1 := by
  rfl

/-- Step recurrence `M_{i+1,0} = M_{i+1} M_{i,0}`. -/
@[simp]
theorem composeLinearModel_succ {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    composeLinearModel M (i + 1) = M (i + 1) * composeLinearModel M i := by
  rfl

/-- The incremental 4D-Var quadratic cost function:
`𝒥(δx₀^k) = (1/2) ‖δx₀^k - δx_b^k‖_{B⁻¹}² + (1/2) ∑_{i=0}^N ‖dᵢ^k - Hᵢ M_{i,0} δx₀^k‖_{Rᵢ⁻¹}²`. -/
noncomputable def incrementalFourDVarCost {N n p : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) (δxb : Fin n → ℝ)
    (d : Fin (N + 1) → (Fin p → ℝ)) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δx₀ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * B⁻¹.toQuadraticForm' (δx₀ - δxb) +
    (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
      (R i)⁻¹.toQuadraticForm' (d i - H i *ᵥ (composeLinearModel M i.1 *ᵥ δx₀))

/-- Unfolding lemma for `incrementalFourDVarCost`. -/
theorem incrementalFourDVarCost_def {N n p : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) (δxb : Fin n → ℝ)
    (d : Fin (N + 1) → (Fin p → ℝ)) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δx₀ : Fin n → ℝ) :
    incrementalFourDVarCost B R δxb d H M δx₀ =
      (1 / 2 : ℝ) * B⁻¹.toQuadraticForm' (δx₀ - δxb) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
          (R i)⁻¹.toQuadraticForm' (d i - H i *ᵥ (composeLinearModel M i.1 *ᵥ δx₀)) := by
  rfl

/-- Nonnegativity of the incremental 4D-Var cost function when `B` and each `Rᵢ` are positive
definite. -/
theorem incrementalFourDVarCost_nonneg {N n p : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (δxb : Fin n → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δx₀ : Fin n → ℝ) :
    0 ≤ incrementalFourDVarCost B R δxb d H M δx₀ :=
  add_nonneg (mul_nonneg (by norm_num) (hB.inv.toQuadraticForm'.nonneg _))
    (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ (hR i).inv.toQuadraticForm'.nonneg _))

/-- Specializing `incrementalFourDVarCost` to `N = 0` yields the incremental 3D-Var cost. -/
theorem incrementalFourDVarCost_zero {n p : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin 1 → Matrix (Fin p) (Fin p) ℝ) (δxb : Fin n → ℝ)
    (d : Fin 1 → (Fin p → ℝ)) (H : Fin 1 → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δx₀ : Fin n → ℝ) :
    incrementalFourDVarCost B R δxb d H M δx₀ =
      (1 / 2 : ℝ) * B⁻¹.toQuadraticForm' (δx₀ - δxb) +
        (1 / 2 : ℝ) * (R 0)⁻¹.toQuadraticForm' (d 0 - H 0 *ᵥ δx₀) := by
  simp [incrementalFourDVarCost]

end CostFunctions

section StackedOperators

/-- The general stacked observation operator `Ĥ = [H₀ᵀ, (H₁ M_{1,0})ᵀ, ..., (H_N M_{N,0})ᵀ]ᵀ`
of size `(N + 1) p × n`. -/
def stackedObsOp {N p n : ℕ} (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (N + 1) × Fin p) (Fin n) ℝ :=
  Matrix.of fun ⟨i, r⟩ c ↦ (H i * M0 i) r c

/-- Entrywise evaluation of `stackedObsOp`. -/
@[simp]
theorem stackedObsOp_apply {N p n : ℕ} (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ) (i : Fin (N + 1)) (r : Fin p) (c : Fin n) :
    stackedObsOp H M0 (i, r) c = (H i * M0 i) r c := by
  rfl

/-- The block-diagonal observation error covariance matrix `R̂ = diag(R₀, R₁, ..., R_N)` of size
`(N + 1) p × (N + 1) p`, obtained from `Matrix.blockDiagonal R` by
reindexing `Fin p × Fin (N + 1) ≃ Fin (N + 1) × Fin p`. -/
def blockDiagObsCov {N p : ℕ} (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (N + 1) × Fin p) (Fin (N + 1) × Fin p) ℝ :=
  (Matrix.blockDiagonal R).reindex (Equiv.prodComm (Fin p) (Fin (N + 1)))
    (Equiv.prodComm (Fin p) (Fin (N + 1)))

/-- Entrywise evaluation of `blockDiagObsCov`. -/
theorem blockDiagObsCov_apply {N p : ℕ} (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin (N + 1)) (r s : Fin p) :
    blockDiagObsCov R (i, r) (j, s) = if i = j then R i r s else 0 := by
  rfl

/-- Diagonal block evaluation of `blockDiagObsCov`. -/
@[simp]
theorem blockDiagObsCov_apply_eq {N p : ℕ} (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ)
    (i : Fin (N + 1)) (r s : Fin p) : blockDiagObsCov R (i, r) (i, s) = R i r s := by
  simp [blockDiagObsCov_apply]

/-- Off-diagonal block evaluation of `blockDiagObsCov`. -/
theorem blockDiagObsCov_apply_ne {N p : ℕ} (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ)
    {i j : Fin (N + 1)} (hij : i ≠ j) (r s : Fin p) :
    blockDiagObsCov R (i, r) (j, s) = 0 := by
  simp [blockDiagObsCov_apply, hij]

/-- The block-diagonal matrix of identity blocks is the identity matrix. -/
@[simp]
theorem blockDiagObsCov_one (N p : ℕ) :
    blockDiagObsCov (fun _ : Fin (N + 1) ↦ (1 : Matrix (Fin p) (Fin p) ℝ)) = 1 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply]
  · simp [blockDiagObsCov_apply, hij]

/-- Multiplication of block-diagonal observation covariance matrices acts blockwise. -/
theorem blockDiagObsCov_mul {N p : ℕ} (R S : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) :
    blockDiagObsCov R * blockDiagObsCov S = blockDiagObsCov (fun i ↦ R i * S i) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagObsCov_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The quadratic form of `blockDiagObsCov R` decomposes as the sum of the block quadratic
forms. -/
theorem blockDiagObsCov_toQuadraticForm' {N p : ℕ}
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) (v : Fin (N + 1) × Fin p → ℝ) :
    (blockDiagObsCov R).toQuadraticForm' v =
      ∑ i : Fin (N + 1), (R i).toQuadraticForm' (fun r ↦ v (i, r)) := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, mulVec, Fintype.sum_prod_type,
    blockDiagObsCov_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ congrArg (v (i, r) * ·) ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- If every block `Rᵢ` is positive definite, then `R̂ = blockDiagObsCov R` is positive definite. -/
theorem blockDiagObsCov_posDef {N p : ℕ}
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    (blockDiagObsCov R).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [Matrix.transpose_apply, blockDiagObsCov_apply]
    by_cases hij : i = j
    · subst hij
      have hsym : (R i)ᵀ = R i :=
        (Matrix.conjTranspose_eq_transpose_of_trivial (R i)).symm.trans (hR i).isHermitian
      simpa using congrFun (congrFun hsym r) s
    · simp [hij, Ne.symm hij]
  · intro v hv
    have hquad : v ⬝ᵥ (blockDiagObsCov R *ᵥ v) =
        ∑ i : Fin (N + 1), (R i).toQuadraticForm' (fun r ↦ v (i, r)) := by
      rw [← Matrix.toQuadraticForm'_apply, blockDiagObsCov_toQuadraticForm']
    rw [star_trivial, hquad]
    obtain ⟨⟨i₀, r₀⟩, hv₀⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos' (fun i _ ↦ toQuadraticForm'_nonneg (hR i).posSemidef _) ?_
    exact ⟨i₀, Finset.mem_univ i₀,
      toQuadraticForm'_pos (hR i₀) (fun hzero ↦ hv₀ (congrFun hzero r₀))⟩

/-- The inverse of a positive definite block-diagonal matrix `R̂ = diag(R₀, ..., R_N)` is the
block-diagonal matrix `diag(R₀⁻¹, ..., R_N⁻¹)`. -/
theorem blockDiagObsCov_inv {N p : ℕ}
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    (blockDiagObsCov R)⁻¹ = blockDiagObsCov (fun i ↦ (R i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [blockDiagObsCov_mul]
  have hblocks : (fun i ↦ R i * (R i)⁻¹) = fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext i r s
    rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hR i).isUnit)]
  rw [hblocks, blockDiagObsCov_one]

/-- Block Gramian identity:
`Ĥᵀ R̂⁻¹ Ĥ = ∑_{i=0}^N (Hᵢ M_{i,0})ᵀ Rᵢ⁻¹ (Hᵢ M_{i,0})`. -/
theorem stackedObsOp_transpose_mul_inv_mul {N p n : ℕ}
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    (stackedObsOp H M0)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M0 =
      ∑ i : Fin (N + 1), (H i * M0 i)ᵀ * (R i)⁻¹ * (H i * M0 i) := by
  rw [blockDiagObsCov_inv hR]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    stackedObsOp_apply, blockDiagObsCov_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ congrArg (· * _) ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The observation Gramian `Ĥᵀ R̂⁻¹ Ĥ` is positive semidefinite whenever each `Rᵢ` is positive
definite. -/
theorem obsGramian_posSemidef {N p n : ℕ}
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    ((stackedObsOp H M0)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M0).PosSemidef := by
  have h := (blockDiagObsCov_posDef hR).inv.posSemidef.conjTranspose_mul_mul_same
    (stackedObsOp H M0)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

end StackedOperators

section UnpreconditionedHessians

/-- The unpreconditioned Hybrid 4D-Var Hessian matrix:
`S_{4D} = ((1 - β) B₀ + β P_f)⁻¹ + Ĥᵀ R̂⁻¹ Ĥ`. -/
@[expose] noncomputable def hessian4D {N p n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (hybridCov B₀ Pf β)⁻¹ +
    (stackedObsOp H M0)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M0

/-- Unfolding lemma for `hessian4D`. -/
theorem hessian4D_def {N p n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) :
    hessian4D B₀ Pf β H M0 R = (hybridCov B₀ Pf β)⁻¹ +
      (stackedObsOp H M0)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M0 :=
  rfl

/-- The unpreconditioned Hybrid 3D-Var Hessian matrix:
`S_{3D} = ((1 - β) B₀ + β P_f)⁻¹ + H₀ᵀ R₀⁻¹ H₀`. -/
@[expose] noncomputable def hessian3D {p n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (H₀ : Matrix (Fin p) (Fin n) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hybridCov B₀ Pf β)⁻¹ + H₀ᵀ * R₀⁻¹ * H₀

/-- Unfolding lemma for `hessian3D`. -/
theorem hessian3D_def {p n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (H₀ : Matrix (Fin p) (Fin n) ℝ) (R₀ : Matrix (Fin p) (Fin p) ℝ) :
    hessian3D B₀ Pf β H₀ R₀ = (hybridCov B₀ Pf β)⁻¹ + H₀ᵀ * R₀⁻¹ * H₀ :=
  rfl

/-- Expanded sum formula for the Hybrid 4D-Var Hessian:
`S_{4D} = ((1 - β) B₀ + β P_f)⁻¹ + ∑_{i=0}^N (Hᵢ M_{i,0})ᵀ Rᵢ⁻¹ (Hᵢ M_{i,0})`. -/
theorem hessian4D_eq_sum {N p n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    hessian4D B₀ Pf β H M0 R =
      (hybridCov B₀ Pf β)⁻¹ + ∑ i : Fin (N + 1), (H i * M0 i)ᵀ * (R i)⁻¹ * (H i * M0 i) := by
  rw [hessian4D, stackedObsOp_transpose_mul_inv_mul H M0 hR]

/-- For `0 ≤ β < 1`, if `B₀` and every `Rᵢ` are positive definite and `P_f` is positive
semidefinite, then `S_{4D}` is positive definite. -/
theorem hessian4D_posDef {N p n : ℕ} {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    (hessian4D B₀ Pf β H M0 R).PosDef :=
  (hybridCov_posDef hB₀ hPf hβ₀ hβ₁).inv.add_posSemidef (obsGramian_posSemidef H M0 hR)

/-- For `0 ≤ β < 1`, if `B₀` and `R₀` are positive definite and `P_f` is positive semidefinite,
then `S_{3D}` is positive definite. -/
theorem hessian3D_posDef {p n : ℕ} {B₀ Pf : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (H₀ : Matrix (Fin p) (Fin n) ℝ) {R₀ : Matrix (Fin p) (Fin p) ℝ} (hR₀ : R₀.PosDef) :
    (hessian3D B₀ Pf β H₀ R₀).PosDef := by
  have hobs : (H₀ᵀ * R₀⁻¹ * H₀).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR₀.inv.posSemidef.conjTranspose_mul_mul_same H₀
  exact (hybridCov_posDef hB₀ hPf hβ₀ hβ₁).inv.add_posSemidef hobs

/-- Specializing Hybrid 4D-Var to a single observation time `N = 0` with `M_{0,0} = I_n`
recovers the Hybrid 3D-Var Hessian `S_{3D}`. -/
theorem hessian4D_zero_eq_hessian3D {p n : ℕ} (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (H : Fin 1 → Matrix (Fin p) (Fin n) ℝ) (M0 : Fin 1 → Matrix (Fin n) (Fin n) ℝ)
    (hM0 : M0 0 = 1) {R : Fin 1 → Matrix (Fin p) (Fin p) ℝ} (hR : (R 0).PosDef) :
    hessian4D B₀ Pf β H M0 R = hessian3D B₀ Pf β (H 0) (R 0) := by
  have hR' : ∀ i : Fin 1, (R i).PosDef := fun i ↦ Subsingleton.elim i 0 ▸ hR
  rw [hessian4D_eq_sum B₀ Pf β H M0 hR', Fin.sum_univ_one, hM0, Matrix.mul_one, hessian3D]

private theorem quadCost_eq_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι] {N p : ℕ}
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {W : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hW : ∀ i, (W i).IsHermitian)
    (b : ι → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (A : Fin (N + 1) → Matrix (Fin p) ι ℝ) (x : ι → ℝ) :
    (1 / 2 : ℝ) * P.toQuadraticForm' (x - b) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1), (W i).toQuadraticForm' (d i - A i *ᵥ x) =
      (1 / 2 : ℝ) * (P + ∑ i : Fin (N + 1), (A i)ᵀ * W i * A i).toQuadraticForm' x -
        x ⬝ᵥ (P *ᵥ b + ∑ i : Fin (N + 1), (A i)ᵀ *ᵥ (W i *ᵥ d i)) +
        ((1 / 2 : ℝ) * P.toQuadraticForm' b +
          (1 / 2 : ℝ) * ∑ i : Fin (N + 1), (W i).toQuadraticForm' (d i)) := by
  have hobs : ∀ i : Fin (N + 1), (W i).toQuadraticForm' (d i - A i *ᵥ x) =
      ((A i)ᵀ * W i * A i).toQuadraticForm' x - 2 * (x ⬝ᵥ ((A i)ᵀ *ᵥ (W i *ᵥ d i))) +
        (W i).toQuadraticForm' (d i) := by
    intro i
    rw [toQuadraticForm'_sub_eq (hW i) (d i) (A i *ᵥ x), toQuadraticForm'_transpose_mul_mul]
    have hsymW : (W i)ᵀ = W i :=
      (Matrix.conjTranspose_eq_transpose_of_trivial (W i)).symm.trans (hW i)
    have hdot : d i ⬝ᵥ (W i *ᵥ (A i *ᵥ x)) = x ⬝ᵥ ((A i)ᵀ *ᵥ (W i *ᵥ d i)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymW, dotProduct_mulVec, ← mulVec_transpose,
        dotProduct_comm]
    rw [hdot]; ring
  simp_rw [hobs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← dotProduct_sum, ← toQuadraticForm'_sum]
  rw [toQuadraticForm'_sub_eq hP x b, Matrix.toQuadraticForm'_add, add_apply,
    dotProduct_add]
  ring

private theorem quadCost_sub_min {ι : Type*} [Fintype ι] [DecidableEq ι] {N p : ℕ}
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {W : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hW : ∀ i, (W i).IsHermitian)
    (b : ι → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (A : Fin (N + 1) → Matrix (Fin p) ι ℝ)
    (hS : (P + ∑ i : Fin (N + 1), (A i)ᵀ * W i * A i).PosDef) (x : ι → ℝ) :
    let S := P + ∑ i : Fin (N + 1), (A i)ᵀ * W i * A i
    let g := P *ᵥ b + ∑ i : Fin (N + 1), (A i)ᵀ *ᵥ (W i *ᵥ d i)
    let xMin := S⁻¹ *ᵥ g
    ((1 / 2 : ℝ) * P.toQuadraticForm' (x - b) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1), (W i).toQuadraticForm' (d i - A i *ᵥ x)) -
      ((1 / 2 : ℝ) * P.toQuadraticForm' (xMin - b) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1), (W i).toQuadraticForm' (d i - A i *ᵥ xMin)) =
      (1 / 2 : ℝ) * S.toQuadraticForm' (x - xMin) := by
  intro S g xMin
  rw [quadCost_eq_quadratic hP hW b d A x, quadCost_eq_quadratic hP hW b d A xMin]
  have hSx : S *ᵥ xMin = g := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS.isUnit),
      one_mulVec]
  dsimp only [S, g] at hSx
  rw [← hSx, toQuadraticForm'_sub_eq hS.isHermitian x xMin, ← Matrix.toQuadraticForm'_apply]
  ring

private theorem quadCost_isMin {ι : Type*} [Fintype ι] [DecidableEq ι] {N p : ℕ}
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {W : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hW : ∀ i, (W i).IsHermitian)
    (b : ι → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (A : Fin (N + 1) → Matrix (Fin p) ι ℝ)
    (hS : (P + ∑ i : Fin (N + 1), (A i)ᵀ * W i * A i).PosDef) :
    let S := P + ∑ i : Fin (N + 1), (A i)ᵀ * W i * A i
    let g := P *ᵥ b + ∑ i : Fin (N + 1), (A i)ᵀ *ᵥ (W i *ᵥ d i)
    let xMin := S⁻¹ *ᵥ g
    let f : (ι → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * P.toQuadraticForm' (x - b) +
      (1 / 2 : ℝ) * ∑ i : Fin (N + 1), (W i).toQuadraticForm' (d i - A i *ᵥ x)
    IsMinOn f Set.univ xMin ∧ ∀ x, IsMinOn f Set.univ x → x = xMin := by
  intro S g xMin f
  refine ⟨isMinOn_univ_iff.mpr fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub := quadCost_sub_min hP hW b d A hS x
    dsimp only [S, g, xMin] at hsub
    change f x - f xMin = (1 / 2 : ℝ) * S.toQuadraticForm' (x - xMin) at hsub
    have hnn : 0 ≤ (1 / 2 : ℝ) * S.toQuadraticForm' (x - xMin) :=
      mul_nonneg (by norm_num) (hS.toQuadraticForm'.nonneg _)
    linarith
  · have hle : f x ≤ f xMin := (isMinOn_univ_iff.mp hx) xMin
    have hsub := quadCost_sub_min hP hW b d A hS x
    dsimp only [S, g, xMin] at hsub
    change f x - f xMin = (1 / 2 : ℝ) * S.toQuadraticForm' (x - xMin) at hsub
    have hq : S.toQuadraticForm' (x - xMin) ≤ 0 := by linarith
    exact sub_eq_zero.mp (hS.toQuadraticForm'.le_zero_iff.mp hq)

/-- Exact quadratic identity for `incrementalFourDVarCost` in terms of `hessian4D` and gradient
`g = B⁻¹ *ᵥ δxb + ∑ i, (H i * M₀ i)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i)`. -/
theorem incrementalFourDVarCost_eq_quadratic {N n p : ℕ}
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsHermitian) (hPf : Pf.IsHermitian) (β : ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (δxb : Fin n → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δx₀ : Fin n → ℝ) :
    let B := hybridCov B₀ Pf β
    let M₀ : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ := fun i ↦ composeLinearModel M i.1
    let g := B⁻¹ *ᵥ δxb + ∑ i : Fin (N + 1), (H i * M₀ i)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i)
    incrementalFourDVarCost B R δxb d H M δx₀ =
      (1 / 2 : ℝ) * (hessian4D B₀ Pf β H M₀ R).toQuadraticForm' δx₀ - δx₀ ⬝ᵥ g +
        ((1 / 2 : ℝ) * B⁻¹.toQuadraticForm' δxb +
          (1 / 2 : ℝ) * ∑ i : Fin (N + 1), (R i)⁻¹.toQuadraticForm' (d i)) := by
  intro B M₀ g
  rw [incrementalFourDVarCost_def, hessian4D_eq_sum B₀ Pf β H M₀ hR]
  have hmul : ∀ i : Fin (N + 1),
      H i *ᵥ (composeLinearModel M i.1 *ᵥ δx₀) = (H i * M₀ i) *ᵥ δx₀ :=
    fun i ↦ mulVec_mulVec δx₀ (H i) (M₀ i)
  simp_rw [hmul]
  exact quadCost_eq_quadratic (hybridCov_isHermitian hB₀ hPf β).inv
    (fun i ↦ (hR i).isHermitian.inv) δxb d (fun i ↦ H i * M₀ i) δx₀

/-- With zero background increment and zero innovations, the incremental 4D-Var cost function
equals `(1/2) * (hessian4D B₀ Pf β H M₀ R).toQuadraticForm' δx₀`. -/
theorem incrementalFourDVarCost_zero_data_eq_hessian4D {N n p : ℕ}
    (B₀ Pf : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δx₀ : Fin n → ℝ) :
    incrementalFourDVarCost (hybridCov B₀ Pf β) R 0 0 H M δx₀ =
      (1 / 2 : ℝ) *
        (hessian4D B₀ Pf β H (fun i ↦ composeLinearModel M i.1) R).toQuadraticForm' δx₀ := by
  rw [incrementalFourDVarCost_def, hessian4D_eq_sum _ _ _ _ _ hR,
    Matrix.toQuadraticForm'_add, add_apply, toQuadraticForm'_sum]
  have hmul : ∀ i : Fin (N + 1),
      H i *ᵥ (composeLinearModel M i.1 *ᵥ δx₀) = (H i * composeLinearModel M i.1) *ᵥ δx₀ :=
    fun i ↦ mulVec_mulVec δx₀ (H i) _
  simp_rw [hmul]
  simp only [sub_zero, Pi.zero_apply, zero_sub, QuadraticMap.map_neg,
    mul_add, ← toQuadraticForm'_transpose_mul_mul]

/-- Unique global variational optimality for incremental Hybrid 4D-Var: when `B₀` and each `Rᵢ`
are positive definite, `P_f` is positive semidefinite, and `0 ≤ β < 1`, the analysis increment
`δx_a = (hessian4D B₀ Pf β H M₀ R)⁻¹ *ᵥ g` achieves the unique global minimum of
`incrementalFourDVarCost`. -/
theorem isMin_incrementalFourDVarCost {N n p : ℕ}
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (δxb : Fin n → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    let B := hybridCov B₀ Pf β
    let M₀ : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ := fun i ↦ composeLinearModel M i.1
    let g := B⁻¹ *ᵥ δxb + ∑ i : Fin (N + 1), (H i * M₀ i)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i)
    let δxₐ := (hessian4D B₀ Pf β H M₀ R)⁻¹ *ᵥ g
    IsMinOn (incrementalFourDVarCost B R δxb d H M) Set.univ δxₐ ∧
      ∀ δx₀, IsMinOn (incrementalFourDVarCost B R δxb d H M) Set.univ δx₀ → δx₀ = δxₐ := by
  intro B M₀ g δxₐ
  have hS : ((hybridCov B₀ Pf β)⁻¹ +
      ∑ i : Fin (N + 1), (H i * M₀ i)ᵀ * (R i)⁻¹ * (H i * M₀ i)).PosDef := by
    rw [← hessian4D_eq_sum B₀ Pf β H M₀ hR]
    exact hessian4D_posDef hB₀ hPf hβ₀ hβ₁ H M₀ hR
  have hmin := quadCost_isMin (hybridCov_isHermitian hB₀.isHermitian hPf.isHermitian β).inv
    (fun i ↦ (hR i).isHermitian.inv) δxb d (fun i ↦ H i * M₀ i) hS
  have hfun : incrementalFourDVarCost B R δxb d H M = fun x ↦
      (1 / 2 : ℝ) * B⁻¹.toQuadraticForm' (x - δxb) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
          (R i)⁻¹.toQuadraticForm' (d i - (H i * M₀ i) *ᵥ x) := by
    ext x; simp [incrementalFourDVarCost_def, M₀, mulVec_mulVec]
  simpa [hfun, hessian4D_eq_sum B₀ Pf β H M₀ hR, B, M₀, g, δxₐ] using hmin

end UnpreconditionedHessians

section ControlVariableTransformation

/-- The Control Variable Transformation (CVT) operator `U_h = [√(1 - β) U  √β X_f]` of size
`n × (n + m)` mapping control increments `δv ∈ ℝ^{n + m}` to state increments `δx = U_h δv`. -/
@[expose] noncomputable def cvtTransform {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) :
    Matrix (Fin n) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromCols (Real.sqrt (1 - β) • U) (Real.sqrt β • Xf)

/-- Unfolding lemma for `cvtTransform`. -/
theorem cvtTransform_def {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) :
    cvtTransform U Xf β = Matrix.fromCols (Real.sqrt (1 - β) • U) (Real.sqrt β • Xf) :=
  rfl

/-- Factorization identity `U_h U_hᵀ = (1 - β) B₀ + β P_f` for `0 ≤ β ≤ 1` when `U Uᵀ = B₀` and
`X_f X_fᵀ = P_f`. -/
theorem cvtTransform_mul_transpose {n m : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    cvtTransform U Xf β * (cvtTransform U Xf β)ᵀ = hybridCov B₀ Pf β := by
  rw [cvtTransform, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr hβ₁),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hβ₀,
    hU, hXf, hybridCov]

/-- Preconditioned incremental 4D-Var cost function `J(δv₀^k)` (Eq. (20)) under the Control
Variable Transformation `δx₀^k = U_h δv₀^k`:
`J(δv₀^k) = (1/2) ‖δv₀^k - δv_b^k‖_{I_{n+m}}² +
  (1/2) ∑_{i=0}^N ‖dᵢ^k - Hᵢ M_{i,0} U_h δv₀^k‖_{Rᵢ⁻¹}²`. -/
noncomputable def cvtIncrementalCost {N n m p : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) (δvb : Fin n ⊕ Fin m → ℝ)
    (d : Fin (N + 1) → (Fin p → ℝ)) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δv₀ : Fin n ⊕ Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).toQuadraticForm' (δv₀ - δvb) +
    (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
      (R i)⁻¹.toQuadraticForm'
        (d i - H i *ᵥ (composeLinearModel M i.1 *ᵥ (cvtTransform U Xf β *ᵥ δv₀)))

/-- Unfolding lemma for `cvtIncrementalCost`. -/
theorem cvtIncrementalCost_def {N n m p : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    (R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ) (δvb : Fin n ⊕ Fin m → ℝ)
    (d : Fin (N + 1) → (Fin p → ℝ)) (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δv₀ : Fin n ⊕ Fin m → ℝ) :
    cvtIncrementalCost U Xf β R δvb d H M δv₀ =
      (1 / 2 : ℝ) *
          (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).toQuadraticForm' (δv₀ - δvb) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
          (R i)⁻¹.toQuadraticForm'
            (d i - H i *ᵥ (composeLinearModel M i.1 *ᵥ (cvtTransform U Xf β *ᵥ δv₀))) := by
  rfl

/-- Nonnegativity of the preconditioned incremental 4D-Var cost function when each `Rᵢ` is
positive definite. -/
theorem cvtIncrementalCost_nonneg {N n m p : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (δvb : Fin n ⊕ Fin m → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δv₀ : Fin n ⊕ Fin m → ℝ) :
    0 ≤ cvtIncrementalCost U Xf β R δvb d H M δv₀ :=
  add_nonneg (mul_nonneg (by norm_num) (Matrix.PosDef.one.toQuadraticForm'.nonneg _))
    (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ (hR i).inv.toQuadraticForm'.nonneg _))

/-- The preconditioned Hybrid 4D-Var Hessian matrix `S_{P4D} = I_{n+m} + U_hᵀ K U_h`, where
`K = Ĥᵀ R̂⁻¹ Ĥ`. -/
@[expose] noncomputable def hessianP4D {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  1 + (cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β

/-- Unfolding lemma for `hessianP4D`. -/
theorem hessianP4D_def {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    hessianP4D U Xf β K = 1 + (cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β :=
  rfl

/-- For any positive semidefinite observation Gramian `K`, the preconditioned Hessian
`S_{P4D} = I_{n+m} + U_hᵀ K U_h` is positive definite, uniformly in `β ∈ ℝ`. -/
theorem hessianP4D_posDef {n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (hessianP4D U Xf β K).PosDef := by
  have hquad : ((cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK.conjTranspose_mul_mul_same (cvtTransform U Xf β)
  exact Matrix.PosDef.one.add_posSemidef hquad

/-- Positive definiteness of `S_{P4D}` when `K = Ĥᵀ R̂⁻¹ Ĥ` and each `Rᵢ` is positive definite. -/
theorem hessianP4D_obsGramian_posDef {N p n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    (hessianP4D U Xf β
      ((stackedObsOp H M0)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M0)).PosDef :=
  hessianP4D_posDef U Xf β (obsGramian_posSemidef H M0 hR)

private theorem hessianP4D_eq_sum {N p n m : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M0 : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef) :
    hessianP4D U Xf β ((stackedObsOp H M0)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M0) =
      1 + ∑ i : Fin (N + 1),
        (H i * M0 i * cvtTransform U Xf β)ᵀ * (R i)⁻¹ * (H i * M0 i * cvtTransform U Xf β) := by
  rw [hessianP4D_def, stackedObsOp_transpose_mul_inv_mul H M0 hR, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exact quadratic identity for `cvtIncrementalCost` in terms of `hessianP4D` and control-space
gradient `gᵥ = δvb + U_hᵀ *ᵥ ∑ i, (H i * M₀ i)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i)`. -/
theorem cvtIncrementalCost_eq_quadratic {N n m p : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (δvb : Fin n ⊕ Fin m → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δv₀ : Fin n ⊕ Fin m → ℝ) :
    let M₀ : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ := fun i ↦ composeLinearModel M i.1
    let Uₕ := cvtTransform U Xf β
    let Sₚ := hessianP4D U Xf β
      ((stackedObsOp H M₀)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M₀)
    let gᵥ := δvb + Uₕᵀ *ᵥ ∑ i : Fin (N + 1), (H i * M₀ i)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i)
    cvtIncrementalCost U Xf β R δvb d H M δv₀ =
      (1 / 2 : ℝ) * Sₚ.toQuadraticForm' δv₀ - δv₀ ⬝ᵥ gᵥ +
        ((1 / 2 : ℝ) *
            (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).toQuadraticForm' δvb +
          (1 / 2 : ℝ) * ∑ i : Fin (N + 1), (R i)⁻¹.toQuadraticForm' (d i)) := by
  intro M₀ Uₕ Sₚ gᵥ
  rw [cvtIncrementalCost_def]
  dsimp only [Sₚ]
  rw [hessianP4D_eq_sum U Xf β H M₀ hR]
  have hmul : ∀ i : Fin (N + 1),
      H i *ᵥ (composeLinearModel M i.1 *ᵥ (cvtTransform U Xf β *ᵥ δv₀)) =
        (H i * M₀ i * Uₕ) *ᵥ δv₀ := by
    intro i; simp [M₀, Uₕ, mulVec_mulVec, Matrix.mul_assoc]
  have hgrad : gᵥ = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ δvb +
      ∑ i : Fin (N + 1), (H i * M₀ i * Uₕ)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i) := by
    simp only [gᵥ, one_mulVec, Matrix.transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_sum]
  simp_rw [hmul]
  rw [hgrad]
  exact quadCost_eq_quadratic Matrix.isHermitian_one (fun i ↦ (hR i).isHermitian.inv)
    δvb d (fun i ↦ H i * M₀ i * Uₕ) δv₀

/-- With zero control increment and zero innovations, `cvtIncrementalCost` equals
`(1/2) * (hessianP4D U Xf β (Ĥᵀ R̂⁻¹ Ĥ)).toQuadraticForm' δv₀`. -/
theorem cvtIncrementalCost_zero_data_eq_hessianP4D {N n m p : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (δv₀ : Fin n ⊕ Fin m → ℝ) :
    cvtIncrementalCost U Xf β R 0 0 H M δv₀ =
      (1 / 2 : ℝ) * (hessianP4D U Xf β
        ((stackedObsOp H (fun i ↦ composeLinearModel M i.1))ᵀ * (blockDiagObsCov R)⁻¹ *
          stackedObsOp H (fun i ↦ composeLinearModel M i.1))).toQuadraticForm' δv₀ := by
  simpa using cvtIncrementalCost_eq_quadratic U Xf β hR 0 0 H M δv₀

/-- Unique global variational optimality for CVT preconditioned incremental Hybrid 4D-Var:
whenever each `Rᵢ` is positive definite, `δv_a = S_{P4D}⁻¹ *ᵥ gᵥ` achieves the unique global
minimum of `cvtIncrementalCost`, uniformly in `β ∈ ℝ`. -/
theorem isMin_cvtIncrementalCost {N n m p : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {R : Fin (N + 1) → Matrix (Fin p) (Fin p) ℝ} (hR : ∀ i, (R i).PosDef)
    (δvb : Fin n ⊕ Fin m → ℝ) (d : Fin (N + 1) → (Fin p → ℝ))
    (H : Fin (N + 1) → Matrix (Fin p) (Fin n) ℝ)
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    let M₀ : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ := fun i ↦ composeLinearModel M i.1
    let Uₕ := cvtTransform U Xf β
    let Sₚ := hessianP4D U Xf β
      ((stackedObsOp H M₀)ᵀ * (blockDiagObsCov R)⁻¹ * stackedObsOp H M₀)
    let gᵥ := δvb + Uₕᵀ *ᵥ ∑ i : Fin (N + 1), (H i * M₀ i)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i)
    let δvₐ := Sₚ⁻¹ *ᵥ gᵥ
    IsMinOn (cvtIncrementalCost U Xf β R δvb d H M) Set.univ δvₐ ∧
      ∀ δv₀, IsMinOn (cvtIncrementalCost U Xf β R δvb d H M) Set.univ δv₀ → δv₀ = δvₐ := by
  intro M₀ Uₕ Sₚ gᵥ δvₐ
  have hS : ((1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) +
      ∑ i : Fin (N + 1), (H i * M₀ i * Uₕ)ᵀ * (R i)⁻¹ * (H i * M₀ i * Uₕ)).PosDef := by
    rw [← hessianP4D_eq_sum U Xf β H M₀ hR]
    exact hessianP4D_obsGramian_posDef U Xf β H M₀ hR
  have hmin := quadCost_isMin Matrix.isHermitian_one (fun i ↦ (hR i).isHermitian.inv)
    δvb d (fun i ↦ H i * M₀ i * Uₕ) hS
  have hfun : cvtIncrementalCost U Xf β R δvb d H M = fun v ↦
      (1 / 2 : ℝ) * (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).toQuadraticForm' (v - δvb) +
        (1 / 2 : ℝ) * ∑ i : Fin (N + 1),
          (R i)⁻¹.toQuadraticForm' (d i - (H i * M₀ i * Uₕ) *ᵥ v) := by
    ext v; simp [cvtIncrementalCost_def, M₀, Uₕ, mulVec_mulVec, Matrix.mul_assoc]
  have hgrad : (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ δvb +
      ∑ i : Fin (N + 1), (H i * M₀ i * Uₕ)ᵀ *ᵥ ((R i)⁻¹ *ᵥ d i) = gᵥ := by
    simp only [gᵥ, one_mulVec, Matrix.transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_sum]
  change IsMinOn _ Set.univ (Sₚ⁻¹ *ᵥ gᵥ) ∧ ∀ δv₀, IsMinOn _ Set.univ δv₀ → δv₀ = Sₚ⁻¹ *ᵥ gᵥ
  rw [hfun, ← hgrad]
  dsimp only [Sₚ]
  rw [hessianP4D_eq_sum U Xf β H M₀ hR]
  exact hmin

end ControlVariableTransformation

end Papers.arxiv_2306_11869
