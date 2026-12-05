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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2302_08868.SpectralBridges

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Richardson Iterations vs Direct Methods for Ill-Conditioned Linear Systems

Formalization of Section 2 (*Which Algorithms? Richardson or Direct Methods*) and the supporting
perturbation/filtering analysis from Alexander Stotsky, *Richardson Approach or Direct Methods?
What to Apply in the Ill-Conditioned Least Squares Problem* (`arXiv:2302.08868`):

1. **General nonstationary Richardson framework**: inversion error matrix `F = I - G A`,
   nonstationary Richardson step `ϑ ↦ ϑ - G (A ϑ - b)` and iteration sequence, exact error
   propagation `ϑ_i - θ = (∏_{k < i} F_k) (ϑ_0 - θ)`, Euclidean error/residual decay bounds
   `‖ϑ_i - θ‖₂ ≤ (∏_{k < i} ‖F_k‖₂) ‖ϑ_0 - θ‖₂`, and agreement with stationary
   `Matrix.richardsonStep` when `G = α • 1`.
2. **Stationary Richardson iteration, error/residual propagation, and approximate computing**:
   iterated stationary Richardson updates `richardsonStationaryIter`, exact error recurrence via
   stationary matrix splittings (`Matrix.splittingStep_iterate_sub_inv_mulVec` and
   `Matrix.splittingStep_richardson`), unconditional residual propagation
   `A ϑ_i - b = (I - α A)^i (A ϑ_0 - b)` (valid even for singular `A`), canonical
   `Matrix.linearResidual` bridge, Euclidean residual decay bound, and the approximate-computing
   uniform residual guarantee `‖A ϑ_i - b‖₂ ≤ δ` for all sufficiently large step counts `i ≥ N`
   when `A` is symmetric positive definite and `0 < α < 2 / λ_max(A)`.
3. **Finite-digit perturbation filtering (averaging) property**: perturbed stationary Richardson
   iteration `ϑ_{i+1} = ϑ_i + α (b - A ϑ_i) + η_i` with step-wise finite-digit errors `η_i`,
   explicit residual expansion, and uniform geometric damping bound showing that step-wise
   inaccuracies `‖η_j‖₂ ≤ ε` remain bounded by `q^i ‖A ϑ_0 - b‖₂ + (‖A‖₂ ε) / (1 - q)`.
4. **Direct methods sensitivity, peaking attainment, and `2 × 2` ill-conditioned witness**:
   direct-solve error formula `θ_pert - θ = A⁻¹ Δb`, absolute sensitivity bound
   `‖θ_pert - θ‖₂ ≤ λ_min(A)⁻¹ ‖Δb‖₂`, relative condition-number sensitivity bound
   `‖θ_pert - θ‖₂ / ‖θ‖₂ ≤ κ₂(A) (‖Δb‖₂ / ‖b‖₂)`, constructive attainment of both peaking bounds
   for every symmetric positive definite matrix, and a concrete `2 × 2` ill-conditioned witness
   `diag(1, 10⁻⁸)` with `κ₂(A) = 10⁸` contrasting direct-solve peaking against division-free
   stationary Richardson approximation.

## Main declarations

- `Papers.arxiv_2302_08868.richardsonInversionError`,
  `Papers.arxiv_2302_08868.richardsonNonstationaryStep`,
  `Papers.arxiv_2302_08868.richardsonNonstationaryIter`,
  `Papers.arxiv_2302_08868.richardsonNonstationaryStep_sub_sol`,
  `Papers.arxiv_2302_08868.richardsonNonstationaryIter_sub_sol`,
  `Papers.arxiv_2302_08868.norm_richardsonNonstationaryIter_sub_sol_le`,
  `Papers.arxiv_2302_08868.norm_richardsonNonstationaryIter_linearResidual_le`,
  `Papers.arxiv_2302_08868.richardsonNonstationaryStep_eq_richardsonStep`.
- `Papers.arxiv_2302_08868.richardsonStationaryIter`,
  `Papers.arxiv_2302_08868.richardsonStationaryIter_sub_sol`,
  `Papers.arxiv_2302_08868.richardsonStationaryIter_residual`,
  `Papers.arxiv_2302_08868.richardsonStationaryIter_linearResidual`,
  `Papers.arxiv_2302_08868.norm_richardsonStationaryIter_residual_le`,
  `Papers.arxiv_2302_08868.norm_richardsonStationaryIter_linearResidual_le`,
  `Papers.arxiv_2302_08868.exists_richardsonSteps_residual_le`.
- `Papers.arxiv_2302_08868.richardsonPerturbedIter`,
  `Papers.arxiv_2302_08868.richardsonPerturbedIter_residual_eq`,
  `Papers.arxiv_2302_08868.norm_richardsonPerturbedIter_residual_le`.
- `Papers.arxiv_2302_08868.directMethod_error_eq_inv_mulVec`,
  `Papers.arxiv_2302_08868.directMethod_norm_error_le_div_minEigenvalue`,
  `Papers.arxiv_2302_08868.directMethod_rel_error_le_cond`,
  `Papers.arxiv_2302_08868.exists_directMethod_peaking_attainment`,
  `Papers.arxiv_2302_08868.exists_illConditioned_peaking_vs_richardson_witness`.

## Source correspondence

- `ifacconf_10.tex`, Section 2 (*Which Algorithms? Richardson or
  Direct Methods*, lines 199–256), together with the finite-digit filtering and direct-method
  sensitivity remarks in lines 120–122, 145–150, 177–180, and 424–427:
  - Equation `(6)` (`\label{ttk1}`, lines 206–211): `richardsonInversionError`,
    `richardsonNonstationaryStep`, `richardsonNonstationaryIter`,
    `richardsonNonstationaryStep_sub_sol`, `richardsonNonstationaryIter_sub_sol`,
    `norm_richardsonNonstationaryIter_sub_sol_le`,
    `norm_richardsonNonstationaryIter_linearResidual_le`,
    `richardsonNonstationaryStep_eq_richardsonStep`.
  - Approximate-computing uniform residual guarantee (lines 212–214, 219–220, 243–252):
    `richardsonStationaryIter`, `richardsonStationaryIter_sub_sol`,
    `richardsonStationaryIter_residual`, `richardsonStationaryIter_linearResidual`,
    `norm_richardsonStationaryIter_residual_le`,
    `norm_richardsonStationaryIter_linearResidual_le`,
    `exists_richardsonSteps_residual_le`.
  - Finite-digit perturbation filtering / averaging property (lines 148–150, 219–220, 426–427):
    `richardsonPerturbedIter`, `richardsonPerturbedIter_residual_eq`,
    `norm_richardsonPerturbedIter_residual_le`.
  - Direct methods sensitivity and peaking phenomena (lines 120–122, 145–147, 177–180,
    215–221, 424–426): `directMethod_error_eq_inv_mulVec`,
    `directMethod_norm_error_le_div_minEigenvalue`, `directMethod_rel_error_le_cond`,
    `exists_directMethod_peaking_attainment`,
    `exists_illConditioned_peaking_vs_richardson_witness`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2302_08868

/-! ### Private Euclidean vector and operator helpers -/

section PrivateHelpers

private lemma norm_toLp_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖WithLp.toLp 2 v‖ :=
  (M.toEuclideanLin.toContinuousLinearMap).le_opNorm (WithLp.toLp 2 v)

private lemma norm_toLp_pow_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i : ℕ) (v : n → ℝ) :
    ‖WithLp.toLp 2 ((M ^ i) *ᵥ v)‖ ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ i * ‖WithLp.toLp 2 v‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    exact (norm_toLp_mulVec_le M ((M ^ i) *ᵥ v)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private lemma norm_toLp_eq_one_of_dotProduct_eq_one {n : Type*} [Fintype n] {v : n → ℝ}
    (hv : dotProduct v v = 1) : ‖WithLp.toLp 2 v‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [dotProduct, sq] using hv
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

end PrivateHelpers

/-! ### 1. General Nonstationary Richardson Framework -/

section NonstationaryRichardson

/-- The matrix inversion error `F = I - G * A` associated with an approximate inverse `G` of `A`. -/
def richardsonInversionError {n : Type*} [Fintype n] [DecidableEq n]
    (A G : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - G * A

/-- Definitional unfolding of `richardsonInversionError`. -/
theorem richardsonInversionError_def {n : Type*} [Fintype n] [DecidableEq n]
    (A G : Matrix n n ℝ) : richardsonInversionError A G = 1 - G * A := by
  unfold richardsonInversionError; rfl

/-- The inversion error of `A = 0` is the identity matrix `1`. -/
@[simp, grind =]
theorem richardsonInversionError_zero_left {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) : richardsonInversionError 0 G = 1 := by
  simp [richardsonInversionError_def]

/-- The inversion error with zero preconditioner `G = 0` is the identity matrix `1`. -/
@[simp, grind =]
theorem richardsonInversionError_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : richardsonInversionError A 0 = 1 := by
  simp [richardsonInversionError_def]

/-- The inversion error of `A = 1` with approximate inverse `G` is `1 - G`. -/
@[simp, grind =]
theorem richardsonInversionError_one_left {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) : richardsonInversionError 1 G = 1 - G := by
  simp [richardsonInversionError_def]

/-- The inversion error of `A` with `G = 1` is `1 - A`. -/
@[simp, grind =]
theorem richardsonInversionError_one_right {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : richardsonInversionError A 1 = 1 - A := by
  simp [richardsonInversionError_def]

/-- For scalar preconditioning `G = α • 1`, `richardsonInversionError A (α • 1) = 1 - α • A`. -/
@[simp, grind =]
theorem richardsonInversionError_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) : richardsonInversionError A (α • 1) = 1 - α • A := by
  simp [richardsonInversionError_def]

/-- One step `ϑ ↦ ϑ - G *ᵥ (A *ᵥ ϑ - b)` of the general nonstationary Richardson iteration. -/
def richardsonNonstationaryStep {n : Type*} [Fintype n]
    (A G : Matrix n n ℝ) (b ϑ : n → ℝ) : n → ℝ :=
  ϑ - G *ᵥ (A *ᵥ ϑ - b)

/-- Definitional unfolding of `richardsonNonstationaryStep`. -/
theorem richardsonNonstationaryStep_def {n : Type*} [Fintype n]
    (A G : Matrix n n ℝ) (b ϑ : n → ℝ) :
    richardsonNonstationaryStep A G b ϑ = ϑ - G *ᵥ (A *ᵥ ϑ - b) := by
  unfold richardsonNonstationaryStep; rfl

/-- With zero gain matrix `G = 0`, `richardsonNonstationaryStep` leaves `ϑ` unchanged. -/
@[simp, grind =]
theorem richardsonNonstationaryStep_zero_right {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b ϑ : n → ℝ) :
    richardsonNonstationaryStep A 0 b ϑ = ϑ := by
  simp [richardsonNonstationaryStep_def]

/-- Evaluating `richardsonNonstationaryStep` at `ϑ = 0` yields `G *ᵥ b`. -/
@[simp, grind =]
theorem richardsonNonstationaryStep_zero_vec {n : Type*} [Fintype n]
    (A G : Matrix n n ℝ) (b : n → ℝ) :
    richardsonNonstationaryStep A G b 0 = G *ᵥ b := by
  simp [richardsonNonstationaryStep_def, Matrix.mulVec_neg]

/-- Any exact solution `b = A *ᵥ ϑ` is a fixed point of `richardsonNonstationaryStep A G b`. -/
@[simp, grind =]
theorem richardsonNonstationaryStep_self {n : Type*} [Fintype n]
    (A G : Matrix n n ℝ) (ϑ : n → ℝ) :
    richardsonNonstationaryStep A G (A *ᵥ ϑ) ϑ = ϑ := by
  simp [richardsonNonstationaryStep_def]

/-- Affine representation `richardsonNonstationaryStep A G b ϑ = F *ᵥ ϑ + G *ᵥ b` where
`F = richardsonInversionError A G`. -/
theorem richardsonNonstationaryStep_eq_inversionError_mulVec_add {n : Type*} [Fintype n]
    [DecidableEq n] (A G : Matrix n n ℝ) (b ϑ : n → ℝ) :
    richardsonNonstationaryStep A G b ϑ = richardsonInversionError A G *ᵥ ϑ + G *ᵥ b := by
  rw [richardsonNonstationaryStep_def, richardsonInversionError_def, Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel

/-- Nonstationary Richardson iteration sequence `ϑ_0, ϑ_1, …` defined by
`ϑ_{i+1} = ϑ_i - G_i *ᵥ (A *ᵥ ϑ_i - b)`. -/
def richardsonNonstationaryIter {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) : n → ℝ :=
  Nat.rec ϑ₀ (fun k v ↦ richardsonNonstationaryStep A (G k) b v) i

/-- Definitional unfolding of `richardsonNonstationaryIter`. -/
theorem richardsonNonstationaryIter_def {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonNonstationaryIter A G b ϑ₀ i =
      Nat.rec ϑ₀ (fun k v ↦ richardsonNonstationaryStep A (G k) b v) i := by
  unfold richardsonNonstationaryIter; rfl

/-- At step `0`, `richardsonNonstationaryIter` returns the initial iterate `ϑ₀`. -/
@[simp, grind =]
theorem richardsonNonstationaryIter_zero {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) (b ϑ₀ : n → ℝ) :
    richardsonNonstationaryIter A G b ϑ₀ 0 = ϑ₀ := by
  rw [richardsonNonstationaryIter_def]; rfl

/-- Successor recurrence for `richardsonNonstationaryIter`. -/
@[simp, grind =]
theorem richardsonNonstationaryIter_succ {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonNonstationaryIter A G b ϑ₀ (i + 1) =
      richardsonNonstationaryStep A (G i) b (richardsonNonstationaryIter A G b ϑ₀ i) := by
  rw [richardsonNonstationaryIter_def]; rfl

/-- With identically zero gain matrices `G = 0`, `richardsonNonstationaryIter` remains at `ϑ₀`. -/
@[simp, grind =]
theorem richardsonNonstationaryIter_zero_gain {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonNonstationaryIter A 0 b ϑ₀ i = ϑ₀ := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

/-- Starting at an exact solution `b = A *ᵥ ϑ₀`, `richardsonNonstationaryIter` stays at `ϑ₀`. -/
@[simp, grind =]
theorem richardsonNonstationaryIter_self {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) (ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonNonstationaryIter A G (A *ᵥ ϑ₀) ϑ₀ i = ϑ₀ := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

/-- **One-step nonstationary Richardson error propagation**: if `A *ᵥ θ = b`, then
`richardsonNonstationaryStep A G b ϑ - θ = richardsonInversionError A G *ᵥ (ϑ - θ)`. -/
theorem richardsonNonstationaryStep_sub_sol {n : Type*} [Fintype n] [DecidableEq n]
    (A G : Matrix n n ℝ) {b θ : n → ℝ} (hsol : A *ᵥ θ = b) (ϑ : n → ℝ) :
    richardsonNonstationaryStep A G b ϑ - θ = richardsonInversionError A G *ᵥ (ϑ - θ) := by
  rw [richardsonNonstationaryStep_def, richardsonInversionError_def, ← hsol, ← Matrix.mulVec_sub,
    Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  abel

/-- **Multi-step nonstationary Richardson error propagation**: if `A *ᵥ θ = b`, then after `i`
steps the error `ϑ_i - θ` equals `(F_{i-1} * ⋯ * F_0) *ᵥ (ϑ₀ - θ)` where
`F_k = richardsonInversionError A (G k)`. -/
theorem richardsonNonstationaryIter_sub_sol {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) {b θ : n → ℝ} (hsol : A *ᵥ θ = b)
    (ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonNonstationaryIter A G b ϑ₀ i - θ =
      ((List.range i).reverse.map fun k ↦ richardsonInversionError A (G k)).prod *ᵥ (ϑ₀ - θ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [richardsonNonstationaryIter_succ, richardsonNonstationaryStep_sub_sol A (G i) hsol, ih,
      List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

/-- **Euclidean error norm bound for nonstationary Richardson iteration**: if `A *ᵥ θ = b`, then
`‖WithLp.toLp 2 (richardsonNonstationaryIter A G b ϑ₀ i - θ)‖` is bounded by
`(∏ k ∈ Finset.range i, ‖(richardsonInversionError A (G k)).toEuclideanLin.toContinuousLinearMap‖)`
times `‖WithLp.toLp 2 (ϑ₀ - θ)‖`. -/
theorem norm_richardsonNonstationaryIter_sub_sol_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) {b θ : n → ℝ} (hsol : A *ᵥ θ = b)
    (ϑ₀ : n → ℝ) (i : ℕ) :
    ‖WithLp.toLp 2 (richardsonNonstationaryIter A G b ϑ₀ i - θ)‖ ≤
      (∏ k ∈ Finset.range i,
        ‖(richardsonInversionError A (G k)).toEuclideanLin.toContinuousLinearMap‖) *
        ‖WithLp.toLp 2 (ϑ₀ - θ)‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [richardsonNonstationaryIter_succ, richardsonNonstationaryStep_sub_sol A (G i) hsol,
      Finset.prod_range_succ, mul_right_comm, mul_comm]
    exact (norm_toLp_mulVec_le (richardsonInversionError A (G i)) _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- **Euclidean residual norm bound for nonstationary Richardson iteration**: if `A *ᵥ θ = b`,
then `‖A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 (richardsonNonstationaryIter A G b ϑ₀ i))‖`
is bounded by `‖A.toEuclideanLin.toContinuousLinearMap‖` times
`(∏ k ∈ Finset.range i, ‖(richardsonInversionError A (G k)).toEuclideanLin.toContinuousLinearMap‖)`
times `‖WithLp.toLp 2 (ϑ₀ - θ)‖`. -/
theorem norm_richardsonNonstationaryIter_linearResidual_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (G : ℕ → Matrix n n ℝ) {b θ : n → ℝ} (hsol : A *ᵥ θ = b)
    (ϑ₀ : n → ℝ) (i : ℕ) :
    ‖A.linearResidual (WithLp.toLp 2 b)
        (WithLp.toLp 2 (richardsonNonstationaryIter A G b ϑ₀ i))‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        (∏ k ∈ Finset.range i,
          ‖(richardsonInversionError A (G k)).toEuclideanLin.toContinuousLinearMap‖) *
        ‖WithLp.toLp 2 (ϑ₀ - θ)‖ := by
  rw [Matrix.linearResidual_toLp, ← hsol, ← Matrix.mulVec_sub, mul_assoc]
  refine (norm_toLp_mulVec_le A _).trans ?_
  rw [← neg_sub (richardsonNonstationaryIter A G (A *ᵥ θ) ϑ₀ i) θ, WithLp.toLp_neg, norm_neg]
  exact mul_le_mul_of_nonneg_left (norm_richardsonNonstationaryIter_sub_sol_le A G rfl ϑ₀ i)
    (norm_nonneg _)

/-- For scalar gain `G = α • 1`, `richardsonNonstationaryStep` coincides with
`Matrix.richardsonStep`. -/
theorem richardsonNonstationaryStep_eq_richardsonStep {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ : n → ℝ) :
    richardsonNonstationaryStep A (α • 1) b ϑ = A.richardsonStep α b ϑ := by
  rw [richardsonNonstationaryStep_def, Matrix.richardsonStep_def, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_sub, smul_sub]
  abel

end NonstationaryRichardson

/-! ### 2. Stationary Richardson Iteration & Approximate-Computing Residual Guarantee -/

section StationaryRichardson

/-- Stationary Richardson iteration `(A.richardsonStep α b)^[i] ϑ₀` with constant scalar
step size `α`. -/
def richardsonStationaryIter {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) : n → ℝ :=
  (A.richardsonStep α b)^[i] ϑ₀

/-- Definitional unfolding of `richardsonStationaryIter`. -/
theorem richardsonStationaryIter_def {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonStationaryIter A α b ϑ₀ i = (A.richardsonStep α b)^[i] ϑ₀ := by
  unfold richardsonStationaryIter; rfl

/-- At step `0`, `richardsonStationaryIter` returns `ϑ₀`. -/
@[simp, grind =]
theorem richardsonStationaryIter_zero {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) :
    richardsonStationaryIter A α b ϑ₀ 0 = ϑ₀ := by
  rw [richardsonStationaryIter_def]; rfl

/-- Successor recurrence for `richardsonStationaryIter`. -/
@[simp, grind =]
theorem richardsonStationaryIter_succ {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonStationaryIter A α b ϑ₀ (i + 1) =
      A.richardsonStep α b (richardsonStationaryIter A α b ϑ₀ i) := by
  rw [richardsonStationaryIter_def, Function.iterate_succ_apply', ← richardsonStationaryIter_def]

/-- With step size `α = 0`, `richardsonStationaryIter` stays at `ϑ₀`. -/
@[simp, grind =]
theorem richardsonStationaryIter_zero_omega {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonStationaryIter A 0 b ϑ₀ i = ϑ₀ := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

/-- Starting at an exact solution `b = A *ᵥ ϑ₀`, `richardsonStationaryIter` stays at `ϑ₀`. -/
@[simp, grind =]
theorem richardsonStationaryIter_self {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonStationaryIter A α (A *ᵥ ϑ₀) ϑ₀ i = ϑ₀ := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih, Matrix.richardsonStep_def]

/-- Nonstationary Richardson iteration with constant gain `G k = α • 1` equals stationary
Richardson iteration `richardsonStationaryIter`. -/
theorem richardsonNonstationaryIter_const_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonNonstationaryIter A (fun _ ↦ α • 1) b ϑ₀ i =
      richardsonStationaryIter A α b ϑ₀ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [richardsonNonstationaryIter_succ, ih, richardsonNonstationaryStep_eq_richardsonStep,
      richardsonStationaryIter_succ]

/-- **Stationary Richardson error propagation for nonsingular systems**: when `IsUnit A`,
`richardsonStationaryIter A α b ϑ₀ i - A⁻¹ *ᵥ b = (1 - α • A) ^ i *ᵥ (ϑ₀ - A⁻¹ *ᵥ b)`, proved
via `Matrix.splittingStep_iterate_sub_inv_mulVec` and `Matrix.splittingStep_richardson`. -/
theorem richardsonStationaryIter_sub_sol {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonStationaryIter A α b ϑ₀ i - A⁻¹ *ᵥ b =
      (1 - α • A) ^ i *ᵥ (ϑ₀ - A⁻¹ *ᵥ b) := by
  by_cases hα : α = 0
  · subst hα; simp
  · have hstep : Matrix.splittingStep (α⁻¹ • (1 : Matrix n n ℝ)) (α⁻¹ • 1 - A) b =
        A.richardsonStep α b :=
      funext (Matrix.splittingStep_richardson A hα b)
    rw [richardsonStationaryIter_def, ← hstep,
      Matrix.splittingStep_iterate_sub_inv_mulVec (Matrix.isMatrixSplitting_richardson A hα) hA,
      Matrix.splittingIterMatrix_richardson A hα]

/-- **Stationary Richardson error propagation for general systems**: for any `A` (even singular)
and any solution `A *ᵥ θ = b`,
`richardsonStationaryIter A α b ϑ₀ i - θ = (1 - α • A) ^ i *ᵥ (ϑ₀ - θ)`. -/
theorem richardsonStationaryIter_sub_of_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) {b θ : n → ℝ} (hsol : A *ᵥ θ = b) (ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonStationaryIter A α b ϑ₀ i - θ = (1 - α • A) ^ i *ᵥ (ϑ₀ - θ) := by
  rw [← richardsonNonstationaryIter_const_smul_one,
    richardsonNonstationaryIter_sub_sol A (fun _ ↦ α • 1) hsol ϑ₀ i]
  simp [List.prod_replicate]

/-- **One-step stationary Richardson residual propagation**:
`A *ᵥ A.richardsonStep α b ϑ - b = (1 - α • A) *ᵥ (A *ᵥ ϑ - b)`. -/
theorem richardsonStationaryStep_residual {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ : n → ℝ) :
    A *ᵥ A.richardsonStep α b ϑ - b = (1 - α • A) *ᵥ (A *ᵥ ϑ - b) := by
  rw [Matrix.richardsonStep_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    ← neg_sub (A *ᵥ ϑ) b, Matrix.mulVec_neg, smul_neg, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]
  abel

/-- **Multi-step stationary Richardson residual propagation**: for ALL matrices `A` (even
singular), `A *ᵥ richardsonStationaryIter A α b ϑ₀ i - b = (1 - α • A) ^ i *ᵥ (A *ᵥ ϑ₀ - b)`. -/
theorem richardsonStationaryIter_residual {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    A *ᵥ richardsonStationaryIter A α b ϑ₀ i - b =
      (1 - α • A) ^ i *ᵥ (A *ᵥ ϑ₀ - b) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [richardsonStationaryIter_succ, richardsonStationaryStep_residual, ih, pow_succ',
      Matrix.mulVec_mulVec]

/-- **Canonical `Matrix.linearResidual` propagation for stationary Richardson iteration**:
`A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 (richardsonStationaryIter A α b ϑ₀ i)) =`
`-WithLp.toLp 2 ((1 - α • A) ^ i *ᵥ (A *ᵥ ϑ₀ - b))`. -/
theorem richardsonStationaryIter_linearResidual {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    A.linearResidual (WithLp.toLp 2 b)
        (WithLp.toLp 2 (richardsonStationaryIter A α b ϑ₀ i)) =
      -WithLp.toLp 2 ((1 - α • A) ^ i *ᵥ (A *ᵥ ϑ₀ - b)) := by
  rw [Matrix.linearResidual_toLp, ← neg_sub, richardsonStationaryIter_residual]
  rfl

/-- **Euclidean residual decay bound** for stationary Richardson iteration:
`‖A *ᵥ ϑ_i - b‖₂ ≤ ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ ^ i * ‖A *ᵥ ϑ₀ - b‖₂`. -/
theorem norm_richardsonStationaryIter_residual_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    ‖WithLp.toLp 2 (A *ᵥ richardsonStationaryIter A α b ϑ₀ i - b)‖ ≤
      ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ ^ i *
        ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ := by
  rw [richardsonStationaryIter_residual]
  exact norm_toLp_pow_mulVec_le (1 - α • A) i (A *ᵥ ϑ₀ - b)

/-- **Canonical `Matrix.linearResidual` Euclidean norm decay bound** for stationary Richardson
iteration:
`‖A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 (richardsonStationaryIter A α b ϑ₀ i))‖ ≤`
`‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ ^ i *`
`‖A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 ϑ₀)‖`. -/
theorem norm_richardsonStationaryIter_linearResidual_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    ‖A.linearResidual (WithLp.toLp 2 b)
        (WithLp.toLp 2 (richardsonStationaryIter A α b ϑ₀ i))‖ ≤
      ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ ^ i *
        ‖A.linearResidual (WithLp.toLp 2 b) (WithLp.toLp 2 ϑ₀)‖ := by
  rw [richardsonStationaryIter_linearResidual, norm_neg, Matrix.linearResidual_toLp,
    ← neg_sub (A *ᵥ ϑ₀) b, WithLp.toLp_neg, norm_neg]
  exact norm_toLp_pow_mulVec_le (1 - α • A) i (A *ᵥ ϑ₀ - b)

/-- **Approximate-computing uniform residual guarantee**: for `hA : A.PosDef` on `[Nonempty n]`,
`α ∈ Set.Ioo 0 (2 / hA.isHermitian.isSymm.maxEigenvalue)`, any right-hand side `b` and initial
guess `ϑ₀`, and any accuracy tolerance `δ > 0`, there exists a step threshold `N : ℕ` such that
for all `i ≥ N`, `‖WithLp.toLp 2 (A *ᵥ richardsonStationaryIter A α b ϑ₀ i - b)‖ ≤ δ`. -/
theorem exists_richardsonSteps_residual_le {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (2 / hA.isHermitian.isSymm.maxEigenvalue))
    (b ϑ₀ : n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i ≥ N,
      ‖WithLp.toLp 2 (A *ᵥ richardsonStationaryIter A α b ϑ₀ i - b)‖ ≤ δ := by
  classical
  set q : ℝ := ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖
  have hq_nn : 0 ≤ q := norm_nonneg _
  have hq_lt : q < 1 := opNorm_one_sub_smul_lt_one_of_posDef hA hα
  have htend : Tendsto (fun i : ℕ ↦ q ^ i * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const
        ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Iic_mem_nhds hδ))
  exact ⟨N, fun i hi ↦ (norm_richardsonStationaryIter_residual_le A α b ϑ₀ i).trans (hN i hi)⟩

end StationaryRichardson

/-! ### 3. Finite-Digit Perturbation Filtering / Averaging Property -/

section PerturbedRichardson

/-- Perturbed stationary Richardson iteration `ϑ_{i+1} = A.richardsonStep α b ϑ_i + η_i`
incorporating step-wise finite-digit perturbations `η : ℕ → n → ℝ`. -/
def richardsonPerturbedIter {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (η : ℕ → n → ℝ) (i : ℕ) : n → ℝ :=
  Nat.rec ϑ₀ (fun k v ↦ A.richardsonStep α b v + η k) i

/-- Definitional unfolding of `richardsonPerturbedIter`. -/
theorem richardsonPerturbedIter_def {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (η : ℕ → n → ℝ) (i : ℕ) :
    richardsonPerturbedIter A α b ϑ₀ η i =
      Nat.rec ϑ₀ (fun k v ↦ A.richardsonStep α b v + η k) i := by
  unfold richardsonPerturbedIter; rfl

/-- At step `0`, `richardsonPerturbedIter` returns `ϑ₀`. -/
@[simp, grind =]
theorem richardsonPerturbedIter_zero {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (η : ℕ → n → ℝ) :
    richardsonPerturbedIter A α b ϑ₀ η 0 = ϑ₀ := by
  rw [richardsonPerturbedIter_def]; rfl

/-- Successor recurrence for `richardsonPerturbedIter`. -/
@[simp, grind =]
theorem richardsonPerturbedIter_succ {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (η : ℕ → n → ℝ) (i : ℕ) :
    richardsonPerturbedIter A α b ϑ₀ η (i + 1) =
      A.richardsonStep α b (richardsonPerturbedIter A α b ϑ₀ η i) + η i := by
  rw [richardsonPerturbedIter_def]; rfl

/-- With zero step perturbations `η = 0`, `richardsonPerturbedIter` reduces to
`richardsonStationaryIter`. -/
@[simp, grind =]
theorem richardsonPerturbedIter_zero_pert {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (i : ℕ) :
    richardsonPerturbedIter A α b ϑ₀ 0 i = richardsonStationaryIter A α b ϑ₀ i := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

/-- One-step residual recurrence for `richardsonPerturbedIter`:
`A *ᵥ ϑ_{i+1} - b = (1 - α • A) *ᵥ (A *ᵥ ϑ_i - b) + A *ᵥ η_i`. -/
theorem richardsonPerturbedIter_residual_succ {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (η : ℕ → n → ℝ) (i : ℕ) :
    A *ᵥ richardsonPerturbedIter A α b ϑ₀ η (i + 1) - b =
      (1 - α • A) *ᵥ (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η i - b) + A *ᵥ η i := by
  rw [richardsonPerturbedIter_succ, Matrix.mulVec_add,
    ← richardsonStationaryStep_residual A α b (richardsonPerturbedIter A α b ϑ₀ η i)]
  abel

/-- **Exact residual expansion for perturbed Richardson iteration**:
`A *ᵥ ϑ_i - b = (1 - α • A) ^ i *ᵥ (A *ᵥ ϑ₀ - b) +
∑ j ∈ Finset.range i, (1 - α • A) ^ (i - 1 - j) *ᵥ (A *ᵥ η_j)`. -/
theorem richardsonPerturbedIter_residual_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (η : ℕ → n → ℝ) (i : ℕ) :
    A *ᵥ richardsonPerturbedIter A α b ϑ₀ η i - b =
      (1 - α • A) ^ i *ᵥ (A *ᵥ ϑ₀ - b) +
        ∑ j ∈ Finset.range i, (1 - α • A) ^ (i - 1 - j) *ᵥ (A *ᵥ η j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [richardsonPerturbedIter_residual_succ, ih, Matrix.mulVec_add, pow_succ',
      Matrix.mulVec_mulVec, Matrix.mulVec_sum, Finset.sum_range_succ]
    have hsum :
        (∑ j ∈ Finset.range i, (1 - α • A) *ᵥ ((1 - α • A) ^ (i - 1 - j) *ᵥ (A *ᵥ η j))) =
          ∑ j ∈ Finset.range i, (1 - α • A) ^ (i - j) *ᵥ (A *ᵥ η j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < i := Finset.mem_range.mp hj
      rw [Matrix.mulVec_mulVec, ← pow_succ', show i - 1 - j + 1 = i - j by omega]
    rw [hsum, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec, add_assoc]

/-- **Finite-digit perturbation filtering / averaging bound**: if
`q := ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ < 1` and
`∀ j < i, ‖WithLp.toLp 2 (η j)‖ ≤ ε` with `0 ≤ ε`, then
`‖WithLp.toLp 2 (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η i - b)‖ ≤`
`q ^ i * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ +`
`((1 - q ^ i) / (1 - q)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ * ε`
and
`‖WithLp.toLp 2 (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η i - b)‖ ≤`
`q ^ i * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ +`
`(‖A.toEuclideanLin.toContinuousLinearMap‖ * ε) / (1 - q)`. -/
theorem norm_richardsonPerturbedIter_residual_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (α : ℝ) (b ϑ₀ : n → ℝ) (η : ℕ → n → ℝ) (i : ℕ)
    (hq : ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖ < 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hη : ∀ j < i, ‖WithLp.toLp 2 (η j)‖ ≤ ε) :
    let q := ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖
    ‖WithLp.toLp 2 (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η i - b)‖ ≤
        q ^ i * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ +
          ((1 - q ^ i) / (1 - q)) * ‖A.toEuclideanLin.toContinuousLinearMap‖ * ε ∧
      ‖WithLp.toLp 2 (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η i - b)‖ ≤
        q ^ i * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ +
          (‖A.toEuclideanLin.toContinuousLinearMap‖ * ε) / (1 - q) := by
  dsimp only
  set q : ℝ := ‖(1 - α • A).toEuclideanLin.toContinuousLinearMap‖
  set normA : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖
  have hq_nn : 0 ≤ q := norm_nonneg _
  have hnormA_nn : 0 ≤ normA := norm_nonneg _
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq
  have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
  have hfinite : ∀ m : ℕ, (∀ j < m, ‖WithLp.toLp 2 (η j)‖ ≤ ε) →
      ‖WithLp.toLp 2 (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η m - b)‖ ≤
        q ^ m * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ +
          ((1 - q ^ m) / (1 - q)) * normA * ε := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have ihm := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
      have hηm : ‖WithLp.toLp 2 (η m)‖ ≤ ε := hm m (Nat.lt_succ_self m)
      rw [richardsonPerturbedIter_residual_succ, WithLp.toLp_add]
      have htri : ‖WithLp.toLp 2 ((1 - α • A) *ᵥ
            (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η m - b)) + WithLp.toLp 2 (A *ᵥ η m)‖ ≤
          q * ‖WithLp.toLp 2 (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η m - b)‖ +
            normA * ‖WithLp.toLp 2 (η m)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_toLp_mulVec_le (1 - α • A) _)
          (norm_toLp_mulVec_le A (η m)))
      have hstep : q * ‖WithLp.toLp 2 (A *ᵥ richardsonPerturbedIter A α b ϑ₀ η m - b)‖ +
            normA * ‖WithLp.toLp 2 (η m)‖ ≤
          q * (q ^ m * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ + ((1 - q ^ m) / (1 - q)) * normA * ε) +
            normA * ε :=
        add_le_add (mul_le_mul_of_nonneg_left ihm hq_nn)
          (mul_le_mul_of_nonneg_left hηm hnormA_nn)
      have halg : q * (q ^ m * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ +
            ((1 - q ^ m) / (1 - q)) * normA * ε) + normA * ε =
          q ^ (m + 1) * ‖WithLp.toLp 2 (A *ᵥ ϑ₀ - b)‖ +
            ((1 - q ^ (m + 1)) / (1 - q)) * normA * ε := by
        rw [pow_succ']
        field_simp
        ring
      exact htri.trans (hstep.trans_eq halg)
  have h1 := hfinite i hη
  refine ⟨h1, h1.trans ?_⟩
  have htail : ((1 - q ^ i) / (1 - q)) * normA * ε ≤ (normA * ε) / (1 - q) := by
    rw [mul_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (mul_nonneg hnormA_nn hε) (sub_le_self 1 (pow_nonneg hq_nn i)))
      h1q_pos.le
  exact add_le_add le_rfl htail

end PerturbedRichardson

/-! ### 4. Direct Methods Sensitivity & Peaking Phenomena -/

section DirectMethodsPeaking

/-- **Exact direct-solve perturbation identity**: if `IsUnit A`, `A *ᵥ θ = b`, and
`A *ᵥ θ_pert = b + Δb`, then `θ_pert - θ = A⁻¹ *ᵥ Δb`. -/
theorem directMethod_error_eq_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) {b Δb θ θ_pert : n → ℝ}
    (hθ : A *ᵥ θ = b) (hpert : A *ᵥ θ_pert = b + Δb) :
    θ_pert - θ = A⁻¹ *ᵥ Δb := by
  have hΔ : A *ᵥ (θ_pert - θ) = Δb := by
    rw [Matrix.mulVec_sub, hpert, hθ, add_sub_cancel_left]
  rw [← hΔ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mulVec]

/-- **Direct-solve absolute sensitivity bound**: for `hA : A.PosDef` on `[Nonempty n]`, if
`A *ᵥ θ = b` and `A *ᵥ θ_pert = b + Δb`, then
`‖WithLp.toLp 2 (θ_pert - θ)‖ ≤ (hA.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖WithLp.toLp 2 Δb‖`. -/
theorem directMethod_norm_error_le_div_minEigenvalue {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {b Δb θ θ_pert : n → ℝ}
    (hθ : A *ᵥ θ = b) (hpert : A *ᵥ θ_pert = b + Δb) :
    ‖WithLp.toLp 2 (θ_pert - θ)‖ ≤
      (hA.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖WithLp.toLp 2 Δb‖ := by
  classical
  rw [directMethod_error_eq_inv_mulVec hA.isUnit hθ hpert, isSymm_minEigenvalue_eq hA.1]
  exact hA.norm_toEuclideanLin_inv_le (WithLp.toLp 2 Δb)

/-- **Direct-solve relative condition-number sensitivity bound**: for `hA : A.PosDef`, `b ≠ 0`,
`θ ≠ 0`, `A *ᵥ θ = b`, and `A *ᵥ θ_pert = b + Δb`,
`‖WithLp.toLp 2 (θ_pert - θ)‖ / ‖WithLp.toLp 2 θ‖ ≤`
`hA.spectralCond * (‖WithLp.toLp 2 Δb‖ / ‖WithLp.toLp 2 b‖)`. -/
theorem directMethod_rel_error_le_cond {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {b Δb θ θ_pert : n → ℝ}
    (hb : b ≠ 0) (hθ_ne : θ ≠ 0) (hθ : A *ᵥ θ = b) (hpert : A *ᵥ θ_pert = b + Δb) :
    ‖WithLp.toLp 2 (θ_pert - θ)‖ / ‖WithLp.toLp 2 θ‖ ≤
      hA.spectralCond * (‖WithLp.toLp 2 Δb‖ / ‖WithLp.toLp 2 b‖) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hb
  let _ : Nonempty n := ⟨i₀⟩
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 θ
  let b_e : EuclideanSpace ℝ n := WithLp.toLp 2 b
  let Δx : EuclideanSpace ℝ n := WithLp.toLp 2 (θ_pert - θ)
  let Δb_e : EuclideanSpace ℝ n := WithLp.toLp 2 Δb
  have hAx : A.toEuclideanLin x = b_e := WithLp.ofLp_injective 2 hθ
  have hpert_e : (A + 0).toEuclideanLin (x + Δx) = b_e + Δb_e := by
    rw [add_zero, show x + Δx = WithLp.toLp 2 θ_pert from WithLp.ofLp_injective 2 (by simp [x, Δx])]
    exact WithLp.ofLp_injective 2 hpert
  have hbound := Matrix.norm_perturbation_le_of_add_toEuclideanLin_eq
    hA.isUnit (by simp : ‖A⁻¹‖ * ‖(0 : Matrix n n ℝ)‖ < 1) hAx hpert_e
  simp only [norm_zero, mul_zero, zero_mul, add_zero, sub_zero, div_one] at hbound
  have hb_le : ‖b_e‖ ≤ ‖A‖ * ‖x‖ := by
    rw [← hAx, ← norm_toEuclideanCLM_eq_l2_opNorm]
    exact (A.toEuclideanLin.toContinuousLinearMap).le_opNorm x
  have hcond_eq : ‖A‖ * ‖A⁻¹‖ = hA.spectralCond := by
    rw [hA.l2_opNorm_mul_l2_opNorm_inv, Matrix.PosDef.spectralCond_def,
      isSymm_maxEigenvalue_eq hA.1, isSymm_minEigenvalue_eq hA.1]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hθ_ne (congrArg WithLp.ofLp h0)
  have hb_pos : 0 < ‖b_e‖ := norm_pos_iff.mpr fun h0 ↦ hb (congrArg WithLp.ofLp h0)
  change ‖Δx‖ / ‖x‖ ≤ hA.spectralCond * (‖Δb_e‖ / ‖b_e‖)
  have hdiv : ‖Δb_e‖ ≤ (‖Δb_e‖ / ‖b_e‖) * (‖A‖ * ‖x‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
    exact mul_le_mul_of_nonneg_left hb_le (norm_nonneg Δb_e)
  have hmul : ‖A⁻¹‖ * ‖Δb_e‖ ≤ ‖A‖ * ‖A⁻¹‖ * (‖Δb_e‖ / ‖b_e‖) * ‖x‖ :=
    (mul_le_mul_of_nonneg_left hdiv (norm_nonneg A⁻¹)).trans_eq (by ring)
  rw [← hcond_eq, div_le_iff₀ hx_pos]
  exact hbound.trans hmul

/-- **Constructive attainment of direct-method peaking bounds**: for every `hA : A.PosDef` on
`[Nonempty n]` and every `δ > 0`, there exist `b ≠ 0`, `Δb` with `‖WithLp.toLp 2 Δb‖ = δ`,
and `θ`, `θ_pert` with `A *ᵥ θ = b` and `A *ᵥ θ_pert = b + Δb` attaining BOTH
`‖WithLp.toLp 2 (θ_pert - θ)‖ = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖WithLp.toLp 2 Δb‖`
and
`‖WithLp.toLp 2 (θ_pert - θ)‖ / ‖WithLp.toLp 2 θ‖ =`
`hA.spectralCond * (‖WithLp.toLp 2 Δb‖ / ‖WithLp.toLp 2 b‖)`. -/
theorem exists_directMethod_peaking_attainment {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b Δb θ θ_pert : n → ℝ,
      b ≠ 0 ∧
      ‖WithLp.toLp 2 Δb‖ = δ ∧
      A *ᵥ θ = b ∧
      A *ᵥ θ_pert = b + Δb ∧
      ‖WithLp.toLp 2 (θ_pert - θ)‖ =
        (hA.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖WithLp.toLp 2 Δb‖ ∧
      ‖WithLp.toLp 2 (θ_pert - θ)‖ / ‖WithLp.toLp 2 θ‖ =
        hA.spectralCond * (‖WithLp.toLp 2 Δb‖ / ‖WithLp.toLp 2 b‖) := by
  classical
  set lamMin : ℝ := hA.isHermitian.isSymm.minEigenvalue
  set lamMax : ℝ := hA.isHermitian.isSymm.maxEigenvalue
  have hlamMin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hlamMax_pos : 0 < lamMax := hA.maxEigenvalue_pos
  obtain ⟨vmin, hvmin_dot, hvmin_eig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  obtain ⟨vmax, hvmax_dot, hvmax_eig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
  have hvmin_norm : ‖WithLp.toLp 2 vmin‖ = 1 := norm_toLp_eq_one_of_dotProduct_eq_one hvmin_dot
  have hvmax_norm : ‖WithLp.toLp 2 vmax‖ = 1 := norm_toLp_eq_one_of_dotProduct_eq_one hvmax_dot
  let b : n → ℝ := lamMax • vmax
  let Δb : n → ℝ := δ • vmin
  let θ : n → ℝ := vmax
  let θ_pert : n → ℝ := vmax + (δ * lamMin⁻¹) • vmin
  have hb_norm : ‖WithLp.toLp 2 b‖ = lamMax := by
    rw [show WithLp.toLp 2 b = lamMax • WithLp.toLp 2 vmax from rfl, norm_smul,
      Real.norm_of_nonneg hlamMax_pos.le, hvmax_norm, mul_one]
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : ‖WithLp.toLp 2 b‖ = 0 := by rw [hb0]; simp
    linarith
  have hΔb_norm : ‖WithLp.toLp 2 Δb‖ = δ := by
    rw [show WithLp.toLp 2 Δb = δ • WithLp.toLp 2 vmin from rfl, norm_smul,
      Real.norm_of_nonneg hδ.le, hvmin_norm, mul_one]
  have hθ_sol : A *ᵥ θ = b := hvmax_eig
  have hθpert_sol : A *ᵥ θ_pert = b + Δb := by
    rw [show θ_pert = vmax + (δ * lamMin⁻¹) • vmin from rfl, Matrix.mulVec_add,
      Matrix.mulVec_smul, hvmax_eig, hvmin_eig, smul_smul,
      show (δ * lamMin⁻¹) * lamMin = δ by field_simp [hlamMin_pos.ne']]
  have hdiff : θ_pert - θ = (δ * lamMin⁻¹) • vmin := by
    ext i
    simp [θ_pert, θ]
  have herr_norm : ‖WithLp.toLp 2 (θ_pert - θ)‖ = lamMin⁻¹ * δ := by
    rw [hdiff, show WithLp.toLp 2 ((δ * lamMin⁻¹) • vmin) = (δ * lamMin⁻¹) • WithLp.toLp 2 vmin
      from rfl, norm_smul, Real.norm_of_nonneg (mul_nonneg hδ.le (inv_nonneg.mpr hlamMin_pos.le)),
      hvmin_norm, mul_one, mul_comm]
  refine ⟨b, Δb, θ, θ_pert, hb_ne, hΔb_norm, hθ_sol, hθpert_sol, ?_, ?_⟩
  · rw [herr_norm, hΔb_norm]
  · rw [herr_norm, hvmax_norm, hΔb_norm, hb_norm, Matrix.PosDef.spectralCond_def]
    change lamMin⁻¹ * δ / 1 = (lamMax / lamMin) * (δ / lamMax)
    have h1 : lamMin ≠ 0 := hlamMin_pos.ne'
    have h2 : lamMax ≠ 0 := hlamMax_pos.ne'
    field_simp

/-- **Concrete `2 × 2` ill-conditioned peaking vs Richardson witness**: for
`A = Matrix.diagonal ![1, (10 : ℝ) ^ (-8 : ℤ)]`, `A` is symmetric positive definite with
`λ_min(A) = 10⁻⁸`, `λ_max(A) = 1`, and `κ₂(A) = 10⁸`:
1. Direct solve suffers `10⁸` peaking amplification: a right-hand-side perturbation of Euclidean
   norm `10⁻⁸` causes a unit parameter error (`‖θ_pert - θ‖₂ = 1`), attaining the full
   `κ₂(A) = 10⁸` relative sensitivity bound.
2. Stationary Richardson iteration with unit step size `α = 1` (requiring no division by the
   small eigenvalue `10⁻⁸`) satisfies `1 ∈ Set.Ioo 0 (2 / λ_max(A))` and keeps the residual norm
   within any prescribed `δ > 0` for all sufficiently large step counts `i ≥ N`. -/
theorem exists_illConditioned_peaking_vs_richardson_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (10 : ℝ) ^ (-8 : ℤ)]
    ∃ hA : A.PosDef,
      hA.isHermitian.isSymm.minEigenvalue = (10 : ℝ) ^ (-8 : ℤ) ∧
      hA.isHermitian.isSymm.maxEigenvalue = 1 ∧
      hA.spectralCond = (10 : ℝ) ^ 8 ∧
      (∃ b Δb θ θ_pert : Fin 2 → ℝ,
        b ≠ 0 ∧ θ ≠ 0 ∧ A *ᵥ θ = b ∧ A *ᵥ θ_pert = b + Δb ∧
        ‖WithLp.toLp 2 Δb‖ = (10 : ℝ) ^ (-8 : ℤ) ∧
        ‖WithLp.toLp 2 (θ_pert - θ)‖ = 1 ∧
        ‖WithLp.toLp 2 (θ_pert - θ)‖ / ‖WithLp.toLp 2 θ‖ =
          hA.spectralCond * (‖WithLp.toLp 2 Δb‖ / ‖WithLp.toLp 2 b‖)) ∧
      ((1 : ℝ) ∈ Set.Ioo 0 (2 / hA.isHermitian.isSymm.maxEigenvalue) ∧
        ∀ (b' ϑ₀ : Fin 2 → ℝ) {δ : ℝ}, 0 < δ →
          ∃ N : ℕ, ∀ i ≥ N,
            ‖WithLp.toLp 2 (A *ᵥ richardsonStationaryIter A 1 b' ϑ₀ i - b')‖ ≤ δ) := by
  dsimp only
  set eps : ℝ := (10 : ℝ) ^ (-8 : ℤ)
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, eps]
  have heps_pos : 0 < eps := by norm_num [eps]
  have heps_le : eps ≤ 1 := by norm_num [eps]
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact heps_pos
  have hquad : ∀ c : Fin 2 → ℝ, dotProduct c (A *ᵥ c) = c 0 ^ 2 + eps * c 1 ^ 2 := fun c ↦ by
    simp [A, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hmin_ge : eps ≤ hA.isHermitian.isSymm.minEigenvalue :=
    hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 0), heps_le]
  have hvmin : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 (1 : Fin 2))
  have heigmin : A *ᵥ (![(0 : ℝ), 1] : Fin 2 → ℝ) = eps • ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
  have hmin_le : hA.isHermitian.isSymm.minEigenvalue ≤ eps :=
    (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hvmin heigmin).1
  have hmax_le : hA.isHermitian.isSymm.maxEigenvalue ≤ 1 :=
    hA.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 1), heps_le]
  have hvmax : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 (0 : Fin 2))
  have heigmax : A *ᵥ (![(1 : ℝ), 0] : Fin 2 → ℝ) = (1 : ℝ) • ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
  have hmax_ge : 1 ≤ hA.isHermitian.isSymm.maxEigenvalue :=
    (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hvmax heigmax).2
  have hmin_eq : hA.isHermitian.isSymm.minEigenvalue = eps := le_antisymm hmin_le hmin_ge
  have hmax_eq : hA.isHermitian.isSymm.maxEigenvalue = 1 := le_antisymm hmax_le hmax_ge
  have hcond_eq : hA.spectralCond = (10 : ℝ) ^ 8 := by
    rw [Matrix.PosDef.spectralCond_def, hmax_eq, hmin_eq]; dsimp [eps]; norm_num
  have norm_vec2 (x y : ℝ) :
      ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  let b : Fin 2 → ℝ := ![1, 0]
  let Δb : Fin 2 → ℝ := ![0, eps]
  let θ : Fin 2 → ℝ := ![1, 0]
  let θ_pert : Fin 2 → ℝ := ![1, 1]
  have hθ_norm : ‖WithLp.toLp 2 θ‖ = 1 := by rw [norm_vec2]; norm_num
  have hΔb_norm : ‖WithLp.toLp 2 Δb‖ = eps := by
    rw [norm_vec2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq heps_pos.le]
  have herr_norm : ‖WithLp.toLp 2 (θ_pert - θ)‖ = 1 := by
    rw [show θ_pert - θ = ![0, 1] by ext i; fin_cases i <;> norm_num [θ_pert, θ], norm_vec2]
    norm_num
  have hrel_eq : ‖WithLp.toLp 2 (θ_pert - θ)‖ / ‖WithLp.toLp 2 θ‖ =
      hA.spectralCond * (‖WithLp.toLp 2 Δb‖ / ‖WithLp.toLp 2 b‖) := by
    rw [herr_norm, hθ_norm, hcond_eq, hΔb_norm]; dsimp [eps]; norm_num
  have hα_mem : (1 : ℝ) ∈ Set.Ioo 0 (2 / hA.isHermitian.isSymm.maxEigenvalue) := by
    rw [hmax_eq]; norm_num
  refine ⟨hA, hmin_eq, hmax_eq, hcond_eq,
    ⟨b, Δb, θ, θ_pert,
      (fun h0 ↦ one_ne_zero (congrFun h0 (0 : Fin 2))),
      (fun h0 ↦ one_ne_zero (congrFun h0 (0 : Fin 2))),
      (by ext i; fin_cases i <;> simp [A, b, θ, Matrix.mulVec_diagonal]),
      (by ext i; fin_cases i <;> simp [A, b, Δb, θ_pert, Matrix.mulVec_diagonal]),
      hΔb_norm, herr_norm, hrel_eq⟩,
    hα_mem, fun b' ϑ₀ {δ} hδ ↦ exists_richardsonSteps_residual_le hA hα_mem b' ϑ₀ hδ⟩

end DirectMethodsPeaking

end Papers.arxiv_2302_08868

end
