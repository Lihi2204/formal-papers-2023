module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v2,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_06535.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Two-Dimensional Error Metrics and Exact Coarse-Graining Parameterization

Autocovariance error metrics (pointwise and time-averaged `L¹` Frobenius norms), non-vanishing
denominator guards for full-model autocovariance, and exact closed-form two-dimensional drift,
rescaling, and autocovariance formulas over `ℝ` under standard Lean axioms.

## Main declarations

- `cgAbsError`, `cgRelError`, `cgL1MeanAbsError`, `cgL1MeanRelError`,
  `cgAutocovFull_frobenius_pos`, `integral_cgAutocovFull_frobenius_pos`.
- `drift2D`, `proj2D`, `orthProj2D`, `posDef_drift2D`, `isOrthogonalComplementRows_proj2D`,
  `proj2D_mul_transpose_self`, `B2D`, `C2D`, `R2D`, `R1_2D`, `R2_2D`, `cgEffectiveDrift_drift2D`,
  `cgRescaling_drift2D`, `cgAutocovFull_drift2D`, `cgAutocovApp1_drift2D`,
  `cgAutocovApp2_drift2D`, `cgAbsError_app1_drift2D`, `cgAbsError_app2_drift2D`,
  `cgRelError_app1_drift2D`, `cgRelError_app2_drift2D`, `R1_2D_zero`, `R2_2D_zero`.

## Source correspondence

Corresponds to `LinearCG_MMS_accepted.tex`:
- Sections 5.0 and 5.1, `\eqref{drift2D}`, `\eqref{proj2D}`, `\eqref{Abs_error}`,
  `\eqref{Rel_Abs_error}`, `\eqref{L1_error}`, `\eqref{Rel_L1_error}`: error metrics,
  denominator positivity guards, `drift2D`, `proj2D`, `orthProj2D`, closed forms `B2D`, `C2D`,
  `R2D`, `R1_2D`, `R2_2D`, `Basic.lean` bridges, and `θ = 0` alignment benchmarks.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_06535
open Asymptotics Filter Matrix MeasureTheory Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. General Autocovariance Error Metrics and Denominator Positivity Guards -/

section ErrorMetrics
/-- Pointwise Frobenius-norm absolute autocovariance error `‖R_approx τ - R_true τ‖`. -/
def cgAbsError {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) : ℝ :=
  ‖R_approx τ - R_true τ‖

/-- Function-level definitional expansion of `cgAbsError`. -/
theorem cgAbsError_def {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) :
    cgAbsError R_approx R_true = fun τ ↦ ‖R_approx τ - R_true τ‖ := by rfl

/-- Evaluation of `cgAbsError` at lag time `τ`. -/
@[simp] theorem cgAbsError_apply {κ : Type*} [Fintype κ]
    (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) :
    cgAbsError R_approx R_true τ = ‖R_approx τ - R_true τ‖ := by rfl

/-- Pointwise Frobenius-norm relative autocovariance error `‖R_approx τ - R_true τ‖ / ‖R_true τ‖`.
-/
def cgRelError {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) : ℝ :=
  ‖R_approx τ - R_true τ‖ / ‖R_true τ‖

/-- Function-level definitional expansion of `cgRelError`. -/
theorem cgRelError_def {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) :
    cgRelError R_approx R_true = fun τ ↦ ‖R_approx τ - R_true τ‖ / ‖R_true τ‖ := by rfl

/-- Evaluation of `cgRelError` at lag time `τ`. -/
@[simp] theorem cgRelError_apply {κ : Type*} [Fintype κ]
    (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) :
    cgRelError R_approx R_true τ = ‖R_approx τ - R_true τ‖ / ‖R_true τ‖ := by rfl

/-- Time-averaged `L¹(0, τ)` absolute autocovariance error
`τ⁻¹ * ∫ t in 0..τ, ‖R_approx t - R_true t‖`. -/
def cgL1MeanAbsError {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) : ℝ :=
  τ⁻¹ * ∫ t in (0 : ℝ)..τ, ‖R_approx t - R_true t‖

/-- Function-level definitional expansion of `cgL1MeanAbsError`. -/
theorem cgL1MeanAbsError_def {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) :
    cgL1MeanAbsError R_approx R_true =
      fun τ ↦ τ⁻¹ * ∫ t in (0 : ℝ)..τ, ‖R_approx t - R_true t‖ := by rfl

/-- Evaluation of `cgL1MeanAbsError` at lag time `τ`. -/
@[simp] theorem cgL1MeanAbsError_apply {κ : Type*} [Fintype κ]
    (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) :
    cgL1MeanAbsError R_approx R_true τ = τ⁻¹ * ∫ t in (0 : ℝ)..τ, ‖R_approx t - R_true t‖ := by rfl

/-- `L¹(0, τ)` relative autocovariance error
`(∫ t in 0..τ, ‖R_approx t - R_true t‖) / (∫ t in 0..τ, ‖R_true t‖)`. -/
def cgL1MeanRelError {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..τ, ‖R_approx t - R_true t‖) / (∫ t in (0 : ℝ)..τ, ‖R_true t‖)

/-- Function-level definitional expansion of `cgL1MeanRelError`. -/
theorem cgL1MeanRelError_def {κ : Type*} [Fintype κ] (R_approx R_true : ℝ → Matrix κ κ ℝ) :
    cgL1MeanRelError R_approx R_true =
      fun τ ↦ (∫ t in (0 : ℝ)..τ, ‖R_approx t - R_true t‖) / (∫ t in (0 : ℝ)..τ, ‖R_true t‖) := by
  rfl

/-- Evaluation of `cgL1MeanRelError` at lag time `τ`. -/
@[simp] theorem cgL1MeanRelError_apply {κ : Type*} [Fintype κ]
    (R_approx R_true : ℝ → Matrix κ κ ℝ) (τ : ℝ) :
    cgL1MeanRelError R_approx R_true τ =
      (∫ t in (0 : ℝ)..τ, ‖R_approx t - R_true t‖) / (∫ t in (0 : ℝ)..τ, ‖R_true t‖) := by rfl

private lemma posDef_isSymm_local {κ : Type*} {M : Matrix κ κ ℝ} (hM : M.PosDef) : M.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hM.isHermitian

private lemma posDef_cgAutocovFull {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] [DecidableEq κ] {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) (τ : ℝ) : (cgAutocovFull β A Φ τ).PosDef := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let M : Matrix ι ι ℝ := (-(τ / 2)) • A
  have h1 : NormedSpace.exp M * A⁻¹ = A⁻¹ * NormedSpace.exp M := by
    refine (exp_mul_eq_mul_exp_of_mul_eq ?_).symm
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul A hAdet,
      Matrix.mul_nonsing_inv A hAdet]
  have hexpT : (NormedSpace.exp M)ᵀ = NormedSpace.exp M := by
    rw [← Matrix.exp_transpose]; congr 1
    rw [Matrix.transpose_smul, (posDef_isSymm_local hA).eq]
  have hadd : M + M = -(τ • A) := by
    dsimp [M]; rw [← add_smul, ← neg_smul]; congr 1; ring
  have hcomm : A⁻¹ * NormedSpace.exp (-(τ • A)) =
      NormedSpace.exp M * A⁻¹ * (NormedSpace.exp M)ᵀ := by
    calc A⁻¹ * NormedSpace.exp (-(τ • A))
        = A⁻¹ * (NormedSpace.exp M * NormedSpace.exp M) := by
          congr 1
          open scoped Matrix.Norms.L2Operator in
          rw [← Matrix.exp_add_of_commute M M (Commute.refl M), hadd]
      _ = (A⁻¹ * NormedSpace.exp M) * NormedSpace.exp M := (Matrix.mul_assoc _ _ _).symm
      _ = NormedSpace.exp M * A⁻¹ * (NormedSpace.exp M)ᵀ := by rw [← h1, hexpT]
  have hmid : (A⁻¹ * NormedSpace.exp (-(τ • A))).PosDef := by
    rw [hcomm]
    have hunit : IsUnit (NormedSpace.exp M) :=
      open scoped Matrix.Norms.L2Operator in Matrix.isUnit_exp M
    have hinj : Function.Injective (NormedSpace.exp M).vecMul :=
      Matrix.vecMul_injective_iff_isUnit.mpr hunit
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.inv.mul_mul_conjTranspose_same hinj
  have hconj : (Φ * (A⁻¹ * NormedSpace.exp (-(τ • A))) * Φᵀ).PosDef :=
    posDef_conj_of_mul_transpose_eq_one hΦ hmid
  rw [cgAutocovFull_apply, Matrix.mul_assoc Φ A⁻¹ (NormedSpace.exp (-(τ • A)))]
  exact hconj.smul (inv_pos.mpr hβ)

/-- The Frobenius norm `‖cgAutocovFull β A Φ τ‖` is strictly positive for all lag times `τ`. -/
theorem cgAutocovFull_frobenius_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) (τ : ℝ) :
    0 < ‖cgAutocovFull β A Φ τ‖ := by
  have hpd := posDef_cgAutocovFull hβ hA hΦ τ
  have htr : 0 < (cgAutocovFull β A Φ τ).trace := hpd.trace_pos
  have hne : cgAutocovFull β A Φ τ ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at htr; exact lt_irrefl 0 htr
  exact norm_pos_iff.mpr hne

/-- The integral `∫ t in 0..τ, ‖cgAutocovFull β A Φ t‖` is strictly positive for `0 < τ`. -/
theorem integral_cgAutocovFull_frobenius_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {β : ℝ} (hβ : 0 < β) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {Φ : Matrix κ ι ℝ} (hΦ : Φ * Φᵀ = 1) {τ : ℝ} (hτ : 0 < τ) :
    0 < ∫ t in (0 : ℝ)..τ, ‖cgAutocovFull β A Φ t‖ := by
  have hcont : Continuous (fun t : ℝ ↦ ‖cgAutocovFull β A Φ t‖) := by
    refine continuous_norm.comp ?_
    have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (-(t • A))) := by
      let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg
    have hfull : cgAutocovFull β A Φ =
        fun t ↦ β⁻¹ • (Φ * A⁻¹ * NormedSpace.exp (-(t • A)) * Φᵀ) := by
      funext t; exact cgAutocovFull_apply β A Φ t
    rw [hfull]
    have hmul : Continuous fun t : ℝ ↦ (Φ * A⁻¹ * NormedSpace.exp (-(t • A)) * Φᵀ) :=
      (continuous_const.matrix_mul hexp).matrix_mul continuous_const
    exact (continuous_const (y := β⁻¹)).smul hmul
  exact intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable 0 τ)
    (fun t ↦ cgAutocovFull_frobenius_pos hβ hA hΦ t) hτ
end ErrorMetrics

/-! ### 2. Two-Dimensional System, Closed Forms, and `Basic.lean` Bridges -/

section TwoDimSystem
/-- Two-dimensional diagonal drift matrix `diag(1, lam)`. -/
def drift2D (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, lam]

/-- Definitional expansion of `drift2D`. -/
theorem drift2D_def (lam : ℝ) : drift2D lam = Matrix.diagonal ![1, lam] := by rfl

/-- Diagonal entry `drift2D lam 0 0 = 1`. -/
theorem drift2D_apply_zero_zero (lam : ℝ) : drift2D lam 0 0 = 1 := by
  simp [drift2D_def]

/-- Off-diagonal entry `drift2D lam 0 1 = 0`. -/
theorem drift2D_apply_zero_one (lam : ℝ) : drift2D lam 0 1 = 0 := by
  simp [drift2D_def]

/-- Off-diagonal entry `drift2D lam 1 0 = 0`. -/
theorem drift2D_apply_one_zero (lam : ℝ) : drift2D lam 1 0 = 0 := by
  simp [drift2D_def]

/-- Diagonal entry `drift2D lam 1 1 = lam`. -/
theorem drift2D_apply_one_one (lam : ℝ) : drift2D lam 1 1 = lam := by
  simp [drift2D_def]

/-- Entrywise characterization of `drift2D`. -/
@[simp] theorem drift2D_apply (lam : ℝ) (i j : Fin 2) :
    drift2D lam i j = Matrix.diagonal ![1, lam] i j := by rfl

/-- Two-dimensional coarse-graining projection `Φ(θ) = (cos θ, sin θ)`. -/
def proj2D (θ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ Fin.cases (Real.cos θ) (fun _ ↦ Real.sin θ) j

/-- Definitional expansion of `proj2D`. -/
theorem proj2D_def (θ : ℝ) :
    proj2D θ = Matrix.of fun _ j ↦ Fin.cases (Real.cos θ) (fun _ ↦ Real.sin θ) j := by rfl

/-- Entry `proj2D θ 0 0 = Real.cos θ`. -/
@[simp] theorem proj2D_apply_zero (θ : ℝ) : proj2D θ 0 0 = Real.cos θ := by
  simp [proj2D_def]

/-- Entry `proj2D θ 0 1 = Real.sin θ`. -/
@[simp] theorem proj2D_apply_one (θ : ℝ) : proj2D θ 0 1 = Real.sin θ := by
  rw [proj2D_def]; rfl

/-- Orthogonal complement projection `Ψ(θ) = (-sin θ, cos θ)` to `proj2D θ`. -/
def orthProj2D (θ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ Fin.cases (-Real.sin θ) (fun _ ↦ Real.cos θ) j

/-- Definitional expansion of `orthProj2D`. -/
theorem orthProj2D_def (θ : ℝ) :
    orthProj2D θ = Matrix.of fun _ j ↦ Fin.cases (-Real.sin θ) (fun _ ↦ Real.cos θ) j := by rfl

/-- Entry `orthProj2D θ 0 0 = -Real.sin θ`. -/
@[simp] theorem orthProj2D_apply_zero (θ : ℝ) : orthProj2D θ 0 0 = -Real.sin θ := by
  simp [orthProj2D_def]

/-- Entry `orthProj2D θ 0 1 = Real.cos θ`. -/
@[simp] theorem orthProj2D_apply_one (θ : ℝ) : orthProj2D θ 0 1 = Real.cos θ := by
  rw [orthProj2D_def]; rfl

/-- Whenever `0 < lam`, `drift2D lam` is symmetric positive definite. -/
theorem posDef_drift2D {lam : ℝ} (hlam : 0 < lam) : (drift2D lam).PosDef := by
  rw [drift2D_def, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · simp
  · simpa using hlam

/-- `orthProj2D θ` is an orthonormal-row complement to `proj2D θ`. -/
theorem isOrthogonalComplementRows_proj2D (θ : ℝ) :
    IsOrthogonalComplementRows (proj2D θ) (orthProj2D θ) := by
  rw [isOrthogonalComplementRows_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [sq] using Real.cos_sq_add_sin_sq θ
  · simpa [sq] using Real.sin_sq_add_cos_sq θ
  · ring
  · simpa [sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa [sq] using Real.sin_sq_add_cos_sq θ

/-- `proj2D θ` has orthonormal rows (`proj2D θ * (proj2D θ)ᵀ = 1`). -/
theorem proj2D_mul_transpose_self (θ : ℝ) : proj2D θ * (proj2D θ)ᵀ = 1 :=
  (isOrthogonalComplementRows_iff.mp (isOrthogonalComplementRows_proj2D θ)).1

/-- Closed-form effective drift scalar `B(λ, θ) = λ / (λ cos²θ + sin²θ)`. -/
def B2D (lam θ : ℝ) : ℝ := lam / (lam * Real.cos θ ^ 2 + Real.sin θ ^ 2)

/-- Definitional expansion of `B2D`. -/
theorem B2D_def (lam θ : ℝ) :
    B2D lam θ = lam / (lam * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rfl

/-- Closed-form rescaling scalar `C(λ, θ) = (λ cos²θ + sin²θ)² / (λ² cos²θ + sin²θ)`. -/
def C2D (lam θ : ℝ) : ℝ :=
  (lam * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 / (lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)

/-- Definitional expansion of `C2D`. -/
theorem C2D_def (lam θ : ℝ) : C2D lam θ =
    (lam * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 / (lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  rfl

/-- Closed-form 2D true equilibrium autocovariance `R(τ)`. -/
def R2D (β lam θ τ : ℝ) : ℝ :=
  β⁻¹ * (Real.exp (-τ) * Real.cos θ ^ 2 + lam⁻¹ * Real.exp (-τ * lam) * Real.sin θ ^ 2)

/-- Definitional expansion of `R2D`. -/
theorem R2D_def (β lam θ τ : ℝ) : R2D β lam θ τ =
    β⁻¹ * (Real.exp (-τ) * Real.cos θ ^ 2 + lam⁻¹ * Real.exp (-τ * lam) * Real.sin θ ^ 2) := by
  rfl

/-- Closed-form 2D Approach 1 equilibrium autocovariance `R₁(τ)`. -/
def R1_2D (β lam θ τ : ℝ) : ℝ :=
  β⁻¹ * (B2D lam θ)⁻¹ * Real.exp (-τ * B2D lam θ)

/-- Definitional expansion of `R1_2D`. -/
theorem R1_2D_def (β lam θ τ : ℝ) :
    R1_2D β lam θ τ = β⁻¹ * (B2D lam θ)⁻¹ * Real.exp (-τ * B2D lam θ) := by rfl

/-- Closed-form 2D Approach 2 equilibrium autocovariance `R₂(τ)`. -/
def R2_2D (β lam θ τ : ℝ) : ℝ :=
  β⁻¹ * (B2D lam θ)⁻¹ * Real.exp (-τ * B2D lam θ * C2D lam θ)

/-- Definitional expansion of `R2_2D`. -/
theorem R2_2D_def (β lam θ τ : ℝ) :
    R2_2D β lam θ τ = β⁻¹ * (B2D lam θ)⁻¹ * Real.exp (-τ * B2D lam θ * C2D lam θ) := by rfl

private lemma drift2D_inv {lam : ℝ} (hlam : 0 < lam) :
    (drift2D lam)⁻¹ = Matrix.diagonal ![1, lam⁻¹] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hlam.ne']

private lemma inv_drift2D_conj {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    (proj2D θ * (drift2D lam)⁻¹ * (proj2D θ)ᵀ) 0 0 = Real.cos θ ^ 2 + lam⁻¹ * Real.sin θ ^ 2 := by
  rw [drift2D_inv hlam]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  simp [proj2D_apply_zero, proj2D_apply_one]; ring

private lemma inv_sq_drift2D_conj {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    ((proj2D θ * ((drift2D lam)⁻¹ ^ 2 : Matrix (Fin 2) (Fin 2) ℝ) * (proj2D θ)ᵀ) :
      Matrix (Fin 1) (Fin 1) ℝ) 0 0 = Real.cos θ ^ 2 + lam⁻¹ ^ 2 * Real.sin θ ^ 2 := by
  rw [drift2D_inv hlam, Matrix.diagonal_pow]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  simp [proj2D_apply_zero, proj2D_apply_one]; ring

private lemma den2D_pos {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    0 < lam * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  by_cases hc : Real.cos θ = 0
  · have hs : Real.sin θ ^ 2 = 1 := by nlinarith
    nlinarith
  · have hc2 : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hc
    nlinarith [sq_nonneg (Real.sin θ)]

private lemma den2D_sq_pos {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    0 < lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 :=
  den2D_pos (sq_pos_of_pos hlam) θ

private lemma inv_B2D_eq {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    (B2D lam θ)⁻¹ = Real.cos θ ^ 2 + lam⁻¹ * Real.sin θ ^ 2 := by
  rw [B2D_def, inv_div]; field_simp

private lemma B2D_pos {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) : 0 < B2D lam θ := by
  rw [B2D_def]; exact div_pos hlam (den2D_pos hlam θ)

private lemma C2D_pos {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) : 0 < C2D lam θ := by
  rw [C2D_def]; exact div_pos (sq_pos_of_pos (den2D_pos hlam θ)) (den2D_sq_pos hlam θ)

/-- Scalar bridge for `cgEffectiveDrift (drift2D lam) (proj2D θ)` when `0 < lam`. -/
theorem cgEffectiveDrift_drift2D {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    cgEffectiveDrift (drift2D lam) (proj2D θ) 0 0 = B2D lam θ := by
  rw [cgEffectiveDrift_def, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
    Ring.inverse_eq_inv, inv_drift2D_conj hlam θ, ← inv_B2D_eq hlam θ, inv_inv]

/-- Scalar bridge for `cgRescaling (drift2D lam) (proj2D θ)` when `0 < lam`. -/
theorem cgRescaling_drift2D {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    cgRescaling (drift2D lam) (proj2D θ) 0 0 = C2D lam θ := by
  have hB : cgEffectiveDrift (drift2D lam) (proj2D θ) 0 0 = B2D lam θ :=
    cgEffectiveDrift_drift2D hlam θ
  have hM : (cgEffectiveDrift (drift2D lam) (proj2D θ) *
      ((proj2D θ * ((drift2D lam)⁻¹ ^ 2 : Matrix (Fin 2) (Fin 2) ℝ) * (proj2D θ)ᵀ) :
        Matrix (Fin 1) (Fin 1) ℝ) *
      cgEffectiveDrift (drift2D lam) (proj2D θ)) 0 0 =
      B2D lam θ ^ 2 * (Real.cos θ ^ 2 + lam⁻¹ ^ 2 * Real.sin θ ^ 2) := by
    let M₁ := cgEffectiveDrift (drift2D lam) (proj2D θ)
    let M₂ : Matrix (Fin 1) (Fin 1) ℝ :=
      proj2D θ * ((drift2D lam)⁻¹ ^ 2 : Matrix (Fin 2) (Fin 2) ℝ) * (proj2D θ)ᵀ
    change (M₁ * M₂ * M₁) 0 0 = _
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [show M₁ 0 0 = B2D lam θ from hB, show M₂ 0 0 = _ from inv_sq_drift2D_conj hlam θ]; ring
  rw [cgRescaling_def, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv,
    hM, B2D_def, C2D_def]
  have hd : lam * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := (den2D_pos hlam θ).ne'
  have hd2 : lam ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := (den2D_sq_pos hlam θ).ne'
  field_simp

/-- Scalar bridge for `cgAutocovFull β (drift2D lam) (proj2D θ)` when `0 < lam`. -/
theorem cgAutocovFull_drift2D (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (θ τ : ℝ) :
    cgAutocovFull β (drift2D lam) (proj2D θ) τ 0 0 = R2D β lam θ τ := by
  have hexp : NormedSpace.exp (-(τ • drift2D lam)) =
      Matrix.diagonal ![Real.exp (-τ), Real.exp (-τ * lam)] := by
    rw [drift2D_def]
    have hsm : -(τ • Matrix.diagonal ![1, lam]) = Matrix.diagonal ![-τ, -τ * lam] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsm, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  rw [cgAutocovFull_apply, Matrix.smul_apply, smul_eq_mul, hexp, drift2D_inv hlam]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    proj2D_apply_zero, proj2D_apply_one, R2D_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add]
  ring

private lemma fin_one_exp {M : Matrix (Fin 1) (Fin 1) ℝ} :
    NormedSpace.exp M 0 0 = Real.exp (M 0 0) := by
  have hdiag : M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  conv_lhs => rw [hdiag, Matrix.exp_diagonal]
  simp [Real.exp_eq_exp_ℝ]

/-- Scalar bridge for `cgAutocovApp1 β (drift2D lam) (proj2D θ)` when `0 < lam`. -/
theorem cgAutocovApp1_drift2D (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (θ τ : ℝ) :
    cgAutocovApp1 β (drift2D lam) (proj2D θ) τ 0 0 = R1_2D β lam θ τ := by
  have hB : cgEffectiveDrift (drift2D lam) (proj2D θ) 0 0 = B2D lam θ :=
    cgEffectiveDrift_drift2D hlam θ
  have hBinv : (cgEffectiveDrift (drift2D lam) (proj2D θ))⁻¹ 0 0 = (B2D lam θ)⁻¹ := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv, hB]
  rw [cgAutocovApp1_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hBinv, fin_one_exp]
  simp [hB, R1_2D_def, mul_assoc, mul_comm τ]

/-- Scalar bridge for `cgAutocovApp2 β (drift2D lam) (proj2D θ)` when `0 < lam`. -/
theorem cgAutocovApp2_drift2D (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (θ τ : ℝ) :
    cgAutocovApp2 β (drift2D lam) (proj2D θ) τ 0 0 = R2_2D β lam θ τ := by
  have hB : cgEffectiveDrift (drift2D lam) (proj2D θ) 0 0 = B2D lam θ :=
    cgEffectiveDrift_drift2D hlam θ
  have hC : cgRescaling (drift2D lam) (proj2D θ) 0 0 = C2D lam θ :=
    cgRescaling_drift2D hlam θ
  have hBinv : (cgEffectiveDrift (drift2D lam) (proj2D θ))⁻¹ 0 0 = (B2D lam θ)⁻¹ := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv, hB]
  rw [cgAutocovApp2_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hBinv, fin_one_exp]
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul, hB, hC, R2_2D_def]
  ring_nf

private lemma frobenius_norm_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  rw [Matrix.frobenius_norm_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs]
  rw [← Real.sqrt_eq_rpow]
  simpa using Real.sqrt_sq_eq_abs (M 0 0)

/-- Bridge between `cgAbsError` for Approach 1 and scalar `|R1_2D - R2D|`. -/
theorem cgAbsError_app1_drift2D (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (θ τ : ℝ) :
    cgAbsError (cgAutocovApp1 β (drift2D lam) (proj2D θ))
      (cgAutocovFull β (drift2D lam) (proj2D θ)) τ = |R1_2D β lam θ τ - R2D β lam θ τ| := by
  rw [cgAbsError_apply, frobenius_norm_fin_one, Matrix.sub_apply,
    cgAutocovApp1_drift2D β hlam θ τ, cgAutocovFull_drift2D β hlam θ τ]

/-- Bridge between `cgAbsError` for Approach 2 and scalar `|R2_2D - R2D|`. -/
theorem cgAbsError_app2_drift2D (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (θ τ : ℝ) :
    cgAbsError (cgAutocovApp2 β (drift2D lam) (proj2D θ))
      (cgAutocovFull β (drift2D lam) (proj2D θ)) τ = |R2_2D β lam θ τ - R2D β lam θ τ| := by
  rw [cgAbsError_apply, frobenius_norm_fin_one, Matrix.sub_apply,
    cgAutocovApp2_drift2D β hlam θ τ, cgAutocovFull_drift2D β hlam θ τ]

/-- Bridge between `cgRelError` for Approach 1 and scalar `|R1_2D - R2D| / |R2D|`. -/
theorem cgRelError_app1_drift2D (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (θ τ : ℝ) :
    cgRelError (cgAutocovApp1 β (drift2D lam) (proj2D θ))
      (cgAutocovFull β (drift2D lam) (proj2D θ)) τ =
      |R1_2D β lam θ τ - R2D β lam θ τ| / |R2D β lam θ τ| := by
  rw [cgRelError_apply, frobenius_norm_fin_one, frobenius_norm_fin_one, Matrix.sub_apply,
    cgAutocovApp1_drift2D β hlam θ τ, cgAutocovFull_drift2D β hlam θ τ]

/-- Bridge between `cgRelError` for Approach 2 and scalar `|R2_2D - R2D| / |R2D|`. -/
theorem cgRelError_app2_drift2D (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (θ τ : ℝ) :
    cgRelError (cgAutocovApp2 β (drift2D lam) (proj2D θ))
      (cgAutocovFull β (drift2D lam) (proj2D θ)) τ =
      |R2_2D β lam θ τ - R2D β lam θ τ| / |R2D β lam θ τ| := by
  rw [cgRelError_apply, frobenius_norm_fin_one, frobenius_norm_fin_one, Matrix.sub_apply,
    cgAutocovApp2_drift2D β hlam θ τ, cgAutocovFull_drift2D β hlam θ τ]

/-- Exact alignment benchmark at `θ = 0`: `R1_2D β lam 0 τ = R2D β lam 0 τ` for `lam ≠ 0`. -/
theorem R1_2D_zero (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (τ : ℝ) :
    R1_2D β lam 0 τ = R2D β lam 0 τ := by
  simp [R1_2D_def, R2D_def, B2D_def, div_self hlam]

/-- Exact alignment benchmark at `θ = 0`: `R2_2D β lam 0 τ = R2D β lam 0 τ` for `lam ≠ 0`. -/
theorem R2_2D_zero (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (τ : ℝ) :
    R2_2D β lam 0 τ = R2D β lam 0 τ := by
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  simp [R2_2D_def, R2D_def, B2D_def, C2D_def, div_self hlam, div_self hlam2]
end TwoDimSystem

end Papers.arxiv_2302_06535
