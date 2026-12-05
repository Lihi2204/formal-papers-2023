module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Approximate Linear Solutions, Central Ellipsoids, and Least-Squares Residuals

This module formalizes the foundational definitions of Section 2 of Chun Lau and Bahman Kalantari,
*"On the Performance of a Novel Class of Linear System Solvers and Comparison with State-of-The-Art
Algorithms"* (`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Residual-based `ε`-approximate solutions (`IsApproxLinearSol`, `IsApproxNormalSol`)**:
   `ε`-approximate solutions of `A x = b` and of the normal equation `Aᵀ A x = Aᵀ b`, monotonicity
   in `ε`, exact-solution and Moore–Penrose least-squares specializations, and `2 × 2` separation
   witnesses.
2. **Central closed and open ellipsoids (`ellipsoid`, `openEllipsoid`)**: images
   `E_{A, ρ} = {A x : ‖x‖ ≤ ρ}` and `E°_{A, ρ} = {A x : ‖x‖ < ρ}` of central Euclidean balls,
   convexity, compactness, closedness, operator-norm bounds, topological interior identification
   `openEllipsoid A ρ = interior (ellipsoid A ρ)` for nonsingular square matrices (`0 < ρ`), and
   `2 × 2` rank-deficient separation (`interior (ellipsoid A ρ) = ∅ ≠ openEllipsoid A ρ` for
   `diag(1, 0)`).
3. **Least-squares residuals (`leastSquaresResidual`)**: the transposed residual
   `Aᵀ (b - A x) = Aᵀ b - Aᵀ A x`, equivalence of vanishing least-squares residual with
   `Matrix.IsLeastSquaresSol`, and residual-norm characterizations of `IsApproxLinearSol` and
   `IsApproxNormalSol`.

## Main declarations

- `Papers.arxiv_2304_12168.IsApproxLinearSol`, `Papers.arxiv_2304_12168.IsApproxNormalSol`:
  `ε`-approximate solutions of `A x = b` and `Aᵀ A x = Aᵀ b`.
- `Papers.arxiv_2304_12168.ellipsoid`, `Papers.arxiv_2304_12168.openEllipsoid`,
  `Papers.arxiv_2304_12168.openEllipsoid_eq_interior_ellipsoid_of_isUnit`,
  `Papers.arxiv_2304_12168.interior_ellipsoid_diagonal_one_zero_eq_empty`.
- `Papers.arxiv_2304_12168.leastSquaresResidual`,
  `Papers.arxiv_2304_12168.leastSquaresResidual_eq_sub`,
  `Papers.arxiv_2304_12168.leastSquaresResidual_eq_zero_iff_isLeastSquaresSol`,
  `Papers.arxiv_2304_12168.isApproxNormalSol_iff_norm_leastSquaresResidual_le`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section `\label{sec2}`:
  - Definition 1 (lines 133–139): `IsApproxLinearSol`, `IsApproxNormalSol`.
  - Equation (1) & open ellipsoid (lines 142–146, 154): `ellipsoid`, `openEllipsoid`,
    `openEllipsoid_eq_interior_ellipsoid_of_isUnit`,
    `interior_ellipsoid_diagonal_one_zero_eq_empty`.
  - Definition 4 (eq. 2, lines 224–231): `Matrix.linearResidual`, `leastSquaresResidual`,
    `isApproxLinearSol_iff_norm_linearResidual_le`,
    `isApproxNormalSol_iff_norm_leastSquaresResidual_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Residual-based `ε`-approximate linear and normal solutions -/

section ApproxLinearSol
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace ℝ n` is an *`ε`-approximate solution* of `A x = b` if
`‖A.toEuclideanLin x - b‖ ≤ ε`. -/
def IsApproxLinearSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  ‖A.toEuclideanLin x - b‖ ≤ ε
/-- Definitional unfolding of `IsApproxLinearSol`. -/
theorem isApproxLinearSol_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) :
    IsApproxLinearSol A b ε x ↔ ‖A.toEuclideanLin x - b‖ ≤ ε := Iff.rfl
@[simp, grind =]
theorem isApproxLinearSol_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} :
    IsApproxLinearSol A b ε x ↔ ‖A.toEuclideanLin x - b‖ ≤ ε := Iff.rfl
/-- Characterization of `IsApproxLinearSol` in terms of `Matrix.linearResidual`. -/
theorem isApproxLinearSol_iff_norm_linearResidual_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x : EuclideanSpace ℝ n} :
    IsApproxLinearSol A b ε x ↔ ‖A.linearResidual b x‖ ≤ ε := by
  rw [isApproxLinearSol_iff, linearResidual_def, norm_sub_rev]
/-- Any `ε`-approximate linear solution forces `0 ≤ ε`. -/
theorem IsApproxLinearSol.nonneg {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxLinearSol A b ε x) : 0 ≤ ε :=
  (norm_nonneg _).trans h
/-- Monotonicity of `IsApproxLinearSol` in the tolerance `ε`. -/
theorem IsApproxLinearSol.mono {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε₁ ε₂ : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxLinearSol A b ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsApproxLinearSol A b ε₂ x :=
  h.trans hε
/-- Every exact solution `A.toEuclideanLin x = b` is an `ε`-approximate solution for `0 ≤ ε`. -/
theorem isApproxLinearSol_of_toEuclideanLin_eq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x : EuclideanSpace ℝ n} (hx : A.toEuclideanLin x = b) (hε : 0 ≤ ε) :
    IsApproxLinearSol A b ε x := by
  simpa [hx] using hε
/-- At tolerance `ε = 0`, `IsApproxLinearSol` holds if and only if
`A.toEuclideanLin x = b`. -/
@[grind =]
theorem isApproxLinearSol_zero_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    IsApproxLinearSol A b 0 x ↔ A.toEuclideanLin x = b := by
  rw [isApproxLinearSol_iff, norm_le_zero_iff, sub_eq_zero]

end ApproxLinearSol

section ApproxNormalSol
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A vector `x : EuclideanSpace ℝ n` is an *`ε`-approximate solution of the normal equation*
`Aᵀ A x = Aᵀ b` if `‖(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b‖ ≤ ε`. -/
def IsApproxNormalSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  ‖(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b‖ ≤ ε
/-- Definitional unfolding of `IsApproxNormalSol`. -/
theorem isApproxNormalSol_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x : EuclideanSpace ℝ n) :
    IsApproxNormalSol A b ε x ↔ ‖(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b‖ ≤ ε := Iff.rfl
@[simp, grind =]
theorem isApproxNormalSol_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} :
    IsApproxNormalSol A b ε x ↔ ‖(Aᵀ * A).toEuclideanLin x - Aᵀ.toEuclideanLin b‖ ≤ ε := Iff.rfl
/-- `x` is an `ε`-approximate normal-equation solution for `(A, b)` if and only if `x` is an
`ε`-approximate linear solution for `(Aᵀ * A, Aᵀ.toEuclideanLin b)`. -/
@[grind =]
theorem isApproxNormalSol_iff_isApproxLinearSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x : EuclideanSpace ℝ n} :
    IsApproxNormalSol A b ε x ↔ IsApproxLinearSol (Aᵀ * A) (Aᵀ.toEuclideanLin b) ε x := Iff.rfl
/-- Any `ε`-approximate normal-equation solution forces `0 ≤ ε`. -/
theorem IsApproxNormalSol.nonneg {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxNormalSol A b ε x) : 0 ≤ ε :=
  (norm_nonneg _).trans h
/-- Monotonicity of `IsApproxNormalSol` in the tolerance `ε`. -/
theorem IsApproxNormalSol.mono {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε₁ ε₂ : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsApproxNormalSol A b ε₁ x) (hε : ε₁ ≤ ε₂) :
    IsApproxNormalSol A b ε₂ x :=
  h.trans hε
/-- Over `ℝ`, `x` is a Euclidean least-squares minimizer for `(A, b)` if and only if
`(Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b`. -/
theorem isLeastSquaresSol_iff_transpose_normal_eq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    A.IsLeastSquaresSol b x ↔ (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (isLeastSquaresSol_iff_normal_eq (A := A) (b := b) (x := x))
/-- Every Euclidean least-squares minimizer `x` for `(A, b)` is an `ε`-approximate normal-equation
solution for every `0 ≤ ε`. -/
theorem isApproxNormalSol_of_isLeastSquaresSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε : ℝ} {x : EuclideanSpace ℝ n} (hx : A.IsLeastSquaresSol b x) (hε : 0 ≤ ε) :
    IsApproxNormalSol A b ε x :=
  isApproxLinearSol_of_toEuclideanLin_eq (isLeastSquaresSol_iff_transpose_normal_eq.mp hx) hε
/-- The Moore–Penrose minimum-norm least-squares vector `A.pinv.toEuclideanLin b` is an
`ε`-approximate normal-equation solution for every `0 ≤ ε`. -/
theorem isApproxNormalSol_pinv (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {ε : ℝ}
    (hε : 0 ≤ ε) :
    IsApproxNormalSol A b ε (A.pinv.toEuclideanLin b) :=
  isApproxNormalSol_of_isLeastSquaresSol (isLeastSquaresSol_pinv A b) hε
/-- At tolerance `ε = 0`, `IsApproxNormalSol` holds if and only if `x` is a Euclidean
least-squares minimizer for `(A, b)`. -/
theorem isApproxNormalSol_zero_iff_isLeastSquaresSol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    IsApproxNormalSol A b 0 x ↔ A.IsLeastSquaresSol b x := by
  rw [isApproxNormalSol_iff_isApproxLinearSol, isApproxLinearSol_zero_iff,
    isLeastSquaresSol_iff_transpose_normal_eq]

end ApproxNormalSol

section ApproxSolWitnesses

private lemma norm_sq_toLp_fin_two (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_fin_two_eq {u v r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have hsq := (norm_sq_toLp_fin_two u v).trans h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))]

private lemma norm_sq_sub_toLp_fin_two (u₁ v₁ u₂ v₂ : ℝ) :
    ‖(WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![u₂, v₂]‖ ^ 2 =
      (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
  have hsub : (WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![u₂, v₂] =
      WithLp.toLp 2 ![u₁ - u₂, v₁ - v₂] :=
    WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp)
  rw [hsub, norm_sq_toLp_fin_two]

private lemma diagonal_toEuclideanLin_fin_two (d₀ d₁ u v : ℝ) :
    (diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![d₀ * u, d₁ * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])

/-- Non-exact positive separation witness for `IsApproxLinearSol` on `Fin 2` (`0 < ε`). -/
theorem exists_isApproxLinearSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ A.toEuclideanLin x ≠ b ∧ IsApproxLinearSol A b ε x := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x := by simp [toEuclideanLin]
  refine ⟨1, b, x, 1 / 2, by norm_num, fun h ↦ ?_, ?_⟩
  · rw [h1] at h
    have h0 : (3 / 4 : ℝ) = 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  · rw [isApproxLinearSol_iff, h1]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_sub_toLp_fin_two]; norm_num)

/-- Negative separation witness for `IsApproxLinearSol` on `Fin 2` (`0 < ε`). -/
theorem exists_not_isApproxLinearSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ ¬ IsApproxLinearSol A b ε x := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hb : ‖b‖ = 1 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  refine ⟨1, b, 0, 1 / 2, by norm_num, ?_⟩
  rw [isApproxLinearSol_iff, map_zero, zero_sub, norm_neg, hb]; norm_num

/-- Non-exact positive separation witness for `IsApproxNormalSol` on an inconsistent `Fin 2`
system (`0 < ε`). -/
theorem exists_isApproxNormalSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ ¬ A.IsLeastSquaresSol b x ∧ IsApproxNormalSol A b ε x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 0]
  have hATA : Aᵀ * A = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAT : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAx : A.toEuclideanLin x = WithLp.toLp 2 ![3 / 4, 0] := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 (3 / 4) 0
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![1, 0] := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 1
  refine ⟨A, b, x, 1 / 2, by norm_num, ?_, ?_⟩
  · rw [isLeastSquaresSol_iff_transpose_normal_eq, hATA, hAT, hAx, hAb]
    intro h
    have h0 : (3 / 4 : ℝ) = 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  · rw [isApproxNormalSol_iff, hATA, hAT, hAx, hAb]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_sub_toLp_fin_two]; norm_num)

/-- Negative separation witness for `IsApproxNormalSol` on `Fin 2` (`0 < ε`). -/
theorem exists_not_isApproxNormalSol_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ ¬ IsApproxNormalSol A b ε x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hAT : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![1, 0] := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 1 1
  have hnorm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  refine ⟨A, b, 0, 1 / 2, by norm_num, ?_⟩
  rw [isApproxNormalSol_iff, map_zero, hAT, hAb, zero_sub, norm_neg, hnorm]; norm_num

end ApproxSolWitnesses

/-! ### Central closed and open ellipsoids `E_{A, ρ}` and `E°_{A, ρ}` -/

section EllipsoidDefs

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- The central closed ellipsoid `E_{A, ρ} = {y | ∃ x, ‖x‖ ≤ ρ ∧ A x = y}` of radius `ρ`
associated with `A : Matrix m n ℝ`. -/
def ellipsoid (A : Matrix m n ℝ) (ρ : ℝ) : Set (EuclideanSpace ℝ m) :=
  {y | ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ ρ ∧ A.toEuclideanLin x = y}
/-- Definitional unfolding of `ellipsoid`. -/
theorem ellipsoid_def (A : Matrix m n ℝ) (ρ : ℝ) :
    ellipsoid A ρ = {y | ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ ρ ∧ A.toEuclideanLin x = y} := rfl
@[simp, grind =]
theorem mem_ellipsoid_iff {A : Matrix m n ℝ} {ρ : ℝ} {y : EuclideanSpace ℝ m} :
    y ∈ ellipsoid A ρ ↔ ∃ x : EuclideanSpace ℝ n, ‖x‖ ≤ ρ ∧ A.toEuclideanLin x = y := Iff.rfl
/-- `ellipsoid A ρ` is the linear image of `Metric.closedBall 0 ρ` under `A.toEuclideanLin`. -/
theorem ellipsoid_eq_image_closedBall (A : Matrix m n ℝ) (ρ : ℝ) :
    ellipsoid A ρ = A.toEuclideanLin '' Metric.closedBall 0 ρ := by
  ext y; simp [Metric.mem_closedBall, dist_zero_right]
/-- For `0 ≤ ρ`, the origin belongs to `ellipsoid A ρ`. -/
theorem zero_mem_ellipsoid (A : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : EuclideanSpace ℝ m) ∈ ellipsoid A ρ := ⟨0, by simpa using hρ, map_zero _⟩
/-- For `ρ < 0`, `ellipsoid A ρ` is empty. -/
theorem ellipsoid_eq_empty_of_lt_zero (A : Matrix m n ℝ) {ρ : ℝ} (hρ : ρ < 0) :
    ellipsoid A ρ = ∅ := by
  ext y
  simp only [mem_ellipsoid_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun x hx _ ↦ (hρ.trans_le (norm_nonneg x)).not_ge hx
/-- Central symmetry of `ellipsoid A ρ`: if `y ∈ ellipsoid A ρ`, then `-y ∈ ellipsoid A ρ`. -/
theorem neg_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ∈ ellipsoid A ρ) : -y ∈ ellipsoid A ρ := by
  obtain ⟨x, hx, rfl⟩ := hy; exact ⟨-x, by simpa using hx, map_neg _ x⟩
/-- Negation invariance `-y ∈ ellipsoid A ρ ↔ y ∈ ellipsoid A ρ`. -/
@[grind =]
theorem neg_mem_ellipsoid_iff {A : Matrix m n ℝ} {ρ : ℝ} {y : EuclideanSpace ℝ m} :
    -y ∈ ellipsoid A ρ ↔ y ∈ ellipsoid A ρ :=
  ⟨fun h ↦ by simpa using neg_mem_ellipsoid h, neg_mem_ellipsoid⟩
/-- Convexity of the central closed ellipsoid `ellipsoid A ρ`. -/
theorem convex_ellipsoid (A : Matrix m n ℝ) (ρ : ℝ) : Convex ℝ (ellipsoid A ρ) := by
  rw [ellipsoid_eq_image_closedBall]; exact (convex_closedBall 0 ρ).linear_image A.toEuclideanLin
/-- Monotonicity of `ellipsoid A ρ` with respect to the radius `ρ`. -/
theorem ellipsoid_mono {A : Matrix m n ℝ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    ellipsoid A ρ₁ ⊆ ellipsoid A ρ₂ := fun _ ⟨x, hx, hAx⟩ ↦ ⟨x, hx.trans hρ, hAx⟩
/-- If `‖x‖ ≤ ρ`, then `A.toEuclideanLin x ∈ ellipsoid A ρ`. -/
theorem toEuclideanLin_mem_ellipsoid_of_norm_le {A : Matrix m n ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ ρ) : A.toEuclideanLin x ∈ ellipsoid A ρ := ⟨x, hx, rfl⟩

/-- The central open-ball image `E°_{A, ρ} = {y | ∃ x, ‖x‖ < ρ ∧ A x = y}` associated with
`A : Matrix m n ℝ` and radius `ρ`. -/
def openEllipsoid (A : Matrix m n ℝ) (ρ : ℝ) : Set (EuclideanSpace ℝ m) :=
  {y | ∃ x : EuclideanSpace ℝ n, ‖x‖ < ρ ∧ A.toEuclideanLin x = y}
/-- Definitional unfolding of `openEllipsoid`. -/
theorem openEllipsoid_def (A : Matrix m n ℝ) (ρ : ℝ) :
    openEllipsoid A ρ = {y | ∃ x : EuclideanSpace ℝ n, ‖x‖ < ρ ∧ A.toEuclideanLin x = y} := rfl
@[simp, grind =]
theorem mem_openEllipsoid_iff {A : Matrix m n ℝ} {ρ : ℝ} {y : EuclideanSpace ℝ m} :
    y ∈ openEllipsoid A ρ ↔ ∃ x : EuclideanSpace ℝ n, ‖x‖ < ρ ∧ A.toEuclideanLin x = y := Iff.rfl
/-- `openEllipsoid A ρ` is the linear image of `Metric.ball 0 ρ` under `A.toEuclideanLin`. -/
theorem openEllipsoid_eq_image_ball (A : Matrix m n ℝ) (ρ : ℝ) :
    openEllipsoid A ρ = A.toEuclideanLin '' Metric.ball 0 ρ := by
  ext y; simp [Metric.mem_ball, dist_zero_right]
/-- `openEllipsoid A ρ` is contained in `ellipsoid A ρ`. -/
theorem openEllipsoid_subset_ellipsoid (A : Matrix m n ℝ) (ρ : ℝ) :
    openEllipsoid A ρ ⊆ ellipsoid A ρ := fun _ ⟨x, hx, hAx⟩ ↦ ⟨x, hx.le, hAx⟩
/-- For `0 < ρ`, the origin belongs to `openEllipsoid A ρ`. -/
theorem zero_mem_openEllipsoid (A : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (0 : EuclideanSpace ℝ m) ∈ openEllipsoid A ρ := ⟨0, by simpa using hρ, map_zero _⟩
/-- For `ρ ≤ 0`, `openEllipsoid A ρ` is empty. -/
theorem openEllipsoid_eq_empty_of_le_zero (A : Matrix m n ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    openEllipsoid A ρ = ∅ := by
  ext y
  simp only [mem_openEllipsoid_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun x hx _ ↦ (hρ.trans (norm_nonneg x)).not_gt hx
/-- Central symmetry of `openEllipsoid A ρ`. -/
theorem neg_mem_openEllipsoid {A : Matrix m n ℝ} {ρ : ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ∈ openEllipsoid A ρ) : -y ∈ openEllipsoid A ρ := by
  obtain ⟨x, hx, rfl⟩ := hy; exact ⟨-x, by simpa using hx, map_neg _ x⟩
/-- Convexity of `openEllipsoid A ρ`. -/
theorem convex_openEllipsoid (A : Matrix m n ℝ) (ρ : ℝ) : Convex ℝ (openEllipsoid A ρ) := by
  rw [openEllipsoid_eq_image_ball]; exact (convex_ball 0 ρ).linear_image A.toEuclideanLin
/-- Monotonicity of `openEllipsoid A ρ` with respect to the radius `ρ`. -/
theorem openEllipsoid_mono {A : Matrix m n ℝ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    openEllipsoid A ρ₁ ⊆ openEllipsoid A ρ₂ := fun _ ⟨x, hx, hAx⟩ ↦ ⟨x, hx.trans_le hρ, hAx⟩
/-- Strict radius inclusion `ellipsoid A ρ₁ ⊆ openEllipsoid A ρ₂` whenever `ρ₁ < ρ₂`. -/
theorem ellipsoid_subset_openEllipsoid_of_lt {A : Matrix m n ℝ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ < ρ₂) :
    ellipsoid A ρ₁ ⊆ openEllipsoid A ρ₂ := fun _ ⟨x, hx, hAx⟩ ↦ ⟨x, hx.trans_lt hρ, hAx⟩
/-- If `‖x‖ < ρ`, then `A.toEuclideanLin x ∈ openEllipsoid A ρ`. -/
theorem toEuclideanLin_mem_openEllipsoid_of_norm_lt {A : Matrix m n ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ < ρ) : A.toEuclideanLin x ∈ openEllipsoid A ρ :=
  ⟨x, hx, rfl⟩
/-- Non-membership in `openEllipsoid A ρ` is equivalent to every preimage of `b` under
`A.toEuclideanLin` having Euclidean norm at least `ρ`. -/
theorem not_mem_openEllipsoid_iff {A : Matrix m n ℝ} {ρ : ℝ} {b : EuclideanSpace ℝ m} :
    b ∉ openEllipsoid A ρ ↔ ∀ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b → ρ ≤ ‖x‖ := by
  simp only [mem_openEllipsoid_iff, not_exists, not_and]
  exact ⟨fun h x hx ↦ by_contra fun hlt ↦ h x (lt_of_not_ge hlt) hx,
    fun h x hlt hx ↦ (h x hx).not_gt hlt⟩

end EllipsoidDefs

section EllipsoidCompact
variable {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]

/-- Compactness of `ellipsoid A ρ` in `EuclideanSpace ℝ m`. -/
theorem isCompact_ellipsoid (A : Matrix m n ℝ) (ρ : ℝ) : IsCompact (ellipsoid A ρ) := by
  cases nonempty_fintype m
  rw [ellipsoid_eq_image_closedBall]
  exact (isCompact_closedBall 0 ρ).image A.toEuclideanLin.continuous_of_finiteDimensional
/-- Closedness of `ellipsoid A ρ` in `EuclideanSpace ℝ m`. -/
theorem isClosed_ellipsoid (A : Matrix m n ℝ) (ρ : ℝ) : IsClosed (ellipsoid A ρ) := by
  cases nonempty_fintype m; exact (isCompact_ellipsoid A ρ).isClosed

end EllipsoidCompact

section EllipsoidNormBound
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Operator-norm bound on `ellipsoid A ρ`: every `y ∈ ellipsoid A ρ` satisfies
`‖y‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ρ`. -/
theorem norm_le_opNorm_mul_of_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ∈ ellipsoid A ρ) : ‖y‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ρ := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact (A.toEuclideanLin.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

open scoped Matrix.Norms.L2Operator in
/-- Spectral `L2Operator` norm bound on `ellipsoid A ρ`: every `y ∈ ellipsoid A ρ` satisfies
`‖y‖ ≤ ‖A‖ * ρ`. -/
theorem norm_le_l2_opNorm_mul_of_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {y : EuclideanSpace ℝ m} (hy : y ∈ ellipsoid A ρ) : ‖y‖ ≤ ‖A‖ * ρ := by
  rw [l2_opNorm_def]; exact norm_le_opNorm_mul_of_mem_ellipsoid hy

end EllipsoidNormBound

section EllipsoidSquareTopology
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- When `A : Matrix m m ℝ` is invertible, `openEllipsoid A ρ` is open in `EuclideanSpace ℝ m`. -/
theorem isOpen_openEllipsoid_of_isUnit {A : Matrix m m ℝ} (hA : IsUnit A) (ρ : ℝ) :
    IsOpen (openEllipsoid A ρ) := by
  let e := A.toEuclideanCLE (A.isUnit_iff_isUnit_det.mp hA).ne_zero
  have himg : openEllipsoid A ρ = e '' Metric.ball 0 ρ := by
    rw [openEllipsoid_eq_image_ball]; ext y; simp [e]
  rw [himg]; exact e.toHomeomorph.isOpenMap _ Metric.isOpen_ball

/-- When `A : Matrix m m ℝ` is invertible (`IsUnit A`) and `0 < ρ`, `openEllipsoid A ρ` coincides
with the topological `interior` of `ellipsoid A ρ`. -/
theorem openEllipsoid_eq_interior_ellipsoid_of_isUnit {A : Matrix m m ℝ} (hA : IsUnit A) {ρ : ℝ}
    (hρ : 0 < ρ) : openEllipsoid A ρ = interior (ellipsoid A ρ) := by
  let e := A.toEuclideanCLE (A.isUnit_iff_isUnit_det.mp hA).ne_zero
  have hopen : openEllipsoid A ρ = e '' Metric.ball 0 ρ := by
    rw [openEllipsoid_eq_image_ball]; ext y; simp [e]
  have hclosed : ellipsoid A ρ = e '' Metric.closedBall 0 ρ := by
    rw [ellipsoid_eq_image_closedBall]; ext y; simp [e]
  have hball : interior (Metric.closedBall (0 : EuclideanSpace ℝ m) ρ) = Metric.ball 0 ρ := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ m) with hsub | _
    · have hcb : Metric.closedBall (0 : EuclideanSpace ℝ m) ρ = Set.univ := by
        ext x; simp [Subsingleton.elim x 0, hρ.le]
      have hb : Metric.ball (0 : EuclideanSpace ℝ m) ρ = Set.univ := by
        ext x; simp [Subsingleton.elim x 0, hρ]
      rw [hcb, hb, interior_univ]
    · exact interior_closedBall 0 hρ.ne'
  have himg : e '' interior (Metric.closedBall (0 : EuclideanSpace ℝ m) ρ) =
      interior (e '' Metric.closedBall 0 ρ) :=
    e.toHomeomorph.image_interior (Metric.closedBall 0 ρ)
  rw [hopen, hclosed, ← himg, hball]

/-- For the singular `2 × 2` projection `A = diag(1, 0)` and any `0 < ρ`, `interior (ellipsoid A ρ)`
is empty whereas `openEllipsoid A ρ` is nonempty, separating `openEllipsoid` from the
ambient topological interior. -/
theorem interior_ellipsoid_diagonal_one_zero_eq_empty {ρ : ℝ} (hρ : 0 < ρ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    interior (ellipsoid A ρ) = ∅ ∧ openEllipsoid A ρ ≠ ∅ ∧
      interior (ellipsoid A ρ) ≠ openEllipsoid A ρ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  have hint : interior (ellipsoid A ρ) = ∅ := by
    ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy
    obtain ⟨r, hr, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hball : Metric.ball y r ⊆ ellipsoid A ρ := hball_int.trans interior_subset
    obtain ⟨x₀, _, hx₀⟩ := hball (Metric.mem_ball_self hr)
    have hy1 : y.ofLp 1 = 0 := by
      simpa [A, toLpLin_apply, mulVec_diagonal] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hx₀.symm
    let z : EuclideanSpace ℝ (Fin 2) := y + (r / 2) • EuclideanSpace.single 1 1
    have hz_ball : z ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    obtain ⟨x₁, _, hx₁⟩ := hball hz_ball
    have hz1 : z.ofLp 1 = 0 := by
      simpa [A, toLpLin_apply, mulVec_diagonal] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hx₁.symm
    have hz1_pos : z.ofLp 1 = r / 2 := by simp [z, hy1, EuclideanSpace.single]
    linarith
  have hne : openEllipsoid A ρ ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨0, zero_mem_openEllipsoid A hρ⟩
  exact ⟨hint, hne, fun h ↦ hne (hint ▸ h.symm)⟩

/-- Existential `Fin 2` witness that `interior (ellipsoid A ρ) = ∅ ≠ openEllipsoid A ρ` for
`0 < ρ`. -/
theorem exists_interior_ellipsoid_eq_empty_ne_openEllipsoid_fin_two {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A = diagonal ![1, 0] ∧ interior (ellipsoid A ρ) = ∅ ∧
        interior (ellipsoid A ρ) ≠ openEllipsoid A ρ := by
  obtain ⟨h1, _, h3⟩ := interior_ellipsoid_diagonal_one_zero_eq_empty hρ
  exact ⟨diagonal ![1, 0], rfl, h1, h3⟩

end EllipsoidSquareTopology

/-! ### Least-squares residual -/

section LeastSquaresResidual
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Euclidean *least-squares residual* `Aᵀ (b - A x) = Aᵀ.toEuclideanLin (A.linearResidual b x)`
of a candidate vector `x : EuclideanSpace ℝ n` for `A x = b`. -/
noncomputable def leastSquaresResidual (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  Aᵀ.toEuclideanLin (A.linearResidual b x)
/-- Definitional expansion of `leastSquaresResidual`. -/
theorem leastSquaresResidual_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    leastSquaresResidual A b x = Aᵀ.toEuclideanLin (A.linearResidual b x) := rfl
@[simp, grind =]
theorem ofLp_leastSquaresResidual (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    (leastSquaresResidual A b x).ofLp = Aᵀ *ᵥ (b.ofLp - A *ᵥ x.ofLp) := by
  rw [leastSquaresResidual_def, toLpLin_apply, ofLp_linearResidual]
@[simp, grind =]
theorem leastSquaresResidual_zero_right (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    leastSquaresResidual A b 0 = Aᵀ.toEuclideanLin b := by simp [leastSquaresResidual_def]
@[simp, grind =]
theorem leastSquaresResidual_zero_matrix (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    leastSquaresResidual (0 : Matrix m n ℝ) b x = 0 := by simp [leastSquaresResidual_def]
@[simp, grind =]
theorem leastSquaresResidual_self (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    leastSquaresResidual A (A.toEuclideanLin x) x = 0 := by simp [leastSquaresResidual_def]
/-- Normal-equation expansion `leastSquaresResidual A b x = Aᵀ b - (Aᵀ * A) x`. -/
theorem leastSquaresResidual_eq_sub (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    leastSquaresResidual A b x = Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin x := by
  rw [leastSquaresResidual_def, linearResidual_def, map_sub]
  simp [toEuclideanLin, toLpLin_mul_same]
/-- The least-squares residual vanishes if and only if `x` is a Euclidean least-squares minimizer
for `(A, b)`. -/
theorem leastSquaresResidual_eq_zero_iff_isLeastSquaresSol {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} :
    leastSquaresResidual A b x = 0 ↔ A.IsLeastSquaresSol b x := by
  rw [leastSquaresResidual_eq_sub, sub_eq_zero, eq_comm, isLeastSquaresSol_iff_transpose_normal_eq]
@[simp, grind =]
theorem leastSquaresResidual_pinv (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    leastSquaresResidual A b (A.pinv.toEuclideanLin b) = 0 :=
  leastSquaresResidual_eq_zero_iff_isLeastSquaresSol.mpr (isLeastSquaresSol_pinv A b)
/-- Characterization of `IsApproxNormalSol` in terms of `leastSquaresResidual`. -/
theorem isApproxNormalSol_iff_norm_leastSquaresResidual_le {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x : EuclideanSpace ℝ n} :
    IsApproxNormalSol A b ε x ↔ ‖leastSquaresResidual A b x‖ ≤ ε := by
  rw [isApproxNormalSol_iff, leastSquaresResidual_eq_sub, norm_sub_rev]

end LeastSquaresResidual

end Papers.arxiv_2304_12168
