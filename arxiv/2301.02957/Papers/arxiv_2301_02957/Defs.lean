module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark,
   "Semi-Analytical Solutions of Shallow Water Waves with Idealised Bottom Topographies",
   arXiv:2301.02957 (v1), https://arxiv.org/abs/2301.02957v1, DOI:
   https://doi.org/10.1080/03091929.2023.2169283. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rotating Shallow Water Equations and Adomian Decomposition Definitions

Core definitions and calculus helpers for the two-dimensional rotating shallow water equations
(SWE) with idealised parabolic bottom topography, the Adomian Decomposition Method (ADM) recursion
and partial sums, and the relative integral squared error functionals.

## Main declarations

- `partialX`, `partialY`, `partialT` and higher-order spatial partial derivatives `partialX2`,
  `partialY2`, `partialXY`, `partialX3`, `partialY3`, `partialX2Y`, `partialXY2`, `partialX4`,
  `partialX3Y`: coordinate partial derivatives on `ℝ → ℝ → ℝ` and `ℝ → ℝ → ℝ → ℝ`.
- `idealBottom`: idealised parabolic bottom topography `D(x, y) = D₀ (1 - x² / L² - y² / l²)`.
- `HasSWEDerivsAt`, `IsSWESolutionOn`, `IsSWESolution`, `SatisfiesSWEInitial`: classical partial
  differentiability, non-dimensional rotating shallow water equations (on a time domain `T` or
  globally), and initial conditions.
- `adomianPoly`, `admStep`, `admSeq`, `admU`, `admV`, `admH`, `admPartialSum`,
  `IsADMDecompositionOn`, `IsADMDecomposition`: Adomian polynomials, ADM recurrence sequence,
  partial sums, and series decomposition (on a time domain `T` or globally).
- `sec`: real secant function `(Real.cos θ)⁻¹` and its derivative identities.
- `relIntegralSqError`, `convResidualSq`, `exactResidualSq`, `numADMResidualSq`,
  `numExactResidualSq`: relative integral squared error functionals.
- `const_of_first_partials_zero`, `affine_of_second_partials_zero`,
  `quad_of_third_partials_zero`: polynomial characterizations of 2D smooth functions from
  vanishing partial derivatives.

## Source correspondence

- Equations `(1a)`–`(1c)`, `(2)`,
  `(3a)`–`(3c)`, `(4)`,
  `(5a)`–`(5c)`, `(6)`, and `(7)` in Section 2 of `arXiv:2301.02957v1`
  (`GAFD-2022-0015-main.tex`).
- Equations `(55)`–`(59)` (–) in
  Section 4 of `arXiv:2301.02957v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02957

/-! ### Coordinate Partial Derivatives -/

/-- First partial derivative with respect to the first spatial variable `x`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' y) x

/-- First partial derivative with respect to the second spatial variable `y`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ f x y') y

/-- Second partial derivative `∂²f / ∂x²`. -/
noncomputable def partialX2 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialX (partialX f)

/-- Second partial derivative `∂²f / ∂y²`. -/
noncomputable def partialY2 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialY (partialY f)

/-- Mixed second partial derivative `∂²f / (∂x ∂y)`. -/
noncomputable def partialXY (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialX (partialY f)

/-- Third partial derivative `∂³f / ∂x³`. -/
noncomputable def partialX3 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialX (partialX2 f)

/-- Third partial derivative `∂³f / ∂y³`. -/
noncomputable def partialY3 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialY (partialY2 f)

/-- Mixed third partial derivative `∂³f / (∂x² ∂y)`. -/
noncomputable def partialX2Y (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialX (partialXY f)

/-- Mixed third partial derivative `∂³f / (∂x ∂y²)`. -/
noncomputable def partialXY2 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialY (partialXY f)

/-- Fourth partial derivative `∂⁴f / ∂x⁴`. -/
noncomputable def partialX4 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialX (partialX3 f)

/-- Mixed fourth partial derivative `∂⁴f / (∂x³ ∂y)`. -/
noncomputable def partialX3Y (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  partialX (partialX2Y f)

/-- First partial derivative with respect to the time variable `t`. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun t' ↦ f x y t') t

lemma partialX_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX f x y = deriv (fun x' ↦ f x' y) x := by
  unfold partialX; rfl

lemma partialY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY f x y = deriv (fun y' ↦ f x y') y := by
  unfold partialY; rfl

lemma partialT_def (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT f x y t = deriv (fun t' ↦ f x y t') t := by
  unfold partialT; rfl

@[simp]
lemma partialX2_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX2 f x y = partialX (partialX f) x y := by
  unfold partialX2; rfl

@[simp]
lemma partialY2_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY2 f x y = partialY (partialY f) x y := by
  unfold partialY2; rfl

@[simp]
lemma partialXY_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXY f x y = partialX (partialY f) x y := by
  unfold partialXY; rfl

@[simp]
lemma partialX3_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX3 f x y = partialX (partialX2 f) x y := by
  unfold partialX3; rfl

@[simp]
lemma partialY3_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY3 f x y = partialY (partialY2 f) x y := by
  unfold partialY3; rfl

@[simp]
lemma partialX2Y_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX2Y f x y = partialX (partialXY f) x y := by
  unfold partialX2Y; rfl

@[simp]
lemma partialXY2_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXY2 f x y = partialY (partialXY f) x y := by
  unfold partialXY2; rfl

@[simp]
lemma partialX4_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX4 f x y = partialX (partialX3 f) x y := by
  unfold partialX4; rfl

@[simp]
lemma partialX3Y_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX3Y f x y = partialX (partialX2Y f) x y := by
  unfold partialX3Y; rfl

/-! ### Governing Shallow Water Equations and Bottom Topography -/

/-- Idealised parabolic bottom topography `D(x, y) = D₀ (1 - x² / L² - y² / l²)`. -/
noncomputable def idealBottom (D₀ L l x y : ℝ) : ℝ :=
  D₀ * (1 - x ^ 2 / L ^ 2 - y ^ 2 / l ^ 2)

lemma idealBottom_def (D₀ L l x y : ℝ) :
    idealBottom D₀ L l x y = D₀ * (1 - x ^ 2 / L ^ 2 - y ^ 2 / l ^ 2) := by
  unfold idealBottom; rfl

@[simp]
lemma idealBottom_zero (L l x y : ℝ) :
    idealBottom 0 L l x y = 0 := by
  simp [idealBottom_def]

/-- Existence of all first-order time and spatial partial derivatives appearing in the rotating
shallow water equations at `(x, y, t)`. -/
def HasSWEDerivsAt (D : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t' ↦ u x y t') t ∧
  DifferentiableAt ℝ (fun t' ↦ v x y t') t ∧
  DifferentiableAt ℝ (fun t' ↦ h x y t') t ∧
  DifferentiableAt ℝ (fun x' ↦ u x' y t) x ∧
  DifferentiableAt ℝ (fun y' ↦ u x y' t) y ∧
  DifferentiableAt ℝ (fun x' ↦ v x' y t) x ∧
  DifferentiableAt ℝ (fun y' ↦ v x y' t) y ∧
  DifferentiableAt ℝ (fun x' ↦ h x' y t) x ∧
  DifferentiableAt ℝ (fun y' ↦ h x y' t) y ∧
  DifferentiableAt ℝ (fun x' ↦ u x' y t * (h x' y t + D x' y)) x ∧
  DifferentiableAt ℝ (fun y' ↦ v x y' t * (h x y' t + D x y')) y

lemma hasSWEDerivsAt_iff (D : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    HasSWEDerivsAt D u v h x y t ↔
      DifferentiableAt ℝ (fun t' ↦ u x y t') t ∧
      DifferentiableAt ℝ (fun t' ↦ v x y t') t ∧
      DifferentiableAt ℝ (fun t' ↦ h x y t') t ∧
      DifferentiableAt ℝ (fun x' ↦ u x' y t) x ∧
      DifferentiableAt ℝ (fun y' ↦ u x y' t) y ∧
      DifferentiableAt ℝ (fun x' ↦ v x' y t) x ∧
      DifferentiableAt ℝ (fun y' ↦ v x y' t) y ∧
      DifferentiableAt ℝ (fun x' ↦ h x' y t) x ∧
      DifferentiableAt ℝ (fun y' ↦ h x y' t) y ∧
      DifferentiableAt ℝ (fun x' ↦ u x' y t * (h x' y t + D x' y)) x ∧
      DifferentiableAt ℝ (fun y' ↦ v x y' t * (h x y' t + D x y')) y := by
  unfold HasSWEDerivsAt; rfl

/-- Non-dimensional two-dimensional rotating shallow water equations
restricted to a time domain `T : Set ℝ` (used for finite-escape-time solutions valid on
`[0, π / (2 * |f_bar|))`), with Froude number `F`, dimensionless Coriolis parameter `f_bar`,
bottom topography `D`, velocity components `u`, `v`, and free surface height `h`. Includes
explicit classical differentiability (`HasSWEDerivsAt`) of every partial derivative appearing in
the equations. -/
def IsSWESolutionOn (T : Set ℝ) (F f_bar : ℝ) (D : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, t ∈ T →
    HasSWEDerivsAt D u v h x y t ∧
    partialT u x y t =
      -(u x y t * partialX (fun x' y' ↦ u x' y' t) x y) -
        v x y t * partialY (fun x' y' ↦ u x' y' t) x y -
        (1 / F ^ 2) * partialX (fun x' y' ↦ h x' y' t) x y +
        f_bar * v x y t ∧
    partialT v x y t =
      -(u x y t * partialX (fun x' y' ↦ v x' y' t) x y) -
        v x y t * partialY (fun x' y' ↦ v x' y' t) x y -
        (1 / F ^ 2) * partialY (fun x' y' ↦ h x' y' t) x y -
        f_bar * u x y t ∧
    partialT h x y t =
      -partialX (fun x' y' ↦ u x' y' t * (h x' y' t + D x' y')) x y -
        partialY (fun x' y' ↦ v x' y' t * (h x' y' t + D x' y')) x y

lemma isSWESolutionOn_iff (T : Set ℝ) (F f_bar : ℝ) (D : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsSWESolutionOn T F f_bar D u v h ↔
      ∀ x y t : ℝ, t ∈ T →
        HasSWEDerivsAt D u v h x y t ∧
        partialT u x y t =
          -(u x y t * partialX (fun x' y' ↦ u x' y' t) x y) -
            v x y t * partialY (fun x' y' ↦ u x' y' t) x y -
            (1 / F ^ 2) * partialX (fun x' y' ↦ h x' y' t) x y +
            f_bar * v x y t ∧
        partialT v x y t =
          -(u x y t * partialX (fun x' y' ↦ v x' y' t) x y) -
            v x y t * partialY (fun x' y' ↦ v x' y' t) x y -
            (1 / F ^ 2) * partialY (fun x' y' ↦ h x' y' t) x y -
            f_bar * u x y t ∧
        partialT h x y t =
          -partialX (fun x' y' ↦ u x' y' t * (h x' y' t + D x' y')) x y -
            partialY (fun x' y' ↦ v x' y' t * (h x' y' t + D x' y')) x y := by
  unfold IsSWESolutionOn; rfl

/-- Non-dimensional two-dimensional rotating shallow water equations,
with Froude number `F`, dimensionless Coriolis parameter `f_bar`, bottom topography `D`,
velocity components `u`, `v`, and free surface height `h`. Includes explicit classical
differentiability (`HasSWEDerivsAt`) of every partial derivative appearing in the equations. -/
def IsSWESolution (F f_bar : ℝ) (D : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ,
    HasSWEDerivsAt D u v h x y t ∧
    partialT u x y t =
      -(u x y t * partialX (fun x' y' ↦ u x' y' t) x y) -
        v x y t * partialY (fun x' y' ↦ u x' y' t) x y -
        (1 / F ^ 2) * partialX (fun x' y' ↦ h x' y' t) x y +
        f_bar * v x y t ∧
    partialT v x y t =
      -(u x y t * partialX (fun x' y' ↦ v x' y' t) x y) -
        v x y t * partialY (fun x' y' ↦ v x' y' t) x y -
        (1 / F ^ 2) * partialY (fun x' y' ↦ h x' y' t) x y -
        f_bar * u x y t ∧
    partialT h x y t =
      -partialX (fun x' y' ↦ u x' y' t * (h x' y' t + D x' y')) x y -
        partialY (fun x' y' ↦ v x' y' t * (h x' y' t + D x' y')) x y

lemma isSWESolution_iff (F f_bar : ℝ) (D : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsSWESolution F f_bar D u v h ↔
      ∀ x y t : ℝ,
        HasSWEDerivsAt D u v h x y t ∧
        partialT u x y t =
          -(u x y t * partialX (fun x' y' ↦ u x' y' t) x y) -
            v x y t * partialY (fun x' y' ↦ u x' y' t) x y -
            (1 / F ^ 2) * partialX (fun x' y' ↦ h x' y' t) x y +
            f_bar * v x y t ∧
        partialT v x y t =
          -(u x y t * partialX (fun x' y' ↦ v x' y' t) x y) -
            v x y t * partialY (fun x' y' ↦ v x' y' t) x y -
            (1 / F ^ 2) * partialY (fun x' y' ↦ h x' y' t) x y -
            f_bar * u x y t ∧
        partialT h x y t =
          -partialX (fun x' y' ↦ u x' y' t * (h x' y' t + D x' y')) x y -
            partialY (fun x' y' ↦ v x' y' t * (h x' y' t + D x' y')) x y := by
  unfold IsSWESolution; rfl

lemma isSWESolution_iff_on_univ (F f_bar : ℝ) (D : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsSWESolution F f_bar D u v h ↔ IsSWESolutionOn Set.univ F f_bar D u v h := by
  simp [isSWESolution_iff, isSWESolutionOn_iff]

/-- Initial conditions `u(x, y, 0) = u₀(x, y)`, `v(x, y, 0) = v₀(x, y)`, `h(x, y, 0) = h₀(x, y)`. -/
def SatisfiesSWEInitial (u₀ v₀ h₀ : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, u x y 0 = u₀ x y ∧ v x y 0 = v₀ x y ∧ h x y 0 = h₀ x y

lemma satisfiesSWEInitial_iff (u₀ v₀ h₀ : ℝ → ℝ → ℝ) (u v h : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesSWEInitial u₀ v₀ h₀ u v h ↔
      ∀ x y : ℝ, u x y 0 = u₀ x y ∧ v x y 0 = v₀ x y ∧ h x y 0 = h₀ x y := by
  unfold SatisfiesSWEInitial; rfl

/-! ### Adomian Decomposition Method Formulation -/

/-- `n`-th Adomian polynomial `A_n(u, v) = ∑_{j=0}^n u_j v_{n - j}` for a quadratic nonlinearity. -/
def adomianPoly (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), u j * v (n - j)

lemma adomianPoly_def (u v : ℕ → ℝ) (n : ℕ) :
    adomianPoly u v n = ∑ j ∈ Finset.range (n + 1), u j * v (n - j) := by
  unfold adomianPoly; rfl

@[simp]
lemma adomianPoly_zero (u v : ℕ → ℝ) :
    adomianPoly u v 0 = u 0 * v 0 := by
  simp [adomianPoly_def]

/-- Single Adomian decomposition recurrence step `(u_{n+1}, v_{n+1}, h_{n+1})` from
`(uSeq, vSeq, hSeq)` via `L_t⁻¹ = ∫_0^t (·) dτ`. -/
noncomputable def admStep (F f_bar : ℝ) (D : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) :=
  (fun x y t ↦ ∫ τ in (0 : ℝ)..t,
    (-adomianPoly (fun j ↦ uSeq j x y τ)
        (fun j ↦ partialX (fun x' y' ↦ uSeq j x' y' τ) x y) n -
      adomianPoly (fun j ↦ vSeq j x y τ)
        (fun j ↦ partialY (fun x' y' ↦ uSeq j x' y' τ) x y) n -
      (1 / F ^ 2) * partialX (fun x' y' ↦ hSeq n x' y' τ) x y +
      f_bar * vSeq n x y τ),
   fun x y t ↦ ∫ τ in (0 : ℝ)..t,
    (-adomianPoly (fun j ↦ uSeq j x y τ)
        (fun j ↦ partialX (fun x' y' ↦ vSeq j x' y' τ) x y) n -
      adomianPoly (fun j ↦ vSeq j x y τ)
        (fun j ↦ partialY (fun x' y' ↦ vSeq j x' y' τ) x y) n -
      (1 / F ^ 2) * partialY (fun x' y' ↦ hSeq n x' y' τ) x y -
      f_bar * uSeq n x y τ),
   fun x y t ↦ ∫ τ in (0 : ℝ)..t,
    (-partialX (fun x' y' ↦
        adomianPoly (fun j ↦ uSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) n) x y -
      partialY (fun x' y' ↦
        adomianPoly (fun j ↦ vSeq j x' y' τ) (fun j ↦ hSeq j x' y' τ) n) x y -
      partialX (fun x' y' ↦ uSeq n x' y' τ * D x' y') x y -
      partialY (fun x' y' ↦ vSeq n x' y' τ * D x' y') x y))

private noncomputable def admSeqPrefix (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) :
    ℕ → ℕ → (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ)
  | 0 => fun _ ↦ (fun x y _ ↦ u₀ x y, fun x y _ ↦ v₀ x y, fun x y _ ↦ h₀ x y)
  | n + 1 =>
    let prev := admSeqPrefix F f_bar D u₀ v₀ h₀ n
    fun k ↦ if k ≤ n then prev k else
      admStep F f_bar D (fun j ↦ (prev j).1) (fun j ↦ (prev j).2.1) (fun j ↦ (prev j).2.2) n

private lemma admSeqPrefix_of_le (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    {m n : ℕ} (hmn : m ≤ n) :
    admSeqPrefix F f_bar D u₀ v₀ h₀ n m = admSeqPrefix F f_bar D u₀ v₀ h₀ m m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm
    rfl
  | succ n ih =>
    rcases Nat.of_le_succ hmn with h | rfl
    · simp [admSeqPrefix, h, ih h]
    · rfl

/-- Sequence of Adomian decomposed functions `(u_n, v_n, h_n)` starting from `(u₀, v₀, h₀)`. -/
noncomputable def admSeq (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) :
    (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ) :=
  admSeqPrefix F f_bar D u₀ v₀ h₀ n n

/-- `n`-th Adomian velocity component `u_n(x, y, t)`. -/
noncomputable def admU (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) : ℝ → ℝ → ℝ → ℝ :=
  (admSeq F f_bar D u₀ v₀ h₀ n).1

/-- `n`-th Adomian velocity component `v_n(x, y, t)`. -/
noncomputable def admV (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) : ℝ → ℝ → ℝ → ℝ :=
  (admSeq F f_bar D u₀ v₀ h₀ n).2.1

/-- `n`-th Adomian free surface height component `h_n(x, y, t)`. -/
noncomputable def admH (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) : ℝ → ℝ → ℝ → ℝ :=
  (admSeq F f_bar D u₀ v₀ h₀ n).2.2

private lemma admStep_congr {F f_bar : ℝ} {D : ℝ → ℝ → ℝ}
    {u₁ v₁ h₁ u₂ v₂ h₂ : ℕ → ℝ → ℝ → ℝ → ℝ} {n : ℕ}
    (hu : ∀ j ≤ n, u₁ j = u₂ j) (hv : ∀ j ≤ n, v₁ j = v₂ j) (hh : ∀ j ≤ n, h₁ j = h₂ j) :
    admStep F f_bar D u₁ v₁ h₁ n = admStep F f_bar D u₂ v₂ h₂ n := by
  unfold admStep adomianPoly
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext x y t
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hs1 : (∑ j ∈ Finset.range (n + 1),
        u₁ j x y τ * partialX (fun x' y' ↦ u₁ (n - j) x' y' τ) x y) =
        ∑ j ∈ Finset.range (n + 1),
        u₂ j x y τ * partialX (fun x' y' ↦ u₂ (n - j) x' y' τ) x y := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hu j hj', hu (n - j) (by omega)]
    have hs2 : (∑ j ∈ Finset.range (n + 1),
        v₁ j x y τ * partialY (fun x' y' ↦ u₁ (n - j) x' y' τ) x y) =
        ∑ j ∈ Finset.range (n + 1),
        v₂ j x y τ * partialY (fun x' y' ↦ u₂ (n - j) x' y' τ) x y := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hv j hj', hu (n - j) (by omega)]
    rw [hs1, hs2, hh n le_rfl, hv n le_rfl]
  · ext x y t
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hs1 : (∑ j ∈ Finset.range (n + 1),
        u₁ j x y τ * partialX (fun x' y' ↦ v₁ (n - j) x' y' τ) x y) =
        ∑ j ∈ Finset.range (n + 1),
        u₂ j x y τ * partialX (fun x' y' ↦ v₂ (n - j) x' y' τ) x y := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hu j hj', hv (n - j) (by omega)]
    have hs2 : (∑ j ∈ Finset.range (n + 1),
        v₁ j x y τ * partialY (fun x' y' ↦ v₁ (n - j) x' y' τ) x y) =
        ∑ j ∈ Finset.range (n + 1),
        v₂ j x y τ * partialY (fun x' y' ↦ v₂ (n - j) x' y' τ) x y := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hv j hj', hv (n - j) (by omega)]
    rw [hs1, hs2, hh n le_rfl, hu n le_rfl]
  · ext x y t
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have ha1 : (fun x' y' ↦ ∑ j ∈ Finset.range (n + 1), u₁ j x' y' τ * h₁ (n - j) x' y' τ) =
        fun x' y' ↦ ∑ j ∈ Finset.range (n + 1), u₂ j x' y' τ * h₂ (n - j) x' y' τ := by
      ext x' y'
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hu j hj', hh (n - j) (by omega)]
    have ha2 : (fun x' y' ↦ ∑ j ∈ Finset.range (n + 1), v₁ j x' y' τ * h₁ (n - j) x' y' τ) =
        fun x' y' ↦ ∑ j ∈ Finset.range (n + 1), v₂ j x' y' τ * h₂ (n - j) x' y' τ := by
      ext x' y'
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hv j hj', hh (n - j) (by omega)]
    rw [ha1, ha2, hu n le_rfl, hv n le_rfl]

private lemma admSeq_succ (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) :
    admSeq F f_bar D u₀ v₀ h₀ (n + 1) =
      admStep F f_bar D
        (admU F f_bar D u₀ v₀ h₀) (admV F f_bar D u₀ v₀ h₀) (admH F f_bar D u₀ v₀ h₀) n := by
  have h1 : admSeq F f_bar D u₀ v₀ h₀ (n + 1) =
      let prev := admSeqPrefix F f_bar D u₀ v₀ h₀ n
      admStep F f_bar D (fun j ↦ (prev j).1) (fun j ↦ (prev j).2.1) (fun j ↦ (prev j).2.2) n := by
    simp [admSeq, admSeqPrefix]
  rw [h1]
  refine admStep_congr ?_ ?_ ?_
  · intro j hj; rw [admSeqPrefix_of_le F f_bar D u₀ v₀ h₀ hj]; rfl
  · intro j hj; rw [admSeqPrefix_of_le F f_bar D u₀ v₀ h₀ hj]; rfl
  · intro j hj; rw [admSeqPrefix_of_le F f_bar D u₀ v₀ h₀ hj]; rfl

@[simp]
lemma admU_zero (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    admU F f_bar D u₀ v₀ h₀ 0 x y t = u₀ x y := by
  unfold admU admSeq admSeqPrefix; rfl

@[simp]
lemma admV_zero (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    admV F f_bar D u₀ v₀ h₀ 0 x y t = v₀ x y := by
  unfold admV admSeq admSeqPrefix; rfl

@[simp]
lemma admH_zero (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (x y t : ℝ) :
    admH F f_bar D u₀ v₀ h₀ 0 x y t = h₀ x y := by
  unfold admH admSeq admSeqPrefix; rfl

lemma admU_succ (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) :
    admU F f_bar D u₀ v₀ h₀ (n + 1) x y t =
      ∫ τ in (0 : ℝ)..t,
        (-adomianPoly (fun j ↦ admU F f_bar D u₀ v₀ h₀ j x y τ)
            (fun j ↦ partialX (fun x' y' ↦ admU F f_bar D u₀ v₀ h₀ j x' y' τ) x y) n -
          adomianPoly (fun j ↦ admV F f_bar D u₀ v₀ h₀ j x y τ)
            (fun j ↦ partialY (fun x' y' ↦ admU F f_bar D u₀ v₀ h₀ j x' y' τ) x y) n -
          (1 / F ^ 2) * partialX (fun x' y' ↦ admH F f_bar D u₀ v₀ h₀ n x' y' τ) x y +
          f_bar * admV F f_bar D u₀ v₀ h₀ n x y τ) := by
  unfold admU
  rw [admSeq_succ]
  rfl

lemma admV_succ (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) :
    admV F f_bar D u₀ v₀ h₀ (n + 1) x y t =
      ∫ τ in (0 : ℝ)..t,
        (-adomianPoly (fun j ↦ admU F f_bar D u₀ v₀ h₀ j x y τ)
            (fun j ↦ partialX (fun x' y' ↦ admV F f_bar D u₀ v₀ h₀ j x' y' τ) x y) n -
          adomianPoly (fun j ↦ admV F f_bar D u₀ v₀ h₀ j x y τ)
            (fun j ↦ partialY (fun x' y' ↦ admV F f_bar D u₀ v₀ h₀ j x' y' τ) x y) n -
          (1 / F ^ 2) * partialY (fun x' y' ↦ admH F f_bar D u₀ v₀ h₀ n x' y' τ) x y -
          f_bar * admU F f_bar D u₀ v₀ h₀ n x y τ) := by
  unfold admV
  rw [admSeq_succ]
  rfl

lemma admH_succ (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) :
    admH F f_bar D u₀ v₀ h₀ (n + 1) x y t =
      ∫ τ in (0 : ℝ)..t,
        (-partialX (fun x' y' ↦
            adomianPoly (fun j ↦ admU F f_bar D u₀ v₀ h₀ j x' y' τ)
              (fun j ↦ admH F f_bar D u₀ v₀ h₀ j x' y' τ) n) x y -
          partialY (fun x' y' ↦
            adomianPoly (fun j ↦ admV F f_bar D u₀ v₀ h₀ j x' y' τ)
              (fun j ↦ admH F f_bar D u₀ v₀ h₀ j x' y' τ) n) x y -
          partialX (fun x' y' ↦ admU F f_bar D u₀ v₀ h₀ n x' y' τ * D x' y') x y -
          partialY (fun x' y' ↦ admV F f_bar D u₀ v₀ h₀ n x' y' τ * D x' y') x y) := by
  unfold admH
  rw [admSeq_succ]
  rfl

/-- `N`-th Adomian partial sum `S_N(u)(x, y, t) = ∑_{n=0}^N u_n(x, y, t)`. -/
def admPartialSum (u : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (x y t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), u n x y t

lemma admPartialSum_def (u : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (x y t : ℝ) :
    admPartialSum u N x y t = ∑ n ∈ Finset.range (N + 1), u n x y t := by
  unfold admPartialSum; rfl

/-- Pointwise convergence of the Adomian series decomposition
`(u, v, h) = ∑_{n=0}^∞ (u_n, v_n, h_n)` on a time domain
`T : Set ℝ` (accommodating finite-escape-time solutions whose ADM series have a finite radius
of convergence in `t`). -/
def IsADMDecompositionOn (T : Set ℝ) (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, t ∈ T →
    Summable (fun n ↦ admU F f_bar D u₀ v₀ h₀ n x y t) ∧
    Summable (fun n ↦ admV F f_bar D u₀ v₀ h₀ n x y t) ∧
    Summable (fun n ↦ admH F f_bar D u₀ v₀ h₀ n x y t) ∧
    u x y t = ∑' n, admU F f_bar D u₀ v₀ h₀ n x y t ∧
    v x y t = ∑' n, admV F f_bar D u₀ v₀ h₀ n x y t ∧
    h x y t = ∑' n, admH F f_bar D u₀ v₀ h₀ n x y t

lemma isADMDecompositionOn_iff (T : Set ℝ) (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsADMDecompositionOn T F f_bar D u₀ v₀ h₀ u v h ↔
      ∀ x y t : ℝ, t ∈ T →
        Summable (fun n ↦ admU F f_bar D u₀ v₀ h₀ n x y t) ∧
        Summable (fun n ↦ admV F f_bar D u₀ v₀ h₀ n x y t) ∧
        Summable (fun n ↦ admH F f_bar D u₀ v₀ h₀ n x y t) ∧
        u x y t = ∑' n, admU F f_bar D u₀ v₀ h₀ n x y t ∧
        v x y t = ∑' n, admV F f_bar D u₀ v₀ h₀ n x y t ∧
        h x y t = ∑' n, admH F f_bar D u₀ v₀ h₀ n x y t := by
  unfold IsADMDecompositionOn; rfl

lemma isADMDecompositionOn_mono {T₁ T₂ : Set ℝ} (hsub : T₁ ⊆ T₂)
    {F f_bar : ℝ} {D u₀ v₀ h₀ : ℝ → ℝ → ℝ} {u v h : ℝ → ℝ → ℝ → ℝ}
    (hADM : IsADMDecompositionOn T₂ F f_bar D u₀ v₀ h₀ u v h) :
    IsADMDecompositionOn T₁ F f_bar D u₀ v₀ h₀ u v h :=
  (isADMDecompositionOn_iff T₁ F f_bar D u₀ v₀ h₀ u v h).mpr fun x y t ht ↦
    (isADMDecompositionOn_iff T₂ F f_bar D u₀ v₀ h₀ u v h).mp hADM x y t (hsub ht)

/-- Global pointwise convergence of the Adomian series decomposition
`(u, v, h) = ∑_{n=0}^∞ (u_n, v_n, h_n)` for all `t : ℝ`. -/
def IsADMDecomposition (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ,
    Summable (fun n ↦ admU F f_bar D u₀ v₀ h₀ n x y t) ∧
    Summable (fun n ↦ admV F f_bar D u₀ v₀ h₀ n x y t) ∧
    Summable (fun n ↦ admH F f_bar D u₀ v₀ h₀ n x y t) ∧
    u x y t = ∑' n, admU F f_bar D u₀ v₀ h₀ n x y t ∧
    v x y t = ∑' n, admV F f_bar D u₀ v₀ h₀ n x y t ∧
    h x y t = ∑' n, admH F f_bar D u₀ v₀ h₀ n x y t

lemma isADMDecomposition_iff (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsADMDecomposition F f_bar D u₀ v₀ h₀ u v h ↔
      ∀ x y t : ℝ,
        Summable (fun n ↦ admU F f_bar D u₀ v₀ h₀ n x y t) ∧
        Summable (fun n ↦ admV F f_bar D u₀ v₀ h₀ n x y t) ∧
        Summable (fun n ↦ admH F f_bar D u₀ v₀ h₀ n x y t) ∧
        u x y t = ∑' n, admU F f_bar D u₀ v₀ h₀ n x y t ∧
        v x y t = ∑' n, admV F f_bar D u₀ v₀ h₀ n x y t ∧
        h x y t = ∑' n, admH F f_bar D u₀ v₀ h₀ n x y t := by
  unfold IsADMDecomposition; rfl

lemma isADMDecomposition_iff_on_univ (F f_bar : ℝ) (D u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ) :
    IsADMDecomposition F f_bar D u₀ v₀ h₀ u v h ↔
      IsADMDecompositionOn Set.univ F f_bar D u₀ v₀ h₀ u v h := by
  simp [isADMDecomposition_iff, isADMDecompositionOn_iff]

/-! ### Secant Function and Trigonometric Calculus Helpers -/

/-- Real secant function `sec θ = (cos θ)⁻¹`. -/
noncomputable def sec (θ : ℝ) : ℝ :=
  (Real.cos θ)⁻¹

lemma sec_def (θ : ℝ) : sec θ = (Real.cos θ)⁻¹ := by
  unfold sec; rfl

@[simp]
lemma sec_zero : sec 0 = 1 := by
  simp [sec_def]

lemma hasDerivAt_sec {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    HasDerivAt sec (sec θ * Real.tan θ) θ := by
  have h1 : HasDerivAt (fun x ↦ (Real.cos x)⁻¹) (-(-Real.sin θ) / Real.cos θ ^ 2) θ :=
    (Real.hasDerivAt_cos θ).inv hcos
  have heq : sec = fun x ↦ (Real.cos x)⁻¹ := funext sec_def
  rw [heq]
  convert h1 using 1
  simp only [Real.tan_eq_sin_div_cos]
  field_simp [hcos]

lemma deriv_sec {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    deriv sec θ = sec θ * Real.tan θ :=
  (hasDerivAt_sec hcos).deriv

lemma sec_sq_sub_tan_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    sec θ ^ 2 - Real.tan θ ^ 2 = 1 := by
  rw [sec_def, Real.tan_eq_sin_div_cos]
  have hpy := Real.sin_sq_add_cos_sq θ
  field_simp [hcos]
  linarith

/-! ### Relative Integral Squared Error Functionals (Section 4) -/

/-- Relative integral squared error `E(N)`. -/
noncomputable def relIntegralSqError (Lx Ly T : ℝ) (e u v h : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ y in (-Ly)..Ly, ∫ x in (-Lx)..Lx, ∫ t in (0 : ℝ)..T, e x y t) /
    (∫ y in (-Ly)..Ly, ∫ x in (-Lx)..Lx, ∫ t in (0 : ℝ)..T,
      (u x y t ^ 2 + v x y t ^ 2 + h x y t ^ 2))

lemma relIntegralSqError_def (Lx Ly T : ℝ) (e u v h : ℝ → ℝ → ℝ → ℝ) :
    relIntegralSqError Lx Ly T e u v h =
      (∫ y in (-Ly)..Ly, ∫ x in (-Lx)..Lx, ∫ t in (0 : ℝ)..T, e x y t) /
        (∫ y in (-Ly)..Ly, ∫ x in (-Lx)..Lx, ∫ t in (0 : ℝ)..T,
          (u x y t ^ 2 + v x y t ^ 2 + h x y t ^ 2)) := by
  unfold relIntegralSqError; rfl

/-- Squared governing-equation residual `e_c(N; x, y, t)` for the `N`-th ADM partial sum. -/
noncomputable def convResidualSq (F f_bar : ℝ) (D : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (x y t : ℝ) : ℝ :=
  let su := admPartialSum uSeq N
  let sv := admPartialSum vSeq N
  let sh := admPartialSum hSeq N
  (partialT su x y t + su x y t * partialX (fun x' y' ↦ su x' y' t) x y +
      sv x y t * partialY (fun x' y' ↦ su x' y' t) x y +
      (1 / F ^ 2) * partialX (fun x' y' ↦ sh x' y' t) x y - f_bar * sv x y t) ^ 2 +
    (partialT sv x y t + su x y t * partialX (fun x' y' ↦ sv x' y' t) x y +
      sv x y t * partialY (fun x' y' ↦ sv x' y' t) x y +
      (1 / F ^ 2) * partialY (fun x' y' ↦ sh x' y' t) x y + f_bar * su x y t) ^ 2 +
    (partialT sh x y t + partialX (fun x' y' ↦ su x' y' t * (sh x' y' t + D x' y')) x y +
      partialY (fun x' y' ↦ sv x' y' t * (sh x' y' t + D x' y')) x y) ^ 2

lemma convResidualSq_def (F f_bar : ℝ) (D : ℝ → ℝ → ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ) (x y t : ℝ) :
    convResidualSq F f_bar D uSeq vSeq hSeq N x y t =
      (partialT (admPartialSum uSeq N) x y t +
          admPartialSum uSeq N x y t *
            partialX (fun x' y' ↦ admPartialSum uSeq N x' y' t) x y +
          admPartialSum vSeq N x y t *
            partialY (fun x' y' ↦ admPartialSum uSeq N x' y' t) x y +
          (1 / F ^ 2) * partialX (fun x' y' ↦ admPartialSum hSeq N x' y' t) x y -
          f_bar * admPartialSum vSeq N x y t) ^ 2 +
        (partialT (admPartialSum vSeq N) x y t +
          admPartialSum uSeq N x y t *
            partialX (fun x' y' ↦ admPartialSum vSeq N x' y' t) x y +
          admPartialSum vSeq N x y t *
            partialY (fun x' y' ↦ admPartialSum vSeq N x' y' t) x y +
          (1 / F ^ 2) * partialY (fun x' y' ↦ admPartialSum hSeq N x' y' t) x y +
          f_bar * admPartialSum uSeq N x y t) ^ 2 +
        (partialT (admPartialSum hSeq N) x y t +
          partialX (fun x' y' ↦
            admPartialSum uSeq N x' y' t * (admPartialSum hSeq N x' y' t + D x' y')) x y +
          partialY (fun x' y' ↦
            admPartialSum vSeq N x' y' t * (admPartialSum hSeq N x' y' t + D x' y')) x y) ^ 2 := by
  unfold convResidualSq; rfl

/-- Squared error `e_{ex}(N; x, y, t)` between the `N`-th ADM partial sum and exact solution. -/
def exactResidualSq (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ)
    (u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (admPartialSum uSeq N x y t - u x y t) ^ 2 +
    (admPartialSum vSeq N x y t - v x y t) ^ 2 +
    (admPartialSum hSeq N x y t - h x y t) ^ 2

lemma exactResidualSq_def (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ)
    (u v h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    exactResidualSq uSeq vSeq hSeq N u v h x y t =
      (admPartialSum uSeq N x y t - u x y t) ^ 2 +
        (admPartialSum vSeq N x y t - v x y t) ^ 2 +
        (admPartialSum hSeq N x y t - h x y t) ^ 2 := by
  unfold exactResidualSq; rfl

/-- Squared discrepancy `\hat{e}(N; x, y, t)` between the `N`-th ADM partial sum and numerical
approximation. -/
def numADMResidualSq (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ)
    (uHat vHat hHat : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (admPartialSum uSeq N x y t - uHat x y t) ^ 2 +
    (admPartialSum vSeq N x y t - vHat x y t) ^ 2 +
    (admPartialSum hSeq N x y t - hHat x y t) ^ 2

lemma numADMResidualSq_def (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (N : ℕ)
    (uHat vHat hHat : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    numADMResidualSq uSeq vSeq hSeq N uHat vHat hHat x y t =
      (admPartialSum uSeq N x y t - uHat x y t) ^ 2 +
        (admPartialSum vSeq N x y t - vHat x y t) ^ 2 +
        (admPartialSum hSeq N x y t - hHat x y t) ^ 2 := by
  unfold numADMResidualSq; rfl

/-- Squared discrepancy `\hat{e}_{ex}(x, y, t)` between the exact and numerical solutions. -/
def numExactResidualSq (u v h uHat vHat hHat : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (u x y t - uHat x y t) ^ 2 +
    (v x y t - vHat x y t) ^ 2 +
    (h x y t - hHat x y t) ^ 2

lemma numExactResidualSq_def (u v h uHat vHat hHat : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    numExactResidualSq u v h uHat vHat hHat x y t =
      (u x y t - uHat x y t) ^ 2 +
        (v x y t - vHat x y t) ^ 2 +
        (h x y t - hHat x y t) ^ 2 := by
  unfold numExactResidualSq; rfl

/-! ### Two-Dimensional Polynomial Partial Derivative API -/

@[simp]
lemma partialX_const (c x y : ℝ) : partialX (fun _ _ ↦ c) x y = 0 := by
  simp [partialX_def]

@[simp]
lemma partialY_const (c x y : ℝ) : partialY (fun _ _ ↦ c) x y = 0 := by
  simp [partialY_def]

@[simp]
lemma partialX_affine (a₀ ax ay x y : ℝ) :
    partialX (fun x' y' ↦ a₀ + ax * x' + ay * y') x y = ax := by
  have hd : HasDerivAt (fun x' ↦ a₀ + ax * x' + ay * y) (0 + ax * 1 + 0) x := by
    simpa [Pi.add_def] using
      ((hasDerivAt_const x a₀).add ((hasDerivAt_id x).const_mul ax)).add
        (hasDerivAt_const x (ay * y))
  rw [partialX_def, hd.deriv]
  ring

@[simp]
lemma partialY_affine (a₀ ax ay x y : ℝ) :
    partialY (fun x' y' ↦ a₀ + ax * x' + ay * y') x y = ay := by
  have hd : HasDerivAt (fun y' ↦ a₀ + ax * x + ay * y') (0 + ay * 1) y := by
    simpa [Pi.add_def] using
      (hasDerivAt_const y (a₀ + ax * x)).add ((hasDerivAt_id y).const_mul ay)
  rw [partialY_def, hd.deriv]
  ring

lemma partialX_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialX (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y =
      cx + cxx * x + cxy * y := by
  have h1 : HasDerivAt (fun x' ↦ c₀ + cx * x' + cy * y) (0 + cx * 1 + 0) x := by
    simpa [Pi.add_def] using
      ((hasDerivAt_const x c₀).add ((hasDerivAt_id x).const_mul cx)).add
        (hasDerivAt_const x (cy * y))
  have h2 : HasDerivAt (fun x' ↦ (1 / 2) * cxx * x' ^ 2) (cxx * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_mul ((1 / 2) * cxx)
    convert hp using 1
    ring
  have h3 : HasDerivAt (fun x' ↦ (1 / 2) * cyy * y ^ 2) 0 x :=
    hasDerivAt_const x ((1 / 2) * cyy * y ^ 2)
  have h4 : HasDerivAt (fun x' ↦ cxy * (x' * y)) (cxy * (1 * y)) x := by
    simpa using ((hasDerivAt_id x).mul_const y).const_mul cxy
  have hd : HasDerivAt (fun x' ↦
      c₀ + cx * x' + cy * y + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y ^ 2 + cxy * (x' * y))
      ((0 + cx * 1 + 0) + cxx * x + 0 + cxy * (1 * y)) x := by
    simpa [Pi.add_def] using ((h1.add h2).add h3).add h4
  rw [partialX_def, hd.deriv]
  ring

lemma partialY_quad (c₀ cx cy cxx cyy cxy x y : ℝ) :
    partialY (fun x' y' ↦
      c₀ + cx * x' + cy * y' + (1 / 2) * cxx * x' ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x' * y')) x y =
      cy + cyy * y + cxy * x := by
  have h1 : HasDerivAt (fun y' ↦ c₀ + cx * x + cy * y') (0 + cy * 1) y := by
    simpa [Pi.add_def] using
      (hasDerivAt_const y (c₀ + cx * x)).add ((hasDerivAt_id y).const_mul cy)
  have h2 : HasDerivAt (fun y' ↦ (1 / 2) * cxx * x ^ 2) 0 y :=
    hasDerivAt_const y ((1 / 2) * cxx * x ^ 2)
  have h3 : HasDerivAt (fun y' ↦ (1 / 2) * cyy * y' ^ 2) (cyy * y) y := by
    have hp := (hasDerivAt_pow 2 y).const_mul ((1 / 2) * cyy)
    convert hp using 1
    ring
  have h4 : HasDerivAt (fun y' ↦ cxy * (x * y')) (cxy * (x * 1)) y := by
    simpa using ((hasDerivAt_id y).const_mul x).const_mul cxy
  have hd : HasDerivAt (fun y' ↦
      c₀ + cx * x + cy * y' + (1 / 2) * cxx * x ^ 2 +
        (1 / 2) * cyy * y' ^ 2 + cxy * (x * y'))
      ((0 + cy * 1) + 0 + cyy * y + cxy * (x * 1)) y := by
    simpa [Pi.add_def] using ((h1.add h2).add h3).add h4
  rw [partialY_def, hd.deriv]
  ring

lemma partialX_idealBottom (D₀ L l x y : ℝ) :
    partialX (idealBottom D₀ L l) x y = -(2 * D₀ / L ^ 2) * x := by
  have hd : HasDerivAt (fun x' ↦ D₀ * (1 - x' ^ 2 / L ^ 2 - y ^ 2 / l ^ 2))
      (-(2 * D₀ / L ^ 2) * x) x := by
    have hp : HasDerivAt (fun x' ↦ x' ^ 2 / L ^ 2) (2 * x / L ^ 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const (L ^ 2)
    have hsub := ((hasDerivAt_const x (1 : ℝ)).sub hp).sub (hasDerivAt_const x (y ^ 2 / l ^ 2))
    convert hsub.const_mul D₀ using 1
    ring
  rw [partialX_def]
  have heq : (fun x' ↦ idealBottom D₀ L l x' y) =
      fun x' ↦ D₀ * (1 - x' ^ 2 / L ^ 2 - y ^ 2 / l ^ 2) := by
    ext x'; exact idealBottom_def D₀ L l x' y
  rw [heq]
  exact hd.deriv

lemma partialY_idealBottom (D₀ L l x y : ℝ) :
    partialY (idealBottom D₀ L l) x y = -(2 * D₀ / l ^ 2) * y := by
  have hd : HasDerivAt (fun y' ↦ D₀ * (1 - x ^ 2 / L ^ 2 - y' ^ 2 / l ^ 2))
      (-(2 * D₀ / l ^ 2) * y) y := by
    have hp : HasDerivAt (fun y' ↦ y' ^ 2 / l ^ 2) (2 * y / l ^ 2) y := by
      simpa using (hasDerivAt_pow 2 y).div_const (l ^ 2)
    have hsub := ((hasDerivAt_const y (1 - x ^ 2 / L ^ 2)).sub hp)
    convert hsub.const_mul D₀ using 1
    ring
  rw [partialY_def]
  have heq : (fun y' ↦ idealBottom D₀ L l x y') =
      fun y' ↦ D₀ * (1 - x ^ 2 / L ^ 2 - y' ^ 2 / l ^ 2) := by
    ext y'; exact idealBottom_def D₀ L l x y'
  rw [heq]
  exact hd.deriv

/-! ### Polynomial Characterization from Vanishing Partial Derivatives -/

private lemma differentiable_fst_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2)) (y : ℝ) :
    Differentiable ℝ (fun x ↦ f x y) :=
  (hf.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const y))

private lemma differentiable_snd_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x : ℝ) :
    Differentiable ℝ (fun y ↦ f x y) :=
  (hf.differentiable (by decide)).comp ((differentiable_const x).prodMk differentiable_id)

/-- A `C¹` function on `ℝ × ℝ` whose first partial derivatives `∂_x f` and `∂_y f` vanish
everywhere is constant. -/
lemma const_of_first_partials_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hx : ∀ x y : ℝ, partialX f x y = 0)
    (hy : ∀ x y : ℝ, partialY f x y = 0) (x y : ℝ) :
    f x y = f 0 0 := by
  have h1 : f x y = f 0 y :=
    is_const_of_deriv_eq_zero (differentiable_fst_of_contDiff hf y) (fun x' ↦ hx x' y) x 0
  have h2 : f 0 y = f 0 0 :=
    is_const_of_deriv_eq_zero (differentiable_snd_of_contDiff hf 0) (fun y' ↦ hy 0 y') y 0
  exact h1.trans h2

private lemma contDiff_partialX {f : ℝ → ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ (k + 1) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) := by
  have hfd : ContDiff ℝ k (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p) :=
    hf.fderiv_right le_rfl
  have heq : (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (1, 0) := by
    ext ⟨x, y⟩
    have hcomp : HasDerivAt (fun x' ↦ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x', y))
        (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x, y) (1, 0)) x := by
      have h1 : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x h1
    rw [partialX_def]
    exact hcomp.deriv
  rw [heq]
  exact hfd.clm_apply contDiff_const

private lemma contDiff_partialY {f : ℝ → ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ (k + 1) (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) := by
  have hfd : ContDiff ℝ k (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p) :=
    hf.fderiv_right le_rfl
  have heq : (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (0, 1) := by
    ext ⟨x, y⟩
    have hcomp : HasDerivAt (fun y' ↦ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x, y'))
        (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x, y) (0, 1)) y := by
      have h1 : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt y h1
    rw [partialY_def]
    exact hcomp.deriv
  rw [heq]
  exact hfd.clm_apply contDiff_const

private lemma partialY_partialX_eq_partialXY {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x y : ℝ) :
    partialY (partialX f) x y = partialXY f x y := by
  have h1 : (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (1, 0) := by
    ext ⟨a, b⟩
    have hc : HasDerivAt (fun a' : ℝ ↦ (a', b)) (1, 0) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    rw [partialX_def]
    exact ((hf.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt a hc).deriv
  have h2 : (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (0, 1) := by
    ext ⟨a, b⟩
    have hc : HasDerivAt (fun b' : ℝ ↦ (a, b')) (0, 1) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    rw [partialY_def]
    exact ((hf.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt b hc).deriv
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2)) (x, y) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable (by decide)).differentiableAt
  have hdY : HasDerivAt (fun y' ↦ partialX f x y')
      (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2)) (x, y) (0, 1) (1, 0)) y := by
    have hc : HasDerivAt (fun y' : ℝ ↦ (x, y')) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hcomp : HasDerivAt
        (fun y' ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x, y') (1, 0))
        (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2)) (x, y) (0, 1) (1, 0)) y := by
      simpa using
        (hfd2.hasFDerivAt.comp_hasDerivAt y hc).clm_apply (hasDerivAt_const y ((1, 0) : ℝ × ℝ))
    have hp1 : (fun y' ↦ partialX f x y') =
        fun y' ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x, y') (1, 0) := by
      ext y'; exact congr_fun h1 (x, y')
    rw [hp1]
    exact hcomp
  have hdX : HasDerivAt (fun x' ↦ partialY f x' y)
      (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2)) (x, y) (1, 0) (0, 1)) x := by
    have hc : HasDerivAt (fun x' : ℝ ↦ (x', y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hcomp : HasDerivAt
        (fun x' ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x', y) (0, 1))
        (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2)) (x, y) (1, 0) (0, 1)) x := by
      simpa using
        (hfd2.hasFDerivAt.comp_hasDerivAt x hc).clm_apply (hasDerivAt_const x ((0, 1) : ℝ × ℝ))
    have hp2 : (fun x' ↦ partialY f x' y) =
        fun x' ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (x', y) (0, 1) := by
      ext x'; exact congr_fun h2 (x', y)
    rw [hp2]
    exact hcomp
  rw [partialY_def, hdY.deriv, partialXY_apply, partialX_def, hdX.deriv]
  exact ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := (x, y))) (by simp) (0, 1) (1, 0)

/-- A `C²` function on `ℝ × ℝ` whose second partial derivatives `∂_x² f`, `∂_y² f`, and `∂_x∂_y f`
vanish everywhere is affine in `(x, y)`. -/
lemma affine_of_second_partials_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hxx : ∀ x y : ℝ, partialX2 f x y = 0)
    (hyy : ∀ x y : ℝ, partialY2 f x y = 0)
    (hxy : ∀ x y : ℝ, partialXY f x y = 0) :
    ∃ a₀ ax ay : ℝ, ∀ x y : ℝ, f x y = a₀ + ax * x + ay * y := by
  refine ⟨f 0 0, partialX f 0 0, partialY f 0 0, fun x y ↦ ?_⟩
  have hfx_const : ∀ x' y' : ℝ, partialX f x' y' = partialX f 0 0 := fun x' y' ↦
    const_of_first_partials_zero (contDiff_partialX (k := 1) hf) hxx
      (fun a b ↦ (partialY_partialX_eq_partialXY hf a b).trans (hxy a b)) x' y'
  have hfy_const : ∀ y' : ℝ, partialY f 0 y' = partialY f 0 0 := fun y' ↦
    is_const_of_deriv_eq_zero
      (differentiable_snd_of_contDiff (contDiff_partialY (k := 1) hf) 0)
      (fun b ↦ hyy 0 b) y' 0
  have hstep1 : f x y - partialX f 0 0 * x = f 0 y := by
    have hd : ∀ x' : ℝ, deriv (fun s ↦ f s y - partialX f 0 0 * s) x' = 0 := by
      intro x'
      have hfd1 := (differentiable_fst_of_contDiff (hf.of_le (by decide)) y x').hasDerivAt
      have hfd2 := (hasDerivAt_id x').const_mul (partialX f 0 0)
      have hd' : deriv (fun s ↦ f s y - partialX f 0 0 * s) x' =
          deriv (fun s ↦ f s y) x' - partialX f 0 0 * 1 := by
        simpa using (hfd1.fun_sub hfd2).deriv
      rw [hd']
      change partialX f x' y - partialX f 0 0 * 1 = 0
      rw [hfx_const x' y, mul_one, sub_self]
    have hdiff : Differentiable ℝ (fun s ↦ f s y - partialX f 0 0 * s) :=
      (differentiable_fst_of_contDiff (hf.of_le (by decide)) y).sub
        (differentiable_id.const_mul _)
    have hconst := is_const_of_deriv_eq_zero hdiff hd x 0
    simpa using hconst
  have hstep2 : f 0 y - partialY f 0 0 * y = f 0 0 := by
    have hd : ∀ y' : ℝ, deriv (fun s ↦ f 0 s - partialY f 0 0 * s) y' = 0 := by
      intro y'
      have hfd1 := (differentiable_snd_of_contDiff (hf.of_le (by decide)) 0 y').hasDerivAt
      have hfd2 := (hasDerivAt_id y').const_mul (partialY f 0 0)
      have hd' : deriv (fun s ↦ f 0 s - partialY f 0 0 * s) y' =
          deriv (fun s ↦ f 0 s) y' - partialY f 0 0 * 1 := by
        simpa using (hfd1.fun_sub hfd2).deriv
      rw [hd']
      change partialY f 0 y' - partialY f 0 0 * 1 = 0
      rw [hfy_const y', mul_one, sub_self]
    have hdiff : Differentiable ℝ (fun s ↦ f 0 s - partialY f 0 0 * s) :=
      (differentiable_snd_of_contDiff (hf.of_le (by decide)) 0).sub
        (differentiable_id.const_mul _)
    have hconst := is_const_of_deriv_eq_zero hdiff hd y 0
    simpa using hconst
  linarith

/-- A `C³` function on `ℝ × ℝ` whose third partial derivatives `∂_x³ f`, `∂_y³ f`, `∂_x²∂_y f`,
and `∂_x∂_y² f` vanish everywhere is quadratic in `(x, y)`. -/
lemma quad_of_third_partials_zero {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ f p.1 p.2))
    (hxxx : ∀ x y : ℝ, partialX3 f x y = 0)
    (hyyy : ∀ x y : ℝ, partialY3 f x y = 0)
    (hxxy : ∀ x y : ℝ, partialX2Y f x y = 0)
    (hxyy : ∀ x y : ℝ, partialXY2 f x y = 0) :
    ∃ c₀ cx cy cxx cyy cxy : ℝ, ∀ x y : ℝ,
      f x y = c₀ + cx * x + cy * y + (1 / 2) * cxx * x ^ 2 +
        (1 / 2) * cyy * y ^ 2 + cxy * (x * y) := by
  have hfx_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) :=
    contDiff_partialX (k := 2) hf
  obtain ⟨cx, cxx, cxy, hfx⟩ := affine_of_second_partials_zero hfx_cd hxxx
    (fun a b ↦ by
      have h2 : partialY (partialY (partialX f)) a b = partialY (partialXY f) a b := by
        simp only [partialY_def]
        congr 1
        ext b'
        exact partialY_partialX_eq_partialXY (hf.of_le (by decide)) a b'
      exact h2.trans (hxyy a b))
    (fun a b ↦ by
      have h1 : partialX (partialY (partialX f)) a b = partialX (partialXY f) a b := by
        simp only [partialX_def]
        congr 1
        ext a'
        exact partialY_partialX_eq_partialXY (hf.of_le (by decide)) a' b
      exact h1.trans (hxxy a b))
  have hfy0_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) :=
    contDiff_partialY (k := 2) hf
  obtain ⟨_, _, cyy, hfy0⟩ := affine_of_second_partials_zero hfy0_cd
    (fun a b ↦ hxxy a b) (fun a b ↦ hyyy a b)
    (fun a b ↦ (partialY_partialX_eq_partialXY hfy0_cd a b).symm.trans (hxyy a b))
  refine ⟨f 0 0, cx, partialY f 0 0, cxx, cyy, cxy, fun x y ↦ ?_⟩
  have hstep1 : f x y - (cx * x + (1 / 2) * cxx * x ^ 2 + cxy * (x * y)) = f 0 y := by
    let p : ℝ → ℝ := fun s ↦ f s y - (cx * s + (1 / 2) * cxx * s ^ 2 + cxy * (s * y))
    have hd : ∀ s : ℝ, deriv p s = 0 := by
      intro s
      have h1 := (differentiable_fst_of_contDiff (hf.of_le (by decide)) y s).hasDerivAt
      have h2 : HasDerivAt (fun u ↦ cx * u + (1 / 2) * cxx * u ^ 2 + cxy * (u * y))
          (cx + cxx * s + cxy * y) s := by
        have ha := ((hasDerivAt_id s).const_mul cx).add
          ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * cxx))
        have hb := ((hasDerivAt_id s).mul_const y).const_mul cxy
        convert ha.add hb using 1
        · ext u; rfl
        · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      rw [(h1.fun_sub h2).deriv]
      change partialX f s y - (cx + cxx * s + cxy * y) = 0
      rw [hfx s y, sub_self]
    have hdiff : Differentiable ℝ p := by
      refine (differentiable_fst_of_contDiff (hf.of_le (by decide)) y).sub ?_
      exact ((differentiable_id.const_mul cx).add
        ((differentiable_id.pow 2).const_mul ((1 / 2) * cxx))).add
        ((differentiable_id.mul_const y).const_mul cxy)
    have hconst := is_const_of_deriv_eq_zero hdiff hd x 0
    simpa [p] using hconst
  have hstep2 : f 0 y - (partialY f 0 0 * y + (1 / 2) * cyy * y ^ 2) = f 0 0 := by
    let q : ℝ → ℝ := fun s ↦ f 0 s - (partialY f 0 0 * s + (1 / 2) * cyy * s ^ 2)
    have hd : ∀ s : ℝ, deriv q s = 0 := by
      intro s
      have h1 := (differentiable_snd_of_contDiff (hf.of_le (by decide)) 0 s).hasDerivAt
      have h2 : HasDerivAt (fun u ↦ partialY f 0 0 * u + (1 / 2) * cyy * u ^ 2)
          (partialY f 0 0 + cyy * s) s := by
        have ha := (hasDerivAt_id s).const_mul (partialY f 0 0)
        have hb := (hasDerivAt_pow 2 s).const_mul ((1 / 2) * cyy)
        convert ha.add hb using 1
        · ext u; rfl
        · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      rw [(h1.fun_sub h2).deriv]
      change partialY f 0 s - (partialY f 0 0 + cyy * s) = 0
      have hfy_eq : partialY f 0 s = partialY f 0 0 + cyy * s := by
        have h0 := hfy0 0 0
        have hs := hfy0 0 s
        linarith
      rw [hfy_eq, sub_self]
    have hdiff : Differentiable ℝ q := by
      refine (differentiable_snd_of_contDiff (hf.of_le (by decide)) 0).sub ?_
      exact (differentiable_id.const_mul (partialY f 0 0)).add
        ((differentiable_id.pow 2).const_mul ((1 / 2) * cyy))
    have hconst := is_const_of_deriv_eq_zero hdiff hd y 0
    simpa [q] using hconst
  linarith

/-! ### Interval Integration Helpers for Polynomial Spatial Forms -/

/-- Pulls affine spatial basis functions `1, x, y` out of `∫ τ in (0 : ℝ)..t, ...` for
continuous time-dependent coefficients. -/
lemma intervalIntegral_affine_xy {a₀ ax ay : ℝ → ℝ}
    (ha₀ : Continuous a₀) (hax : Continuous ax) (hay : Continuous ay) (x y t : ℝ) :
    (∫ τ in (0 : ℝ)..t, (a₀ τ + ax τ * x + ay τ * y)) =
      (∫ τ in (0 : ℝ)..t, a₀ τ) + (∫ τ in (0 : ℝ)..t, ax τ) * x +
        (∫ τ in (0 : ℝ)..t, ay τ) * y := by
  have hi₀ : IntervalIntegrable a₀ MeasureTheory.volume 0 t := ha₀.intervalIntegrable 0 t
  have hix : IntervalIntegrable (fun τ ↦ ax τ * x) MeasureTheory.volume 0 t :=
    (hax.mul continuous_const).intervalIntegrable 0 t
  have hiy : IntervalIntegrable (fun τ ↦ ay τ * y) MeasureTheory.volume 0 t :=
    (hay.mul continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add (hi₀.add hix) hiy,
    intervalIntegral.integral_add hi₀ hix,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

/-- Pulls quadratic spatial basis functions `1, x, y, x², y², x y` out of `∫ τ in (0 : ℝ)..t, ...`
for continuous time-dependent coefficients. -/
lemma intervalIntegral_quad_xy {c₀ cx cy cxx cyy cxy : ℝ → ℝ}
    (hc₀ : Continuous c₀) (hcx : Continuous cx) (hcy : Continuous cy)
    (hcxx : Continuous cxx) (hcyy : Continuous cyy) (hcxy : Continuous cxy) (x y t : ℝ) :
    (∫ τ in (0 : ℝ)..t,
      (c₀ τ + cx τ * x + cy τ * y + (1 / 2) * cxx τ * x ^ 2 +
        (1 / 2) * cyy τ * y ^ 2 + cxy τ * (x * y))) =
      (∫ τ in (0 : ℝ)..t, c₀ τ) + (∫ τ in (0 : ℝ)..t, cx τ) * x +
        (∫ τ in (0 : ℝ)..t, cy τ) * y +
        (1 / 2) * (∫ τ in (0 : ℝ)..t, cxx τ) * x ^ 2 +
        (1 / 2) * (∫ τ in (0 : ℝ)..t, cyy τ) * y ^ 2 +
        (∫ τ in (0 : ℝ)..t, cxy τ) * (x * y) := by
  have hi₀ : IntervalIntegrable c₀ MeasureTheory.volume 0 t := hc₀.intervalIntegrable 0 t
  have hix : IntervalIntegrable (fun τ ↦ cx τ * x) MeasureTheory.volume 0 t :=
    (hcx.mul continuous_const).intervalIntegrable 0 t
  have hiy : IntervalIntegrable (fun τ ↦ cy τ * y) MeasureTheory.volume 0 t :=
    (hcy.mul continuous_const).intervalIntegrable 0 t
  have hixx : IntervalIntegrable (fun τ ↦ (1 / 2) * cxx τ * x ^ 2) MeasureTheory.volume 0 t :=
    ((continuous_const.mul hcxx).mul continuous_const).intervalIntegrable 0 t
  have hiyy : IntervalIntegrable (fun τ ↦ (1 / 2) * cyy τ * y ^ 2) MeasureTheory.volume 0 t :=
    ((continuous_const.mul hcyy).mul continuous_const).intervalIntegrable 0 t
  have hixy : IntervalIntegrable (fun τ ↦ cxy τ * (x * y)) MeasureTheory.volume 0 t :=
    (hcxy.mul continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add ((((hi₀.add hix).add hiy).add hixx).add hiyy) hixy,
    intervalIntegral.integral_add (((hi₀.add hix).add hiy).add hixx) hiyy,
    intervalIntegral.integral_add ((hi₀.add hix).add hiy) hixx,
    intervalIntegral.integral_add (hi₀.add hix) hiy,
    intervalIntegral.integral_add hi₀ hix,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

end Papers.arxiv_2301_02957
