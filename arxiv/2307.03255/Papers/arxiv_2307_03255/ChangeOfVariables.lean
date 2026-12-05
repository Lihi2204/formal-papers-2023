module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolf Mirotin, "Some remarks on the
   solution of the cell growth equation", arXiv:2307.03255 (v1), https://arxiv.org/abs/2307.03255v1,
   DOI: https://doi.org/10.1098/rspa.2023.0534. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift

/-!
# Change of Variables and Whole-Line Extension for the Cell Growth Equation

This module formalizes the initial--boundary value formulation, the exponential gauge
transformation, and the zero extension to the whole real line for the pantograph-type cell growth
partial differential equation studied by A. R. Mirotin (`arXiv:2307.03255v1`):

$$\frac{\partial n(x, t)}{\partial t} + g \frac{\partial n(x, t)}{\partial x}
  = b \alpha^2 n(\alpha x, t) - (b + \mu) n(x, t), \qquad x \ge 0,\; t \ge 0,$$

with initial condition $n(x, 0) = n_0(x)$ for $x \ge 0$ and boundary condition $n(0, t) = 0$ for
$t \ge 0$.

Every time and space derivative is formulated via explicit `HasDerivWithinAt` and `HasDerivAt`
witnesses so that no statement relies on default values of `deriv` at non-differentiable points.

## Main declarations

* `IsCellGrowthIBVPSolution`: classical solution on $[0, \infty) \times [0, \infty)$ of
  the original cell growth initial--boundary value problem.
* `IsTransformedIBVPSolution`: classical solution on $[0, \infty) \times [0, \infty)$ of
  the gauge-transformed initial--boundary value problem
  $\partial_t u = -g \partial_x u + b \alpha^2 u(\alpha x, t)$.
* `IsWholeLineCauchySolution` and `IsWholeLineCellGrowthSolution`: classical
  solutions on $\mathbb{R} \times [0, \infty)$ with two-sided spatial derivatives `HasDerivAt`.
* `gaugeTransform`, `invGaugeTransform`, and `gaugeTransformEquiv`: the exponential change of
  variables $n(x, t) = e^{-(b + \mu) t} u(x, t)$ bundled as an equivalence on space-time functions.
* `isCellGrowthIBVPSolution_gaugeTransform_iff` and
  `isWholeLineCellGrowthSolution_gaugeTransform_iff`: two-way equivalence between the
  original and transformed PDE problems under the exponential gauge transformation.
* `isClassicalSolution_subScalar_exp_smul_iff`, `isClassicalSolution_expShift_iff`, and
  `isMildSolution_expShift_iff`: abstract Banach-space gauge equivalences for classical and mild
  solutions of operator Cauchy problems under scalar generator shifts `LinearPMap.subScalar` and
  semigroup exponential shifts `StronglyContinuousSemigroup.expShift`.
* `extendZeroNonpos` and `extendSolZeroNonpos`: extension by zero on $(-\infty, 0]$ of initial
  profiles and space-time functions.
* `hasDerivWithinAt_zero_at_boundary_of_isTransformedIBVPSolution`: for $g \ne 0$, any solution of
  the transformed IBVP automatically has vanishing right-hand spatial derivative at $x = 0$.
* `isWholeLineCauchySolution_extendSolZeroNonpos`: Mirotin's zero-extension theorem extending any
  transformed IBVP solution on $[0, \infty) \times [0, \infty)$ by zero on $x \le 0$ to a
  whole-line Cauchy solution on $\mathbb{R} \times [0, \infty)$ whenever $g \ne 0$ and
  $0 \le \alpha$, together with the converse restriction theorem
  `isTransformedIBVPSolution_of_isWholeLineCauchySolution`, smooth positive witnesses, and
  sharpness counterexamples for $g = 0$ and $\alpha < 0$.

## Source correspondence

* Equation `\label{CG1}`, `\label{BC1}` (Section 1): `IsCellGrowthIBVPSolution`.
* Equation `\label{CHANGE}` (Section 2): `gaugeTransform`, `invGaugeTransform`,
  `gaugeTransformEquiv`.
* Equation `\label{CG2}`, `\label{BC2}` (Section 2): `IsTransformedIBVPSolution`,
  `IsWholeLineCauchySolution`, `isCellGrowthIBVPSolution_gaugeTransform_iff`,
  `isClassicalSolution_subScalar_exp_smul_iff`, `isClassicalSolution_expShift_iff`,
  `isMildSolution_expShift_iff`.
* Whole-line zero extension on $x \le 0$ (Section 2, paragraphs following `\label{BC2}`):
  `extendZeroNonpos`, `extendSolZeroNonpos`,
  `hasDerivWithinAt_zero_at_boundary_of_isTransformedIBVPSolution`,
  `isWholeLineCauchySolution_extendSolZeroNonpos`,
  `isTransformedIBVPSolution_of_isWholeLineCauchySolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter MeasureTheory

namespace Papers.arxiv_2307_03255

/-! ### 1. Half-line IBVP and whole-line Cauchy problem formulations -/

/-- Pointwise classical solution on `[0, ∞) × [0, ∞)` of the cell growth initial--boundary value
problem `∂n/∂t + g ∂n/∂x = b α² n(α x, t) - (b + μ) n(x, t)` with initial condition
`n(x, 0) = n₀(x)` for `x ≥ 0` and boundary condition `n(0, t) = 0` for `t ≥ 0`. -/
def IsCellGrowthIBVPSolution (g μ b α : ℝ) (n₀ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → n x 0 = n₀ x) ∧
  (∀ t : ℝ, 0 ≤ t → n 0 t = 0) ∧
  ∀ (x t : ℝ), 0 ≤ x → 0 ≤ t → ∃ dt dx : ℝ,
    HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
    HasDerivWithinAt (fun y ↦ n y t) dx (Set.Ici 0) x ∧
    dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t

/-- Definitional unfolding of `IsCellGrowthIBVPSolution`. -/
theorem isCellGrowthIBVPSolution_def (g μ b α : ℝ) (n₀ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) :
    IsCellGrowthIBVPSolution g μ b α n₀ n =
      ((∀ x : ℝ, 0 ≤ x → n x 0 = n₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → n 0 t = 0) ∧
      ∀ (x t : ℝ), 0 ≤ x → 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ n y t) dx (Set.Ici 0) x ∧
        dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t) := by rfl

@[simp, grind =]
theorem isCellGrowthIBVPSolution_iff {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} :
    IsCellGrowthIBVPSolution g μ b α n₀ n ↔
      (∀ x : ℝ, 0 ≤ x → n x 0 = n₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → n 0 t = 0) ∧
      ∀ (x t : ℝ), 0 ≤ x → 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ n y t) dx (Set.Ici 0) x ∧
        dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t :=
  Iff.rfl

/-- Evaluation of a solution of the cell growth IBVP at initial time `t = 0`. -/
theorem IsCellGrowthIBVPSolution.apply_zero {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsCellGrowthIBVPSolution g μ b α n₀ n) {x : ℝ} (hx : 0 ≤ x) :
    n x 0 = n₀ x :=
  hn.1 x hx

/-- Evaluation of a solution of the cell growth IBVP on the boundary `x = 0`. -/
theorem IsCellGrowthIBVPSolution.zero_apply {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsCellGrowthIBVPSolution g μ b α n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    n 0 t = 0 :=
  hn.2.1 t ht

/-- Existence of half-line partial derivatives satisfying the cell growth equation at `(x, t)`. -/
theorem IsCellGrowthIBVPSolution.exists_deriv {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsCellGrowthIBVPSolution g μ b α n₀ n) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ∃ dt dx : ℝ,
      HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
      HasDerivWithinAt (fun y ↦ n y t) dx (Set.Ici 0) x ∧
      dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t :=
  hn.2.2 x t hx ht

/-- Compatibility of the initial and boundary conditions of `IsCellGrowthIBVPSolution` at `(0, 0)`
forces `n₀ 0 = 0`. -/
theorem IsCellGrowthIBVPSolution.initial_zero {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsCellGrowthIBVPSolution g μ b α n₀ n) :
    n₀ 0 = 0 := by
  rw [← hn.apply_zero le_rfl, hn.zero_apply le_rfl]

/-- Pointwise classical solution on `[0, ∞) × [0, ∞)` of the gauge-transformed initial--boundary
value problem `∂u/∂t = -g ∂u/∂x + b α² u(α x, t)` with initial condition `u(x, 0) = n₀(x)` for
`x ≥ 0` and boundary condition `u(0, t) = 0` for `t ≥ 0`. -/
def IsTransformedIBVPSolution (g b α : ℝ) (n₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → u x 0 = n₀ x) ∧
  (∀ t : ℝ, 0 ≤ t → u 0 t = 0) ∧
  ∀ (x t : ℝ), 0 ≤ x → 0 ≤ t → ∃ dt dx : ℝ,
    HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
    HasDerivWithinAt (fun y ↦ u y t) dx (Set.Ici 0) x ∧
    dt = -g * dx + b * α ^ 2 * u (α * x) t

/-- Definitional unfolding of `IsTransformedIBVPSolution`. -/
theorem isTransformedIBVPSolution_def (g b α : ℝ) (n₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTransformedIBVPSolution g b α n₀ u =
      ((∀ x : ℝ, 0 ≤ x → u x 0 = n₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → u 0 t = 0) ∧
      ∀ (x t : ℝ), 0 ≤ x → 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ u y t) dx (Set.Ici 0) x ∧
        dt = -g * dx + b * α ^ 2 * u (α * x) t) := by rfl

@[simp, grind =]
theorem isTransformedIBVPSolution_iff {g b α : ℝ} {n₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsTransformedIBVPSolution g b α n₀ u ↔
      (∀ x : ℝ, 0 ≤ x → u x 0 = n₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → u 0 t = 0) ∧
      ∀ (x t : ℝ), 0 ≤ x → 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ u y t) dx (Set.Ici 0) x ∧
        dt = -g * dx + b * α ^ 2 * u (α * x) t :=
  Iff.rfl

/-- Evaluation of a solution of the transformed IBVP at initial time `t = 0`. -/
theorem IsTransformedIBVPSolution.apply_zero {g b α : ℝ} {n₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTransformedIBVPSolution g b α n₀ u) {x : ℝ} (hx : 0 ≤ x) :
    u x 0 = n₀ x :=
  hu.1 x hx

/-- Evaluation of a solution of the transformed IBVP on the boundary `x = 0`. -/
theorem IsTransformedIBVPSolution.zero_apply {g b α : ℝ} {n₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTransformedIBVPSolution g b α n₀ u) {t : ℝ} (ht : 0 ≤ t) :
    u 0 t = 0 :=
  hu.2.1 t ht

/-- Existence of half-line partial derivatives satisfying the transformed PDE at `(x, t)`. -/
theorem IsTransformedIBVPSolution.exists_deriv {g b α : ℝ} {n₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTransformedIBVPSolution g b α n₀ u) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ∃ dt dx : ℝ,
      HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
      HasDerivWithinAt (fun y ↦ u y t) dx (Set.Ici 0) x ∧
      dt = -g * dx + b * α ^ 2 * u (α * x) t :=
  hu.2.2 x t hx ht

/-- Compatibility of the initial and boundary conditions of `IsTransformedIBVPSolution` at `(0, 0)`
forces `n₀ 0 = 0`. -/
theorem IsTransformedIBVPSolution.initial_zero {g b α : ℝ} {n₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTransformedIBVPSolution g b α n₀ u) :
    n₀ 0 = 0 := by
  rw [← hu.apply_zero le_rfl, hu.zero_apply le_rfl]

/-- Pointwise classical solution on `ℝ × [0, ∞)` of the transformed Cauchy problem
`∂u/∂t = -g ∂u/∂x + b α² u(α x, t)` with `u(x, 0) = u₀(x)` for all `x ∈ ℝ` and two-sided spatial
derivatives `HasDerivAt`. -/
def IsWholeLineCauchySolution (g b α : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, u x 0 = u₀ x) ∧
  ∀ (x t : ℝ), 0 ≤ t → ∃ dt dx : ℝ,
    HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
    HasDerivAt (fun y ↦ u y t) dx x ∧
    dt = -g * dx + b * α ^ 2 * u (α * x) t

/-- Definitional unfolding of `IsWholeLineCauchySolution`. -/
theorem isWholeLineCauchySolution_def (g b α : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsWholeLineCauchySolution g b α u₀ u =
      ((∀ x : ℝ, u x 0 = u₀ x) ∧
      ∀ (x t : ℝ), 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
        HasDerivAt (fun y ↦ u y t) dx x ∧
        dt = -g * dx + b * α ^ 2 * u (α * x) t) := by rfl

@[simp, grind =]
theorem isWholeLineCauchySolution_iff {g b α : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsWholeLineCauchySolution g b α u₀ u ↔
      (∀ x : ℝ, u x 0 = u₀ x) ∧
      ∀ (x t : ℝ), 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
        HasDerivAt (fun y ↦ u y t) dx x ∧
        dt = -g * dx + b * α ^ 2 * u (α * x) t :=
  Iff.rfl

/-- Evaluation of a whole-line Cauchy solution at initial time `t = 0`. -/
theorem IsWholeLineCauchySolution.apply_zero {g b α : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWholeLineCauchySolution g b α u₀ u) (x : ℝ) :
    u x 0 = u₀ x :=
  hu.1 x

/-- Existence of time and two-sided spatial derivatives satisfying the transformed PDE on `ℝ`. -/
theorem IsWholeLineCauchySolution.exists_deriv {g b α : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWholeLineCauchySolution g b α u₀ u) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ dt dx : ℝ,
      HasDerivWithinAt (fun s ↦ u x s) dt (Set.Ici 0) t ∧
      HasDerivAt (fun y ↦ u y t) dx x ∧
      dt = -g * dx + b * α ^ 2 * u (α * x) t :=
  hu.2 x t ht

/-- Pointwise classical solution on `ℝ × [0, ∞)` of the untransformed cell growth Cauchy problem
`∂n/∂t + g ∂n/∂x = b α² n(α x, t) - (b + μ) n(x, t)` with `n(x, 0) = n₀(x)` for all `x ∈ ℝ` and
two-sided spatial derivatives `HasDerivAt`. -/
def IsWholeLineCellGrowthSolution (g μ b α : ℝ) (n₀ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, n x 0 = n₀ x) ∧
  ∀ (x t : ℝ), 0 ≤ t → ∃ dt dx : ℝ,
    HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
    HasDerivAt (fun y ↦ n y t) dx x ∧
    dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t

/-- Definitional unfolding of `IsWholeLineCellGrowthSolution`. -/
theorem isWholeLineCellGrowthSolution_def (g μ b α : ℝ) (n₀ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) :
    IsWholeLineCellGrowthSolution g μ b α n₀ n =
      ((∀ x : ℝ, n x 0 = n₀ x) ∧
      ∀ (x t : ℝ), 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
        HasDerivAt (fun y ↦ n y t) dx x ∧
        dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t) := by rfl

@[simp, grind =]
theorem isWholeLineCellGrowthSolution_iff {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} :
    IsWholeLineCellGrowthSolution g μ b α n₀ n ↔
      (∀ x : ℝ, n x 0 = n₀ x) ∧
      ∀ (x t : ℝ), 0 ≤ t → ∃ dt dx : ℝ,
        HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
        HasDerivAt (fun y ↦ n y t) dx x ∧
        dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t :=
  Iff.rfl

/-- Evaluation of a whole-line cell growth solution at initial time `t = 0`. -/
theorem IsWholeLineCellGrowthSolution.apply_zero {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsWholeLineCellGrowthSolution g μ b α n₀ n) (x : ℝ) :
    n x 0 = n₀ x :=
  hn.1 x

/-- Existence of time and two-sided spatial derivatives satisfying the cell growth PDE on `ℝ`. -/
theorem IsWholeLineCellGrowthSolution.exists_deriv {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsWholeLineCellGrowthSolution g μ b α n₀ n) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ dt dx : ℝ,
      HasDerivWithinAt (fun s ↦ n x s) dt (Set.Ici 0) t ∧
      HasDerivAt (fun y ↦ n y t) dx x ∧
      dt + g * dx = b * α ^ 2 * n (α * x) t - (b + μ) * n x t :=
  hn.2 x t ht

/-! ### 2. Exponential gauge transformation and PDE equivalences -/

/-- The exponential gauge transformation `n(x, t) = exp (-(b + μ) t) u(x, t)` converting solutions
of the transformed equation `∂_t u = -g ∂_x u + b α² u(α x, t)` into solutions of the cell growth
equation `∂_t n + g ∂_x n = b α² n(α x, t) - (b + μ) n(x, t)`. -/
def gaugeTransform (b μ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-(b + μ) * t) * u x t

/-- Definitional unfolding of `gaugeTransform`. -/
theorem gaugeTransform_def (b μ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gaugeTransform b μ u x t = Real.exp (-(b + μ) * t) * u x t := by rfl

@[simp, grind =]
theorem gaugeTransform_apply (b μ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gaugeTransform b μ u x t = Real.exp (-(b + μ) * t) * u x t := by rfl

/-- The inverse exponential gauge transformation `u(x, t) = exp ((b + μ) t) n(x, t)`. -/
def invGaugeTransform (b μ : ℝ) (n : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp ((b + μ) * t) * n x t

/-- Definitional unfolding of `invGaugeTransform`. -/
theorem invGaugeTransform_def (b μ : ℝ) (n : ℝ → ℝ → ℝ) (x t : ℝ) :
    invGaugeTransform b μ n x t = Real.exp ((b + μ) * t) * n x t := by rfl

@[simp, grind =]
theorem invGaugeTransform_apply (b μ : ℝ) (n : ℝ → ℝ → ℝ) (x t : ℝ) :
    invGaugeTransform b μ n x t = Real.exp ((b + μ) * t) * n x t := by rfl

@[simp]
theorem invGaugeTransform_gaugeTransform (b μ : ℝ) (u : ℝ → ℝ → ℝ) :
    invGaugeTransform b μ (gaugeTransform b μ u) = u := by
  ext x t
  simp only [invGaugeTransform_apply, gaugeTransform_apply, ← mul_assoc, ← Real.exp_add]
  have hexp : (b + μ) * t + -(b + μ) * t = 0 := by ring
  rw [hexp, Real.exp_zero, one_mul]

@[simp]
theorem gaugeTransform_invGaugeTransform (b μ : ℝ) (n : ℝ → ℝ → ℝ) :
    gaugeTransform b μ (invGaugeTransform b μ n) = n := by
  ext x t
  simp only [gaugeTransform_apply, invGaugeTransform_apply, ← mul_assoc, ← Real.exp_add]
  have hexp : -(b + μ) * t + (b + μ) * t = 0 := by ring
  rw [hexp, Real.exp_zero, one_mul]

/-- The exponential gauge transformation `u ↦ ((x, t) ↦ exp (-(b + μ) t) u(x, t))` bundled as a
bijection on space-time functions `ℝ → ℝ → ℝ`. -/
def gaugeTransformEquiv (b μ : ℝ) : (ℝ → ℝ → ℝ) ≃ (ℝ → ℝ → ℝ) where
  toFun := gaugeTransform b μ
  invFun := invGaugeTransform b μ
  left_inv := invGaugeTransform_gaugeTransform b μ
  right_inv := gaugeTransform_invGaugeTransform b μ

@[simp]
theorem gaugeTransformEquiv_apply (b μ : ℝ) (u : ℝ → ℝ → ℝ) :
    gaugeTransformEquiv b μ u = gaugeTransform b μ u := by rfl

@[simp]
theorem gaugeTransformEquiv_symm_apply (b μ : ℝ) (n : ℝ → ℝ → ℝ) :
    (gaugeTransformEquiv b μ).symm n = invGaugeTransform b μ n := by rfl

/-- Pointwise nonnegativity is preserved in both directions by `gaugeTransform`, since the
exponential factor `exp (-(b + μ) t)` is strictly positive. -/
theorem nonneg_iff_gaugeTransform_nonneg {b μ : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ} :
    0 ≤ u x t ↔ 0 ≤ gaugeTransform b μ u x t :=
  (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).symm

/-- Vanishing at a space-time point `(x, t)` is preserved by `gaugeTransform`. -/
theorem gaugeTransform_eq_zero_iff {b μ : ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ} :
    gaugeTransform b μ u x t = 0 ↔ u x t = 0 :=
  mul_eq_zero_iff_left (Real.exp_ne_zero _)

/-- Support on `(0, ∞)` (vanishing for all `x ≤ 0` and `t ≥ 0`) is preserved by `gaugeTransform`. -/
theorem forall_nonpos_gaugeTransform_eq_zero_iff {b μ : ℝ} {u : ℝ → ℝ → ℝ} :
    (∀ x t : ℝ, x ≤ 0 → 0 ≤ t → gaugeTransform b μ u x t = 0) ↔
      ∀ x t : ℝ, x ≤ 0 → 0 ≤ t → u x t = 0 := by
  simp only [gaugeTransform_eq_zero_iff]

private lemma hasDerivAt_exp_linear (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  exact hlin.exp

private lemma hasDerivWithinAt_exp_mul_Ici {c t df : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivWithinAt f df (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ Real.exp (c * s) * f s)
      (Real.exp (c * t) * (df + c * f t)) (Set.Ici 0) t := by
  have hprod := (hasDerivAt_exp_linear c t).hasDerivWithinAt.mul hf
  refine hprod.congr (fun _ _ ↦ rfl) rfl |> fun h ↦ ?_
  convert h using 1
  ring

private lemma isCellGrowthIBVPSolution_of_transformed {g μ b α : ℝ} {n₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsTransformedIBVPSolution g b α n₀ u) :
    IsCellGrowthIBVPSolution g μ b α n₀ (gaugeTransform b μ u) := by
  refine ⟨fun x hx ↦ ?_, fun t ht ↦ ?_, fun x t hx ht ↦ ?_⟩
  · simp [hu.apply_zero hx]
  · simp [hu.zero_apply ht]
  · obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hu.exists_deriv hx ht
    refine ⟨Real.exp (-(b + μ) * t) * (dt + -(b + μ) * u x t),
      Real.exp (-(b + μ) * t) * dx,
      hasDerivWithinAt_exp_mul_Ici hdt,
      hdx.const_mul (Real.exp (-(b + μ) * t)), ?_⟩
    simp only [gaugeTransform_apply]
    rw [hpde]
    ring

private lemma isTransformedIBVPSolution_of_cellGrowth {g μ b α : ℝ} {n₀ : ℝ → ℝ}
    {n : ℝ → ℝ → ℝ} (hn : IsCellGrowthIBVPSolution g μ b α n₀ n) :
    IsTransformedIBVPSolution g b α n₀ (invGaugeTransform b μ n) := by
  refine ⟨fun x hx ↦ ?_, fun t ht ↦ ?_, fun x t hx ht ↦ ?_⟩
  · simp [hn.apply_zero hx]
  · simp [hn.zero_apply ht]
  · obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hn.exists_deriv hx ht
    refine ⟨Real.exp ((b + μ) * t) * (dt + (b + μ) * n x t),
      Real.exp ((b + μ) * t) * dx,
      hasDerivWithinAt_exp_mul_Ici hdt,
      hdx.const_mul (Real.exp ((b + μ) * t)), ?_⟩
    simp only [invGaugeTransform_apply]
    have hdt_eq : dt = -g * dx + b * α ^ 2 * n (α * x) t - (b + μ) * n x t := by linarith
    rw [hdt_eq]
    ring

/-- The exponential change of variables `n(x, t) = exp (-(b + μ) t) u(x, t)` transforms classical
solutions of `∂_t u = -g ∂_x u + b α² u(α x, t)` on `[0, ∞) × [0, ∞)` bijectively into classical
solutions of the cell growth IBVP `∂_t n + g ∂_x n = b α² n(α x, t) - (b + μ) n(x, t)`. -/
theorem isCellGrowthIBVPSolution_gaugeTransform_iff (g μ b α : ℝ) (n₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsCellGrowthIBVPSolution g μ b α n₀ (gaugeTransform b μ u) ↔
      IsTransformedIBVPSolution g b α n₀ u := by
  refine ⟨fun hn ↦ ?_, isCellGrowthIBVPSolution_of_transformed⟩
  simpa only [invGaugeTransform_gaugeTransform] using isTransformedIBVPSolution_of_cellGrowth hn

/-- Symmetric form of the half-line IBVP gauge equivalence in terms of `invGaugeTransform`. -/
theorem isTransformedIBVPSolution_invGaugeTransform_iff (g μ b α : ℝ) (n₀ : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) :
    IsTransformedIBVPSolution g b α n₀ (invGaugeTransform b μ n) ↔
      IsCellGrowthIBVPSolution g μ b α n₀ n := by
  rw [← isCellGrowthIBVPSolution_gaugeTransform_iff g μ b α n₀ (invGaugeTransform b μ n),
    gaugeTransform_invGaugeTransform]

private lemma isWholeLineCellGrowthSolution_of_cauchy {g μ b α : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWholeLineCauchySolution g b α u₀ u) :
    IsWholeLineCellGrowthSolution g μ b α u₀ (gaugeTransform b μ u) := by
  refine ⟨fun x ↦ by simp [hu.apply_zero x], fun x t ht ↦ ?_⟩
  obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hu.exists_deriv x ht
  refine ⟨Real.exp (-(b + μ) * t) * (dt + -(b + μ) * u x t),
    Real.exp (-(b + μ) * t) * dx,
    hasDerivWithinAt_exp_mul_Ici hdt,
    hdx.const_mul (Real.exp (-(b + μ) * t)), ?_⟩
  simp only [gaugeTransform_apply]
  rw [hpde]
  ring

private lemma isWholeLineCauchySolution_of_cellGrowth {g μ b α : ℝ} {n₀ : ℝ → ℝ}
    {n : ℝ → ℝ → ℝ} (hn : IsWholeLineCellGrowthSolution g μ b α n₀ n) :
    IsWholeLineCauchySolution g b α n₀ (invGaugeTransform b μ n) := by
  refine ⟨fun x ↦ by simp [hn.apply_zero x], fun x t ht ↦ ?_⟩
  obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hn.exists_deriv x ht
  refine ⟨Real.exp ((b + μ) * t) * (dt + (b + μ) * n x t),
    Real.exp ((b + μ) * t) * dx,
    hasDerivWithinAt_exp_mul_Ici hdt,
    hdx.const_mul (Real.exp ((b + μ) * t)), ?_⟩
  simp only [invGaugeTransform_apply]
  have hdt_eq : dt = -g * dx + b * α ^ 2 * n (α * x) t - (b + μ) * n x t := by linarith
  rw [hdt_eq]
  ring

/-- Whole-line gauge equivalence: `n = gaugeTransform b μ u` solves the cell growth Cauchy problem
on `ℝ × [0, ∞)` if and only if `u` solves the transformed Cauchy problem on `ℝ × [0, ∞)`. -/
theorem isWholeLineCellGrowthSolution_gaugeTransform_iff (g μ b α : ℝ) (u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsWholeLineCellGrowthSolution g μ b α u₀ (gaugeTransform b μ u) ↔
      IsWholeLineCauchySolution g b α u₀ u := by
  refine ⟨fun hn ↦ ?_, isWholeLineCellGrowthSolution_of_cauchy⟩
  simpa only [invGaugeTransform_gaugeTransform] using isWholeLineCauchySolution_of_cellGrowth hn

/-- Symmetric form of the whole-line gauge equivalence in terms of `invGaugeTransform`. -/
theorem isWholeLineCauchySolution_invGaugeTransform_iff (g μ b α : ℝ) (n₀ : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) :
    IsWholeLineCauchySolution g b α n₀ (invGaugeTransform b μ n) ↔
      IsWholeLineCellGrowthSolution g μ b α n₀ n := by
  rw [← isWholeLineCellGrowthSolution_gaugeTransform_iff g μ b α n₀ (invGaugeTransform b μ n),
    gaugeTransform_invGaugeTransform]

/-! ### 3. Abstract Banach-space Cauchy problem gauge equivalence -/

section BanachGauge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isClassicalSolution_subScalar_exp_smul_of
    {A : X →ₗ.[ℝ] X} {c : ℝ} {x₀ : X} {u : ℝ → X}
    (hu : TauCeti.Semigroups.IsClassicalSolution A x₀ u) :
    TauCeti.Semigroups.IsClassicalSolution (LinearPMap.subScalar A c) x₀
      (fun t ↦ Real.exp (-(c * t)) • u t) := by
  have hu_cont : ContinuousOn u (Set.Ici 0) := hu.continuousOn
  rw [TauCeti.Semigroups.isClassicalSolution_iff] at hu ⊢
  obtain ⟨hu0, u', hu'_cont, hu_eq⟩ := hu
  refine ⟨by simp [hu0], fun t ↦ Real.exp (-(c * t)) • (u' t - c • u t), ?_, fun t ht ↦ ?_⟩
  · have hexp_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(c * t))) (Set.Ici 0) :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).continuousOn
    exact hexp_cont.smul (hu'_cont.sub (continuousOn_const.smul hu_cont))
  · obtain ⟨hut, hderiv, heq⟩ := hu_eq t ht
    have hvt : Real.exp (-(c * t)) • u t ∈ (LinearPMap.subScalar A c).domain := by
      rw [LinearPMap.subScalar_domain]
      exact A.domain.smul_mem (Real.exp (-(c * t))) hut
    refine ⟨hvt, ?_, ?_⟩
    · have hexp_d : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-(c * s)))
          (Real.exp (-(c * t)) * (-c)) (Set.Ici 0) t := by
        simpa only [neg_mul] using (hasDerivAt_exp_linear (-c) t).hasDerivWithinAt
      have hsmul := hexp_d.smul hderiv
      convert hsmul using 1
      module
    · rw [LinearPMap.subScalar_apply]
      have hsub : (⟨Real.exp (-(c * t)) • u t, LinearPMap.subScalar_domain A c ▸ hvt⟩ :
          A.domain) = Real.exp (-(c * t)) • ⟨u t, hut⟩ := rfl
      rw [hsub, LinearPMap.map_smul, ← heq]
      module

/-- Abstract classical Cauchy problem gauge equivalence: `t ↦ exp (-c t) • u(t)` is a classical
solution of `v' = (A - c I) v`, `v(0) = x₀` on `[0, ∞)` if and only if `u` is a classical solution
of `u' = A u`, `u(0) = x₀`. -/
theorem isClassicalSolution_subScalar_exp_smul_iff
    (A : X →ₗ.[ℝ] X) (c : ℝ) (x₀ : X) (u : ℝ → X) :
    TauCeti.Semigroups.IsClassicalSolution (LinearPMap.subScalar A c) x₀
      (fun t ↦ Real.exp (-(c * t)) • u t) ↔
      TauCeti.Semigroups.IsClassicalSolution A x₀ u := by
  refine ⟨fun hv ↦ ?_, isClassicalSolution_subScalar_exp_smul_of⟩
  have hback := isClassicalSolution_subScalar_exp_smul_of (c := -c) hv
  rw [LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero] at hback
  have hfun : (fun t ↦ Real.exp (-(-c * t)) • (Real.exp (-(c * t)) • u t)) = u := by
    ext t
    rw [smul_smul, ← Real.exp_add]
    have hexp : -(-c * t) + -(c * t) = 0 := by ring
    rw [hexp, Real.exp_zero, one_smul]
  rwa [hfun] at hback

/-- Semigroup classical Cauchy problem gauge equivalence: `t ↦ exp (-c t) • u(t)` is a classical
solution for the exponentially shifted semigroup `S.expShift c` if and only if `u` is a classical
solution for `S`. -/
theorem isClassicalSolution_expShift_iff
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (c : ℝ) (x₀ : X) (u : ℝ → X) :
    TauCeti.Semigroups.IsClassicalSolution (S.expShift c).generator x₀
      (fun t ↦ Real.exp (-(c * t)) • u t) ↔
      TauCeti.Semigroups.IsClassicalSolution S.generator x₀ u := by
  rw [S.generator_expShift, isClassicalSolution_subScalar_exp_smul_iff]

private lemma isMildSolution_congr_Ici {A : X →ₗ.[ℝ] X} {x₀ : X} {u w : ℝ → X}
    (hu : TauCeti.Semigroups.IsMildSolution A x₀ u) (heq : Set.EqOn u w (Set.Ici 0)) :
    TauCeti.Semigroups.IsMildSolution A x₀ w := by
  rw [TauCeti.Semigroups.isMildSolution_iff] at hu ⊢
  obtain ⟨hcomp, hcont, hu0, hint⟩ := hu
  refine ⟨hcomp, hcont.congr (fun t ht ↦ (heq ht).symm), (heq self_mem_Ici).symm.trans hu0,
    fun t ht ↦ ?_⟩
  obtain ⟨hut, hmap⟩ := hint t ht
  have hint_eq : (∫ s in Set.Ioc 0 t, u s) = ∫ s in Set.Ioc 0 t, w s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ heq hs.1.le
  refine ⟨hint_eq ▸ hut, ?_⟩
  have hdom_eq : (⟨∫ s in Set.Ioc 0 t, w s, hint_eq ▸ hut⟩ : A.domain) =
      ⟨∫ s in Set.Ioc 0 t, u s, hut⟩ := Subtype.ext hint_eq.symm
  rw [hdom_eq, hmap, heq ht]

/-- Abstract Banach-space mild Cauchy problem gauge equivalence: for a strongly continuous
semigroup `S` on a Banach space `X`, `t ↦ exp (-c t) • u(t)` is a mild solution for the
exponentially shifted semigroup `S.expShift c` if and only if `u` is a mild solution for `S`. -/
theorem isMildSolution_expShift_iff [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (c : ℝ) (x₀ : X) (u : ℝ → X) :
    TauCeti.Semigroups.IsMildSolution (S.expShift c).generator x₀
      (fun t ↦ Real.exp (-(c * t)) • u t) ↔
      TauCeti.Semigroups.IsMildSolution S.generator x₀ u := by
  have forward : ∀ (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (d : ℝ) (v : ℝ → X),
      TauCeti.Semigroups.IsMildSolution T.generator x₀ v →
        TauCeti.Semigroups.IsMildSolution (T.expShift d).generator x₀
          (fun t ↦ Real.exp (-(d * t)) • v t) := by
    intro T d v hv
    refine isMildSolution_congr_Ici ((T.expShift d).isMildSolution_realOperator x₀) fun t ht ↦ ?_
    rw [T.expShift_realOperator_apply_of_nonneg d t ht x₀, hv.eq_realOperator ht]
  refine ⟨fun hv ↦ ?_, forward S c u⟩
  have hback := forward (S.expShift c) (-c) (fun t ↦ Real.exp (-(c * t)) • u t) hv
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_expShift, add_neg_cancel,
    TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_zero] at hback
  refine isMildSolution_congr_Ici hback fun t _ ↦ ?_
  rw [smul_smul, ← Real.exp_add]
  have hexp : -(-c * t) + -(c * t) = 0 := by ring
  rw [hexp, Real.exp_zero, one_smul]

end BanachGauge

/-! ### 4. Zero extension from `[0, ∞)` to `ℝ` -/

/-- Extension of a one-variable profile `f : ℝ → ℝ` by zero on `(-∞, 0]`. -/
def extendZeroNonpos (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else f x

/-- Definitional unfolding of `extendZeroNonpos`. -/
theorem extendZeroNonpos_def (f : ℝ → ℝ) (x : ℝ) :
    extendZeroNonpos f x = if x ≤ 0 then 0 else f x := by rfl

@[simp, grind =]
theorem extendZeroNonpos_of_nonpos (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    extendZeroNonpos f x = 0 := by
  simp [extendZeroNonpos, hx]

@[simp, grind =]
theorem extendZeroNonpos_of_pos (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    extendZeroNonpos f x = f x := by
  simp [extendZeroNonpos, not_le.mpr hx]

/-- If `f 0 = 0`, then `extendZeroNonpos f` agrees with `f` on the entire closed half-line
`[0, ∞)`. -/
theorem extendZeroNonpos_of_nonneg_of_zero {f : ℝ → ℝ} (hf0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    extendZeroNonpos f x = f x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [hf0]
  · exact extendZeroNonpos_of_pos f hx_pos

/-- Extension of a space-time function `u : ℝ → ℝ → ℝ` by zero on `(-∞, 0] × ℝ`. -/
def extendSolZeroNonpos (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x ≤ 0 then 0 else u x t

/-- Definitional unfolding of `extendSolZeroNonpos`. -/
theorem extendSolZeroNonpos_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    extendSolZeroNonpos u x t = if x ≤ 0 then 0 else u x t := by rfl

@[simp, grind =]
theorem extendSolZeroNonpos_of_nonpos (u : ℝ → ℝ → ℝ) {x : ℝ} (t : ℝ) (hx : x ≤ 0) :
    extendSolZeroNonpos u x t = 0 := by
  simp [extendSolZeroNonpos, hx]

@[simp, grind =]
theorem extendSolZeroNonpos_of_pos (u : ℝ → ℝ → ℝ) {x : ℝ} (t : ℝ) (hx : 0 < x) :
    extendSolZeroNonpos u x t = u x t := by
  simp [extendSolZeroNonpos, not_le.mpr hx]

/-- If `u 0 t = 0`, then `extendSolZeroNonpos u x t = u x t` for all `x ≥ 0`. -/
theorem extendSolZeroNonpos_of_nonneg_of_zero {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu0 : u 0 t = 0) (hx : 0 ≤ x) :
    extendSolZeroNonpos u x t = u x t := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [hu0]
  · exact extendSolZeroNonpos_of_pos u t hx_pos

/-- `extendSolZeroNonpos` commutes with `gaugeTransform`. -/
theorem gaugeTransform_extendSolZeroNonpos (b μ : ℝ) (u : ℝ → ℝ → ℝ) :
    gaugeTransform b μ (extendSolZeroNonpos u) = extendSolZeroNonpos (gaugeTransform b μ u) := by
  ext x t
  by_cases hx : x ≤ 0
  · simp [hx]
  · simp [not_le.mp hx]

/-- Nonnegativity on `[0, ∞) × [0, ∞)` extends to nonnegativity on `ℝ × [0, ∞)` under
`extendSolZeroNonpos`. -/
theorem extendSolZeroNonpos_nonneg {u : ℝ → ℝ → ℝ}
    (hu : ∀ x t : ℝ, 0 ≤ x → 0 ≤ t → 0 ≤ u x t) {x t : ℝ} (ht : 0 ≤ t) :
    0 ≤ extendSolZeroNonpos u x t := by
  by_cases hx : x ≤ 0
  · simp [hx]
  · rw [extendSolZeroNonpos_of_pos u t (not_le.mp hx)]
    exact hu x t (not_le.mp hx).le ht

/-- Boundary spatial derivative vanishing: for any classical solution `u` of the transformed IBVP
with nonzero growth rate `g ≠ 0`, differentiating the boundary identity `u(0, t) = 0` in time and
evaluating the PDE at `x = 0` forces the right-hand spatial derivative at `x = 0` to vanish for
every `t ≥ 0`. -/
theorem hasDerivWithinAt_zero_at_boundary_of_isTransformedIBVPSolution
    {g b α : ℝ} {n₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsTransformedIBVPSolution g b α n₀ u) (hg : g ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun y ↦ u y t) 0 (Set.Ici 0) 0 := by
  obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hu.exists_deriv le_rfl ht
  have hdt0 : HasDerivWithinAt (fun s ↦ u 0 s) 0 (Set.Ici 0) t :=
    (hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)).congr
      (fun s hs ↦ hu.zero_apply hs) (hu.zero_apply ht)
  have hdt_eq : dt = 0 := (uniqueDiffOn_Ici 0 t ht).eq_deriv (Set.Ici 0) hdt hdt0
  rw [hdt_eq, mul_zero, hu.zero_apply ht, mul_zero, add_zero] at hpde
  have hdx_eq : dx = 0 := by
    have hmul : g * dx = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hg
  rwa [hdx_eq] at hdx

/-- Half-line to whole-line zero-extension theorem: if `g ≠ 0` and `0 ≤ α`, every solution `u` of
the transformed initial--boundary value problem on `[0, ∞) × [0, ∞)` extends by zero on `x ≤ 0` to a
whole-line Cauchy solution on `ℝ × [0, ∞)` with two-sided spatial derivatives everywhere, including
across the boundary `x = 0`. -/
theorem isWholeLineCauchySolution_extendSolZeroNonpos
    {g b α : ℝ} {n₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hg : g ≠ 0) (hα : 0 ≤ α) (hu : IsTransformedIBVPSolution g b α n₀ u) :
    IsWholeLineCauchySolution g b α (extendZeroNonpos n₀) (extendSolZeroNonpos u) := by
  refine ⟨fun x ↦ ?_, fun x t ht ↦ ?_⟩
  · by_cases hx : x ≤ 0
    · simp [hx]
    · have hx_pos : 0 < x := not_le.mp hx
      simp [hx_pos, hu.apply_zero hx_pos.le]
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · simpa only [extendSolZeroNonpos_of_nonpos u _ hx_neg.le] using
          hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · have hev : (fun y ↦ extendSolZeroNonpos u y t) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hx_neg] with y hy
          exact extendSolZeroNonpos_of_nonpos u t hy.le
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · have hαx : α * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hx_neg.le
        simp [hαx]
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · simpa only [extendSolZeroNonpos_of_nonpos u _ le_rfl] using
          hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
      · have hleft : HasDerivWithinAt (fun y ↦ extendSolZeroNonpos u y t) 0 (Set.Iic 0) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
            (fun y hy ↦ extendSolZeroNonpos_of_nonpos u t hy)
            (extendSolZeroNonpos_of_nonpos u t le_rfl)
        have hright_u := hasDerivWithinAt_zero_at_boundary_of_isTransformedIBVPSolution hu hg ht
        have hright : HasDerivWithinAt (fun y ↦ extendSolZeroNonpos u y t) 0 (Set.Ici 0) 0 :=
          hright_u.congr
            (fun y hy ↦ extendSolZeroNonpos_of_nonneg_of_zero (hu.zero_apply ht) hy)
            (extendSolZeroNonpos_of_nonneg_of_zero (hu.zero_apply ht) le_rfl)
        have hunion := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · simp
    · obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hu.exists_deriv hx_pos.le ht
      refine ⟨dt, dx, ?_, ?_, ?_⟩
      · simpa only [extendSolZeroNonpos_of_pos u _ hx_pos] using hdt
      · have hdx_full : HasDerivAt (fun y ↦ u y t) dx x := hdx.hasDerivAt (Ici_mem_nhds hx_pos)
        have hev : (fun y ↦ extendSolZeroNonpos u y t) =ᶠ[nhds x] fun y ↦ u y t := by
          filter_upwards [Ioi_mem_nhds hx_pos] with y hy
          exact extendSolZeroNonpos_of_pos u t hy
        exact hdx_full.congr_of_eventuallyEq hev
      · have hαx : 0 ≤ α * x := mul_nonneg hα hx_pos.le
        rw [extendSolZeroNonpos_of_nonneg_of_zero (hu.zero_apply ht) hαx]
        exact hpde

/-- Zero-extension theorem for the original cell growth IBVP: if `g ≠ 0` and `0 ≤ α`, every
solution `n` of `IsCellGrowthIBVPSolution` on `[0, ∞) × [0, ∞)` extends by zero on `x ≤ 0` to a
whole-line solution `IsWholeLineCellGrowthSolution` on `ℝ × [0, ∞)`. -/
theorem isWholeLineCellGrowthSolution_extendSolZeroNonpos
    {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hg : g ≠ 0) (hα : 0 ≤ α) (hn : IsCellGrowthIBVPSolution g μ b α n₀ n) :
    IsWholeLineCellGrowthSolution g μ b α (extendZeroNonpos n₀) (extendSolZeroNonpos n) := by
  have hu : IsTransformedIBVPSolution g b α n₀ (invGaugeTransform b μ n) :=
    (isTransformedIBVPSolution_invGaugeTransform_iff g μ b α n₀ n).mpr hn
  have hwhole := isWholeLineCauchySolution_extendSolZeroNonpos hg hα hu
  have hgauge := (isWholeLineCellGrowthSolution_gaugeTransform_iff g μ b α
    (extendZeroNonpos n₀) (extendSolZeroNonpos (invGaugeTransform b μ n))).mpr hwhole
  rwa [gaugeTransform_extendSolZeroNonpos, gaugeTransform_invGaugeTransform] at hgauge

/-- Converse restriction from `ℝ × [0, ∞)` to `[0, ∞) × [0, ∞)`: any whole-line Cauchy solution
satisfying the boundary condition `u(0, t) = 0` for `t ≥ 0` restricts to a solution of the
transformed IBVP. -/
theorem isTransformedIBVPSolution_of_isWholeLineCauchySolution
    {g b α : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWholeLineCauchySolution g b α u₀ u) (hbc : ∀ t : ℝ, 0 ≤ t → u 0 t = 0) :
    IsTransformedIBVPSolution g b α u₀ u := by
  refine ⟨fun x _ ↦ hu.apply_zero x, hbc, fun x t _ ht ↦ ?_⟩
  obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hu.exists_deriv x ht
  exact ⟨dt, dx, hdt, hdx.hasDerivWithinAt, hpde⟩

/-- Converse restriction for the original cell growth equation from `ℝ × [0, ∞)` to
`[0, ∞) × [0, ∞)`. -/
theorem isCellGrowthIBVPSolution_of_isWholeLineCellGrowthSolution
    {g μ b α : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hn : IsWholeLineCellGrowthSolution g μ b α n₀ n) (hbc : ∀ t : ℝ, 0 ≤ t → n 0 t = 0) :
    IsCellGrowthIBVPSolution g μ b α n₀ n := by
  refine ⟨fun x _ ↦ hn.apply_zero x, hbc, fun x t _ ht ↦ ?_⟩
  obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hn.exists_deriv x ht
  exact ⟨dt, dx, hdt, hdx.hasDerivWithinAt, hpde⟩

/-! ### 5. Non-zero positive classical witnesses and sharpness counterexamples -/

/-- Smooth non-negative initial profile `x ↦ x² e⁻ˣ` on `(0, ∞)` extended by zero on `(-∞, 0]`,
strictly positive on `(0, ∞)` and continuously differentiable across `x = 0`. -/
def gammaProfile (x : ℝ) : ℝ :=
  extendZeroNonpos (fun y ↦ y ^ 2 * Real.exp (-y)) x

/-- Derivative of `gammaProfile` on `ℝ`. -/
def gammaProfileDeriv (x : ℝ) : ℝ :=
  extendZeroNonpos (fun y ↦ (2 * y - y ^ 2) * Real.exp (-y)) x

/-- `gammaProfile` vanishes on `(-∞, 0]`. -/
@[simp]
theorem gammaProfile_of_nonpos {x : ℝ} (hx : x ≤ 0) : gammaProfile x = 0 :=
  extendZeroNonpos_of_nonpos _ hx

/-- `gammaProfile` equals `x² e⁻ˣ` on `(0, ∞)`. -/
theorem gammaProfile_of_pos {x : ℝ} (hx : 0 < x) :
    gammaProfile x = x ^ 2 * Real.exp (-x) :=
  extendZeroNonpos_of_pos _ hx

/-- `gammaProfile` is non-negative everywhere on `ℝ`. -/
theorem gammaProfile_nonneg (x : ℝ) : 0 ≤ gammaProfile x := by
  by_cases hx : x ≤ 0
  · simp [hx]
  · rw [gammaProfile_of_pos (not_le.mp hx)]
    exact mul_nonneg (sq_nonneg x) (Real.exp_nonneg _)

/-- `gammaProfile` is strictly positive for all `x > 0`. -/
theorem gammaProfile_pos {x : ℝ} (hx : 0 < x) : 0 < gammaProfile x := by
  rw [gammaProfile_of_pos hx]
  exact mul_pos (sq_pos_of_pos hx) (Real.exp_pos _)

private lemma hasDerivAt_sq_mul_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.exp (-y)) ((2 * x - x ^ 2) * Real.exp (-x)) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    have hmul := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ sq y) |> fun h ↦ ?_
    convert h using 1
    ring
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x :=
      ((hasDerivAt_id' x).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simpa only [mul_neg_one] using hneg.exp
  have hprod := hsq.mul hexp
  refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |> fun h ↦ ?_
  convert h using 1
  ring

/-- `gammaProfile` is everywhere differentiable on `ℝ` with derivative `gammaProfileDeriv`. -/
theorem hasDerivAt_gammaProfile (x : ℝ) :
    HasDerivAt gammaProfile (gammaProfileDeriv x) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hev : gammaProfile =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      exact gammaProfile_of_nonpos hy.le
    have hderiv0 : gammaProfileDeriv x = 0 := extendZeroNonpos_of_nonpos _ hx_neg.le
    rw [hderiv0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt gammaProfile 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun y hy ↦ gammaProfile_of_nonpos hy) (gammaProfile_of_nonpos le_rfl)
    have hright_raw : HasDerivWithinAt (fun y : ℝ ↦ y ^ 2 * Real.exp (-y)) 0 (Set.Ici 0) 0 := by
      simpa using (hasDerivAt_sq_mul_exp_neg 0).hasDerivWithinAt
    have hright : HasDerivWithinAt gammaProfile 0 (Set.Ici 0) 0 :=
      hright_raw.congr
        (fun y hy ↦ extendZeroNonpos_of_nonneg_of_zero (by simp) hy)
        (extendZeroNonpos_of_nonneg_of_zero (by simp) le_rfl)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    have hderiv0 : gammaProfileDeriv 0 = 0 := extendZeroNonpos_of_nonpos _ le_rfl
    rwa [hderiv0]
  · have hev : gammaProfile =ᶠ[nhds x] fun y : ℝ ↦ y ^ 2 * Real.exp (-y) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      exact gammaProfile_of_pos hy
    have hderiv_pos : gammaProfileDeriv x = (2 * x - x ^ 2) * Real.exp (-x) :=
      extendZeroNonpos_of_pos _ hx_pos
    rw [hderiv_pos]
    exact (hasDerivAt_sq_mul_exp_neg x).congr_of_eventuallyEq hev

/-- Travelling-wave classical test family `u(x, t) = e^{b t} gammaProfile(x - g t)`. -/
def gammaWave (g b : ℝ) (x t : ℝ) : ℝ :=
  Real.exp (b * t) * gammaProfile (x - g * t)

private lemma hasDerivAt_gammaWave_time (g b x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gammaWave g b x s)
      (Real.exp (b * t) * (b * gammaProfile (x - g * t) - g * gammaProfileDeriv (x - g * t)))
      t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ g * s) g t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul g
  have hshift : HasDerivAt (fun s : ℝ ↦ x - g * s) (-g) t := hlin.const_sub x
  have hprof : HasDerivAt (fun s : ℝ ↦ gammaProfile (x - g * s))
      (gammaProfileDeriv (x - g * t) * (-g)) t :=
    ((hasDerivAt_gammaProfile (x - g * t)).comp t hshift).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hprod : HasDerivAt (fun s : ℝ ↦ gammaWave g b x s)
      (Real.exp (b * t) * b * gammaProfile (x - g * t) +
        Real.exp (b * t) * (gammaProfileDeriv (x - g * t) * (-g))) t :=
    ((hasDerivAt_exp_linear b t).mul hprof).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  convert hprod using 1
  ring

private lemma hasDerivAt_gammaWave_space (g b x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ gammaWave g b y t)
      (Real.exp (b * t) * gammaProfileDeriv (x - g * t)) x := by
  have hshift : HasDerivAt (fun y : ℝ ↦ y - g * t) 1 x := (hasDerivAt_id' x).sub_const (g * t)
  have hcomp := (hasDerivAt_gammaProfile (x - g * t)).comp x hshift
  rw [mul_one] at hcomp
  have hprof : HasDerivAt (fun y : ℝ ↦ gammaProfile (y - g * t))
      (gammaProfileDeriv (x - g * t)) x :=
    hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact (hprof.const_mul (Real.exp (b * t))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Non-vacuity witness (`α = 1`, arbitrary `g, b, μ ∈ ℝ` with `g ≥ 0`): `gammaWave g b` and its
gauge transform `gaugeTransform b μ (gammaWave g b)` jointly inhabit `IsTransformedIBVPSolution`,
`IsWholeLineCauchySolution`, `IsCellGrowthIBVPSolution`, and `IsWholeLineCellGrowthSolution` with a
strictly positive initial profile on `(0, ∞)`. -/
theorem gammaWave_joint_solution_one {g μ b : ℝ} (hg : 0 ≤ g) :
    (0 < gammaProfile 1) ∧
    IsWholeLineCauchySolution g b 1 gammaProfile (gammaWave g b) ∧
    IsTransformedIBVPSolution g b 1 gammaProfile (gammaWave g b) ∧
    IsCellGrowthIBVPSolution g μ b 1 gammaProfile (gaugeTransform b μ (gammaWave g b)) ∧
    IsWholeLineCellGrowthSolution g μ b 1 gammaProfile (gaugeTransform b μ (gammaWave g b)) := by
  have hwhole : IsWholeLineCauchySolution g b 1 gammaProfile (gammaWave g b) := by
    refine ⟨fun x ↦ by simp [gammaWave], fun x t _ ↦ ?_⟩
    refine ⟨_, _, (hasDerivAt_gammaWave_time g b x t).hasDerivWithinAt,
      hasDerivAt_gammaWave_space g b x t, ?_⟩
    simp only [gammaWave, one_mul]
    ring
  have hbc : ∀ t : ℝ, 0 ≤ t → gammaWave g b 0 t = 0 := by
    intro t ht
    have hle : 0 - g * t ≤ 0 := by linarith [mul_nonneg hg ht]
    rw [gammaWave, gammaProfile_of_nonpos hle, mul_zero]
  have htrans := isTransformedIBVPSolution_of_isWholeLineCauchySolution hwhole hbc
  exact ⟨gammaProfile_pos zero_lt_one, hwhole, htrans,
    (isCellGrowthIBVPSolution_gaugeTransform_iff g μ b 1 gammaProfile (gammaWave g b)).mpr htrans,
    (isWholeLineCellGrowthSolution_gaugeTransform_iff g μ b 1 gammaProfile
      (gammaWave g b)).mpr hwhole⟩

/-- Non-vacuity witness for arbitrary division factor `α ∈ ℝ` (in particular `α > 1`) in the pure
growth--death regime `b = 0`, `g ≥ 0`. -/
theorem gammaWave_joint_solution_zero_div {g μ α : ℝ} (hg : 0 ≤ g) :
    (0 < gammaProfile 1) ∧
    IsWholeLineCauchySolution g 0 α gammaProfile (gammaWave g 0) ∧
    IsTransformedIBVPSolution g 0 α gammaProfile (gammaWave g 0) ∧
    IsCellGrowthIBVPSolution g μ 0 α gammaProfile (gaugeTransform 0 μ (gammaWave g 0)) := by
  have hwhole : IsWholeLineCauchySolution g 0 α gammaProfile (gammaWave g 0) := by
    refine ⟨fun x ↦ by simp [gammaWave], fun x t _ ↦ ?_⟩
    refine ⟨_, _, (hasDerivAt_gammaWave_time g 0 x t).hasDerivWithinAt,
      hasDerivAt_gammaWave_space g 0 x t, ?_⟩
    simp only [gammaWave]
    ring
  have hbc : ∀ t : ℝ, 0 ≤ t → gammaWave g 0 0 t = 0 := by
    intro t ht
    have hle : 0 - g * t ≤ 0 := by linarith [mul_nonneg hg ht]
    rw [gammaWave, gammaProfile_of_nonpos hle, mul_zero]
  have htrans := isTransformedIBVPSolution_of_isWholeLineCauchySolution hwhole hbc
  exact ⟨gammaProfile_pos zero_lt_one, hwhole, htrans,
    (isCellGrowthIBVPSolution_gaugeTransform_iff g μ 0 α gammaProfile (gammaWave g 0)).mpr htrans⟩

/-- Sharpness of `g ≠ 0` in `isWholeLineCauchySolution_extendSolZeroNonpos`: at `g = 0, b = 0,
α = 2`, the stationary profile `u(x, t) = x` solves `IsTransformedIBVPSolution 0 0 2 id u`, yet its
zero extension `max(x, 0)` has a slope jump at `x = 0` and fails `IsWholeLineCauchySolution`. -/
theorem not_isWholeLineCauchySolution_extendSolZeroNonpos_zero_growth :
    IsTransformedIBVPSolution 0 0 2 id (fun x _ ↦ x) ∧
    ¬ IsWholeLineCauchySolution 0 0 2 (extendZeroNonpos id)
      (extendSolZeroNonpos (fun x _ ↦ x)) := by
  refine ⟨⟨fun x _ ↦ rfl, fun _ _ ↦ rfl, fun x t _ _ ↦ ?_⟩, fun hwhole ↦ ?_⟩
  · refine ⟨0, 1, hasDerivWithinAt_const t (Set.Ici 0) x,
      (hasDerivAt_id' x).hasDerivWithinAt, by ring⟩
  · obtain ⟨_, dx, _, hdx, _⟩ := hwhole.exists_deriv 0 le_rfl
    have hleft_zero : HasDerivWithinAt (fun y ↦ extendSolZeroNonpos (fun x _ : ℝ ↦ x) y 0)
        0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun y hy ↦ extendSolZeroNonpos_of_nonpos _ 0 hy)
        (extendSolZeroNonpos_of_nonpos _ 0 le_rfl)
    have hright_one : HasDerivWithinAt (fun y ↦ extendSolZeroNonpos (fun x _ : ℝ ↦ x) y 0)
        1 (Set.Ici 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy ↦ extendSolZeroNonpos_of_nonneg_of_zero rfl hy)
        (extendSolZeroNonpos_of_nonneg_of_zero rfl le_rfl)
    have hdx0 : dx = 0 :=
      (uniqueDiffOn_Iic 0 0 self_mem_Iic).eq_deriv (Set.Iic 0) hdx.hasDerivWithinAt hleft_zero
    have hdx1 : dx = 1 :=
      (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv (Set.Ici 0) hdx.hasDerivWithinAt hright_one
    linarith

/-- Sharpness of `0 ≤ α` in `isWholeLineCauchySolution_extendSolZeroNonpos`: at `g = 1, b = 1,
α = -1 < 0`, `gammaWave 1 0` solves `IsTransformedIBVPSolution 1 1 (-1) gammaProfile` on `x ≥ 0`
(where `α x ≤ 0`), yet its zero extension fails `IsWholeLineCauchySolution` at `x = -1 < 0` because
`(-1) * (-1) = 1 > 0` samples the positive interior profile. -/
theorem not_isWholeLineCauchySolution_extendSolZeroNonpos_neg_alpha :
    IsTransformedIBVPSolution 1 1 (-1) gammaProfile (gammaWave 1 0) ∧
    ¬ IsWholeLineCauchySolution 1 1 (-1) (extendZeroNonpos gammaProfile)
      (extendSolZeroNonpos (gammaWave 1 0)) := by
  refine ⟨⟨fun x _ ↦ by simp [gammaWave], fun t ht ↦ ?_, fun x t hx ht ↦ ?_⟩, fun hwhole ↦ ?_⟩
  · have hle : 0 - 1 * t ≤ 0 := by linarith
    rw [gammaWave, gammaProfile_of_nonpos hle, mul_zero]
  · refine ⟨_, _, (hasDerivAt_gammaWave_time 1 0 x t).hasDerivWithinAt,
      (hasDerivAt_gammaWave_space 1 0 x t).hasDerivWithinAt, ?_⟩
    have hle : (-1) * x - 1 * t ≤ 0 := by linarith
    rw [gammaWave, gammaProfile_of_nonpos hle]
    ring
  · obtain ⟨dt, dx, hdt, hdx, hpde⟩ := hwhole.exists_deriv (-1) le_rfl
    have hdt0 : HasDerivWithinAt (fun s ↦ extendSolZeroNonpos (gammaWave 1 0) (-1) s)
        0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr
        (fun s _ ↦ extendSolZeroNonpos_of_nonpos _ s (by norm_num))
        (extendSolZeroNonpos_of_nonpos _ 0 (by norm_num))
    have hdx0 : HasDerivAt (fun y ↦ extendSolZeroNonpos (gammaWave 1 0) y 0) 0 (-1) := by
      have hev : (fun y ↦ extendSolZeroNonpos (gammaWave 1 0) y 0) =ᶠ[nhds (-1)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with y hy
        exact extendSolZeroNonpos_of_nonpos _ 0 hy.le
      exact (hasDerivAt_const (-1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    have hdt_eq : dt = 0 := (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv (Set.Ici 0) hdt hdt0
    have hdx_eq : dx = 0 := hdx.unique hdx0
    have hpos : 0 < extendSolZeroNonpos (gammaWave 1 0) ((-1) * (-1)) 0 := by
      have hone : (-1 : ℝ) * (-1) = 1 := by norm_num
      rw [hone, extendSolZeroNonpos_of_pos _ 0 zero_lt_one]
      simpa [gammaWave] using gammaProfile_pos zero_lt_one
    rw [hdt_eq, hdx_eq] at hpde
    linarith

end Papers.arxiv_2307_03255

end
