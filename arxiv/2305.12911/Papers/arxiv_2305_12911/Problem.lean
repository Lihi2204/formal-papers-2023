module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Problem Formulation for Bounded-Interval Reaction--Diffusion Equations

Formalization under standard Lean axioms of the initial-boundary value problem for the
one-dimensional linear constant-coefficient reaction--diffusion equation on a bounded interval
$[l_1, l_2]$ and its Laplace-domain ordinary differential equation counterpart.

## Main declarations

* `Papers.arxiv_2305_12911.ReactionDiffusionParams`: parameter structure carrying the
  diffusivity `a`, reaction coefficient `b`, spatial endpoints `l₁ < l₂`, and Robin boundary
  weights `(α₁, β₁)` and `(α₂, β₂)`.
* `Papers.arxiv_2305_12911.IsAdmissibleParams`,
  `Papers.arxiv_2305_12911.isAdmissibleParams_iff`,
  `Papers.arxiv_2305_12911.IsAdmissibleParams.b_add_pos`: admissibility conditions `0 < a`,
  `0 ≤ b`, `l₁ < l₂`, and nondegeneracy `αᵢ² + βᵢ² ≠ 0`.
* `Papers.arxiv_2305_12911.ReactionDiffusionParams.dirichlet`,
  `Papers.arxiv_2305_12911.ReactionDiffusionParams.neumann`,
  `Papers.arxiv_2305_12911.ReactionDiffusionParams.mixed`: canonical boundary-condition
  parameter constructors, `@[simp]` projections, and admissibility theorems
  (`isAdmissibleParams_dirichlet`, `isAdmissibleParams_neumann`, `isAdmissibleParams_mixed`).
* `Papers.arxiv_2305_12911.IsReactionDiffusionPDE`,
  `Papers.arxiv_2305_12911.HasInitialCondition`,
  `Papers.arxiv_2305_12911.HasLeftRobinBC`,
  `Papers.arxiv_2305_12911.HasRightRobinBC`,
  `Papers.arxiv_2305_12911.IsReactionDiffusionBVP`: time-domain PDE, initial condition,
  one-sided boundary conditions, and combined IBVP predicate with `_def` and boundary
  specialization lemmas.
* `Papers.arxiv_2305_12911.IsLaplaceReactionDiffusionODE`,
  `Papers.arxiv_2305_12911.IsLaplaceReactionDiffusionBVP`: Laplace-transformed spatial ODE
  and BVP predicates with `_def` and boundary specialization lemmas.
* `Papers.arxiv_2305_12911.exists_isReactionDiffusionBVP_dirichlet_witness`: explicit
  Fourier-mode non-vacuity witness for both the time-domain and Laplace-domain Dirichlet problems.

## Source correspondence

* Compiled `template.tex`, Section 2 (`\label{sec:2}`, eqs. 1--4)
  and Section 4 (eqs. 23--26), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

/-! ### Section 1: Problem Parameters and Admissibility -/

/-- Parameters for the one-dimensional linear constant-coefficient reaction--diffusion
initial-boundary value problem on `[l₁, l₂]` with Robin boundary conditions. -/
@[ext]
structure ReactionDiffusionParams where
  /-- Diffusivity coefficient `a > 0`. -/
  a : ℝ
  /-- Linear reaction coefficient `b ≥ 0`. -/
  b : ℝ
  /-- Left spatial endpoint `l₁`. -/
  l₁ : ℝ
  /-- Right spatial endpoint `l₂`. -/
  l₂ : ℝ
  /-- Left boundary value coefficient `α₁`. -/
  α₁ : ℝ
  /-- Left boundary spatial-derivative coefficient `β₁`. -/
  β₁ : ℝ
  /-- Right boundary value coefficient `α₂`. -/
  α₂ : ℝ
  /-- Right boundary spatial-derivative coefficient `β₂`. -/
  β₂ : ℝ
  deriving DecidableEq

/-- Standing admissibility conditions on `ReactionDiffusionParams`: positive diffusivity `0 < a`,
nonnegative reaction coefficient `0 ≤ b`, nondegenerate bounded interval `l₁ < l₂`, and
nondegenerate Robin weights `α₁² + β₁² ≠ 0` and `α₂² + β₂² ≠ 0`. -/
class IsAdmissibleParams (P : ReactionDiffusionParams) : Prop where
  /-- Positivity of the diffusivity parameter `a`. -/
  a_pos : 0 < P.a
  /-- Nonnegativity of the reaction coefficient `b`. -/
  b_nonneg : 0 ≤ P.b
  /-- Nondegeneracy of the bounded spatial interval `[l₁, l₂]`. -/
  l₁_lt_l₂ : P.l₁ < P.l₂
  /-- Nondegeneracy of the left boundary condition weights `(α₁, β₁)`. -/
  left_nondeg : P.α₁ ^ 2 + P.β₁ ^ 2 ≠ 0
  /-- Nondegeneracy of the right boundary condition weights `(α₂, β₂)`. -/
  right_nondeg : P.α₂ ^ 2 + P.β₂ ^ 2 ≠ 0

/-- Equivalence characterizing `IsAdmissibleParams P` as a conjunction of its five field
conditions. -/
theorem isAdmissibleParams_iff (P : ReactionDiffusionParams) :
    IsAdmissibleParams P ↔
      0 < P.a ∧ 0 ≤ P.b ∧ P.l₁ < P.l₂ ∧
        P.α₁ ^ 2 + P.β₁ ^ 2 ≠ 0 ∧ P.α₂ ^ 2 + P.β₂ ^ 2 ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.a_pos, h.b_nonneg, h.l₁_lt_l₂, h.left_nondeg, h.right_nondeg⟩, ?_⟩
  rintro ⟨ha, hb, hl, hL, hR⟩
  exact ⟨ha, hb, hl, hL, hR⟩

/-- For admissible parameters `P` and a positive Laplace variable `p > 0`, `P.b + p` is
strictly positive. -/
theorem IsAdmissibleParams.b_add_pos {P : ReactionDiffusionParams}
    (hP : IsAdmissibleParams P) {p : ℝ} (hp : 0 < p) : 0 < P.b + p :=
  add_pos_of_nonneg_of_pos hP.b_nonneg hp

/-- For admissible parameters `P`, the diffusivity `P.a` is nonzero. -/
theorem IsAdmissibleParams.a_ne_zero {P : ReactionDiffusionParams}
    (hP : IsAdmissibleParams P) : P.a ≠ 0 :=
  hP.a_pos.ne'

/-- For admissible parameters `P`, the interval length `P.l₂ - P.l₁` is strictly positive. -/
theorem IsAdmissibleParams.l₂_sub_l₁_pos {P : ReactionDiffusionParams}
    (hP : IsAdmissibleParams P) : 0 < P.l₂ - P.l₁ :=
  sub_pos.mpr hP.l₁_lt_l₂

/-! ### Section 2: Canonical Boundary-Condition Constructors -/

namespace ReactionDiffusionParams

/-- Canonical parameters for homogeneous/inhomogeneous Dirichlet boundary conditions
(`α₁ = α₂ = 1`, `β₁ = β₂ = 0`). -/
def dirichlet (a b l₁ l₂ : ℝ) : ReactionDiffusionParams :=
  ⟨a, b, l₁, l₂, 1, 0, 1, 0⟩

/-- Canonical parameters for homogeneous/inhomogeneous Neumann boundary conditions
(`α₁ = α₂ = 0`, `β₁ = β₂ = 1`). -/
def neumann (a b l₁ l₂ : ℝ) : ReactionDiffusionParams :=
  ⟨a, b, l₁, l₂, 0, 1, 0, 1⟩

/-- Canonical parameters for mixed (Robin) boundary conditions
(`α₁ = α₂ = 1`, arbitrary `β₁, β₂`). -/
def mixed (a b l₁ l₂ β₁ β₂ : ℝ) : ReactionDiffusionParams :=
  ⟨a, b, l₁, l₂, 1, β₁, 1, β₂⟩

@[simp]
theorem dirichlet_a (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).a = a := rfl

@[simp]
theorem dirichlet_b (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).b = b := rfl

@[simp]
theorem dirichlet_l₁ (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).l₁ = l₁ := rfl

@[simp]
theorem dirichlet_l₂ (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).l₂ = l₂ := rfl

@[simp]
theorem dirichlet_α₁ (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).α₁ = 1 := rfl

@[simp]
theorem dirichlet_β₁ (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).β₁ = 0 := rfl

@[simp]
theorem dirichlet_α₂ (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).α₂ = 1 := rfl

@[simp]
theorem dirichlet_β₂ (a b l₁ l₂ : ℝ) : (dirichlet a b l₁ l₂).β₂ = 0 := rfl

@[simp]
theorem neumann_a (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).a = a := rfl

@[simp]
theorem neumann_b (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).b = b := rfl

@[simp]
theorem neumann_l₁ (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).l₁ = l₁ := rfl

@[simp]
theorem neumann_l₂ (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).l₂ = l₂ := rfl

@[simp]
theorem neumann_α₁ (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).α₁ = 0 := rfl

@[simp]
theorem neumann_β₁ (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).β₁ = 1 := rfl

@[simp]
theorem neumann_α₂ (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).α₂ = 0 := rfl

@[simp]
theorem neumann_β₂ (a b l₁ l₂ : ℝ) : (neumann a b l₁ l₂).β₂ = 1 := rfl

@[simp]
theorem mixed_a (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).a = a := rfl

@[simp]
theorem mixed_b (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).b = b := rfl

@[simp]
theorem mixed_l₁ (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).l₁ = l₁ := rfl

@[simp]
theorem mixed_l₂ (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).l₂ = l₂ := rfl

@[simp]
theorem mixed_α₁ (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).α₁ = 1 := rfl

@[simp]
theorem mixed_β₁ (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).β₁ = β₁ := rfl

@[simp]
theorem mixed_α₂ (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).α₂ = 1 := rfl

@[simp]
theorem mixed_β₂ (a b l₁ l₂ β₁ β₂ : ℝ) : (mixed a b l₁ l₂ β₁ β₂).β₂ = β₂ := rfl

end ReactionDiffusionParams

/-- Dirichlet parameters `ReactionDiffusionParams.dirichlet a b l₁ l₂` are admissible
whenever `0 < a`, `0 ≤ b`, and `l₁ < l₂`. -/
theorem isAdmissibleParams_dirichlet {a b l₁ l₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hl : l₁ < l₂) : IsAdmissibleParams (ReactionDiffusionParams.dirichlet a b l₁ l₂) :=
  ⟨ha, hb, hl, by norm_num, by norm_num⟩

/-- Neumann parameters `ReactionDiffusionParams.neumann a b l₁ l₂` are admissible
whenever `0 < a`, `0 ≤ b`, and `l₁ < l₂`. -/
theorem isAdmissibleParams_neumann {a b l₁ l₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hl : l₁ < l₂) : IsAdmissibleParams (ReactionDiffusionParams.neumann a b l₁ l₂) :=
  ⟨ha, hb, hl, by norm_num, by norm_num⟩

/-- Mixed boundary parameters `ReactionDiffusionParams.mixed a b l₁ l₂ β₁ β₂` are
admissible whenever `0 < a`, `0 ≤ b`, and `l₁ < l₂`. -/
theorem isAdmissibleParams_mixed {a b l₁ l₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hl : l₁ < l₂) (β₁ β₂ : ℝ) :
    IsAdmissibleParams (ReactionDiffusionParams.mixed a b l₁ l₂ β₁ β₂) :=
  ⟨ha, hb, hl, by simp; nlinarith, by simp; nlinarith⟩

/-! ### Section 3: Time-Domain Initial-Boundary Value Problem Predicates -/

/-- Pointwise interior PDE predicate for the nonhomogeneous reaction--diffusion equation
`\partial_t u - a^2 \partial_x^2 u + b u = f(x, t)` on `(l₁, l₂) × (0, T)`. -/
def IsReactionDiffusionPDE (a b : ℝ) (f : ℝ → ℝ → ℝ) (l₁ l₂ T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo l₁ l₂, ∀ t ∈ Set.Ioo 0 T,
    deriv (fun τ ↦ u x τ) t -
      a ^ 2 * deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x +
      b * u x t = f x t

/-- Initial condition `u(x, 0) = φ(x)` for all `x ∈ [l₁, l₂]`. -/
def HasInitialCondition (l₁ l₂ : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc l₁ l₂, u x 0 = φ x

/-- Left Robin boundary condition `α₁ u(l₁, t) + β₁ ∂_x⁺ u(l₁, t) = g₁(t)` for all
`t ∈ [0, T]`, using the right-hand spatial derivative within `[l₁, ∞)`. -/
def HasLeftRobinBC (l₁ α₁ β₁ : ℝ) (g₁ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    α₁ * u l₁ t + β₁ * derivWithin (fun ξ ↦ u ξ t) (Set.Ici l₁) l₁ = g₁ t

/-- Right Robin boundary condition `α₂ u(l₂, t) + β₂ ∂_x⁻ u(l₂, t) = g₂(t)` for all
`t ∈ [0, T]`, using the left-hand spatial derivative within `(-∞, l₂]`. -/
def HasRightRobinBC (l₂ α₂ β₂ : ℝ) (g₂ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    α₂ * u l₂ t + β₂ * derivWithin (fun ξ ↦ u ξ t) (Set.Iic l₂) l₂ = g₂ t

/-- Full time-domain initial-boundary value problem for `u` on `[l₁, l₂] × [0, T]` with
parameters `P`, source term `f`, initial data `φ`, and boundary data `g₁, g₂`. -/
def IsReactionDiffusionBVP (P : ReactionDiffusionParams) (f : ℝ → ℝ → ℝ)
    (φ g₁ g₂ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsReactionDiffusionPDE P.a P.b f P.l₁ P.l₂ T u ∧
    HasInitialCondition P.l₁ P.l₂ φ u ∧
    HasLeftRobinBC P.l₁ P.α₁ P.β₁ g₁ T u ∧
    HasRightRobinBC P.l₂ P.α₂ P.β₂ g₂ T u

/-- Unfolding lemma for `IsReactionDiffusionPDE`. -/
theorem isReactionDiffusionPDE_def (a b : ℝ) (f : ℝ → ℝ → ℝ) (l₁ l₂ T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsReactionDiffusionPDE a b f l₁ l₂ T u ↔
      ∀ x ∈ Set.Ioo l₁ l₂, ∀ t ∈ Set.Ioo 0 T,
        deriv (fun τ ↦ u x τ) t -
          a ^ 2 * deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ t) ξ) x +
          b * u x t = f x t :=
  Iff.rfl

/-- Unfolding lemma for `HasInitialCondition`. -/
theorem hasInitialCondition_def (l₁ l₂ : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    HasInitialCondition l₁ l₂ φ u ↔ ∀ x ∈ Set.Icc l₁ l₂, u x 0 = φ x :=
  Iff.rfl

/-- Unfolding lemma for `HasLeftRobinBC`. -/
theorem hasLeftRobinBC_def (l₁ α₁ β₁ : ℝ) (g₁ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasLeftRobinBC l₁ α₁ β₁ g₁ T u ↔
      ∀ t ∈ Set.Icc 0 T,
        α₁ * u l₁ t + β₁ * derivWithin (fun ξ ↦ u ξ t) (Set.Ici l₁) l₁ = g₁ t :=
  Iff.rfl

/-- Unfolding lemma for `HasRightRobinBC`. -/
theorem hasRightRobinBC_def (l₂ α₂ β₂ : ℝ) (g₂ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasRightRobinBC l₂ α₂ β₂ g₂ T u ↔
      ∀ t ∈ Set.Icc 0 T,
        α₂ * u l₂ t + β₂ * derivWithin (fun ξ ↦ u ξ t) (Set.Iic l₂) l₂ = g₂ t :=
  Iff.rfl

/-- Unfolding lemma for `IsReactionDiffusionBVP`. -/
theorem isReactionDiffusionBVP_def (P : ReactionDiffusionParams) (f : ℝ → ℝ → ℝ)
    (φ g₁ g₂ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsReactionDiffusionBVP P f φ g₁ g₂ T u ↔
      IsReactionDiffusionPDE P.a P.b f P.l₁ P.l₂ T u ∧
        HasInitialCondition P.l₁ P.l₂ φ u ∧
        HasLeftRobinBC P.l₁ P.α₁ P.β₁ g₁ T u ∧
        HasRightRobinBC P.l₂ P.α₂ P.β₂ g₂ T u :=
  Iff.rfl

theorem hasLeftRobinBC_dirichlet_iff (l₁ : ℝ) (g₁ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasLeftRobinBC l₁ 1 0 g₁ T u ↔ ∀ t ∈ Set.Icc 0 T, u l₁ t = g₁ t := by
  simp [hasLeftRobinBC_def]

@[simp]
theorem hasLeftRobinBC_neumann_iff (l₁ : ℝ) (g₁ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasLeftRobinBC l₁ 0 1 g₁ T u ↔
      ∀ t ∈ Set.Icc 0 T, derivWithin (fun ξ ↦ u ξ t) (Set.Ici l₁) l₁ = g₁ t := by
  simp [hasLeftRobinBC_def]

@[simp]
theorem hasLeftRobinBC_mixed_iff (l₁ β₁ : ℝ) (g₁ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasLeftRobinBC l₁ 1 β₁ g₁ T u ↔
      ∀ t ∈ Set.Icc 0 T,
        u l₁ t + β₁ * derivWithin (fun ξ ↦ u ξ t) (Set.Ici l₁) l₁ = g₁ t := by
  simp [hasLeftRobinBC_def]

theorem hasRightRobinBC_dirichlet_iff (l₂ : ℝ) (g₂ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasRightRobinBC l₂ 1 0 g₂ T u ↔ ∀ t ∈ Set.Icc 0 T, u l₂ t = g₂ t := by
  simp [hasRightRobinBC_def]

@[simp]
theorem hasRightRobinBC_neumann_iff (l₂ : ℝ) (g₂ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasRightRobinBC l₂ 0 1 g₂ T u ↔
      ∀ t ∈ Set.Icc 0 T, derivWithin (fun ξ ↦ u ξ t) (Set.Iic l₂) l₂ = g₂ t := by
  simp [hasRightRobinBC_def]

@[simp]
theorem hasRightRobinBC_mixed_iff (l₂ β₂ : ℝ) (g₂ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasRightRobinBC l₂ 1 β₂ g₂ T u ↔
      ∀ t ∈ Set.Icc 0 T,
        u l₂ t + β₂ * derivWithin (fun ξ ↦ u ξ t) (Set.Iic l₂) l₂ = g₂ t := by
  simp [hasRightRobinBC_def]

@[simp]
theorem isReactionDiffusionBVP_dirichlet_iff (a b l₁ l₂ : ℝ) (f : ℝ → ℝ → ℝ)
    (φ g₁ g₂ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsReactionDiffusionBVP (ReactionDiffusionParams.dirichlet a b l₁ l₂)
      f φ g₁ g₂ T u ↔
      IsReactionDiffusionPDE a b f l₁ l₂ T u ∧
        HasInitialCondition l₁ l₂ φ u ∧
        (∀ t ∈ Set.Icc 0 T, u l₁ t = g₁ t) ∧
        (∀ t ∈ Set.Icc 0 T, u l₂ t = g₂ t) := by
  simp [isReactionDiffusionBVP_def]

@[simp]
theorem isReactionDiffusionBVP_neumann_iff (a b l₁ l₂ : ℝ) (f : ℝ → ℝ → ℝ)
    (φ g₁ g₂ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsReactionDiffusionBVP (ReactionDiffusionParams.neumann a b l₁ l₂)
      f φ g₁ g₂ T u ↔
      IsReactionDiffusionPDE a b f l₁ l₂ T u ∧
        HasInitialCondition l₁ l₂ φ u ∧
        (∀ t ∈ Set.Icc 0 T, derivWithin (fun ξ ↦ u ξ t) (Set.Ici l₁) l₁ = g₁ t) ∧
        (∀ t ∈ Set.Icc 0 T, derivWithin (fun ξ ↦ u ξ t) (Set.Iic l₂) l₂ = g₂ t) := by
  simp [isReactionDiffusionBVP_def]

@[simp]
theorem isReactionDiffusionBVP_mixed_iff (a b l₁ l₂ β₁ β₂ : ℝ) (f : ℝ → ℝ → ℝ)
    (φ g₁ g₂ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsReactionDiffusionBVP (ReactionDiffusionParams.mixed a b l₁ l₂ β₁ β₂)
      f φ g₁ g₂ T u ↔
      IsReactionDiffusionPDE a b f l₁ l₂ T u ∧
        HasInitialCondition l₁ l₂ φ u ∧
        (∀ t ∈ Set.Icc 0 T,
          u l₁ t + β₁ * derivWithin (fun ξ ↦ u ξ t) (Set.Ici l₁) l₁ = g₁ t) ∧
        (∀ t ∈ Set.Icc 0 T,
          u l₂ t + β₂ * derivWithin (fun ξ ↦ u ξ t) (Set.Iic l₂) l₂ = g₂ t) := by
  simp [isReactionDiffusionBVP_def]

/-! ### Section 4: Laplace-Domain Boundary Value Problem Predicates -/

/-- Laplace-transformed reaction--diffusion ODE
`-a^2 U''(x) + (b + p) U(x) = F(x) + φ(x)` on the open interval `(l₁, l₂)`. -/
def IsLaplaceReactionDiffusionODE (a b p : ℝ) (F φ : ℝ → ℝ) (l₁ l₂ : ℝ)
    (U : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo l₁ l₂,
    -a ^ 2 * deriv (fun ξ ↦ deriv U ξ) x + (b + p) * U x = F x + φ x

/-- Laplace-transformed boundary value problem for `U : ℝ → ℝ` at Laplace parameter `p`,
combining the interior ODE on `(P.l₁, P.l₂)` with Robin boundary conditions at `P.l₁` and
`P.l₂`. -/
def IsLaplaceReactionDiffusionBVP (P : ReactionDiffusionParams) (p : ℝ)
    (F φ : ℝ → ℝ) (G₁ G₂ : ℝ) (U : ℝ → ℝ) : Prop :=
  IsLaplaceReactionDiffusionODE P.a P.b p F φ P.l₁ P.l₂ U ∧
    P.α₁ * U P.l₁ + P.β₁ * derivWithin U (Set.Ici P.l₁) P.l₁ = G₁ ∧
    P.α₂ * U P.l₂ + P.β₂ * derivWithin U (Set.Iic P.l₂) P.l₂ = G₂

/-- Unfolding lemma for `IsLaplaceReactionDiffusionODE`. -/
theorem isLaplaceReactionDiffusionODE_def (a b p : ℝ) (F φ : ℝ → ℝ) (l₁ l₂ : ℝ)
    (U : ℝ → ℝ) :
    IsLaplaceReactionDiffusionODE a b p F φ l₁ l₂ U ↔
      ∀ x ∈ Set.Ioo l₁ l₂,
        -a ^ 2 * deriv (fun ξ ↦ deriv U ξ) x + (b + p) * U x = F x + φ x :=
  Iff.rfl

/-- Unfolding lemma for `IsLaplaceReactionDiffusionBVP`. -/
theorem isLaplaceReactionDiffusionBVP_def (P : ReactionDiffusionParams) (p : ℝ)
    (F φ : ℝ → ℝ) (G₁ G₂ : ℝ) (U : ℝ → ℝ) :
    IsLaplaceReactionDiffusionBVP P p F φ G₁ G₂ U ↔
      IsLaplaceReactionDiffusionODE P.a P.b p F φ P.l₁ P.l₂ U ∧
        P.α₁ * U P.l₁ + P.β₁ * derivWithin U (Set.Ici P.l₁) P.l₁ = G₁ ∧
        P.α₂ * U P.l₂ + P.β₂ * derivWithin U (Set.Iic P.l₂) P.l₂ = G₂ :=
  Iff.rfl

@[simp]
theorem isLaplaceReactionDiffusionBVP_dirichlet_iff (a b l₁ l₂ p : ℝ)
    (F φ : ℝ → ℝ) (G₁ G₂ : ℝ) (U : ℝ → ℝ) :
    IsLaplaceReactionDiffusionBVP (ReactionDiffusionParams.dirichlet a b l₁ l₂)
      p F φ G₁ G₂ U ↔
      IsLaplaceReactionDiffusionODE a b p F φ l₁ l₂ U ∧
        U l₁ = G₁ ∧ U l₂ = G₂ := by
  simp [isLaplaceReactionDiffusionBVP_def]

@[simp]
theorem isLaplaceReactionDiffusionBVP_neumann_iff (a b l₁ l₂ p : ℝ)
    (F φ : ℝ → ℝ) (G₁ G₂ : ℝ) (U : ℝ → ℝ) :
    IsLaplaceReactionDiffusionBVP (ReactionDiffusionParams.neumann a b l₁ l₂)
      p F φ G₁ G₂ U ↔
      IsLaplaceReactionDiffusionODE a b p F φ l₁ l₂ U ∧
        derivWithin U (Set.Ici l₁) l₁ = G₁ ∧
        derivWithin U (Set.Iic l₂) l₂ = G₂ := by
  simp [isLaplaceReactionDiffusionBVP_def]

@[simp]
theorem isLaplaceReactionDiffusionBVP_mixed_iff (a b l₁ l₂ β₁ β₂ p : ℝ)
    (F φ : ℝ → ℝ) (G₁ G₂ : ℝ) (U : ℝ → ℝ) :
    IsLaplaceReactionDiffusionBVP
      (ReactionDiffusionParams.mixed a b l₁ l₂ β₁ β₂) p F φ G₁ G₂ U ↔
      IsLaplaceReactionDiffusionODE a b p F φ l₁ l₂ U ∧
        U l₁ + β₁ * derivWithin U (Set.Ici l₁) l₁ = G₁ ∧
        U l₂ + β₂ * derivWithin U (Set.Iic l₂) l₂ = G₂ := by
  simp [isLaplaceReactionDiffusionBVP_def]

/-! ### Section 5: Non-Vacuity Witness -/

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  simpa only [mul_comm (Real.exp _)] using hlin.exp

private lemma deriv_sin_pi_mul (x : ℝ) :
    deriv (fun ξ : ℝ ↦ Real.sin (Real.pi * ξ)) x =
      Real.pi * Real.cos (Real.pi * x) := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ Real.pi * ξ) Real.pi x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
  simpa only [mul_comm (Real.cos _)] using hlin.sin.deriv

private lemma second_deriv_sin_pi_mul (x : ℝ) :
    deriv (fun ξ : ℝ ↦ deriv (fun ζ : ℝ ↦ Real.sin (Real.pi * ζ)) ξ) x =
      -(Real.pi ^ 2) * Real.sin (Real.pi * x) := by
  have h1 : (fun ξ : ℝ ↦ deriv (fun ζ : ℝ ↦ Real.sin (Real.pi * ζ)) ξ) =
      fun ξ : ℝ ↦ Real.pi * Real.cos (Real.pi * ξ) := by
    ext ξ
    exact deriv_sin_pi_mul ξ
  rw [h1]
  have hlin : HasDerivAt (fun ξ : ℝ ↦ Real.pi * ξ) Real.pi x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
  have hcos : HasDerivAt (fun ξ : ℝ ↦ Real.cos (Real.pi * ξ))
      (-Real.sin (Real.pi * x) * Real.pi) x :=
    hlin.cos
  rw [(hcos.const_mul Real.pi).deriv]
  ring

/-- Non-vacuity witness for the homogeneous Dirichlet reaction--diffusion IBVP and its
Laplace-transformed BVP on `[0, 1]`: for any `a > 0`, `b ≥ 0`, and `T > 0`, the fundamental
Fourier mode `u(x, t) = exp(-(b + a²π²) t) sin(π x)` solves the time-domain Dirichlet BVP and
is nonzero at `(1 / 2, T / 2) ∈ (0, 1) × (0, T)`, and for every `p > 0`,
`U(x) = sin(π x) / (b + p + a²π²)` solves the corresponding Laplace-domain Dirichlet BVP. -/
theorem exists_isReactionDiffusionBVP_dirichlet_witness
    {a b T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hT : 0 < T) :
    IsAdmissibleParams (ReactionDiffusionParams.dirichlet a b 0 1) ∧
      IsReactionDiffusionBVP (ReactionDiffusionParams.dirichlet a b 0 1)
        (fun _ _ ↦ 0) (fun x ↦ Real.sin (Real.pi * x))
        (fun _ ↦ 0) (fun _ ↦ 0) T
        (fun x t ↦
          Real.exp (-(b + a ^ 2 * Real.pi ^ 2) * t) * Real.sin (Real.pi * x)) ∧
      (∀ p : ℝ, 0 < p →
        IsLaplaceReactionDiffusionBVP (ReactionDiffusionParams.dirichlet a b 0 1)
          p (fun _ ↦ 0) (fun x ↦ Real.sin (Real.pi * x)) 0 0
          (fun x ↦ Real.sin (Real.pi * x) / (b + p + a ^ 2 * Real.pi ^ 2))) ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo 0 T,
        Real.exp (-(b + a ^ 2 * Real.pi ^ 2) * t) * Real.sin (Real.pi * x) ≠ 0) := by
  have hP := isAdmissibleParams_dirichlet ha hb zero_lt_one
  refine ⟨hP, ?_, ?_, ?_⟩
  · simp only [isReactionDiffusionBVP_dirichlet_iff, isReactionDiffusionPDE_def,
      hasInitialCondition_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _ t _
      set c : ℝ := -(b + a ^ 2 * Real.pi ^ 2)
      have ht : deriv (fun τ : ℝ ↦ Real.exp (c * τ) * Real.sin (Real.pi * x)) t =
          (c * Real.exp (c * t)) * Real.sin (Real.pi * x) :=
        ((hasDerivAt_exp_const_mul c t).mul_const (Real.sin (Real.pi * x))).deriv
      have hx : deriv (fun ξ : ℝ ↦
          deriv (fun ζ : ℝ ↦ Real.exp (c * t) * Real.sin (Real.pi * ζ)) ξ) x =
          Real.exp (c * t) * (-(Real.pi ^ 2) * Real.sin (Real.pi * x)) := by
        have hinner : (fun ξ : ℝ ↦
            deriv (fun ζ : ℝ ↦ Real.exp (c * t) * Real.sin (Real.pi * ζ)) ξ) =
            fun ξ : ℝ ↦ Real.exp (c * t) *
              deriv (fun ζ : ℝ ↦ Real.sin (Real.pi * ζ)) ξ := by
          ext ξ
          exact deriv_const_mul (Real.exp (c * t))
            ((Real.differentiable_sin.comp
              (differentiable_id.const_mul Real.pi)).differentiableAt)
        rw [hinner, deriv_const_mul (Real.exp (c * t)), second_deriv_sin_pi_mul x]
        rw [show (deriv fun ζ : ℝ ↦ Real.sin (Real.pi * ζ)) =
            fun ζ : ℝ ↦ Real.pi * Real.cos (Real.pi * ζ) from
          funext deriv_sin_pi_mul]
        exact ((Real.differentiable_cos.comp
          (differentiable_id.const_mul Real.pi)).const_mul Real.pi).differentiableAt
      rw [ht, hx]
      simp only [c]
      ring
    · intro x _
      simp
    · intro t _
      simp
    · intro t _
      simp
  · intro p hp
    simp only [isLaplaceReactionDiffusionBVP_dirichlet_iff,
      isLaplaceReactionDiffusionODE_def]
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      set d : ℝ := b + p + a ^ 2 * Real.pi ^ 2
      have hbp : 0 < b + p := hP.b_add_pos hp
      have hd_pos : 0 < d := by positivity
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hx2 : deriv (fun ξ : ℝ ↦
          deriv (fun ζ : ℝ ↦ Real.sin (Real.pi * ζ) / d) ξ) x =
          (-(Real.pi ^ 2) * Real.sin (Real.pi * x)) / d := by
        have hinner : (fun ξ : ℝ ↦
            deriv (fun ζ : ℝ ↦ Real.sin (Real.pi * ζ) / d) ξ) =
            fun ξ : ℝ ↦ deriv (fun ζ : ℝ ↦ Real.sin (Real.pi * ζ)) ξ / d := by
          ext ξ
          exact deriv_div_const d
        rw [hinner, deriv_div_const, second_deriv_sin_pi_mul x]
      rw [hx2, zero_add]
      field_simp [hd_ne]
      ring
    · simp
    · simp
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, T / 2, ⟨half_pos hT, half_lt_self hT⟩, ?_⟩
    have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
      rw [mul_one_div, Real.sin_pi_div_two]
    rw [hsin, mul_one]
    exact Real.exp_ne_zero _

end Papers.arxiv_2305_12911
