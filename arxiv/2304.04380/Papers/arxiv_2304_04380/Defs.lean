module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Core Definitions for Nonsmooth Stochastic SQP with Upper-$C^2$ Objectives

Shared definitions and basic `@[simp]` / unfolding API for the formalization of
Jingyi Wang, Ignacio Aravena, and Cosmin G. Petra, *"A sequential quadratic programming method for
nonsmooth stochastic optimization with upper-$\mathcal{C}^2$ objective"* (`arXiv:2304.04380v1`):

* Lower and upper regular subdifferentials (`lowerRegularSubdiff`, `upperRegularSubdiff`).
* $\ell_1$ norm `l1Norm` and exact $\ell_1$ merit function `meritFun` (backed by the canonical
  `Optimization.l1Merit` carrier).
* Local quadratic model `quadModel` and predicted decrease `predDecrease`.
* Smooth equality constraints with Lipschitz continuous gradients (`HasLipschitzGradOn`).
* KKT optimality and subproblem KKT conditions (`IsConvexKKTPoint`, `IsConvexSubproblemKKT`,
  `IsEqConsKKTPoint`, `IsEqConsSubproblemKKT`), and constraint qualifications
  (`HasConstrainedLICQ`, `HasSubproblemLICQ`).
* Backtracking line-search condition `LineSearchCond`, dyadic step-size threshold `piThreshold`,
  and adaptive decrease constant `cPhiAdaptive`.
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset Set
open scoped ENNReal NNReal InnerProductSpace Topology Gradient Pointwise

/-! ### 1. Regular Subdifferentials -/

section Subdifferentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower regular (Fréchet) subdifferential `\hat{\partial} r(x)` of `r : E → ℝ` at `x : E`,
identified with vectors in `E` via the inner product (eq. 2.1, `eqn:subgradient-def`). -/
def lowerRegularSubdiff (r : E → ℝ) (x : E) : Set E :=
  {g : E | innerSL ℝ g ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (r z : EReal)) x}

/-- Definitional unfolding of `lowerRegularSubdiff`. -/
theorem lowerRegularSubdiff_def (r : E → ℝ) (x : E) :
    lowerRegularSubdiff r x =
      {g : E | innerSL ℝ g ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (r z : EReal)) x} := by rfl

/-- Membership characterization for `lowerRegularSubdiff`. -/
@[simp, grind =]
theorem mem_lowerRegularSubdiff_iff {r : E → ℝ} {x g : E} :
    g ∈ lowerRegularSubdiff r x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, r x + ⟪g, y - x⟫_ℝ - ε * ‖y - x‖ ≤ r y := by
  simp only [lowerRegularSubdiff, Set.mem_ofPred_eq, VariationalAnalysis.mem_frechetSubdiff_coe_iff,
    innerSL_apply_apply]

/-- Upper regular subdifferential `\hat{\partial}^+ r(x) = -\hat{\partial}(-r)(x)` of `r : E → ℝ`
at `x : E` (eq. 2.3, `def:upp-subgradient`). -/
def upperRegularSubdiff (r : E → ℝ) (x : E) : Set E :=
  -lowerRegularSubdiff (-r) x

/-- Definitional unfolding of `upperRegularSubdiff`. -/
theorem upperRegularSubdiff_def (r : E → ℝ) (x : E) :
    upperRegularSubdiff r x = -lowerRegularSubdiff (-r) x := by rfl

/-- Membership characterization for `upperRegularSubdiff`. -/
@[simp, grind =]
theorem mem_upperRegularSubdiff_iff {r : E → ℝ} {x g : E} :
    g ∈ upperRegularSubdiff r x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, r y ≤ r x + ⟪g, y - x⟫_ℝ + ε * ‖y - x‖ := by
  rw [upperRegularSubdiff_def, Set.mem_neg, mem_lowerRegularSubdiff_iff]
  simp only [Pi.neg_apply, inner_neg_left]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩ <;>
  · filter_upwards [h ε hε] with y hy
    linarith

end Subdifferentials

/-! ### 2. Norms, Merit Function, and Quadratic Models -/

section NormsAndMerit

/-- The $\ell_1$ norm `∑ j, |v j|` on `Fin m → ℝ`. -/
def l1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ j : Fin m, |v j|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {m : ℕ} (v : Fin m → ℝ) : l1Norm v = ∑ j : Fin m, |v j| := by rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Norm v = 0` if and only if every coordinate vanishes. -/
theorem l1Norm_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} : l1Norm v = 0 ↔ ∀ j, v j = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (v j))]
  simp only [Finset.mem_univ, true_implies, abs_eq_zero]

/-- Exact `\ell_1` merit function `\varphi(x, \theta) = r(x) + \theta ‖c(x)‖_1` (eq. 4.4,
`eqn:opt-ms-simp-bundle-merit`), defined via the canonical `Optimization.l1Merit` carrier. -/
def meritFun {X : Type*} {m : ℕ} (r : X → ℝ) (c : X → Fin m → ℝ) (x : X) (θ : ℝ) : ℝ :=
  Optimization.l1Merit r (fun j y ↦ c y j) (Fin.elim0 : Fin 0 → X → ℝ) θ x

/-- Definitional bridge to `Optimization.l1Merit`. -/
theorem meritFun_eq_l1Merit {X : Type*} {m : ℕ} (r : X → ℝ) (c : X → Fin m → ℝ)
    (x : X) (θ : ℝ) :
    meritFun r c x θ =
      Optimization.l1Merit r (fun j y ↦ c y j) (Fin.elim0 : Fin 0 → X → ℝ) θ x := by rfl

/-- Explicit formula `meritFun r c x θ = r x + θ * l1Norm (c x)`. -/
theorem meritFun_def {X : Type*} {m : ℕ} (r : X → ℝ) (c : X → Fin m → ℝ) (x : X) (θ : ℝ) :
    meritFun r c x θ = r x + θ * l1Norm (c x) := by
  simp [meritFun, Optimization.l1Merit_apply, Optimization.l1Violation_apply, l1Norm_def]

/-- Merit function difference when the penalty parameter changes from `θ₁` to `θ₂`. -/
theorem meritFun_sub_meritFun_param {X : Type*} {m : ℕ} (r : X → ℝ) (c : X → Fin m → ℝ)
    (x : X) (θ₁ θ₂ : ℝ) :
    meritFun r c x θ₂ - meritFun r c x θ₁ = (θ₂ - θ₁) * l1Norm (c x) := by
  rw [meritFun_def, meritFun_def]
  ring

end NormsAndMerit

section ModelsAndConstraints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic local objective model `\Phi_k(d) = r_0 + ⟪g, d⟫ + (α / 2) ‖d‖^2` (eq. 3.4). -/
noncomputable def quadModel (rVal : ℝ) (g : E) (α : ℝ) (d : E) : ℝ :=
  rVal + ⟪g, d⟫_ℝ + (α / 2) * ‖d‖ ^ 2

/-- Definitional unfolding of `quadModel`. -/
theorem quadModel_def (rVal : ℝ) (g : E) (α : ℝ) (d : E) :
    quadModel rVal g α d = rVal + ⟪g, d⟫_ℝ + (α / 2) * ‖d‖ ^ 2 := by rfl

/-- Evaluation of `quadModel` at `0`. -/
@[simp, grind =]
theorem quadModel_zero (rVal : ℝ) (g : E) (α : ℝ) : quadModel rVal g α 0 = rVal := by
  simp [quadModel]

/-- Predicted reduction `\delta_k = \Phi_k(0) - \Phi_k(d) = -⟪g, d⟫ - (α / 2) ‖d‖^2` (eq. 3.7). -/
noncomputable def predDecrease (g : E) (α : ℝ) (d : E) : ℝ :=
  -⟪g, d⟫_ℝ - (α / 2) * ‖d‖ ^ 2

/-- Definitional unfolding of `predDecrease`. -/
theorem predDecrease_def (g : E) (α : ℝ) (d : E) :
    predDecrease g α d = -⟪g, d⟫_ℝ - (α / 2) * ‖d‖ ^ 2 := by rfl

/-- Model drop identity `quadModel rVal g α 0 - quadModel rVal g α d = predDecrease g α d`. -/
theorem quadModel_zero_sub (rVal : ℝ) (g : E) (α : ℝ) (d : E) :
    quadModel rVal g α 0 - quadModel rVal g α d = predDecrease g α d := by
  rw [quadModel_zero, quadModel_def, predDecrease_def]
  ring

/-- A KKT (Clarke stationary) point of the convex-set constrained problem `\min_{x ∈ C} r(x)`. -/
def IsConvexKKTPoint (r : E → ℝ) (C : Set E) (x : E) : Prop :=
  x ∈ C ∧ ∃ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
    ∃ v ∈ VariationalAnalysis.convexNormalCone C x, g + v = 0

/-- Definitional unfolding of `IsConvexKKTPoint`. -/
theorem isConvexKKTPoint_def (r : E → ℝ) (C : Set E) (x : E) :
    IsConvexKKTPoint r C x ↔
      x ∈ C ∧ ∃ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
        ∃ v ∈ VariationalAnalysis.convexNormalCone C x, g + v = 0 := Iff.rfl

/-- Logical characterization of `IsConvexKKTPoint`. -/
@[simp, grind =]
theorem isConvexKKTPoint_iff {r : E → ℝ} {C : Set E} {x : E} :
    IsConvexKKTPoint r C x ↔
      x ∈ C ∧ ∃ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
        ∃ v ∈ VariationalAnalysis.convexNormalCone C x, g + v = 0 := Iff.rfl

/-- First-order KKT optimality conditions for the convex-set subproblem (eqs. 3.8–3.9). -/
def IsConvexSubproblemKKT (C : Set E) (x g : E) (α : ℝ) (d v : E) : Prop :=
  x + d ∈ C ∧ v ∈ VariationalAnalysis.convexNormalCone C (x + d) ∧ g + α • d + v = 0

/-- Definitional unfolding of `IsConvexSubproblemKKT`. -/
theorem isConvexSubproblemKKT_def (C : Set E) (x g : E) (α : ℝ) (d v : E) :
    IsConvexSubproblemKKT C x g α d v ↔
      x + d ∈ C ∧ v ∈ VariationalAnalysis.convexNormalCone C (x + d) ∧ g + α • d + v = 0 := Iff.rfl

/-- Logical characterization of `IsConvexSubproblemKKT`. -/
@[simp, grind =]
theorem isConvexSubproblemKKT_iff {C : Set E} {x g : E} {α : ℝ} {d v : E} :
    IsConvexSubproblemKKT C x g α d v ↔
      x + d ∈ C ∧ v ∈ VariationalAnalysis.convexNormalCone C (x + d) ∧ g + α • d + v = 0 := Iff.rfl

/-- Line search condition (eq. 4.7, `eqn:line-search-cond-alt`):
`θ ‖c(x)‖₁ - ζ |lamᵀ c(x)| ≥ θ ‖c(x + ζ d)‖₁ - (1/2) ηβ α ζ ‖d‖²`. -/
def LineSearchCond {m : ℕ} (c : E → Fin m → ℝ) (x d : E) (lam : Fin m → ℝ)
    (θ α ηβ ζ : ℝ) : Prop :=
  θ * l1Norm (c x) - ζ * |∑ j : Fin m, lam j * c x j| ≥
    θ * l1Norm (c (x + ζ • d)) - (1 / 2) * ηβ * α * ζ * ‖d‖ ^ 2

/-- Definitional unfolding of `LineSearchCond`. -/
theorem lineSearchCond_def {m : ℕ} (c : E → Fin m → ℝ) (x d : E) (lam : Fin m → ℝ)
    (θ α ηβ ζ : ℝ) :
    LineSearchCond c x d lam θ α ηβ ζ ↔
      θ * l1Norm (c x) - ζ * |∑ j : Fin m, lam j * c x j| ≥
        θ * l1Norm (c (x + ζ • d)) - (1 / 2) * ηβ * α * ζ * ‖d‖ ^ 2 := Iff.rfl

/-- Logical characterization of `LineSearchCond`. -/
@[simp, grind =]
theorem lineSearchCond_iff {m : ℕ} {c : E → Fin m → ℝ} {x d : E} {lam : Fin m → ℝ}
    {θ α ηβ ζ : ℝ} :
    LineSearchCond c x d lam θ α ηβ ζ ↔
      θ * l1Norm (c x) - ζ * |∑ j : Fin m, lam j * c x j| ≥
        θ * l1Norm (c (x + ζ • d)) - (1 / 2) * ηβ * α * ζ * ‖d‖ ^ 2 := Iff.rfl

/-- Dyadic backtracking lower-bound threshold `\bar{\pi}_k` (eq. 4.8, `eqn:line-search-pik`). -/
noncomputable def piThreshold (ηβ α H θ : ℝ) (m : ℕ) : ℝ :=
  if H * θ * (m : ℝ) ≤ 0 then 1
  else min 1 ((1 / 2 : ℝ) ^ (⌈Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))⌉))

/-- Definitional unfolding of `piThreshold`. -/
theorem piThreshold_def (ηβ α H θ : ℝ) (m : ℕ) :
    piThreshold ηβ α H θ m =
      if H * θ * (m : ℝ) ≤ 0 then 1
      else min 1 ((1 / 2 : ℝ) ^ (⌈Real.logb (1 / 2) (ηβ * α / (H * θ * (m : ℝ)))⌉)) := by rfl

/-- Adaptive sampling decrease constant `c_φ` (eq. 5.2,
`eqn:sto-eqcons-exp-decrease-adaptive-1`). -/
noncomputable def cPhiAdaptive (ηβ πl πu η α cμ : ℝ) : ℝ :=
  ((1 - ηβ) * πl - η * (πu + 1)) * (α / 2) -
    ((1 - ηβ) * πl + cμ) * Real.sqrt (η * α) -
    (1 / (2 * α)) * (πu + 1) * η

/-- Definitional unfolding of `cPhiAdaptive`. -/
theorem cPhiAdaptive_def (ηβ πl πu η α cμ : ℝ) :
    cPhiAdaptive ηβ πl πu η α cμ =
      ((1 - ηβ) * πl - η * (πu + 1)) * (α / 2) -
        ((1 - ηβ) * πl + cμ) * Real.sqrt (η * α) -
        (1 / (2 * α)) * (πu + 1) * η := by rfl

variable [CompleteSpace E]

/-- Coordinatewise `H`-Lipschitz continuous differentiability of `c : E → Fin m → ℝ` on `C`
(Assumption 4.1, `assp:Lsmoothc`). -/
def HasLipschitzGradOn {m : ℕ} (H : ℝ) (C : Set E) (c : E → Fin m → ℝ) : Prop :=
  0 ≤ H ∧ ∀ j : Fin m,
    (∀ x ∈ C, DifferentiableAt ℝ (fun y ↦ c y j) x) ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖∇ (fun z ↦ c z j) x - ∇ (fun z ↦ c z j) y‖ ≤ H * ‖x - y‖

/-- Definitional unfolding of `HasLipschitzGradOn`. -/
theorem hasLipschitzGradOn_def {m : ℕ} (H : ℝ) (C : Set E) (c : E → Fin m → ℝ) :
    HasLipschitzGradOn H C c ↔
      0 ≤ H ∧ ∀ j : Fin m,
        (∀ x ∈ C, DifferentiableAt ℝ (fun y ↦ c y j) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖∇ (fun z ↦ c z j) x - ∇ (fun z ↦ c z j) y‖ ≤ H * ‖x - y‖ := Iff.rfl

/-- Logical characterization of `HasLipschitzGradOn`. -/
@[simp, grind =]
theorem hasLipschitzGradOn_iff {m : ℕ} {H : ℝ} {C : Set E} {c : E → Fin m → ℝ} :
    HasLipschitzGradOn H C c ↔
      0 ≤ H ∧ ∀ j : Fin m,
        (∀ x ∈ C, DifferentiableAt ℝ (fun y ↦ c y j) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖∇ (fun z ↦ c z j) x - ∇ (fun z ↦ c z j) y‖ ≤ H * ‖x - y‖ := Iff.rfl

/-- A KKT (Clarke stationary) point of `\min_{x ∈ C, c(x) = 0} r(x)` (eq. 2.8,
`eqn:opt-sto-KKT`). -/
def IsEqConsKKTPoint {m : ℕ} (r : E → ℝ) (c : E → Fin m → ℝ) (C : Set E) (x : E) : Prop :=
  x ∈ C ∧ (∀ j : Fin m, c x j = 0) ∧
    ∃ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
    ∃ lam : Fin m → ℝ,
    ∃ v ∈ VariationalAnalysis.convexNormalCone C x,
      g + (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0

/-- Definitional unfolding of `IsEqConsKKTPoint`. -/
theorem isEqConsKKTPoint_def {m : ℕ} (r : E → ℝ) (c : E → Fin m → ℝ) (C : Set E) (x : E) :
    IsEqConsKKTPoint r c C x ↔
      x ∈ C ∧ (∀ j : Fin m, c x j = 0) ∧
        ∃ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
        ∃ lam : Fin m → ℝ,
        ∃ v ∈ VariationalAnalysis.convexNormalCone C x,
          g + (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0 := Iff.rfl

/-- Logical characterization of `IsEqConsKKTPoint`. -/
@[simp, grind =]
theorem isEqConsKKTPoint_iff {m : ℕ} {r : E → ℝ} {c : E → Fin m → ℝ} {C : Set E} {x : E} :
    IsEqConsKKTPoint r c C x ↔
      x ∈ C ∧ (∀ j : Fin m, c x j = 0) ∧
        ∃ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
        ∃ lam : Fin m → ℝ,
        ∃ v ∈ VariationalAnalysis.convexNormalCone C x,
          g + (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0 := Iff.rfl

/-- First-order KKT optimality conditions for the linearized equality-constrained subproblem
(eqs. 4.5–4.6, `eqn:sto-eqcons-KKT`, `eqn:true-eqcons-KKT`). -/
def IsEqConsSubproblemKKT {m : ℕ} (c : E → Fin m → ℝ) (C : Set E) (x g : E) (α : ℝ)
    (d : E) (lam : Fin m → ℝ) (v : E) : Prop :=
  x ∈ C ∧ x + d ∈ C ∧
    (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧
    v ∈ VariationalAnalysis.convexNormalCone C (x + d) ∧
    g + α • d + (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0

/-- Definitional unfolding of `IsEqConsSubproblemKKT`. -/
theorem isEqConsSubproblemKKT_def {m : ℕ} (c : E → Fin m → ℝ) (C : Set E) (x g : E) (α : ℝ)
    (d : E) (lam : Fin m → ℝ) (v : E) :
    IsEqConsSubproblemKKT c C x g α d lam v ↔
      x ∈ C ∧ x + d ∈ C ∧
        (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧
        v ∈ VariationalAnalysis.convexNormalCone C (x + d) ∧
        g + α • d + (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0 := Iff.rfl

/-- Logical characterization of `IsEqConsSubproblemKKT`. -/
@[simp, grind =]
theorem isEqConsSubproblemKKT_iff {m : ℕ} {c : E → Fin m → ℝ} {C : Set E} {x g : E} {α : ℝ}
    {d : E} {lam : Fin m → ℝ} {v : E} :
    IsEqConsSubproblemKKT c C x g α d lam v ↔
      x ∈ C ∧ x + d ∈ C ∧
        (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧
        v ∈ VariationalAnalysis.convexNormalCone C (x + d) ∧
        g + α • d + (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0 := Iff.rfl

/-- Generalized LICQ for `c(x) = 0` and `x ∈ C` at a point `x`. -/
def HasConstrainedLICQ {m : ℕ} (c : E → Fin m → ℝ) (C : Set E) (x : E) : Prop :=
  ∀ (lam : Fin m → ℝ) (v : E), v ∈ VariationalAnalysis.convexNormalCone C x →
    (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0 → lam = 0 ∧ v = 0

/-- Definitional unfolding of `HasConstrainedLICQ`. -/
theorem hasConstrainedLICQ_def {m : ℕ} (c : E → Fin m → ℝ) (C : Set E) (x : E) :
    HasConstrainedLICQ c C x ↔
      ∀ (lam : Fin m → ℝ) (v : E), v ∈ VariationalAnalysis.convexNormalCone C x →
        (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0 → lam = 0 ∧ v = 0 := Iff.rfl

/-- Logical characterization of `HasConstrainedLICQ`. -/
@[simp, grind =]
theorem hasConstrainedLICQ_iff {m : ℕ} {c : E → Fin m → ℝ} {C : Set E} {x : E} :
    HasConstrainedLICQ c C x ↔
      ∀ (lam : Fin m → ℝ) (v : E), v ∈ VariationalAnalysis.convexNormalCone C x →
        (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + v = 0 → lam = 0 ∧ v = 0 := Iff.rfl

/-- Linearized subproblem LICQ at a pair `(x, y)` (base point `x` for `∇ c`, trial point `y` for
`N_C(y)`). -/
def HasSubproblemLICQ {m : ℕ} (c : E → Fin m → ℝ) (C : Set E) (x y : E) : Prop :=
  ∀ (lam : Fin m → ℝ) (v : E), v ∈ VariationalAnalysis.convexNormalCone C y →
    (∑ j : Fin m, lam j • ∇ (fun z ↦ c z j) x) + v = 0 → lam = 0 ∧ v = 0

/-- Definitional unfolding of `HasSubproblemLICQ`. -/
theorem hasSubproblemLICQ_def {m : ℕ} (c : E → Fin m → ℝ) (C : Set E) (x y : E) :
    HasSubproblemLICQ c C x y ↔
      ∀ (lam : Fin m → ℝ) (v : E), v ∈ VariationalAnalysis.convexNormalCone C y →
        (∑ j : Fin m, lam j • ∇ (fun z ↦ c z j) x) + v = 0 → lam = 0 ∧ v = 0 := Iff.rfl

/-- Logical characterization of `HasSubproblemLICQ`. -/
@[simp, grind =]
theorem hasSubproblemLICQ_iff {m : ℕ} {c : E → Fin m → ℝ} {C : Set E} {x y : E} :
    HasSubproblemLICQ c C x y ↔
      ∀ (lam : Fin m → ℝ) (v : E), v ∈ VariationalAnalysis.convexNormalCone C y →
        (∑ j : Fin m, lam j • ∇ (fun z ↦ c z j) x) + v = 0 → lam = 0 ∧ v = 0 := Iff.rfl

/-- On the diagonal `y = x`, `HasSubproblemLICQ` coincides with `HasConstrainedLICQ`. -/
theorem hasSubproblemLICQ_self_iff {m : ℕ} {c : E → Fin m → ℝ} {C : Set E} {x : E} :
    HasSubproblemLICQ c C x x ↔ HasConstrainedLICQ c C x := Iff.rfl

end ModelsAndConstraints

end Papers.arxiv_2304_04380
