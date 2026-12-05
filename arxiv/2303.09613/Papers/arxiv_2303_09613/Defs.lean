module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stepwise global error
   control in Euler's method using the DP853 triple and the Taylor remainder term",
   arXiv:2303.09613 (v1), https://arxiv.org/abs/2303.09613v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.Relaxation.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared Definitions for Taylor–Lagrange Stepwise Global Error Control

Core definitions and `@[simp]` evaluation lemmas shared across the formalization of Prentice
(`arXiv:2303.09613v1`), built directly on `ButcherTableau` and
`NumericalAnalysis.EmbeddedButcherSet` from `PaperLib`.
-/

public section

namespace Papers.arxiv_2303_09613

/-- Scalar autonomous ODE solution predicate `y'(x) = f (y x)` within `s : Set ℝ`. -/
@[expose] def IsAutonomousSolutionOn (f y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, HasDerivWithinAt y (f (y x)) s x

lemma isAutonomousSolutionOn_def (f y : ℝ → ℝ) (s : Set ℝ) :
    IsAutonomousSolutionOn f y s = ∀ x ∈ s, HasDerivWithinAt y (f (y x)) s x := rfl

@[simp] lemma isAutonomousSolutionOn_iff (f y : ℝ → ℝ) (s : Set ℝ) :
    IsAutonomousSolutionOn f y s ↔ ∀ x ∈ s, HasDerivWithinAt y (f (y x)) s x := Iff.rfl

/-- First-order Taylor–Lagrange remainder term `f μ * (x - x₀)`. -/
@[expose] def lagrangeRemainderTerm (f : ℝ → ℝ) (x₀ μ x : ℝ) : ℝ := f μ * (x - x₀)

lemma lagrangeRemainderTerm_def (f : ℝ → ℝ) (x₀ μ x : ℝ) :
    lagrangeRemainderTerm f x₀ μ x = f μ * (x - x₀) := rfl

@[simp, grind =] lemma lagrangeRemainderTerm_apply (f : ℝ → ℝ) (x₀ μ x : ℝ) :
    lagrangeRemainderTerm f x₀ μ x = f μ * (x - x₀) := rfl

/-- First-order Taylor–Lagrange approximation `y₀ + f μ * (x - x₀)`. -/
@[expose] def taylorLagrangeApprox (f : ℝ → ℝ) (x₀ y₀ μ x : ℝ) : ℝ := y₀ + f μ * (x - x₀)

lemma taylorLagrangeApprox_def (f : ℝ → ℝ) (x₀ y₀ μ x : ℝ) :
    taylorLagrangeApprox f x₀ y₀ μ x = y₀ + f μ * (x - x₀) := rfl

@[simp, grind =] lemma taylorLagrangeApprox_apply (f : ℝ → ℝ) (x₀ y₀ μ x : ℝ) :
    taylorLagrangeApprox f x₀ y₀ μ x = y₀ + f μ * (x - x₀) := rfl

/-- Auxiliary ODE right-hand side `g(x, μ) = (f (y₀ + f μ * (x - x₀)) - f μ) / (f'(μ)(x - x₀))`. -/
@[expose] noncomputable def auxRhs (f : ℝ → ℝ) (x₀ y₀ x μ : ℝ) : ℝ :=
  (f (y₀ + f μ * (x - x₀)) - f μ) / (deriv f μ * (x - x₀))

lemma auxRhs_def (f : ℝ → ℝ) (x₀ y₀ x μ : ℝ) :
    auxRhs f x₀ y₀ x μ = (f (y₀ + f μ * (x - x₀)) - f μ) / (deriv f μ * (x - x₀)) := rfl

@[simp, grind =] lemma auxRhs_apply (f : ℝ → ℝ) (x₀ y₀ x μ : ℝ) :
    auxRhs f x₀ y₀ x μ = (f (y₀ + f μ * (x - x₀)) - f μ) / (deriv f μ * (x - x₀)) := rfl

/-- Linearized approximation to `auxRhs f x₀ y₀ x μ` used in stiffness estimation. -/
@[expose] noncomputable def auxRhsLinearApprox (f : ℝ → ℝ) (x₀ y₀ x μ : ℝ) : ℝ :=
  (deriv f y₀ / deriv f μ) * (f μ + (y₀ - μ) / (x - x₀))

lemma auxRhsLinearApprox_def (f : ℝ → ℝ) (x₀ y₀ x μ : ℝ) :
    auxRhsLinearApprox f x₀ y₀ x μ =
      (deriv f y₀ / deriv f μ) * (f μ + (y₀ - μ) / (x - x₀)) := rfl

@[simp, grind =] lemma auxRhsLinearApprox_apply (f : ℝ → ℝ) (x₀ y₀ x μ : ℝ) :
    auxRhsLinearApprox f x₀ y₀ x μ =
      (deriv f y₀ / deriv f μ) * (f μ + (y₀ - μ) / (x - x₀)) := rfl

/-- Total derivative operator `D_g φ x μ = ∂_x φ(x, μ) + g(x, μ) * ∂_μ φ(x, μ)`. -/
@[expose] noncomputable def totalDerivOp (g φ : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  deriv (fun t ↦ φ t μ) x + g x μ * deriv (fun m ↦ φ x m) μ

lemma totalDerivOp_def (g φ : ℝ → ℝ → ℝ) (x μ : ℝ) :
    totalDerivOp g φ x μ = deriv (fun t ↦ φ t μ) x + g x μ * deriv (fun m ↦ φ x m) μ := rfl

@[simp, grind =] lemma totalDerivOp_apply (g φ : ℝ → ℝ → ℝ) (x μ : ℝ) :
    totalDerivOp g φ x μ = deriv (fun t ↦ φ t μ) x + g x μ * deriv (fun m ↦ φ x m) μ := rfl

/-- Threefold iterated total derivative `g''' = D_g (D_g (D_g g))`. -/
@[expose] noncomputable def totalDerivThree (g : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  totalDerivOp g (totalDerivOp g (totalDerivOp g g))

lemma totalDerivThree_def (g : ℝ → ℝ → ℝ) :
    totalDerivThree g = totalDerivOp g (totalDerivOp g (totalDerivOp g g)) := rfl

theorem totalDerivThree_apply (g : ℝ → ℝ → ℝ) (x μ : ℝ) :
    totalDerivThree g x μ = totalDerivOp g (totalDerivOp g (totalDerivOp g g)) x μ := rfl

/-- Explicit non-autonomous Runge–Kutta increment `\Phi(h, x, μ)`. -/
@[expose] def rkIncrementNonauto {s : ℕ} (T : ButcherTableau s) (g : ℝ → ℝ → ℝ)
    (h x μ : ℝ) : ℝ :=
  ∑ i : Fin s, T.weights i * g (x + h * T.nodes i) (T.explicitStagesNonauto g x h μ i)

lemma rkIncrementNonauto_def {s : ℕ} (T : ButcherTableau s) (g : ℝ → ℝ → ℝ) :
    rkIncrementNonauto T g = fun h x μ ↦
      ∑ i : Fin s, T.weights i * g (x + h * T.nodes i) (T.explicitStagesNonauto g x h μ i) := rfl

@[simp, grind =] lemma rkIncrementNonauto_apply {s : ℕ} (T : ButcherTableau s)
    (g : ℝ → ℝ → ℝ) (h x μ : ℝ) :
    rkIncrementNonauto T g h x μ =
      ∑ i : Fin s, T.weights i * g (x + h * T.nodes i) (T.explicitStagesNonauto g x h μ i) := rfl

/-- Shared-stage embedded Runge–Kutta triple `(A, b^L, b^H, b^V, c)` instantiated as a 3-output
`NumericalAnalysis.EmbeddedButcherSet s 3` (`0 ↦ L`, `1 ↦ H`, `2 ↦ V`). -/
abbrev EmbeddedRKTriple (s : ℕ) : Type :=
  NumericalAnalysis.EmbeddedButcherSet s 3

namespace EmbeddedRKTriple

section Projections
variable {s : ℕ} (T : EmbeddedRKTriple s)

/-- Lower-order quadrature weights `b^L`. -/
@[expose] def weightsLow : Fin s → ℝ := T.weights 0

/-- Higher-order quadrature weights `b^H`. -/
@[expose] def weightsHigh : Fin s → ℝ := T.weights 1

/-- Very-high-order quadrature weights `b^V`. -/
@[expose] def weightsVeryHigh : Fin s → ℝ := T.weights 2

/-- Lower-order Butcher tableau projection. -/
@[expose] def toLowTableau : ButcherTableau s := T.toButcherTableau 0

/-- Higher-order Butcher tableau projection. -/
@[expose] def toHighTableau : ButcherTableau s := T.toButcherTableau 1

/-- Very-high-order Butcher tableau projection. -/
@[expose] def toVeryHighTableau : ButcherTableau s := T.toButcherTableau 2

@[simp, grind =] lemma toLowTableau_matrix : T.toLowTableau.matrix = T.matrix := rfl
@[simp, grind =] lemma toLowTableau_weights : T.toLowTableau.weights = T.weightsLow := rfl
@[simp, grind =] lemma toLowTableau_nodes : T.toLowTableau.nodes = T.nodes := rfl
@[simp, grind =] lemma toHighTableau_matrix : T.toHighTableau.matrix = T.matrix := rfl
@[simp, grind =] lemma toHighTableau_weights : T.toHighTableau.weights = T.weightsHigh := rfl
@[simp, grind =] lemma toHighTableau_nodes : T.toHighTableau.nodes = T.nodes := rfl
@[simp, grind =] lemma toVeryHighTableau_matrix : T.toVeryHighTableau.matrix = T.matrix := rfl
@[simp, grind =] lemma toVeryHighTableau_weights :
    T.toVeryHighTableau.weights = T.weightsVeryHigh := rfl
@[simp, grind =] lemma toVeryHighTableau_nodes : T.toVeryHighTableau.nodes = T.nodes := rfl

end Projections

/-- Zero-weight sparsity pattern of the 12-stage DP853 embedded triple. -/
@[expose] def IsDP853WeightSparsity (T : EmbeddedRKTriple 12) : Prop :=
  ∀ q : Fin 12,
    (q.1 ∈ ({1, 2, 3, 4} : Finset ℕ) → T.weightsHigh q = 0 ∧ T.weightsVeryHigh q = 0) ∧
      (q.1 ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) → T.weightsLow q = 0)

lemma isDP853WeightSparsity_def (T : EmbeddedRKTriple 12) :
    T.IsDP853WeightSparsity =
      (∀ q : Fin 12,
        (q.1 ∈ ({1, 2, 3, 4} : Finset ℕ) → T.weightsHigh q = 0 ∧ T.weightsVeryHigh q = 0) ∧
          (q.1 ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) → T.weightsLow q = 0)) := rfl

@[simp, grind =] lemma isDP853WeightSparsity_iff {T : EmbeddedRKTriple 12} :
    T.IsDP853WeightSparsity ↔
      ∀ q : Fin 12,
        (q.1 ∈ ({1, 2, 3, 4} : Finset ℕ) → T.weightsHigh q = 0 ∧ T.weightsVeryHigh q = 0) ∧
          (q.1 ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10} : Finset ℕ) → T.weightsLow q = 0) :=
  Iff.rfl

section SharedSteps
variable {s : ℕ}

/-- Shared sequential explicit stages computed from base state `\mu^V` at `(x, h)`. -/
@[expose] def sharedStages (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ) (x h μV : ℝ) : Fin s → ℝ :=
  T.toVeryHighTableau.explicitStagesNonauto g x h μV

lemma sharedStages_def (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ) (x h μV : ℝ) :
    T.sharedStages g x h μV = T.toVeryHighTableau.explicitStagesNonauto g x h μV := rfl

@[grind =] lemma sharedStages_apply (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ) (x h μV : ℝ)
    (i : Fin s) :
    T.sharedStages g x h μV i =
      μV + h * ∑ j : Fin s,
        if j.1 < i.1 then
          T.matrix i j * g (x + h * T.nodes j) (T.sharedStages g x h μV j)
        else 0 := by
  rw [sharedStages, ButcherTableau.explicitStagesNonauto_apply, smul_eq_mul]
  rfl

/-- Shared Runge–Kutta increment combining `T.sharedStages g x h \mu^V` with `weights`. -/
@[expose] def sharedIncrement (T : EmbeddedRKTriple s) (weights : Fin s → ℝ) (g : ℝ → ℝ → ℝ)
    (h x μV : ℝ) : ℝ :=
  ∑ q : Fin s, weights q * g (x + h * T.nodes q) (T.sharedStages g x h μV q)

lemma sharedIncrement_def (T : EmbeddedRKTriple s) (weights : Fin s → ℝ) (g : ℝ → ℝ → ℝ) :
    T.sharedIncrement weights g = fun h x μV ↦
      ∑ q : Fin s, weights q * g (x + h * T.nodes q) (T.sharedStages g x h μV q) := rfl

@[simp, grind =] lemma sharedIncrement_apply (T : EmbeddedRKTriple s) (weights : Fin s → ℝ)
    (g : ℝ → ℝ → ℝ) (h x μV : ℝ) :
    T.sharedIncrement weights g h x μV =
      ∑ q : Fin s, weights q * g (x + h * T.nodes q) (T.sharedStages g x h μV q) := rfl

/-- Standard lower-order embedded step `\mu_{i+1}^L = \mu_i^L + h \sum_q b_q^L g(...)`. -/
@[expose] def standardLowStep (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ) (x h μL μV : ℝ) : ℝ :=
  μL + h * T.sharedIncrement T.weightsLow g h x μV

@[simp, grind =] lemma standardLowStep_apply (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μL μV : ℝ) :
    T.standardLowStep g x h μL μV = μL + h * T.sharedIncrement T.weightsLow g h x μV := rfl

/-- Higher-order embedded step `\mu_{i+1}^H = \mu_i^H + h \sum_q b_q^H g(...)`. -/
@[expose] def highStep (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ) (x h μH μV : ℝ) : ℝ :=
  μH + h * T.sharedIncrement T.weightsHigh g h x μV

@[simp, grind =] lemma highStep_apply (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μH μV : ℝ) :
    T.highStep g x h μH μV = μH + h * T.sharedIncrement T.weightsHigh g h x μV := rfl

/-- Very-high-order embedded step `\mu_{i+1}^V = \mu_i^V + h \sum_q b_q^V g(...)`. -/
@[expose] def veryHighStep (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ) (x h μV : ℝ) : ℝ :=
  μV + h * T.sharedIncrement T.weightsVeryHigh g h x μV

@[simp, grind =] lemma veryHighStep_apply (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μV : ℝ) :
    T.veryHighStep g x h μV = μV + h * T.sharedIncrement T.weightsVeryHigh g h x μV := rfl

/-- Modified lower-order embedded step `\mu_{i+1}^L = \mu_i^H + h \sum_q b_q^L g(...)`. -/
@[expose] def modifiedLowStep (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ) (x h μH μV : ℝ) : ℝ :=
  μH + h * T.sharedIncrement T.weightsLow g h x μV

@[simp, grind =] lemma modifiedLowStep_apply (T : EmbeddedRKTriple s) (g : ℝ → ℝ → ℝ)
    (x h μH μV : ℝ) :
    T.modifiedLowStep g x h μH μV = μH + h * T.sharedIncrement T.weightsLow g h x μV := rfl

end SharedSteps

end EmbeddedRKTriple

/-- Hinge scaling function `\max(1, |u|)` used for hybrid absolute/relative error control. -/
@[expose] def hingeScale (u : ℝ) : ℝ := max 1 |u|

lemma hingeScale_def (u : ℝ) : hingeScale u = max 1 |u| := rfl

@[simp, grind =] lemma hingeScale_apply (u : ℝ) : hingeScale u = max 1 |u| := rfl

/-- Linear error scaling function `1 + |u|`. -/
@[expose] def linearScale (u : ℝ) : ℝ := 1 + |u|

lemma linearScale_def (u : ℝ) : linearScale u = 1 + |u| := rfl

@[simp, grind =] lemma linearScale_apply (u : ℝ) : linearScale u = 1 + |u| := rfl

end Papers.arxiv_2303_09613
