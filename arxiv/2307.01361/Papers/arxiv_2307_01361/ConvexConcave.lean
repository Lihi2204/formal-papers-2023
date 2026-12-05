module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.FourPoint
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Nondecreasing Convex Functions with Concave Derivative

This module formalizes the function classes $\mathcal{S}$, $\mathcal{S}_0$, $\mathcal{S}^k$, and
$\mathcal{S}_0^k$ on $[0, \infty)$ together with the square-root composition
$\tau_{\sqrt{}}(x) = \tau(\sqrt{x})$, their regularity and higher-derivative sign/monotonicity
properties, polynomial and difference bounds, and stability under pointwise limits and conical
combinations from Christof Schötz, *Quadruple Inequalities: Between Cauchy--Schwarz and Triangle*
(`arXiv:2307.01361`).

Functions $\tau : [0, \infty) \to \mathbb{R}$ are represented as total maps `τ : ℝ → ℝ` restricted
to `Set.Ici 0` and `Set.Ioi 0`. The right-extended derivative $\tau' : [0, \infty) \to \mathbb{R}$
is `derivWithin τ (Set.Ici 0)` (which equals `deriv τ x` for all `x > 0` and equals the right
derivative $\partial_+ \tau(0) = \lim_{x \searrow 0} \tau'(x)$ at `0`), and higher right-extended
derivatives are `iteratedDerivWithin j τ (Set.Ici 0)`.

## Main declarations

* Function classes and square-root composition:
  `IsConvexConcaveDeriv`, `convexConcaveDerivSet`,
  `IsZeroConvexConcaveDeriv`, `zeroConvexConcaveDerivSet`,
  `IsSmoothConvexConcaveDeriv`, `smoothConvexConcaveDerivSet`,
  `IsZeroSmoothConvexConcaveDeriv`, `zeroSmoothConvexConcaveDerivSet`,
  `sqrtComp`.
* Regularity and higher-derivative sign/monotonicity properties:
  `IsConvexConcaveDeriv.continuousOn`,
  `IsConvexConcaveDeriv.differentiableWithinAt_zero`,
  `IsConvexConcaveDeriv.differentiableOn`,
  `IsConvexConcaveDeriv.tendsto_deriv_zero`,
  `IsConvexConcaveDeriv.derivWithin_nonneg`,
  `IsConvexConcaveDeriv.monotoneOn_derivWithin`,
  `IsConvexConcaveDeriv.continuousOn_derivWithin`,
  `IsConvexConcaveDeriv.concaveOn_derivWithin`,
  `isConvexConcaveDeriv_iff_differentiableOn_Ici`,
  `IsZeroConvexConcaveDeriv.pos_and_deriv_pos_of_not_eqOn_zero`,
  `IsSmoothConvexConcaveDeriv.iteratedDerivWithin_two_nonneg`,
  `IsSmoothConvexConcaveDeriv.antitoneOn_iteratedDerivWithin_two`,
  `IsSmoothConvexConcaveDeriv.iteratedDerivWithin_three_nonpos`.
* Polynomial and difference bounds:
  `IsSmoothConvexConcaveDeriv.apply_add_bounds`,
  `IsSmoothConvexConcaveDeriv.derivWithin_add_bounds`,
  `IsConvexConcaveDeriv.sub_bounds`,
  `IsConvexConcaveDeriv.apply_add_sub_apply_abs_sub_le`.
* Stability of $\mathcal{S}$ and $\mathcal{S}_0$:
  `isConvexConcaveDeriv_of_tendsto`,
  `isConvexConcaveDeriv_of_tendsto_of_differentiableOn_Ici`,
  `isZeroConvexConcaveDeriv_of_tendsto`,
  `IsConvexConcaveDeriv.const_mul`, `IsConvexConcaveDeriv.add`,
  `IsConvexConcaveDeriv.sub_apply_zero`.

## Source correspondence

* `convexconcave.tex` lines 5–13: `IsConvexConcaveDeriv`, `IsZeroConvexConcaveDeriv`,
  `IsSmoothConvexConcaveDeriv`, `IsZeroSmoothConvexConcaveDeriv`, `sqrtComp`.
* `\label{lmm:ccSimpleProps}` (`convexconcave.tex:21`, `auxiliary.tex:10–66`):
  `IsConvexConcaveDeriv.continuousOn`,
  `IsConvexConcaveDeriv.differentiableWithinAt_zero`,
  `IsConvexConcaveDeriv.tendsto_deriv_zero`,
  `IsConvexConcaveDeriv.derivWithin_nonneg`,
  `IsConvexConcaveDeriv.monotoneOn_derivWithin`,
  `IsConvexConcaveDeriv.continuousOn_derivWithin`,
  `IsConvexConcaveDeriv.concaveOn_derivWithin`,
  `IsSmoothConvexConcaveDeriv.iteratedDerivWithin_two_nonneg`,
  `IsSmoothConvexConcaveDeriv.antitoneOn_iteratedDerivWithin_two`,
  `IsSmoothConvexConcaveDeriv.iteratedDerivWithin_three_nonpos`.
* `\label{lmm:ccpoly}` (`convexconcave.tex:32`, `auxiliary.tex:69–74`):
  `IsSmoothConvexConcaveDeriv.apply_add_bounds`,
  `IsSmoothConvexConcaveDeriv.add_mul_derivWithin_le`,
  `IsSmoothConvexConcaveDeriv.apply_add_le_quadratic`,
  `IsSmoothConvexConcaveDeriv.derivWithin_add_bounds`,
  `IsSmoothConvexConcaveDeriv.derivWithin_le_derivWithin_add`,
  `IsSmoothConvexConcaveDeriv.derivWithin_add_le`.
* `\label{lmm:ccdiff}` (`convexconcave.tex:50`, `auxiliary.tex:77–110`):
  `IsConvexConcaveDeriv.sub_bounds`,
  `IsConvexConcaveDeriv.half_sub_mul_add_derivWithin_le_sub`,
  `IsConvexConcaveDeriv.sub_le_sub_mul_derivWithin_midpoint`,
  `IsConvexConcaveDeriv.apply_add_sub_apply_abs_sub_le`.
* Stability propositions (`convexconcave.tex:110`, `convexconcave.tex:138`):
  `isConvexConcaveDeriv_of_tendsto`,
  `isConvexConcaveDeriv_of_tendsto_of_differentiableOn_Ici`,
  `isZeroConvexConcaveDeriv_of_tendsto`,
  `IsConvexConcaveDeriv.const_mul`, `IsConvexConcaveDeriv.add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology

/-! ### Function classes $\mathcal{S}$, $\mathcal{S}_0$, $\mathcal{S}^k$, $\mathcal{S}_0^k$ -/

/-- A function `τ : ℝ → ℝ` belongs to the class $\mathcal{S}$ if it is nondecreasing and convex on
`[0, ∞)` and differentiable on `(0, ∞)` with concave derivative on `(0, ∞)`. -/
def IsConvexConcaveDeriv (τ : ℝ → ℝ) : Prop :=
  MonotoneOn τ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) τ ∧
    DifferentiableOn ℝ τ (Set.Ioi 0) ∧ ConcaveOn ℝ (Set.Ioi 0) (deriv τ)

theorem isConvexConcaveDeriv_def (τ : ℝ → ℝ) :
    IsConvexConcaveDeriv τ =
      (MonotoneOn τ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) τ ∧
        DifferentiableOn ℝ τ (Set.Ioi 0) ∧ ConcaveOn ℝ (Set.Ioi 0) (deriv τ)) := by
  rfl

@[simp, grind =]
theorem isConvexConcaveDeriv_iff {τ : ℝ → ℝ} :
    IsConvexConcaveDeriv τ ↔
      MonotoneOn τ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) τ ∧
        DifferentiableOn ℝ τ (Set.Ioi 0) ∧ ConcaveOn ℝ (Set.Ioi 0) (deriv τ) :=
  Iff.rfl

/-- The set $\mathcal{S}$ of functions `τ : ℝ → ℝ` satisfying `IsConvexConcaveDeriv τ`. -/
def convexConcaveDerivSet : Set (ℝ → ℝ) := {τ | IsConvexConcaveDeriv τ}

theorem convexConcaveDerivSet_def : convexConcaveDerivSet = {τ | IsConvexConcaveDeriv τ} := by
  rfl

@[simp, grind =]
theorem mem_convexConcaveDerivSet_iff {τ : ℝ → ℝ} :
    τ ∈ convexConcaveDerivSet ↔ IsConvexConcaveDeriv τ :=
  Iff.rfl

/-- A function `τ : ℝ → ℝ` belongs to $\mathcal{S}_0$ if `IsConvexConcaveDeriv τ` holds and
`τ 0 = 0`. -/
def IsZeroConvexConcaveDeriv (τ : ℝ → ℝ) : Prop :=
  IsConvexConcaveDeriv τ ∧ τ 0 = 0

theorem isZeroConvexConcaveDeriv_def (τ : ℝ → ℝ) :
    IsZeroConvexConcaveDeriv τ = (IsConvexConcaveDeriv τ ∧ τ 0 = 0) := by
  rfl

@[simp, grind =]
theorem isZeroConvexConcaveDeriv_iff {τ : ℝ → ℝ} :
    IsZeroConvexConcaveDeriv τ ↔ IsConvexConcaveDeriv τ ∧ τ 0 = 0 :=
  Iff.rfl

/-- The set $\mathcal{S}_0$ of functions `τ : ℝ → ℝ` satisfying `IsZeroConvexConcaveDeriv τ`. -/
def zeroConvexConcaveDerivSet : Set (ℝ → ℝ) := {τ | IsZeroConvexConcaveDeriv τ}

theorem zeroConvexConcaveDerivSet_def :
    zeroConvexConcaveDerivSet = {τ | IsZeroConvexConcaveDeriv τ} := by
  rfl

@[simp, grind =]
theorem mem_zeroConvexConcaveDerivSet_iff {τ : ℝ → ℝ} :
    τ ∈ zeroConvexConcaveDerivSet ↔ IsZeroConvexConcaveDeriv τ :=
  Iff.rfl

/-- A function `τ : ℝ → ℝ` belongs to $\mathcal{S}^k$ (`k : ℕ∞`) if `IsConvexConcaveDeriv τ` holds
and `τ` is `k`-times continuously differentiable on `[0, ∞)`. -/
def IsSmoothConvexConcaveDeriv (k : ℕ∞) (τ : ℝ → ℝ) : Prop :=
  IsConvexConcaveDeriv τ ∧ ContDiffOn ℝ k τ (Set.Ici 0)

theorem isSmoothConvexConcaveDeriv_def (k : ℕ∞) (τ : ℝ → ℝ) :
    IsSmoothConvexConcaveDeriv k τ = (IsConvexConcaveDeriv τ ∧ ContDiffOn ℝ k τ (Set.Ici 0)) := by
  rfl

@[simp, grind =]
theorem isSmoothConvexConcaveDeriv_iff {k : ℕ∞} {τ : ℝ → ℝ} :
    IsSmoothConvexConcaveDeriv k τ ↔ IsConvexConcaveDeriv τ ∧ ContDiffOn ℝ k τ (Set.Ici 0) :=
  Iff.rfl

/-- The set $\mathcal{S}^k$ of functions `τ : ℝ → ℝ` satisfying
`IsSmoothConvexConcaveDeriv k τ`. -/
def smoothConvexConcaveDerivSet (k : ℕ∞) : Set (ℝ → ℝ) := {τ | IsSmoothConvexConcaveDeriv k τ}

theorem smoothConvexConcaveDerivSet_def (k : ℕ∞) :
    smoothConvexConcaveDerivSet k = {τ | IsSmoothConvexConcaveDeriv k τ} := by
  rfl

@[simp, grind =]
theorem mem_smoothConvexConcaveDerivSet_iff {k : ℕ∞} {τ : ℝ → ℝ} :
    τ ∈ smoothConvexConcaveDerivSet k ↔ IsSmoothConvexConcaveDeriv k τ :=
  Iff.rfl

/-- A function `τ : ℝ → ℝ` belongs to $\mathcal{S}_0^k$ (`k : ℕ∞`) if `IsZeroConvexConcaveDeriv τ`
holds and `τ` is `k`-times continuously differentiable on `[0, ∞)`. -/
def IsZeroSmoothConvexConcaveDeriv (k : ℕ∞) (τ : ℝ → ℝ) : Prop :=
  IsZeroConvexConcaveDeriv τ ∧ ContDiffOn ℝ k τ (Set.Ici 0)

theorem isZeroSmoothConvexConcaveDeriv_def (k : ℕ∞) (τ : ℝ → ℝ) :
    IsZeroSmoothConvexConcaveDeriv k τ =
      (IsZeroConvexConcaveDeriv τ ∧ ContDiffOn ℝ k τ (Set.Ici 0)) := by
  rfl

@[simp, grind =]
theorem isZeroSmoothConvexConcaveDeriv_iff {k : ℕ∞} {τ : ℝ → ℝ} :
    IsZeroSmoothConvexConcaveDeriv k τ ↔
      IsZeroConvexConcaveDeriv τ ∧ ContDiffOn ℝ k τ (Set.Ici 0) :=
  Iff.rfl

/-- The set $\mathcal{S}_0^k$ of functions `τ : ℝ → ℝ` satisfying
`IsZeroSmoothConvexConcaveDeriv k τ`. -/
def zeroSmoothConvexConcaveDerivSet (k : ℕ∞) : Set (ℝ → ℝ) :=
  {τ | IsZeroSmoothConvexConcaveDeriv k τ}

theorem zeroSmoothConvexConcaveDerivSet_def (k : ℕ∞) :
    zeroSmoothConvexConcaveDerivSet k = {τ | IsZeroSmoothConvexConcaveDeriv k τ} := by
  rfl

@[simp, grind =]
theorem mem_zeroSmoothConvexConcaveDerivSet_iff {k : ℕ∞} {τ : ℝ → ℝ} :
    τ ∈ zeroSmoothConvexConcaveDerivSet k ↔ IsZeroSmoothConvexConcaveDeriv k τ :=
  Iff.rfl

/-- Square-root composition $\tau_{\sqrt{}}(x) = \tau(\sqrt{x})$. -/
noncomputable def sqrtComp (τ : ℝ → ℝ) (x : ℝ) : ℝ := τ √x

theorem sqrtComp_def (τ : ℝ → ℝ) : sqrtComp τ = fun x ↦ τ √x := by rfl

@[simp, grind =]
theorem sqrtComp_apply (τ : ℝ → ℝ) (x : ℝ) : sqrtComp τ x = τ √x := by rfl

/-- Evaluating `sqrtComp τ` at `0` recovers `τ 0`. -/
theorem sqrtComp_zero (τ : ℝ → ℝ) : sqrtComp τ 0 = τ 0 := by simp

/-- Evaluating `sqrtComp τ` at `x ^ 2` gives `τ |x|`. -/
theorem sqrtComp_sq (τ : ℝ → ℝ) (x : ℝ) : sqrtComp τ (x ^ 2) = τ |x| := by
  rw [sqrtComp_apply, Real.sqrt_sq_eq_abs]

/-- Evaluating `sqrtComp τ` at `x ^ 2` for `0 ≤ x` gives `τ x`. -/
theorem sqrtComp_sq_of_nonneg (τ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    sqrtComp τ (x ^ 2) = τ x := by
  rw [sqrtComp_sq, abs_of_nonneg hx]

/-! ### Projections and monotonicity in smoothness order -/

/-- Monotonicity of `τ` on `[0, ∞)` from `IsConvexConcaveDeriv τ`. -/
theorem IsConvexConcaveDeriv.monotoneOn {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    MonotoneOn τ (Set.Ici 0) :=
  hτ.1

/-- Convexity of `τ` on `[0, ∞)` from `IsConvexConcaveDeriv τ`. -/
theorem IsConvexConcaveDeriv.convexOn {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    ConvexOn ℝ (Set.Ici 0) τ :=
  hτ.2.1

/-- Differentiability of `τ` on `(0, ∞)` from `IsConvexConcaveDeriv τ`. -/
theorem IsConvexConcaveDeriv.differentiableOn_Ioi {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    DifferentiableOn ℝ τ (Set.Ioi 0) :=
  hτ.2.2.1

/-- Differentiability of `τ` at `x > 0` from `IsConvexConcaveDeriv τ`. -/
theorem IsConvexConcaveDeriv.differentiableAt {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ τ x :=
  (hτ.differentiableOn_Ioi x hx).differentiableAt (Ioi_mem_nhds hx)

/-- Concavity of `deriv τ` on `(0, ∞)` from `IsConvexConcaveDeriv τ`. -/
theorem IsConvexConcaveDeriv.concaveOn_deriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    ConcaveOn ℝ (Set.Ioi 0) (deriv τ) :=
  hτ.2.2.2

/-- Underlying `IsConvexConcaveDeriv τ` from `IsZeroConvexConcaveDeriv τ`. -/
theorem IsZeroConvexConcaveDeriv.isConvexConcaveDeriv {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) : IsConvexConcaveDeriv τ :=
  hτ.1

/-- Vanishing at zero `τ 0 = 0` from `IsZeroConvexConcaveDeriv τ`. -/
theorem IsZeroConvexConcaveDeriv.map_zero {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) :
    τ 0 = 0 :=
  hτ.2

/-- Nonnegativity of `τ` on `[0, ∞)` for `τ ∈ S_0`. -/
theorem IsZeroConvexConcaveDeriv.nonneg {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ τ x := by
  simpa only [hτ.map_zero] using hτ.isConvexConcaveDeriv.monotoneOn self_mem_Ici hx hx

/-- Underlying `IsConvexConcaveDeriv τ` from `IsSmoothConvexConcaveDeriv k τ`. -/
theorem IsSmoothConvexConcaveDeriv.isConvexConcaveDeriv {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k τ) : IsConvexConcaveDeriv τ :=
  hτ.1

/-- `C^k` regularity on `[0, ∞)` from `IsSmoothConvexConcaveDeriv k τ`. -/
theorem IsSmoothConvexConcaveDeriv.contDiffOn {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k τ) : ContDiffOn ℝ k τ (Set.Ici 0) :=
  hτ.2

/-- Monotonicity of `IsSmoothConvexConcaveDeriv k τ` under `k₁ ≤ k₂`. -/
theorem IsSmoothConvexConcaveDeriv.of_le {k₁ k₂ : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k₂ τ) (hk : k₁ ≤ k₂) :
    IsSmoothConvexConcaveDeriv k₁ τ :=
  ⟨hτ.1, hτ.2.of_le (WithTop.coe_le_coe.mpr hk)⟩

/-- The family `smoothConvexConcaveDerivSet` is antitone in the smoothness order `k`. -/
theorem smoothConvexConcaveDerivSet_antitone : Antitone smoothConvexConcaveDerivSet :=
  fun _ _ hk _ hτ ↦ hτ.of_le hk

/-- Underlying `IsZeroConvexConcaveDeriv τ` from `IsZeroSmoothConvexConcaveDeriv k τ`. -/
theorem IsZeroSmoothConvexConcaveDeriv.isZeroConvexConcaveDeriv {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv k τ) : IsZeroConvexConcaveDeriv τ :=
  hτ.1

/-- Underlying `IsSmoothConvexConcaveDeriv k τ` from `IsZeroSmoothConvexConcaveDeriv k τ`. -/
theorem IsZeroSmoothConvexConcaveDeriv.isSmoothConvexConcaveDeriv {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv k τ) : IsSmoothConvexConcaveDeriv k τ :=
  ⟨hτ.1.1, hτ.2⟩

/-- Underlying `IsConvexConcaveDeriv τ` from `IsZeroSmoothConvexConcaveDeriv k τ`. -/
theorem IsZeroSmoothConvexConcaveDeriv.isConvexConcaveDeriv {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv k τ) : IsConvexConcaveDeriv τ :=
  hτ.1.1

/-- `C^k` regularity on `[0, ∞)` from `IsZeroSmoothConvexConcaveDeriv k τ`. -/
theorem IsZeroSmoothConvexConcaveDeriv.contDiffOn {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv k τ) : ContDiffOn ℝ k τ (Set.Ici 0) :=
  hτ.2

/-- Vanishing at zero `τ 0 = 0` from `IsZeroSmoothConvexConcaveDeriv k τ`. -/
theorem IsZeroSmoothConvexConcaveDeriv.map_zero {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv k τ) : τ 0 = 0 :=
  hτ.1.2

/-- Monotonicity of `IsZeroSmoothConvexConcaveDeriv k τ` under `k₁ ≤ k₂`. -/
theorem IsZeroSmoothConvexConcaveDeriv.of_le {k₁ k₂ : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv k₂ τ) (hk : k₁ ≤ k₂) :
    IsZeroSmoothConvexConcaveDeriv k₁ τ :=
  ⟨hτ.1, hτ.2.of_le (WithTop.coe_le_coe.mpr hk)⟩

/-- The family `zeroSmoothConvexConvexConcaveDerivSet` is antitone in the smoothness order `k`. -/
theorem zeroSmoothConvexConcaveDerivSet_antitone : Antitone zeroSmoothConvexConcaveDerivSet :=
  fun _ _ hk _ hτ ↦ hτ.of_le hk

/-! ### Simple regularity and derivative properties -/

/-- Every function in $\mathcal{S}$ is continuous on `[0, ∞)`. -/
theorem IsConvexConcaveDeriv.continuousOn {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    ContinuousOn τ (Set.Ici 0) := by
  intro x hx
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let C : ℝ := |τ 1 - τ 0| + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min 1 (ε / C)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
    refine ⟨δ, hδ_pos, fun y hy hy_dist ↦ ?_⟩
    rcases ( (mem_Ici.mp hy).eq_or_lt ) with rfl | hy_pos
    · simp [hε]
    have hy_lt_δ : y < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hy_pos] using hy_dist
    have hy_le_one : y ≤ 1 := hy_lt_δ.le.trans (min_le_left _ _)
    have hlow : τ 0 ≤ τ y := hτ.monotoneOn self_mem_Ici hy hy
    have hhigh : τ y ≤ (1 - y) * τ 0 + y * τ 1 := by
      have hconv := hτ.convexOn.2 (self_mem_Ici (a := (0 : ℝ)))
        (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one)
        (sub_nonneg.mpr hy_le_one) hy (sub_add_cancel 1 y)
      simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hconv
    have hdiff_le : τ y - τ 0 ≤ y * C := by
      have h1 : τ 1 - τ 0 ≤ |τ 1 - τ 0| := le_abs_self _
      have h2 : |τ 1 - τ 0| ≤ C := le_add_of_nonneg_right zero_le_one
      have h3 : y * (τ 1 - τ 0) ≤ y * C :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hy
      linarith
    have hyC_lt : y * C < ε := by
      have hδ_le : δ ≤ ε / C := min_le_right _ _
      have hy_lt : y < ε / C := hy_lt_δ.trans_le hδ_le
      rwa [lt_div_iff₀ hC_pos] at hy_lt
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  · exact (hτ.differentiableAt hx_pos).continuousAt.continuousWithinAt

/-- At any `x > 0`, the right-extended derivative `derivWithin τ (Set.Ici 0) x` coincides with
`deriv τ x`. -/
theorem IsConvexConcaveDeriv.derivWithin_eq_deriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 < x) : derivWithin τ (Set.Ici 0) x = deriv τ x :=
  (hτ.differentiableAt hx).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx.le)

/-- At any `x > 0` and any order `j : ℕ`, `iteratedDerivWithin j τ (Set.Ici 0) x` coincides with
`iteratedDeriv j τ x`. -/
theorem iteratedDerivWithin_Ici_eq_iteratedDeriv (j : ℕ) (τ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDerivWithin j τ (Set.Ici 0) x = iteratedDeriv j τ x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ih hy

/-- For `τ ∈ S`, `deriv τ x ≥ 0` for every `x > 0`. -/
theorem IsConvexConcaveDeriv.deriv_nonneg {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 < x) : 0 ≤ deriv τ x := by
  have hhd : HasDerivAt τ (deriv τ x) x := (hτ.differentiableAt hx).hasDerivAt
  have hslope : Tendsto (slope τ x) (𝓝[>] x) (𝓝 (deriv τ x)) :=
    (hasDerivAt_iff_tendsto_slope.mp hhd).mono_left
      (nhdsWithin_mono x fun y (hy : x < y) ↦ ne_of_gt hy)
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hτ.monotoneOn hx.le (hx.trans hy).le hy.le)) (sub_pos.mpr hy).le

/-- Monotonicity of `deriv τ` on `(0, ∞)` for `τ ∈ S`. -/
theorem IsConvexConcaveDeriv.monotoneOn_deriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    MonotoneOn (deriv τ) (Set.Ioi 0) :=
  (hτ.convexOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).monotoneOn_deriv
    fun _ hy ↦ hτ.differentiableAt hy

private lemma hasDerivWithinAt_zero_sInf_deriv {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    HasDerivWithinAt τ (sInf (deriv τ '' Set.Ioi 0)) (Set.Ici 0) 0 ∧
      Tendsto (deriv τ) (𝓝[>] 0) (𝓝 (sInf (deriv τ '' Set.Ioi 0))) := by
  set L : ℝ := sInf (deriv τ '' Set.Ioi 0)
  have hbdd : BddBelow (deriv τ '' Set.Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hτ.deriv_nonneg hx
  have hne : (deriv τ '' Set.Ioi 0).Nonempty := ⟨deriv τ 1, 1, zero_lt_one, rfl⟩
  have hL_le : ∀ x > 0, L ≤ deriv τ x := fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩
  have htend_d : Tendsto (deriv τ) (𝓝[>] 0) (𝓝 L) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ha.trans_le (hL_le x hx)
    · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := (csInf_lt_iff hbdd hne).mp hb
      filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
      exact (hτ.monotoneOn_deriv hx.1 hx₀ hx.2.le).trans_lt hx₀_lt
  have hslope_tend : Tendsto (slope τ 0) (𝓝[>] 0) (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_d ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hcont : ContinuousOn τ (Set.Icc 0 h) :=
        hτ.continuousOn.mono fun z hz ↦ hz.1
      have hdiff : DifferentiableOn ℝ τ (Set.Ioo 0 h) :=
        hτ.differentiableOn_Ioi.mono fun z hz ↦ hz.1
      obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope τ hh hcont hdiff
      rw [slope_def_field, ← hc_eq]
      exact hL_le c hc.1
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hcont : ContinuousOn τ (Set.Icc 0 h) :=
        hτ.continuousOn.mono fun z hz ↦ hz.1
      have hdiff : DifferentiableOn ℝ τ (Set.Ioo 0 h) :=
        hτ.differentiableOn_Ioi.mono fun z hz ↦ hz.1
      obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope τ hh hcont hdiff
      rw [slope_def_field, ← hc_eq]
      exact hτ.monotoneOn_deriv hc.1 hh hc.2.le
  have hhd_Ici : HasDerivWithinAt τ L (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have heq : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x
      simp [lt_iff_le_and_ne, eq_comm]
    rwa [heq]
  exact ⟨hhd_Ici, htend_d⟩

/-- Every function `τ ∈ S` has a right derivative at `0`. -/
theorem IsConvexConcaveDeriv.differentiableWithinAt_zero {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) : DifferentiableWithinAt ℝ τ (Set.Ici 0) 0 :=
  (hasDerivWithinAt_zero_sInf_deriv hτ).1.differentiableWithinAt

/-- Every function `τ ∈ S` is differentiable on `[0, ∞)` (taking the right derivative at `0`). -/
theorem IsConvexConcaveDeriv.differentiableOn {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    DifferentiableOn ℝ τ (Set.Ici 0) := by
  intro x hx
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact hτ.differentiableWithinAt_zero
  · exact (hτ.differentiableAt hx_pos).differentiableWithinAt

/-- The right derivative `derivWithin τ (Set.Ici 0) 0` equals $\lim_{x \searrow 0} \tau'(x)$. -/
theorem IsConvexConcaveDeriv.tendsto_deriv_zero {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    Tendsto (deriv τ) (𝓝[>] 0) (𝓝 (derivWithin τ (Set.Ici 0) 0)) := by
  obtain ⟨hhd, htend⟩ := hasDerivWithinAt_zero_sInf_deriv hτ
  rwa [hhd.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]

/-- Nonnegativity of the right-extended derivative `derivWithin τ (Set.Ici 0)` on `[0, ∞)`. -/
theorem IsConvexConcaveDeriv.derivWithin_nonneg {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ derivWithin τ (Set.Ici 0) x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · refine ge_of_tendsto hτ.tendsto_deriv_zero ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hτ.deriv_nonneg hy
  · rw [hτ.derivWithin_eq_deriv hx_pos]
    exact hτ.deriv_nonneg hx_pos

/-- Monotonicity of the right-extended derivative `derivWithin τ (Set.Ici 0)` on `[0, ∞)`. -/
theorem IsConvexConcaveDeriv.monotoneOn_derivWithin {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    MonotoneOn (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hy.eq_or_lt with rfl | hy_pos
    · exact le_rfl
    · rw [hτ.derivWithin_eq_deriv hy_pos]
      refine le_of_tendsto hτ.tendsto_deriv_zero ?_
      filter_upwards [Ioo_mem_nhdsGT hy_pos] with z hz
      exact hτ.monotoneOn_deriv hz.1 hy_pos hz.2.le
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    rw [hτ.derivWithin_eq_deriv hx_pos, hτ.derivWithin_eq_deriv hy_pos]
    exact hτ.monotoneOn_deriv hx_pos hy_pos hxy

private lemma continuousOn_Ioi_of_convexOn {u : ℝ → ℝ} (hu : ConvexOn ℝ (Set.Ioi 0) u) :
    ContinuousOn u (Set.Ioi 0) := by
  intro x (hx : 0 < x)
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a' : ℝ := x / 4
  let a : ℝ := x / 2
  let b : ℝ := 2 * x
  let b' : ℝ := 3 * x
  have ha' : 0 < a' := by dsimp [a']; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : 0 < b' := by dsimp [b']; positivity
  let L : ℝ := max |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)| + 1
  have hL_pos : 0 < L := by
    have h0 : 0 ≤ max |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)| :=
      (abs_nonneg _).trans (le_max_left _ _)
    linarith
  refine ⟨min (x / 2) (ε / L), lt_min (half_pos hx) (div_pos hε hL_pos), fun y hy ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp [hε]
  have hy_dist : |y - x| < x / 2 := by
    simpa only [Real.dist_eq] using hy.trans_le (min_le_left _ _)
  have hy_dist_ε : |y - x| < ε / L := by
    simpa only [Real.dist_eq] using hy.trans_le (min_le_right _ _)
  have hy_a : a ≤ y := by dsimp [a]; linarith [(abs_lt.mp hy_dist).1]
  have hy_b : y ≤ b := by dsimp [b]; linarith [(abs_lt.mp hy_dist).2]
  have hy_mem : 0 < y := lt_of_lt_of_le ha hy_a
  have hslope_le : |(u y - u x) / (y - x)| ≤ L - 1 := by
    rcases lt_or_gt_of_ne hyx.symm with hxy | hyx'
    · have hlow : (u a - u a') / (a - a') ≤ (u y - u x) / (y - x) := by
        have h1 : (u a - u a') / (a - a') ≤ (u x - u a') / (x - a') :=
          hu.secant_mono ha' ha hx (by dsimp [a, a']; linarith)
            (by dsimp [a']; linarith) (by dsimp [a]; linarith)
        have h2 : (u x - u a') / (x - a') ≤ (u y - u x) / (y - x) :=
          hu.slope_mono_adjacent ha' hy_mem (by dsimp [a']; linarith) hxy
        exact h1.trans h2
      have hhigh : (u y - u x) / (y - x) ≤ (u b' - u b) / (b' - b) := by
        have h1 : (u y - u x) / (y - x) ≤ (u b' - u y) / (b' - y) :=
          hu.slope_mono_adjacent hx hb' hxy (by dsimp [b, b'] at hy_b ⊢; linarith)
        have h2 : (u y - u b') / (y - b') ≤ (u b - u b') / (b - b') :=
          hu.secant_mono hb' hy_mem hb (by dsimp [b, b'] at hy_b ⊢; linarith)
            (by dsimp [b, b']; linarith) hy_b
        have h2' : (u b' - u y) / (b' - y) ≤ (u b' - u b) / (b' - b) := by
          have hy_eq : (u b' - u y) / (b' - y) = (u y - u b') / (y - b') := by
            rw [← neg_div_neg_eq]; ring
          have hb_eq : (u b' - u b) / (b' - b) = (u b - u b') / (b - b') := by
            rw [← neg_div_neg_eq]; ring
          rwa [hy_eq, hb_eq]
        exact h1.trans h2'
      refine abs_le.mpr ⟨?_, ?_⟩
      · dsimp [L]; linarith [le_max_left |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)|,
          neg_abs_le ((u a - u a') / (a - a'))]
      · dsimp [L]; linarith [le_max_right |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)|,
          le_abs_self ((u b' - u b) / (b' - b))]
    · have hlow : (u a - u a') / (a - a') ≤ (u x - u y) / (x - y) := by
        have h1 : (u a - u a') / (a - a') ≤ (u y - u a') / (y - a') :=
          hu.secant_mono ha' ha hy_mem (by dsimp [a, a'] at hy_a ⊢; linarith)
            (by dsimp [a, a'] at hy_a ⊢; linarith) hy_a
        have h2 : (u y - u a') / (y - a') ≤ (u x - u y) / (x - y) :=
          hu.slope_mono_adjacent ha' hx (by dsimp [a, a'] at hy_a ⊢; linarith) hyx'
        exact h1.trans h2
      have hhigh : (u x - u y) / (x - y) ≤ (u b' - u b) / (b' - b) := by
        have h1 : (u x - u y) / (x - y) ≤ (u b' - u x) / (b' - x) :=
          hu.slope_mono_adjacent hy_mem hb' hyx' (by dsimp [b']; linarith)
        have h2 : (u x - u b') / (x - b') ≤ (u b - u b') / (b - b') :=
          hu.secant_mono hb' hx hb (by dsimp [b']; linarith)
            (by dsimp [b, b']; linarith) (by dsimp [b]; linarith)
        have h2' : (u b' - u x) / (b' - x) ≤ (u b' - u b) / (b' - b) := by
          have hx_eq : (u b' - u x) / (b' - x) = (u x - u b') / (x - b') := by
            rw [← neg_div_neg_eq]; ring
          have hb_eq : (u b' - u b) / (b' - b) = (u b - u b') / (b - b') := by
            rw [← neg_div_neg_eq]; ring
          rwa [hx_eq, hb_eq]
        exact h1.trans h2'
      have heq_s : (u y - u x) / (y - x) = (u x - u y) / (x - y) := by
        rw [← neg_div_neg_eq]; ring
      rw [heq_s]
      refine abs_le.mpr ⟨?_, ?_⟩
      · dsimp [L]; linarith [le_max_left |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)|,
          neg_abs_le ((u a - u a') / (a - a'))]
      · dsimp [L]; linarith [le_max_right |(u a - u a') / (a - a')| |(u b' - u b) / (b' - b)|,
          le_abs_self ((u b' - u b) / (b' - b))]
  have hpos_yx : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
  rw [abs_div, div_le_iff₀ hpos_yx] at hslope_le
  have hlt1 : (L - 1) * |y - x| ≤ L * |y - x| :=
    mul_le_mul_of_nonneg_right (by linarith) hpos_yx.le
  have hlt2 : L * |y - x| < ε := by
    have := (lt_div_iff₀' hL_pos).mp hy_dist_ε
    linarith
  rw [Real.dist_eq]
  linarith

/-- Continuity of the right-extended derivative `derivWithin τ (Set.Ici 0)` on `[0, ∞)`. -/
theorem IsConvexConcaveDeriv.continuousOn_derivWithin {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    ContinuousOn (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
  have hcont_Ioi : ContinuousOn (deriv τ) (Set.Ioi 0) := fun z hz ↦ by
    have hc := (continuousOn_Ioi_of_convexOn hτ.concaveOn_deriv.neg z hz).neg
    exact hc.congr (fun y _ ↦ (neg_neg _).symm) (neg_neg _).symm
  intro x hx
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have htend_Ioi : Tendsto (derivWithin τ (Set.Ici 0)) (𝓝[>] 0)
        (𝓝 (derivWithin τ (Set.Ici 0) 0)) :=
      hτ.tendsto_deriv_zero.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hτ.derivWithin_eq_deriv hy).symm)
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp htend_Ioi ε hε))
    refine ⟨δ, hδ, fun y hy hy_dist ↦ ?_⟩
    rcases (mem_Ici.mp hy).eq_or_lt with rfl | hy_pos
    · simp [hε]
    · exact hδ_bd hy_dist hy_pos
  · have hca : ContinuousAt (deriv τ) x :=
      (hcont_Ioi x hx_pos).continuousAt (Ioi_mem_nhds hx_pos)
    have heq : deriv τ =ᶠ[𝓝 x] derivWithin τ (Set.Ici 0) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      exact (hτ.derivWithin_eq_deriv hy).symm
    exact (hca.congr heq).continuousWithinAt

/-- Concavity of the right-extended derivative `derivWithin τ (Set.Ici 0)` on `[0, ∞)`. -/
theorem IsConvexConcaveDeriv.concaveOn_derivWithin {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    ConcaveOn ℝ (Set.Ici 0) (derivWithin τ (Set.Ici 0)) := by
  have hconc_Ioi : ConcaveOn ℝ (Set.Ioi 0) (derivWithin τ (Set.Ici 0)) :=
    hτ.concaveOn_deriv.congr fun x hx ↦ (hτ.derivWithin_eq_deriv hx).symm
  have hconv_neg : ConvexOn ℝ (closure (Set.Ioi (0 : ℝ)))
      (-derivWithin τ (Set.Ici 0)) :=
    ConvexOn.closure_of_continuousOn hconc_Ioi.neg
      (by rw [closure_Ioi]; exact hτ.continuousOn_derivWithin.neg)
  rw [closure_Ioi] at hconv_neg
  exact neg_convexOn_iff.mp hconv_neg

/-- Equivalence between `IsConvexConcaveDeriv τ` (defined via differentiability on `(0, ∞)`) and
differentiability on `[0, ∞)` with concave right-extended derivative `derivWithin τ (Set.Ici 0)`. -/
theorem isConvexConcaveDeriv_iff_differentiableOn_Ici {τ : ℝ → ℝ} :
    IsConvexConcaveDeriv τ ↔
      DifferentiableOn ℝ τ (Set.Ici 0) ∧ MonotoneOn τ (Set.Ici 0) ∧
        ConvexOn ℝ (Set.Ici 0) τ ∧ ConcaveOn ℝ (Set.Ici 0) (derivWithin τ (Set.Ici 0)) := by
  refine ⟨fun hτ ↦ ⟨hτ.differentiableOn, hτ.monotoneOn, hτ.convexOn, hτ.concaveOn_derivWithin⟩,
    ?_⟩
  rintro ⟨hdiff, hmono, hconv, hconc⟩
  refine ⟨hmono, hconv, ?_, ?_⟩
  · intro x hx
    exact ((hdiff x hx.le).differentiableAt (Ici_mem_nhds hx)).differentiableWithinAt
  · exact (hconc.subset Ioi_subset_Ici_self (convex_Ioi 0)).congr fun x hx ↦
      derivWithin_of_mem_nhds (Ici_mem_nhds hx)

/-- If `τ ∈ S_0` is not identically zero on `[0, ∞)`, then both `τ x > 0` and `deriv τ x > 0` for
every `x > 0`. -/
theorem IsZeroConvexConcaveDeriv.pos_and_deriv_pos_of_not_eqOn_zero {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) (hne : ¬ Set.EqOn τ 0 (Set.Ici 0))
    {x : ℝ} (hx : 0 < x) : 0 < τ x ∧ 0 < deriv τ x := by
  have hderiv_pos : ∀ t > 0, 0 < deriv τ t := by
    intro t ht
    by_contra! hle
    have hdt0 : deriv τ t = 0 := le_antisymm hle (hτ.isConvexConcaveDeriv.deriv_nonneg ht)
    have hd_all : ∀ z > 0, deriv τ z = 0 := by
      intro z hz
      rcases le_or_gt z t with hzt | htz
      · exact le_antisymm
          ((hτ.isConvexConcaveDeriv.monotoneOn_deriv hz ht hzt).trans_eq hdt0)
          (hτ.isConvexConcaveDeriv.deriv_nonneg hz)
      · have hconc := hτ.isConvexConcaveDeriv.concaveOn_derivWithin.2
          (self_mem_Ici (a := (0 : ℝ))) (le_of_lt hz)
          (sub_nonneg.mpr ((div_le_one hz).mpr htz.le)) (div_nonneg ht.le hz.le)
          (sub_add_cancel 1 (t / z))
        simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hz.ne',
          hτ.isConvexConcaveDeriv.derivWithin_eq_deriv ht,
          hτ.isConvexConcaveDeriv.derivWithin_eq_deriv hz, hdt0] at hconc
        have h0_nn : 0 ≤ (1 - t / z) * derivWithin τ (Set.Ici 0) 0 :=
          mul_nonneg (sub_nonneg.mpr ((div_le_one hz).mpr htz.le))
            (hτ.isConvexConcaveDeriv.derivWithin_nonneg le_rfl)
        have hdz_le : deriv τ z ≤ 0 := by
          have hmul_le : t / z * deriv τ z ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right hmul_le (div_pos ht hz)
        exact le_antisymm hdz_le (hτ.isConvexConcaveDeriv.deriv_nonneg hz)
    refine hne fun y hy ↦ ?_
    change τ y = 0
    rcases hy.eq_or_lt with rfl | hy_pos
    · exact hτ.map_zero
    · obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope τ hy_pos
        (hτ.isConvexConcaveDeriv.continuousOn.mono fun w hw ↦ hw.1)
        (hτ.isConvexConcaveDeriv.differentiableOn_Ioi.mono fun w hw ↦ hw.1)
      rw [hd_all c hc.1, hτ.map_zero, sub_zero, sub_zero] at hc_eq
      exact (div_eq_zero_iff.mp hc_eq.symm).resolve_right hy_pos.ne'
  have hdx : 0 < deriv τ x := hderiv_pos x hx
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope τ hx
    (hτ.isConvexConcaveDeriv.continuousOn.mono fun w hw ↦ hw.1)
    (hτ.isConvexConcaveDeriv.differentiableOn_Ioi.mono fun w hw ↦ hw.1)
  have hslope_pos : 0 < (τ x - τ 0) / (x - 0) := hc_eq ▸ hderiv_pos c hc.1
  rw [hτ.map_zero, sub_zero, sub_zero, div_pos_iff_of_pos_right hx] at hslope_pos
  exact ⟨hslope_pos, hdx⟩

private lemma derivWithin_Ici_nonneg_of_monotoneOn {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ici 0)) (hdiff : DifferentiableOn ℝ g (Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ derivWithin g (Set.Ici 0) x := by
  have hhd : HasDerivWithinAt g (derivWithin g (Set.Ici 0) x) (Set.Ici 0) x :=
    (hdiff x hx).hasDerivWithinAt
  have hslope : Tendsto (slope g x) (𝓝[>] x) (𝓝 (derivWithin g (Set.Ici 0) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hhd).mono_left
      (nhdsWithin_mono x fun y (hy : x < y) ↦ ⟨hx.trans hy.le, ne_of_gt hy⟩)
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hg hx (hx.trans hy.le) hy.le)) (sub_pos.mpr hy).le

/-- For `τ ∈ S^2`, the second right-extended derivative `iteratedDerivWithin 2 τ (Set.Ici 0)` is
nonnegative on `[0, ∞)`. -/
theorem IsSmoothConvexConcaveDeriv.iteratedDerivWithin_two_nonneg {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 2 τ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ iteratedDerivWithin 2 τ (Set.Ici 0) x := by
  have hdiff1 : DifferentiableOn ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact derivWithin_Ici_nonneg_of_monotoneOn hτ.isConvexConcaveDeriv.monotoneOn_derivWithin
    hdiff1 hx

/-- For `τ ∈ S^2`, the second right-extended derivative `iteratedDerivWithin 2 τ (Set.Ici 0)` is
nonincreasing on `[0, ∞)`. -/
theorem IsSmoothConvexConcaveDeriv.antitoneOn_iteratedDerivWithin_two {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 2 τ) :
    AntitoneOn (iteratedDerivWithin 2 τ (Set.Ici 0)) (Set.Ici 0) := by
  have hcont2 : ContinuousOn (iteratedDerivWithin 2 τ (Set.Ici 0)) (Set.Ici 0) :=
    hτ.contDiffOn.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Ici 0)
  have hdiff1 : DifferentiableOn ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0)
  have hanti_Ioi : AntitoneOn (iteratedDerivWithin 2 τ (Set.Ici 0)) (Set.Ioi 0) := by
    have hdiff_d : ∀ z ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv τ) z := by
      intro z hz
      have hdwa : DifferentiableWithinAt ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) z :=
        hdiff1 z hz.le
      have hda : DifferentiableAt ℝ (derivWithin τ (Set.Ici 0)) z :=
        hdwa.differentiableAt (Ici_mem_nhds hz)
      refine hda.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hz] with w hw
      exact (hτ.isConvexConcaveDeriv.derivWithin_eq_deriv hw).symm
    have hanti_dd : AntitoneOn (deriv (deriv τ)) (Set.Ioi 0) :=
      hτ.isConvexConcaveDeriv.concaveOn_deriv.antitoneOn_deriv hdiff_d
    intro x hx y hy hxy
    rw [iteratedDerivWithin_Ici_eq_iteratedDeriv 2 τ hx,
      iteratedDerivWithin_Ici_eq_iteratedDeriv 2 τ hy,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hanti_dd hx hy hxy
  intro x hx y hy hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hy.eq_or_lt with rfl | hy_pos
    · exact le_rfl
    · have hcwa : ContinuousWithinAt (iteratedDerivWithin 2 τ (Set.Ici 0)) (Set.Ici 0) 0 :=
        hcont2 0 self_mem_Ici
      have htend : Tendsto (iteratedDerivWithin 2 τ (Set.Ici 0)) (𝓝[>] 0)
          (𝓝 (iteratedDerivWithin 2 τ (Set.Ici 0) 0)) :=
        hcwa.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hy_pos] with z hz
      exact hanti_Ioi hz.1 hy_pos hz.2.le
  · exact hanti_Ioi hx_pos (hx_pos.trans_le hxy) hxy

/-- For `τ ∈ S^3`, the third right-extended derivative `iteratedDerivWithin 3 τ (Set.Ici 0)` is
nonpositive on `[0, ∞)`. -/
theorem IsSmoothConvexConcaveDeriv.iteratedDerivWithin_three_nonpos {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin 3 τ (Set.Ici 0) x ≤ 0 := by
  have hτ2 : IsSmoothConvexConcaveDeriv 2 τ := hτ.of_le (by norm_num)
  have hdiff2 : DifferentiableOn ℝ (iteratedDerivWithin 2 τ (Set.Ici 0)) (Set.Ici 0) :=
    hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Ici 0)
  have hmono_neg : MonotoneOn (fun z ↦ -iteratedDerivWithin 2 τ (Set.Ici 0) z) (Set.Ici 0) :=
    fun a ha b hb hab ↦ neg_le_neg (hτ2.antitoneOn_iteratedDerivWithin_two ha hb hab)
  have hnn := derivWithin_Ici_nonneg_of_monotoneOn hmono_neg hdiff2.neg hx
  rw [derivWithin.fun_neg] at hnn
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
  linarith

/-! ### Polynomial bounds -/

/-- Lower bound $\tau'(x) \le \tau'(x + y)$ for `τ ∈ S^3` and `x, y ≥ 0`. -/
theorem IsSmoothConvexConcaveDeriv.derivWithin_le_derivWithin_add {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    derivWithin τ (Set.Ici 0) x ≤ derivWithin τ (Set.Ici 0) (x + y) :=
  hτ.isConvexConcaveDeriv.monotoneOn_derivWithin hx (add_nonneg hx hy) (le_add_of_nonneg_right hy)

/-- First-order Taylor upper bound $\tau'(x + y) \le \tau'(x) + y \tau''(x)$ for `τ ∈ S^3` and
`x, y ≥ 0`. -/
theorem IsSmoothConvexConcaveDeriv.derivWithin_add_le {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    derivWithin τ (Set.Ici 0) (x + y) ≤
      derivWithin τ (Set.Ici 0) x + y * iteratedDerivWithin 2 τ (Set.Ici 0) x := by
  have hτ2 : IsSmoothConvexConcaveDeriv 2 τ := hτ.of_le (by norm_num)
  have hdiff1 : DifferentiableOn ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ2.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0)
  let φ : ℝ → ℝ := fun t ↦
    derivWithin τ (Set.Ici 0) (x + t) - derivWithin τ (Set.Ici 0) x -
      t * iteratedDerivWithin 2 τ (Set.Ici 0) x
  have hcont : ContinuousOn φ (Set.Ici 0) := by
    refine ((hτ.isConvexConcaveDeriv.continuousOn_derivWithin.comp
      (continuousOn_const.add continuousOn_id)
      fun t (ht : t ∈ Set.Ici 0) ↦ show x + t ∈ Set.Ici 0 from add_nonneg hx ht).sub
      continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (f' := fun t ↦ iteratedDerivWithin 2 τ (Set.Ici 0) (x + t) -
        iteratedDerivWithin 2 τ (Set.Ici 0) x) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      have hxt : 0 < x + t := add_pos_of_nonneg_of_pos hx ht
      have hda : DifferentiableAt ℝ (derivWithin τ (Set.Ici 0)) (x + t) :=
        (hdiff1 (x + t) hxt.le).differentiableAt (Ici_mem_nhds hxt)
      have hhd_d : HasDerivAt (derivWithin τ (Set.Ici 0))
          (iteratedDerivWithin 2 τ (Set.Ici 0) (x + t)) (x + t) := by
        have h := hda.hasDerivAt
        rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hxt)] at h
        have hi2 : iteratedDerivWithin 2 τ (Set.Ici 0) (x + t) =
            derivWithin (derivWithin τ (Set.Ici 0)) (Set.Ici 0) (x + t) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
        rwa [hi2]
      have hhd_comp : HasDerivAt (fun s ↦ derivWithin τ (Set.Ici 0) (x + s))
          (iteratedDerivWithin 2 τ (Set.Ici 0) (x + t)) t := by
        simpa only [Function.comp_def, mul_one] using hhd_d.comp t ((hasDerivAt_id t).const_add x)
      have hhd_lin : HasDerivAt (fun s ↦ s * iteratedDerivWithin 2 τ (Set.Ici 0) x)
          (iteratedDerivWithin 2 τ (Set.Ici 0) x) t := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const _
      exact ((hhd_comp.sub_const _).sub hhd_lin).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hle := hτ2.antitoneOn_iteratedDerivWithin_two hx (add_nonneg hx ht.le)
        (le_add_of_nonneg_right ht.le)
      linarith
  have hle := hanti self_mem_Ici hy hy
  simp only [φ, add_zero, zero_mul, sub_self] at hle
  linarith

/-- Combined polynomial bounds on `derivWithin τ (Set.Ici 0) (x + y)` for `τ ∈ S^3`. -/
theorem IsSmoothConvexConcaveDeriv.derivWithin_add_bounds {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    derivWithin τ (Set.Ici 0) x ≤ derivWithin τ (Set.Ici 0) (x + y) ∧
      derivWithin τ (Set.Ici 0) (x + y) ≤
        derivWithin τ (Set.Ici 0) x + y * iteratedDerivWithin 2 τ (Set.Ici 0) x :=
  ⟨hτ.derivWithin_le_derivWithin_add hx hy, hτ.derivWithin_add_le hx hy⟩

/-- Linear lower bound $\tau(x) + y \tau'(x) \le \tau(x + y)$ for `τ ∈ S^3` and `x, y ≥ 0`. -/
theorem IsSmoothConvexConcaveDeriv.add_mul_derivWithin_le {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    τ x + y * derivWithin τ (Set.Ici 0) x ≤ τ (x + y) := by
  let ψ : ℝ → ℝ := fun t ↦ τ (x + t) - τ x - t * derivWithin τ (Set.Ici 0) x
  have hcont : ContinuousOn ψ (Set.Ici 0) :=
    ((hτ.isConvexConcaveDeriv.continuousOn.comp (continuousOn_const.add continuousOn_id)
      fun t (ht : t ∈ Set.Ici 0) ↦ show x + t ∈ Set.Ici 0 from add_nonneg hx ht).sub
      continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  have hmono : MonotoneOn ψ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (f' := fun t ↦ derivWithin τ (Set.Ici 0) (x + t) - derivWithin τ (Set.Ici 0) x) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      have hxt : 0 < x + t := add_pos_of_nonneg_of_pos hx ht
      have hhd_τ : HasDerivAt τ (derivWithin τ (Set.Ici 0) (x + t)) (x + t) := by
        rw [hτ.isConvexConcaveDeriv.derivWithin_eq_deriv hxt]
        exact (hτ.isConvexConcaveDeriv.differentiableAt hxt).hasDerivAt
      have hhd_comp : HasDerivAt (fun s ↦ τ (x + s))
          (derivWithin τ (Set.Ici 0) (x + t)) t := by
        simpa only [Function.comp_def, mul_one] using hhd_τ.comp t ((hasDerivAt_id t).const_add x)
      have hhd_lin : HasDerivAt (fun s ↦ s * derivWithin τ (Set.Ici 0) x)
          (derivWithin τ (Set.Ici 0) x) t := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const _
      exact ((hhd_comp.sub_const _).sub hhd_lin).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      linarith [hτ.derivWithin_le_derivWithin_add hx ht.le]
  have hle := hmono self_mem_Ici hy hy
  simp only [ψ, add_zero, zero_mul, sub_self] at hle
  linarith

/-- Quadratic upper bound $\tau(x + y) \le \tau(x) + y \tau'(x) + \frac{1}{2} y^2 \tau''(x)$ for
`τ ∈ S^3` and `x, y ≥ 0`. -/
theorem IsSmoothConvexConcaveDeriv.apply_add_le_quadratic {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    τ (x + y) ≤
      τ x + y * derivWithin τ (Set.Ici 0) x +
        (1 / 2) * y ^ 2 * iteratedDerivWithin 2 τ (Set.Ici 0) x := by
  let ψ : ℝ → ℝ := fun t ↦
    τ (x + t) - τ x - t * derivWithin τ (Set.Ici 0) x -
      (1 / 2) * t ^ 2 * iteratedDerivWithin 2 τ (Set.Ici 0) x
  have hcont : ContinuousOn ψ (Set.Ici 0) :=
    (((hτ.isConvexConcaveDeriv.continuousOn.comp (continuousOn_const.add continuousOn_id)
      fun t (ht : t ∈ Set.Ici 0) ↦ show x + t ∈ Set.Ici 0 from add_nonneg hx ht).sub
      continuousOn_const).sub (continuousOn_id.mul continuousOn_const)).sub
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul continuousOn_const)
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (f' := fun t ↦ derivWithin τ (Set.Ici 0) (x + t) - derivWithin τ (Set.Ici 0) x -
        t * iteratedDerivWithin 2 τ (Set.Ici 0) x) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      have hxt : 0 < x + t := add_pos_of_nonneg_of_pos hx ht
      have hhd_τ : HasDerivAt τ (derivWithin τ (Set.Ici 0) (x + t)) (x + t) := by
        rw [hτ.isConvexConcaveDeriv.derivWithin_eq_deriv hxt]
        exact (hτ.isConvexConcaveDeriv.differentiableAt hxt).hasDerivAt
      have hhd_comp : HasDerivAt (fun s ↦ τ (x + s))
          (derivWithin τ (Set.Ici 0) (x + t)) t := by
        simpa only [Function.comp_def, mul_one] using hhd_τ.comp t ((hasDerivAt_id t).const_add x)
      have hhd_lin : HasDerivAt (fun s ↦ s * derivWithin τ (Set.Ici 0) x)
          (derivWithin τ (Set.Ici 0) x) t := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const _
      have hhd_quad : HasDerivAt
          (fun s ↦ (1 / 2) * s ^ 2 * iteratedDerivWithin 2 τ (Set.Ici 0) x)
          (t * iteratedDerivWithin 2 τ (Set.Ici 0) x) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2) t t :=
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
        exact hsq.mul_const (iteratedDerivWithin 2 τ (Set.Ici 0) x)
      exact (((hhd_comp.sub_const _).sub hhd_lin).sub hhd_quad).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      linarith [hτ.derivWithin_add_le hx ht.le]
  have hle := hanti self_mem_Ici hy hy
  simp only [ψ, add_zero, zero_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hle
  linarith

/-- Combined polynomial bounds on `τ (x + y)` for `τ ∈ S^3`. -/
theorem IsSmoothConvexConcaveDeriv.apply_add_bounds {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    τ x + y * derivWithin τ (Set.Ici 0) x ≤ τ (x + y) ∧
      τ (x + y) ≤
        τ x + y * derivWithin τ (Set.Ici 0) x +
          (1 / 2) * y ^ 2 * iteratedDerivWithin 2 τ (Set.Ici 0) x :=
  ⟨hτ.add_mul_derivWithin_le hx hy, hτ.apply_add_le_quadratic hx hy⟩

/-! ### Difference bounds -/

/-- Tight Hermite--Hadamard lower and upper bounds on `τ x - τ y` for `τ ∈ S` and `0 ≤ y ≤ x`. -/
theorem IsConvexConcaveDeriv.sub_bounds {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (x - y) / 2 * (derivWithin τ (Set.Ici 0) x + derivWithin τ (Set.Ici 0) y) ≤ τ x - τ y ∧
      τ x - τ y ≤ (x - y) * derivWithin τ (Set.Ici 0) ((x + y) / 2) := by
  let g : ℝ → ℝ := derivWithin τ (Set.Ici 0)
  have hg_cont : ContinuousOn g (Set.Icc y x) :=
    hτ.continuousOn_derivWithin.mono fun t ht ↦ hy.trans ht.1
  have htau_cont : ContinuousOn τ (Set.Icc y x) :=
    hτ.continuousOn.mono fun t ht ↦ hy.trans ht.1
  have htau_deriv : ∀ t ∈ Set.Ioo y x, HasDerivAt τ (g t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt hy ht.1
    dsimp only [g]
    rw [hτ.derivWithin_eq_deriv ht_pos]
    exact (hτ.differentiableAt ht_pos).hasDerivAt
  have hftc : ∫ t in y..x, g t = τ x - τ y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx htau_cont htau_deriv
      (hg_cont.intervalIntegrable_of_Icc hyx)
  have hg_int : IntervalIntegrable g MeasureTheory.volume y x :=
    hg_cont.intervalIntegrable_of_Icc hyx
  have hg_refl_cont : ContinuousOn (fun t ↦ g (x + y - t)) (Set.Icc y x) :=
    hτ.continuousOn_derivWithin.comp (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ by change 0 ≤ x + y - t; linarith [ht.2]
  have hg_refl_int : IntervalIntegrable (fun t ↦ g (x + y - t)) MeasureTheory.volume y x :=
    hg_refl_cont.intervalIntegrable_of_Icc hyx
  have hrefl : (∫ t in y..x, g (x + y - t)) = ∫ t in y..x, g t := by
    have hcomp := intervalIntegral.integral_comp_sub_left g (x + y) (a := y) (b := x)
    have h1 : x + y - x = y := by ring
    have h2 : x + y - y = x := by ring
    rwa [h1, h2] at hcomp
  have hsum_int : (∫ t in y..x, (g t + g (x + y - t))) = 2 * (τ x - τ y) := by
    rw [intervalIntegral.integral_add hg_int hg_refl_int, hrefl, hftc]
    ring
  have hpt_low : ∀ t ∈ Set.Icc y x, g x + g y ≤ g t + g (x + y - t) := by
    intro t ht
    have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hτ.concaveOn_derivWithin.neg
      hy (hy.trans hyx) ht.1 ht.2 (show t + (x + y - t) = y + x by ring)
    simp only [Pi.neg_apply] at h4
    linarith
  have hpt_high : ∀ t ∈ Set.Icc y x, g t + g (x + y - t) ≤ 2 * g ((x + y) / 2) := by
    intro t ht
    have ht0 : t ∈ Set.Ici (0 : ℝ) := hy.trans ht.1
    have hrt0 : x + y - t ∈ Set.Ici (0 : ℝ) := by change 0 ≤ x + y - t; linarith [ht.2]
    have hc := hτ.concaveOn_derivWithin.2 ht0 hrt0
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have hmid : 1 / 2 * t + 1 / 2 * (x + y - t) = (x + y) / 2 := by ring
    rw [hmid] at hc
    linarith
  have hlow_int :
      (∫ _ in y..x, (g x + g y)) ≤ ∫ t in y..x, (g t + g (x + y - t)) :=
    intervalIntegral.integral_mono_on hyx intervalIntegrable_const
      (hg_int.add hg_refl_int) hpt_low
  have hhigh_int :
      (∫ t in y..x, (g t + g (x + y - t))) ≤ ∫ _ in y..x, (2 * g ((x + y) / 2)) :=
    intervalIntegral.integral_mono_on hyx (hg_int.add hg_refl_int)
      intervalIntegrable_const hpt_high
  rw [intervalIntegral.integral_const, smul_eq_mul, hsum_int] at hlow_int hhigh_int
  exact ⟨by linarith, by linarith⟩

/-- Trapezoidal lower bound $\frac{x - y}{2}(\tau'(x) + \tau'(y)) \le \tau(x) - \tau(y)$ for
`τ ∈ S` and `0 ≤ y ≤ x`. -/
theorem IsConvexConcaveDeriv.half_sub_mul_add_derivWithin_le_sub {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (x - y) / 2 * (derivWithin τ (Set.Ici 0) x + derivWithin τ (Set.Ici 0) y) ≤ τ x - τ y :=
  (hτ.sub_bounds hy hyx).1

/-- Midpoint upper bound $\tau(x) - \tau(y) \le (x - y)\tau'(\frac{x + y}{2})$ for `τ ∈ S` and
`0 ≤ y ≤ x`. -/
theorem IsConvexConcaveDeriv.sub_le_sub_mul_derivWithin_midpoint {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    τ x - τ y ≤ (x - y) * derivWithin τ (Set.Ici 0) ((x + y) / 2) :=
  (hτ.sub_bounds hy hyx).2

/-- Symmetric difference bound $\tau(x + y) - \tau(|x - y|) \le 2 \min(x, y) \tau'(\max(x, y))$ for
`τ ∈ S` and `x, y ≥ 0`. -/
theorem IsConvexConcaveDeriv.apply_add_sub_apply_abs_sub_le {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    τ (x + y) - τ |x - y| ≤ 2 * min x y * derivWithin τ (Set.Ici 0) (max x y) := by
  have habs_le : |x - y| ≤ x + y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound := hτ.sub_le_sub_mul_derivWithin_midpoint (abs_nonneg (x - y)) habs_le
  have hmin : x + y - |x - y| = 2 * min x y := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have hmax : (x + y + |x - y|) / 2 = max x y := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring
  rwa [hmin, hmax] at hbound

/-! ### Stability of $\mathcal{S}$ -/

/-- Stability of $\mathcal{S}$ under pointwise convergence to a limit differentiable on `(0, ∞)`. -/
theorem isConvexConcaveDeriv_of_tendsto {τseq : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (hseq : ∀ n, IsConvexConcaveDeriv (τseq n))
    (hdiff : DifferentiableOn ℝ τ (Set.Ioi 0))
    (hlim : ∀ x ≥ 0, Tendsto (fun n ↦ τseq n x) atTop (𝓝 (τ x))) :
    IsConvexConcaveDeriv τ := by
  have hmono : MonotoneOn τ (Set.Ici 0) := fun x hx y hy hxy ↦
    le_of_tendsto_of_tendsto (hlim x hx) (hlim y hy)
      (Eventually.of_forall fun n ↦ (hseq n).monotoneOn hx hy hxy)
  have hconv : ConvexOn ℝ (Set.Ici 0) τ :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall fun n ↦ (hseq n).convexOn)
      fun x hx ↦ hlim x hx
  have hd_tend : ∀ x ∈ Set.Ioi (0 : ℝ),
      Tendsto (fun n ↦ deriv (τseq n) x) atTop (𝓝 (deriv τ x)) := by
    intro x (hx : 0 < x)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hda : DifferentiableAt ℝ τ x := (hdiff x hx).differentiableAt (Ioi_mem_nhds hx)
    have hslope : Tendsto (slope τ x) (𝓝[≠] x) (𝓝 (deriv τ x)) :=
      hasDerivAt_iff_tendsto_slope.mp hda.hasDerivAt
    obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope (ε / 2) (half_pos hε)))
    let δ : ℝ := min (x / 2) (r₁ / 2)
    have hδ : 0 < δ := lt_min (half_pos hx) (half_pos hr₁)
    have hδ_lt_r1 : δ < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁)
    have hx_sub_pos : 0 < x - δ := by
      have : δ ≤ x / 2 := min_le_left _ _
      linarith
    have hx_add_pos : 0 < x + δ := by positivity
    have hR_lim : slope τ x (x + δ) < deriv τ x + ε / 2 := by
      have hd : dist (x + δ) x < r₁ := by
        rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      have hb := hr₁_bd hd (Set.mem_compl_singleton_iff.mpr (by linarith))
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).2]
    have hL_lim : deriv τ x - ε / 2 < slope τ (x - δ) x := by
      have hd : dist (x - δ) x < r₁ := by
        rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      have hb := hr₁_bd hd (Set.mem_compl_singleton_iff.mpr (by linarith))
      rw [Real.dist_eq, slope_comm] at hb
      linarith [(abs_lt.mp hb).1]
    have htR : Tendsto (fun n ↦ slope (τseq n) x (x + δ)) atTop (𝓝 (slope τ x (x + δ))) := by
      simpa only [slope_def_field] using
        ((hlim (x + δ) hx_add_pos.le).sub (hlim x hx.le)).div_const (x + δ - x)
    have htL : Tendsto (fun n ↦ slope (τseq n) (x - δ) x) atTop (𝓝 (slope τ (x - δ) x)) := by
      simpa only [slope_def_field] using
        ((hlim x hx.le).sub (hlim (x - δ) hx_sub_pos.le)).div_const (x - (x - δ))
    filter_upwards [htR.eventually (gt_mem_nhds (by linarith : slope τ x (x + δ) < deriv τ x + ε)),
      htL.eventually (lt_mem_nhds (by linarith : deriv τ x - ε < slope τ (x - δ) x))] with n hRn hLn
    have hup : deriv (τseq n) x ≤ slope (τseq n) x (x + δ) :=
      (hseq n).convexOn.deriv_le_slope hx.le hx_add_pos.le (by linarith)
        ((hseq n).differentiableAt hx)
    have hlo : slope (τseq n) (x - δ) x ≤ deriv (τseq n) x :=
      (hseq n).convexOn.slope_le_deriv hx_sub_pos.le hx.le (by linarith)
        ((hseq n).differentiableAt hx)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (deriv τ) := by
    have hconv_neg : ConvexOn ℝ (Set.Ioi 0) (fun x ↦ -deriv τ x) :=
      TauCeti.convexOn_of_tendsto (Eventually.of_forall fun n ↦ (hseq n).concaveOn_deriv.neg)
        fun x hx ↦ (hd_tend x hx).neg
    exact neg_convexOn_iff.mp hconv_neg
  exact ⟨hmono, hconv, hdiff, hconc⟩

/-- Stability of $\mathcal{S}$ under pointwise convergence to a limit differentiable on `[0, ∞)`. -/
theorem isConvexConcaveDeriv_of_tendsto_of_differentiableOn_Ici {τseq : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (hseq : ∀ n, IsConvexConcaveDeriv (τseq n))
    (hdiff : DifferentiableOn ℝ τ (Set.Ici 0))
    (hlim : ∀ x ≥ 0, Tendsto (fun n ↦ τseq n x) atTop (𝓝 (τ x))) :
    IsConvexConcaveDeriv τ :=
  isConvexConcaveDeriv_of_tendsto hseq
    (fun x hx ↦ ((hdiff x hx.le).differentiableAt (Ici_mem_nhds hx)).differentiableWithinAt)
    hlim

/-- Stability of $\mathcal{S}_0$ under pointwise convergence to a limit differentiable on
`(0, ∞)`. -/
theorem isZeroConvexConcaveDeriv_of_tendsto {τseq : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}
    (hseq : ∀ n, IsZeroConvexConcaveDeriv (τseq n))
    (hdiff : DifferentiableOn ℝ τ (Set.Ioi 0))
    (hlim : ∀ x ≥ 0, Tendsto (fun n ↦ τseq n x) atTop (𝓝 (τ x))) :
    IsZeroConvexConcaveDeriv τ := by
  refine ⟨isConvexConcaveDeriv_of_tendsto (fun n ↦ (hseq n).isConvexConcaveDeriv) hdiff hlim, ?_⟩
  have h0 : Tendsto (fun n ↦ τseq n 0) atTop (𝓝 0) := by
    simpa only [(hseq _).map_zero] using tendsto_const_nhds
  exact tendsto_nhds_unique (hlim 0 le_rfl) h0

/-- Constant functions belong to $\mathcal{S}^\infty$. -/
theorem isSmoothConvexConcaveDeriv_const (c : ℝ) :
    IsSmoothConvexConcaveDeriv ⊤ (fun _ : ℝ ↦ c) := by
  refine ⟨⟨monotoneOn_const, convexOn_const c (convex_Ici 0), differentiableOn_const c, ?_⟩,
    contDiffOn_const⟩
  simpa only [deriv_const'] using concaveOn_const (0 : ℝ) (convex_Ioi 0)

/-- The zero function belongs to $\mathcal{S}_0^\infty$. -/
theorem isZeroSmoothConvexConcaveDeriv_zero :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨⟨(isSmoothConvexConcaveDeriv_const 0).isConvexConcaveDeriv, rfl⟩, contDiffOn_const⟩

/-- Nonnegative scalar multiples preserve `IsConvexConcaveDeriv`. -/
theorem IsConvexConcaveDeriv.const_mul {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {a : ℝ} (ha : 0 ≤ a) : IsConvexConcaveDeriv (fun x ↦ a * τ x) := by
  refine ⟨fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hτ.monotoneOn hx hy hxy) ha,
    hτ.convexOn.smul ha, hτ.differentiableOn_Ioi.const_mul a, ?_⟩
  exact (hτ.concaveOn_deriv.smul ha).congr fun x _ ↦ (deriv_const_mul_field a).symm

/-- Pointwise addition preserves `IsConvexConcaveDeriv`. -/
theorem IsConvexConcaveDeriv.add {τ₁ τ₂ : ℝ → ℝ}
    (hτ₁ : IsConvexConcaveDeriv τ₁) (hτ₂ : IsConvexConcaveDeriv τ₂) :
    IsConvexConcaveDeriv (fun x ↦ τ₁ x + τ₂ x) := by
  refine ⟨hτ₁.monotoneOn.add hτ₂.monotoneOn, hτ₁.convexOn.add hτ₂.convexOn,
    hτ₁.differentiableOn_Ioi.add hτ₂.differentiableOn_Ioi, ?_⟩
  refine (hτ₁.concaveOn_deriv.add hτ₂.concaveOn_deriv).congr fun x hx ↦ ?_
  exact (deriv_add (hτ₁.differentiableAt hx) (hτ₂.differentiableAt hx)).symm

/-- Adding a constant preserves `IsConvexConcaveDeriv`. -/
theorem IsConvexConcaveDeriv.add_const {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (c : ℝ) :
    IsConvexConcaveDeriv (fun x ↦ τ x + c) :=
  hτ.add (isSmoothConvexConcaveDeriv_const c).isConvexConcaveDeriv

/-- Subtracting a constant preserves `IsConvexConcaveDeriv`. -/
theorem IsConvexConcaveDeriv.sub_const {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (c : ℝ) :
    IsConvexConcaveDeriv (fun x ↦ τ x - c) := by
  simpa only [sub_eq_add_neg] using hτ.add_const (-c)

/-- Subtracting `τ 0` projects `τ ∈ S` into `S_0`. -/
theorem IsConvexConcaveDeriv.sub_apply_zero {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    IsZeroConvexConcaveDeriv (fun x ↦ τ x - τ 0) :=
  ⟨hτ.sub_const (τ 0), sub_self (τ 0)⟩

/-- Nonnegative scalar multiples preserve `IsZeroConvexConcaveDeriv`. -/
theorem IsZeroConvexConcaveDeriv.const_mul {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    {a : ℝ} (ha : 0 ≤ a) : IsZeroConvexConcaveDeriv (fun x ↦ a * τ x) :=
  ⟨hτ.isConvexConcaveDeriv.const_mul ha, by simp [hτ.map_zero]⟩

/-- Pointwise addition preserves `IsZeroConvexConcaveDeriv`. -/
theorem IsZeroConvexConcaveDeriv.add {τ₁ τ₂ : ℝ → ℝ}
    (hτ₁ : IsZeroConvexConcaveDeriv τ₁) (hτ₂ : IsZeroConvexConcaveDeriv τ₂) :
    IsZeroConvexConcaveDeriv (fun x ↦ τ₁ x + τ₂ x) :=
  ⟨hτ₁.isConvexConcaveDeriv.add hτ₂.isConvexConcaveDeriv, by simp [hτ₁.map_zero, hτ₂.map_zero]⟩

/-- Nonnegative scalar multiples preserve `IsSmoothConvexConcaveDeriv k`. -/
theorem IsSmoothConvexConcaveDeriv.const_mul {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k τ) {a : ℝ} (ha : 0 ≤ a) :
    IsSmoothConvexConcaveDeriv k (fun x ↦ a * τ x) :=
  ⟨hτ.isConvexConcaveDeriv.const_mul ha, contDiffOn_const.mul hτ.contDiffOn⟩

/-- Pointwise addition preserves `IsSmoothConvexConcaveDeriv k`. -/
theorem IsSmoothConvexConcaveDeriv.add {k : ℕ∞} {τ₁ τ₂ : ℝ → ℝ}
    (hτ₁ : IsSmoothConvexConcaveDeriv k τ₁) (hτ₂ : IsSmoothConvexConcaveDeriv k τ₂) :
    IsSmoothConvexConcaveDeriv k (fun x ↦ τ₁ x + τ₂ x) :=
  ⟨hτ₁.isConvexConcaveDeriv.add hτ₂.isConvexConcaveDeriv, hτ₁.contDiffOn.add hτ₂.contDiffOn⟩

/-- Adding a constant preserves `IsSmoothConvexConcaveDeriv k`. -/
theorem IsSmoothConvexConcaveDeriv.add_const {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k τ) (c : ℝ) :
    IsSmoothConvexConcaveDeriv k (fun x ↦ τ x + c) :=
  ⟨hτ.isConvexConcaveDeriv.add_const c, hτ.contDiffOn.add contDiffOn_const⟩

/-- Subtracting a constant preserves `IsSmoothConvexConcaveDeriv k`. -/
theorem IsSmoothConvexConcaveDeriv.sub_const {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k τ) (c : ℝ) :
    IsSmoothConvexConcaveDeriv k (fun x ↦ τ x - c) :=
  ⟨hτ.isConvexConcaveDeriv.sub_const c, hτ.contDiffOn.sub contDiffOn_const⟩

/-- Subtracting `τ 0` projects `τ ∈ S^k` into `S_0^k`. -/
theorem IsSmoothConvexConcaveDeriv.sub_apply_zero {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv k τ) :
    IsZeroSmoothConvexConcaveDeriv k (fun x ↦ τ x - τ 0) :=
  ⟨hτ.isConvexConcaveDeriv.sub_apply_zero, hτ.contDiffOn.sub contDiffOn_const⟩

/-- Nonnegative scalar multiples preserve `IsZeroSmoothConvexConcaveDeriv k`. -/
theorem IsZeroSmoothConvexConcaveDeriv.const_mul {k : ℕ∞} {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv k τ) {a : ℝ} (ha : 0 ≤ a) :
    IsZeroSmoothConvexConcaveDeriv k (fun x ↦ a * τ x) :=
  ⟨hτ.isZeroConvexConcaveDeriv.const_mul ha, contDiffOn_const.mul hτ.contDiffOn⟩

/-- Pointwise addition preserves `IsZeroSmoothConvexConcaveDeriv k`. -/
theorem IsZeroSmoothConvexConcaveDeriv.add {k : ℕ∞} {τ₁ τ₂ : ℝ → ℝ}
    (hτ₁ : IsZeroSmoothConvexConcaveDeriv k τ₁) (hτ₂ : IsZeroSmoothConvexConcaveDeriv k τ₂) :
    IsZeroSmoothConvexConcaveDeriv k (fun x ↦ τ₁ x + τ₂ x) :=
  ⟨hτ₁.isZeroConvexConcaveDeriv.add hτ₂.isZeroConvexConcaveDeriv,
    hτ₁.contDiffOn.add hτ₂.contDiffOn⟩

end Papers.arxiv_2307_01361
