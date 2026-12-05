module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Definitions and Primal–Dual Convex Analysis API for Dual Subgradient Flow

This module defines the core mathematical objects and assumptions for the implicit regularization
analysis of dual subgradient flows for constrained convex optimization `min_{A x = f} J(x)` on
real Hilbert spaces `H₁`, `H₂` (specializing to `EuclideanSpace ℝ (Fin p)` and
`EuclideanSpace ℝ (Fin d)`).

## Main declarations

- **Problem & assumptions**: `Papers.arxiv_2305_06682.IsProperConvexLsc`,
  `Papers.arxiv_2305_06682.exactDual`, `Papers.arxiv_2305_06682.inexactDual`,
  `Papers.arxiv_2305_06682.lagrangian`, `Papers.arxiv_2305_06682.IsPrimalDualSol`,
  `Papers.arxiv_2305_06682.NoiseBound`, `Papers.arxiv_2305_06682.HasDualChainRule`.
- **Bregman divergence**: `Papers.arxiv_2305_06682.bregmanDiv`,
  `Papers.arxiv_2305_06682.bregmanDiv_nonneg`, `Papers.arxiv_2305_06682.bregmanDiv_symmetrized`,
  `Papers.arxiv_2305_06682.bregmanDiv_eq_add_fenchelConjugate_sub`.
- **Dual subgradient flow & Tikhonov path**: `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol`,
  `Papers.arxiv_2305_06682.tailAvg`, `Papers.arxiv_2305_06682.IsTikhonovPath`.

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Sections 2–4):
- `\label{genass}`: `IsProperConvexLsc`.
- `\eqref{dualprobl}` & `\eqref{solutionKKT}` & `\label{assumptionsolutions}`: `exactDual`,
  `IsPrimalDualSol`.
- `\label{assumptiondelta}` (`\eqref{bounddelta}`): `NoiseBound`.
- `\eqref{dualflow}`, `\label{assumptionchainrule}` (`\eqref{chainrule}`), `\eqref{DGFP}`:
  `inexactDual`, `HasDualChainRule`, `IsDualSubgradientFlowSol`.
- `\eqref{def:bregman}` & `\eqref{lagrgap}`: `bregmanDiv`, `lagrangian`.
- `\eqref{ee}` & `\eqref{e}`: `IsTikhonovPath`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2305_06682

section Regularizer

universe u

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Standing convexity and regularity hypothesis on the extended-real regularizer `J : H₁ → EReal`:
`J` is proper (`∀ x, J x ≠ ⊥` and `∃ x, J x ≠ ⊤`), has convex real epigraph, and is lower
semicontinuous. -/
structure IsProperConvexLsc (J : H₁ → EReal) : Prop where
  /-- `J` is proper: it never takes `-∞` and is finite at some point. -/
  proper : TauCeti.IsProper J
  /-- The real epigraph `{(x, r) | J x ≤ r}` is convex. -/
  convex_epigraph : Convex ℝ {p : H₁ × ℝ | J p.1 ≤ p.2}
  /-- `J` is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous J

/-- A proper, convex, lower semicontinuous functional never takes the value `⊥`. -/
theorem IsProperConvexLsc.ne_bot {J : H₁ → EReal} (hJ : IsProperConvexLsc J) (x : H₁) :
    J x ≠ ⊥ :=
  ((TauCeti.isProper_def J).1 hJ.proper).1 x

/-- A proper, convex, lower semicontinuous functional is finite at some point. -/
theorem IsProperConvexLsc.exists_ne_top {J : H₁ → EReal} (hJ : IsProperConvexLsc J) :
    ∃ x : H₁, J x ≠ ⊤ :=
  ((TauCeti.isProper_def J).1 hJ.proper).2

section Complete

variable [CompleteSpace H₁]

/-- The biconjugate of a proper, convex, lower semicontinuous function on a real Hilbert space
equals `J` by the Fenchel–Moreau theorem. -/
theorem IsProperConvexLsc.biconjugate_eq {J : H₁ → EReal} (hJ : IsProperConvexLsc J) :
    TauCeti.fenchelConjugate (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J) = J :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hJ.convex_epigraph
    hJ.lowerSemicontinuous hJ.ne_bot

/-- Conjugate-subgradient reciprocity for a proper, convex, lower semicontinuous function on a
real Hilbert space: `x ∈ ∂J⋆(u)` if and only if `u ∈ ∂J(x)`. -/
theorem IsProperConvexLsc.mem_subdifferential_conjugate_iff {J : H₁ → EReal}
    (hJ : IsProperConvexLsc J) {x u : H₁} :
    x ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J) u ↔
      u ∈ TauCeti.subdifferential (innerₗ H₁) J x := by
  have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H₁) (f := J) (x := x)
    (y := u)
  rw [flip_innerₗ, hJ.biconjugate_eq] at hiff
  exact hiff rfl

end Complete

/-- Real-valued subgradient Bregman divergence `D_J^u(x₁, x₂) := (J x₁).toReal - (J x₂).toReal -
⟪u, x₁ - x₂⟫` for `u ∈ ∂J(x₂)` and `x₁, x₂ ∈ dom J`. -/
def bregmanDiv (J : H₁ → EReal) (u x₁ x₂ : H₁) : ℝ :=
  (J x₁).toReal - (J x₂).toReal - ⟪u, x₁ - x₂⟫_ℝ

theorem bregmanDiv_def (J : H₁ → EReal) (u x₁ x₂ : H₁) :
    bregmanDiv J u x₁ x₂ = (J x₁).toReal - (J x₂).toReal - ⟪u, x₁ - x₂⟫_ℝ := rfl

@[simp]
theorem bregmanDiv_self (J : H₁ → EReal) (u x : H₁) :
    bregmanDiv J u x x = 0 := by
  simp [bregmanDiv_def]

/-- Nonnegativity of `bregmanDiv J u x₁ x₂` whenever `u ∈ ∂J(x₂)` and `J x₁ ≠ ⊤`. -/
theorem bregmanDiv_nonneg {J : H₁ → EReal} {u x₁ x₂ : H₁}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H₁) J x₂) (hx₁ : J x₁ ≠ ⊤) :
    0 ≤ bregmanDiv J u x₁ x₂ := by
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hu hx₁
  rw [innerₗ_apply_apply, real_inner_comm] at hle
  rw [bregmanDiv_def]
  linarith

/-- Symmetrized Bregman identity: `D_J^{u₂}(x₁, x₂) + D_J^{u₁}(x₂, x₁) = ⟪u₁ - u₂, x₁ - x₂⟫`. -/
theorem bregmanDiv_symmetrized (J : H₁ → EReal) (u₁ u₂ x₁ x₂ : H₁) :
    bregmanDiv J u₂ x₁ x₂ + bregmanDiv J u₁ x₂ x₁ = ⟪u₁ - u₂, x₁ - x₂⟫_ℝ := by
  simp only [bregmanDiv_def, inner_sub_left, inner_sub_right]
  ring

/-- Fenchel–Young representation of the Bregman divergence: when `u ∈ ∂J(x₂)`,
`D_J^u(x₁, x₂) = (J x₁).toReal + (J⋆ u).toReal - ⟪x₁, u⟫`. -/
theorem bregmanDiv_eq_add_fenchelConjugate_sub {J : H₁ → EReal} {u x₂ : H₁}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H₁) J x₂) (x₁ : H₁) :
    bregmanDiv J u x₁ x₂ =
      (J x₁).toReal + (TauCeti.fenchelConjugate (innerₗ H₁) J u).toReal - ⟪x₁, u⟫_ℝ := by
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H₁) hu
  rw [innerₗ_apply_apply] at hfy
  rw [bregmanDiv_def, inner_sub_right, real_inner_comm x₁ u, real_inner_comm x₂ u]
  linarith

end Regularizer

section Lagrangian

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The Lagrangian functional `L(x, y) := J(x) + ⟪y, A x - f⟫` for the constrained problem
`min_{A x = f} J(x)`. -/
def lagrangian (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f : H₂) (x : H₁) (y : H₂) : EReal :=
  J x + (⟪y, A x - f⟫_ℝ : EReal)

theorem lagrangian_def (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f : H₂) (x : H₁) (y : H₂) :
    lagrangian J A f x y = J x + (⟪y, A x - f⟫_ℝ : EReal) := rfl

/-- Deterministic worst-case noise bound `0 ≤ δ` and `‖f^δ - f‖ ≤ δ`. -/
structure NoiseBound (f fδ : H₂) (δ : ℝ) : Prop where
  /-- Nonnegativity of the noise level `δ`. -/
  nonneg : 0 ≤ δ
  /-- Deterministic norm bound `‖f^δ - f‖ ≤ δ`. -/
  bound : ‖fδ - f‖ ≤ δ

end Lagrangian

section PrimalDual

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The exact dual objective `D(y) := J⋆(-A* y) + ⟪f, y⟫` associated to `min_{A x = f} J(x)`. -/
def exactDual (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f : H₂) (y : H₂) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A y)) +
    (⟪f, y⟫_ℝ : EReal)

theorem exactDual_def (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f y : H₂) :
    exactDual J A f y =
      TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A y)) +
        (⟪f, y⟫_ℝ : EReal) := rfl

/-- The inexact dual objective `D_δ(y) := J⋆(-A* y) + ⟪f^δ, y⟫` for noisy observations `f^δ`. -/
def inexactDual (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (fδ : H₂) (y : H₂) : EReal :=
  exactDual J A fδ y

theorem inexactDual_def (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (fδ y : H₂) :
    inexactDual J A fδ y =
      TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A y)) +
        (⟪fδ, y⟫_ℝ : EReal) := rfl

/-- A pair `(xbar, ybar) ∈ H₁ × H₂` is a primal–dual solution satisfying the KKT optimality
conditions `-A* ybar ∈ ∂J(xbar)` and `A xbar = f`. -/
structure IsPrimalDualSol (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (f : H₂)
    (xbar : H₁) (ybar : H₂) : Prop where
  /-- Dual feasibility / subgradient optimality `-A* ybar ∈ ∂J(xbar)`. -/
  subgrad : -(ContinuousLinearMap.adjoint A ybar) ∈ TauCeti.subdifferential (innerₗ H₁) J xbar
  /-- Primal linear feasibility `A xbar = f`. -/
  feasible : A xbar = f

/-- Chain-rule qualification condition `∂[J⋆(-A* ·)](y) = -A (∂J⋆(-A* y))` for all `y ∈ H₂`. -/
def HasDualChainRule (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) : Prop :=
  ∀ y : H₂,
    TauCeti.subdifferential (innerₗ H₂)
        (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A z))) y =
      (fun x ↦ -(A x)) ''
        TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
          (-(ContinuousLinearMap.adjoint A y))

theorem hasDualChainRule_def (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) :
    HasDualChainRule J A ↔
      ∀ y : H₂,
        TauCeti.subdifferential (innerₗ H₂)
            (fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A z)))
            y =
          (fun x ↦ -(A x)) ''
            TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
              (-(ContinuousLinearMap.adjoint A y)) := Iff.rfl

/-- A global coupled primal–dual trajectory `(x, y)` on `[0, +∞)` solving the dual subgradient
flow system `x(t) ∈ ∂J⋆(-A* y(t))`, `y'(t) = A x(t) - f^δ` a.e. with Lipschitz dual curve `y` and
locally Bochner-integrable primal curve `x`. -/
structure IsDualSubgradientFlowSol (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (fδ : H₂)
    (x : ℝ → H₁) (y : ℝ → H₂) : Prop where
  /-- `y` is Lipschitz continuous on `[0, +∞)`. -/
  lipschitz_y : ∃ L : NNReal, LipschitzOnWith L y (Ici (0 : ℝ))
  /-- Primal inclusion `x(t) ∈ ∂J⋆(-A* y(t))` for every `t ≥ 0`. -/
  primal_mem : ∀ t : ℝ, 0 ≤ t →
    x t ∈ TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) J)
      (-(ContinuousLinearMap.adjoint A (y t)))
  /-- Uniform bound on the dual flow velocity `‖A x(t) - f^δ‖` on `[0, +∞)`. -/
  bounded_vel : ∃ M : NNReal, ∀ t : ℝ, 0 ≤ t → ‖A (x t) - fδ‖ ≤ M
  /-- Local Bochner integrability of the primal trajectory `x` on every `[0, T]`. -/
  integrable_x : ∀ T : ℝ, 0 ≤ T → IntegrableOn x (Icc 0 T) volume
  /-- Dual velocity equation `y'(t) = A x(t) - f^δ` almost everywhere on `(0, +∞)`. -/
  ae_hasDerivAt_y : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt y (A (x t) - fδ) t

/-- A pair `(u, v) ∈ H₁ × H₂` on the Tikhonov regularization path at parameter `s > 0`:
`0 ∈ ∂J(u) + s A*(A u - f^δ)` and `v = A u - f^δ`. -/
structure IsTikhonovPath (J : H₁ → EReal) (A : H₁ →L[ℝ] H₂) (fδ : H₂)
    (s : ℝ) (u : H₁) (v : H₂) : Prop where
  /-- Positivity of the Tikhonov parameter `s`. -/
  s_pos : 0 < s
  /-- First-order optimality inclusion `-s A*(A u - f^δ) ∈ ∂J(u)`. -/
  optimality : -(s • ContinuousLinearMap.adjoint A (A u - fδ)) ∈
    TauCeti.subdifferential (innerₗ H₁) J u
  /-- Dual residual definition `v = A u - f^δ`. -/
  residual_eq : v = A u - fδ

end PrimalDual

section TailAverage

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tail-averaged primal trajectory `x̂(t) := (2 / t) • ∫ s in (t / 2)..t, x(s)` for `t > 0`. -/
def tailAvg (x : ℝ → E) (t : ℝ) : E :=
  (2 / t) • ∫ s in (t / 2)..t, x s

theorem tailAvg_def (x : ℝ → E) (t : ℝ) :
    tailAvg x t = (2 / t) • ∫ s in (t / 2)..t, x s := rfl

end TailAverage

end Papers.arxiv_2305_06682
