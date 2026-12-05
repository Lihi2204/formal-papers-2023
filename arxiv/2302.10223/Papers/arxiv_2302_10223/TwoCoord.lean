module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carl Leake, "The Theory of Functional Connections on Vector Spaces", arXiv:2302.10223 (2023-02-20),
https://arxiv.org/abs/2302.10223. Original paper copyright (c) 2023 Carl Leake, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.PointConstraint

/-!
# Two-Coordinate Theory of Functional Connections Specialization (`A₁ × A₂ → V`)

This module specializes Section 3 of Carl Leake, *The Theory of Functional Connections on Vector
Spaces* (`arXiv:2302.10223`), to two-coordinate product domains `A₁ × A₂` mapping into a module or
vector space `V` over a commutative ring or field `F`.

Composing univariate steps along the two coordinates produces
`Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith` (ring-level, parameterized by right inverses
`α₁`, `α₂`) and `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr` (field-level, inverting the
scalar support matrices). We establish the explicit tensor-sum expansion, simultaneous constraint
satisfaction, solution reproduction, idempotence, affine-subspace parametrization, and automatic
discharge of scalar compatibility and Fubini commutation for `Finsupp` point-evaluation weights.

## Main declarations

- Ring-level two-coordinate constrained expression (`A₁ × A₂ → V`):
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_def`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_eq_twoCoordWith`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_eq_expanded`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_reproduces`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_idempotent`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_parametrizes`.
- Field-level two-coordinate constrained expression (`A₁ × A₂ → V`):
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_def`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_eq_twoCoord`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_eq_with`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_eq_expanded`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_reproduces`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_idempotent`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_parametrizes`.
- Finite-support point-evaluation constraints on `A₁ × A₂ → V`:
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_pointConstraint_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_pointConstraint_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_pointConstraint_parametrizes`.

## Source correspondence

From `main.tex` (`arXiv:2302.10223`, Section 3, lines 95–107,
specialized to `n = 2` orthogonal input types `A₁` and `A₂`):

- Recursive two-coordinate constrained expressions, tensor-sum expansion, simultaneous satisfaction,
  reproduction, idempotence, and affine-subspace parametrization:
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_eq_expanded`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_eq_expanded`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_reproduces`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_idempotent`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_parametrizes`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith_pointConstraint_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_pointConstraint_satisfies_all`,
  `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr_pointConstraint_parametrizes`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223

section TwoCoordConstrainedExprWith

section CommRing

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- Two-coordinate TFC constrained expression `u(p, g) = {}^{(2)}u(p, {}^{(1)}u(\cdot, g))` on
`A₁ × A₂ → V` over a commutative ring `F` and `F`-module `V`, parameterized by explicit right
inverses `α₁` and `α₂` of the coordinate-1 and coordinate-2 scalar support matrices. -/
def twoCoordConstrainedExprWith [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F)
    (p : A₁ × A₂) (g : A₁ × A₂ → V) : V :=
  FunctionalConnections.twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g p

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith` in terms
of `FunctionalConnections.twoCoordWith`. -/
theorem twoCoordConstrainedExprWith_def [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F)
    (p : A₁ × A₂) (g : A₁ × A₂ → V) :
    twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g =
      FunctionalConnections.twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g p :=
  rfl

/-- As a function of `p : A₁ × A₂` for fixed `g`,
`Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith` coincides with
`FunctionalConnections.twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g`. -/
theorem twoCoordConstrainedExprWith_eq_twoCoordWith [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F)
    (g : A₁ × A₂ → V) :
    (fun p ↦ twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g) =
      FunctionalConnections.twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g :=
  rfl

/-- **Tensor-sum expansion of `twoCoordConstrainedExprWith`**: expands `u((x, y), g)` into
`g(x, y)` plus the two univariate defect sums minus the mixed cross-term double sum. -/
theorem twoCoordConstrainedExprWith_eq_expanded [Fintype ι₁] [Fintype ι₂]
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F) (α₁ : Matrix ι₁ ι₁ F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (α₂ : Matrix ι₂ ι₂ F)
    (g : A₁ × A₂ → V) (x : A₁) (y : A₂) :
    twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ (x, y) g =
      g (x, y) +
        (∑ i : ι₁, FunctionalConnections.switchingFun s₁ α₁ i x •
          (κ₁ i y - C₁ i (fun s ↦ g (s, y)))) +
        (∑ j : ι₂, FunctionalConnections.switchingFun s₂ α₂ j y •
          (κ₂ j x - C₂ j (fun t ↦ g (x, t)))) -
        ∑ i : ι₁, ∑ j : ι₂,
          (FunctionalConnections.switchingFun s₁ α₁ i x *
            FunctionalConnections.switchingFun s₂ α₂ j y) •
            (C₂ j (κ₁ i) - C₂ j (fun t ↦ C₁ i (fun s ↦ g (s, t)))) := by
  rw [twoCoordConstrainedExprWith_def]
  exact FunctionalConnections.twoCoordWith_eq_expanded C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ g x y

/-- **Two-coordinate solution reproduction over a commutative ring**: if `g` already satisfies
all coordinate-1 and coordinate-2 slice constraints, `twoCoordConstrainedExprWith` reproduces `g`
unchanged. -/
theorem twoCoordConstrainedExprWith_reproduces [Fintype ι₁] [Fintype ι₂]
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}
    {g : A₁ × A₂ → V}
    (hg₁ : ∀ i, FunctionalConnections.sliceOne (C₁ i) g = κ₁ i)
    (hg₂ : ∀ j, FunctionalConnections.sliceTwo (C₂ j) g = κ₂ j) :
    (fun p ↦ twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g) = g := by
  rw [twoCoordConstrainedExprWith_eq_twoCoordWith]
  exact FunctionalConnections.twoCoordWith_eq_self hg₁ hg₂

end CommRing

section Decidable

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- **Ring-level simultaneous two-coordinate constraint satisfaction**: under scalar compatibility,
right-invertible support matrices, Fubini commutation on `g`, and boundary compatibility,
`twoCoordConstrainedExprWith` satisfies all coordinate-1 and coordinate-2 slice constraints. -/
theorem twoCoordConstrainedExprWith_satisfies_all [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
    {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
    {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hα₁ : FunctionalConnections.supportMatrix C_F₁ s₁ * α₁ = 1)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hα₂ : FunctionalConnections.supportMatrix C_F₂ s₂ * α₂ = 1)
    {g : A₁ × A₂ → V}
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    (∀ i, FunctionalConnections.sliceOne (C₁ i)
        (fun p ↦ twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g) = κ₁ i) ∧
      (∀ j, FunctionalConnections.sliceTwo (C₂ j)
        (fun p ↦ twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g) = κ₂ j) := by
  rw [twoCoordConstrainedExprWith_eq_twoCoordWith]
  exact ⟨FunctionalConnections.apply_twoCoordWith_left hcompat₁ hα₁ hcomm hbdry,
    FunctionalConnections.apply_twoCoordWith_right C₁ κ₁ s₁ α₁ hcompat₂ hα₂ g⟩

/-- **Idempotence of `twoCoordConstrainedExprWith`**. -/
theorem twoCoordConstrainedExprWith_idempotent [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
    {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
    {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hα₁ : FunctionalConnections.supportMatrix C_F₁ s₁ * α₁ = 1)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hα₂ : FunctionalConnections.supportMatrix C_F₂ s₂ * α₂ = 1)
    {g : A₁ × A₂ → V}
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) (p : A₁ × A₂) :
    twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p
        (fun q ↦ twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ q g) =
      twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g := by
  rw [twoCoordConstrainedExprWith_def, twoCoordConstrainedExprWith_eq_twoCoordWith]
  exact congrFun
    (FunctionalConnections.twoCoordWith_idempotent hcompat₁ hα₁ hcompat₂ hα₂ hcomm hbdry) p

/-- **Ring-level affine-subspace parametrization for two-coordinate TFC**. -/
theorem twoCoordConstrainedExprWith_parametrizes [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
    {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
    {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hα₁ : FunctionalConnections.supportMatrix C_F₁ s₁ * α₁ = 1)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hα₂ : FunctionalConnections.supportMatrix C_F₂ s₂ * α₂ = 1)
    (hcomm : ∀ (g : A₁ × A₂ → V) i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    {u : A₁ × A₂ → V |
        (∀ i, FunctionalConnections.sliceOne (C₁ i) u = κ₁ i) ∧
          (∀ j, FunctionalConnections.sliceTwo (C₂ j) u = κ₂ j)} =
      Set.range (fun g p ↦ twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g) := by
  have hfun : (fun g p ↦ twoCoordConstrainedExprWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g) =
      FunctionalConnections.twoCoordWith C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ := by
    ext g p
    exact twoCoordConstrainedExprWith_def C₁ κ₁ s₁ α₁ C₂ κ₂ s₂ α₂ p g
  rw [hfun]
  exact (FunctionalConnections.range_twoCoordWith_eq hcompat₁ hα₁ hcompat₂ hα₂ hcomm hbdry).symm

end Decidable

end TwoCoordConstrainedExprWith

section TwoCoordConstrainedExpr

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable [Field F] [AddCommGroup V] [Module F V]

/-- Two-coordinate TFC constrained expression on `A₁ × A₂ → V` over a field `F` and `F`-vector
space `V`, inverting both coordinate scalar support matrices. -/
noncomputable def twoCoordConstrainedExpr
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (p : A₁ × A₂) (g : A₁ × A₂ → V) : V :=
  FunctionalConnections.twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g p

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr` in terms of
`FunctionalConnections.twoCoord`. -/
theorem twoCoordConstrainedExpr_def
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (p : A₁ × A₂) (g : A₁ × A₂ → V) :
    twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g =
      FunctionalConnections.twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g p :=
  rfl

/-- As a function of `p : A₁ × A₂` for fixed `g`,
`Papers.«arxiv-2302.10223».twoCoordConstrainedExpr` coincides with
`FunctionalConnections.twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g`. -/
theorem twoCoordConstrainedExpr_eq_twoCoord
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (g : A₁ × A₂ → V) :
    (fun p ↦ twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g) =
      FunctionalConnections.twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ g :=
  rfl

/-- `Papers.«arxiv-2302.10223».twoCoordConstrainedExpr` specializes
`Papers.«arxiv-2302.10223».twoCoordConstrainedExprWith` to the inverse support matrices. -/
theorem twoCoordConstrainedExpr_eq_with
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (p : A₁ × A₂) (g : A₁ × A₂ → V) :
    twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g =
      twoCoordConstrainedExprWith C₁ κ₁ s₁ (FunctionalConnections.supportMatrix C_F₁ s₁)⁻¹
        C₂ κ₂ s₂ (FunctionalConnections.supportMatrix C_F₂ s₂)⁻¹ p g := by
  rw [twoCoordConstrainedExpr_def, FunctionalConnections.twoCoord_apply,
    twoCoordConstrainedExprWith_def]

/-- **Tensor-sum expansion of `twoCoordConstrainedExpr`**. -/
theorem twoCoordConstrainedExpr_eq_expanded
    (C₁ : ι₁ → (A₁ → V) →ₗ[F] V) (C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F)
    (κ₁ : ι₁ → A₂ → V) (s₁ : ι₁ → A₁ → F)
    (C₂ : ι₂ → (A₂ → V) →ₗ[F] V) (C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F)
    (κ₂ : ι₂ → A₁ → V) (s₂ : ι₂ → A₂ → F) (g : A₁ × A₂ → V) (x : A₁) (y : A₂) :
    twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ (x, y) g =
      g (x, y) +
        (∑ i : ι₁,
          FunctionalConnections.switchingFun s₁ (FunctionalConnections.supportMatrix C_F₁ s₁)⁻¹
            i x • (κ₁ i y - C₁ i (fun s ↦ g (s, y)))) +
        (∑ j : ι₂,
          FunctionalConnections.switchingFun s₂ (FunctionalConnections.supportMatrix C_F₂ s₂)⁻¹
            j y • (κ₂ j x - C₂ j (fun t ↦ g (x, t)))) -
        ∑ i : ι₁, ∑ j : ι₂,
          (FunctionalConnections.switchingFun s₁ (FunctionalConnections.supportMatrix C_F₁ s₁)⁻¹
              i x *
            FunctionalConnections.switchingFun s₂ (FunctionalConnections.supportMatrix C_F₂ s₂)⁻¹
              j y) •
            (C₂ j (κ₁ i) - C₂ j (fun t ↦ C₁ i (fun s ↦ g (s, t)))) := by
  rw [twoCoordConstrainedExpr_eq_with]
  exact twoCoordConstrainedExprWith_eq_expanded C₁ κ₁ s₁
    (FunctionalConnections.supportMatrix C_F₁ s₁)⁻¹ C₂ κ₂ s₂
    (FunctionalConnections.supportMatrix C_F₂ s₂)⁻¹ g x y

/-- **Simultaneous two-coordinate constraint satisfaction over a field**: under scalar-action
compatibility, nonsingular scalar support matrices, Fubini commutation on `g`, and boundary
compatibility, `twoCoordConstrainedExpr` simultaneously satisfies all coordinate-1 and coordinate-2
slice constraints. -/
theorem twoCoordConstrainedExpr_satisfies_all
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
    {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
    {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hdet₁ : (FunctionalConnections.supportMatrix C_F₁ s₁).det ≠ 0)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hdet₂ : (FunctionalConnections.supportMatrix C_F₂ s₂).det ≠ 0)
    {g : A₁ × A₂ → V}
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    (∀ i, FunctionalConnections.sliceOne (C₁ i)
        (fun p ↦ twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g) = κ₁ i) ∧
      (∀ j, FunctionalConnections.sliceTwo (C₂ j)
        (fun p ↦ twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g) = κ₂ j) := by
  rw [twoCoordConstrainedExpr_eq_twoCoord]
  exact ⟨FunctionalConnections.apply_twoCoord_left hcompat₁ hdet₁ hcomm hbdry,
    FunctionalConnections.apply_twoCoord_right C₁ C_F₁ κ₁ s₁ hcompat₂ hdet₂ g⟩

/-- **Two-coordinate solution reproduction over a field**. -/
theorem twoCoordConstrainedExpr_reproduces
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
    {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
    {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {g : A₁ × A₂ → V}
    (hg₁ : ∀ i, FunctionalConnections.sliceOne (C₁ i) g = κ₁ i)
    (hg₂ : ∀ j, FunctionalConnections.sliceTwo (C₂ j) g = κ₂ j) :
    (fun p ↦ twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g) = g := by
  rw [twoCoordConstrainedExpr_eq_twoCoord]
  exact FunctionalConnections.twoCoord_eq_self hg₁ hg₂

/-- **Idempotence of `twoCoordConstrainedExpr`** over a field. -/
theorem twoCoordConstrainedExpr_idempotent
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
    {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
    {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hdet₁ : (FunctionalConnections.supportMatrix C_F₁ s₁).det ≠ 0)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hdet₂ : (FunctionalConnections.supportMatrix C_F₂ s₂).det ≠ 0)
    {g : A₁ × A₂ → V}
    (hcomm : ∀ i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) (p : A₁ × A₂) :
    twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p
        (fun q ↦ twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ q g) =
      twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g := by
  rw [twoCoordConstrainedExpr_def, twoCoordConstrainedExpr_eq_twoCoord]
  exact congrFun
    (FunctionalConnections.twoCoord_idempotent hcompat₁ hdet₁ hcompat₂ hdet₂ hcomm hbdry) p

/-- **Affine-subspace parametrization for two-coordinate TFC** over a field. -/
theorem twoCoordConstrainedExpr_parametrizes
    {C₁ : ι₁ → (A₁ → V) →ₗ[F] V} {C_F₁ : ι₁ → (A₁ → F) →ₗ[F] F}
    {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F}
    {C₂ : ι₂ → (A₂ → V) →ₗ[F] V} {C_F₂ : ι₂ → (A₂ → F) →ₗ[F] F}
    {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hcompat₁ : ∀ i (f : A₁ → F) (v : V), C₁ i (fun x ↦ f x • v) = C_F₁ i f • v)
    (hdet₁ : (FunctionalConnections.supportMatrix C_F₁ s₁).det ≠ 0)
    (hcompat₂ : ∀ j (f : A₂ → F) (v : V), C₂ j (fun y ↦ f y • v) = C_F₂ j f • v)
    (hdet₂ : (FunctionalConnections.supportMatrix C_F₂ s₂).det ≠ 0)
    (hcomm : ∀ (g : A₁ × A₂ → V) i j, C₂ j (fun y ↦ C₁ i (fun x ↦ g (x, y))) =
      C₁ i (fun x ↦ C₂ j (fun y ↦ g (x, y))))
    (hbdry : ∀ i j, C₂ j (κ₁ i) = C₁ i (κ₂ j)) :
    {u : A₁ × A₂ → V |
        (∀ i, FunctionalConnections.sliceOne (C₁ i) u = κ₁ i) ∧
          (∀ j, FunctionalConnections.sliceTwo (C₂ j) u = κ₂ j)} =
      Set.range (fun g p ↦ twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g) := by
  have hfun : (fun g p ↦ twoCoordConstrainedExpr C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g) =
      FunctionalConnections.twoCoord C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ := by
    ext g p
    exact twoCoordConstrainedExpr_def C₁ C_F₁ κ₁ s₁ C₂ C_F₂ κ₂ s₂ p g
  rw [hfun]
  exact (FunctionalConnections.range_twoCoord_eq hcompat₁ hdet₁ hcompat₂ hdet₂ hcomm hbdry).symm

end TwoCoordConstrainedExpr

section PointConstraint

section TwoCoordRing

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable [CommRing F] [AddCommGroup V] [Module F V]

/-- **Ring-level two-coordinate point-constraint satisfaction**: discharges scalar compatibility and
Fubini commutation automatically for `Finsupp` weights `w₁` and `w₂`. -/
theorem twoCoordConstrainedExprWith_pointConstraint_satisfies_all
    {w₁ : ι₁ → A₁ →₀ F} {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F} {α₁ : Matrix ι₁ ι₁ F}
    {w₂ : ι₂ → A₂ →₀ F} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F} {α₂ : Matrix ι₂ ι₂ F}
    (hα₁ : FunctionalConnections.supportMatrix
      (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) s₁ * α₁ = 1)
    (hα₂ : FunctionalConnections.supportMatrix
      (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) s₂ * α₂ = 1)
    (hbdry : ∀ i j, FunctionalConnections.pointConstraint (w₂ j) (κ₁ i) =
      FunctionalConnections.pointConstraint (w₁ i) (κ₂ j))
    (g : A₁ × A₂ → V) :
    (∀ i, FunctionalConnections.sliceOne (FunctionalConnections.pointConstraint (w₁ i))
        (fun p ↦ twoCoordConstrainedExprWith
          (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) κ₁ s₁ α₁
          (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) κ₂ s₂ α₂ p g) = κ₁ i) ∧
      (∀ j, FunctionalConnections.sliceTwo (FunctionalConnections.pointConstraint (w₂ j))
        (fun p ↦ twoCoordConstrainedExprWith
          (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) κ₁ s₁ α₁
          (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) κ₂ s₂ α₂ p g) = κ₂ j) :=
  twoCoordConstrainedExprWith_satisfies_all
    (fun i f v ↦ FunctionalConnections.pointConstraint_smul_const (w₁ i) f v) hα₁
    (fun j f v ↦ FunctionalConnections.pointConstraint_smul_const (w₂ j) f v) hα₂
    (fun i j ↦ FunctionalConnections.pointConstraint_prod_comm (w₂ j) (w₁ i)
      (fun q : A₂ × A₁ ↦ g (q.2, q.1)))
    hbdry

end TwoCoordRing

section TwoCoordField

variable {ι₁ ι₂ A₁ A₂ F V : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
variable [Field F] [AddCommGroup V] [Module F V]

/-- **Two-coordinate point-constraint satisfaction**: for finitely supported point-evaluation
weights `w₁ : ι₁ → A₁ →₀ F` and `w₂ : ι₂ → A₂ →₀ F` on arbitrary types `A₁` and `A₂`, scalar
compatibility and Fubini commutation are discharged automatically, so nonsingular support matrices
and boundary compatibility suffice for `twoCoordConstrainedExpr` to satisfy all constraints. -/
theorem twoCoordConstrainedExpr_pointConstraint_satisfies_all
    {w₁ : ι₁ → A₁ →₀ F} {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F}
    {w₂ : ι₂ → A₂ →₀ F} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hdet₁ : (FunctionalConnections.supportMatrix
      (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) s₁).det ≠ 0)
    (hdet₂ : (FunctionalConnections.supportMatrix
      (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) s₂).det ≠ 0)
    (hbdry : ∀ i j, FunctionalConnections.pointConstraint (w₂ j) (κ₁ i) =
      FunctionalConnections.pointConstraint (w₁ i) (κ₂ j))
    (g : A₁ × A₂ → V) :
    (∀ i, FunctionalConnections.sliceOne (FunctionalConnections.pointConstraint (w₁ i))
        (fun p ↦ twoCoordConstrainedExpr
          (fun i ↦ FunctionalConnections.pointConstraint (w₁ i))
          (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) κ₁ s₁
          (fun j ↦ FunctionalConnections.pointConstraint (w₂ j))
          (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) κ₂ s₂ p g) = κ₁ i) ∧
      (∀ j, FunctionalConnections.sliceTwo (FunctionalConnections.pointConstraint (w₂ j))
        (fun p ↦ twoCoordConstrainedExpr
          (fun i ↦ FunctionalConnections.pointConstraint (w₁ i))
          (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) κ₁ s₁
          (fun j ↦ FunctionalConnections.pointConstraint (w₂ j))
          (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) κ₂ s₂ p g) = κ₂ j) := by
  rw [twoCoordConstrainedExpr_eq_twoCoord]
  exact ⟨FunctionalConnections.apply_twoCoord_pointConstraint_left hdet₁ hbdry g,
    FunctionalConnections.apply_twoCoord_pointConstraint_right w₁ κ₁ s₁ hdet₂ g⟩

/-- **Affine-subspace parametrization for two-coordinate `Finsupp` point constraints**. -/
theorem twoCoordConstrainedExpr_pointConstraint_parametrizes
    {w₁ : ι₁ → A₁ →₀ F} {κ₁ : ι₁ → A₂ → V} {s₁ : ι₁ → A₁ → F}
    {w₂ : ι₂ → A₂ →₀ F} {κ₂ : ι₂ → A₁ → V} {s₂ : ι₂ → A₂ → F}
    (hdet₁ : (FunctionalConnections.supportMatrix
      (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) s₁).det ≠ 0)
    (hdet₂ : (FunctionalConnections.supportMatrix
      (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) s₂).det ≠ 0)
    (hbdry : ∀ i j, FunctionalConnections.pointConstraint (w₂ j) (κ₁ i) =
      FunctionalConnections.pointConstraint (w₁ i) (κ₂ j)) :
    {u : A₁ × A₂ → V |
        (∀ i, FunctionalConnections.sliceOne (FunctionalConnections.pointConstraint (w₁ i)) u =
            κ₁ i) ∧
          (∀ j, FunctionalConnections.sliceTwo (FunctionalConnections.pointConstraint (w₂ j)) u =
            κ₂ j)} =
      Set.range (fun g p ↦ twoCoordConstrainedExpr
        (fun i ↦ FunctionalConnections.pointConstraint (w₁ i))
        (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) κ₁ s₁
        (fun j ↦ FunctionalConnections.pointConstraint (w₂ j))
        (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) κ₂ s₂ p g) := by
  have hfun :
      (fun g p ↦ twoCoordConstrainedExpr
        (fun i ↦ FunctionalConnections.pointConstraint (w₁ i))
        (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) κ₁ s₁
        (fun j ↦ FunctionalConnections.pointConstraint (w₂ j))
        (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) κ₂ s₂ p g) =
      FunctionalConnections.twoCoord
        (fun i ↦ FunctionalConnections.pointConstraint (w₁ i))
        (fun i ↦ FunctionalConnections.pointConstraint (w₁ i)) κ₁ s₁
        (fun j ↦ FunctionalConnections.pointConstraint (w₂ j))
        (fun j ↦ FunctionalConnections.pointConstraint (w₂ j)) κ₂ s₂ := by
    ext g p
    exact twoCoordConstrainedExpr_def _ _ _ _ _ _ _ _ p g
  rw [hfun]
  exact (FunctionalConnections.range_twoCoord_pointConstraint_eq hdet₁ hdet₂ hbdry).symm

end TwoCoordField

end PointConstraint

end Papers.arxiv_2302_10223

end
