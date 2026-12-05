module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Leake, "The Theory of Functional
   Connections on Vector Spaces", arXiv:2302.10223 (2023-02-20),
   https://arxiv.org/abs/2302.10223. Original paper copyright (c) 2023 Carl Leake, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.PointConstraint

/-!
# Univariate Theory of Functional Connections on Vector Spaces

This module formalizes Sections 1 and 2 of Carl Leake, *The Theory of Functional Connections on
Vector Spaces* (`arXiv:2302.10223`), establishing the univariate Theory of Functional Connections
(TFC) constrained-expression algorithm for functions `g : A → V` from a completely unconstrained
input type `A` into a vector space (or module) `V` over a scalar field (or commutative ring) `F`.

Given linear constraint operators `C : ι → (A → V) →ₗ[F] V` with scalar counterparts
`C_F : ι → (A → F) →ₗ[F] F`, target vectors `κ : ι → V`, and scalar support functions
`s : ι → A → F`, the four-step univariate TFC algorithm constructs:

1. **Projection functions** `Papers.«arxiv-2302.10223».projectionFn` of signature
   `A → (A → V) → V` given by `ρ_i(x, g) = κ_i - C_i(g)`.
2. **Support functions** `s : ι → A → F` assembling `FunctionalConnections.supportMatrix C_F s`.
3. **Switching functions** `Papers.«arxiv-2302.10223».switchingFn` (and field-level
   `Papers.«arxiv-2302.10223».switchingFnInv`) of signature `A → F` given by
   `φ_i(x) = ∑ j, s_j(x) * α_{j i}`.
4. **Constrained expressions** `Papers.«arxiv-2302.10223».univariateConstrainedExprWith` (over
   any `[CommRing F]` and `F`-module `V` given a right inverse `α` of the support matrix,
   formalizing the observation that multiplicative inversion is used solely when inverting the
   scalar support matrix) and `Papers.«arxiv-2302.10223».univariateConstrainedExpr` (over any
   `[Field F]` and `F`-vector space `V` using `(FunctionalConnections.supportMatrix C_F s)⁻¹`) of
   signature `A → (A → V) → V` given by `u(x, g) = g(x) + ∑ i, φ_i(x) • ρ_i(x, g)`.

## Main declarations

- Step 1 projection functions (`A → (A → V) → V`):
  `Papers.«arxiv-2302.10223».projectionFn`,
  `Papers.«arxiv-2302.10223».projectionFn_def`,
  `Papers.«arxiv-2302.10223».projectionFn_apply`,
  `Papers.«arxiv-2302.10223».projectionFn_eq_zero_of_apply_eq`.
- Step 3 switching functions (`A → F`):
  `Papers.«arxiv-2302.10223».switchingFn`,
  `Papers.«arxiv-2302.10223».switchingFn_def`,
  `Papers.«arxiv-2302.10223».switchingFn_apply`,
  `Papers.«arxiv-2302.10223».apply_switchingFn`,
  `Papers.«arxiv-2302.10223».switchingFnInv`,
  `Papers.«arxiv-2302.10223».switchingFnInv_def`,
  `Papers.«arxiv-2302.10223».switchingFnInv_eq_switchingFun`,
  `Papers.«arxiv-2302.10223».switchingFnInv_apply`,
  `Papers.«arxiv-2302.10223».apply_switchingFnInv`.
- Step 4 ring-level univariate constrained expression (`A → (A → V) → V`):
  `Papers.«arxiv-2302.10223».univariateConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExprWith_def`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExprWith_eq_univariateWith`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExprWith_apply`,
  `Papers.«arxiv-2302.10223».univariateWith_reproduces_solution`,
  `Papers.«arxiv-2302.10223».univariateWith_satisfies_constraints`,
  `Papers.«arxiv-2302.10223».univariateWith_idempotent`,
  `Papers.«arxiv-2302.10223».univariateWith_parametrizes_constrained_space`,
  `Papers.«arxiv-2302.10223».map_univariateConstrainedExprWith`.
- Step 4 field-level univariate constrained expression (`A → (A → V) → V`):
  `Papers.«arxiv-2302.10223».univariateConstrainedExpr`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExpr_def`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExpr_eq_univariate`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExpr_eq_with`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExpr_apply`,
  `Papers.«arxiv-2302.10223».univariate_reproduces_solution`,
  `Papers.«arxiv-2302.10223».univariate_satisfies_constraints`,
  `Papers.«arxiv-2302.10223».univariate_idempotent`,
  `Papers.«arxiv-2302.10223».univariate_parametrizes_constrained_space`,
  `Papers.«arxiv-2302.10223».map_univariateConstrainedExpr`.
- Finite-support point-evaluation constraints on arbitrary input types `A`:
  `Papers.«arxiv-2302.10223».univariateWith_pointConstraint_satisfies`,
  `Papers.«arxiv-2302.10223».univariate_pointConstraint_satisfies`,
  `Papers.«arxiv-2302.10223».univariate_pointConstraint_parametrizes`.

## Source correspondence

From `main.tex` (`arXiv:2302.10223`, Sections 1–2, lines 55–93):

- Section 1, lines 55 & 79 (isolation of multiplicative inversion to the scalar support matrix, with
  all remaining operations using only module / vector-space axioms on outputs and imposing no
  restriction on the input type `A`):
  `Papers.«arxiv-2302.10223».univariateConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».univariateWith_satisfies_constraints`,
  `Papers.«arxiv-2302.10223».univariateWith_reproduces_solution`,
  `Papers.«arxiv-2302.10223».univariateWith_parametrizes_constrained_space`,
  `Papers.«arxiv-2302.10223».map_univariateConstrainedExprWith`.
- Section 1, lines 58–67 & Section 2, lines 86–88, 91 (constraint system `C_i[u(x)] = κ_i` and Step
  1 projection functions `ρ_i(x, g(x)) = κ_i - C_i[g(x)]` of signature `(A, A ↦ V) ↦ V`):
  `Papers.«arxiv-2302.10223».projectionFn`,
  `Papers.«arxiv-2302.10223».projectionFn_apply`,
  `Papers.«arxiv-2302.10223».projectionFn_eq_zero_of_apply_eq`.
- Section 1, lines 68–72 & Section 2, lines 89–90 (Step 2 support functions `s_i : A → F` and Step
  3 switching functions `φ_i(x) = s_j(x) α_{j i}` of signature `A ↦ F`):
  `Papers.«arxiv-2302.10223».switchingFn`,
  `Papers.«arxiv-2302.10223».apply_switchingFn`,
  `Papers.«arxiv-2302.10223».switchingFnInv`,
  `Papers.«arxiv-2302.10223».apply_switchingFnInv`.
- Section 1, lines 74–76 & Section 2, lines 84–93 (Step 4 univariate constrained expression
  `u(x, g(x)) = g(x) + φ_i(x) ρ_i(x, g(x))` over a vector space `V` over a field `F` with arbitrary
  input type `A`, constraint satisfaction, solution reproduction, and affine-subspace
  parametrization):
  `Papers.«arxiv-2302.10223».univariateConstrainedExpr`,
  `Papers.«arxiv-2302.10223».univariateConstrainedExpr_apply`,
  `Papers.«arxiv-2302.10223».univariate_satisfies_constraints`,
  `Papers.«arxiv-2302.10223».univariate_reproduces_solution`,
  `Papers.«arxiv-2302.10223».univariate_idempotent`,
  `Papers.«arxiv-2302.10223».univariate_parametrizes_constrained_space`,
  `Papers.«arxiv-2302.10223».map_univariateConstrainedExpr`,
  `Papers.«arxiv-2302.10223».univariateWith_pointConstraint_satisfies`,
  `Papers.«arxiv-2302.10223».univariate_pointConstraint_satisfies`,
  `Papers.«arxiv-2302.10223».univariate_pointConstraint_parametrizes`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223

section ProjectionFn

variable {ι A F V : Type*} [Semiring F] [AddCommGroup V] [Module F V]

/-- The univariate TFC Step 1 projection function `ρ_i(x, g) = κ_i - C_i(g)` of signature
`A → (A → V) → V`, measuring the residual of a free function `g : A → V` against linear constraint
operators `C : ι → (A → V) →ₗ[F] V` and target vectors `κ : ι → V`. In the univariate case, the
projection residual is constant in the evaluation point `x : A`. -/
def projectionFn (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (i : ι) : A → (A → V) → V :=
  Function.const A fun g ↦ FunctionalConnections.projection C κ g i

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».projectionFn` in terms of
`FunctionalConnections.projection`. -/
theorem projectionFn_def (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (i : ι) :
    projectionFn C κ i = fun _ g ↦ FunctionalConnections.projection C κ g i :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».projectionFn` as `κ i - C i g`. -/
@[simp, grind =]
theorem projectionFn_apply (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (i : ι) (x : A) (g : A → V) :
    projectionFn C κ i x g = κ i - C i g := by
  simp only [projectionFn_def, FunctionalConnections.projection_apply]

/-- When `g : A → V` satisfies the `i`-th constraint `C i g = κ i`, the Step 1 projection function
`projectionFn C κ i x g` vanishes for every `x : A`. -/
theorem projectionFn_eq_zero_of_apply_eq {C : ι → (A → V) →ₗ[F] V} {κ : ι → V} {i : ι} {g : A → V}
    (h : C i g = κ i) (x : A) :
    projectionFn C κ i x g = 0 := by
  simp only [projectionFn_def, FunctionalConnections.projection_eq_zero_of_apply_eq h]

end ProjectionFn

section SwitchingFn

section Semiring

variable {ι A F : Type*} [Fintype ι] [Semiring F]

/-- The univariate TFC Step 3 switching function `φ_i(x) = ∑ j, s_j(x) * α_{j i}` of signature
`A → F`, built from scalar support functions `s : ι → A → F` and coefficient matrix
`α : Matrix ι ι F`. -/
def switchingFn (s : ι → A → F) (α : Matrix ι ι F) (i : ι) (x : A) : F :=
  FunctionalConnections.switchingFun s α i x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».switchingFn` in terms of
`FunctionalConnections.switchingFun`. -/
theorem switchingFn_def (s : ι → A → F) (α : Matrix ι ι F) (i : ι) :
    switchingFn s α i = FunctionalConnections.switchingFun s α i :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».switchingFn`. -/
@[simp, grind =]
theorem switchingFn_apply (s : ι → A → F) (α : Matrix ι ι F) (i : ι) (x : A) :
    switchingFn s α i x = ∑ j : ι, s j x * α j i := by
  rw [switchingFn_def, FunctionalConnections.switchingFun_apply]

end Semiring

section CommRing

variable {ι A F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]

/-- **Kronecker delta property of `switchingFn`**: over a commutative ring `F`, if `α` is a right
inverse of `FunctionalConnections.supportMatrix C_F s`, then `C_F l (switchingFn s α i)` equals `1`
for `l = i` and `0` otherwise. -/
theorem apply_switchingFn {C_F : ι → (A → F) →ₗ[F] F} {s : ι → A → F} {α : Matrix ι ι F}
    (hα : FunctionalConnections.supportMatrix C_F s * α = 1) (l i : ι) :
    C_F l (switchingFn s α i) = if l = i then 1 else 0 := by
  rw [switchingFn_def]
  exact FunctionalConnections.apply_switchingFun hα l i

end CommRing

section Field

variable {ι A F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- The univariate TFC Step 3 switching function over a field `F`, defined using the inverse
`(FunctionalConnections.supportMatrix C_F s)⁻¹` of the scalar support matrix. -/
noncomputable def switchingFnInv (C_F : ι → (A → F) →ₗ[F] F) (s : ι → A → F) (i : ι) (x : A) :
    F :=
  FunctionalConnections.switchingFun s (FunctionalConnections.supportMatrix C_F s)⁻¹ i x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».switchingFnInv` in terms of
`Papers.«arxiv-2302.10223».switchingFn`. -/
theorem switchingFnInv_def (C_F : ι → (A → F) →ₗ[F] F) (s : ι → A → F) (i : ι) :
    switchingFnInv C_F s i = switchingFn s (FunctionalConnections.supportMatrix C_F s)⁻¹ i :=
  rfl

/-- Definitional equality between `Papers.«arxiv-2302.10223».switchingFnInv` and
`FunctionalConnections.switchingFun` with `(FunctionalConnections.supportMatrix C_F s)⁻¹`. -/
theorem switchingFnInv_eq_switchingFun (C_F : ι → (A → F) →ₗ[F] F) (s : ι → A → F) (i : ι) :
    switchingFnInv C_F s i =
      FunctionalConnections.switchingFun s (FunctionalConnections.supportMatrix C_F s)⁻¹ i :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».switchingFnInv`. -/
@[simp, grind =]
theorem switchingFnInv_apply (C_F : ι → (A → F) →ₗ[F] F) (s : ι → A → F) (i : ι) (x : A) :
    switchingFnInv C_F s i x =
      ∑ j : ι, s j x * (FunctionalConnections.supportMatrix C_F s)⁻¹ j i := by
  rw [switchingFnInv_def, switchingFn_apply]

/-- **Kronecker delta property of `switchingFnInv`**: over a field `F`, if the scalar support matrix
has nonzero determinant, then `C_F l (switchingFnInv C_F s i)` equals `1` for `l = i` and `0`
otherwise. -/
theorem apply_switchingFnInv {C_F : ι → (A → F) →ₗ[F] F} {s : ι → A → F}
    (hdet : (FunctionalConnections.supportMatrix C_F s).det ≠ 0) (l i : ι) :
    C_F l (switchingFnInv C_F s i) = if l = i then 1 else 0 := by
  rw [switchingFnInv_eq_switchingFun]
  exact FunctionalConnections.apply_switchingFun_inv hdet l i

end Field

end SwitchingFn

section UnivariateConstrainedExprWith

section CommRing

variable {ι A F V : Type*} [Fintype ι] [CommRing F] [AddCommGroup V] [Module F V]

/-- The univariate TFC Step 4 constrained expression `u(x, g) = g(x) + ∑ i, φ_i(x) • ρ_i(x, g)` of
signature `A → (A → V) → V` over a commutative ring `F` and `F`-module `V`, parameterized by an
explicit matrix `α : Matrix ι ι F`. Once `α` is supplied, evaluating the constrained expression
requires no multiplicative inverses in `F` and imposes no structure on the input type `A`. -/
def univariateConstrainedExprWith (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (s : ι → A → F)
    (α : Matrix ι ι F) (x : A) (g : A → V) : V :=
  FunctionalConnections.univariateWith C κ s α g x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».univariateConstrainedExprWith` in
terms of `FunctionalConnections.univariateWith`. -/
theorem univariateConstrainedExprWith_def (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (s : ι → A → F)
    (α : Matrix ι ι F) (x : A) (g : A → V) :
    univariateConstrainedExprWith C κ s α x g =
      FunctionalConnections.univariateWith C κ s α g x :=
  rfl

/-- As a function of `x : A` for fixed `g : A → V`,
`Papers.«arxiv-2302.10223».univariateConstrainedExprWith` coincides with
`FunctionalConnections.univariateWith C κ s α g`. -/
theorem univariateConstrainedExprWith_eq_univariateWith (C : ι → (A → V) →ₗ[F] V) (κ : ι → V)
    (s : ι → A → F) (α : Matrix ι ι F) (g : A → V) :
    (fun x ↦ univariateConstrainedExprWith C κ s α x g) =
      FunctionalConnections.univariateWith C κ s α g :=
  rfl

/-- Step 4 expansion of `Papers.«arxiv-2302.10223».univariateConstrainedExprWith` into the sum
of the free function `g x` and the `F`-linear combination of `switchingFn` against
`projectionFn`. -/
@[simp, grind =]
theorem univariateConstrainedExprWith_apply (C : ι → (A → V) →ₗ[F] V) (κ : ι → V) (s : ι → A → F)
    (α : Matrix ι ι F) (x : A) (g : A → V) :
    univariateConstrainedExprWith C κ s α x g =
      g x + ∑ i : ι, switchingFn s α i x • projectionFn C κ i x g := by
  rw [univariateConstrainedExprWith_def, FunctionalConnections.univariateWith_apply]
  simp only [switchingFn_def, projectionFn_def]

/-- **Solution reproduction over a commutative ring**: if `g : A → V` already satisfies every
constraint `C i g = κ i`, then `univariateConstrainedExprWith` reproduces `g` unchanged. -/
theorem univariateWith_reproduces_solution {C : ι → (A → V) →ₗ[F] V} {κ : ι → V} {s : ι → A → F}
    {α : Matrix ι ι F} {g : A → V} (hg : ∀ i, C i g = κ i) :
    (fun x ↦ univariateConstrainedExprWith C κ s α x g) = g := by
  rw [univariateConstrainedExprWith_eq_univariateWith]
  exact FunctionalConnections.univariateWith_eq_self hg

end CommRing

section Decidable

variable {ι A F V : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] [AddCommGroup V] [Module F V]

/-- **Ring-level univariate TFC constraint satisfaction**: over a commutative ring `F` and
`F`-module `V` on an arbitrary input type `A`, if each constraint operator `C i` acts compatibly on
scalar multiples via `C_F i` and `FunctionalConnections.supportMatrix C_F s * α = 1`, then
`fun x ↦ univariateConstrainedExprWith C κ s α x g` satisfies every constraint `C l · = κ l` for
every free function `g : A → V`. -/
theorem univariateWith_satisfies_constraints {C : ι → (A → V) →ₗ[F] V}
    {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V} {s : ι → A → F} {α : Matrix ι ι F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hα : FunctionalConnections.supportMatrix C_F s * α = 1) (g : A → V) :
    ∀ l, C l (fun x ↦ univariateConstrainedExprWith C κ s α x g) = κ l := by
  intro l
  rw [univariateConstrainedExprWith_eq_univariateWith]
  exact FunctionalConnections.apply_univariateWith hcompat hα g l

/-- **Idempotence of `univariateConstrainedExprWith`**: under scalar-multiple compatibility and
`FunctionalConnections.supportMatrix C_F s * α = 1`, re-applying the constrained-expression map to
its own output leaves it invariant. -/
theorem univariateWith_idempotent {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F}
    {κ : ι → V} {s : ι → A → F} {α : Matrix ι ι F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hα : FunctionalConnections.supportMatrix C_F s * α = 1) (g : A → V) (x : A) :
    univariateConstrainedExprWith C κ s α x
        (fun y ↦ univariateConstrainedExprWith C κ s α y g) =
      univariateConstrainedExprWith C κ s α x g := by
  rw [univariateConstrainedExprWith_def, univariateConstrainedExprWith_eq_univariateWith]
  exact congrFun (FunctionalConnections.univariateWith_idempotent hcompat hα g) x

/-- **Ring-level affine-subspace parametrization**: under scalar-multiple compatibility and
`FunctionalConnections.supportMatrix C_F s * α = 1`, the constrained solution set
`{u : A → V | ∀ i, C i u = κ i}` equals the range of
`fun g x ↦ univariateConstrainedExprWith C κ s α x g` over all free functions `g : A → V`. -/
theorem univariateWith_parametrizes_constrained_space {C : ι → (A → V) →ₗ[F] V}
    {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V} {s : ι → A → F} {α : Matrix ι ι F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hα : FunctionalConnections.supportMatrix C_F s * α = 1) :
    {u : A → V | ∀ i, C i u = κ i} =
      Set.range (fun g x ↦ univariateConstrainedExprWith C κ s α x g) := by
  have hfun : (fun g x ↦ univariateConstrainedExprWith C κ s α x g) =
      FunctionalConnections.univariateWith C κ s α := by
    ext g x
    exact univariateConstrainedExprWith_def C κ s α x g
  rw [hfun]
  exact (FunctionalConnections.range_univariateWith_eq hcompat hα).symm

end Decidable

section Map

variable {ι A F V W : Type*} [Fintype ι] [CommRing F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- **Naturality of `univariateConstrainedExprWith` under `F`-linear maps**: any `F`-linear map
`L : V →ₗ[F] W` intertwining `C` and `C'` commutes pointwise with
`univariateConstrainedExprWith`. -/
theorem map_univariateConstrainedExprWith (L : V →ₗ[F] W) {C : ι → (A → V) →ₗ[F] V}
    (C' : ι → (A → W) →ₗ[F] W) (hL : ∀ i u, L (C i u) = C' i (L ∘ u))
    (κ : ι → V) (s : ι → A → F) (α : Matrix ι ι F) (x : A) (g : A → V) :
    L (univariateConstrainedExprWith C κ s α x g) =
      univariateConstrainedExprWith C' (L ∘ κ) s α x (L ∘ g) := by
  rw [univariateConstrainedExprWith_def, univariateConstrainedExprWith_def]
  exact FunctionalConnections.map_univariateWith L C' hL κ s α g x

end Map

end UnivariateConstrainedExprWith

section UnivariateConstrainedExpr

section Field

variable {ι A F V : Type*} [Fintype ι] [DecidableEq ι] [Field F] [AddCommGroup V] [Module F V]

/-- The univariate TFC Step 4 constrained expression `u(x, g) = g(x) + ∑ i, φ_i(x) • ρ_i(x, g)` of
signature `A → (A → V) → V` over a field `F` and `F`-vector space `V` on an arbitrary input type
`A`, defined by inverting the scalar support matrix `FunctionalConnections.supportMatrix C_F s`. -/
noncomputable def univariateConstrainedExpr (C : ι → (A → V) →ₗ[F] V)
    (C_F : ι → (A → F) →ₗ[F] F) (κ : ι → V) (s : ι → A → F) (x : A) (g : A → V) : V :=
  FunctionalConnections.univariate C C_F κ s g x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».univariateConstrainedExpr` in terms of
`FunctionalConnections.univariate`. -/
theorem univariateConstrainedExpr_def (C : ι → (A → V) →ₗ[F] V) (C_F : ι → (A → F) →ₗ[F] F)
    (κ : ι → V) (s : ι → A → F) (x : A) (g : A → V) :
    univariateConstrainedExpr C C_F κ s x g =
      FunctionalConnections.univariate C C_F κ s g x :=
  rfl

/-- As a function of `x : A` for fixed `g : A → V`,
`Papers.«arxiv-2302.10223».univariateConstrainedExpr` coincides with
`FunctionalConnections.univariate C C_F κ s g`. -/
theorem univariateConstrainedExpr_eq_univariate (C : ι → (A → V) →ₗ[F] V)
    (C_F : ι → (A → F) →ₗ[F] F) (κ : ι → V) (s : ι → A → F) (g : A → V) :
    (fun x ↦ univariateConstrainedExpr C C_F κ s x g) =
      FunctionalConnections.univariate C C_F κ s g :=
  rfl

/-- `Papers.«arxiv-2302.10223».univariateConstrainedExpr` specializes
`Papers.«arxiv-2302.10223».univariateConstrainedExprWith` to
`α = (FunctionalConnections.supportMatrix C_F s)⁻¹`. -/
theorem univariateConstrainedExpr_eq_with (C : ι → (A → V) →ₗ[F] V) (C_F : ι → (A → F) →ₗ[F] F)
    (κ : ι → V) (s : ι → A → F) (x : A) (g : A → V) :
    univariateConstrainedExpr C C_F κ s x g =
      univariateConstrainedExprWith C κ s (FunctionalConnections.supportMatrix C_F s)⁻¹ x g := by
  rw [univariateConstrainedExpr_def, FunctionalConnections.univariate_apply,
    univariateConstrainedExprWith_def]

/-- Step 4 expansion of `Papers.«arxiv-2302.10223».univariateConstrainedExpr` into the sum of
the free function `g x` and the `F`-linear combination of `switchingFnInv` against
`projectionFn`. -/
@[simp, grind =]
theorem univariateConstrainedExpr_apply (C : ι → (A → V) →ₗ[F] V) (C_F : ι → (A → F) →ₗ[F] F)
    (κ : ι → V) (s : ι → A → F) (x : A) (g : A → V) :
    univariateConstrainedExpr C C_F κ s x g =
      g x + ∑ i : ι, switchingFnInv C_F s i x • projectionFn C κ i x g := by
  rw [univariateConstrainedExpr_eq_with, univariateConstrainedExprWith_apply]
  simp only [switchingFnInv_def]

/-- **Univariate TFC constraint satisfaction on vector spaces**: over a field `F` and `F`-vector
space `V` on an arbitrary input type `A`, if each constraint operator `C i` acts compatibly on
scalar multiples via `C_F i` and `(FunctionalConnections.supportMatrix C_F s).det ≠ 0`, then
`fun x ↦ univariateConstrainedExpr C C_F κ s x g` satisfies every constraint `C l · = κ l` for
every free function `g : A → V`. -/
theorem univariate_satisfies_constraints {C : ι → (A → V) →ₗ[F] V}
    {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V} {s : ι → A → F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hdet : (FunctionalConnections.supportMatrix C_F s).det ≠ 0) (g : A → V) :
    ∀ l, C l (fun x ↦ univariateConstrainedExpr C C_F κ s x g) = κ l := by
  intro l
  rw [univariateConstrainedExpr_eq_univariate]
  exact FunctionalConnections.apply_univariate hcompat hdet g l

/-- **Solution reproduction for `univariateConstrainedExpr`**: if `g : A → V` already satisfies
every constraint `C i g = κ i`, then `univariateConstrainedExpr` reproduces `g` unchanged. -/
theorem univariate_reproduces_solution {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F}
    {κ : ι → V} {s : ι → A → F} {g : A → V} (hg : ∀ i, C i g = κ i) :
    (fun x ↦ univariateConstrainedExpr C C_F κ s x g) = g := by
  rw [univariateConstrainedExpr_eq_univariate]
  exact FunctionalConnections.univariate_eq_self hg

/-- **Idempotence of `univariateConstrainedExpr`**: under scalar-multiple compatibility and
`(FunctionalConnections.supportMatrix C_F s).det ≠ 0`, re-applying the univariate constrained
expression to its own output leaves it invariant. -/
theorem univariate_idempotent {C : ι → (A → V) →ₗ[F] V} {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V}
    {s : ι → A → F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hdet : (FunctionalConnections.supportMatrix C_F s).det ≠ 0) (g : A → V) (x : A) :
    univariateConstrainedExpr C C_F κ s x (fun y ↦ univariateConstrainedExpr C C_F κ s y g) =
      univariateConstrainedExpr C C_F κ s x g := by
  rw [univariateConstrainedExpr_def, univariateConstrainedExpr_eq_univariate]
  exact congrFun (FunctionalConnections.univariate_idempotent hcompat hdet g) x

/-- **Affine-subspace parametrization for univariate TFC**: over a field `F` and `F`-vector space
`V` on an arbitrary input type `A`, if `C` satisfies scalar-multiple compatibility with `C_F` and
`(FunctionalConnections.supportMatrix C_F s).det ≠ 0`, then the constrained solution space
`{u : A → V | ∀ i, C i u = κ i}` equals the range of
`fun g x ↦ univariateConstrainedExpr C C_F κ s x g` over all free functions `g : A → V`. -/
theorem univariate_parametrizes_constrained_space {C : ι → (A → V) →ₗ[F] V}
    {C_F : ι → (A → F) →ₗ[F] F} {κ : ι → V} {s : ι → A → F}
    (hcompat : ∀ i (f : A → F) (v : V), C i (fun x ↦ f x • v) = C_F i f • v)
    (hdet : (FunctionalConnections.supportMatrix C_F s).det ≠ 0) :
    {u : A → V | ∀ i, C i u = κ i} =
      Set.range (fun g x ↦ univariateConstrainedExpr C C_F κ s x g) := by
  have hfun : (fun g x ↦ univariateConstrainedExpr C C_F κ s x g) =
      FunctionalConnections.univariate C C_F κ s := by
    ext g x
    exact univariateConstrainedExpr_def C C_F κ s x g
  rw [hfun]
  exact (FunctionalConnections.range_univariate_eq hcompat hdet).symm

end Field

section Map

variable {ι A F V W : Type*} [Fintype ι] [DecidableEq ι] [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- **Naturality of `univariateConstrainedExpr` under `F`-linear maps**: any `F`-linear map
`L : V →ₗ[F] W` intertwining `C` and `C'` commutes pointwise with
`univariateConstrainedExpr`. -/
theorem map_univariateConstrainedExpr (L : V →ₗ[F] W) {C : ι → (A → V) →ₗ[F] V}
    (C' : ι → (A → W) →ₗ[F] W) (hL : ∀ i u, L (C i u) = C' i (L ∘ u))
    (C_F : ι → (A → F) →ₗ[F] F) (κ : ι → V) (s : ι → A → F) (x : A) (g : A → V) :
    L (univariateConstrainedExpr C C_F κ s x g) =
      univariateConstrainedExpr C' C_F (L ∘ κ) s x (L ∘ g) := by
  rw [univariateConstrainedExpr_def, univariateConstrainedExpr_def]
  exact FunctionalConnections.map_univariate L C' hL C_F κ s g x

end Map

end UnivariateConstrainedExpr

section PointConstraint

section CommRing

variable {ι A F V : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] [AddCommGroup V] [Module F V]

/-- **Ring-level point-evaluation constraint satisfaction on an arbitrary input type `A`**: for any
finitely supported weights `w : ι → A →₀ F` on an arbitrary type `A` and explicit right inverse `α`
of the scalar support matrix, `univariateConstrainedExprWith` satisfies every point-evaluation
constraint `FunctionalConnections.pointConstraint (w l)` with no extra compatibility hypothesis. -/
theorem univariateWith_pointConstraint_satisfies {w : ι → A →₀ F} {κ : ι → V} {s : ι → A → F}
    {α : Matrix ι ι F}
    (hα :
      FunctionalConnections.supportMatrix
        (fun i ↦ FunctionalConnections.pointConstraint (w i)) s * α = 1)
    (g : A → V) :
    ∀ l, FunctionalConnections.pointConstraint (w l)
      (fun x ↦ univariateConstrainedExprWith
        (fun i ↦ FunctionalConnections.pointConstraint (w i)) κ s α x g) = κ l :=
  univariateWith_satisfies_constraints
    (fun i f v ↦ FunctionalConnections.pointConstraint_smul_const (w i) f v) hα g

end CommRing

section Field

variable {ι A F V : Type*} [Fintype ι] [DecidableEq ι] [Field F] [AddCommGroup V] [Module F V]

/-- **Point-evaluation constraint satisfaction on an arbitrary input type `A`**: for any finitely
supported point-evaluation weights `w : ι → A →₀ F` on an arbitrary type `A` (requiring zero
algebraic or topological assumptions on `A`) and support functions `s : ι → A → F` whose scalar
support matrix has nonzero determinant, `univariateConstrainedExpr` satisfies every constraint
`FunctionalConnections.pointConstraint (w l)` for every free function `g : A → V`. -/
theorem univariate_pointConstraint_satisfies {w : ι → A →₀ F} {κ : ι → V} {s : ι → A → F}
    (hdet :
      (FunctionalConnections.supportMatrix
        (fun i ↦ FunctionalConnections.pointConstraint (w i)) s).det ≠ 0)
    (g : A → V) :
    ∀ l, FunctionalConnections.pointConstraint (w l)
      (fun x ↦ univariateConstrainedExpr
        (fun i ↦ FunctionalConnections.pointConstraint (w i))
        (fun i ↦ FunctionalConnections.pointConstraint (w i)) κ s x g) = κ l :=
  univariate_satisfies_constraints
    (fun i f v ↦ FunctionalConnections.pointConstraint_smul_const (w i) f v) hdet g

/-- **Affine-subspace parametrization for finite-support point constraints on an arbitrary type
`A`**: when the scalar support matrix of `w : ι → A →₀ F` and `s : ι → A → F` has nonzero
determinant, `univariateConstrainedExpr` surjectively parametrizes all functions `u : A → V`
satisfying `∀ i, FunctionalConnections.pointConstraint (w i) u = κ i`. -/
theorem univariate_pointConstraint_parametrizes {w : ι → A →₀ F} {κ : ι → V} {s : ι → A → F}
    (hdet :
      (FunctionalConnections.supportMatrix
        (fun i ↦ FunctionalConnections.pointConstraint (w i)) s).det ≠ 0) :
    {u : A → V | ∀ i, FunctionalConnections.pointConstraint (w i) u = κ i} =
      Set.range (fun g x ↦ univariateConstrainedExpr
        (fun i ↦ FunctionalConnections.pointConstraint (w i))
        (fun i ↦ FunctionalConnections.pointConstraint (w i)) κ s x g) :=
  univariate_parametrizes_constrained_space
    (fun i f v ↦ FunctionalConnections.pointConstraint_smul_const (w i) f v) hdet

end Field

end PointConstraint

end Papers.arxiv_2302_10223

end
