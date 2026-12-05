module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carl Leake, "The Theory of Functional Connections on Vector Spaces", arXiv:2302.10223 (2023-02-20),
https://arxiv.org/abs/2302.10223. Original paper copyright (c) 2023 Carl Leake, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.CoordinateSlice

/-!
# Coordinate-Slice Operators and Partial Constrained Expressions

This module formalizes the coordinate-wise building blocks of multivariate Theory of Functional
Connections (TFC) from Section 3 of Carl Leake, *The Theory of Functional Connections on Vector
Spaces* (`arXiv:2302.10223`).

Along the `k`-th dimension of a finite product domain `∀ j, A j` (where `A : Fin n → Type*` is a
family of arbitrary unconstrained input types) with complementary coordinates
`FunctionalConnections.CoordComplement A k` (`(j : {j : Fin n // j ≠ k}) → A j.1`), a univariate
linear constraint operator `C_k : (A k → V) →ₗ[F] V` induces the slice constraint operator
`Papers.«arxiv-2302.10223».sliceConstraintOp` of signature
`((∀ j, A j) → V) →ₗ[F] (FunctionalConnections.CoordComplement A k → V)`. Together with lifted
support functions `Papers.«arxiv-2302.10223».multivariateSupportFun`, switching functions
`Papers.«arxiv-2302.10223».multivariateSwitchingFun` /
`Papers.«arxiv-2302.10223».multivariateSwitchingFunInv`, and projection functions
`Papers.«arxiv-2302.10223».multivariateProjectionFn`, each coordinate produces a partial
constrained expression (`Papers.«arxiv-2302.10223».partialConstrainedExprWith` /
`Papers.«arxiv-2302.10223».partialConstrainedExpr`) that satisfies all coordinate-`k` slice
constraints while preserving constraints along every other coordinate `l ≠ k` under pairwise
Fubini commutation and boundary compatibility.

## Main declarations

- Slice constraint operator (`((∀ j, A j) → V) →ₗ[F] (CoordComplement A k → V)`):
  `Papers.«arxiv-2302.10223».sliceConstraintOp`,
  `Papers.«arxiv-2302.10223».sliceConstraintOp_def`,
  `Papers.«arxiv-2302.10223».sliceConstraintOp_apply`,
  `Papers.«arxiv-2302.10223».sliceConstraintOp_removeCoord`.
- Multivariate support and switching functions (`(∀ j, A j) → F`):
  `Papers.«arxiv-2302.10223».multivariateSupportFun`,
  `Papers.«arxiv-2302.10223».multivariateSupportFun_def`,
  `Papers.«arxiv-2302.10223».multivariateSupportFun_apply`,
  `Papers.«arxiv-2302.10223».multivariateSupportFun_insertCoord`,
  `Papers.«arxiv-2302.10223».sliceConstraintOp_multivariateSupportFun`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFun`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFun_def`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFun_apply`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFun_eq_sum_supportFun`,
  `Papers.«arxiv-2302.10223».apply_multivariateSwitchingFun`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFunInv`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFunInv_def`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFunInv_apply`,
  `Papers.«arxiv-2302.10223».apply_multivariateSwitchingFunInv`.
- Multivariate projection function (`(∀ j, A j) → ((∀ j, A j) → V) → V`):
  `Papers.«arxiv-2302.10223».multivariateProjectionFn`,
  `Papers.«arxiv-2302.10223».multivariateProjectionFn_def`,
  `Papers.«arxiv-2302.10223».multivariateProjectionFn_apply`,
  `Papers.«arxiv-2302.10223».multivariateProjectionFn_eq_sub_update`,
  `Papers.«arxiv-2302.10223».multivariateProjectionFn_eq_zero_of_apply_eq`.
- Partial constrained expressions along coordinate `k`:
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith_def`,
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith_eq_coordStepWith`,
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith_apply`,
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith_reproduces`,
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith_preserves_other`,
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith_satisfies`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_def`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_eq_coordStep`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_eq_with`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_apply`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_satisfies`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_reproduces`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_preserves_other`.

## Source correspondence

From `main.tex` (`arXiv:2302.10223`, Section 3, lines 95–107):

- Line 100 (`{}^{(k)}\mathfrak{C}_i : ((A_1, \dots, A_n) \mapsto V) \mapsto
  ((A_1, \dots, A_{k-1}, A_{k+1}, \dots, A_n) \mapsto V)`):
  `Papers.«arxiv-2302.10223».sliceConstraintOp`,
  `Papers.«arxiv-2302.10223».sliceConstraintOp_apply`,
  `Papers.«arxiv-2302.10223».sliceConstraintOp_removeCoord`.
- Lines 101–102 (target slice functions `\kappa` on complementary coordinates and single-step
  coordinate partial constrained expressions):
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_satisfies`,
  `Papers.«arxiv-2302.10223».partialConstrainedExprWith_preserves_other`,
  `Papers.«arxiv-2302.10223».partialConstrainedExpr_preserves_other`.
- Line 103 (support functions `s_i(x) : (A_1, \dots, A_n) \mapsto \mathbb{F}`):
  `Papers.«arxiv-2302.10223».multivariateSupportFun`,
  `Papers.«arxiv-2302.10223».multivariateSupportFun_apply`,
  `Papers.«arxiv-2302.10223».sliceConstraintOp_multivariateSupportFun`.
- Line 104 (switching functions `\phi_i(x) : (A_1, \dots, A_n) \mapsto \mathbb{F}`):
  `Papers.«arxiv-2302.10223».multivariateSwitchingFun`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFun_apply`,
  `Papers.«arxiv-2302.10223».apply_multivariateSwitchingFun`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFunInv`,
  `Papers.«arxiv-2302.10223».multivariateSwitchingFunInv_apply`,
  `Papers.«arxiv-2302.10223».apply_multivariateSwitchingFunInv`.
- Line 105 (projection functions `\rho_i(x, g(x)) :
  ((A_1, \dots, A_n), (A_1, \dots, A_n) \mapsto V) \mapsto V`):
  `Papers.«arxiv-2302.10223».multivariateProjectionFn`,
  `Papers.«arxiv-2302.10223».multivariateProjectionFn_apply`,
  `Papers.«arxiv-2302.10223».multivariateProjectionFn_eq_zero_of_apply_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223

section SliceConstraintOp

variable {n : ℕ} {A : Fin n → Type*} {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- The `k`-th slice constraint operator `${}^{(k)}\mathfrak{C}_i` of signature
`((∀ j, A j) → V) →ₗ[F] (FunctionalConnections.CoordComplement A k → V)` induced by a
univariate linear constraint operator `C_k : (A k → V) →ₗ[F] V` acting along coordinate `k`. -/
def sliceConstraintOp (k : Fin n) (C_k : (A k → V) →ₗ[F] V) :
    ((∀ j, A j) → V) →ₗ[F] (FunctionalConnections.CoordComplement A k → V) :=
  FunctionalConnections.sliceOp k C_k

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».sliceConstraintOp` in terms of
`FunctionalConnections.sliceOp`. -/
theorem sliceConstraintOp_def (k : Fin n) (C_k : (A k → V) →ₗ[F] V) :
    sliceConstraintOp k C_k = FunctionalConnections.sliceOp k C_k :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».sliceConstraintOp` at complementary
coordinates `y : FunctionalConnections.CoordComplement A k`. -/
@[simp, grind =]
theorem sliceConstraintOp_apply (k : Fin n) (C_k : (A k → V) →ₗ[F] V)
    (u : (∀ j, A j) → V) (y : FunctionalConnections.CoordComplement A k) :
    sliceConstraintOp k C_k u y = C_k (fun a ↦ u (FunctionalConnections.insertCoord k a y)) := by
  rw [sliceConstraintOp_def, FunctionalConnections.sliceOp_apply]

/-- Evaluating `sliceConstraintOp k C_k u` at `FunctionalConnections.removeCoord k x` applies `C_k`
along `Function.update x k`. -/
theorem sliceConstraintOp_removeCoord (k : Fin n) (C_k : (A k → V) →ₗ[F] V)
    (u : (∀ j, A j) → V) (x : ∀ j, A j) :
    sliceConstraintOp k C_k u (FunctionalConnections.removeCoord k x) =
      C_k (fun a ↦ u (Function.update x k a)) := by
  rw [sliceConstraintOp_def, FunctionalConnections.sliceOp_removeCoord]

end SliceConstraintOp

section MultivariateSupportFun

variable {n : ℕ} {A : Fin n → Type*} {F : Type*}

/-- Lifts a univariate coordinate-`k` support function `s_k : A k → F` to the full product domain
`(∀ j, A j) → F` via `s_k (x k)`. -/
def multivariateSupportFun (k : Fin n) (s_k : A k → F) (x : ∀ j, A j) : F :=
  s_k (x k)

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».multivariateSupportFun`. -/
theorem multivariateSupportFun_def (k : Fin n) (s_k : A k → F) :
    multivariateSupportFun k s_k = fun x ↦ s_k (x k) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».multivariateSupportFun`. -/
@[simp, grind =]
theorem multivariateSupportFun_apply (k : Fin n) (s_k : A k → F) (x : ∀ j, A j) :
    multivariateSupportFun k s_k x = s_k (x k) :=
  rfl

/-- Restricting `multivariateSupportFun k s_k` along coordinate `k` via
`FunctionalConnections.insertCoord k · y` recovers `s_k`. -/
theorem multivariateSupportFun_insertCoord (k : Fin n) (s_k : A k → F)
    (y : FunctionalConnections.CoordComplement A k) :
    (fun a ↦ multivariateSupportFun k s_k (FunctionalConnections.insertCoord k a y)) = s_k := by
  ext a
  simp only [multivariateSupportFun_apply, FunctionalConnections.insertCoord_self]

/-- Applying `sliceConstraintOp k C_F` to a lifted coordinate-`k` support function yields the
constant function `C_F s_k` on `FunctionalConnections.CoordComplement A k`. -/
theorem sliceConstraintOp_multivariateSupportFun [Semiring F] (k : Fin n)
    (C_F : (A k → F) →ₗ[F] F) (s_k : A k → F) (y : FunctionalConnections.CoordComplement A k) :
    sliceConstraintOp k C_F (multivariateSupportFun k s_k) y = C_F s_k := by
  simp only [sliceConstraintOp_apply, multivariateSupportFun_insertCoord]

end MultivariateSupportFun

section MultivariateSwitchingFun

section Semiring

variable {n : ℕ} {A : Fin n → Type*} {ι F : Type*} [Fintype ι] [Semiring F]

/-- The coordinate-`k` multivariate TFC switching function `φ_i(x) = ∑ j, s_{k, j}(x_k) * α_{j i}`
of signature `(∀ j, A j) → F`, built from coordinate-`k` support functions `s_k : ι → A k → F` and
coefficient matrix `α_k : Matrix ι ι F`. -/
def multivariateSwitchingFun (k : Fin n) (s_k : ι → A k → F) (α_k : Matrix ι ι F) (i : ι)
    (x : ∀ j, A j) : F :=
  FunctionalConnections.switchingFun s_k α_k i (x k)

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».multivariateSwitchingFun` in terms of
`FunctionalConnections.switchingFun`. -/
theorem multivariateSwitchingFun_def (k : Fin n) (s_k : ι → A k → F) (α_k : Matrix ι ι F)
    (i : ι) :
    multivariateSwitchingFun k s_k α_k i =
      fun x ↦ FunctionalConnections.switchingFun s_k α_k i (x k) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».multivariateSwitchingFun`. -/
@[simp, grind =]
theorem multivariateSwitchingFun_apply (k : Fin n) (s_k : ι → A k → F) (α_k : Matrix ι ι F)
    (i : ι) (x : ∀ j, A j) :
    multivariateSwitchingFun k s_k α_k i x = ∑ j : ι, s_k j (x k) * α_k j i := by
  rw [multivariateSwitchingFun_def]
  dsimp only
  rw [FunctionalConnections.switchingFun_apply]

/-- Expression of `Papers.«arxiv-2302.10223».multivariateSwitchingFun` in terms of the lifted
support functions `Papers.«arxiv-2302.10223».multivariateSupportFun`. -/
theorem multivariateSwitchingFun_eq_sum_supportFun (k : Fin n) (s_k : ι → A k → F)
    (α_k : Matrix ι ι F) (i : ι) (x : ∀ j, A j) :
    multivariateSwitchingFun k s_k α_k i x =
      ∑ j : ι, multivariateSupportFun k (s_k j) x * α_k j i := by
  simp only [multivariateSwitchingFun_apply, multivariateSupportFun_apply]

private theorem multivariateSwitchingFun_insertCoord (k : Fin n) (s_k : ι → A k → F)
    (α_k : Matrix ι ι F) (i : ι) (y : FunctionalConnections.CoordComplement A k) :
    (fun a ↦ multivariateSwitchingFun k s_k α_k i (FunctionalConnections.insertCoord k a y)) =
      FunctionalConnections.switchingFun s_k α_k i := by
  ext a
  rw [multivariateSwitchingFun_def]
  dsimp only
  rw [FunctionalConnections.insertCoord_self]

end Semiring

section CommRing

variable {n : ℕ} {A : Fin n → Type*} {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]

/-- **Kronecker delta property of `multivariateSwitchingFun`**: over a commutative ring `F`, if
`α_k` is a right inverse of `FunctionalConnections.supportMatrix C_F s_k`, then
`sliceConstraintOp k (C_F l) (multivariateSwitchingFun k s_k α_k i) y` equals `1` for `l = i` and
`0` otherwise. -/
theorem apply_multivariateSwitchingFun {k : Fin n} {C_F : ι → (A k → F) →ₗ[F] F}
    {s_k : ι → A k → F} {α_k : Matrix ι ι F}
    (hα : FunctionalConnections.supportMatrix C_F s_k * α_k = 1)
    (l i : ι) (y : FunctionalConnections.CoordComplement A k) :
    sliceConstraintOp k (C_F l) (multivariateSwitchingFun k s_k α_k i) y =
      if l = i then 1 else 0 := by
  rw [sliceConstraintOp_apply, multivariateSwitchingFun_insertCoord]
  exact FunctionalConnections.apply_switchingFun hα l i

end CommRing

section Field

variable {n : ℕ} {A : Fin n → Type*} {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- The coordinate-`k` multivariate TFC switching function over a field `F`, defined using the
inverse `(FunctionalConnections.supportMatrix C_F s_k)⁻¹` of the coordinate-`k` scalar support
matrix. -/
noncomputable def multivariateSwitchingFunInv (k : Fin n) (C_F : ι → (A k → F) →ₗ[F] F)
    (s_k : ι → A k → F) (i : ι) (x : ∀ j, A j) : F :=
  multivariateSwitchingFun k s_k (FunctionalConnections.supportMatrix C_F s_k)⁻¹ i x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».multivariateSwitchingFunInv` in terms
of `Papers.«arxiv-2302.10223».multivariateSwitchingFun`. -/
theorem multivariateSwitchingFunInv_def (k : Fin n) (C_F : ι → (A k → F) →ₗ[F] F)
    (s_k : ι → A k → F) (i : ι) :
    multivariateSwitchingFunInv k C_F s_k i =
      multivariateSwitchingFun k s_k (FunctionalConnections.supportMatrix C_F s_k)⁻¹ i :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».multivariateSwitchingFunInv`. -/
@[simp, grind =]
theorem multivariateSwitchingFunInv_apply (k : Fin n) (C_F : ι → (A k → F) →ₗ[F] F)
    (s_k : ι → A k → F) (i : ι) (x : ∀ j, A j) :
    multivariateSwitchingFunInv k C_F s_k i x =
      ∑ j : ι, s_k j (x k) * (FunctionalConnections.supportMatrix C_F s_k)⁻¹ j i := by
  rw [multivariateSwitchingFunInv_def, multivariateSwitchingFun_apply]

/-- **Kronecker delta property of `multivariateSwitchingFunInv`**: over a field `F`, if
`FunctionalConnections.supportMatrix C_F s_k` has nonzero determinant, then
`sliceConstraintOp k (C_F l) (multivariateSwitchingFunInv k C_F s_k i) y` equals `1` for `l = i`
and `0` otherwise. -/
theorem apply_multivariateSwitchingFunInv {k : Fin n} {C_F : ι → (A k → F) →ₗ[F] F}
    {s_k : ι → A k → F} (hdet : (FunctionalConnections.supportMatrix C_F s_k).det ≠ 0)
    (l i : ι) (y : FunctionalConnections.CoordComplement A k) :
    sliceConstraintOp k (C_F l) (multivariateSwitchingFunInv k C_F s_k i) y =
      if l = i then 1 else 0 := by
  rw [multivariateSwitchingFunInv_def]
  exact apply_multivariateSwitchingFun
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) l i y

end Field

end MultivariateSwitchingFun

section MultivariateProjectionFn

variable {n : ℕ} {A : Fin n → Type*} {F V : Type*} [Semiring F] [AddCommGroup V] [Module F V]

/-- The coordinate-`k` multivariate TFC projection function
`ρ_i(x, g) = κ_k(x_{-k}) - sliceConstraintOp k C_k g (x_{-k})` of signature
`(∀ j, A j) → ((∀ j, A j) → V) → V`, measuring the residual of a free function `g` along the
`k`-th coordinate slice through `x`. -/
def multivariateProjectionFn (k : Fin n) (C_k : (A k → V) →ₗ[F] V)
    (κ_k : FunctionalConnections.CoordComplement A k → V)
    (x : ∀ j, A j) (g : (∀ j, A j) → V) : V :=
  κ_k (FunctionalConnections.removeCoord k x) -
    sliceConstraintOp k C_k g (FunctionalConnections.removeCoord k x)

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».multivariateProjectionFn`. -/
theorem multivariateProjectionFn_def (k : Fin n) (C_k : (A k → V) →ₗ[F] V)
    (κ_k : FunctionalConnections.CoordComplement A k → V) :
    multivariateProjectionFn k C_k κ_k = fun x g ↦
      κ_k (FunctionalConnections.removeCoord k x) -
        sliceConstraintOp k C_k g (FunctionalConnections.removeCoord k x) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2302.10223».multivariateProjectionFn`. -/
@[simp, grind =]
theorem multivariateProjectionFn_apply (k : Fin n) (C_k : (A k → V) →ₗ[F] V)
    (κ_k : FunctionalConnections.CoordComplement A k → V)
    (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    multivariateProjectionFn k C_k κ_k x g =
      κ_k (FunctionalConnections.removeCoord k x) -
        sliceConstraintOp k C_k g (FunctionalConnections.removeCoord k x) :=
  rfl

/-- Expresses `Papers.«arxiv-2302.10223».multivariateProjectionFn` via `Function.update x k`. -/
theorem multivariateProjectionFn_eq_sub_update (k : Fin n) (C_k : (A k → V) →ₗ[F] V)
    (κ_k : FunctionalConnections.CoordComplement A k → V)
    (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    multivariateProjectionFn k C_k κ_k x g =
      κ_k (FunctionalConnections.removeCoord k x) - C_k (fun a ↦ g (Function.update x k a)) := by
  rw [multivariateProjectionFn_apply, sliceConstraintOp_removeCoord]

/-- When `g` already satisfies `sliceConstraintOp k C_k g = κ_k`, the multivariate projection
function vanishes at every `x : ∀ j, A j`. -/
theorem multivariateProjectionFn_eq_zero_of_apply_eq {k : Fin n} {C_k : (A k → V) →ₗ[F] V}
    {κ_k : FunctionalConnections.CoordComplement A k → V} {g : (∀ j, A j) → V}
    (h : sliceConstraintOp k C_k g = κ_k) (x : ∀ j, A j) :
    multivariateProjectionFn k C_k κ_k x g = 0 := by
  rw [multivariateProjectionFn_apply, h, sub_self]

end MultivariateProjectionFn

section PartialConstrainedExprWith

section CommRing

variable {n : ℕ} {A : Fin n → Type*} {ι F V : Type*} [Fintype ι]
variable [CommRing F] [AddCommGroup V] [Module F V]

/-- The coordinate-`k` partial multivariate TFC constrained expression
`${}^{(k)}u(x, g) = g(x) + ∑ i, φ_i(x) • ρ_i(x, g)` of signature
`(∀ j, A j) → ((∀ j, A j) → V) → V` over a commutative ring `F` and `F`-module `V`, given an
explicit right inverse `α_k` of the coordinate-`k` scalar support matrix. -/
def partialConstrainedExprWith (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (κ_k : ι → FunctionalConnections.CoordComplement A k → V) (s_k : ι → A k → F)
    (α_k : Matrix ι ι F) (x : ∀ j, A j) (g : (∀ j, A j) → V) : V :=
  FunctionalConnections.coordStepWith k C_k κ_k s_k α_k g x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».partialConstrainedExprWith` in terms of
`FunctionalConnections.coordStepWith`. -/
theorem partialConstrainedExprWith_def (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (κ_k : ι → FunctionalConnections.CoordComplement A k → V) (s_k : ι → A k → F)
    (α_k : Matrix ι ι F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    partialConstrainedExprWith k C_k κ_k s_k α_k x g =
      FunctionalConnections.coordStepWith k C_k κ_k s_k α_k g x :=
  rfl

/-- As a function of `x : ∀ j, A j` for fixed `g`,
`Papers.«arxiv-2302.10223».partialConstrainedExprWith` coincides with
`FunctionalConnections.coordStepWith k C_k κ_k s_k α_k g`. -/
theorem partialConstrainedExprWith_eq_coordStepWith (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (κ_k : ι → FunctionalConnections.CoordComplement A k → V) (s_k : ι → A k → F)
    (α_k : Matrix ι ι F) (g : (∀ j, A j) → V) :
    (fun x ↦ partialConstrainedExprWith k C_k κ_k s_k α_k x g) =
      FunctionalConnections.coordStepWith k C_k κ_k s_k α_k g :=
  rfl

/-- Expansion of `Papers.«arxiv-2302.10223».partialConstrainedExprWith` as
`g x + ∑ i, multivariateSwitchingFun ... • multivariateProjectionFn ...`. -/
@[simp, grind =]
theorem partialConstrainedExprWith_apply (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (κ_k : ι → FunctionalConnections.CoordComplement A k → V) (s_k : ι → A k → F)
    (α_k : Matrix ι ι F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    partialConstrainedExprWith k C_k κ_k s_k α_k x g =
      g x + ∑ i : ι,
        multivariateSwitchingFun k s_k α_k i x •
          multivariateProjectionFn k (C_k i) (κ_k i) x g := by
  rw [partialConstrainedExprWith_def, FunctionalConnections.coordStepWith_apply,
    FunctionalConnections.univariateWith_apply, Function.update_eq_self]
  simp only [FunctionalConnections.projection_apply, multivariateSwitchingFun_def,
    multivariateProjectionFn_eq_sub_update]

/-- **Coordinate-`k` solution reproduction**: if `g` already satisfies all coordinate-`k` slice
constraints, then `partialConstrainedExprWith` reproduces `g` unchanged. -/
theorem partialConstrainedExprWith_reproduces {k : Fin n} {C_k : ι → (A k → V) →ₗ[F] V}
    {κ_k : ι → FunctionalConnections.CoordComplement A k → V} {s_k : ι → A k → F}
    {α_k : Matrix ι ι F} {g : (∀ j, A j) → V}
    (hg : ∀ i, sliceConstraintOp k (C_k i) g = κ_k i) :
    (fun x ↦ partialConstrainedExprWith k C_k κ_k s_k α_k x g) = g := by
  rw [partialConstrainedExprWith_eq_coordStepWith]
  exact FunctionalConnections.coordStepWith_eq_self fun i ↦ by
    rw [← sliceConstraintOp_def]
    exact hg i

/-- **Preservation of constraints in another coordinate**: if `g` satisfies
`sliceConstraintOp l C_l g = κ_l` along `l ≠ k`, and `C_l` commutes with every `C_k i` on `g` and
satisfies boundary compatibility with `κ_k i` and `κ_l`, then `partialConstrainedExprWith k ...`
preserves the coordinate-`l` constraint. -/
theorem partialConstrainedExprWith_preserves_other {k l : Fin n} (hkl : k ≠ l)
    {C_k : ι → (A k → V) →ₗ[F] V} {κ_k : ι → FunctionalConnections.CoordComplement A k → V}
    {s_k : ι → A k → F} {α_k : Matrix ι ι F}
    {C_l : (A l → V) →ₗ[F] V} {κ_l : FunctionalConnections.CoordComplement A l → V}
    {g : (∀ j, A j) → V}
    (hcomm : ∀ i (x : ∀ j, A j),
      C_l (fun a_l ↦ C_k i (fun a_k ↦ g (Function.update (Function.update x l a_l) k a_k))) =
        C_k i (fun a_k ↦ C_l (fun a_l ↦ g (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ i (x : ∀ j, A j),
      C_l (fun a_l ↦ κ_k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
        C_k i (fun a_k ↦ κ_l (FunctionalConnections.removeCoord l (Function.update x k a_k))))
    (hg : sliceConstraintOp l C_l g = κ_l) :
    sliceConstraintOp l C_l (fun x ↦ partialConstrainedExprWith k C_k κ_k s_k α_k x g) = κ_l := by
  rw [partialConstrainedExprWith_eq_coordStepWith, sliceConstraintOp_def]
  exact FunctionalConnections.sliceOp_coordStepWith_other hkl hcomm hbdry
    (by rw [← sliceConstraintOp_def]; exact hg)

end CommRing

section Decidable

variable {n : ℕ} {A : Fin n → Type*} {ι F V : Type*} [Fintype ι] [DecidableEq ι]
variable [CommRing F] [AddCommGroup V] [Module F V]

/-- **Ring-level single-coordinate constraint satisfaction**: under scalar-action compatibility
`hcompat` and `FunctionalConnections.supportMatrix C_F s_k * α_k = 1`,
`partialConstrainedExprWith` satisfies every coordinate-`k` slice constraint. -/
theorem partialConstrainedExprWith_satisfies {k : Fin n} {C_k : ι → (A k → V) →ₗ[F] V}
    {C_F : ι → (A k → F) →ₗ[F] F} {κ_k : ι → FunctionalConnections.CoordComplement A k → V}
    {s_k : ι → A k → F} {α_k : Matrix ι ι F}
    (hcompat : ∀ i (f : A k → F) (v : V), C_k i (fun a ↦ f a • v) = C_F i f • v)
    (hα : FunctionalConnections.supportMatrix C_F s_k * α_k = 1) (g : (∀ j, A j) → V) :
    ∀ l, sliceConstraintOp k (C_k l)
      (fun x ↦ partialConstrainedExprWith k C_k κ_k s_k α_k x g) = κ_k l := by
  intro l
  rw [partialConstrainedExprWith_eq_coordStepWith, sliceConstraintOp_def]
  exact FunctionalConnections.sliceOp_coordStepWith hcompat hα g l

end Decidable

end PartialConstrainedExprWith

section PartialConstrainedExpr

variable {n : ℕ} {A : Fin n → Type*} {ι F V : Type*} [Fintype ι] [DecidableEq ι]
variable [Field F] [AddCommGroup V] [Module F V]

/-- The coordinate-`k` partial multivariate TFC constrained expression over a field `F`, defined by
inverting the coordinate-`k` scalar support matrix `FunctionalConnections.supportMatrix C_F s_k`. -/
noncomputable def partialConstrainedExpr (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (C_F : ι → (A k → F) →ₗ[F] F) (κ_k : ι → FunctionalConnections.CoordComplement A k → V)
    (s_k : ι → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) : V :=
  FunctionalConnections.coordStep k C_k C_F κ_k s_k g x

/-- Definitional unfolding of `Papers.«arxiv-2302.10223».partialConstrainedExpr` in terms of
`FunctionalConnections.coordStep`. -/
theorem partialConstrainedExpr_def (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (C_F : ι → (A k → F) →ₗ[F] F) (κ_k : ι → FunctionalConnections.CoordComplement A k → V)
    (s_k : ι → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    partialConstrainedExpr k C_k C_F κ_k s_k x g =
      FunctionalConnections.coordStep k C_k C_F κ_k s_k g x :=
  rfl

/-- As a function of `x : ∀ j, A j` for fixed `g`,
`Papers.«arxiv-2302.10223».partialConstrainedExpr` coincides with
`FunctionalConnections.coordStep k C_k C_F κ_k s_k g`. -/
theorem partialConstrainedExpr_eq_coordStep (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (C_F : ι → (A k → F) →ₗ[F] F) (κ_k : ι → FunctionalConnections.CoordComplement A k → V)
    (s_k : ι → A k → F) (g : (∀ j, A j) → V) :
    (fun x ↦ partialConstrainedExpr k C_k C_F κ_k s_k x g) =
      FunctionalConnections.coordStep k C_k C_F κ_k s_k g :=
  rfl

/-- `Papers.«arxiv-2302.10223».partialConstrainedExpr` specializes
`Papers.«arxiv-2302.10223».partialConstrainedExprWith` to
`α_k = (FunctionalConnections.supportMatrix C_F s_k)⁻¹`. -/
theorem partialConstrainedExpr_eq_with (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (C_F : ι → (A k → F) →ₗ[F] F) (κ_k : ι → FunctionalConnections.CoordComplement A k → V)
    (s_k : ι → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    partialConstrainedExpr k C_k C_F κ_k s_k x g =
      partialConstrainedExprWith k C_k κ_k s_k
        (FunctionalConnections.supportMatrix C_F s_k)⁻¹ x g := by
  rw [partialConstrainedExpr_def, FunctionalConnections.coordStep_def,
    partialConstrainedExprWith_def]

/-- Expansion of `Papers.«arxiv-2302.10223».partialConstrainedExpr` as
`g x + ∑ i, multivariateSwitchingFunInv ... • multivariateProjectionFn ...`. -/
@[simp, grind =]
theorem partialConstrainedExpr_apply (k : Fin n) (C_k : ι → (A k → V) →ₗ[F] V)
    (C_F : ι → (A k → F) →ₗ[F] F) (κ_k : ι → FunctionalConnections.CoordComplement A k → V)
    (s_k : ι → A k → F) (x : ∀ j, A j) (g : (∀ j, A j) → V) :
    partialConstrainedExpr k C_k C_F κ_k s_k x g =
      g x + ∑ i : ι,
        multivariateSwitchingFunInv k C_F s_k i x •
          multivariateProjectionFn k (C_k i) (κ_k i) x g := by
  rw [partialConstrainedExpr_eq_with, partialConstrainedExprWith_apply]
  simp only [multivariateSwitchingFunInv_def]

/-- **Single-coordinate constraint satisfaction over a field**: under scalar-action compatibility
`hcompat` and `(FunctionalConnections.supportMatrix C_F s_k).det ≠ 0`, `partialConstrainedExpr`
satisfies every coordinate-`k` slice constraint for every free function `g`. -/
theorem partialConstrainedExpr_satisfies {k : Fin n} {C_k : ι → (A k → V) →ₗ[F] V}
    {C_F : ι → (A k → F) →ₗ[F] F} {κ_k : ι → FunctionalConnections.CoordComplement A k → V}
    {s_k : ι → A k → F}
    (hcompat : ∀ i (f : A k → F) (v : V), C_k i (fun a ↦ f a • v) = C_F i f • v)
    (hdet : (FunctionalConnections.supportMatrix C_F s_k).det ≠ 0) (g : (∀ j, A j) → V) :
    ∀ l, sliceConstraintOp k (C_k l)
      (fun x ↦ partialConstrainedExpr k C_k C_F κ_k s_k x g) = κ_k l := by
  intro l
  rw [partialConstrainedExpr_eq_coordStep, FunctionalConnections.coordStep_def]
  exact partialConstrainedExprWith_satisfies hcompat
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) g l

/-- **Coordinate-`k` solution reproduction over a field**: if `g` already satisfies every
coordinate-`k` slice constraint, `partialConstrainedExpr` reproduces `g` unchanged. -/
theorem partialConstrainedExpr_reproduces {k : Fin n} {C_k : ι → (A k → V) →ₗ[F] V}
    {C_F : ι → (A k → F) →ₗ[F] F} {κ_k : ι → FunctionalConnections.CoordComplement A k → V}
    {s_k : ι → A k → F} {g : (∀ j, A j) → V}
    (hg : ∀ i, sliceConstraintOp k (C_k i) g = κ_k i) :
    (fun x ↦ partialConstrainedExpr k C_k C_F κ_k s_k x g) = g := by
  have hfun : (fun x ↦ partialConstrainedExpr k C_k C_F κ_k s_k x g) =
      fun x ↦ partialConstrainedExprWith k C_k κ_k s_k
        (FunctionalConnections.supportMatrix C_F s_k)⁻¹ x g := by
    ext x
    exact partialConstrainedExpr_eq_with k C_k C_F κ_k s_k x g
  rw [hfun]
  exact partialConstrainedExprWith_reproduces hg

/-- **Preservation of constraints in another coordinate over a field**: under pairwise commutation
on `g` and boundary compatibility, `partialConstrainedExpr` along `k` preserves coordinate-`l`
constraints (`l ≠ k`) already satisfied by `g`. -/
theorem partialConstrainedExpr_preserves_other {k l : Fin n} (hkl : k ≠ l)
    {C_k : ι → (A k → V) →ₗ[F] V} {C_F : ι → (A k → F) →ₗ[F] F}
    {κ_k : ι → FunctionalConnections.CoordComplement A k → V} {s_k : ι → A k → F}
    {C_l : (A l → V) →ₗ[F] V} {κ_l : FunctionalConnections.CoordComplement A l → V}
    {g : (∀ j, A j) → V}
    (hcomm : ∀ i (x : ∀ j, A j),
      C_l (fun a_l ↦ C_k i (fun a_k ↦ g (Function.update (Function.update x l a_l) k a_k))) =
        C_k i (fun a_k ↦ C_l (fun a_l ↦ g (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ i (x : ∀ j, A j),
      C_l (fun a_l ↦ κ_k i (FunctionalConnections.removeCoord k (Function.update x l a_l))) =
        C_k i (fun a_k ↦ κ_l (FunctionalConnections.removeCoord l (Function.update x k a_k))))
    (hg : sliceConstraintOp l C_l g = κ_l) :
    sliceConstraintOp l C_l (fun x ↦ partialConstrainedExpr k C_k C_F κ_k s_k x g) = κ_l := by
  have hfun : (fun x ↦ partialConstrainedExpr k C_k C_F κ_k s_k x g) =
      fun x ↦ partialConstrainedExprWith k C_k κ_k s_k
        (FunctionalConnections.supportMatrix C_F s_k)⁻¹ x g := by
    ext x
    exact partialConstrainedExpr_eq_with k C_k C_F κ_k s_k x g
  rw [hfun]
  exact partialConstrainedExprWith_preserves_other hkl hcomm hbdry hg

end PartialConstrainedExpr

end Papers.arxiv_2302_10223

end
