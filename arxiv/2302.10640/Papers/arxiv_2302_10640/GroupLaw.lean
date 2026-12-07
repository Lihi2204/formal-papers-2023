module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kurniadi Angdinata, Junyan Xu, "An
   Elementary Formal Proof of the Group Law on Weierstrass Elliptic Curves in any
   Characteristic", arXiv:2302.10640 (v1), https://arxiv.org/abs/2302.10640. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2302_10640.ClassGroupHom
public import Papers.arxiv_2302_10640.CoordinateRingNorm
public import Papers.arxiv_2302_10640.PointAddition
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Injectivity of the Class-Group Map and the Abelian Group Law on Weierstrass Curves

This module formalizes the injectivity of the ideal-class map `W(F) → Cl(F[W])` (via both the
quotient-dimension / Smith normal form proof and the Smith-free ideal-norm proof) and deduces
commutativity, associativity, and the full abelian group structure on the nonsingular points
`W.toAffine.Point` of a Weierstrass curve over an arbitrary field `F` of any characteristic, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_10640.point_add_eq_zero_iff`,
  `Papers.arxiv_2302_10640.point_neg_add_eq_zero_iff`: cancellation characterizations
  `P₁ + P₂ = 0 ↔ P₁ = -P₂` and `-P₁ + P₂ = 0 ↔ P₁ = P₂` proved directly from the affine point
  addition branches.
* `Papers.arxiv_2302_10640.weierstrassPolynomial_eq_linear_comb`,
  `Papers.arxiv_2302_10640.evalXYAlgHom`, `Papers.arxiv_2302_10640.ker_evalXYAlgHom`,
  `Papers.arxiv_2302_10640.quotientXYIdealAlgEquiv`,
  `Papers.arxiv_2302_10640.finrank_quotient_XYIdeal_eq_one`: explicit polynomial division of
  `W(X, Y)` modulo `⟨X - x, Y - y⟩`, kernel of bivariate evaluation, the `R`-algebra isomorphism
  `R[W] / ⟨X - x, Y - y⟩ ≃ₐ[R] R` via the first and third isomorphism theorems, and
  one-dimensionality of `F[W] / ⟨X - x, Y - y⟩` over a field `F`.
* `Papers.arxiv_2302_10640.not_span_singleton_eq_XYIdeal`,
  `Papers.arxiv_2302_10640.not_isPrincipal_XYIdeal`: non-principality of `⟨X - x, Y - y⟩` in
  `F[W]` via `finrank_quotient_span_eq_natDegree_norm_of_ne_zero` and `natDegree_norm_ne_one`.
* `Papers.arxiv_2302_10640.xyNormIdeal`, `Papers.arxiv_2302_10640.xyNormIdeal_eq_XIdeal`,
  `Papers.arxiv_2302_10640.xyNormIdeal_eq_span_range_norm`,
  `Papers.arxiv_2302_10640.not_span_singleton_eq_XYIdeal_via_idealNorm`: Smith-free ideal-norm
  proof of the non-principality of `⟨X - x, Y - y⟩` for nonsingular `(x, y)`.
* `Papers.arxiv_2302_10640.mk_XYIdeal'_ne_one`,
  `Papers.arxiv_2302_10640.pointAddMonoidHom_injective`,
  `Papers.arxiv_2302_10640.pointToClass_eq_zero_iff`,
  `Papers.arxiv_2302_10640.pointToClass_injective`,
  `Papers.arxiv_2302_10640.toClass_eq_zero_iff`,
  `Papers.arxiv_2302_10640.toClass_injective`: injectivity of `W(F) → Cl(F[W])`.
* `Papers.arxiv_2302_10640.point_add_comm`, `Papers.arxiv_2302_10640.point_add_assoc`,
  `Papers.arxiv_2302_10640.pointAddCommGroup`,
  `Papers.arxiv_2302_10640.pointAddCommGroup_add_eq`: commutativity, associativity, and explicit
  `AddCommGroup W.toAffine.Point` structure constructed from first principles, plus concrete
  non-trivial witnesses over `ZMod 2`, `ZMod 3`, and `ℚ`.

## Source correspondence

Formalizes Section 3 introduction (`main.tex` lines 353–364) and Subsection 3.3 (`main.tex` lines
515–607) of David Kurniadi Angdinata and Junyan Xu, *An Elementary Formal Proof of the Group Law
on Weierstrass Elliptic Curves in any Characteristic*, `arXiv:2302.10640v2`:

* Point cancellation (`main.tex` lines 363, 517): `point_add_eq_zero_iff`,
  `point_neg_add_eq_zero_iff`.
* Explicit polynomial division and isomorphism `F[W] / ⟨X - x, Y - y⟩ ≃ₐ[F] F` (`main.tex` lines
  585–589): `weierstrassPolynomial_eq_linear_comb`, `weierstrassPolynomial_mem_span_X_sub_Y_sub`,
  `evalXYAlgHom`, `ker_evalXYAlgHom`, `quotientXYIdealAlgEquiv`,
  `finrank_quotient_XYIdeal_eq_one`.
* Lemma 11 (`\label{lem:to_class_injective}`, `main.tex` lines 577–590):
  `not_span_singleton_eq_XYIdeal`, `not_isPrincipal_XYIdeal`, `mk_XYIdeal'_ne_one`,
  `pointAddMonoidHom_eq_zero_iff`, `pointAddMonoidHom_injective`, `pointToClass_eq_zero_iff`,
  `pointToClass_injective`, `toClass_eq_zero_iff`, `toClass_injective`.
* Smith-free ideal-norm remark (`main.tex` lines 592–596): `xyNormIdeal`,
  `xyNormIdeal_eq_XIdeal`, `xyNormIdeal_eq_span_range_norm`,
  `not_span_singleton_eq_XYIdeal_via_idealNorm`.
* Proposition 5 (`\label{prop:group}`, `main.tex` lines 358–361, 598–606): `point_add_comm`,
  `point_add_assoc`, `pointAddCommGroup`, `pointAddCommGroup_add_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_10640

universe u

open Polynomial
open scoped Polynomial.Bivariate nonZeroDivisors

/-! ### Point cancellation equivalences from affine point addition -/

section PointCancellation

variable {F : Type u} [Field F] [DecidableEq F]

/-- Two nonsingular points `P₁, P₂` on `W` sum to `0` if and only if `P₁ = -P₂`, proved directly
by case analysis on the five branches of affine point addition. -/
theorem point_add_eq_zero_iff (W : WeierstrassCurve F) (P₁ P₂ : W.toAffine.Point) :
    P₁ + P₂ = 0 ↔ P₁ = -P₂ := by
  rcases P₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
  · rw [← point_zero_def W, point_zero_add W, point_neg_zero W]
  · rw [← point_zero_def W, point_zero_add W, point_neg_some]
    exact ⟨fun h ↦ (point_some_ne_zero h₂ h).elim,
      fun h ↦ (point_some_ne_zero (nonsingular_neg_of_nonsingular h₂) h.symm).elim⟩
  · rw [← point_zero_def W, point_add_zero W, point_neg_zero W]
  · rw [point_neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    refine ⟨fun hsum ↦ ?_, fun ⟨hx, hy⟩ ↦ point_add_of_x_eq_of_y_eq h₁ h₂ hx hy⟩
    by_contra hnot
    have hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂ := fun hx hy ↦ hnot ⟨hx, hy⟩
    rw [point_add_some_of_ne h₁ h₂ hxy] at hsum
    exact point_some_ne_zero (nonsingular_add_of_nonsingular h₁ h₂ hxy) hsum

/-- Variant of left-inverse cancellation: `-P₁ + P₂ = 0` holds if and only if `P₁ = P₂`. -/
theorem point_neg_add_eq_zero_iff (W : WeierstrassCurve F) (P₁ P₂ : W.toAffine.Point) :
    -P₁ + P₂ = 0 ↔ P₁ = P₂ := by
  rw [point_add_eq_zero_iff W (-P₁) P₂]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' := congr_arg Neg.neg h
    rw [point_neg_involutive W P₁, point_neg_involutive W P₂] at h'
    exact h'
  · rintro rfl
    rfl

end PointCancellation

/-! ### Explicit polynomial division and `R[W] / ⟨X - x, Y - y⟩ ≃ₐ[R] R` -/

section QuotientXYIdeal

variable {R : Type u} [CommRing R]

/-- When `(x, y)` satisfies the Weierstrass equation `W(x, y) = 0`, the bivariate Weierstrass
polynomial `W(X, Y)` decomposes explicitly in `R[X][Y]` as an `R[X, Y]`-linear combination of
`X - x` and `Y - y`. -/
theorem weierstrassPolynomial_eq_linear_comb {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) :
    W.toAffine.polynomial =
      C (C (W.a₁ * y) - (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄))) *
          C (X - C x) +
        (C (C y) - W.toAffine.negPolynomial) * (Y - C (C y)) := by
  have heq : y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := by
    rw [← evalEval_polynomial_eq W x y]
    exact h
  have hc : C (C (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) : R[X]) = (0 : R[X][Y]) := by
    rw [heq, C_0, C_0]
  change Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) =
    C (C (W.a₁ * y) - (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄))) *
        C (X - C x) +
      (C (C y) - (-(Y : R[X][Y]) - C (C W.a₁ * X + C W.a₃))) * (Y - C (C y))
  simp only [C_add, C_sub, C_mul, C_pow] at hc ⊢
  linear_combination hc

/-- If `W(x, y) = 0`, then `W(X, Y)` belongs to the bivariate ideal `⟨X - x, Y - y⟩` in
`R[X][Y]`. -/
theorem weierstrassPolynomial_mem_span_X_sub_Y_sub {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) :
    W.toAffine.polynomial ∈ Ideal.span ({C (X - C x), Y - C (C y)} : Set R[X][Y]) := by
  rw [weierstrassPolynomial_eq_linear_comb h]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The `R`-algebra evaluation homomorphism `R[X][Y] →ₐ[R] R` evaluating `X ↦ x` and `Y ↦ y`. -/
noncomputable def evalXYAlgHom (x y : R) : R[X][Y] →ₐ[R] R where
  toFun p := (p.eval (C y)).eval x
  map_one' := by simp
  map_mul' p q := by simp
  map_zero' := by simp
  map_add' p q := by simp
  commutes' r := by
    change ((algebraMap R R[X][Y] r).eval (C y)).eval x = r
    rw [IsScalarTower.algebraMap_apply R R[X] R[X][Y]]
    simp

/-- Underlying function description of `evalXYAlgHom`. -/
theorem evalXYAlgHom_def (x y : R) :
    ⇑(evalXYAlgHom x y) = fun p : R[X][Y] ↦ (p.eval (C y)).eval x := by
  rfl

/-- Applying `evalXYAlgHom x y` to `p` evaluates `Y` at `C y` and `X` at `x`. -/
@[simp]
theorem evalXYAlgHom_apply (x y : R) (p : R[X][Y]) :
    evalXYAlgHom x y p = (p.eval (C y)).eval x := by
  rfl

/-- Bivariate evaluation `evalXYAlgHom x y : R[X][Y] →ₐ[R] R` is surjective. -/
theorem evalXYAlgHom_surjective (x y : R) : Function.Surjective (evalXYAlgHom x y) :=
  fun r ↦ ⟨C (C r), by simp⟩

/-- The kernel of bivariate evaluation `evalXYAlgHom x y` in `R[X][Y]` is the ideal
`⟨X - x, Y - y⟩`, proved by Euclidean division by `Y - y` in `(R[X])[Y]` followed by division by
`X - x` in `R[X]`. -/
theorem ker_evalXYAlgHom (x y : R) :
    RingHom.ker (evalXYAlgHom x y) =
      Ideal.span ({C (X - C x), Y - C (C y)} : Set R[X][Y]) := by
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker, evalXYAlgHom_apply] at hp
    rcases X_sub_C_dvd_sub_C_eval (p := p) (a := C y) with ⟨qY, hqY⟩
    rcases X_sub_C_dvd_sub_C_eval (p := p.eval (C y)) (a := x) with ⟨qX, hqX⟩
    rw [hp, C_0, sub_zero] at hqX
    have hp_decomp : p = C (X - C x) * C qX + (Y - C (C y)) * qY := by
      have hC : C (p.eval (C y)) = C (X - C x) * C qX := by rw [hqX, C_mul]
      change p = C (X - C x) * C qX + ((Y : R[X][Y]) - C (C y)) * qY
      linear_combination hqY + hC
    rw [hp_decomp]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rw [Ideal.span_le]
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, evalXYAlgHom_apply]
      simp
    · rw [SetLike.mem_coe, RingHom.mem_ker, evalXYAlgHom_apply]
      simp

private noncomputable def mkCoordAlgHom (W : WeierstrassCurve R) :
    R[X][Y] →ₐ[R] W.toAffine.CoordinateRing :=
  (AdjoinRoot.mkₐ W.toAffine.polynomial).restrictScalars R

private lemma mkCoordAlgHom_surjective (W : WeierstrassCurve R) :
    Function.Surjective (mkCoordAlgHom W) :=
  AdjoinRoot.mk_surjective

private lemma ker_mkCoordAlgHom (W : WeierstrassCurve R) :
    RingHom.ker (mkCoordAlgHom W) = Ideal.span ({W.toAffine.polynomial} : Set R[X][Y]) := by
  ext p
  rw [RingHom.mem_ker]
  change AdjoinRoot.mk W.toAffine.polynomial p = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]

/-- Canonical `R`-algebra isomorphism identifying `W.toAffine.CoordinateRing` with the quotient
`R[X][Y] ⧸ ⟨W(X, Y)⟩`. -/
noncomputable def coordinateRingEquivQuotient (W : WeierstrassCurve R) :
    W.toAffine.CoordinateRing ≃ₐ[R]
      (R[X][Y] ⧸ Ideal.span ({W.toAffine.polynomial} : Set R[X][Y])) :=
  ((Ideal.quotientEquivAlgOfEq R (ker_mkCoordAlgHom W).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (mkCoordAlgHom_surjective W))).symm

/-- Applying `coordinateRingEquivQuotient W` to `AdjoinRoot.mk W.toAffine.polynomial p` gives the
quotient class of `p` modulo `⟨W(X, Y)⟩`. -/
@[simp]
theorem coordinateRingEquivQuotient_mk (W : WeierstrassCurve R) (p : R[X][Y]) :
    coordinateRingEquivQuotient W (AdjoinRoot.mk W.toAffine.polynomial p) =
      Ideal.Quotient.mk (Ideal.span ({W.toAffine.polynomial} : Set R[X][Y])) p := by
  change ((Ideal.quotientEquivAlgOfEq R (ker_mkCoordAlgHom W).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (mkCoordAlgHom_surjective W))).symm
      (mkCoordAlgHom W p) = _
  rw [AlgEquiv.symm_trans_apply, Ideal.quotientKerAlgEquivOfSurjective_symm_apply,
    Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk]

private lemma map_XYIdeal_coordinateRingEquivQuotient (W : WeierstrassCurve R) (x y : R) :
    (Ideal.span ({C (X - C x), Y - C (C y)} : Set R[X][Y])).map
        (Ideal.Quotient.mkₐ R (Ideal.span ({W.toAffine.polynomial} : Set R[X][Y]))) =
      (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)).map
        (coordinateRingEquivQuotient W : W.toAffine.CoordinateRing →+*
          R[X][Y] ⧸ Ideal.span ({W.toAffine.polynomial} : Set R[X][Y])) := by
  change (Ideal.span ({C (X - C x), Y - C (C y)} : Set R[X][Y])).map
      (Ideal.Quotient.mk (Ideal.span ({W.toAffine.polynomial} : Set R[X][Y]))) =
    (Ideal.span {AdjoinRoot.mk W.toAffine.polynomial (C (X - C x)),
        AdjoinRoot.mk W.toAffine.polynomial (Y - C (C y))}).map
      (coordinateRingEquivQuotient W : W.toAffine.CoordinateRing →+* _)
  rw [Ideal.map_span, Ideal.map_span, Set.image_pair, Set.image_pair]
  simp only [RingHom.coe_coe, coordinateRingEquivQuotient_mk]

/-- Explicit `R`-algebra isomorphism `(R[W] ⧸ ⟨X - x, Y - y⟩) ≃ₐ[R] R` for any point `(x, y)`
satisfying `W(x, y) = 0`, constructed by composing the third isomorphism theorem
`DoubleQuot.quotQuotEquivQuotOfLEₐ` with the first isomorphism theorem
`Ideal.quotientKerAlgEquivOfSurjective` for `evalXYAlgHom x y`. -/
noncomputable def quotientXYIdealAlgEquiv {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) :
    (W.toAffine.CoordinateRing ⧸
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)) ≃ₐ[R] R :=
  ((Ideal.quotientEquivAlg
      (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y))
      ((Ideal.span ({C (X - C x), Y - C (C y)} : Set R[X][Y])).map
        (Ideal.Quotient.mkₐ R (Ideal.span ({W.toAffine.polynomial} : Set R[X][Y]))))
      (coordinateRingEquivQuotient W)
      (map_XYIdeal_coordinateRingEquivQuotient W x y)).trans
    (DoubleQuot.quotQuotEquivQuotOfLEₐ R
      ((Ideal.span_singleton_le_iff_mem _).mpr
        (weierstrassPolynomial_mem_span_X_sub_Y_sub h)))).trans
    ((Ideal.quotientEquivAlgOfEq R (ker_evalXYAlgHom x y).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (evalXYAlgHom_surjective x y)))

/-- Applying `quotientXYIdealAlgEquiv h` to the residue class of `AdjoinRoot.mk _ p` evaluates `p`
at `(x, y)`. -/
@[simp]
theorem quotientXYIdealAlgEquiv_mk {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) (p : R[X][Y]) :
    quotientXYIdealAlgEquiv h
        (Ideal.Quotient.mk
          (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y))
          (AdjoinRoot.mk W.toAffine.polynomial p)) =
      (p.eval (C y)).eval x := by
  unfold quotientXYIdealAlgEquiv
  simp only [AlgEquiv.trans_apply]
  rw [Ideal.quotientEquivAlg_mk, coordinateRingEquivQuotient_mk]
  have hqq :
      Ideal.Quotient.mk
          ((Ideal.span ({C (X - C x), Y - C (C y)} : Set R[X][Y])).map
            (Ideal.Quotient.mkₐ R (Ideal.span ({W.toAffine.polynomial} : Set R[X][Y]))))
          (Ideal.Quotient.mk (Ideal.span ({W.toAffine.polynomial} : Set R[X][Y])) p) =
        DoubleQuot.quotQuotMk
          (Ideal.span ({W.toAffine.polynomial} : Set R[X][Y]))
          (Ideal.span ({C (X - C x), Y - C (C y)} : Set R[X][Y])) p :=
    rfl
  rw [hqq, DoubleQuot.coe_quotQuotEquivQuotOfLEₐ, DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk,
    Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk, evalXYAlgHom_apply]

/-- Over a field `F`, for any point `(x, y)` on `W`, the quotient `F[W] ⧸ ⟨X - x, Y - y⟩` is
finite-dimensional over `F` (preventing `Module.finrank` totalization to `0`). -/
theorem finiteDimensional_quotient_XYIdeal {F : Type u} [Field F] {W : WeierstrassCurve F}
    {x y : F} (h : W.toAffine.Equation x y) :
    FiniteDimensional F
      (W.toAffine.CoordinateRing ⧸
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)) :=
  Module.Finite.equiv (quotientXYIdealAlgEquiv h).toLinearEquiv.symm

/-- Over a field `F`, for any point `(x, y)` on `W`, `dim_F (F[W] ⧸ ⟨X - x, Y - y⟩) = 1`. -/
theorem finrank_quotient_XYIdeal_eq_one {F : Type u} [Field F] {W : WeierstrassCurve F}
    {x y : F} (h : W.toAffine.Equation x y) :
    Module.finrank F
        (W.toAffine.CoordinateRing ⧸
          WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)) = 1 := by
  rw [(quotientXYIdealAlgEquiv h).toLinearEquiv.finrank_eq, Module.finrank_self]

end QuotientXYIdeal

/-! ### Non-principality of `⟨X - x, Y - y⟩` via norm degree and quotient dimension -/

section NonPrincipality

variable {F : Type u} [Field F]

/-- Over a field `F`, for any `(x, y)` satisfying `W(x, y) = 0` and any `f ∈ F[W]`, the principal
ideal `⟨f⟩` cannot equal `⟨X - x, Y - y⟩`. -/
theorem not_span_singleton_eq_XYIdeal {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Equation x y) (f : W.toAffine.CoordinateRing) :
    Ideal.span ({f} : Set W.toAffine.CoordinateRing) ≠
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) := by
  intro hf_eq
  by_cases hf : f = 0
  · subst hf
    have _ : FiniteDimensional F
        (W.toAffine.CoordinateRing ⧸
          WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)) :=
      finiteDimensional_quotient_XYIdeal h
    have hfin0 : FiniteDimensional F
        (W.toAffine.CoordinateRing ⧸
          Ideal.span ({(0 : W.toAffine.CoordinateRing)} : Set W.toAffine.CoordinateRing)) :=
      Module.Finite.equiv (Ideal.quotientEquivAlgOfEq F hf_eq).toLinearEquiv.symm
    exact not_finiteDimensional_quotient_span_zero W hfin0
  · have hdeg : (Algebra.norm F[X] f).natDegree = 1 := by
      rw [finrank_quotient_span_eq_natDegree_norm_of_ne_zero W hf,
        (Ideal.quotientEquivAlgOfEq F hf_eq).toLinearEquiv.finrank_eq,
        finrank_quotient_XYIdeal_eq_one h]
    exact natDegree_norm_ne_one W f hdeg

/-- Over a field `F`, for any point `(x, y)` satisfying `W(x, y) = 0`, the ideal
`⟨X - x, Y - y⟩` in `F[W]` is not principal. -/
theorem not_isPrincipal_XYIdeal {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Equation x y) :
    ¬(WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)).IsPrincipal := by
  rintro ⟨⟨f, hf⟩⟩
  exact not_span_singleton_eq_XYIdeal h f hf.symm

end NonPrincipality

/-! ### Alternative Smith-free ideal-norm proof of non-principality -/

section SmithFreeIdealNorm

variable {R : Type u} [CommRing R]

/-- The ideal in `R[W]` generated by `(X - x)²`, `(X - x)((Y - y) + (σ_X(Y) - y))`, and
`(Y - y)(σ_X(Y) - y)`, representing the ideal generated by norms of elements in
`⟨X - x, Y - y⟩`. -/
noncomputable def xyNormIdeal (W : WeierstrassCurve R) (x y : R) :
    Ideal W.toAffine.CoordinateRing :=
  Ideal.span
    {WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x ^ 2,
      WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x *
        (WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) +
          AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))),
      WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) *
        AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))}

/-- Explicit span definition of `xyNormIdeal`. -/
theorem xyNormIdeal_def (W : WeierstrassCurve R) (x y : R) :
    xyNormIdeal W x y =
      Ideal.span
        {WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x ^ 2,
          WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x *
            (WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) +
              AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))),
          WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) *
            AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))} := by
  rfl

private lemma YClass_mul_mk_negPolynomial_sub {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) :
    WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) *
        AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y)) =
      AdjoinRoot.mk W.toAffine.polynomial
          (C (C (W.a₁ * y) - (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)))) *
        WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x := by
  have hlin : (0 : W.toAffine.CoordinateRing) =
      AdjoinRoot.mk W.toAffine.polynomial
          (C (C (W.a₁ * y) - (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)))) *
        AdjoinRoot.mk W.toAffine.polynomial (C (X - C x)) +
      AdjoinRoot.mk W.toAffine.polynomial (C (C y) - W.toAffine.negPolynomial) *
        AdjoinRoot.mk W.toAffine.polynomial (Y - C (C y)) := by
    rw [← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_add (AdjoinRoot.mk W.toAffine.polynomial),
      ← weierstrassPolynomial_eq_linear_comb h, AdjoinRoot.mk_self]
  have hneg :
      AdjoinRoot.mk W.toAffine.polynomial (C (C y) - W.toAffine.negPolynomial) =
        -AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y)) := by
    rw [← RingHom.map_neg (AdjoinRoot.mk W.toAffine.polynomial), neg_sub]
  change AdjoinRoot.mk W.toAffine.polynomial (Y - C (C y)) *
      AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y)) =
    AdjoinRoot.mk W.toAffine.polynomial
        (C (C (W.a₁ * y) - (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)))) *
      AdjoinRoot.mk W.toAffine.polynomial (C (X - C x))
  rw [hneg] at hlin
  linear_combination hlin

private lemma YClass_add_mk_negPolynomial_sub (W : WeierstrassCurve R) (x y : R) :
    WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) +
        AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y)) =
      -algebraMap R W.toAffine.CoordinateRing (W.toAffine.polynomialY.evalEval x y) -
        algebraMap R W.toAffine.CoordinateRing W.a₁ *
          WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x := by
  rw [evalEval_polynomialY_eq]
  have hpoly :
      (Y - C (C y)) + (W.toAffine.negPolynomial - C (C y)) =
        -C (C (2 * y + W.a₁ * x + W.a₃)) - C (C W.a₁) * C (X - C x) := by
    change (Y - C (C y)) + (-(Y : R[X][Y]) - C (C W.a₁ * X + C W.a₃) - C (C y)) =
      -C (C (2 * y + W.a₁ * x + W.a₃)) - C (C W.a₁) * C (X - C x)
    simp only [C_add, C_sub, C_mul, map_ofNat]
    ring
  have halg : ∀ r : R,
      AdjoinRoot.mk W.toAffine.polynomial (C (C r)) =
        algebraMap R W.toAffine.CoordinateRing r := by
    intro r
    rw [IsScalarTower.algebraMap_apply R R[X] W.toAffine.CoordinateRing,
      Polynomial.algebraMap_eq, AdjoinRoot.algebraMap_eq]
    rfl
  calc
    WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) +
        AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))
      = AdjoinRoot.mk W.toAffine.polynomial
          ((Y - C (C y)) + (W.toAffine.negPolynomial - C (C y))) :=
        (map_add (AdjoinRoot.mk W.toAffine.polynomial) _ _).symm
    _ = AdjoinRoot.mk W.toAffine.polynomial
          (-C (C (2 * y + W.a₁ * x + W.a₃)) - C (C W.a₁) * C (X - C x)) := by rw [hpoly]
    _ = -algebraMap R W.toAffine.CoordinateRing (2 * y + W.a₁ * x + W.a₃) -
          algebraMap R W.toAffine.CoordinateRing W.a₁ *
            WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x := by
        rw [map_sub, map_neg, map_mul, halg, halg]
        rfl

/-- Over a field `F`, for any nonsingular affine point `(x, y)` on `W`, `xyNormIdeal W x y` equals
the linear ideal `⟨X - x⟩` in `F[W]`. -/
theorem xyNormIdeal_eq_XIdeal {F : Type u} [Field F] {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    xyNormIdeal W x y = WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x := by
  set u := WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x
  set v := WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y)
  set v' := AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))
  refine le_antisymm ?_ ?_
  · rw [xyNormIdeal_def, Ideal.span_le]
    rintro g (rfl | rfl | rfl)
    · change u ^ 2 ∈ Ideal.span {u}
      rw [sq]
      exact Ideal.mul_mem_left _ u (Ideal.mem_span_singleton_self u)
    · change u * (v + v') ∈ Ideal.span {u}
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self u)
    · change v * v' ∈ Ideal.span {u}
      rw [YClass_mul_mk_negPolynomial_sub h.1]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self u)
  · change Ideal.span {u} ≤ xyNormIdeal W x y
    rw [Ideal.span_singleton_le_iff_mem]
    have hg₁ : u ^ 2 ∈ xyNormIdeal W x y :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hg₂ : u * (v + v') ∈ xyNormIdeal W x y :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hg₃ : v * v' ∈ xyNormIdeal W x y :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rcases h.2 with hWX | hWY
    · have hQ :
          C (W.a₁ * y) - (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) =
            C (W.toAffine.polynomialX.evalEval x y) - (X + C (2 * x + W.a₂)) * (X - C x) := by
        rw [evalEval_polynomialX_eq]
        simp only [C_add, C_sub, C_mul, C_pow, map_ofNat]
        ring
      have hvv' :
          v * v' =
            algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialX.evalEval x y) * u -
              AdjoinRoot.mk W.toAffine.polynomial (C (X + C (2 * x + W.a₂))) * u ^ 2 := by
        rw [YClass_mul_mk_negPolynomial_sub h.1, hQ, C_sub, C_mul, map_sub, map_mul]
        have halg :
            AdjoinRoot.mk W.toAffine.polynomial (C (C (W.toAffine.polynomialX.evalEval x y))) =
              algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialX.evalEval x y) := by
          rw [IsScalarTower.algebraMap_apply F F[X] W.toAffine.CoordinateRing,
            Polynomial.algebraMap_eq, AdjoinRoot.algebraMap_eq]
          rfl
        rw [halg]
        change (algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialX.evalEval x y) -
            AdjoinRoot.mk W.toAffine.polynomial (C (X + C (2 * x + W.a₂))) * u) * u = _
        ring
      have hcu :
          algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialX.evalEval x y) * u ∈
            xyNormIdeal W x y := by
        have hlin :
            algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialX.evalEval x y) * u =
              v * v' +
                AdjoinRoot.mk W.toAffine.polynomial (C (X + C (2 * x + W.a₂))) * u ^ 2 := by
          linear_combination -hvv'
        rw [hlin]
        exact Ideal.add_mem _ hg₃ (Ideal.mul_mem_left _ _ hg₁)
      have hinv := Ideal.mul_mem_left (xyNormIdeal W x y)
        (algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialX.evalEval x y)⁻¹) hcu
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hWX, map_one, one_mul] at hinv
      exact hinv
    · have huv :
          u * (v + v') =
            -algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialY.evalEval x y) * u -
              algebraMap F W.toAffine.CoordinateRing W.a₁ * u ^ 2 := by
        rw [YClass_add_mk_negPolynomial_sub W x y]
        ring
      have hdu :
          algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialY.evalEval x y) * u ∈
            xyNormIdeal W x y := by
        have hlin :
            algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialY.evalEval x y) * u =
              -(u * (v + v')) - algebraMap F W.toAffine.CoordinateRing W.a₁ * u ^ 2 := by
          linear_combination huv
        rw [hlin]
        exact Ideal.sub_mem _ (Submodule.neg_mem _ hg₂) (Ideal.mul_mem_left _ _ hg₁)
      have hinv := Ideal.mul_mem_left (xyNormIdeal W x y)
        (algebraMap F W.toAffine.CoordinateRing (W.toAffine.polynomialY.evalEval x y)⁻¹) hdu
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hWY, map_one, one_mul] at hinv
      exact hinv

/-- In `R[W]`, the `R[X]`-algebra norm of `p(X) • 1 + q(X) • Y` embeds as the product of
`p(X) + q(X) Y` with its vertical conjugate `p(X) + q(X) σ_X(Y)`. -/
theorem algebraMap_norm_smul_basis_eq (W : WeierstrassCurve R) (p q : R[X]) :
    algebraMap R[X] W.toAffine.CoordinateRing
        (Algebra.norm R[X]
          (p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y)) =
      AdjoinRoot.mk W.toAffine.polynomial (C p + C q * Y) *
        AdjoinRoot.mk W.toAffine.polynomial (C p + C q * W.toAffine.negPolynomial) := by
  rw [norm_smul_basis_eq W p q]
  have hpoly :
      (C p + C q * Y) * (C p + C q * W.toAffine.negPolynomial) =
        C (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
            q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) -
          C (q ^ 2) * W.toAffine.polynomial := by
    change (C p + C q * Y) * (C p + C q * (-(Y : R[X][Y]) - C (C W.a₁ * X + C W.a₃))) =
      C (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
          q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) -
        C (q ^ 2) *
          (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
            C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))
    simp only [C_sub, C_mul, C_pow]
    ring
  change algebraMap R[X] W.toAffine.CoordinateRing
      (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
        q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) =
    AdjoinRoot.mk W.toAffine.polynomial (C p + C q * Y) *
      AdjoinRoot.mk W.toAffine.polynomial (C p + C q * W.toAffine.negPolynomial)
  have hs :
      AdjoinRoot.mk W.toAffine.polynomial
          (C (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
              q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) -
            C (q ^ 2) * W.toAffine.polynomial) =
        algebraMap R[X] W.toAffine.CoordinateRing
          (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
            q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) := by
    rw [RingHom.map_sub (AdjoinRoot.mk W.toAffine.polynomial),
      RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      AdjoinRoot.mk_self, mul_zero, sub_zero, AdjoinRoot.algebraMap_eq]
    rfl
  rw [← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial), hpoly, hs]

private lemma algebraMap_norm_smul_XYClass_eq (W : WeierstrassCurve R) (x y : R)
    (P₁ q : R[X]) :
    algebraMap R[X] W.toAffine.CoordinateRing
        (Algebra.norm R[X]
          (P₁ • WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x +
            q • WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y))) =
      (P₁ ^ 2) • WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x ^ 2 +
        (P₁ * q) •
          (WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x *
            (WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) +
              AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y)))) +
        (q ^ 2) •
          (WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) *
            AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))) := by
  let p : R[X] := P₁ * (X - C x) - C y * q
  have hg_eq :
      P₁ • WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x +
          q • WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) =
        p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y := by
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    change AdjoinRoot.mk W.toAffine.polynomial (C P₁) *
          AdjoinRoot.mk W.toAffine.polynomial (C (X - C x)) +
        AdjoinRoot.mk W.toAffine.polynomial (C q) *
          AdjoinRoot.mk W.toAffine.polynomial (Y - C (C y)) =
      AdjoinRoot.mk W.toAffine.polynomial (C p) * 1 +
        AdjoinRoot.mk W.toAffine.polynomial (C q) * AdjoinRoot.mk W.toAffine.polynomial Y
    rw [mul_one, ← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_add (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_add (AdjoinRoot.mk W.toAffine.polynomial)]
    congr 1
    simp only [p, C_sub, C_mul]
    ring
  rw [hg_eq, algebraMap_norm_smul_basis_eq W p q]
  have hpY :
      AdjoinRoot.mk W.toAffine.polynomial (C p + C q * Y) =
        P₁ • WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x +
          q • WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) := by
    have hpoly : C p + C q * Y = C P₁ * C (X - C x) + C q * (Y - C (C y)) := by
      simp only [p, C_sub, C_mul]
      ring
    rw [hpoly, map_add, map_mul, map_mul]
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rfl
  have hpNeg :
      AdjoinRoot.mk W.toAffine.polynomial (C p + C q * W.toAffine.negPolynomial) =
        P₁ • WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x +
          q • AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y)) := by
    have hpoly :
        C p + C q * W.toAffine.negPolynomial =
          C P₁ * C (X - C x) + C q * (W.toAffine.negPolynomial - C (C y)) := by
      simp only [p, C_sub, C_mul]
      ring
    rw [hpoly, map_add, map_mul, map_mul]
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rfl
  rw [hpY, hpNeg]
  simp only [Algebra.smul_def, map_pow, map_mul]
  ring

private lemma exists_smul_XYClass_of_mem_XYIdeal {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) {g : W.toAffine.CoordinateRing}
    (hg : g ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)) :
    ∃ P₁ q : R[X],
      g = P₁ • WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x +
        q • WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) := by
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let p : R[X] := b.repr g 0
  let q : R[X] := b.repr g 1
  have hg_basis : p • (1 : W.toAffine.CoordinateRing) +
      q • AdjoinRoot.mk W.toAffine.polynomial Y = g := eq_smul_basis_repr W g
  let P : R[X] := p + C y * q
  have hg_P :
      g = AdjoinRoot.mk W.toAffine.polynomial (C P) +
        q • WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) := by
    rw [← hg_basis]
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    change AdjoinRoot.mk W.toAffine.polynomial (C p) * 1 +
        AdjoinRoot.mk W.toAffine.polynomial (C q) * AdjoinRoot.mk W.toAffine.polynomial Y =
      AdjoinRoot.mk W.toAffine.polynomial (C P) +
        AdjoinRoot.mk W.toAffine.polynomial (C q) *
          AdjoinRoot.mk W.toAffine.polynomial (Y - C (C y))
    rw [mul_one, ← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_add (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_mul (AdjoinRoot.mk W.toAffine.polynomial),
      ← RingHom.map_add (AdjoinRoot.mk W.toAffine.polynomial)]
    congr 1
    simp only [P, C_add, C_mul]
    ring
  have hP_mem :
      AdjoinRoot.mk W.toAffine.polynomial (C P) ∈
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) := by
    have hsub :
        AdjoinRoot.mk W.toAffine.polynomial (C P) =
          g - q • WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y) := by
      linear_combination -hg_P
    rw [hsub]
    refine Ideal.sub_mem _ hg ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hP_eval : P.eval x = 0 := by
    have hq0 :
        Ideal.Quotient.mk
            (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y))
            (AdjoinRoot.mk W.toAffine.polynomial (C P)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hP_mem
    have hev := congr_arg (quotientXYIdealAlgEquiv h) hq0
    rw [quotientXYIdealAlgEquiv_mk, map_zero, eval_C] at hev
    exact hev
  rcases X_sub_C_dvd_sub_C_eval (p := P) (a := x) with ⟨P₁, hP₁⟩
  rw [hP_eval, C_0, sub_zero] at hP₁
  refine ⟨P₁, q, ?_⟩
  rw [hg_P, hP₁, mul_comm (X - C x) P₁, C_mul, map_mul]
  simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  rfl

/-- When `W(x, y) = 0`, `xyNormIdeal W x y` coincides with the ideal in `R[W]` spanned by the
`R[X]`-norms of all elements of `⟨X - x, Y - y⟩`. -/
theorem xyNormIdeal_eq_span_range_norm {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) :
    xyNormIdeal W x y =
      Ideal.span
        (Set.range fun g : WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) ↦
          algebraMap R[X] W.toAffine.CoordinateRing (Algebra.norm R[X] g.1)) := by
  set I := Ideal.span
    (Set.range fun g : WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) ↦
      algebraMap R[X] W.toAffine.CoordinateRing (Algebra.norm R[X] g.1))
  set u := WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x
  set v := WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine (C y)
  set v' := AdjoinRoot.mk W.toAffine.polynomial (W.toAffine.negPolynomial - C (C y))
  have hu_mem : u ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hv_mem : v ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hnorm_mem :
      ∀ (g : W.toAffine.CoordinateRing)
        (hg : g ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y)),
        algebraMap R[X] W.toAffine.CoordinateRing (Algebra.norm R[X] g) ∈ I :=
    fun g hg ↦ Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [xyNormIdeal_def, Ideal.span_le]
    have hg₁ : u ^ 2 ∈ I := by
      have hn := algebraMap_norm_smul_XYClass_eq W x y 1 0
      simp only [one_smul, zero_smul, add_zero, one_pow, mul_zero, sq (0 : R[X])] at hn
      dsimp only [u]
      rw [← hn]
      exact hnorm_mem u hu_mem
    have hg₃ : v * v' ∈ I := by
      have hn := algebraMap_norm_smul_XYClass_eq W x y 0 1
      simp only [zero_smul, one_smul, zero_add, sq (0 : R[X]), zero_mul, one_pow] at hn
      dsimp only [v, v']
      rw [← hn]
      exact hnorm_mem v hv_mem
    have hg₂ : u * (v + v') ∈ I := by
      have hn := algebraMap_norm_smul_XYClass_eq W x y 1 1
      simp only [one_smul, one_pow, mul_one] at hn
      dsimp only [u, v, v']
      have hsub :
          u * (v + v') =
            algebraMap R[X] W.toAffine.CoordinateRing (Algebra.norm R[X] (u + v)) -
              u ^ 2 - v * v' := by
        dsimp only [u, v, v'] at hn ⊢
        linear_combination -hn
      rw [hsub]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ (hnorm_mem (u + v) (Ideal.add_mem _ hu_mem hv_mem))
        hg₁) hg₃
    rintro z (rfl | rfl | rfl)
    · exact hg₁
    · exact hg₂
    · exact hg₃
  · rw [Ideal.span_le]
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    dsimp only
    rcases exists_smul_XYClass_of_mem_XYIdeal h hg with ⟨P₁, q, rfl⟩
    rw [algebraMap_norm_smul_XYClass_eq W x y P₁ q]
    simp only [Algebra.smul_def]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))

private lemma dvd_of_algebraMap_mem_span_algebraMap (W : WeierstrassCurve R) {a b : R[X]}
    (hmem :
      algebraMap R[X] W.toAffine.CoordinateRing a ∈
        Ideal.span ({algebraMap R[X] W.toAffine.CoordinateRing b} :
          Set W.toAffine.CoordinateRing)) :
    b ∣ a := by
  rcases Ideal.mem_span_singleton.mp hmem with ⟨z, hz⟩
  let bas := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let pz : R[X] := bas.repr z 0
  let qz : R[X] := bas.repr z 1
  have hz_eq : pz • (1 : W.toAffine.CoordinateRing) +
      qz • AdjoinRoot.mk W.toAffine.polynomial Y = z := eq_smul_basis_repr W z
  have hprod :
      algebraMap R[X] W.toAffine.CoordinateRing b * z =
        (b * pz) • (1 : W.toAffine.CoordinateRing) +
          (b * qz) • AdjoinRoot.mk W.toAffine.polynomial Y := by
    rw [← hz_eq]
    simp only [Algebra.smul_def, map_mul]
    ring
  have ha :
      algebraMap R[X] W.toAffine.CoordinateRing a =
        a • (1 : W.toAffine.CoordinateRing) +
          (0 : R[X]) • AdjoinRoot.mk W.toAffine.polynomial Y := by
    simp [Algebra.smul_def]
  rw [hprod, ha] at hz
  have hc0 := congr_arg (fun w ↦ bas.repr w 0) hz
  rw [(basis_repr_smul W a 0).1, (basis_repr_smul W (b * pz) (b * qz)).1] at hc0
  exact ⟨pz, hc0⟩

/-- Alternative Smith-free proof that `⟨X - x, Y - y⟩` is never principal for a nonsingular point
`(x, y)` on `W` over any field `F`: if `⟨X - x, Y - y⟩ = ⟨f⟩`, then `xyNormIdeal W x y` equals
both `⟨X - x⟩` and `⟨Nm(f)⟩` in `F[W]`, forcing `X - x` and `Nm(f)` to be associated in `F[X]`
and hence `(Nm(f)).natDegree = 1`, contradicting `natDegree_norm_ne_one` without invoking Smith
normal form. -/
theorem not_span_singleton_eq_XYIdeal_via_idealNorm {F : Type u} [Field F]
    {W : WeierstrassCurve F} {x y : F} (h : W.toAffine.Nonsingular x y)
    (f : W.toAffine.CoordinateRing) :
    Ideal.span ({f} : Set W.toAffine.CoordinateRing) ≠
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) := by
  intro hf_eq
  let N : F[X] := Algebra.norm F[X] f
  have hnorm_ideal :
      xyNormIdeal W x y =
        Ideal.span ({algebraMap F[X] W.toAffine.CoordinateRing N} :
          Set W.toAffine.CoordinateRing) := by
    rw [xyNormIdeal_eq_span_range_norm h.1]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      dsimp only
      rw [← hf_eq, Ideal.mem_span_singleton] at hg
      rcases hg with ⟨c, rfl⟩
      rw [map_mul (Algebra.norm F[X]) f c, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_singleton_le_iff_mem]
      have hf_mem : f ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) := by
        rw [← hf_eq]
        exact Ideal.mem_span_singleton_self f
      exact Ideal.subset_span ⟨⟨f, hf_mem⟩, rfl⟩
  have hX_eq_N :
      Ideal.span ({algebraMap F[X] W.toAffine.CoordinateRing (X - C x)} :
          Set W.toAffine.CoordinateRing) =
        Ideal.span ({algebraMap F[X] W.toAffine.CoordinateRing N} :
          Set W.toAffine.CoordinateRing) := by
    change WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x = _
    rw [← xyNormIdeal_eq_XIdeal h, hnorm_ideal]
  have hdvd₁ : N ∣ X - C x := by
    refine dvd_of_algebraMap_mem_span_algebraMap W ?_
    rw [← hX_eq_N]
    exact Ideal.mem_span_singleton_self _
  have hdvd₂ : X - C x ∣ N := by
    refine dvd_of_algebraMap_mem_span_algebraMap W ?_
    rw [hX_eq_N]
    exact Ideal.mem_span_singleton_self _
  have hassoc : Associated (X - C x) N := associated_of_dvd_dvd hdvd₂ hdvd₁
  rcases hassoc with ⟨u, hu⟩
  have hN_deg : N.natDegree = 1 := by
    rw [← hu]
    have hX_ne : (X - C x : F[X]) ≠ 0 := X_sub_C_ne_zero x
    have hu_ne : (u : F[X]) ≠ 0 := u.isUnit.ne_zero
    rw [natDegree_mul hX_ne hu_ne, natDegree_X_sub_C, natDegree_eq_zero_of_isUnit u.isUnit,
      add_zero]
  exact natDegree_norm_ne_one W f hN_deg

end SmithFreeIdealNorm

/-! ### Injectivity of `W(F) → Cl(F[W])` and the abelian group law -/

section GroupLaw

variable {F : Type u} [Field F] [DecidableEq F]

omit [DecidableEq F] in
/-- For every nonsingular affine point `(x, y)` on `W`, the invertible fractional ideal
`XYIdeal' h` represents a non-trivial ideal class in `ClassGroup W.toAffine.CoordinateRing`. -/
theorem mk_XYIdeal'_ne_one {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    ClassGroup.mk W.toAffine.FunctionField
        (WeierstrassCurve.Affine.CoordinateRing.XYIdeal' (W := W.toAffine) h) ≠ 1 := by
  intro hmk
  have hcoe :
      ((WeierstrassCurve.Affine.CoordinateRing.XYIdeal' (W := W.toAffine) h :
          (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) =
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) :=
    rfl
  rcases (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mp hmk with ⟨f, _, hf⟩
  exact not_span_singleton_eq_XYIdeal h.1 f hf.symm

/-- Any additive homomorphism `Φ : W.toAffine.Point →+ Additive (ClassGroup F[W])` sending each
affine point `(x, y)` to the ideal class `[⟨X - x, Y - y⟩]` has trivial kernel (`Φ P = 0 ↔ P = 0`).
-/
theorem pointAddMonoidHom_eq_zero_iff (W : WeierstrassCurve F)
    (Φ : W.toAffine.Point →+ Additive (ClassGroup W.toAffine.CoordinateRing))
    (hΦ : ∀ {x y : F} (h : W.toAffine.Nonsingular x y),
      Φ (WeierstrassCurve.Affine.Point.some x y h) =
        Additive.ofMul
          (ClassGroup.mk W.toAffine.FunctionField
            (WeierstrassCurve.Affine.CoordinateRing.XYIdeal' (W := W.toAffine) h)))
    (P : W.toAffine.Point) :
    Φ P = 0 ↔ P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← point_zero_def W, Φ.map_zero]
    simp
  · refine ⟨fun h0 ↦ ?_, fun hP ↦ (point_some_ne_zero h hP).elim⟩
    rw [hΦ h] at h0
    have h1 :
        ClassGroup.mk W.toAffine.FunctionField
            (WeierstrassCurve.Affine.CoordinateRing.XYIdeal' (W := W.toAffine) h) = 1 :=
      congr_arg Additive.toMul h0
    exact (mk_XYIdeal'_ne_one h h1).elim

/-- Any additive homomorphism `Φ : W.toAffine.Point →+ Additive (ClassGroup F[W])` sending each
affine point `(x, y)` to `[⟨X - x, Y - y⟩]` is injective, proved from `point_neg_add_self`,
`point_neg_add_eq_zero_iff`, and `pointAddMonoidHom_eq_zero_iff` without assuming any group
structure on `W.toAffine.Point`. -/
theorem pointAddMonoidHom_injective (W : WeierstrassCurve F)
    (Φ : W.toAffine.Point →+ Additive (ClassGroup W.toAffine.CoordinateRing))
    (hΦ : ∀ {x y : F} (h : W.toAffine.Nonsingular x y),
      Φ (WeierstrassCurve.Affine.Point.some x y h) =
        Additive.ofMul
          (ClassGroup.mk W.toAffine.FunctionField
            (WeierstrassCurve.Affine.CoordinateRing.XYIdeal' (W := W.toAffine) h))) :
    Function.Injective Φ := by
  have hneg : ∀ P : W.toAffine.Point, Φ (-P) = -Φ P := fun P ↦ by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← Φ.map_add, point_neg_add_self W P, Φ.map_zero]
  intro P₁ P₂ hP
  rw [← point_neg_add_eq_zero_iff W P₁ P₂, ← pointAddMonoidHom_eq_zero_iff W Φ hΦ (-P₁ + P₂),
    Φ.map_add, hneg P₁, hP, neg_add_cancel]

/-- The explicitly constructed homomorphism `pointToClass W` maps `P` to `0` if and only if
`P = 0`. -/
theorem pointToClass_eq_zero_iff (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    pointToClass W P = 0 ↔ P = 0 :=
  pointAddMonoidHom_eq_zero_iff W (pointToClass W)
    (fun h ↦ by rw [pointToClass_some, nonsingularXYIdealUnit_eq_XYIdeal']) P

/-- The explicitly constructed homomorphism
`pointToClass W : W.toAffine.Point →+ Additive (ClassGroup F[W])` is injective. -/
theorem pointToClass_injective (W : WeierstrassCurve F) :
    Function.Injective (pointToClass W) :=
  pointAddMonoidHom_injective W (pointToClass W)
    (fun h ↦ by rw [pointToClass_some, nonsingularXYIdealUnit_eq_XYIdeal'])

/-- The class-group homomorphism `WeierstrassCurve.Affine.Point.toClass` maps `P` to `0` if and
only if `P = 0`. -/
theorem toClass_eq_zero_iff (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.Point.toClass P = 0 ↔ P = 0 :=
  pointAddMonoidHom_eq_zero_iff W WeierstrassCurve.Affine.Point.toClass (fun _ ↦ rfl) P

/-- The class-group homomorphism `WeierstrassCurve.Affine.Point.toClass` on `W.toAffine.Point` is
injective. -/
theorem toClass_injective (W : WeierstrassCurve F) :
    Function.Injective (WeierstrassCurve.Affine.Point.toClass (W := W.toAffine)) :=
  pointAddMonoidHom_injective W WeierstrassCurve.Affine.Point.toClass (fun _ ↦ rfl)

/-- Point addition on `W.toAffine.Point` is commutative, pulled back from `AddCommGroup` on
`Additive (ClassGroup W.toAffine.CoordinateRing)` along `pointToClass_injective`. -/
theorem point_add_comm (W : WeierstrassCurve F) (P₁ P₂ : W.toAffine.Point) :
    P₁ + P₂ = P₂ + P₁ := by
  apply pointToClass_injective W
  rw [(pointToClass W).map_add, (pointToClass W).map_add, add_comm (a := pointToClass W P₁)]

/-- Point addition on `W.toAffine.Point` is associative, pulled back from `AddCommGroup` on
`Additive (ClassGroup W.toAffine.CoordinateRing)` along `pointToClass_injective`. -/
theorem point_add_assoc (W : WeierstrassCurve F) (P₁ P₂ P₃ : W.toAffine.Point) :
    (P₁ + P₂) + P₃ = P₁ + (P₂ + P₃) := by
  apply pointToClass_injective W
  rw [(pointToClass W).map_add, (pointToClass W).map_add,
    (pointToClass W).map_add, (pointToClass W).map_add,
    add_assoc (a := pointToClass W P₁)]

/-- Explicit abelian group structure on `W.toAffine.Point` assembled directly from `0`, `-·`, `+`,
`point_zero_add`, `point_add_zero`, `point_neg_add_self`, `point_add_comm`, and `point_add_assoc`.
-/
@[instance_reducible]
def pointAddCommGroup (W : WeierstrassCurve F) : AddCommGroup W.toAffine.Point where
  add := (· + ·)
  add_assoc := point_add_assoc W
  zero := 0
  zero_add := point_zero_add W
  add_zero := point_add_zero W
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel := point_neg_add_self W
  add_comm := point_add_comm W

/-- Explicit field-level description of `pointAddCommGroup`. -/
theorem pointAddCommGroup_def (W : WeierstrassCurve F) :
    (pointAddCommGroup W).add = (· + ·) ∧
      (pointAddCommGroup W).zero = 0 ∧
      (pointAddCommGroup W).neg = Neg.neg := by
  refine ⟨rfl, rfl, rfl⟩

/-- The addition operation of `pointAddCommGroup W` agrees pointwise with the canonical
`AddCommGroup` instance on `W.toAffine.Point`. -/
theorem pointAddCommGroup_add_eq (W : WeierstrassCurve F) (P₁ P₂ : W.toAffine.Point) :
    (pointAddCommGroup W).add P₁ P₂ = P₁ + P₂ := by
  rfl

/-- The negation operation of `pointAddCommGroup W` agrees with the canonical negation on
`W.toAffine.Point`. -/
theorem pointAddCommGroup_neg_eq (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    (pointAddCommGroup W).neg P = -P := by
  rfl

end GroupLaw

/-! ### Non-vacuity group-law witnesses in characteristics `2`, `3`, and `0` -/

section Witnesses

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma point_some_ne_of_ne {F : Type*} [Field F] {W : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ : F} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ ≠
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  intro heq
  injection heq with hx hy
  rcases hne with hne | hne
  · exact hne hx
  · exact hne hy

/-- Supersingular elliptic curve `Y² + Y = X³ + X` over `ZMod 2` (characteristic `2`, where short
Weierstrass models are always singular). -/
def charTwoWitnessCurve : WeierstrassCurve (ZMod 2) :=
  ⟨0, 0, 1, 1, 0⟩

/-- Explicit definition of `charTwoWitnessCurve`. -/
theorem charTwoWitnessCurve_def :
    charTwoWitnessCurve = (⟨0, 0, 1, 1, 0⟩ : WeierstrassCurve (ZMod 2)) := by
  rfl

/-- Concrete group-law witness in characteristic `2` on `Y² + Y = X³ + X` over `ZMod 2`: the four
distinct nonsingular affine points `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)` satisfy tangent doubling
`2 • (0, 0) = (1, 0)`, secant addition `(0, 0) + (1, 0) = (1, 1)`, and non-trivial associativity
`((0, 0) + (0, 0)) + (1, 0) = (0, 0) + ((0, 0) + (1, 0)) = (0, 1)`. -/
theorem charTwo_groupLaw_witness :
    ∃ (h00 : charTwoWitnessCurve.toAffine.Nonsingular 0 0)
      (h10 : charTwoWitnessCurve.toAffine.Nonsingular 1 0)
      (h11 : charTwoWitnessCurve.toAffine.Nonsingular 1 1)
      (h01 : charTwoWitnessCurve.toAffine.Nonsingular 0 1),
      let P₁ := WeierstrassCurve.Affine.Point.some 0 0 h00
      let P₂ := WeierstrassCurve.Affine.Point.some 1 0 h10
      let P₃ := WeierstrassCurve.Affine.Point.some 1 1 h11
      let P₄ := WeierstrassCurve.Affine.Point.some 0 1 h01
      P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
        P₁ + P₁ = P₂ ∧ P₁ + P₂ = P₃ ∧
        (P₁ + P₁) + P₂ = P₄ ∧ P₁ + (P₁ + P₂) = P₄ ∧
        (P₁ + P₂) + P₃ = P₁ + (P₂ + P₃) := by
  have hns : ∀ x y : ZMod 2, charTwoWitnessCurve.toAffine.Nonsingular x y := by
    intro x y
    refine ⟨?_, Or.inr ?_⟩
    · change charTwoWitnessCurve.toAffine.polynomial.evalEval x y = 0
      rw [evalEval_polynomial_eq]
      fin_cases x <;> fin_cases y <;> decide
    · rw [evalEval_polynomialY_eq]
      fin_cases x <;> fin_cases y <;> decide
  refine ⟨hns 0 0, hns 1 0, hns 1 1, hns 0 1, ?_⟩
  dsimp only
  have hy00 : (0 : ZMod 2) ≠ charTwoWitnessCurve.toAffine.negY 0 0 := by
    change (0 : ZMod 2) ≠ -0 - 0 * 0 - 1
    decide
  have hy10 : (0 : ZMod 2) ≠ charTwoWitnessCurve.toAffine.negY 1 0 := by
    change (0 : ZMod 2) ≠ -0 - 0 * 1 - 1
    decide
  have hℓ11 : charTwoWitnessCurve.toAffine.slope 0 0 0 0 = 1 := by
    rw [slope_of_y_ne charTwoWitnessCurve rfl hy00, div_eq_iff (sub_ne_zero.mpr hy00)]
    change 3 * (0 : ZMod 2) ^ 2 + 2 * 0 * 0 + 1 - 0 * 0 = 1 * (0 - (-0 - 0 * 0 - 1))
    decide
  have hℓ12 : charTwoWitnessCurve.toAffine.slope 0 1 0 0 = 0 := by
    rw [slope_of_x_ne charTwoWitnessCurve (by decide), div_eq_iff (sub_ne_zero.mpr (by decide))]
    decide
  have hℓ22 : charTwoWitnessCurve.toAffine.slope 1 1 0 0 = 0 := by
    rw [slope_of_y_ne charTwoWitnessCurve rfl hy10, div_eq_iff (sub_ne_zero.mpr hy10)]
    change 3 * (1 : ZMod 2) ^ 2 + 2 * 0 * 1 + 1 - 0 * 0 = 0 * (0 - (-0 - 0 * 1 - 1))
    decide
  have hℓ13 : charTwoWitnessCurve.toAffine.slope 0 1 0 1 = 1 := by
    rw [slope_of_x_ne charTwoWitnessCurve (by decide), div_eq_iff (sub_ne_zero.mpr (by decide))]
    decide
  have hp11 :
      WeierstrassCurve.Affine.Point.some 0 0 (hns 0 0) +
        WeierstrassCurve.Affine.Point.some 0 0 (hns 0 0) =
        WeierstrassCurve.Affine.Point.some 1 0 (hns 1 0) := by
    rw [point_add_self_of_y_ne (hns 0 0) hy00]
    congr 1
    · rw [hℓ11]
      change (1 : ZMod 2) ^ 2 + 0 * 1 - 0 - 0 - 0 = (1 : ZMod 2)
      decide
    · rw [hℓ11]
      change -((1 : ZMod 2) * ((1 ^ 2 + 0 * 1 - 0 - 0 - 0) - 0) + 0) -
        0 * (1 ^ 2 + 0 * 1 - 0 - 0 - 0) - 1 = (0 : ZMod 2)
      decide
  have hp12 :
      WeierstrassCurve.Affine.Point.some 0 0 (hns 0 0) +
        WeierstrassCurve.Affine.Point.some 1 0 (hns 1 0) =
        WeierstrassCurve.Affine.Point.some 1 1 (hns 1 1) := by
    rw [point_add_of_x_ne (hns 0 0) (hns 1 0) (by decide)]
    congr 1
    · rw [hℓ12]
      change (0 : ZMod 2) ^ 2 + 0 * 0 - 0 - 0 - 1 = (1 : ZMod 2)
      decide
    · rw [hℓ12]
      change -((0 : ZMod 2) * ((0 ^ 2 + 0 * 0 - 0 - 0 - 1) - 0) + 0) -
        0 * (0 ^ 2 + 0 * 0 - 0 - 0 - 1) - 1 = (1 : ZMod 2)
      decide
  have hp22 :
      WeierstrassCurve.Affine.Point.some 1 0 (hns 1 0) +
        WeierstrassCurve.Affine.Point.some 1 0 (hns 1 0) =
        WeierstrassCurve.Affine.Point.some 0 1 (hns 0 1) := by
    rw [point_add_self_of_y_ne (hns 1 0) hy10]
    congr 1
    · rw [hℓ22]
      change (0 : ZMod 2) ^ 2 + 0 * 0 - 0 - 1 - 1 = (0 : ZMod 2)
      decide
    · rw [hℓ22]
      change -((0 : ZMod 2) * ((0 ^ 2 + 0 * 0 - 0 - 1 - 1) - 1) + 0) -
        0 * (0 ^ 2 + 0 * 0 - 0 - 1 - 1) - 1 = (1 : ZMod 2)
      decide
  have hp13 :
      WeierstrassCurve.Affine.Point.some 0 0 (hns 0 0) +
        WeierstrassCurve.Affine.Point.some 1 1 (hns 1 1) =
        WeierstrassCurve.Affine.Point.some 0 1 (hns 0 1) := by
    rw [point_add_of_x_ne (hns 0 0) (hns 1 1) (by decide)]
    congr 1
    · rw [hℓ13]
      change (1 : ZMod 2) ^ 2 + 0 * 1 - 0 - 0 - 1 = (0 : ZMod 2)
      decide
    · rw [hℓ13]
      change -((1 : ZMod 2) * ((1 ^ 2 + 0 * 1 - 0 - 0 - 1) - 0) + 0) -
        0 * (1 ^ 2 + 0 * 1 - 0 - 0 - 1) - 1 = (1 : ZMod 2)
      decide
  refine ⟨point_some_ne_of_ne _ _ (Or.inl (by decide)),
    point_some_ne_of_ne _ _ (Or.inl (by decide)),
    point_some_ne_of_ne _ _ (Or.inr (by decide)),
    hp11, hp12, ?_, ?_, ?_⟩
  · rw [hp11, hp22]
  · rw [hp12, hp13]
  · exact point_add_assoc charTwoWitnessCurve _ _ _

/-- Supersingular elliptic curve `Y² + Y = X³ - X` over `ZMod 3` (characteristic `3`). -/
def charThreeWitnessCurve : WeierstrassCurve (ZMod 3) :=
  ⟨0, 0, 1, -1, 0⟩

/-- Explicit definition of `charThreeWitnessCurve`. -/
theorem charThreeWitnessCurve_def :
    charThreeWitnessCurve = (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve (ZMod 3)) := by
  rfl

/-- Concrete group-law witness in characteristic `3` on `Y² + Y = X³ - X` over `ZMod 3`: three
distinct nonsingular affine points `P₁ = (0, 0)`, `P₂ = (1, 0)`, `P₃ = (2, 2)` satisfy
`P₁ + P₂ = (2, 2)`, `P₂ + P₃ = (1, 2)`, and `(P₁ + P₂) + P₃ = (0, 2) = P₁ + (P₂ + P₃)` (mixing
tangent and secant branches with non-zero intermediate sums). -/
theorem charThree_groupLaw_witness :
    ∃ (h00 : charThreeWitnessCurve.toAffine.Nonsingular 0 0)
      (h10 : charThreeWitnessCurve.toAffine.Nonsingular 1 0)
      (h22 : charThreeWitnessCurve.toAffine.Nonsingular 2 2)
      (h12 : charThreeWitnessCurve.toAffine.Nonsingular 1 2)
      (h02 : charThreeWitnessCurve.toAffine.Nonsingular 0 2),
      let P₁ := WeierstrassCurve.Affine.Point.some 0 0 h00
      let P₂ := WeierstrassCurve.Affine.Point.some 1 0 h10
      let P₃ := WeierstrassCurve.Affine.Point.some 2 2 h22
      let Q₂₃ := WeierstrassCurve.Affine.Point.some 1 2 h12
      let S := WeierstrassCurve.Affine.Point.some 0 2 h02
      P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
        P₁ + P₂ = P₃ ∧ P₂ + P₃ = Q₂₃ ∧
        (P₁ + P₂) + P₃ = S ∧ P₁ + (P₂ + P₃) = S := by
  have hns : ∀ (x : ZMod 3), charThreeWitnessCurve.toAffine.Nonsingular x 0 ∧
      charThreeWitnessCurve.toAffine.Nonsingular x 2 := by
    intro x
    constructor
    · refine ⟨?_, Or.inl ?_⟩
      · change charThreeWitnessCurve.toAffine.polynomial.evalEval x 0 = 0
        rw [evalEval_polynomial_eq]
        fin_cases x <;> decide
      · rw [evalEval_polynomialX_eq]
        fin_cases x <;> decide
    · refine ⟨?_, Or.inl ?_⟩
      · change charThreeWitnessCurve.toAffine.polynomial.evalEval x 2 = 0
        rw [evalEval_polynomial_eq]
        fin_cases x <;> decide
      · rw [evalEval_polynomialX_eq]
        fin_cases x <;> decide
  refine ⟨(hns 0).1, (hns 1).1, (hns 2).2, (hns 1).2, (hns 0).2, ?_⟩
  dsimp only
  have hy22 : (2 : ZMod 3) ≠ charThreeWitnessCurve.toAffine.negY 2 2 := by
    change (2 : ZMod 3) ≠ -2 - 0 * 2 - 1
    decide
  have hℓ12 : charThreeWitnessCurve.toAffine.slope 0 1 0 0 = 0 := by
    rw [slope_of_x_ne charThreeWitnessCurve (by decide), div_eq_iff (sub_ne_zero.mpr (by decide))]
    decide
  have hℓ23 : charThreeWitnessCurve.toAffine.slope 1 2 0 2 = 2 := by
    rw [slope_of_x_ne charThreeWitnessCurve (by decide), div_eq_iff (sub_ne_zero.mpr (by decide))]
    decide
  have hℓ33 : charThreeWitnessCurve.toAffine.slope 2 2 2 2 = 1 := by
    rw [slope_of_y_ne charThreeWitnessCurve rfl hy22, div_eq_iff (sub_ne_zero.mpr hy22)]
    change 3 * (2 : ZMod 3) ^ 2 + 2 * 0 * 2 + (-1) - 0 * 2 = 1 * (2 - (-2 - 0 * 2 - 1))
    decide
  have hℓ1q : charThreeWitnessCurve.toAffine.slope 0 1 0 2 = 2 := by
    rw [slope_of_x_ne charThreeWitnessCurve (by decide), div_eq_iff (sub_ne_zero.mpr (by decide))]
    decide
  have hp12 :
      WeierstrassCurve.Affine.Point.some 0 0 (hns 0).1 +
        WeierstrassCurve.Affine.Point.some 1 0 (hns 1).1 =
        WeierstrassCurve.Affine.Point.some 2 2 (hns 2).2 := by
    rw [point_add_of_x_ne (hns 0).1 (hns 1).1 (by decide)]
    congr 1
    · rw [hℓ12]
      change (0 : ZMod 3) ^ 2 + 0 * 0 - 0 - 0 - 1 = (2 : ZMod 3)
      decide
    · rw [hℓ12]
      change -((0 : ZMod 3) * ((0 ^ 2 + 0 * 0 - 0 - 0 - 1) - 0) + 0) -
        0 * (0 ^ 2 + 0 * 0 - 0 - 0 - 1) - 1 = (2 : ZMod 3)
      decide
  have hp23 :
      WeierstrassCurve.Affine.Point.some 1 0 (hns 1).1 +
        WeierstrassCurve.Affine.Point.some 2 2 (hns 2).2 =
        WeierstrassCurve.Affine.Point.some 1 2 (hns 1).2 := by
    rw [point_add_of_x_ne (hns 1).1 (hns 2).2 (by decide)]
    congr 1
    · rw [hℓ23]
      change (2 : ZMod 3) ^ 2 + 0 * 2 - 0 - 1 - 2 = (1 : ZMod 3)
      decide
    · rw [hℓ23]
      change -((2 : ZMod 3) * ((2 ^ 2 + 0 * 2 - 0 - 1 - 2) - 1) + 0) -
        0 * (2 ^ 2 + 0 * 2 - 0 - 1 - 2) - 1 = (2 : ZMod 3)
      decide
  refine ⟨point_some_ne_of_ne _ _ (Or.inl (by decide)),
    point_some_ne_of_ne _ _ (Or.inl (by decide)),
    point_some_ne_of_ne _ _ (Or.inl (by decide)),
    hp12, hp23, ?_, ?_⟩
  · rw [hp12, point_add_self_of_y_ne (hns 2).2 hy22]
    congr 1
    · rw [hℓ33]
      change (1 : ZMod 3) ^ 2 + 0 * 1 - 0 - 2 - 2 = (0 : ZMod 3)
      decide
    · rw [hℓ33]
      change -((1 : ZMod 3) * ((1 ^ 2 + 0 * 1 - 0 - 2 - 2) - 2) + 2) -
        0 * (1 ^ 2 + 0 * 1 - 0 - 2 - 2) - 1 = (2 : ZMod 3)
      decide
  · rw [hp23, point_add_of_x_ne (hns 0).1 (hns 1).2 (by decide)]
    congr 1
    · rw [hℓ1q]
      change (2 : ZMod 3) ^ 2 + 0 * 2 - 0 - 0 - 1 = (0 : ZMod 3)
      decide
    · rw [hℓ1q]
      change -((2 : ZMod 3) * ((2 ^ 2 + 0 * 2 - 0 - 0 - 1) - 0) + 0) -
        0 * (2 ^ 2 + 0 * 2 - 0 - 0 - 1) - 1 = (2 : ZMod 3)
      decide

/-- Rational elliptic curve `Y² + Y = X³ - X` over `ℚ` (characteristic `0`, conductor `37`). -/
def rationalWitnessCurve : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, -1, 0⟩

/-- Explicit definition of `rationalWitnessCurve`. -/
theorem rationalWitnessCurve_def :
    rationalWitnessCurve = (⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ) := by
  rfl

/-- Concrete group-law witness in characteristic `0` on `Y² + Y = X³ - X` over `ℚ`: three
distinct nonsingular affine points `P₁ = (0, 0)`, `P₂ = (1, 0)`, `P₃ = (-1, -1)` satisfy
`P₁ + P₂ = (-1, -1)`, `P₂ + P₃ = (1/4, -5/8)`, and `(P₁ + P₂) + P₃ = (6, 14) = P₁ + (P₂ + P₃)`. -/
theorem rational_groupLaw_witness :
    ∃ (h00 : rationalWitnessCurve.toAffine.Nonsingular 0 0)
      (h10 : rationalWitnessCurve.toAffine.Nonsingular 1 0)
      (hm1 : rationalWitnessCurve.toAffine.Nonsingular (-1) (-1))
      (hq : rationalWitnessCurve.toAffine.Nonsingular (1 / 4) (-5 / 8))
      (h6 : rationalWitnessCurve.toAffine.Nonsingular 6 14),
      let P₁ := WeierstrassCurve.Affine.Point.some 0 0 h00
      let P₂ := WeierstrassCurve.Affine.Point.some 1 0 h10
      let P₃ := WeierstrassCurve.Affine.Point.some (-1) (-1) hm1
      let Q₂₃ := WeierstrassCurve.Affine.Point.some (1 / 4) (-5 / 8) hq
      let S := WeierstrassCurve.Affine.Point.some 6 14 h6
      P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧
        P₁ + P₂ = P₃ ∧ P₂ + P₃ = Q₂₃ ∧
        (P₁ + P₂) + P₃ = S ∧ P₁ + (P₂ + P₃) = S := by
  have mkNs : ∀ x y : ℚ,
      y ^ 2 + 1 * y - (x ^ 3 - 1 * x) = 0 → 2 * y + 1 ≠ 0 →
        rationalWitnessCurve.toAffine.Nonsingular x y := by
    intro x y heq hY
    refine ⟨?_, Or.inr ?_⟩
    · change rationalWitnessCurve.toAffine.polynomial.evalEval x y = 0
      rw [evalEval_polynomial_eq]
      change y ^ 2 + 0 * x * y + 1 * y - (x ^ 3 + 0 * x ^ 2 + (-1) * x + 0) = 0
      linear_combination heq
    · rw [evalEval_polynomialY_eq]
      simpa [rationalWitnessCurve] using hY
  have h00 : rationalWitnessCurve.toAffine.Nonsingular 0 0 := mkNs 0 0 (by norm_num) (by norm_num)
  have h10 : rationalWitnessCurve.toAffine.Nonsingular 1 0 := mkNs 1 0 (by norm_num) (by norm_num)
  have hm1 : rationalWitnessCurve.toAffine.Nonsingular (-1) (-1) :=
    mkNs (-1) (-1) (by norm_num) (by norm_num)
  have hq : rationalWitnessCurve.toAffine.Nonsingular (1 / 4) (-5 / 8) :=
    mkNs (1 / 4) (-5 / 8) (by norm_num) (by norm_num)
  have h6 : rationalWitnessCurve.toAffine.Nonsingular 6 14 :=
    mkNs 6 14 (by norm_num) (by norm_num)
  refine ⟨h00, h10, hm1, hq, h6, ?_⟩
  dsimp only
  have hne12 : WeierstrassCurve.Affine.Point.some 0 0 h00 ≠
      WeierstrassCurve.Affine.Point.some 1 0 h10 := by
    intro h; injection h; norm_num at *
  have hne13 : WeierstrassCurve.Affine.Point.some 0 0 h00 ≠
      WeierstrassCurve.Affine.Point.some (-1) (-1) hm1 := by
    intro h; injection h; norm_num at *
  have hne23 : WeierstrassCurve.Affine.Point.some 1 0 h10 ≠
      WeierstrassCurve.Affine.Point.some (-1) (-1) hm1 := by
    intro h; injection h; norm_num at *
  have hp12 :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 1 0 h10 =
        WeierstrassCurve.Affine.Point.some (-1) (-1) hm1 := by
    rw [point_add_of_x_ne h00 h10 (by norm_num)]
    congr 1
    · rw [slope_of_x_ne rationalWitnessCurve (by norm_num)]
      change ((0 - 0) / (0 - 1)) ^ 2 + 0 * ((0 - 0) / (0 - 1)) - 0 - 0 - 1 = (-1 : ℚ)
      norm_num
    · rw [slope_of_x_ne rationalWitnessCurve (by norm_num)]
      change -(((0 - 0) / (0 - 1)) *
          ((((0 - 0) / (0 - 1)) ^ 2 + 0 * ((0 - 0) / (0 - 1)) - 0 - 0 - 1) - 0) + 0) -
        0 * (((0 - 0) / (0 - 1)) ^ 2 + 0 * ((0 - 0) / (0 - 1)) - 0 - 0 - 1) - 1 = (-1 : ℚ)
      norm_num
  have hp23 :
      WeierstrassCurve.Affine.Point.some 1 0 h10 +
        WeierstrassCurve.Affine.Point.some (-1) (-1) hm1 =
        WeierstrassCurve.Affine.Point.some (1 / 4) (-5 / 8) hq := by
    rw [point_add_of_x_ne h10 hm1 (by norm_num)]
    congr 1
    · rw [slope_of_x_ne rationalWitnessCurve (by norm_num)]
      change ((0 - -1) / (1 - -1)) ^ 2 + 0 * ((0 - -1) / (1 - -1)) - 0 - 1 - -1 = (1 / 4 : ℚ)
      norm_num
    · rw [slope_of_x_ne rationalWitnessCurve (by norm_num)]
      change -(((0 - -1) / (1 - -1)) *
          ((((0 - -1) / (1 - -1)) ^ 2 + 0 * ((0 - -1) / (1 - -1)) - 0 - 1 - -1) - 1) + 0) -
        0 * (((0 - -1) / (1 - -1)) ^ 2 + 0 * ((0 - -1) / (1 - -1)) - 0 - 1 - -1) - 1 =
          (-5 / 8 : ℚ)
      norm_num
  refine ⟨hne12, hne13, hne23, hp12, hp23, ?_, ?_⟩
  · have hy_ne : (-1 : ℚ) ≠ rationalWitnessCurve.toAffine.negY (-1) (-1) := by
      change (-1 : ℚ) ≠ -(-1) - 0 * (-1) - 1
      norm_num
    rw [hp12, point_add_self_of_y_ne hm1 hy_ne]
    congr 1
    · rw [slope_of_y_ne rationalWitnessCurve rfl hy_ne]
      change ((3 * (-1) ^ 2 + 2 * 0 * (-1) + (-1) - 0 * (-1)) /
          (-1 - (-(-1) - 0 * (-1) - 1))) ^ 2 +
        0 * ((3 * (-1) ^ 2 + 2 * 0 * (-1) + (-1) - 0 * (-1)) /
          (-1 - (-(-1) - 0 * (-1) - 1))) - 0 - (-1) - (-1) = (6 : ℚ)
      norm_num
    · rw [slope_of_y_ne rationalWitnessCurve rfl hy_ne]
      set ℓ : ℚ := (3 * (-1) ^ 2 + 2 * 0 * (-1) + (-1) - 0 * (-1)) /
        (-1 - (-(-1) - 0 * (-1) - 1))
      change -(ℓ * ((ℓ ^ 2 + 0 * ℓ - 0 - (-1) - (-1)) - (-1)) + (-1)) -
        0 * (ℓ ^ 2 + 0 * ℓ - 0 - (-1) - (-1)) - 1 = (14 : ℚ)
      norm_num [ℓ]
  · rw [hp23, point_add_of_x_ne h00 hq (by norm_num)]
    congr 1
    · rw [slope_of_x_ne rationalWitnessCurve (by norm_num)]
      set ℓ : ℚ := (0 - (-5 / 8)) / (0 - 1 / 4)
      change ℓ ^ 2 + 0 * ℓ - 0 - 0 - 1 / 4 = (6 : ℚ)
      norm_num [ℓ]
    · rw [slope_of_x_ne rationalWitnessCurve (by norm_num)]
      set ℓ : ℚ := (0 - (-5 / 8)) / (0 - 1 / 4)
      change -(ℓ * ((ℓ ^ 2 + 0 * ℓ - 0 - 0 - 1 / 4) - 0) + 0) -
        0 * (ℓ ^ 2 + 0 * ℓ - 0 - 0 - 1 / 4) - 1 = (14 : ℚ)
      norm_num [ℓ]

end Witnesses

end Papers.arxiv_2302_10640
