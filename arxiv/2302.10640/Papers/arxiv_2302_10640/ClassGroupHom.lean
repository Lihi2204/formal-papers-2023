module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kurniadi Angdinata, Junyan Xu, "An
   Elementary Formal Proof of the Group Law on Weierstrass Elliptic Curves in any
   Characteristic", arXiv:2302.10640 (v2), https://arxiv.org/abs/2302.10640. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Papers.arxiv_2302_10640.PointAddition
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_10640.CoordinateRingNorm

/-!
# Coordinate-Ring Ideals and the Class-Group Homomorphism on Weierstrass Curves

This module formalizes the integral and fractional ideal product identities in the affine
coordinate ring `F[W] = F[X, Y] / ⟨W(X, Y)⟩` and constructs the addition-preserving homomorphism
`W(F) →+ Additive (ClassGroup F[W])` for a Weierstrass curve over an arbitrary field `F`, proved
step-by-step from polynomial and ideal algebra under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_10640.XClass_def`, `Papers.arxiv_2302_10640.YClass_def`,
  `Papers.arxiv_2302_10640.XIdeal_def`, `Papers.arxiv_2302_10640.YIdeal_def`,
  `Papers.arxiv_2302_10640.XYIdeal_def`, `Papers.arxiv_2302_10640.XClass_ne_zero`,
  `Papers.arxiv_2302_10640.YClass_ne_zero`: generator characterizations and `{1, Y}`-basis
  non-vanishing proofs for `X - x` and `Y - y(X)` in `R[W]`.
* `Papers.arxiv_2302_10640.mk_Y_sub_mul_Y_sub_negY_eq`,
  `Papers.arxiv_2302_10640.neg_C_C_evalEval_polynomialX_eq`,
  `Papers.arxiv_2302_10640.C_C_evalEval_polynomialX_eq`,
  `Papers.arxiv_2302_10640.C_C_evalEval_polynomialY_eq`,
  `Papers.arxiv_2302_10640.span_neg_mul_aux_eq_top`,
  `Papers.arxiv_2302_10640.XYIdeal_neg_mul_eq`: four-generator unit-ideal check and vertical
  reflection product identity `⟨X - x, Y - σ_x(y)⟩ · ⟨X - x, Y - y⟩ = ⟨X - x⟩`.
* `Papers.arxiv_2302_10640.XYIdeal_coe_mul_inv_eq_one`,
  `Papers.arxiv_2302_10640.nonsingularXYIdealUnit`,
  `Papers.arxiv_2302_10640.nonsingularXYIdealUnit_eq_XYIdeal'`: explicit fractional-ideal
  right inverse and unit construction via `Units.mkOfMulEqOne`.
* `Papers.arxiv_2302_10640.XYIdeal_linePolynomial_left`,
  `Papers.arxiv_2302_10640.XYIdeal_linePolynomial_right`,
  `Papers.arxiv_2302_10640.XYIdeal_add_eq_span_negPolynomial_sub_line`,
  `Papers.arxiv_2302_10640.mk_C_addPolynomial_eq`,
  `Papers.arxiv_2302_10640.mk_sub_negY_sq_eq`,
  `Papers.arxiv_2302_10640.span_XClass_XClass_Y_sub_negPolynomial_eq_top`,
  `Papers.arxiv_2302_10640.XYIdeal_mul_XYIdeal_eq`: chord-and-tangent ideal product identity
  `⟨X - x₁, Y - y₁⟩ · ⟨X - x₂, Y - y₂⟩ · ⟨X - x₃⟩ = ⟨X - x₃, Y - y₃⟩ · ⟨Y - λ(X)⟩`.
* `Papers.arxiv_2302_10640.XYIdeal_mul_three_eq_YIdeal`: collinear triple ideal product
  `⟨X - x₁, Y - y₁⟩ · ⟨X - x₂, Y - y₂⟩ · ⟨X - x₃, Y - σ_{x₃}(y₃)⟩ = ⟨Y - λ(X)⟩`.
* `Papers.arxiv_2302_10640.classGroup_mk_neg_mul_eq_one`,
  `Papers.arxiv_2302_10640.classGroup_mk_mul_eq`,
  `Papers.arxiv_2302_10640.pointToClassFun`, `Papers.arxiv_2302_10640.pointToClass`,
  `Papers.arxiv_2302_10640.pointToClass_eq_toClass`: ideal-class multiplication laws and the
  bundled `AddMonoidHom` `W.toAffine.Point →+ Additive (ClassGroup W.toAffine.CoordinateRing)`.

## Source correspondence

Formalizes Subsection 3.2 (`main.tex` lines 423–512, building on Subsection 3.1 lines 369–420) of
David Kurniadi Angdinata and Junyan Xu, *An Elementary Formal Proof of the Group Law on
Weierstrass Elliptic Curves in any Characteristic*, `arXiv:2302.10640v2`:

* Coordinate-ring generators and `XY_ideal` (`main.tex` lines 425–432): `XClass_def`,
  `YClass_def`, `XIdeal_def`, `YIdeal_def`, `XYIdeal_def`, `XClass_ne_zero`, `YClass_ne_zero`.
* Lemma 10 (`main.tex` lines 435–449):
  `mk_Y_sub_mul_Y_sub_negY_eq`, `neg_C_C_evalEval_polynomialX_eq`, `C_C_evalEval_polynomialX_eq`,
  `C_C_evalEval_polynomialY_eq`, `span_neg_mul_poly_eq_top`, `span_neg_mul_aux_eq_top`,
  `XYIdeal_neg_mul_eq`.
* Fractional-ideal invertibility and `XY_ideal'` (`main.tex` lines 455–460):
  `XYIdeal_coe_mul_inv_eq_one`, `nonsingularXYIdealUnit`, `coe_nonsingularXYIdealUnit`,
  `nonsingularXYIdealUnit_eq_XYIdeal'`.
* Lemma 12 (`main.tex` lines 474–491):
  `XYIdeal_linePolynomial_left`, `XYIdeal_linePolynomial_right`,
  `XYIdeal_add_eq_span_negPolynomial_sub_line`, `mk_C_addPolynomial_eq`, `mk_sub_negY_sq_eq`,
  `span_XClass_XClass_Y_sub_negPolynomial_eq_top`, `XYIdeal_mul_XYIdeal_eq`,
  `XIdeal_mul_XYIdeal_mul_XYIdeal_eq`.
* Remark 13, Equation (2) (`main.tex` lines 494–500): `XYIdeal_mul_three_eq_YIdeal`.
* `to_class_fun` and `to_class` (`main.tex` lines 462–468, 502–511):
  `classGroup_mk_neg_mul_eq_one`, `classGroup_mk_mul_eq`, `pointToClassFun`, `pointToClass`,
  `pointToClass_some`, `pointToClass_neg`, `pointToClass_some_eq_zero_iff`,
  `pointToClass_eq_toClass`.

## Formalization notes

* In the inline polynomial identity inside the proof of Lemma 10 (`main.tex` line 447), the
  displayed linear combination
  `-(X + 2x + a₂)(X - x) + a₁(Y - y) + (X² + (x + a₂)X + (x² + a₂x + a₄) - a₁Y)` simplifies to
  `3x² + 2a₂x + a₄ - a₁y = -W_X(x, y)` rather than `W_X(x, y) = a₁y - (3x² + 2a₂x + a₄)` (defined
  in `main.tex` line 181); see `polynomialX_identity_sign_counterexample` (on `Y² + Y = X³ - X`
  over `ℚ` at `(0, 0)`) and the repaired identities `neg_C_C_evalEval_polynomialX_eq` and
  `C_C_evalEval_polynomialX_eq`. Because `I` is closed under negation, membership in `I` and
  Lemma 10 hold without change.
-/

public section

namespace Papers.arxiv_2302_10640

universe u

open Polynomial
open scoped nonZeroDivisors Polynomial.Bivariate

/-! ### Coordinate-ring generators, integral ideals, and `{1, Y}`-basis non-vanishing -/

section Generators

variable {R : Type u} [CommRing R]

/-- The element `XClass W.toAffine x` in `R[W]` is the quotient image of `C (X - C x)`. -/
theorem XClass_def (W : WeierstrassCurve R) (x : R) :
    WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x =
      AdjoinRoot.mk W.toAffine.polynomial (C (X - C x)) :=
  rfl

/-- The element `YClass W.toAffine y` in `R[W]` is the quotient image of `Y - C y`. -/
theorem YClass_def (W : WeierstrassCurve R) (y : R[X]) :
    WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine y =
      AdjoinRoot.mk W.toAffine.polynomial (Y - C y) :=
  rfl

/-- The principal ideal `XIdeal W.toAffine x` is generated by `XClass W.toAffine x`. -/
theorem XIdeal_def (W : WeierstrassCurve R) (x : R) :
    WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x =
      Ideal.span {WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x} :=
  rfl

/-- The principal ideal `YIdeal W.toAffine y` is generated by `YClass W.toAffine y`. -/
theorem YIdeal_def (W : WeierstrassCurve R) (y : R[X]) :
    WeierstrassCurve.Affine.CoordinateRing.YIdeal W.toAffine y =
      Ideal.span {WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine y} :=
  rfl

/-- The integral ideal `XYIdeal W.toAffine x y` is generated in `R[W]` by the images of
`C (X - C x)` and `Y - C y`. -/
theorem XYIdeal_def (W : WeierstrassCurve R) (x : R) (y : R[X]) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x y =
      Ideal.span
        {AdjoinRoot.mk W.toAffine.polynomial (C (X - C x)),
          AdjoinRoot.mk W.toAffine.polynomial (Y - C y)} :=
  rfl

private lemma XYIdeal_eq_span_XClass_YClass (W : WeierstrassCurve R) (x : R) (y : R[X]) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x y =
      Ideal.span
        {WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x,
          WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine y} :=
  rfl

/-- Over any nontrivial commutative ring, `XClass W.toAffine x ≠ 0` in `R[W]`, proved via
coordinates in the `{1, Y}` basis over `R[X]`. -/
theorem XClass_ne_zero [Nontrivial R] (W : WeierstrassCurve R) (x : R) :
    WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x ≠ 0 := by
  intro h0
  have hsmul :
      (X - C x) • (1 : W.toAffine.CoordinateRing) +
          (0 : R[X]) • AdjoinRoot.mk W.toAffine.polynomial Y =
        WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x := by
    rw [XClass_def, zero_smul, add_zero, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
    rfl
  have hrepr := (basis_repr_smul W (X - C x) 0).1
  rw [hsmul, h0, LinearEquiv.map_zero] at hrepr
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hrepr
  have hc1 := congr_arg (fun p : R[X] ↦ p.coeff 1) hrepr
  simp only [coeff_zero, coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero] at hc1
  exact zero_ne_one hc1

/-- Over any nontrivial commutative ring, `YClass W.toAffine y ≠ 0` in `R[W]`, proved via
coordinates in the `{1, Y}` basis over `R[X]`. -/
theorem YClass_ne_zero [Nontrivial R] (W : WeierstrassCurve R) (y : R[X]) :
    WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine y ≠ 0 := by
  intro h0
  have hsmul :
      (-y) • (1 : W.toAffine.CoordinateRing) +
          (1 : R[X]) • AdjoinRoot.mk W.toAffine.polynomial Y =
        WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine y := by
    rw [YClass_def, one_smul, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
    change AdjoinRoot.mk W.toAffine.polynomial (C (-y)) +
        AdjoinRoot.mk W.toAffine.polynomial Y =
      AdjoinRoot.mk W.toAffine.polynomial (Y - C y)
    rw [← map_add]
    congr 1
    rw [map_neg]
    ring
  have hrepr := (basis_repr_smul W (-y) 1).2
  rw [hsmul, h0, LinearEquiv.map_zero] at hrepr
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hrepr
  exact zero_ne_one hrepr

end Generators

/-! ### Ideal-span algebraic helpers -/

section IdealHelpers

private lemma span_pair_eq_add {S : Type*} [CommRing S] (a b : S) :
    Ideal.span ({a, b} : Set S) = Ideal.span ({a} : Set S) + Ideal.span ({b} : Set S) := by
  rw [Ideal.span_insert, ← Submodule.add_eq_sup]

private lemma span_triple_eq_add {S : Type*} [CommRing S] (a b c : S) :
    Ideal.span ({a, b, c} : Set S) =
      Ideal.span ({a} : Set S) + Ideal.span ({b} : Set S) + Ideal.span ({c} : Set S) := by
  rw [Ideal.span_insert, Ideal.span_insert, ← Submodule.add_eq_sup,
    ← Submodule.add_eq_sup, add_assoc]

private lemma span_quad_eq_add {S : Type*} [CommRing S] (a b c d : S) :
    Ideal.span ({a, b, c, d} : Set S) =
      Ideal.span ({a} : Set S) + Ideal.span ({b} : Set S) +
        Ideal.span ({c} : Set S) + Ideal.span ({d} : Set S) := by
  rw [Ideal.span_insert, span_triple_eq_add, ← Submodule.add_eq_sup]
  ac_rfl

private lemma span_pair_eq_of_sub_mem {S : Type*} [CommRing S] {a b₁ b₂ : S}
    (h : b₁ - b₂ ∈ Ideal.span ({a} : Set S)) :
    Ideal.span ({a, b₁} : Set S) = Ideal.span ({a, b₂} : Set S) := by
  have ha₂ : Ideal.span ({a} : Set S) ≤ Ideal.span ({a, b₂} : Set S) :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a _))
  have ha₁ : Ideal.span ({a} : Set S) ≤ Ideal.span ({a, b₁} : Set S) :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a _))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro z (hz | hz)
    · rw [hz]
      exact Ideal.subset_span (Set.mem_insert a _)
    · rw [hz]
      have hb₂ : b₂ ∈ Ideal.span ({a, b₂} : Set S) :=
        Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b₂))
      exact SetLike.mem_coe.mpr
        (by simpa only [sub_add_cancel] using Ideal.add_mem _ (ha₂ h) hb₂)
  · rintro z (hz | hz)
    · rw [hz]
      exact Ideal.subset_span (Set.mem_insert a _)
    · rw [hz]
      have hb₁ : b₁ ∈ Ideal.span ({a, b₁} : Set S) :=
        Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b₁))
      exact SetLike.mem_coe.mpr
        (by simpa only [sub_sub_cancel] using Ideal.sub_mem _ hb₁ (ha₁ h))

private lemma span_pair_neg_right {S : Type*} [CommRing S] (a b : S) :
    Ideal.span ({a, -b} : Set S) = Ideal.span ({a, b} : Set S) := by
  rw [span_pair_eq_add, span_pair_eq_add, Ideal.span_singleton_neg]

end IdealHelpers

/-! ### Vertical reflection product identity and fractional-ideal invertibility -/

section NegMulAndInverse

section RingIdentities

variable {R : Type u} [CommRing R]

private lemma Y_sub_mul_Y_sub_negY_sub_eq_polynomial (W : WeierstrassCurve R) (x y : R) :
    (Y - C (C y)) * (Y - C (C (W.toAffine.negY x y))) -
        C (X - C x) *
          (C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y) =
      W.toAffine.polynomial - C (C (W.toAffine.polynomial.evalEval x y)) := by
  rw [evalEval_polynomial_eq]
  change (Y - C (C y)) * (Y - C (C (-y - W.a₁ * x - W.a₃))) -
      C (X - C x) *
        (C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y) =
    (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
        C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) -
      C (C (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)))
  simp only [C_add, C_sub, C_mul, C_neg, C_pow]
  ring

/-- For any affine point `(x, y)` satisfying `W(x, y) = 0`, the product `(Y - y)(Y - σ_x(y))`
equals `(X - x)(X² + (x + a₂)X + (x² + a₂x + a₄) - a₁Y)` in `R[W]`. -/
theorem mk_Y_sub_mul_Y_sub_negY_eq {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) :
    AdjoinRoot.mk W.toAffine.polynomial (Y - C (C y)) *
        AdjoinRoot.mk W.toAffine.polynomial (Y - C (C (W.toAffine.negY x y))) =
      AdjoinRoot.mk W.toAffine.polynomial (C (X - C x)) *
        AdjoinRoot.mk W.toAffine.polynomial
          (C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y) := by
  have heq : W.toAffine.polynomial.evalEval x y = 0 := h
  have hpoly := Y_sub_mul_Y_sub_negY_sub_eq_polynomial W x y
  rw [heq, C_0, C_0, sub_zero] at hpoly
  have hmk := congr_arg (AdjoinRoot.mk W.toAffine.polynomial) hpoly
  rw [AdjoinRoot.mk_self, map_sub, map_mul, map_mul] at hmk
  exact sub_eq_zero.mp hmk

/-- Polynomial combination in `R[X][Y]` expressing `-W_X(x, y)` in terms of `X - x`, `Y - y`,
and `X² + (x + a₂)X + (x² + a₂x + a₄) - a₁Y`. -/
theorem neg_C_C_evalEval_polynomialX_eq (W : WeierstrassCurve R) (x y : R) :
    -C (C (W.toAffine.polynomialX.evalEval x y)) =
      -C (X + C (2 * x + W.a₂)) * C (X - C x) + C (C W.a₁) * (Y - C (C y)) +
        (C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y) := by
  rw [evalEval_polynomialX_eq]
  simp only [C_add, C_sub, C_mul, C_pow, map_ofNat]
  ring

/-- Polynomial combination in `R[X][Y]` expressing `W_X(x, y)` in terms of `X - x`, `Y - y`,
and `X² + (x + a₂)X + (x² + a₂x + a₄) - a₁Y`. -/
theorem C_C_evalEval_polynomialX_eq (W : WeierstrassCurve R) (x y : R) :
    C (C (W.toAffine.polynomialX.evalEval x y)) =
      C (X + C (2 * x + W.a₂)) * C (X - C x) - C (C W.a₁) * (Y - C (C y)) -
        (C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y) := by
  have h := congr_arg Neg.neg (neg_C_C_evalEval_polynomialX_eq W x y)
  linear_combination h

/-- Polynomial combination in `R[X][Y]` expressing `W_Y(x, y)` as `-(Y - y) + (Y - σ_x(y))`. -/
theorem C_C_evalEval_polynomialY_eq (W : WeierstrassCurve R) (x y : R) :
    C (C (W.toAffine.polynomialY.evalEval x y)) =
      -(Y - C (C y)) + (Y - C (C (W.toAffine.negY x y))) := by
  rw [evalEval_polynomialY_eq]
  change C (C (2 * y + W.a₁ * x + W.a₃)) =
    -(Y - C (C y)) + (Y - C (C (-y - W.a₁ * x - W.a₃)))
  simp only [C_add, C_sub, C_mul, C_neg, map_ofNat]
  ring

end RingIdentities

/-- Concrete nonsingular elliptic-curve witness (`Y² + Y = X³ - X` over `ℚ` at `(0, 0)`, with
`Δ = 37 ≠ 0`) showing that the un-negated polynomial combination equals `-W_X(x, y)` rather than
`W_X(x, y)`. -/
theorem polynomialX_identity_sign_counterexample :
    let W : WeierstrassCurve ℚ := ⟨0, 0, 1, -1, 0⟩
    W.Δ ≠ 0 ∧ W.toAffine.Nonsingular 0 0 ∧
      C (C (W.toAffine.polynomialX.evalEval 0 0)) ≠
        -C (X + C (2 * (0 : ℚ) + W.a₂)) * C (X - C (0 : ℚ)) +
          C (C W.a₁) * (Y - C (C (0 : ℚ))) +
          (C (X ^ 2 + C ((0 : ℚ) + W.a₂) * X + C ((0 : ℚ) ^ 2 + W.a₂ * 0 + W.a₄)) -
            C (C W.a₁) * Y) := by
  intro W
  refine ⟨?_, ⟨?_, Or.inl ?_⟩, ?_⟩
  · change -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 + 9 * W.b₂ * W.b₄ * W.b₆ ≠ 0
    change -((0 : ℚ) ^ 2 + 4 * 0) ^ 2 *
          (0 ^ 2 * 0 + 4 * 0 * 0 - 0 * 1 * (-1) + 0 * 1 ^ 2 - (-1) ^ 2) -
        8 * (2 * (-1) + 0 * 1) ^ 3 - 27 * (1 ^ 2 + 4 * 0) ^ 2 +
        9 * (0 ^ 2 + 4 * 0) * (2 * (-1) + 0 * 1) * (1 ^ 2 + 4 * 0) ≠ 0
    norm_num
  · change W.toAffine.polynomial.evalEval 0 0 = 0
    rw [evalEval_polynomial_eq]
    norm_num [W]
  · rw [evalEval_polynomialX_eq]
    norm_num [W]
  · rw [ ← neg_C_C_evalEval_polynomialX_eq W 0 0, evalEval_polynomialX_eq]
    intro heq
    have hval := congr_arg (fun P : ℚ[X][Y] ↦ (P.eval 0).eval 0) heq
    simp only [eval_neg, eval_C] at hval
    norm_num [W] at hval

section FieldNegMul

variable {F : Type u} [Field F]

/-- Over a field `F`, for any nonsingular affine point `(x, y)` on `W`, the four-generator ideal
`⟨X - x, Y - y, Y - σ_x(y), X² + (x + a₂)X + (x² + a₂x + a₄) - a₁Y⟩` in `F[X][Y]` is the unit
ideal `⊤`. -/
theorem span_neg_mul_poly_eq_top {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    Ideal.span
        ({C (X - C x), Y - C (C y), Y - C (C (W.toAffine.negY x y)),
          C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y} :
          Set F[X][Y]) = ⊤ := by
  set I : Ideal F[X][Y] := Ideal.span
    {C (X - C x), Y - C (C y), Y - C (C (W.toAffine.negY x y)),
      C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y}
  have h₁ : C (X - C x) ∈ I := Ideal.subset_span (by simp)
  have h₂ : Y - C (C y) ∈ I := Ideal.subset_span (by simp)
  have h₃ : Y - C (C (W.toAffine.negY x y)) ∈ I := Ideal.subset_span (by simp)
  have h₄ :
      C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y ∈ I :=
    Ideal.subset_span (by simp)
  rw [Ideal.eq_top_iff_one]
  rcases h.2 with hX | hY
  · have hc_mem : C (C (W.toAffine.polynomialX.evalEval x y)) ∈ I := by
      rw [C_C_evalEval_polynomialX_eq]
      exact Ideal.sub_mem I
        (Ideal.sub_mem I (Ideal.mul_mem_left I _ h₁) (Ideal.mul_mem_left I _ h₂)) h₄
    have hmul := I.mul_mem_left (C (C (W.toAffine.polynomialX.evalEval x y)⁻¹)) hc_mem
    rwa [← C_mul, ← C_mul, inv_mul_cancel₀ hX, C_1, C_1] at hmul
  · have hc_mem : C (C (W.toAffine.polynomialY.evalEval x y)) ∈ I := by
      rw [C_C_evalEval_polynomialY_eq]
      exact Ideal.add_mem I (I.neg_mem h₂) h₃
    have hmul := I.mul_mem_left (C (C (W.toAffine.polynomialY.evalEval x y)⁻¹)) hc_mem
    rwa [← C_mul, ← C_mul, inv_mul_cancel₀ hY, C_1, C_1] at hmul

/-- Over a field `F`, for any nonsingular affine point `(x, y)` on `W`, the image of the
four-generator ideal in the coordinate ring `F[W]` equals `⊤`. -/
theorem span_neg_mul_aux_eq_top {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    Ideal.span
        ({AdjoinRoot.mk W.toAffine.polynomial (C (X - C x)),
          AdjoinRoot.mk W.toAffine.polynomial (Y - C (C y)),
          AdjoinRoot.mk W.toAffine.polynomial (Y - C (C (W.toAffine.negY x y))),
          AdjoinRoot.mk W.toAffine.polynomial
            (C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y)} :
          Set W.toAffine.CoordinateRing) = ⊤ := by
  have htop := congr_arg (Ideal.map (AdjoinRoot.mk W.toAffine.polynomial))
    (span_neg_mul_poly_eq_top h)
  rw [Ideal.map_span, Ideal.map_top] at htop
  simpa only [Set.image_insert_eq, Set.image_singleton] using htop

/-- For any nonsingular affine point `(x, y)` on `W`, the product of `⟨X - x, Y - σ_x(y)⟩` and
`⟨X - x, Y - y⟩` in `F[W]` equals the principal ideal `⟨X - x⟩`. -/
theorem XYIdeal_neg_mul_eq {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C (W.toAffine.negY x y)) *
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) =
      WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x := by
  set mk := AdjoinRoot.mk W.toAffine.polynomial
  set g₁ := mk (C (X - C x))
  set g₂ := mk (Y - C (C y))
  set g₃ := mk (Y - C (C (W.toAffine.negY x y)))
  set g₄ := mk (C (X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)) - C (C W.a₁) * Y)
  have hrel : g₃ * g₂ = g₁ * g₄ := by
    rw [mul_comm g₃ g₂]
    exact mk_Y_sub_mul_Y_sub_negY_eq h.1
  have hI_top : Ideal.span ({g₁, g₂, g₃, g₄} : Set W.toAffine.CoordinateRing) = ⊤ :=
    span_neg_mul_aux_eq_top h
  rw [XYIdeal_def, XYIdeal_def, XIdeal_def, XClass_def]
  change Ideal.span ({g₁, g₃} : Set W.toAffine.CoordinateRing) *
      Ideal.span ({g₁, g₂} : Set W.toAffine.CoordinateRing) =
    Ideal.span ({g₁} : Set W.toAffine.CoordinateRing)
  have hfactor :
      Ideal.span ({g₁, g₃} : Set W.toAffine.CoordinateRing) *
          Ideal.span ({g₁, g₂} : Set W.toAffine.CoordinateRing) =
        Ideal.span ({g₁} : Set W.toAffine.CoordinateRing) *
          Ideal.span ({g₁, g₂, g₃, g₄} : Set W.toAffine.CoordinateRing) := by
    rw [span_pair_eq_add, span_pair_eq_add, span_quad_eq_add, add_mul, mul_add, mul_add,
      Ideal.span_singleton_mul_span_singleton g₃ g₂, hrel,
      ← Ideal.span_singleton_mul_span_singleton g₁ g₄,
      mul_comm (Ideal.span {g₃}) (Ideal.span {g₁})]
    simp only [mul_add, add_assoc]
  rw [hfactor, hI_top, Ideal.mul_top]

/-- For any nonsingular affine point `(x, y)` on `W`, the fractional ideal associated to
`⟨X - x, Y - y⟩` has explicit right inverse `⟨X - x, Y - σ_x(y)⟩ · ⟨X - x⟩⁻¹`. -/
theorem XYIdeal_coe_mul_inv_eq_one {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) *
      ((WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x
          (C (W.toAffine.negY x y)) :
          FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) *
        (WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x :
          FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)⁻¹) = 1 := by
  have _ : IsDomain W.toAffine.CoordinateRing := isDomain_coordinateRing W
  rw [← mul_assoc,
    mul_comm (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) :
      FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField),
    ← FractionalIdeal.coeIdeal_mul, XYIdeal_neg_mul_eq h, XIdeal_def]
  exact FractionalIdeal.coeIdeal_span_singleton_mul_inv W.toAffine.FunctionField
    (XClass_ne_zero W x)

/-- The invertible fractional ideal in `(FractionalIdeal F[W]⁰ F(W))ˣ` arising from a nonsingular
affine point `(x, y)` on `W`, constructed explicitly via `Units.mkOfMulEqOne`. -/
noncomputable def nonsingularXYIdealUnit {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ :=
  Units.mkOfMulEqOne
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y))
    ((WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x
        (C (W.toAffine.negY x y)) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) *
      (WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)⁻¹)
    (XYIdeal_coe_mul_inv_eq_one h)

/-- Definitional characterization of `nonsingularXYIdealUnit` in terms of `Units.mkOfMulEqOne`. -/
theorem nonsingularXYIdealUnit_def {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    nonsingularXYIdealUnit h =
      Units.mkOfMulEqOne
        (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) :
          FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)
        ((WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x
            (C (W.toAffine.negY x y)) :
            FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) *
          (WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x :
            FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)⁻¹)
        (XYIdeal_coe_mul_inv_eq_one h) := by
  rfl

/-- Coercing `nonsingularXYIdealUnit h` to a fractional ideal recovers `XYIdeal W.toAffine x (C y)`.
-/
@[simp]
theorem coe_nonsingularXYIdealUnit {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    (nonsingularXYIdealUnit h :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) =
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) := by
  rfl

/-- Coercing `(nonsingularXYIdealUnit h)⁻¹` to a fractional ideal yields
`⟨X - x, Y - σ_x(y)⟩ · ⟨X - x⟩⁻¹`. -/
@[simp]
theorem coe_inv_nonsingularXYIdealUnit {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    (((nonsingularXYIdealUnit h)⁻¹ :
        (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) =
      (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x
          (C (W.toAffine.negY x y)) :
          FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) *
        (WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x :
          FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)⁻¹ := by
  rfl

/-- Agreement between `nonsingularXYIdealUnit` and Mathlib's `CoordinateRing.XYIdeal'`. -/
theorem nonsingularXYIdealUnit_eq_XYIdeal' {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    nonsingularXYIdealUnit h =
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal' (W := W.toAffine) h := by
  ext1
  rfl

end FieldNegMul

end NegMulAndInverse

/-! ### Secant-and-tangent ideal product identities -/

section MulXYIdeal

section RingLineIdentities

variable {R : Type u} [CommRing R]

private lemma XYIdeal_eval_linePolynomial_eq (W : WeierstrassCurve R) (x₁ y₁ ℓ x : R) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x
        (C ((WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ).eval x)) =
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x
        (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ) := by
  rw [XYIdeal_eq_span_XClass_YClass, XYIdeal_eq_span_XClass_YClass]
  refine span_pair_eq_of_sub_mem ?_
  rw [YClass_def, YClass_def, XClass_def, ← map_sub]
  have hlin :
      (Y - C (C ((WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ).eval x)) : R[X][Y]) -
          (Y - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)) =
        C (C ℓ) * C (X - C x) := by
    rw [eval_linePolynomial]
    change (Y - C (C (ℓ * (x - x₁) + y₁))) - (Y - C (C ℓ * (X - C x₁) + C y₁)) =
      C (C ℓ) * C (X - C x)
    simp only [C_add, C_sub, C_mul]
    ring
  rw [hlin, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- Over any commutative ring, `⟨X - x₁, Y - y₁⟩ = ⟨X - x₁, Y - λ(X)⟩` for
`λ(X) = ℓ(X - x₁) + y₁`. -/
theorem XYIdeal_linePolynomial_left (W : WeierstrassCurve R) (x₁ y₁ ℓ : R) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁) =
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₁
        (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ) := by
  have heval : (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ).eval x₁ = y₁ := by
    rw [eval_linePolynomial, sub_self, mul_zero, zero_add]
  have h := XYIdeal_eval_linePolynomial_eq W x₁ y₁ ℓ x₁
  rwa [heval] at h

/-- Over any commutative ring, `⟨X - x₃, Y - y₃⟩ = ⟨X - x₃, σ_X(Y) - λ(X)⟩` for
`x₃ = addX x₁ x₂ ℓ` and `y₃ = addY x₁ x₂ y₁ ℓ`. -/
theorem XYIdeal_add_eq_span_negPolynomial_sub_line (W : WeierstrassCurve R) (x₁ x₂ y₁ ℓ : R) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine
        (W.toAffine.addX x₁ x₂ ℓ) (C (W.toAffine.addY x₁ x₂ y₁ ℓ)) =
      Ideal.span
        {WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine (W.toAffine.addX x₁ x₂ ℓ),
          AdjoinRoot.mk W.toAffine.polynomial
            (W.toAffine.negPolynomial - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ))} := by
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  set y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
  rw [XYIdeal_eq_span_XClass_YClass,
    ← span_pair_neg_right
      (WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₃)
      (AdjoinRoot.mk W.toAffine.polynomial
        (W.toAffine.negPolynomial - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)))]
  refine span_pair_eq_of_sub_mem ?_
  rw [YClass_def, XClass_def, ← map_neg, ← map_sub]
  have hlin :
      (Y - C (C y₃) : R[X][Y]) -
          -(W.toAffine.negPolynomial - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)) =
        -C (C (W.a₁ + ℓ)) * C (X - C x₃) := by
    change (Y - C (C (-(ℓ * (x₃ - x₁) + y₁) - W.a₁ * x₃ - W.a₃))) -
        -((-(Y : R[X][Y]) - C (C W.a₁ * X + C W.a₃)) - C (C ℓ * (X - C x₁) + C y₁)) =
      -C (C (W.a₁ + ℓ)) * C (X - C x₃)
    simp only [C_add, C_sub, C_mul, C_neg]
    ring
  rw [hlin, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

private lemma C_addPolynomial_sub_mul_eq_polynomial (W : WeierstrassCurve R) (x₁ y₁ ℓ : R) :
    C (W.toAffine.addPolynomial x₁ y₁ ℓ) -
        (Y - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)) *
          (W.toAffine.negPolynomial - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)) =
      W.toAffine.polynomial := by
  rw [addPolynomial_expand]
  change C (-X ^ 3 + C (ℓ ^ 2 + W.a₁ * ℓ - W.a₂) * X ^ 2 +
        C (-2 * x₁ * ℓ ^ 2 - (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + W.a₁ * y₁ - W.a₄) * X +
        C (x₁ ^ 2 * ℓ ^ 2 - (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ + y₁ ^ 2 + W.a₃ * y₁ - W.a₆)) -
      (Y - C (C ℓ * (X - C x₁) + C y₁)) *
        ((-(Y : R[X][Y]) - C (C W.a₁ * X + C W.a₃)) - C (C ℓ * (X - C x₁) + C y₁)) =
    Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)
  simp only [C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat]
  ring

/-- In `R[W]`, the addition polynomial factors as
`W(X, λ(X)) = (Y - λ(X))(σ_X(Y) - λ(X))`. -/
theorem mk_C_addPolynomial_eq (W : WeierstrassCurve R) (x₁ y₁ ℓ : R) :
    AdjoinRoot.mk W.toAffine.polynomial (C (W.toAffine.addPolynomial x₁ y₁ ℓ)) =
      AdjoinRoot.mk W.toAffine.polynomial
          (Y - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)) *
        AdjoinRoot.mk W.toAffine.polynomial
          (W.toAffine.negPolynomial - C (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)) := by
  have hmk := congr_arg (AdjoinRoot.mk W.toAffine.polynomial)
    (C_addPolynomial_sub_mul_eq_polynomial W x₁ y₁ ℓ)
  rw [AdjoinRoot.mk_self, map_sub, map_mul] at hmk
  exact sub_eq_zero.mp hmk

private lemma sub_negY_sq_poly_identity (W : WeierstrassCurve R) (x₁ y₁ : R) :
    (-C (C 4 * X ^ 2 + C (4 * x₁ + W.b₂) * X + C (4 * x₁ ^ 2 + W.b₂ * x₁ + 2 * W.b₄)) *
          C (X - C x₁) +
        (Y - W.toAffine.negPolynomial) ^ 2) -
        C (C ((y₁ - W.toAffine.negY x₁ y₁) ^ 2)) =
      C (C 4) * (W.toAffine.polynomial - C (C (W.toAffine.polynomial.evalEval x₁ y₁))) := by
  rw [evalEval_polynomial_eq]
  change (-C (C 4 * X ^ 2 + C (4 * x₁ + (W.a₁ ^ 2 + 4 * W.a₂)) * X +
          C (4 * x₁ ^ 2 + (W.a₁ ^ 2 + 4 * W.a₂) * x₁ + 2 * (2 * W.a₄ + W.a₁ * W.a₃))) *
        C (X - C x₁) +
      (Y - (-(Y : R[X][Y]) - C (C W.a₁ * X + C W.a₃))) ^ 2) -
      C (C ((y₁ - (-y₁ - W.a₁ * x₁ - W.a₃)) ^ 2)) =
    C (C 4) *
      ((Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) -
        C (C (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ -
          (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆))))
  simp only [C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat]
  ring

/-- Explicit Nullstellensatz identity in `R[W]` for `(x₁, y₁)` satisfying `W(x₁, y₁) = 0`:
`(y₁ - σ_{x₁}(y₁))² = -(4X² + (4x₁ + b₂)X + (4x₁² + b₂x₁ + 2b₄))(X - x₁) + (Y - σ_X(Y))²`. -/
theorem mk_sub_negY_sq_eq {W : WeierstrassCurve R} {x₁ y₁ : R}
    (h₁ : W.toAffine.Equation x₁ y₁) :
    AdjoinRoot.mk W.toAffine.polynomial (C (C ((y₁ - W.toAffine.negY x₁ y₁) ^ 2))) =
      -AdjoinRoot.mk W.toAffine.polynomial
          (C (C 4 * X ^ 2 + C (4 * x₁ + W.b₂) * X + C (4 * x₁ ^ 2 + W.b₂ * x₁ + 2 * W.b₄))) *
        AdjoinRoot.mk W.toAffine.polynomial (C (X - C x₁)) +
      AdjoinRoot.mk W.toAffine.polynomial (Y - W.toAffine.negPolynomial) ^ 2 := by
  have heq : W.toAffine.polynomial.evalEval x₁ y₁ = 0 := h₁
  have hpoly := sub_negY_sq_poly_identity W x₁ y₁
  rw [heq, C_0, C_0, sub_zero] at hpoly
  have hmk := congr_arg (AdjoinRoot.mk W.toAffine.polynomial) hpoly
  rw [map_mul, AdjoinRoot.mk_self, mul_zero, map_sub, map_add, map_mul, map_neg, map_pow] at hmk
  exact (sub_eq_zero.mp hmk).symm

end RingLineIdentities

section FieldMulXYIdeal

variable {F : Type u} [Field F]

/-- Over a field `F`, for two affine points `(x₁, y₁)` and `(x₂, y₂)` on `W` not in opposite
vertical position, the three-generator ideal `⟨X - x₁, X - x₂, Y - σ_X(Y)⟩` in `F[W]` equals `⊤`.
-/
theorem span_XClass_XClass_Y_sub_negPolynomial_eq_top {W : WeierstrassCurve F}
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    Ideal.span
        ({WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₁,
          WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₂,
          AdjoinRoot.mk W.toAffine.polynomial (Y - W.toAffine.negPolynomial)} :
          Set W.toAffine.CoordinateRing) = ⊤ := by
  set mk := AdjoinRoot.mk W.toAffine.polynomial
  set I : Ideal W.toAffine.CoordinateRing := Ideal.span
    {WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₁,
      WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₂,
      mk (Y - W.toAffine.negPolynomial)}
  have hX₁ : WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₁ ∈ I :=
    Ideal.subset_span (by simp)
  have hX₂ : WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₂ ∈ I :=
    Ideal.subset_span (by simp)
  have hD : mk (Y - W.toAffine.negPolynomial) ∈ I := Ideal.subset_span (by simp)
  rw [Ideal.eq_top_iff_one]
  by_cases hx : x₁ = x₂
  · have hy₂ : y₁ = y₂ := y_eq_of_x_eq h₁ h₂ hx (hxy hx)
    have hneg_eq : W.toAffine.negY x₁ y₁ = W.toAffine.negY x₂ y₂ := by rw [hx, hy₂]
    have hy : y₁ ≠ W.toAffine.negY x₁ y₁ := hneg_eq ▸ hxy hx
    have hc_ne : (y₁ - W.toAffine.negY x₁ y₁) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hy)
    have hc_mem : mk (C (C ((y₁ - W.toAffine.negY x₁ y₁) ^ 2))) ∈ I := by
      have hD2 : mk (Y - W.toAffine.negPolynomial) ^ 2 ∈ I := by
        rw [sq]
        exact Ideal.mul_mem_left I _ hD
      rw [mk_sub_negY_sq_eq h₁, ← XClass_def]
      exact Ideal.add_mem I (Ideal.mul_mem_left I _ hX₁) hD2
    have hmul := I.mul_mem_left (mk (C (C (((y₁ - W.toAffine.negY x₁ y₁) ^ 2)⁻¹)))) hc_mem
    rwa [← map_mul, ← C_mul, ← C_mul, inv_mul_cancel₀ hc_ne, C_1, C_1, map_one] at hmul
  · have hc_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hdiff : mk (C (C (x₁ - x₂))) =
        -WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₁ +
          WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₂ := by
      rw [XClass_def, XClass_def, ← map_neg, ← map_add]
      congr 1
      simp only [C_sub]
      ring
    have hc_mem : mk (C (C (x₁ - x₂))) ∈ I := by
      rw [hdiff]
      exact Ideal.add_mem I (I.neg_mem hX₁) hX₂
    have hmul := I.mul_mem_left (mk (C (C (x₁ - x₂)⁻¹))) hc_mem
    rwa [← map_mul, ← C_mul, ← C_mul, inv_mul_cancel₀ hc_ne, C_1, C_1, map_one] at hmul

section WithDecidableEq

variable [DecidableEq F]

/-- Along a non-vertical chord or tangent line through `(x₁, y₁)` and `(x₂, y₂)` on `W`,
`⟨X - x₂, Y - y₂⟩ = ⟨X - x₂, Y - λ(X)⟩`. -/
theorem XYIdeal_linePolynomial_right {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₂ (C y₂) =
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₂
        (WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) := by
  have h := XYIdeal_eval_linePolynomial_eq W x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) x₂
  rwa [eval_linePolynomial_right h₁ h₂ hxy] at h

/-- For two affine points `(x₁, y₁)` and `(x₂, y₂)` on `W` not in opposite vertical position,
`⟨X - x₁, Y - y₁⟩ · ⟨X - x₂, Y - y₂⟩ · ⟨X - x₃⟩ = ⟨X - x₃, Y - y₃⟩ · ⟨Y - λ(X)⟩` in `F[W]`,
where `(x₃, y₃)` are the secant-or-tangent sum coordinates and `λ(X)` is the line polynomial. -/
theorem XYIdeal_mul_XYIdeal_eq {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁) *
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₂ (C y₂) *
        WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) =
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
          (C (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) *
        WeierstrassCurve.Affine.CoordinateRing.YIdeal W.toAffine
          (WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) := by
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  set y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
  set L := WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ
  set mk := AdjoinRoot.mk W.toAffine.polynomial
  set X₁ := WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₁
  set X₂ := WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₂
  set X₃ := WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x₃
  set YL := WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine L
  set NL := mk (W.toAffine.negPolynomial - C L)
  set D := mk (Y - W.toAffine.negPolynomial)
  have hcubic : X₁ * X₂ * X₃ = -(NL * YL) := by
    have hvieta := congr_arg (fun p : F[X] ↦ mk (C p)) (addPolynomial_slope_eq_neg_mul h₁ h₂ hxy)
    rw [mk_C_addPolynomial_eq, C_neg, C_mul, C_mul, map_neg, map_mul, map_mul] at hvieta
    change YL * NL = -(X₁ * X₂ * X₃) at hvieta
    rw [mul_comm NL YL, hvieta, neg_neg]
  have hspan_cubic :
      Ideal.span ({X₁} : Set W.toAffine.CoordinateRing) * Ideal.span {X₂} * Ideal.span {X₃} =
        Ideal.span {NL} * Ideal.span {YL} := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hcubic,
      Ideal.span_singleton_neg, ← Ideal.span_singleton_mul_span_singleton]
  have hshift_YL :
      Ideal.span ({YL} : Set W.toAffine.CoordinateRing) * Ideal.span {X₃} + Ideal.span {NL} =
        Ideal.span {D} * Ideal.span {X₃} + Ideal.span {NL} := by
    have hYD : YL - D = NL := by
      change mk (Y - C L) - mk (Y - W.toAffine.negPolynomial) = mk (W.toAffine.negPolynomial - C L)
      rw [← map_sub]
      congr 1
      ring
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      Submodule.add_eq_sup, ← Ideal.span_insert, Submodule.add_eq_sup, ← Ideal.span_insert,
      Set.pair_comm (YL * X₃) NL, Set.pair_comm (D * X₃) NL]
    refine span_pair_eq_of_sub_mem ?_
    have hsub : YL * X₃ - D * X₃ = X₃ * NL := by
      rw [← sub_mul, hYD, mul_comm]
    rw [hsub]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hI_top : Ideal.span ({X₁, X₂, D} : Set W.toAffine.CoordinateRing) = ⊤ :=
    span_XClass_XClass_Y_sub_negPolynomial_eq_top h₁ h₂ hxy
  rw [XYIdeal_linePolynomial_left W x₁ y₁ ℓ, XYIdeal_linePolynomial_right h₁ h₂ hxy,
    XYIdeal_eq_span_XClass_YClass, XYIdeal_eq_span_XClass_YClass, XIdeal_def, YIdeal_def,
    XYIdeal_add_eq_span_negPolynomial_sub_line]
  change (Ideal.span ({X₁, YL} : Set W.toAffine.CoordinateRing) * Ideal.span {X₂, YL}) *
      Ideal.span {X₃} =
    Ideal.span {X₃, NL} * Ideal.span {YL}
  calc
    (Ideal.span ({X₁, YL} : Set W.toAffine.CoordinateRing) * Ideal.span {X₂, YL}) *
        Ideal.span {X₃}
      = ((Ideal.span {X₁} + Ideal.span {YL}) * (Ideal.span {X₂} + Ideal.span {YL})) *
          Ideal.span {X₃} := by rw [span_pair_eq_add, span_pair_eq_add]
    _ = Ideal.span {X₁} * Ideal.span {X₂} * Ideal.span {X₃} +
          (Ideal.span {X₁} * Ideal.span {X₃} + Ideal.span {X₂} * Ideal.span {X₃} +
            Ideal.span {YL} * Ideal.span {X₃}) * Ideal.span {YL} := by
        simp only [add_mul, mul_add]
        ac_rfl
    _ = ((Ideal.span {X₁} + Ideal.span {X₂}) * Ideal.span {X₃} +
          (Ideal.span {YL} * Ideal.span {X₃} + Ideal.span {NL})) * Ideal.span {YL} := by
        rw [hspan_cubic]
        simp only [add_mul]
        ac_rfl
    _ = ((Ideal.span {X₁} + Ideal.span {X₂} + Ideal.span {D}) * Ideal.span {X₃} +
          Ideal.span {NL}) * Ideal.span {YL} := by
        rw [hshift_YL]
        simp only [add_mul, add_assoc]
    _ = (Ideal.span {X₁, X₂, D} * Ideal.span {X₃} + Ideal.span {NL}) * Ideal.span {YL} := by
        rw [span_triple_eq_add]
    _ = Ideal.span {X₃, NL} * Ideal.span {YL} := by
        rw [hI_top, Ideal.top_mul, ← span_pair_eq_add]

/-- Commuted Principal-Ideal-Left form of the secant-and-tangent ideal product identity:
`⟨X - x₃⟩ · (⟨X - x₁, Y - y₁⟩ · ⟨X - x₂, Y - y₂⟩) = ⟨Y - λ(X)⟩ · ⟨X - x₃, Y - y₃⟩`. -/
theorem XIdeal_mul_XYIdeal_mul_XYIdeal_eq {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) *
      (WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁) *
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₂ (C y₂)) =
      WeierstrassCurve.Affine.CoordinateRing.YIdeal W.toAffine
          (WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) *
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
          (C (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
  rw [mul_comm (WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine _),
    XYIdeal_mul_XYIdeal_eq h₁ h₂ hxy, mul_comm]

/-- For nonsingular affine points `(x₁, y₁)` and `(x₂, y₂)` on `W` not in opposite vertical
position, the product of the three collinear point ideals `⟨X - x₁, Y - y₁⟩`, `⟨X - x₂, Y - y₂⟩`,
and `⟨X - x₃, Y - σ_{x₃}(y₃)⟩` equals `⟨Y - λ(X)⟩`, proved by multiplying by `⟨X - x₃, Y - y₃⟩`
and cancelling the invertible fractional ideal `nonsingularXYIdealUnit`. -/
theorem XYIdeal_mul_three_eq_YIdeal {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁) *
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₂ (C y₂) *
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
          (C (W.toAffine.negY
            (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
            (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)))) =
      WeierstrassCurve.Affine.CoordinateRing.YIdeal W.toAffine
        (WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) := by
  have _ : IsDomain W.toAffine.CoordinateRing := isDomain_coordinateRing W
  have h₃ : W.toAffine.Nonsingular
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) :=
    nonsingular_add_of_nonsingular h₁ h₂ hxy
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  set y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
  set I₁ := WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁)
  set I₂ := WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₂ (C y₂)
  set I₃ := WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₃ (C y₃)
  set I₃' :=
    WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₃ (C (W.toAffine.negY x₃ y₃))
  set IL := WeierstrassCurve.Affine.CoordinateRing.YIdeal W.toAffine
    (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)
  have hmul : (I₁ * I₂ * I₃') * I₃ = IL * I₃ := by
    rw [mul_assoc (I₁ * I₂) I₃' I₃, XYIdeal_neg_mul_eq h₃,
      XYIdeal_mul_XYIdeal_eq h₁.1 h₂.1 hxy, mul_comm I₃ IL]
  have hunit :
      IsUnit (I₃ : FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) :=
    ⟨nonsingularXYIdealUnit h₃, rfl⟩
  refine FractionalIdeal.coeIdeal_inj (K := W.toAffine.FunctionField).mp ?_
  refine hunit.mul_right_inj.mp ?_
  rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, mul_comm I₃ _,
    mul_comm I₃ IL, hmul]

end WithDecidableEq

end FieldMulXYIdeal

end MulXYIdeal

/-! ### Ideal-class multiplication laws and the `pointToClass` homomorphism -/

section ClassGroupHomomorphism

variable {F : Type u} [Field F]

/-- In `ClassGroup F[W]`, the ideal classes of `(x, σ_x(y))` and `(x, y)` multiply to `1`. -/
theorem classGroup_mk_neg_mul_eq_one {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    ClassGroup.mk W.toAffine.FunctionField
        (nonsingularXYIdealUnit (nonsingular_neg_of_nonsingular h)) *
      ClassGroup.mk W.toAffine.FunctionField (nonsingularXYIdealUnit h) = 1 := by
  have _ : IsDomain W.toAffine.CoordinateRing := isDomain_coordinateRing W
  rw [← map_mul]
  have hcoe :
      ((nonsingularXYIdealUnit (nonsingular_neg_of_nonsingular h) *
          nonsingularXYIdealUnit h :
          (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) =
      (WeierstrassCurve.Affine.CoordinateRing.XIdeal W.toAffine x :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) := by
    rw [Units.val_mul, coe_nonsingularXYIdealUnit, coe_nonsingularXYIdealUnit,
      ← FractionalIdeal.coeIdeal_mul, XYIdeal_neg_mul_eq h]
  exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr
    ⟨WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine x, XClass_ne_zero W x,
      XIdeal_def W x⟩

/-- Underlying function mapping `0` to `0` and an affine nonsingular point `(x, y)` to the
additive ideal class of `⟨X - x, Y - y⟩` in `Additive (ClassGroup F[W])`. -/
noncomputable def pointToClassFun (W : WeierstrassCurve F) :
    W.toAffine.Point → Additive (ClassGroup W.toAffine.CoordinateRing)
  | .zero => 0
  | .some _ _ h =>
      Additive.ofMul (ClassGroup.mk W.toAffine.FunctionField (nonsingularXYIdealUnit h))

/-- Definitional characterization of `pointToClassFun`. -/
theorem pointToClassFun_def (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    pointToClassFun W P =
      match P with
      | .zero => 0
      | .some _ _ h =>
          Additive.ofMul (ClassGroup.mk W.toAffine.FunctionField (nonsingularXYIdealUnit h)) := by
  rfl

/-- `pointToClassFun` maps the point at infinity `0` to `0`. -/
@[simp]
theorem pointToClassFun_zero (W : WeierstrassCurve F) :
    pointToClassFun W 0 = 0 := by
  rfl

/-- `pointToClassFun` maps an affine nonsingular point `(x, y)` to the class of
`nonsingularXYIdealUnit h`. -/
@[simp]
theorem pointToClassFun_some {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    pointToClassFun W (WeierstrassCurve.Affine.Point.some x y h) =
      Additive.ofMul (ClassGroup.mk W.toAffine.FunctionField (nonsingularXYIdealUnit h)) := by
  rfl

section WithDecidableEq

variable [DecidableEq F]

/-- In `ClassGroup F[W]`, for nonsingular affine points `(x₁, y₁)` and `(x₂, y₂)` not in opposite
vertical position, the ideal classes multiply to the ideal class of their secant-or-tangent sum
`(x₃, y₃)`. -/
theorem classGroup_mk_mul_eq {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    ClassGroup.mk W.toAffine.FunctionField (nonsingularXYIdealUnit h₁) *
        ClassGroup.mk W.toAffine.FunctionField (nonsingularXYIdealUnit h₂) =
      ClassGroup.mk W.toAffine.FunctionField
        (nonsingularXYIdealUnit (nonsingular_add_of_nonsingular h₁ h₂ hxy)) := by
  have _ : IsDomain W.toAffine.CoordinateRing := isDomain_coordinateRing W
  rw [← map_mul]
  have hcoe₁₂ :
      ((nonsingularXYIdealUnit h₁ * nonsingularXYIdealUnit h₂ :
          (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) =
      ((WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₁ (C y₁) *
          WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x₂ (C y₂) :
          Ideal W.toAffine.CoordinateRing) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) := by
    rw [Units.val_mul, coe_nonsingularXYIdealUnit, coe_nonsingularXYIdealUnit,
      FractionalIdeal.coeIdeal_mul]
  refine (ClassGroup.mk_eq_mk_of_coe_ideal hcoe₁₂ (coe_nonsingularXYIdealUnit _)).mpr ?_
  refine ⟨WeierstrassCurve.Affine.CoordinateRing.XClass W.toAffine
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)),
    WeierstrassCurve.Affine.CoordinateRing.YClass W.toAffine
      (WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)),
    XClass_ne_zero W _, YClass_ne_zero W _, ?_⟩
  rw [← XIdeal_def, ← YIdeal_def]
  exact XIdeal_mul_XYIdeal_mul_XYIdeal_eq h₁.1 h₂.1 hxy

/-- The addition-preserving homomorphism `W(F) →+ Additive (ClassGroup F[W])` mapping `0` to `0`
and `(x, y)` to the ideal class of `⟨X - x, Y - y⟩`, proved directly across the five branches of
affine point addition. -/
noncomputable def pointToClass (W : WeierstrassCurve F) :
    W.toAffine.Point →+ Additive (ClassGroup W.toAffine.CoordinateRing) where
  toFun := pointToClassFun W
  map_zero' := rfl
  map_add' P₁ P₂ := by
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
    · change pointToClassFun W (0 + P₂) = 0 + pointToClassFun W P₂
      rw [point_zero_add, zero_add]
    · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
      · change pointToClassFun W (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) =
          pointToClassFun W (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 0
        rw [point_add_zero, add_zero]
      · by_cases hcond : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · rcases hcond with ⟨rfl, rfl⟩
          rw [point_add_of_x_eq_of_y_eq h₁ h₂ rfl rfl, pointToClassFun_zero,
            pointToClassFun_some, pointToClassFun_some, ← ofMul_mul]
          have hunit : nonsingularXYIdealUnit h₁ =
              nonsingularXYIdealUnit (nonsingular_neg_of_nonsingular h₂) := rfl
          rw [hunit, classGroup_mk_neg_mul_eq_one h₂, ofMul_one]
        · have hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂ := fun hx hy ↦ hcond ⟨hx, hy⟩
          rw [point_add_some_of_ne h₁ h₂ hxy, pointToClassFun_some, pointToClassFun_some,
            pointToClassFun_some, ← ofMul_mul, classGroup_mk_mul_eq h₁ h₂ hxy]

/-- Underlying function of `pointToClass` equals `pointToClassFun`. -/
theorem pointToClass_def (W : WeierstrassCurve F) :
    (pointToClass W : W.toAffine.Point → Additive (ClassGroup W.toAffine.CoordinateRing)) =
      pointToClassFun W := by
  rfl

/-- Pointwise evaluation of `pointToClass` via `pointToClassFun`. -/
theorem pointToClass_apply (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    pointToClass W P = pointToClassFun W P := by
  rfl

/-- `pointToClass` maps `0` to `0`. -/
theorem pointToClass_zero (W : WeierstrassCurve F) :
    pointToClass W 0 = 0 := by
  rfl

/-- `pointToClass` maps an affine nonsingular point `(x, y)` to the additive ideal class of
`nonsingularXYIdealUnit h`. -/
@[simp]
theorem pointToClass_some {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    pointToClass W (WeierstrassCurve.Affine.Point.some x y h) =
      Additive.ofMul (ClassGroup.mk W.toAffine.FunctionField (nonsingularXYIdealUnit h)) := by
  rfl

/-- `pointToClass` respects affine point negation, deduced directly from `(-P) + P = 0` and
additivity of `pointToClass` into the group `Additive (ClassGroup F[W])`. -/
theorem pointToClass_neg (W : WeierstrassCurve F) (P : W.toAffine.Point) :
    pointToClass W (-P) = -pointToClass W P := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← (pointToClass W).map_add, point_neg_add_self, (pointToClass W).map_zero]

/-- Characterization of the kernel on affine points: `pointToClass W (some x y h) = 0` holds if
and only if the integral ideal `⟨X - x, Y - y⟩` is principal in `F[W]`. -/
theorem pointToClass_some_eq_zero_iff {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    pointToClass W (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔
      ∃ f : W.toAffine.CoordinateRing, f ≠ 0 ∧
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal W.toAffine x (C y) = Ideal.span {f} := by
  have _ : IsDomain W.toAffine.CoordinateRing := isDomain_coordinateRing W
  rw [pointToClass_some, ofMul_eq_zero]
  exact ClassGroup.mk_eq_one_of_coe_ideal (coe_nonsingularXYIdealUnit h)

/-- Agreement between the constructed homomorphism `pointToClass` and Mathlib's
`WeierstrassCurve.Affine.Point.toClass`. -/
theorem pointToClass_eq_toClass (W : WeierstrassCurve F) :
    pointToClass W = WeierstrassCurve.Affine.Point.toClass := by
  ext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [pointToClass_some, nonsingularXYIdealUnit_eq_XYIdeal']
    rfl

end WithDecidableEq

end ClassGroupHomomorphism

end Papers.arxiv_2302_10640
