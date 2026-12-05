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

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinate Ring Integrity and Norm-Degree Theory for Weierstrass Curves

This module formalizes the coordinate-ring integrity proof and the norm-degree and quotient
dimension theory from Section 3 (Subsections 3.1 and 3.3) of Angdinata and Xu, *An Elementary
Formal Proof of the Group Law on Weierstrass Elliptic Curves in any Characteristic*.

All statements are formulated on the canonical Mathlib carriers `WeierstrassCurve`,
`WeierstrassCurve.Affine.polynomial`, `WeierstrassCurve.Affine.CoordinateRing`, and
`WeierstrassCurve.Affine.CoordinateRing.basis`, with every proof carried out step-by-step from
first principles under standard Lean axioms.

## Main results

* `monic_weierstrassPolynomial`, `degree_weierstrassPolynomial`,
  `natDegree_weierstrassPolynomial`: monicity and quadratic `Y`-degree of `W(X, Y)`.
* `exists_monic_linear_factors_of_mul_eq`, `irreducible_weierstrassPolynomial`,
  `prime_weierstrassPolynomial`, `isDomain_coordinateRing`: irreducibility of `W(X, Y)` via monic
  linear factorization `(Y - p(X))(Y - q(X))` and `X`-degree comparison, and integral-domain
  structure on `F[W] = F[X, Y] / ⟨W(X, Y)⟩` via unique factorization in `F[X, Y]`.
* `leftMulMatrix_smul_basis_eq`, `leftMulMatrix_transpose_smul_basis_eq`, `det_rowMulMatrix_eq`,
  `norm_smul_basis_eq`: explicit `2 × 2` multiplication matrix of `p(X) + q(X) Y` in the `{1, Y}`
  basis of `R[W]` over `R[X]` and its determinant formula for `Algebra.norm R[X]`.
* `degree_norm_smul_basis_eq`, `degree_norm_ne_one`, `natDegree_norm_ne_one`: exact `WithBot ℕ`
  degree formula `max (2 • p.degree) (2 • q.degree + 3)` and impossibility of norm degree `1`.
* `norm_eq_zero_iff`, `norm_ne_zero_of_ne_zero`, `finiteDimensional_quotient_span`,
  `not_finiteDimensional_quotient_span_zero`: non-vanishing of `Algebra.norm F[X] f` and
  finite-dimensionality of `F[W] / ⟨f⟩` over `F` for `f ≠ 0`, plus infinite-dimensionality at `0`.
* `exists_smithNormalForm_leftMulMatrix`, `quotientSpanEquivProd`,
  `finrank_quotient_span_eq_natDegree_norm_of_ne_zero`,
  `degree_norm_eq_finrank_quotient_span_of_ne_zero`: Smith normal form proof equating
  `deg_X(Nm(f))` with `dim_F(F[W] / ⟨f⟩)`.
-/

public section

namespace Papers.arxiv_2302_10640

open Polynomial
open scoped Matrix Polynomial.Bivariate

universe u

/-! ## Monicity, `Y`-degree, irreducibility of `W(X, Y)`, and integrity of `F[W]` -/

section PolynomialAndDomain

variable {R : Type u} [CommRing R]

private lemma weierstrassPolynomial_eq (W : WeierstrassCurve R) :
    W.toAffine.polynomial =
      Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
        C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) :=
  rfl

private lemma coeff_weierstrassPolynomial_zero (W : WeierstrassCurve R) :
    W.toAffine.polynomial.coeff 0 = -(X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  rw [weierstrassPolynomial_eq]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> first | contradiction | omega | ring

private lemma coeff_weierstrassPolynomial_one (W : WeierstrassCurve R) :
    W.toAffine.polynomial.coeff 1 = C W.a₁ * X + C W.a₃ := by
  rw [weierstrassPolynomial_eq]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> first | contradiction | omega | ring

private lemma coeff_weierstrassPolynomial_two (W : WeierstrassCurve R) :
    W.toAffine.polynomial.coeff 2 = 1 := by
  rw [weierstrassPolynomial_eq]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> first | contradiction | omega | ring

private lemma coeff_weierstrassPolynomial_of_two_lt (W : WeierstrassCurve R) {n : ℕ}
    (hn : 2 < n) : W.toAffine.polynomial.coeff n = 0 := by
  rw [weierstrassPolynomial_eq]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  split_ifs <;> first | omega | ring

/-- Over a nontrivial commutative ring, `W(X, Y)` has `Y`-degree `2` in `WithBot ℕ`. -/
theorem degree_weierstrassPolynomial [Nontrivial R] (W : WeierstrassCurve R) :
    W.toAffine.polynomial.degree = 2 := by
  refine le_antisymm ?_ ?_
  · rw [degree_le_iff_coeff_zero]
    intro m hm
    have hm2 : 2 < m := by exact_mod_cast hm
    exact coeff_weierstrassPolynomial_of_two_lt W hm2
  · refine le_degree_of_ne_zero ?_
    rw [coeff_weierstrassPolynomial_two]
    exact one_ne_zero

/-- Over a nontrivial commutative ring, `W(X, Y)` has `Y`-`natDegree` equal to `2`. -/
theorem natDegree_weierstrassPolynomial [Nontrivial R] (W : WeierstrassCurve R) :
    W.toAffine.polynomial.natDegree = 2 :=
  natDegree_eq_of_degree_eq_some (degree_weierstrassPolynomial W)

/-- The affine Weierstrass polynomial `W(X, Y)` is monic in `Y` over `R[X]`. -/
theorem monic_weierstrassPolynomial (W : WeierstrassCurve R) :
    W.toAffine.polynomial.Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact monic_of_subsingleton _
  · rw [Polynomial.Monic.def, Polynomial.leadingCoeff, natDegree_weierstrassPolynomial W,
      coeff_weierstrassPolynomial_two]

private lemma degree_linear_weierstrassCoeff_le (W : WeierstrassCurve R) :
    (C W.a₁ * X + C W.a₃ : R[X]).degree ≤ 1 := by
  refine (degree_add_le _ _).trans (max_le ?_ ?_)
  · exact (degree_C_mul_X_le W.a₁).trans le_rfl
  · exact degree_C_le.trans (by decide)

private lemma degree_cubic_weierstrassCoeff [Nontrivial R] (W : WeierstrassCurve R) :
    (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : R[X]).degree = 3 := by
  have hrest : (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : R[X]).degree < 3 := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 W.a₂) (by decide)
      · exact lt_of_le_of_lt (degree_C_mul_X_le W.a₄) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have hX3 : (X ^ 3 : R[X]).degree = 3 := degree_X_pow 3
  have eq_add :
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : R[X]) =
        X ^ 3 + (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    ring
  rw [eq_add, degree_add_eq_left_of_degree_lt (hX3 ▸ hrest), hX3]

/-- Any putative nontrivial factorization `W(X, Y) = g * h` over `R[X]` scales by inverse leading
coefficients to a monic linear factorization `W(X, Y) = (Y - C p) * (Y - C q)`. -/
theorem exists_monic_linear_factors_of_mul_eq [IsDomain R] (W : WeierstrassCurve R)
    {g h : R[X][Y]} (hgh : W.toAffine.polynomial = g * h) (hg : ¬IsUnit g) (hh : ¬IsUnit h) :
    ∃ p q : R[X], W.toAffine.polynomial = (Y - C p) * (Y - C q) := by
  have hW0 : W.toAffine.polynomial ≠ 0 := (monic_weierstrassPolynomial W).ne_zero
  have hmul0 : g * h ≠ 0 := hgh ▸ hW0
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hmul0
  have hh0 : h ≠ 0 := right_ne_zero_of_mul hmul0
  have hlead : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hgh, (monic_weierstrassPolynomial W).leadingCoeff]
  have hdeg_sum : g.natDegree + h.natDegree = 2 := by
    rw [← natDegree_mul hg0 hh0, ← hgh, natDegree_weierstrassPolynomial W]
  have hg_deg_ne_zero : g.natDegree ≠ 0 := by
    intro hd0
    apply hg
    rw [eq_C_of_natDegree_eq_zero hd0]
    refine isUnit_iff_exists_inv.mpr ⟨C h.leadingCoeff, ?_⟩
    rw [← C_mul]
    have h0lead : g.coeff 0 * h.leadingCoeff = 1 := by
      rw [← hd0, ← Polynomial.leadingCoeff]
      exact hlead
    rw [h0lead, C_1]
  have hh_deg_ne_zero : h.natDegree ≠ 0 := by
    intro hd0
    apply hh
    rw [eq_C_of_natDegree_eq_zero hd0]
    refine isUnit_iff_exists_inv.mpr ⟨C g.leadingCoeff, ?_⟩
    rw [← C_mul]
    have h0lead : h.coeff 0 * g.leadingCoeff = 1 := by
      rw [← hd0, ← Polynomial.leadingCoeff, mul_comm]
      exact hlead
    rw [h0lead, C_1]
  have hg1 : g.natDegree = 1 := by omega
  have hh1 : h.natDegree = 1 := by omega
  let p : R[X] := -(h.leadingCoeff * g.coeff 0)
  let q : R[X] := -(g.leadingCoeff * h.coeff 0)
  refine ⟨p, q, ?_⟩
  have hg_lin : C h.leadingCoeff * g = Y - C p := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    simp only [coeff_C_mul, coeff_sub, coeff_X, coeff_C]
    rcases n with _ | _ | n
    · split_ifs <;> first | contradiction | omega | (simp only [p]; ring)
    · have hc1 : g.coeff 1 = g.leadingCoeff := by rw [Polynomial.leadingCoeff, hg1]
      split_ifs <;> first
        | contradiction
        | omega
        | (rw [hc1, mul_comm h.leadingCoeff g.leadingCoeff, hlead]; ring)
    · have hgn : g.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hgn]
      split_ifs <;> first | contradiction | omega | ring
  have hh_lin : C g.leadingCoeff * h = Y - C q := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    simp only [coeff_C_mul, coeff_sub, coeff_X, coeff_C]
    rcases n with _ | _ | n
    · split_ifs <;> first | contradiction | omega | (simp only [q]; ring)
    · have hc1 : h.coeff 1 = h.leadingCoeff := by rw [Polynomial.leadingCoeff, hh1]
      split_ifs <;> first | contradiction | omega | (rw [hc1, hlead]; ring)
    · have hhn : h.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hhn]
      split_ifs <;> first | contradiction | omega | ring
  calc
    W.toAffine.polynomial = C 1 * (g * h) := by rw [C_1, one_mul, hgh]
    _ = C (g.leadingCoeff * h.leadingCoeff) * (g * h) := by rw [hlead]
    _ = (C h.leadingCoeff * g) * (C g.leadingCoeff * h) := by
      rw [C_mul]
      ring
    _ = (Y - C p) * (Y - C q) := by rw [hg_lin, hh_lin]

/-- Over any integral domain `R`, the Weierstrass polynomial `W(X, Y)` is irreducible in
`R[X][Y]`, proved via monic linear `Y`-factorization and `X`-degree comparison. -/
theorem irreducible_weierstrassPolynomial [IsDomain R] (W : WeierstrassCurve R) :
    Irreducible W.toAffine.polynomial := by
  refine Irreducible.mk ?_ ?_
  · intro hu
    have hdeg0 : W.toAffine.polynomial.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_weierstrassPolynomial W] at hdeg0
    omega
  · intro g h hgh
    by_contra! hnot
    rcases hnot with ⟨hg, hh⟩
    rcases exists_monic_linear_factors_of_mul_eq W hgh hg hh with ⟨p, q, hfac⟩
    have hexp :
        (Y - C p) * (Y - C q) = Y ^ 2 - C (p + q) * Y + C (p * q) := by
      rw [C_add, C_mul]
      ring
    rw [hexp] at hfac
    have hsum : C W.a₁ * X + C W.a₃ = -(p + q) := by
      have hc1 := congr_arg (fun P : R[X][Y] ↦ P.coeff 1) hfac
      rw [coeff_weierstrassPolynomial_one W] at hc1
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1
      split_ifs at hc1 <;> first | contradiction | omega | linear_combination hc1
    have hprod : -(X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) = p * q := by
      have hc0 := congr_arg (fun P : R[X][Y] ↦ P.coeff 0) hfac
      rw [coeff_weierstrassPolynomial_zero W] at hc0
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0
      split_ifs at hc0 <;> first | contradiction | omega | linear_combination hc0
    have hdeg_prod : (p * q).degree = 3 := by
      rw [← hprod, degree_neg, degree_cubic_weierstrassCoeff W]
    have hp0 : p ≠ 0 := by
      intro hp
      simp [hp] at hdeg_prod
    have hq0 : q ≠ 0 := by
      intro hq
      simp [hq] at hdeg_prod
    have hnat_prod : p.natDegree + q.natDegree = 3 := by
      rw [degree_mul, degree_eq_natDegree hp0, degree_eq_natDegree hq0,
        ← Nat.cast_add] at hdeg_prod
      exact Nat.cast_injective hdeg_prod
    have hdeg_add_ge : (2 : WithBot ℕ) ≤ (p + q).degree := by
      rcases lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
      · have hlt' : p.degree < q.degree := by
          rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0]
          exact_mod_cast hlt
        have hq2 : 2 ≤ q.natDegree := by omega
        rw [degree_add_eq_right_of_degree_lt hlt', degree_eq_natDegree hq0]
        exact_mod_cast hq2
      · omega
      · have hgt' : q.degree < p.degree := by
          rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0]
          exact_mod_cast hgt
        have hp2 : 2 ≤ p.natDegree := by omega
        rw [degree_add_eq_left_of_degree_lt hgt', degree_eq_natDegree hp0]
        exact_mod_cast hp2
    have hdeg_add_le : (p + q).degree ≤ 1 := by
      have hpq_eq : p + q = -(C W.a₁ * X + C W.a₃) := by
        rw [hsum, neg_neg]
      rw [hpq_eq, degree_neg]
      exact degree_linear_weierstrassCoeff_le W
    have hcontr : (2 : WithBot ℕ) ≤ 1 := hdeg_add_ge.trans hdeg_add_le
    exact absurd hcontr (by decide)

/-- Over a field `F`, `W(X, Y)` is a prime element of the UFD `F[X][Y]`. -/
theorem prime_weierstrassPolynomial {F : Type u} [Field F] (W : WeierstrassCurve F) :
    Prime W.toAffine.polynomial :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_weierstrassPolynomial W)

/-- Over a field `F`, the affine coordinate ring `F[W] = F[X, Y] / ⟨W(X, Y)⟩` is an integral
domain, deduced from `AdjoinRoot.isDomain_of_prime` and primality of `W(X, Y)`. -/
theorem isDomain_coordinateRing {F : Type u} [Field F] (W : WeierstrassCurve F) :
    IsDomain W.toAffine.CoordinateRing :=
  AdjoinRoot.isDomain_of_prime (prime_weierstrassPolynomial W)

end PolynomialAndDomain

/-! ## Multiplication matrix in the `{1, Y}` basis and norm-degree formulas -/

section NormAndDegree

variable {R : Type u} [CommRing R]

/-- Quadratic relation for `Y²` in `R[W]` expressed in the `{1, Y}` basis over `R[X]`. -/
theorem mk_Y_sq_eq (W : WeierstrassCurve R) :
    (AdjoinRoot.mk W.toAffine.polynomial Y) ^ 2 =
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) • (1 : W.toAffine.CoordinateRing) -
        (C W.a₁ * X + C W.a₃) • AdjoinRoot.mk W.toAffine.polynomial Y := by
  have hzero :
      AdjoinRoot.mk W.toAffine.polynomial
        (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 :=
    AdjoinRoot.mk_self
  rw [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at hzero
  simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_one]
  linear_combination hzero

/-- Action of right-multiplication by `Y` on `p(X) • 1 + q(X) • Y` in `R[W]`. -/
theorem smul_basis_mul_Y_eq (W : WeierstrassCurve R) (p q : R[X]) :
    (p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y) *
        AdjoinRoot.mk W.toAffine.polynomial Y =
      (q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) • (1 : W.toAffine.CoordinateRing) +
        (p - q * (C W.a₁ * X + C W.a₃)) • AdjoinRoot.mk W.toAffine.polynomial Y := by
  have hY2 := mk_Y_sq_eq W
  simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_sub] at hY2 ⊢
  linear_combination AdjoinRoot.of W.toAffine.polynomial q * hY2

/-- Unique coordinate expansion of any `f : R[W]` along `CoordinateRing.basis` `{1, Y}`. -/
theorem eq_smul_basis_repr (W : WeierstrassCurve R) (f : W.toAffine.CoordinateRing) :
    (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr f 0 •
        (1 : W.toAffine.CoordinateRing) +
      (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr f 1 •
        AdjoinRoot.mk W.toAffine.polynomial Y = f := by
  have hsum := (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).sum_repr f
  rw [Fin.sum_univ_two, WeierstrassCurve.Affine.CoordinateRing.basis_zero,
    WeierstrassCurve.Affine.CoordinateRing.basis_one] at hsum
  exact hsum

/-- Coordinates of `p • 1 + q • Y` in `CoordinateRing.basis` `{1, Y}` over `R[X]`. -/
theorem basis_repr_smul (W : WeierstrassCurve R) (p q : R[X]) :
    (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr
        (p • (1 : W.toAffine.CoordinateRing) +
          q • AdjoinRoot.mk W.toAffine.polynomial Y) 0 = p ∧
      (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr
        (p • (1 : W.toAffine.CoordinateRing) +
          q • AdjoinRoot.mk W.toAffine.polynomial Y) 1 = q := by
  have h0 :
      (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr
          (1 : W.toAffine.CoordinateRing) =
        Finsupp.single 0 1 := by
    rw [← WeierstrassCurve.Affine.CoordinateRing.basis_zero]
    exact (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr_self 0
  have h1 :
      (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr
          (AdjoinRoot.mk W.toAffine.polynomial Y) =
        Finsupp.single 1 1 := by
    rw [← WeierstrassCurve.Affine.CoordinateRing.basis_one]
    exact (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine).repr_self 1
  simp only [map_add, map_smul, h0, h1, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
  simp

/-- Explicit `2 × 2` left-multiplication matrix of `p(X) • 1 + q(X) • Y` in the `{1, Y}` basis
of `R[W]` over `R[X]`. -/
theorem leftMulMatrix_smul_basis_eq (W : WeierstrassCurve R) (p q : R[X]) :
    Algebra.leftMulMatrix (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
        (p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y) =
      Matrix.of
        ![![p, q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)],
          ![q, p - q * (C W.a₁ * X + C W.a₃)]] := by
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let f := p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y
  have hc0 := basis_repr_smul W p q
  have hc1 := basis_repr_smul W
    (q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))
    (p - q * (C W.a₁ * X + C W.a₃))
  rw [← smul_basis_mul_Y_eq W p q] at hc1
  refine Matrix.ext fun i j ↦ ?_
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change b.repr (f * b j) i = _
  fin_cases i <;> fin_cases j
  · simpa [b, f, WeierstrassCurve.Affine.CoordinateRing.basis_zero] using hc0.1
  · simpa [b, f, WeierstrassCurve.Affine.CoordinateRing.basis_one] using hc1.1
  · simpa [b, f, WeierstrassCurve.Affine.CoordinateRing.basis_zero] using hc0.2
  · simpa [b, f, WeierstrassCurve.Affine.CoordinateRing.basis_one] using hc1.2

/-- Transpose of `Algebra.leftMulMatrix` in the `{1, Y}` basis, matching the row-action matrix
convention `![![p, q], ![q * (X³ + a₂X² + a₄X + a₆), p - q * (a₁X + a₃)]]` and sharing the same
determinant. -/
theorem leftMulMatrix_transpose_smul_basis_eq (W : WeierstrassCurve R) (p q : R[X]) :
    (Algebra.leftMulMatrix (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)
        (p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y))ᵀ =
      Matrix.of
        ![![p, q],
          ![q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆),
            p - q * (C W.a₁ * X + C W.a₃)]] := by
  rw [leftMulMatrix_smul_basis_eq]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the row-convention `2 × 2` multiplication matrix equals the determinant of
`Algebra.leftMulMatrix` and expands to `p² - p q (a₁X + a₃) - q² (X³ + a₂X² + a₄X + a₆)`. -/
theorem det_rowMulMatrix_eq (W : WeierstrassCurve R) (p q : R[X]) :
    Matrix.det
        (Matrix.of
          ![![p, q],
            ![q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆),
              p - q * (C W.a₁ * X + C W.a₃)]]) =
      p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
        q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit polynomial formula for the `R[X]`-algebra norm of `p(X) • 1 + q(X) • Y` in `R[W]`,
computed directly from `Algebra.norm_eq_matrix_det` and `leftMulMatrix_smul_basis_eq`. -/
theorem norm_smul_basis_eq (W : WeierstrassCurve R) (p q : R[X]) :
    Algebra.norm R[X]
        (p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y) =
      p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
        q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  rw [Algebra.norm_eq_matrix_det (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine),
    ← Matrix.det_transpose, leftMulMatrix_transpose_smul_basis_eq, det_rowMulMatrix_eq]

/-- Exact `WithBot ℕ` degree formula for the `R[X]`-norm of `p(X) • 1 + q(X) • Y` over an
integral domain `R`, proved by comparing `2 • p.degree`, `p.degree + q.degree + 1`, and
`2 • q.degree + 3` across the cases `p.natDegree ≤ q.natDegree + 1` and
`q.natDegree + 1 < p.natDegree`. -/
theorem degree_norm_smul_basis_eq [IsDomain R] (W : WeierstrassCurve R) (p q : R[X]) :
    (Algebra.norm R[X]
        (p • (1 : W.toAffine.CoordinateRing) +
          q • AdjoinRoot.mk W.toAffine.polynomial Y)).degree =
      max (2 • p.degree) (2 • q.degree + 3) := by
  rw [norm_smul_basis_eq]
  set A : R[X] := C W.a₁ * X + C W.a₃
  set B : R[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  have hB : B.degree = 3 := degree_cubic_weierstrassCoeff W
  have hA : A.degree ≤ 1 := degree_linear_weierstrassCoeff_le W
  by_cases hp : p = 0
  · subst hp
    by_cases hq : q = 0
    · subst hq
      simp
    · have hq2B : (q ^ 2 * B).degree = 2 • q.degree + 3 := by
        rw [degree_mul, degree_pow, hB]
      simp [hq2B]
  · by_cases hq : q = 0
    · subst hq
      have hp2 : (p ^ 2).degree = 2 • p.degree := degree_pow p 2
      simp [hp2]
    · have hdp : p.degree = (p.natDegree : WithBot ℕ) := degree_eq_natDegree hp
      have hdq : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq
      have hp2 : (p ^ 2).degree = ((2 * p.natDegree : ℕ) : WithBot ℕ) := by
        rw [degree_pow, hdp, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hq2B : (q ^ 2 * B).degree = ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_pow, hdq, hB, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
        rfl
      have hpqA : (p * q * A).degree ≤ ((p.natDegree + q.natDegree + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_mul, hdp, hdq]
        have h1 :
            (p.natDegree : WithBot ℕ) + (q.natDegree : WithBot ℕ) + A.degree ≤
              (p.natDegree : WithBot ℕ) + (q.natDegree : WithBot ℕ) + 1 :=
          add_le_add_right hA _
        simpa [Nat.cast_add] using h1
      have h2p_coe : 2 • p.degree = ((2 * p.natDegree : ℕ) : WithBot ℕ) := by
        rw [hdp, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      have h2q3_coe : 2 • q.degree + 3 = ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) := by
        rw [hdq, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
        rfl
      by_cases hle : p.natDegree ≤ q.natDegree + 1
      · have hnat1 : 2 * p.natDegree < 2 * q.natDegree + 3 := by omega
        have hnat2 : p.natDegree + q.natDegree + 1 < 2 * q.natDegree + 3 := by omega
        have hlt1 : (p ^ 2).degree < (q ^ 2 * B).degree := by
          rw [hp2, hq2B]
          exact_mod_cast hnat1
        have hlt2 : (p * q * A).degree < (q ^ 2 * B).degree := by
          refine lt_of_le_of_lt hpqA ?_
          rw [hq2B]
          exact_mod_cast hnat2
        have hsub_lt : (p ^ 2 - p * q * A).degree < (q ^ 2 * B).degree :=
          lt_of_le_of_lt (degree_sub_le _ _) (max_lt hlt1 hlt2)
        have hmax_le :
            ((2 * p.natDegree : ℕ) : WithBot ℕ) ≤ ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) := by
          exact_mod_cast hnat1.le
        rw [degree_sub_eq_right_of_degree_lt hsub_lt, hq2B, h2p_coe, h2q3_coe,
          max_eq_right hmax_le]
      · have hnat1 : p.natDegree + q.natDegree + 1 < 2 * p.natDegree := by omega
        have hnat2 : 2 * q.natDegree + 3 < 2 * p.natDegree := by omega
        have hlt1 : (p * q * A).degree < (p ^ 2).degree := by
          refine lt_of_le_of_lt hpqA ?_
          rw [hp2]
          exact_mod_cast hnat1
        have hlt2 : (q ^ 2 * B).degree < (p ^ 2).degree := by
          rw [hq2B, hp2]
          exact_mod_cast hnat2
        have hadd_lt : (p * q * A + q ^ 2 * B).degree < (p ^ 2).degree :=
          lt_of_le_of_lt (degree_add_le _ _) (max_lt hlt1 hlt2)
        have hrew : p ^ 2 - p * q * A - q ^ 2 * B = p ^ 2 - (p * q * A + q ^ 2 * B) := by
          ring
        have hmax_le :
            ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) ≤ ((2 * p.natDegree : ℕ) : WithBot ℕ) := by
          exact_mod_cast hnat2.le
        rw [hrew, degree_sub_eq_left_of_degree_lt hadd_lt, hp2, h2p_coe, h2q3_coe,
          max_eq_left hmax_le]

/-- For every `f` in `R[W]` over an integral domain `R`, `(Algebra.norm R[X] f).degree ≠ 1`. -/
theorem degree_norm_ne_one [IsDomain R] (W : WeierstrassCurve R)
    (f : W.toAffine.CoordinateRing) :
    (Algebra.norm R[X] f).degree ≠ 1 := by
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let p : R[X] := b.repr f 0
  let q : R[X] := b.repr f 1
  rw [← eq_smul_basis_repr W f, degree_norm_smul_basis_eq W p q]
  intro hmax
  rcases le_total (2 • p.degree) (2 • q.degree + 3) with hle | hle
  · rw [max_eq_right hle] at hmax
    by_cases hq : q = 0
    · simp [hq] at hmax
    · rw [degree_eq_natDegree hq, nsmul_eq_mul] at hmax
      have hcoe : ((2 * q.natDegree + 3 : ℕ) : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) := by
        simpa [Nat.cast_add, Nat.cast_mul] using hmax
      have hnat : 2 * q.natDegree + 3 = 1 := WithBot.coe_injective hcoe
      omega
  · rw [max_eq_left hle] at hmax
    by_cases hp : p = 0
    · simp [hp] at hmax
    · rw [degree_eq_natDegree hp, nsmul_eq_mul] at hmax
      have hcoe : ((2 * p.natDegree : ℕ) : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) := by
        simpa [Nat.cast_mul] using hmax
      have hnat : 2 * p.natDegree = 1 := WithBot.coe_injective hcoe
      omega

/-- For every `f` in `R[W]` over an integral domain `R`, `(Algebra.norm R[X] f).natDegree ≠ 1`. -/
theorem natDegree_norm_ne_one [IsDomain R] (W : WeierstrassCurve R)
    (f : W.toAffine.CoordinateRing) :
    (Algebra.norm R[X] f).natDegree ≠ 1 := by
  intro hnat
  have hne0 : Algebra.norm R[X] f ≠ 0 := by
    intro h0
    simp [h0] at hnat
  apply degree_norm_ne_one W f
  rw [degree_eq_natDegree hne0, hnat]
  rfl

/-- Over an integral domain `R`, `Algebra.norm R[X] f = 0` holds if and only if `f = 0`. -/
theorem norm_eq_zero_iff [IsDomain R] (W : WeierstrassCurve R)
    (f : W.toAffine.CoordinateRing) :
    Algebra.norm R[X] f = 0 ↔ f = 0 := by
  constructor
  · intro hnorm
    let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
    let p : R[X] := b.repr f 0
    let q : R[X] := b.repr f 1
    have hdeg : (Algebra.norm R[X] f).degree = ⊥ := by simp [hnorm]
    rw [← eq_smul_basis_repr W f, degree_norm_smul_basis_eq W p q] at hdeg
    have hp0 : p = 0 := by
      by_contra hp
      have hle : (0 : WithBot ℕ) ≤ max (2 • p.degree) (2 • q.degree + 3) := by
        refine le_trans ?_ (le_max_left _ _)
        rw [degree_eq_natDegree hp, nsmul_eq_mul]
        exact_mod_cast Nat.zero_le (2 * p.natDegree)
      rw [hdeg] at hle
      exact absurd hle (by decide)
    have hq0 : q = 0 := by
      by_contra hq
      have hle : (3 : WithBot ℕ) ≤ max (2 • p.degree) (2 • q.degree + 3) := by
        refine le_trans ?_ (le_max_right _ _)
        rw [degree_eq_natDegree hq, nsmul_eq_mul]
        have hnat : 3 ≤ 2 * q.natDegree + 3 := by omega
        exact_mod_cast hnat
      rw [hdeg] at hle
      exact absurd hle (by decide)
    rw [← eq_smul_basis_repr W f]
    change p • (1 : W.toAffine.CoordinateRing) + q • AdjoinRoot.mk W.toAffine.polynomial Y = 0
    simp [hp0, hq0]
  · rintro rfl
    rw [Algebra.norm_eq_matrix_det (WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine)]
    simp

/-- For any nonzero `f : R[W]` over an integral domain `R`, `Algebra.norm R[X] f ≠ 0`. -/
theorem norm_ne_zero_of_ne_zero [IsDomain R] (W : WeierstrassCurve R)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) :
    Algebra.norm R[X] f ≠ 0 :=
  (norm_eq_zero_iff W f).not.mpr hf

end NormAndDegree

/-! ## Smith normal form and quotient dimension over a field -/

section QuotientFinrank

variable {F : Type u} [Field F]

/-- Explicit `2 × 2` Smith normal form factorization `M * [f] * N = Matrix.diagonal d` over
`F[X]` for left multiplication by a nonzero `f : F[W]` in the `{1, Y}` basis, where `M` and `N`
are invertible `2 × 2` matrices over `F[X]` and `d` are the Smith coefficients of `⟨f⟩`. -/
theorem exists_smithNormalForm_leftMulMatrix (W : WeierstrassCurve F)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) :
    let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
    let hI : Ideal.span ({f} : Set W.toAffine.CoordinateRing) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr hf
    let d := Ideal.smithCoeffs b (Ideal.span ({f} : Set W.toAffine.CoordinateRing)) hI
    ∃ M N : Matrix (Fin 2) (Fin 2) F[X],
      IsUnit M ∧ IsUnit N ∧ (∀ i : Fin 2, d i ≠ 0) ∧
        M * Algebra.leftMulMatrix b f * N = Matrix.diagonal d := by
  classical
  have _ : IsDomain W.toAffine.CoordinateRing := isDomain_coordinateRing W
  let S := W.toAffine.CoordinateRing
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let I : Ideal S := Ideal.span ({f} : Set S)
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hf
  let d : Fin 2 → F[X] := Ideal.smithCoeffs b I hI
  let b' : Module.Basis (Fin 2) F[X] S := Ideal.ringBasis b I hI
  let bI : Module.Basis (Fin 2) F[X] I := Ideal.selfBasis b I hI
  let mulHom : S →ₗ[F[X]] I :=
    { toFun := fun x ↦ ⟨f * x, Ideal.mul_mem_right x I (Ideal.mem_span_singleton_self f)⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add f x y)
      map_smul' := fun r x ↦ Subtype.ext (mul_smul_comm r f x) }
  have hbij : Function.Bijective mulHom := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hval : f * x = f * y := congr_arg Subtype.val hxy
      exact mul_left_cancel₀ hf hval
    · rcases Ideal.mem_span_singleton.mp y.2 with ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx.symm⟩
  let φ : S ≃ₗ[F[X]] I := LinearEquiv.ofBijective mulHom hbij
  let b'' : Module.Basis (Fin 2) F[X] S := bI.map φ.symm
  have hmul_b'' : ∀ j : Fin 2, f * b'' j = d j • b' j := by
    intro j
    have happ : (φ (b'' j) : S) = f * b'' j := rfl
    rw [← happ]
    have hsymm : φ (b'' j) = bI j := by
      simp [b'']
    rw [hsymm]
    exact Ideal.selfBasis_def b I hI j
  let M : Matrix (Fin 2) (Fin 2) F[X] := b'.toMatrix b
  let N : Matrix (Fin 2) (Fin 2) F[X] := b.toMatrix b''
  have hM_unit : IsUnit M := by
    refine isUnit_iff_exists_inv.mpr ⟨b.toMatrix b', ?_⟩
    exact b'.toMatrix_mul_toMatrix_flip b
  have hN_unit : IsUnit N := by
    refine isUnit_iff_exists_inv.mpr ⟨b''.toMatrix b, ?_⟩
    exact b.toMatrix_mul_toMatrix_flip b''
  have hd_ne : ∀ i : Fin 2, d i ≠ 0 := Ideal.smithCoeffs_ne_zero b I hI
  refine ⟨M, N, hM_unit, hN_unit, hd_ne, ?_⟩
  let Lf : S →ₗ[F[X]] S := Algebra.lmul F[X] S f
  have hM_id : M = LinearMap.toMatrix b b' LinearMap.id :=
    (LinearMap.toMatrix_id_eq_basis_toMatrix b b').symm
  have hN_id : N = LinearMap.toMatrix b'' b LinearMap.id :=
    (LinearMap.toMatrix_id_eq_basis_toMatrix b'' b).symm
  have hLf : Algebra.leftMulMatrix b f = LinearMap.toMatrix b b Lf :=
    Algebra.leftMulMatrix_apply b f
  rw [hM_id, hN_id, hLf, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  have hcomp : (LinearMap.id.comp Lf).comp LinearMap.id = Lf := by ext; rfl
  rw [hcomp]
  refine Matrix.ext fun i j ↦ ?_
  rw [LinearMap.toMatrix_apply]
  change b'.repr (f * b'' j) i = Matrix.diagonal d i j
  rw [hmul_b'' j, map_smul, b'.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Matrix.diagonal_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

/-- Direct-sum (`×`) `F`-linear decomposition of `F[W] / ⟨f⟩` into two cyclic `F[X]`-quotients
`F[X] / ⟨d 0⟩ × F[X] / ⟨d 1⟩` via `Ideal.quotientEquivPiSpan`. -/
noncomputable def quotientSpanEquivProd (W : WeierstrassCurve F)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) :
    let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
    let hI : Ideal.span ({f} : Set W.toAffine.CoordinateRing) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr hf
    let d := Ideal.smithCoeffs b (Ideal.span ({f} : Set W.toAffine.CoordinateRing)) hI
    (W.toAffine.CoordinateRing ⧸ Ideal.span ({f} : Set W.toAffine.CoordinateRing)) ≃ₗ[F]
      (F[X] ⧸ Ideal.span ({d 0} : Set F[X])) × (F[X] ⧸ Ideal.span ({d 1} : Set F[X])) :=
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let hI : Ideal.span ({f} : Set W.toAffine.CoordinateRing) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hf
  let d := Ideal.smithCoeffs b (Ideal.span ({f} : Set W.toAffine.CoordinateRing)) hI
  let I := Ideal.span ({f} : Set W.toAffine.CoordinateRing)
  let e₁ := (I.quotientEquivPiSpan b hI).restrictScalars F
  let e₂ :
      (∀ i : Fin 2, F[X] ⧸ Ideal.span ({d i} : Set F[X])) ≃ₗ[F]
        (F[X] ⧸ Ideal.span ({d 0} : Set F[X])) × (F[X] ⧸ Ideal.span ({d 1} : Set F[X])) :=
    { toFun := fun g ↦ (g 0, g 1)
      invFun := fun pq i ↦
        match i with
        | ⟨0, _⟩ => pq.1
        | ⟨1, _⟩ => pq.2
      left_inv := fun g ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ by
        ext <;> rfl
      map_smul' := fun _ _ ↦ by
        ext <;> rfl }
  e₁.trans e₂

/-- For any nonzero polynomial `g : F[X]`, `F[X] / ⟨g⟩` is finite-dimensional over `F` of
dimension `g.natDegree`, via the power basis of `AdjoinRoot g`. -/
theorem finrank_quotient_span_polynomial_eq_natDegree {g : F[X]} (hg : g ≠ 0) :
    FiniteDimensional F (F[X] ⧸ Ideal.span ({g} : Set F[X])) ∧
      Module.finrank F (F[X] ⧸ Ideal.span ({g} : Set F[X])) = g.natDegree :=
  ⟨PowerBasis.finite (AdjoinRoot.powerBasis hg), (AdjoinRoot.powerBasis hg).finrank⟩

/-- Totalization guard: for any nonzero `f : F[W]`, the quotient `F[W] / ⟨f⟩` is genuinely
finite-dimensional over `F` (so `Module.finrank F (F[W] / ⟨f⟩)` is never junk `0`). -/
theorem finiteDimensional_quotient_span (W : WeierstrassCurve F)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) :
    FiniteDimensional F
      (W.toAffine.CoordinateRing ⧸ Ideal.span ({f} : Set W.toAffine.CoordinateRing)) := by
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let hI : Ideal.span ({f} : Set W.toAffine.CoordinateRing) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hf
  have hd0 : Ideal.smithCoeffs b (Ideal.span ({f} : Set W.toAffine.CoordinateRing)) hI 0 ≠ 0 :=
    Ideal.smithCoeffs_ne_zero b _ hI 0
  have hd1 : Ideal.smithCoeffs b (Ideal.span ({f} : Set W.toAffine.CoordinateRing)) hI 1 ≠ 0 :=
    Ideal.smithCoeffs_ne_zero b _ hI 1
  have hfin0 := (finrank_quotient_span_polynomial_eq_natDegree hd0).1
  have hfin1 := (finrank_quotient_span_polynomial_eq_natDegree hd1).1
  exact Module.Finite.equiv (quotientSpanEquivProd W hf).symm

/-- Boundary check at `f = 0`: the quotient `F[W] / ⟨0⟩` is infinite-dimensional over `F`,
showing that the `f ≠ 0` hypothesis in the `finrank` identity is essential. -/
theorem not_finiteDimensional_quotient_span_zero (W : WeierstrassCurve F) :
    ¬FiniteDimensional F
      (W.toAffine.CoordinateRing ⧸
        Ideal.span ({(0 : W.toAffine.CoordinateRing)} : Set W.toAffine.CoordinateRing)) := by
  intro hfin
  let I0 : Ideal W.toAffine.CoordinateRing :=
    Ideal.span ({(0 : W.toAffine.CoordinateRing)} : Set W.toAffine.CoordinateRing)
  let ι : F[X] →ₗ[F] W.toAffine.CoordinateRing ⧸ I0 :=
    { toFun := fun p ↦ Ideal.Quotient.mk I0 (p • (1 : W.toAffine.CoordinateRing))
      map_add' := fun p q ↦ by rw [add_smul, map_add]
      map_smul' := fun c p ↦ by
        rw [IsScalarTower.smul_assoc]
        exact map_smul (Ideal.Quotient.mkₐ F I0) c (p • (1 : W.toAffine.CoordinateRing)) }
  have hι_inj : Function.Injective ι := by
    intro p q hpq
    have hsub : ι (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hmem : (p - q) • (1 : W.toAffine.CoordinateRing) ∈ I0 :=
      Ideal.Quotient.eq_zero_iff_mem.mp hsub
    change (p - q) • (1 : W.toAffine.CoordinateRing) ∈
      Ideal.span ({(0 : W.toAffine.CoordinateRing)} : Set W.toAffine.CoordinateRing) at hmem
    rw [Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hmem
    have hrepr := (basis_repr_smul W (p - q) 0).1
    simp only [zero_smul, add_zero, hmem, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
    exact sub_eq_zero.mp hrepr.symm
  have hFX_fin : FiniteDimensional F F[X] := FiniteDimensional.of_injective ι hι_inj
  have hlin : LinearIndependent F (fun n : ℕ ↦ (X : F[X]) ^ n) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hcoeff := congr_arg (Polynomial.lcoeff F i) hsum
    simp only [map_sum, map_smul, lcoeff_apply, coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte, map_zero] at hcoeff
    exact hcoeff
  exact Infinite.not_finite hlin.finite

/-- For any nonzero `f : F[W]`, the `X`-`natDegree` of `Algebra.norm F[X] f` equals the
`F`-dimension `Module.finrank F (F[W] / ⟨f⟩)`, proved via the Smith normal form `M [f] N =
diag(d₀, d₁)`, direct-sum decomposition `F[W]/⟨f⟩ ≃ₗ[F] F[X]/⟨d₀⟩ × F[X]/⟨d₁⟩`, and unit
determinants `det M, det N ∈ F[X]ˣ`. -/
theorem finrank_quotient_span_eq_natDegree_norm_of_ne_zero (W : WeierstrassCurve F)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) :
    (Algebra.norm F[X] f).natDegree =
      Module.finrank F
        (W.toAffine.CoordinateRing ⧸ Ideal.span ({f} : Set W.toAffine.CoordinateRing)) := by
  let b := WeierstrassCurve.Affine.CoordinateRing.basis W.toAffine
  let hI : Ideal.span ({f} : Set W.toAffine.CoordinateRing) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hf
  let d := Ideal.smithCoeffs b (Ideal.span ({f} : Set W.toAffine.CoordinateRing)) hI
  rcases exists_smithNormalForm_leftMulMatrix W hf with ⟨M, N, hM, hN, hd, hSNF⟩
  have hdet_eq : M.det * Algebra.norm F[X] f * N.det = d 0 * d 1 := by
    have hdet := congr_arg Matrix.det hSNF
    rw [Matrix.det_mul, Matrix.det_mul, ← Algebra.norm_eq_matrix_det b f,
      Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    exact hdet
  have hM_det_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hN_det_unit : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN
  have hM_ne : M.det ≠ 0 := hM_det_unit.ne_zero
  have hN_ne : N.det ≠ 0 := hN_det_unit.ne_zero
  have hnorm_ne : Algebra.norm F[X] f ≠ 0 := norm_ne_zero_of_ne_zero W hf
  have hdeg_prod : (Algebra.norm F[X] f).natDegree = (d 0).natDegree + (d 1).natDegree := by
    have hdeg_lhs := congr_arg Polynomial.natDegree hdet_eq
    rw [natDegree_mul (mul_ne_zero hM_ne hnorm_ne) hN_ne,
      natDegree_mul hM_ne hnorm_ne,
      natDegree_eq_zero_of_isUnit hM_det_unit,
      natDegree_eq_zero_of_isUnit hN_det_unit,
      natDegree_mul (hd 0) (hd 1), zero_add, add_zero] at hdeg_lhs
    exact hdeg_lhs
  have h0 := finrank_quotient_span_polynomial_eq_natDegree (hd 0)
  have h1 := finrank_quotient_span_polynomial_eq_natDegree (hd 1)
  have _ : FiniteDimensional F (F[X] ⧸ Ideal.span ({d 0} : Set F[X])) := h0.1
  have _ : FiniteDimensional F (F[X] ⧸ Ideal.span ({d 1} : Set F[X])) := h1.1
  have hfinrank :
      Module.finrank F
          (W.toAffine.CoordinateRing ⧸ Ideal.span ({f} : Set W.toAffine.CoordinateRing)) =
        (d 0).natDegree + (d 1).natDegree := by
    rw [LinearEquiv.finrank_eq (quotientSpanEquivProd W hf), Module.finrank_prod, h0.2, h1.2]
  exact hdeg_prod.trans hfinrank.symm

/-- `WithBot ℕ` (`Polynomial.degree`) form of the quotient-dimension identity for any nonzero
`f : F[W]`, combining `norm_ne_zero_of_ne_zero` with
`finrank_quotient_span_eq_natDegree_norm_of_ne_zero`. -/
theorem degree_norm_eq_finrank_quotient_span_of_ne_zero (W : WeierstrassCurve F)
    {f : W.toAffine.CoordinateRing} (hf : f ≠ 0) :
    (Algebra.norm F[X] f).degree =
      (Module.finrank F
        (W.toAffine.CoordinateRing ⧸
          Ideal.span ({f} : Set W.toAffine.CoordinateRing)) : WithBot ℕ) := by
  rw [degree_eq_natDegree (norm_ne_zero_of_ne_zero W hf),
    finrank_quotient_span_eq_natDegree_norm_of_ne_zero W hf]

end QuotientFinrank

end Papers.arxiv_2302_10640
