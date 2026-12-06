module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilda Rech Bansimba, Regis Freguin
   Babindamana, Basile Guy Richard Bossoto, "A New Hyperbola based Approach to factoring Integers",
   arXiv:2304.07474v1, https://arxiv.org/abs/2304.07474v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import PaperLib.AlgebraicGeometry.EllipticCurve.QuarticModel
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Curve Transformations in the Hyperbola Factorization Framework

This module formalizes the chain of birational algebraic curve transformations in Section 2 of
Gilda Rech Bansimba, Regis Freguin Babindamana, and Basile Guy Richard Bossoto,
*A New Hyperbola based Approach to factoring Integers* (`arXiv:2304.07474v1`), linking the
symmetric hyperbola-root quartic $R_n(X, Y) = 0$ to a Jacobi quartic $J_Q(X, Z)$, a singular
cubic Weierstrass curve $E_w(x, y)$, and its short Weierstrass form $E_{k \neq 2, 3}(X', Y)$ in
Lean under standard Lean axioms.

## Main declarations

- `quarticRX`, `quarticRXY`, `quarticGamma`, `quarticR`, `quarticR_eq_decomp`,
  `quarticR_eq_factor`, `remark_quarticRX_vanishing`: the degree-$4$ equation $R_n(X, Y) = 0$
  satisfied by $(x_{P_2} + x_{P_3}, x_{P_2} x_{P_3})$, its additive decomposition into $X$-pure,
  $XY$-mixed, and constant components, its biquadratic factorization, and vanishing identities.
- `jacobiB`, `jacobiC`, `jacobiD`, `jacobiE`, `JacobiEquation`, `jacobiRHS_eq_sq`,
  `jacobiEquation_iff_eq_or_eq_neg`: the Jacobi quartic $J_Q(X, Z)$ and its two-branch quadratic
  splitting $Z = \pm (X^2 - 8 n X + n^4 + 14 n^2 + 1)$.
- `isoRToJacobiZ`, `isoJacobiToRY`, `isoRToJacobi`, `isoJacobiToR`,
  `quarticR_eq_zero_iff_jacobiEquation`, `jacobiEquation_iff_quarticR_eq_zero`,
  `isoJacobiToR_isoRToJacobi`, `isoRToJacobi_isoJacobiToR`, `equivRJacobi`: the affine
  isomorphism $\mathcal{I} : R_n(X, Y) \simeq J_Q(X, Z)$ over fields of characteristic $\neq 2$
  with $n(n^2 - 1)(n^2 + 1) \neq 0$, and over $\mathbb{Q}$ for $n > 1$.
- `parabolic_equation_repaired`, `erratum_parabolic_remark_missing_factor`: the parabolic
  equation satisfied by $(X, Y)$ on the positive branch of $J_Q$, together with a counterexample
  at $n = 15$ to the literal formula omitting $(n^2 + 1)$ in the linear coefficient.
- `jacobiQuarticPoly`, `jacobiQuarticPoly_eq_sq`, `jacobi_quarticDisc_eq_zero`: singularity of
  $J_Q(X, Z)$ via vanishing of its quartic discriminant.
- `special_point_1`, `special_point_2`, `special_point_3`, `special_point_4_repaired`,
  `erratum_special_point_4_Y_mismatch`, `example_n_15`, `example_n_21`, `example_n_35`: the four
  special parametric points on $R_n$ and $J_Q$ (repairing the $Y$-coordinate of the fourth point,
  with a counterexample at $n = 15$) and the worked numerical examples $n = 15, 21, 35$.
- `weierstrassModel`, `weierstrassModel_Δ`, `mapJacobiToWeierstrass`, `mapWeierstrassToJacobi`,
  `bijOnJacobiRegToWeierstrassReg`, `mapJacobiToWeierstrass_minus_branch`,
  `erratum_jacobi_minus_branch_not_injective`, `equivJacobiPlusWeierstrassReg`: Washington's
  singular Weierstrass curve $E_w(x, y)$ and birational equivalence $\mathcal{J}$ with $J_Q(X, Z)$.
- `shortWeierstrassModel`, `shortWeierstrassVarChange`, `shortWeierstrassVarChange_smul`,
  `isoWeierstrassToShort`, `isoShortToWeierstrass`, `equivWeierstrassShort`: the short
  Weierstrass model $E_{k \neq 2, 3}(X', Y)$ and isomorphism $\mathcal{K}$ in characteristic
  $\neq 2, 3$.

## Source correspondence

- Section 2, quartic equation $R_n(X, Y)$ and decomposition (`Hyperbo_approach.tex`, lines
  305–317 and 463–473): `quarticRX`, `quarticRXY`, `quarticGamma`, `quarticR`,
  `quarticR_eq_decomp`, `quarticR_eq_factor`, `remark_quarticRX_vanishing`.
- Section 2, Jacobi quartic $J_Q(X, Z)$ and isomorphism $\mathcal{I}$ (`Hyperbo_approach.tex`,
  lines 476–508): `jacobiB`, `jacobiC`, `jacobiD`, `jacobiE`, `JacobiEquation`, `jacobiRHS_eq_sq`,
  `jacobiEquation_iff_eq_or_eq_neg`, `isoRToJacobiZ`, `isoJacobiToRY`, `isoRToJacobi`,
  `isoJacobiToR`, `quarticR_eq_zero_iff_jacobiEquation`, `jacobiEquation_iff_quarticR_eq_zero`,
  `equivRJacobi`.
- Section 2, parabolic equation remark (`Hyperbo_approach.tex`, lines 513–522):
  `parabolic_equation_repaired`, `erratum_parabolic_remark_missing_factor`.
- Section 2, singularity of $J_Q(X, Z)$ (`Hyperbo_approach.tex`, lines 542–568):
  `jacobiQuarticPoly`, `jacobiQuarticPoly_eq_sq`, `jacobi_quarticDisc_eq_zero`.
- Section 2, special points and numerical examples (`Hyperbo_approach.tex`, lines 571–586):
  `special_point_1`, `special_point_2`, `special_point_3`, `special_point_4_repaired`,
  `erratum_special_point_4_Y_mismatch`, `example_n_15`, `example_n_21`, `example_n_35`.
- Section 2, Weierstrass curve $E_w(x, y)$ and birational equivalence $\mathcal{J}$
  (`Hyperbo_approach.tex`, lines 590–650): `weierstrassModel`, `weierstrassModel_a₁`,
  `weierstrassModel_a₂_eq_two_mul_e`, `weierstrassModel_a₃`, `weierstrassModel_a₄`,
  `weierstrassModel_a₆_eq_neg_eight_mul_e_cube`, `weierstrassModel_Δ`,
  `mapJacobiToWeierstrass`, `mapWeierstrassToJacobi`, `bijOnJacobiRegToWeierstrassReg`,
  `mapJacobiToWeierstrass_minus_branch`, `erratum_jacobi_minus_branch_not_injective`,
  `equivJacobiPlusWeierstrassReg`.
- Section 2, short Weierstrass curve $E_{k \neq 2, 3}(X', Y)$ and isomorphism $\mathcal{K}$
  (`Hyperbo_approach.tex`, lines 652–669): `shortWeierstrassModel`,
  `shortWeierstrassVarChange`, `shortWeierstrassVarChange_smul`, `isoWeierstrassToShort`,
  `isoShortToWeierstrass`, `equation_shortWeierstrass_iff`, `equivWeierstrassShort`.
-/

public section

namespace Papers.arxiv_2304_07474

/-! ### Quartic equation `R_n(X, Y)` and additive decomposition -/

section QuarticEquationR

variable {R : Type*} [CommRing R]

/-- The $X$-dependent part $R_X(X)$ in the decomposition $R_n(X, Y) = R_X + R_{XY} + \gamma$. -/
@[expose]
def quarticRX (n X : R) : R :=
  16 * n ^ 4 * X ^ 4 - 128 * n ^ 5 * X ^ 3 + (320 * n ^ 6 - 32 * n ^ 8 - 32 * n ^ 4) * X ^ 2 +
    (128 * n ^ 9 - 256 * n ^ 7 + 128 * n ^ 5) * X

/-- Definitional unfolding of `quarticRX`. -/
theorem quarticRX_def (n X : R) :
    quarticRX n X =
      16 * n ^ 4 * X ^ 4 - 128 * n ^ 5 * X ^ 3 + (320 * n ^ 6 - 32 * n ^ 8 - 32 * n ^ 4) * X ^ 2 +
        (128 * n ^ 9 - 256 * n ^ 7 + 128 * n ^ 5) * X := rfl

/-- The $Y$-dependent part $R_{XY}(X, Y)$ in the decomposition
$R_n(X, Y) = R_X + R_{XY} + \gamma$. -/
@[expose]
def quarticRXY (n X Y : R) : R :=
  -(16 * n ^ 6 + 16 * n ^ 2 - 32 * n ^ 4) * Y ^ 2 - 64 * n ^ 4 * X ^ 2 * Y +
    (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X * Y -
    (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4) * Y

/-- Definitional unfolding of `quarticRXY`. -/
theorem quarticRXY_def (n X Y : R) :
    quarticRXY n X Y =
      -(16 * n ^ 6 + 16 * n ^ 2 - 32 * n ^ 4) * Y ^ 2 - 64 * n ^ 4 * X ^ 2 * Y +
        (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X * Y -
        (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4) * Y := rfl

/-- The constant term $\gamma = 16 n^{12} - 64 n^{10} + 96 n^8 - 64 n^6 + 16 n^4$ of
$R_n(X, Y)$. -/
@[expose]
def quarticGamma (n : R) : R :=
  16 * n ^ 12 - 64 * n ^ 10 + 96 * n ^ 8 - 64 * n ^ 6 + 16 * n ^ 4

/-- Definitional unfolding of `quarticGamma`. -/
theorem quarticGamma_def (n : R) :
    quarticGamma n = 16 * n ^ 12 - 64 * n ^ 10 + 96 * n ^ 8 - 64 * n ^ 6 + 16 * n ^ 4 := rfl

/-- The quartic polynomial $R_n(X, Y)$ satisfied by $(X, Y) = (x_{P_2} + x_{P_3},
x_{P_2} x_{P_3})$. -/
@[expose]
def quarticR (n X Y : R) : R :=
  16 * n ^ 4 * X ^ 4 - 128 * n ^ 5 * X ^ 3 + (320 * n ^ 6 - 32 * n ^ 8 - 32 * n ^ 4) * X ^ 2 +
    (128 * n ^ 9 - 256 * n ^ 7 + 128 * n ^ 5) * X -
    (16 * n ^ 6 + 16 * n ^ 2 - 32 * n ^ 4) * Y ^ 2 - 64 * n ^ 4 * X ^ 2 * Y +
    (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X * Y -
    (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4) * Y +
    16 * n ^ 12 - 64 * n ^ 10 + 96 * n ^ 8 - 64 * n ^ 6 + 16 * n ^ 4

/-- Definitional unfolding of `quarticR`. -/
theorem quarticR_def (n X Y : R) :
    quarticR n X Y =
      16 * n ^ 4 * X ^ 4 - 128 * n ^ 5 * X ^ 3 + (320 * n ^ 6 - 32 * n ^ 8 - 32 * n ^ 4) * X ^ 2 +
        (128 * n ^ 9 - 256 * n ^ 7 + 128 * n ^ 5) * X -
        (16 * n ^ 6 + 16 * n ^ 2 - 32 * n ^ 4) * Y ^ 2 - 64 * n ^ 4 * X ^ 2 * Y +
        (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X * Y -
        (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4) * Y +
        16 * n ^ 12 - 64 * n ^ 10 + 96 * n ^ 8 - 64 * n ^ 6 + 16 * n ^ 4 := rfl

/-- Additive decomposition $R_n(X, Y) = R_X(X) + R_{XY}(X, Y) + \gamma$. -/
theorem quarticR_eq_decomp (n X Y : R) :
    quarticR n X Y = quarticRX n X + quarticRXY n X Y + quarticGamma n := by
  rw [quarticR_def, quarticRX_def, quarticRXY_def, quarticGamma_def]
  ring1

/-- Two-branch factorization of $R_n(X, Y)$ into two degree-$1$ factors in $Y$. -/
theorem quarticR_eq_factor (n X Y : R) :
    quarticR n X Y =
      (16 * n ^ 3 * (X + (n - 1) ^ 2) ^ 2 - 16 * n ^ 2 * (n + 1) ^ 2 * Y) *
        (n * (X - (n + 1) ^ 2) ^ 2 + (n - 1) ^ 2 * Y) := by
  rw [quarticR_def]
  ring1

/-- Vanishing of `quarticRX n` at $X = 4n$. -/
theorem quarticRX_four_mul (n : R) : quarticRX n (4 * n) = 0 := by
  rw [quarticRX_def]; ring1

/-- Vanishing of `quarticRX n` at $X = 0$. -/
theorem quarticRX_zero (n : R) : quarticRX n 0 = 0 := by
  rw [quarticRX_def]; ring1

/-- Vanishing of `quarticRX n ((n + 1) ^ 2) + quarticGamma n`. -/
theorem quarticRX_add_one_sq_add_gamma (n : R) :
    quarticRX n ((n + 1) ^ 2) + quarticGamma n = 0 := by
  rw [quarticRX_def, quarticGamma_def]; ring1

/-- Vanishing of `quarticRX n (-(n - 1) ^ 2) + quarticGamma n`. -/
theorem quarticRX_neg_sub_one_sq_add_gamma (n : R) :
    quarticRX n (-(n - 1) ^ 2) + quarticGamma n = 0 := by
  rw [quarticRX_def, quarticGamma_def]; ring1

/-- Vanishing of `quarticRXY n (4 * n) (4 * n ^ 2)`. -/
theorem quarticRXY_four_mul (n : R) : quarticRXY n (4 * n) (4 * n ^ 2) = 0 := by
  rw [quarticRXY_def]; ring1

/-- Vanishing identities for $R_X$, $R_X + \gamma$, and $R_{XY}$ at distinguished values. -/
theorem remark_quarticRX_vanishing (n : R) :
    quarticRX n (4 * n) = 0 ∧
      quarticRX n 0 = 0 ∧
      quarticRX n ((n + 1) ^ 2) + quarticGamma n = 0 ∧
      quarticRX n (-(n - 1) ^ 2) + quarticGamma n = 0 ∧
      quarticRXY n (4 * n) (4 * n ^ 2) = 0 :=
  ⟨quarticRX_four_mul n, quarticRX_zero n, quarticRX_add_one_sq_add_gamma n,
    quarticRX_neg_sub_one_sq_add_gamma n, quarticRXY_four_mul n⟩

end QuarticEquationR

/-! ### Jacobi quartic `J_Q(X, Z)` and isomorphism `\mathcal{I}` -/

section JacobiQuartic

variable {R : Type*} [CommRing R]

/-- The cubic coefficient $b = -16n$ of the Jacobi quartic $J_Q(X, Z)$. -/
@[expose]
def jacobiB (n : R) : R := -16 * n

/-- Definitional unfolding of `jacobiB`. -/
@[simp, grind =] theorem jacobiB_def (n : R) : jacobiB n = -16 * n := rfl

/-- The quadratic coefficient $c = 2n^4 + 92n^2 + 2$ of the Jacobi quartic $J_Q(X, Z)$. -/
@[expose]
def jacobiC (n : R) : R := 2 * n ^ 4 + 92 * n ^ 2 + 2

/-- Definitional unfolding of `jacobiC`. -/
@[simp, grind =] theorem jacobiC_def (n : R) : jacobiC n = 2 * n ^ 4 + 92 * n ^ 2 + 2 := rfl

/-- The linear coefficient $d = -(16n^5 + 224n^3 + 16n)$ of the Jacobi quartic $J_Q(X, Z)$. -/
@[expose]
def jacobiD (n : R) : R := -(16 * n ^ 5 + 224 * n ^ 3 + 16 * n)

/-- Definitional unfolding of `jacobiD`. -/
@[simp, grind =] theorem jacobiD_def (n : R) :
    jacobiD n = -(16 * n ^ 5 + 224 * n ^ 3 + 16 * n) := rfl

/-- The square root $e = n^4 + 14n^2 + 1$ of the constant term $e^2$ of $J_Q(X, Z)$. -/
@[expose]
def jacobiE (n : R) : R := n ^ 4 + 14 * n ^ 2 + 1

/-- Definitional unfolding of `jacobiE`. -/
@[simp, grind =] theorem jacobiE_def (n : R) : jacobiE n = n ^ 4 + 14 * n ^ 2 + 1 := rfl

/-- Expanded form of $e^2 = n^8 + 28n^6 + 198n^4 + 28n^2 + 1$. -/
theorem jacobiE_sq (n : R) :
    jacobiE n ^ 2 = n ^ 8 + 28 * n ^ 6 + 198 * n ^ 4 + 28 * n ^ 2 + 1 := by
  rw [jacobiE_def]; ring1

/-- Factorization $d = -16 n e$ relating `jacobiD` and `jacobiE`. -/
theorem jacobiD_eq (n : R) : jacobiD n = -16 * n * jacobiE n := by
  rw [jacobiD_def, jacobiE_def]; ring1

/-- The Jacobi quartic equation $Z^2 = X^4 + b X^3 + c X^2 + d X + e^2$ via
`WeierstrassCurve.QuarticEquation`. -/
@[expose]
def JacobiEquation (n X Z : R) : Prop :=
  WeierstrassCurve.QuarticEquation 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2) X Z

/-- Definitional unfolding of `JacobiEquation`. -/
theorem jacobiEquation_def (n X Z : R) :
    JacobiEquation n X Z ↔
      WeierstrassCurve.QuarticEquation 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2)
        X Z :=
  Iff.rfl

/-- Polynomial equality characterization of `JacobiEquation`. -/
@[simp, grind =] theorem jacobiEquation_iff (n X Z : R) :
    JacobiEquation n X Z ↔
      Z ^ 2 = 1 * X ^ 4 + jacobiB n * X ^ 3 + jacobiC n * X ^ 2 +
        jacobiD n * X + jacobiE n ^ 2 :=
  WeierstrassCurve.quarticEquation_iff 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2) X Z

/-- Exact square factorization of the right-hand side of $J_Q(X, Z)$:
$X^4 + b X^3 + c X^2 + d X + e^2 = (X^2 - 8 n X + e)^2$. -/
theorem jacobiRHS_eq_sq (n X : R) :
    1 * X ^ 4 + jacobiB n * X ^ 3 + jacobiC n * X ^ 2 + jacobiD n * X + jacobiE n ^ 2 =
      (X ^ 2 - 8 * n * X + jacobiE n) ^ 2 := by
  rw [jacobiB_def, jacobiC_def, jacobiD_def, jacobiE_def]
  ring1

/-- Over an integral domain, $(X, Z)$ satisfies `JacobiEquation n` if and only if
$Z = \pm (X^2 - 8 n X + e)$. -/
theorem jacobiEquation_iff_eq_or_eq_neg [IsDomain R] (n X Z : R) :
    JacobiEquation n X Z ↔
      Z = X ^ 2 - 8 * n * X + jacobiE n ∨ Z = -(X ^ 2 - 8 * n * X + jacobiE n) := by
  rw [jacobiEquation_iff, jacobiRHS_eq_sq, sq_eq_sq_iff_eq_or_eq_neg]

end JacobiQuartic

private lemma four_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h := pow_ne_zero 2 h2; norm_num at h; exact h

private lemma six_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (6 : K) ≠ 0 := by
  have h := mul_ne_zero h2 h3; norm_num at h; exact h

private lemma twenty_seven_ne_zero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (27 : K) ≠ 0 := by
  have h := pow_ne_zero 3 h3; norm_num at h; exact h

private lemma thirty_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (32 : K) ≠ 0 := by
  have h := pow_ne_zero 5 h2; norm_num at h; exact h

private lemma cube_sub_sq_ne_zero {K : Type*} [Field K] {n : K} (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) :
    (n ^ 3 - n) ^ 2 ≠ 0 := by
  have hfac : (n ^ 3 - n) ^ 2 = n ^ 2 * (n ^ 2 - 1) ^ 2 := by ring1
  rw [hfac]
  exact mul_ne_zero (pow_ne_zero 2 hn0) (pow_ne_zero 2 hn1)

section IsoRJacobi

variable {K : Type*} [Field K]

/-- The $Z$-coordinate of the affine isomorphism $\mathcal{I} : R_n(X, Y) \to J_Q(X, Z)$. -/
@[expose]
def isoRToJacobiZ (n X Y : K) : K :=
  (n ^ 2 - 1) ^ 2 / (n * (n ^ 2 + 1)) *
    (Y + (64 * n ^ 4 * X ^ 2 - (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X +
      (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4)) / (32 * (n ^ 3 - n) ^ 2))

/-- Definitional unfolding of `isoRToJacobiZ`. -/
theorem isoRToJacobiZ_def (n X Y : K) :
    isoRToJacobiZ n X Y =
      (n ^ 2 - 1) ^ 2 / (n * (n ^ 2 + 1)) *
        (Y + (64 * n ^ 4 * X ^ 2 - (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X +
          (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4)) / (32 * (n ^ 3 - n) ^ 2)) := rfl

/-- The $Y$-coordinate of the inverse isomorphism $\mathcal{I}^{-1} : J_Q(X, Z) \to R_n(X, Y)$. -/
@[expose]
def isoJacobiToRY (n X Z : K) : K :=
  (32 * n ^ 3 * (n ^ 2 + 1) * Z -
    (64 * n ^ 4 * X ^ 2 - (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X +
      (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4))) / (32 * (n ^ 3 - n) ^ 2)

/-- Definitional unfolding of `isoJacobiToRY`. -/
theorem isoJacobiToRY_def (n X Z : K) :
    isoJacobiToRY n X Z =
      (32 * n ^ 3 * (n ^ 2 + 1) * Z -
        (64 * n ^ 4 * X ^ 2 - (384 * n ^ 5 + 64 * n ^ 7 + 64 * n ^ 3) * X +
          (192 * n ^ 8 + 640 * n ^ 6 + 192 * n ^ 4))) / (32 * (n ^ 3 - n) ^ 2) := rfl

/-- The affine map $\mathcal{I} : (X, Y) \mapsto (X, Z)$ from $R_n(X, Y)$ to $J_Q(X, Z)$. -/
@[expose]
def isoRToJacobi (n : K) (p : K × K) : K × K :=
  (p.1, isoRToJacobiZ n p.1 p.2)

/-- Definitional unfolding of `isoRToJacobi`. -/
theorem isoRToJacobi_def (n : K) (p : K × K) :
    isoRToJacobi n p = (p.1, isoRToJacobiZ n p.1 p.2) := rfl

/-- First coordinate of `isoRToJacobi`. -/
@[simp, grind =] theorem isoRToJacobi_fst (n : K) (p : K × K) :
    (isoRToJacobi n p).1 = p.1 := rfl

/-- Second coordinate of `isoRToJacobi`. -/
@[simp, grind =] theorem isoRToJacobi_snd (n : K) (p : K × K) :
    (isoRToJacobi n p).2 = isoRToJacobiZ n p.1 p.2 := rfl

/-- The inverse affine map $\mathcal{I}^{-1} : (X, Z) \mapsto (X, Y)$ from $J_Q(X, Z)$ to
$R_n(X, Y)$. -/
@[expose]
def isoJacobiToR (n : K) (p : K × K) : K × K :=
  (p.1, isoJacobiToRY n p.1 p.2)

/-- Definitional unfolding of `isoJacobiToR`. -/
theorem isoJacobiToR_def (n : K) (p : K × K) :
    isoJacobiToR n p = (p.1, isoJacobiToRY n p.1 p.2) := rfl

/-- First coordinate of `isoJacobiToR`. -/
@[simp, grind =] theorem isoJacobiToR_fst (n : K) (p : K × K) :
    (isoJacobiToR n p).1 = p.1 := rfl

/-- Second coordinate of `isoJacobiToR`. -/
@[simp, grind =] theorem isoJacobiToR_snd (n : K) (p : K × K) :
    (isoJacobiToR n p).2 = isoJacobiToRY n p.1 p.2 := rfl

/-- Fundamental identity relating $R_n(X, Y)$ to the Jacobi quartic residual under
$\mathcal{I}$. -/
theorem quarticR_eq_mul_sub_jacobiRHS {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) (X Y : K) :
    quarticR n X Y =
      16 * n ^ 4 * (n ^ 2 + 1) ^ 2 / (n ^ 2 - 1) ^ 2 *
        ((1 * X ^ 4 + jacobiB n * X ^ 3 + jacobiC n * X ^ 2 + jacobiD n * X + jacobiE n ^ 2) -
          isoRToJacobiZ n X Y ^ 2) := by
  have h32 : (32 : K) ≠ 0 := thirty_two_ne_zero h2
  have hcube : (n ^ 3 - n) ^ 2 ≠ 0 := cube_sub_sq_ne_zero hn0 hn1
  have hden1 : 32 * (n ^ 3 - n) ^ 2 ≠ 0 := mul_ne_zero h32 hcube
  have hden2 : n * (n ^ 2 + 1) ≠ 0 := mul_ne_zero hn0 hn2
  have hden3 : (n ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hn1
  rw [quarticR_def, jacobiB_def, jacobiC_def, jacobiD_def, jacobiE_def, isoRToJacobiZ_def]
  field_simp
  ring1

/-- Equation equivalence for $\mathcal{I}$: $(X, Y)$ satisfies $R_n(X, Y) = 0$ if and only if
$\mathcal{I}(X, Y)$ lies on $J_Q(X, Z)$. -/
theorem quarticR_eq_zero_iff_jacobiEquation {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) (X Y : K) :
    quarticR n X Y = 0 ↔ JacobiEquation n X (isoRToJacobiZ n X Y) := by
  have h16 : (16 : K) ≠ 0 := by
    have h := pow_ne_zero 4 h2; norm_num at h; exact h
  have hpref : 16 * n ^ 4 * (n ^ 2 + 1) ^ 2 / (n ^ 2 - 1) ^ 2 ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 4 hn0)) (pow_ne_zero 2 hn2))
      (pow_ne_zero 2 hn1)
  rw [quarticR_eq_mul_sub_jacobiRHS h2 hn0 hn1 hn2, mul_eq_zero, or_iff_right hpref,
    sub_eq_zero, eq_comm, jacobiEquation_iff]

/-- Left-inverse identity $\mathcal{I}^{-1}(\mathcal{I}(p)) = p$ on $K \times K$. -/
theorem isoJacobiToR_isoRToJacobi {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) (p : K × K) :
    isoJacobiToR n (isoRToJacobi n p) = p := by
  have h32 : (32 : K) ≠ 0 := thirty_two_ne_zero h2
  have hcube : (n ^ 3 - n) ^ 2 ≠ 0 := cube_sub_sq_ne_zero hn0 hn1
  have hden1 : 32 * (n ^ 3 - n) ^ 2 ≠ 0 := mul_ne_zero h32 hcube
  have hden2 : n * (n ^ 2 + 1) ≠ 0 := mul_ne_zero hn0 hn2
  ext
  · rfl
  · simp only [isoJacobiToR_snd, isoRToJacobi_fst, isoRToJacobi_snd, isoJacobiToRY_def,
      isoRToJacobiZ_def]
    field_simp
    ring1

/-- Right-inverse identity $\mathcal{I}(\mathcal{I}^{-1}(p)) = p$ on $K \times K$. -/
theorem isoRToJacobi_isoJacobiToR {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) (p : K × K) :
    isoRToJacobi n (isoJacobiToR n p) = p := by
  have h32 : (32 : K) ≠ 0 := thirty_two_ne_zero h2
  have hcube : (n ^ 3 - n) ^ 2 ≠ 0 := cube_sub_sq_ne_zero hn0 hn1
  have hden1 : 32 * (n ^ 3 - n) ^ 2 ≠ 0 := mul_ne_zero h32 hcube
  have hden2 : n * (n ^ 2 + 1) ≠ 0 := mul_ne_zero hn0 hn2
  ext
  · rfl
  · simp only [isoRToJacobi_snd, isoJacobiToR_fst, isoJacobiToR_snd, isoRToJacobiZ_def,
      isoJacobiToRY_def]
    field_simp
    ring1

/-- Equation equivalence for $\mathcal{I}^{-1}$: $(X, Z)$ lies on $J_Q(X, Z)$ if and only if
$\mathcal{I}^{-1}(X, Z)$ satisfies $R_n(X, Y) = 0$. -/
theorem jacobiEquation_iff_quarticR_eq_zero {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) (X Z : K) :
    JacobiEquation n X Z ↔ quarticR n X (isoJacobiToRY n X Z) = 0 := by
  rw [quarticR_eq_zero_iff_jacobiEquation h2 hn0 hn1 hn2]
  have hrt := congrArg Prod.snd (isoRToJacobi_isoJacobiToR h2 hn0 hn1 hn2 (X, Z))
  simp only [isoRToJacobi_snd, isoJacobiToR_fst, isoJacobiToR_snd] at hrt
  rw [hrt]

/-- Positivity of $e = n^4 + 14n^2 + 1$ over $\mathbb{Q}$. -/
theorem jacobiE_pos (n : ℚ) : 0 < jacobiE n := by
  rw [jacobiE_def]
  positivity

private lemma rat_hypotheses_of_one_lt {n : ℚ} (hn : 1 < n) :
    (2 : ℚ) ≠ 0 ∧ n ≠ 0 ∧ n ^ 2 - 1 ≠ 0 ∧ n ^ 2 + 1 ≠ 0 := by
  refine ⟨by norm_num, by linarith, ?_, by positivity⟩
  nlinarith

/-- Explicit affine equivalence $\mathcal{I} : R_n(X, Y) \simeq J_Q(X, Z)$ over $\mathbb{Q}$ for
any rational parameter $n > 1$. -/
def equivRJacobi (n : ℚ) (hn : 1 < n) :
    {p : ℚ × ℚ // quarticR n p.1 p.2 = 0} ≃ {p : ℚ × ℚ // JacobiEquation n p.1 p.2} where
  toFun p :=
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let hn0 : n ≠ 0 := by linarith
    let hn1 : n ^ 2 - 1 ≠ 0 := by nlinarith
    let hn2 : n ^ 2 + 1 ≠ 0 := by positivity
    ⟨isoRToJacobi n p.1,
      (quarticR_eq_zero_iff_jacobiEquation h2 hn0 hn1 hn2 p.1.1 p.1.2).mp p.2⟩
  invFun q :=
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let hn0 : n ≠ 0 := by linarith
    let hn1 : n ^ 2 - 1 ≠ 0 := by nlinarith
    let hn2 : n ^ 2 + 1 ≠ 0 := by positivity
    ⟨isoJacobiToR n q.1,
      (jacobiEquation_iff_quarticR_eq_zero h2 hn0 hn1 hn2 q.1.1 q.1.2).mp q.2⟩
  left_inv p := by
    obtain ⟨h2, hn0, hn1, hn2⟩ := rat_hypotheses_of_one_lt hn
    exact Subtype.ext (isoJacobiToR_isoRToJacobi h2 hn0 hn1 hn2 p.1)
  right_inv q := by
    obtain ⟨h2, hn0, hn1, hn2⟩ := rat_hypotheses_of_one_lt hn
    exact Subtype.ext (isoRToJacobi_isoJacobiToR h2 hn0 hn1 hn2 q.1)

end IsoRJacobi

/-! ### Parabolic equation remark and Erratum 1 -/

section ParabolicRemark

/-- Strict positivity of $X^2 - 8nX + e$ over $\mathbb{Q}$ when $n > 1$. -/
theorem jacobiPlus_pos_of_one_lt {n : ℚ} (hn : 1 < n) (X : ℚ) :
    0 < X ^ 2 - 8 * n * X + jacobiE n := by
  have hsq : X ^ 2 - 8 * n * X + jacobiE n = (X - 4 * n) ^ 2 + (n ^ 2 - 1) ^ 2 := by
    rw [jacobiE_def]; ring1
  rw [hsq]
  have hn1 : 0 < n ^ 2 - 1 := by nlinarith
  have hn1_sq : 0 < (n ^ 2 - 1) ^ 2 := sq_pos_of_pos hn1
  linarith [sq_nonneg (X - 4 * n)]

/-- On `JacobiEquation n X Z` over $\mathbb{Q}$ with $n > 1$, $Z > 0$ selects the positive
branch $Z = X^2 - 8nX + e$. -/
theorem eq_jacobiPlus_of_jacobiEquation_of_pos {n X Z : ℚ} (hn : 1 < n)
    (hJ : JacobiEquation n X Z) (hZ : 0 < Z) :
    Z = X ^ 2 - 8 * n * X + jacobiE n := by
  rcases (jacobiEquation_iff_eq_or_eq_neg n X Z).mp hJ with hplus | hminus
  · exact hplus
  · have hpos := jacobiPlus_pos_of_one_lt hn X
    linarith

/-- Repaired parabolic equation remark: for $n > 1$, any solution $(X, Y)$ of $R_n(X, Y) = 0$
lying on the positive branch $\mathrm{isoRToJacobiZ}\ n\ X\ Y > 0$ of $J_Q$ satisfies both the
repaired expanded parabolic equation (with factor $(n^2 + 1)$ in the linear $X$-coefficient) and
$Y = \frac{n}{(n + 1)^2}(X + (n - 1)^2)^2$. -/
theorem parabolic_equation_repaired {n X Y : ℚ} (hn : 1 < n) (hR : quarticR n X Y = 0)
    (hZ : 0 < isoRToJacobiZ n X Y) :
    Y =
      (n * (n ^ 2 + 1) / (n ^ 2 - 1) ^ 2 - 2 * n ^ 4 / (n ^ 6 - 2 * n ^ 4 + n ^ 2)) * X ^ 2 +
        (2 * (n ^ 7 + 6 * n ^ 5 + n ^ 3) / (n ^ 6 - 2 * n ^ 4 + n ^ 2) -
          8 * n ^ 2 * (n ^ 2 + 1) / (n ^ 2 - 1) ^ 2) * X +
        (n ^ 4 + 14 * n ^ 2 + 1) * (n ^ 2 + 1) * n / (n ^ 2 - 1) ^ 2 -
        (6 * n ^ 8 + 20 * n ^ 6 + 6 * n ^ 4) / (n ^ 6 - 2 * n ^ 4 + n ^ 2) ∧
      Y = n / (n + 1) ^ 2 * (X + (n - 1) ^ 2) ^ 2 := by
  obtain ⟨h2, hn0, hn1, hn2⟩ := rat_hypotheses_of_one_lt hn
  have hJ : JacobiEquation n X (isoRToJacobiZ n X Y) :=
    (quarticR_eq_zero_iff_jacobiEquation h2 hn0 hn1 hn2 X Y).mp hR
  have hZ_eq : isoRToJacobiZ n X Y = X ^ 2 - 8 * n * X + jacobiE n :=
    eq_jacobiPlus_of_jacobiEquation_of_pos hn hJ hZ
  have hY_eq : Y = isoJacobiToRY n X (X ^ 2 - 8 * n * X + jacobiE n) := by
    have hrt := congrArg Prod.snd (isoJacobiToR_isoRToJacobi h2 hn0 hn1 hn2 (X, Y))
    simp only [isoJacobiToR_snd, isoRToJacobi_fst, isoRToJacobi_snd, hZ_eq] at hrt
    exact hrt.symm
  have h32 : (32 : ℚ) ≠ 0 := thirty_two_ne_zero h2
  have hn_add : n + 1 ≠ 0 := by linarith
  have hfac1 : n ^ 6 - 2 * n ^ 4 + n ^ 2 = n ^ 2 * (n ^ 2 - 1) ^ 2 := by ring1
  have hfac2 : (n ^ 3 - n) ^ 2 = n ^ 2 * (n ^ 2 - 1) ^ 2 := by ring1
  rw [hY_eq, isoJacobiToRY_def, jacobiE_def]
  rw [hfac1, hfac2]
  refine ⟨?_, ?_⟩
  · field_simp
    ring1
  · field_simp
    ring1

/-- Counterexample refuting the literal parabolic formula in the source remark (which omits
$(n^2 + 1)$ in the second term of the $X$-coefficient): for $n = 15$, $(X, Y) = (188, 8640)$
satisfies $R_{15}(188, 8640) = 0$, whereas the literal formula evaluates to
$15926895 / 1568 \neq 8640$. -/
theorem erratum_parabolic_remark_missing_factor :
    let n : ℚ := 15
    let X : ℚ := 188
    let Y : ℚ := 8640
    quarticR n X Y = 0 ∧
      (n * (n ^ 2 + 1) / (n ^ 2 - 1) ^ 2 - 2 * n ^ 4 / (n ^ 6 - 2 * n ^ 4 + n ^ 2)) * X ^ 2 +
        (2 * (n ^ 7 + 6 * n ^ 5 + n ^ 3) / (n ^ 6 - 2 * n ^ 4 + n ^ 2) -
          8 * n ^ 2 / (n ^ 2 - 1) ^ 2) * X +
        (n ^ 4 + 14 * n ^ 2 + 1) * (n ^ 2 + 1) * n / (n ^ 2 - 1) ^ 2 -
        (6 * n ^ 8 + 20 * n ^ 6 + 6 * n ^ 4) / (n ^ 6 - 2 * n ^ 4 + n ^ 2) =
        15926895 / 1568 ∧
      (15926895 / 1568 : ℚ) ≠ Y := by
  norm_num [quarticR_def]

end ParabolicRemark

/-! ### Singularity of the Jacobi quartic `J_Q(X, Z)` -/

section Singularity

variable {R : Type*} [CommRing R]

/-- The univariate quartic polynomial $X^4 + b X^3 + c X^2 + d X + e^2 \in R[X]$ defining
$J_Q(X, Z)$. -/
@[expose]
noncomputable def jacobiQuarticPoly (n : R) : Polynomial R :=
  Polynomial.quarticPoly 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2)

/-- Definitional unfolding of `jacobiQuarticPoly`. -/
theorem jacobiQuarticPoly_def (n : R) :
    jacobiQuarticPoly n =
      Polynomial.quarticPoly 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2) := rfl

/-- Factorization of `jacobiQuarticPoly n` as the square of the monic quadratic
$X^2 - 8nX + e$. -/
theorem jacobiQuarticPoly_eq_sq (n : R) :
    jacobiQuarticPoly n =
      (Polynomial.X ^ 2 + Polynomial.C (-8 * n) * Polynomial.X + Polynomial.C (jacobiE n)) ^ 2 := by
  rw [jacobiQuarticPoly_def, Polynomial.sq_monic_quadratic_eq_quarticPoly,
    Polynomial.quarticPoly_eq_iff, jacobiB_def, jacobiC_def, jacobiD_def, jacobiE_def]
  refine ⟨rfl, by ring1, by ring1, by ring1, by ring1⟩

/-- Singularity of $J_Q(X, Z)$: the quartic discriminant of
$X^4 + b X^3 + c X^2 + d X + e^2$ vanishes identically over every commutative ring $R$. -/
theorem jacobi_quarticDisc_eq_zero (n : R) :
    Polynomial.quarticDisc 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n ^ 2) = 0 := by
  rw [← Polynomial.quarticPolyDisc_quarticPoly, ← jacobiQuarticPoly_def,
    jacobiQuarticPoly_eq_sq, Polynomial.quarticPolyDisc_sq_monic_quadratic]

end Singularity

/-! ### Special points on `R_n` and `J_Q`, worked examples, and Erratum 2 -/

section SpecialPoints

private lemma add_one_ne_zero_of_sq_sub_one_ne_zero {K : Type*} [Field K] {n : K}
    (hn1 : n ^ 2 - 1 ≠ 0) : n + 1 ≠ 0 :=
  fun h ↦ hn1 (by linear_combination (n - 1) * h)

private lemma special_point_of_num_eq {K : Type*} [Field K] {n X Y Z : K}
    (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0) (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0)
    (hnum : 32 * (n ^ 2 - 1) ^ 2 * Y +
      (64 * n ^ 2 * X ^ 2 - (64 * n ^ 5 + 384 * n ^ 3 + 64 * n) * X +
        (192 * n ^ 6 + 640 * n ^ 4 + 192 * n ^ 2)) =
      32 * n * (n ^ 2 + 1) * Z)
    (hJ_sq : Z ^ 2 = (X ^ 2 - 8 * n * X + (n ^ 4 + 14 * n ^ 2 + 1)) ^ 2) :
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  have h32 : (32 : K) ≠ 0 := thirty_two_ne_zero h2
  have hcube : (n ^ 3 - n) ^ 2 ≠ 0 := cube_sub_sq_ne_zero hn0 hn1
  have hden1 : 32 * (n ^ 3 - n) ^ 2 ≠ 0 := mul_ne_zero h32 hcube
  have hden2 : n * (n ^ 2 + 1) ≠ 0 := mul_ne_zero hn0 hn2
  have hZ : isoRToJacobiZ n X Y = Z := by
    rw [isoRToJacobiZ_def]
    field_simp
    linear_combination hnum
  have hJ : JacobiEquation n X Z := by
    rw [jacobiEquation_iff, jacobiRHS_eq_sq, jacobiE_def]
    exact hJ_sq
  exact ⟨(quarticR_eq_zero_iff_jacobiEquation h2 hn0 hn1 hn2 X Y).mpr (hZ.symm ▸ hJ), hJ, hZ⟩

/-- First parametric special point on $R_n(X, Y)$ and $J_Q(X, Z)$ at $X = 4n$. -/
theorem special_point_1 {K : Type*} [Field K] {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) :
    let X : K := 4 * n
    let Y : K :=
      (2 * n ^ 5 - 2 * n ^ 3 + (n ^ 2 + 1) * (n ^ 2 - 1) * n ^ 2) / ((n ^ 2 - 1) * n)
    let Z : K := (n ^ 2 - 1) ^ 2
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  intro X Y Z
  have hdenY : (n ^ 2 - 1) * n ≠ 0 := mul_ne_zero hn1 hn0
  refine special_point_of_num_eq h2 hn0 hn1 hn2 ?_ (by dsimp only [X, Z]; ring1)
  dsimp only [X, Y, Z]; field_simp; ring1

/-- Second parametric special point on $R_n(X, Y)$ and $J_Q(X, Z)$ at $X = (n + 1)^2$,
$Y = 0$. -/
theorem special_point_2 {K : Type*} [Field K] {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) :
    let X : K := (n + 1) ^ 2
    let Y : K := 0
    let Z : K := -2 * (n ^ 2 + 1) * (n - 1) ^ 2
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  intro X Y Z
  refine special_point_of_num_eq h2 hn0 hn1 hn2 ?_ (by dsimp only [X, Z]; ring1)
  dsimp only [X, Y, Z]; ring1

/-- Third parametric special point on $R_n(X, Y)$ and $J_Q(X, Z)$ at
$X = n^4 + 14n^2 + 1$. -/
theorem special_point_3 {K : Type*} [Field K] {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) :
    let X : K := n ^ 4 + 14 * n ^ 2 + 1
    let Y : K := n * (n ^ 4 + 15 * n ^ 2 - 2 * n + 2) ^ 2 / (n + 1) ^ 2
    let Z : K := (n ^ 4 + 14 * n ^ 2 - 8 * n + 2) * (n ^ 4 + 14 * n ^ 2 + 1)
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  intro X Y Z
  have hn_add : n + 1 ≠ 0 := add_one_ne_zero_of_sq_sub_one_ne_zero hn1
  refine special_point_of_num_eq h2 hn0 hn1 hn2 ?_ (by dsimp only [X, Z]; ring1)
  dsimp only [X, Y, Z]; field_simp; ring1

/-- Repaired fourth parametric special point on $R_n(X, Y)$ and $J_Q(X, Z)$ at
$X = -(n^4 + 14n^2 + 1)$, with repaired ordinate
$Y = \frac{n^3(n^3 + 13n + 2)^2}{(n + 1)^2}$. -/
theorem special_point_4_repaired {K : Type*} [Field K] {n : K} (h2 : (2 : K) ≠ 0) (hn0 : n ≠ 0)
    (hn1 : n ^ 2 - 1 ≠ 0) (hn2 : n ^ 2 + 1 ≠ 0) :
    let X : K := -(n ^ 4 + 14 * n ^ 2 + 1)
    let Y : K := n ^ 3 * (n ^ 3 + 13 * n + 2) ^ 2 / (n + 1) ^ 2
    let Z : K := (n ^ 4 + 14 * n ^ 2 + 8 * n + 2) * (n ^ 4 + 14 * n ^ 2 + 1)
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  intro X Y Z
  have hn_add : n + 1 ≠ 0 := add_one_ne_zero_of_sq_sub_one_ne_zero hn1
  refine special_point_of_num_eq h2 hn0 hn1 hn2 ?_ (by dsimp only [X, Z]; ring1)
  dsimp only [X, Y, Z]; field_simp; ring1

/-- Counterexample refuting the literal $Y$-coordinate listed for the fourth special point
at $n = 15$: at $X = -(15^4 + 14 \cdot 15^2 + 1)$, the literal ordinate
$Y_{\mathrm{paper}} = \frac{15(15^4 + 15 \cdot 15^2 - 2 \cdot 15 + 2)^2}{16^2}$ does not
satisfy $R_{15}(X, Y_{\mathrm{paper}}) = 0$. -/
theorem erratum_special_point_4_Y_mismatch :
    let n : ℚ := 15
    let X : ℚ := -(n ^ 4 + 14 * n ^ 2 + 1)
    let Y_paper : ℚ := n * (n ^ 4 + 15 * n ^ 2 - 2 * n + 2) ^ 2 / (n + 1) ^ 2
    quarticR n X Y_paper ≠ 0 := by
  norm_num [quarticR_def]

/-- Worked numerical example for $n = 15$: $(X, Y) = (188, 8640)$ on $R_{15}$ and
$(X, Z) = (188, 66560)$ on $J_Q$. -/
theorem example_n_15 :
    let n : ℚ := 15
    let X : ℚ := n ^ 2 - 2 * n - 7
    let Y : ℚ := 4 * n * (n - 3) ^ 2
    let Z : ℚ := 2 * (n ^ 2 - 8 * n + 25) * (n + 1) ^ 2
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  norm_num [quarticR_def, jacobiEquation_iff, jacobiB_def, jacobiC_def, jacobiD_def,
    jacobiE_def, isoRToJacobiZ_def]

/-- Worked numerical example for $n = 21$: $(X, Y) = (304, 21504)$ on $R_{21}$ and
$(X, Z) = (304, 242000)$ on $J_Q$. -/
theorem example_n_21 :
    let n : ℚ := 21
    let X : ℚ := n ^ 2 - 6 * n - 11
    let Y : ℚ := 4 * n * (n - 5) ^ 2
    let Z : ℚ := 2 * (n ^ 2 - 12 * n + 61) * (n + 1) ^ 2
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  norm_num [quarticR_def, jacobiEquation_iff, jacobiB_def, jacobiC_def, jacobiD_def,
    jacobiE_def, isoRToJacobiZ_def]

/-- Worked numerical example for $n = 35$: $(X, Y) = (572, 80640)$ on $R_{35}$ and
$(X, Z) = (572, 1684800)$ on $J_Q$. -/
theorem example_n_35 :
    let n : ℚ := 35
    let X : ℚ := n ^ 2 - 18 * n - 23
    let Y : ℚ := 4 * n * (n - 11) ^ 2
    let Z : ℚ := 2 * (n ^ 2 - 24 * n + 265) * (n + 1) ^ 2
    quarticR n X Y = 0 ∧ JacobiEquation n X Z ∧ isoRToJacobiZ n X Y = Z := by
  norm_num [quarticR_def, jacobiEquation_iff, jacobiB_def, jacobiC_def, jacobiD_def,
    jacobiE_def, isoRToJacobiZ_def]

end SpecialPoints

/-! ### Singular Weierstrass curve `E_w(x, y)` and birational equivalence `\mathcal{J}` -/

section WeierstrassModelJ

variable {K : Type*} [Field K]

/-- Washington's cubic Weierstrass curve $E_w(x, y)$ associated to $J_Q(X, Z)$ with rational
basepoint $(0, e)$. -/
@[expose]
def weierstrassModel (n : K) : WeierstrassCurve K :=
  WeierstrassCurve.quarticWeierstrass 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n)

/-- Definitional unfolding of `weierstrassModel`. -/
theorem weierstrassModel_def (n : K) :
    weierstrassModel n =
      WeierstrassCurve.quarticWeierstrass 1 (jacobiB n) (jacobiC n) (jacobiD n) (jacobiE n) :=
  rfl

/-- The $a_1$-coefficient of `weierstrassModel n`. -/
@[simp, grind =] theorem weierstrassModel_a₁ (n : K) :
    (weierstrassModel n).a₁ = jacobiD n / jacobiE n := rfl

/-- When $e = n^4 + 14n^2 + 1 \neq 0$, `(weierstrassModel n).a₁ = -16n`. -/
theorem weierstrassModel_a₁_of_ne_zero {n : K} (he : jacobiE n ≠ 0) :
    (weierstrassModel n).a₁ = -16 * n := by
  rw [weierstrassModel_a₁, jacobiD_eq, mul_div_cancel_right₀ _ he]

/-- When $2 \neq 0$ and $e = n^4 + 14n^2 + 1 \neq 0$, `(weierstrassModel n).a₂ = 2e`. -/
theorem weierstrassModel_a₂_eq_two_mul_e {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    (weierstrassModel n).a₂ = 2 * jacobiE n := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  rw [weierstrassModel_def, WeierstrassCurve.quarticWeierstrass_a₂, jacobiD_eq]
  field_simp
  rw [jacobiC_def, jacobiE_def]
  ring1

/-- The $a_3$-coefficient of `weierstrassModel n`. -/
@[simp, grind =] theorem weierstrassModel_a₃ (n : K) :
    (weierstrassModel n).a₃ = 2 * jacobiE n * jacobiB n := rfl

/-- The $a_4$-coefficient of `weierstrassModel n`. -/
@[simp, grind =] theorem weierstrassModel_a₄ (n : K) :
    (weierstrassModel n).a₄ = -4 * jacobiE n ^ 2 := by
  rw [weierstrassModel_def, WeierstrassCurve.quarticWeierstrass_a₄, mul_one]

/-- When $2 \neq 0$ and $e \neq 0$, `(weierstrassModel n).a₆ = -8 e^3`. -/
theorem weierstrassModel_a₆_eq_neg_eight_mul_e_cube {n : K} (h2 : (2 : K) ≠ 0)
    (he : jacobiE n ≠ 0) :
    (weierstrassModel n).a₆ = -8 * jacobiE n ^ 3 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  rw [weierstrassModel_def, WeierstrassCurve.quarticWeierstrass_a₆, jacobiD_eq]
  field_simp
  rw [jacobiC_def, jacobiE_def]
  ring1

/-- Singularity of $E_w(x, y)$: the Weierstrass discriminant of `weierstrassModel n`
vanishes whenever $2 \neq 0$ and $e \neq 0$. -/
theorem weierstrassModel_Δ {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    (weierstrassModel n).Δ = 0 := by
  rw [weierstrassModel_def, WeierstrassCurve.Δ_quarticWeierstrass h2 he,
    jacobi_quarticDisc_eq_zero, mul_zero]

/-- Washington's forward rational map $\mathcal{J} : J_Q(X, Z) \to E_w(x, y)$. -/
@[expose]
def mapJacobiToWeierstrass (n : K) (p : K × K) : K × K :=
  WeierstrassCurve.quarticToWeierstrass (jacobiC n) (jacobiD n) (jacobiE n) p

/-- Definitional unfolding of `mapJacobiToWeierstrass`. -/
theorem mapJacobiToWeierstrass_def (n : K) (p : K × K) :
    mapJacobiToWeierstrass n p =
      WeierstrassCurve.quarticToWeierstrass (jacobiC n) (jacobiD n) (jacobiE n) p := rfl

/-- Washington's inverse rational map $\mathcal{J}^{-1} : E_w(x, y) \to J_Q(X, Z)$. -/
@[expose]
def mapWeierstrassToJacobi (n : K) (p : K × K) : K × K :=
  WeierstrassCurve.weierstrassToQuartic (jacobiC n) (jacobiD n) (jacobiE n) p

/-- Definitional unfolding of `mapWeierstrassToJacobi`. -/
theorem mapWeierstrassToJacobi_def (n : K) (p : K × K) :
    mapWeierstrassToJacobi n p =
      WeierstrassCurve.weierstrassToQuartic (jacobiC n) (jacobiD n) (jacobiE n) p := rfl

/-- Birational bijection $\mathcal{J}$ between the regular locus of $J_Q(X, Z)$ and the regular
locus of $E_w(x, y)$ whenever $2 \neq 0$ and $e \neq 0$. -/
theorem bijOnJacobiRegToWeierstrassReg {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    Set.BijOn (mapJacobiToWeierstrass n)
      {p : K × K | JacobiEquation n p.1 p.2 ∧ p.1 ≠ 0 ∧
        WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n)
          p.1 p.2 ≠ 0}
      {p : K × K | (weierstrassModel n).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
        p.1 ≠ -(weierstrassModel n).a₂} :=
  WeierstrassCurve.bijOn_quarticToWeierstrass h2 he

/-- Every point $(X, -(X^2 - 8nX + e))$ with $X \neq 0$ on the negative branch of $J_Q(X, Z)$
maps under $\mathcal{J}$ to the singular node $(-2e, 0)$ of $E_w(x, y)$. -/
theorem mapJacobiToWeierstrass_minus_branch {n X : K} (hX : X ≠ 0) :
    mapJacobiToWeierstrass n (X, -(X ^ 2 - 8 * n * X + jacobiE n)) =
      (-2 * jacobiE n, 0) := by
  ext
  · simp only [mapJacobiToWeierstrass_def, WeierstrassCurve.quarticToWeierstrass_fst,
      WeierstrassCurve.quarticToWeierstrassX_def, jacobiD_def, jacobiE_def]
    field_simp
    ring1
  · simp only [mapJacobiToWeierstrass_def, WeierstrassCurve.quarticToWeierstrass_snd,
      WeierstrassCurve.quarticToWeierstrassY_def, jacobiC_def, jacobiD_def, jacobiE_def]
    by_cases h2 : (2 : K) = 0
    · have h4 : (4 : K) = 0 := by linear_combination 2 * h2
      have hsub :
          (4 * (n ^ 4 + 14 * n ^ 2 + 1) ^ 2 *
              (-(X ^ 2 - 8 * n * X + (n ^ 4 + 14 * n ^ 2 + 1)) + (n ^ 4 + 14 * n ^ 2 + 1)) +
            2 * (n ^ 4 + 14 * n ^ 2 + 1) *
              (-(16 * n ^ 5 + 224 * n ^ 3 + 16 * n) * X +
                (2 * n ^ 4 + 92 * n ^ 2 + 2) * X ^ 2) -
            (-(16 * n ^ 5 + 224 * n ^ 3 + 16 * n)) ^ 2 * X ^ 2 /
              (2 * (n ^ 4 + 14 * n ^ 2 + 1))) = 0 := by
        rw [h4, h2]
        simp only [zero_mul, div_zero, add_zero, sub_zero]
      rw [hsub, zero_div]
    · by_cases he : n ^ 4 + 14 * n ^ 2 + 1 = 0
      · simp [he]
      · field_simp
        ring1

/-- Counterexample showing $\mathcal{J}$ is not injective on $J_Q(X, Z) \setminus \{X = 0\}$ when
$2 \neq 0$: the two distinct negative-branch points at $X = 1$ and $X = 2$ satisfy
$J_Q(X, Z)$ and $X \neq 0$ yet map to the same singular node $(-2e, 0) \in E_w$. -/
theorem erratum_jacobi_minus_branch_not_injective [NeZero (2 : K)] (n : K) :
    let p₁ : K × K := (1, -(1 ^ 2 - 8 * n * 1 + jacobiE n))
    let p₂ : K × K := (2, -(2 ^ 2 - 8 * n * 2 + jacobiE n))
    p₁ ≠ p₂ ∧ JacobiEquation n p₁.1 p₁.2 ∧ p₁.1 ≠ 0 ∧
      JacobiEquation n p₂.1 p₂.2 ∧ p₂.1 ≠ 0 ∧
      mapJacobiToWeierstrass n p₁ = (-2 * jacobiE n, 0) ∧
      mapJacobiToWeierstrass n p₂ = (-2 * jacobiE n, 0) := by
  intro p₁ p₂
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hne : p₁ ≠ p₂ := fun h => by
    have h12 : (1 : K) = 2 := congrArg Prod.fst h
    exact one_ne_zero (by linear_combination -h12)
  refine ⟨hne, ?_, one_ne_zero, ?_, h2,
    mapJacobiToWeierstrass_minus_branch one_ne_zero,
    mapJacobiToWeierstrass_minus_branch h2⟩ <;>
    exact (jacobiEquation_iff_eq_or_eq_neg n _ _).mpr (Or.inr rfl)

/-- Nonvanishing of the $Y$-coordinate of $\mathcal{J}(X, Z)$ on the positive branch
$Z > 0$, $X \neq 0$ over $\mathbb{Q}$ for $n > 1$. -/
theorem quarticToWeierstrassY_ne_zero_of_jacobiPlus {n X Z : ℚ} (hn : 1 < n)
    (hJ : JacobiEquation n X Z) (hX : X ≠ 0) (hZ : 0 < Z) :
    WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n) X Z ≠ 0 := by
  have hZ_eq := eq_jacobiPlus_of_jacobiEquation_of_pos hn hJ hZ
  have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
  have hval :
      WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n) X Z =
        8 * jacobiE n ^ 2 * Z / X ^ 3 := by
    rw [hZ_eq, WeierstrassCurve.quarticToWeierstrassY_def, jacobiC_def, jacobiD_def, jacobiE_def]
    field_simp
    ring1
  rw [hval]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 he)) hZ.ne')
    (pow_ne_zero 3 hX)

/-- Every point $(x, y)$ on `weierstrassModel n` over $\mathbb{Q}$ with $y \neq 0$ avoids
the singular abscissa $x = -a_2$. -/
theorem x_ne_neg_a₂_of_weierstrassModel_equation {n x y : ℚ}
    (heq : (weierstrassModel n).toAffine.Equation x y) (hy : y ≠ 0) :
    x ≠ -(weierstrassModel n).a₂ := by
  intro hx
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
  have ha₂ : (weierstrassModel n).a₂ = 2 * jacobiE n := weierstrassModel_a₂_eq_two_mul_e h2 he
  rw [ha₂] at hx
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [weierstrassModel_a₁, weierstrassModel_a₂_eq_two_mul_e h2 he, weierstrassModel_a₃,
    weierstrassModel_a₄, weierstrassModel_a₆_eq_neg_eight_mul_e_cube h2 he, jacobiB_def,
    jacobiD_eq, hx] at heq
  have hy2 : y ^ 2 = 0 := by
    field_simp at heq
    linear_combination heq
  exact hy (sq_eq_zero_iff.mp hy2)

/-- For $n > 1$ over $\mathbb{Q}$, $\mathcal{J}^{-1}$ sends any point $(x, y)$ on
`weierstrassModel n` with $y \neq 0$ into the positive branch $Z > 0$ of $J_Q$. -/
theorem mapWeierstrassToJacobi_snd_pos {n x y : ℚ} (hn : 1 < n)
    (heq : (weierstrassModel n).toAffine.Equation x y) (hy : y ≠ 0) :
    0 < (mapWeierstrassToJacobi n (x, y)).2 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
  have hx : x ≠ -(weierstrassModel n).a₂ := x_ne_neg_a₂_of_weierstrassModel_equation heq hy
  have hbij_inv :
      Set.BijOn (mapWeierstrassToJacobi n)
        {p : ℚ × ℚ | (weierstrassModel n).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
          p.1 ≠ -(weierstrassModel n).a₂}
        {p : ℚ × ℚ | JacobiEquation n p.1 p.2 ∧ p.1 ≠ 0 ∧
          WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n)
            p.1 p.2 ≠ 0} :=
    WeierstrassCurve.bijOn_weierstrassToQuartic h2 he
  obtain ⟨hJ, hu, hY⟩ := hbij_inv.mapsTo (x := (x, y)) ⟨heq, hy, hx⟩
  by_contra hle
  push Not at hle
  rcases (jacobiEquation_iff_eq_or_eq_neg n _ _).mp hJ with hplus | hminus
  · have hpos := jacobiPlus_pos_of_one_lt hn (mapWeierstrassToJacobi n (x, y)).1
    linarith
  · have hmin := mapJacobiToWeierstrass_minus_branch (n := n) hu
    have hp : ((mapWeierstrassToJacobi n (x, y)).1,
        -((mapWeierstrassToJacobi n (x, y)).1 ^ 2 -
          8 * n * (mapWeierstrassToJacobi n (x, y)).1 + jacobiE n)) =
        mapWeierstrassToJacobi n (x, y) := by
      ext
      · rfl
      · exact hminus.symm
    rw [hp] at hmin
    have hsnd := congrArg Prod.snd hmin
    simp only [mapJacobiToWeierstrass_def, WeierstrassCurve.quarticToWeierstrass_snd] at hsnd
    exact hY hsnd

/-- Birational equivalence $\mathcal{J}$ over $\mathbb{Q}$ for $n > 1$ between the positive
branch of $J_Q(X, Z)$ away from $X = 0$ and the affine locus of $E_w(x, y)$ away from $y = 0$. -/
def equivJacobiPlusWeierstrassReg (n : ℚ) (hn : 1 < n) :
    {p : ℚ × ℚ // JacobiEquation n p.1 p.2 ∧ p.1 ≠ 0 ∧ 0 < p.2} ≃
      {p : ℚ × ℚ // (weierstrassModel n).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0} where
  toFun p :=
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
    let hY := quarticToWeierstrassY_ne_zero_of_jacobiPlus hn p.2.1 p.2.2.1 p.2.2.2
    let hmem := (bijOnJacobiRegToWeierstrassReg h2 he).mapsTo (x := p.1) ⟨p.2.1, p.2.2.1, hY⟩
    ⟨mapJacobiToWeierstrass n p.1, hmem.1, hmem.2.1⟩
  invFun q :=
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
    let hx := x_ne_neg_a₂_of_weierstrassModel_equation q.2.1 q.2.2
    let hbij_inv :
        Set.BijOn (mapWeierstrassToJacobi n)
          {p : ℚ × ℚ | (weierstrassModel n).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
            p.1 ≠ -(weierstrassModel n).a₂}
          {p : ℚ × ℚ | JacobiEquation n p.1 p.2 ∧ p.1 ≠ 0 ∧
            WeierstrassCurve.quarticToWeierstrassY (jacobiC n) (jacobiD n) (jacobiE n)
              p.1 p.2 ≠ 0} :=
      WeierstrassCurve.bijOn_weierstrassToQuartic h2 he
    let hmem := hbij_inv.mapsTo (x := q.1) ⟨q.2.1, q.2.2, hx⟩
    let hpos := mapWeierstrassToJacobi_snd_pos hn q.2.1 q.2.2
    ⟨mapWeierstrassToJacobi n q.1, hmem.1, hmem.2.1, hpos⟩
  left_inv p := by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
    have hY := quarticToWeierstrassY_ne_zero_of_jacobiPlus hn p.2.1 p.2.2.1 p.2.2.2
    exact Subtype.ext
      (WeierstrassCurve.weierstrassToQuartic_quarticToWeierstrass h2 he p.2.2.1 hY)
  right_inv q := by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have he : jacobiE n ≠ 0 := (jacobiE_pos n).ne'
    have hx := x_ne_neg_a₂_of_weierstrassModel_equation q.2.1 q.2.2
    exact Subtype.ext
      (WeierstrassCurve.quarticToWeierstrass_weierstrassToQuartic h2 he q.2.2 hx)

end WeierstrassModelJ

/-! ### Short Weierstrass curve `E_{k ≠ 2, 3}(X', Y)` and isomorphism `\mathcal{K}` -/

section ShortWeierstrassK

variable {K : Type*} [Field K]

/-- Intermediate shift parameter $A = a_2 + a_1^2 / 4$ for `weierstrassModel n`. -/
@[expose]
def shortWeierstrassShiftA (n : K) : K :=
  (weierstrassModel n).a₂ + (weierstrassModel n).a₁ ^ 2 / 4

/-- Definitional unfolding of `shortWeierstrassShiftA`. -/
theorem shortWeierstrassShiftA_def (n : K) :
    shortWeierstrassShiftA n = (weierstrassModel n).a₂ + (weierstrassModel n).a₁ ^ 2 / 4 := rfl

/-- Intermediate shift parameter $B = a_4 + a_1 a_3 / 2$ for `weierstrassModel n`. -/
@[expose]
def shortWeierstrassShiftB (n : K) : K :=
  (weierstrassModel n).a₄ + (weierstrassModel n).a₁ * (weierstrassModel n).a₃ / 2

/-- Definitional unfolding of `shortWeierstrassShiftB`. -/
theorem shortWeierstrassShiftB_def (n : K) :
    shortWeierstrassShiftB n =
      (weierstrassModel n).a₄ + (weierstrassModel n).a₁ * (weierstrassModel n).a₃ / 2 := rfl

/-- Intermediate shift parameter $C = a_6 + a_3^2 / 4$ for `weierstrassModel n`. -/
@[expose]
def shortWeierstrassShiftC (n : K) : K :=
  (weierstrassModel n).a₆ + (weierstrassModel n).a₃ ^ 2 / 4

/-- Definitional unfolding of `shortWeierstrassShiftC`. -/
theorem shortWeierstrassShiftC_def (n : K) :
    shortWeierstrassShiftC n = (weierstrassModel n).a₆ + (weierstrassModel n).a₃ ^ 2 / 4 := rfl

/-- The linear coefficient $a = B - A^2 / 3$ of the short Weierstrass model
$E_{k \neq 2, 3}(X', Y)$. -/
@[expose]
def shortWeierstrassA (n : K) : K :=
  shortWeierstrassShiftB n - shortWeierstrassShiftA n ^ 2 / 3

/-- Definitional unfolding of `shortWeierstrassA`. -/
theorem shortWeierstrassA_def (n : K) :
    shortWeierstrassA n = shortWeierstrassShiftB n - shortWeierstrassShiftA n ^ 2 / 3 := rfl

/-- The constant coefficient $b = (27 C - 9 A B + 2 A^3) / 27$ of the short Weierstrass model
$E_{k \neq 2, 3}(X', Y)$. -/
@[expose]
def shortWeierstrassB (n : K) : K :=
  (27 * shortWeierstrassShiftC n - 9 * shortWeierstrassShiftA n * shortWeierstrassShiftB n +
    2 * shortWeierstrassShiftA n ^ 3) / 27

/-- Definitional unfolding of `shortWeierstrassB`. -/
theorem shortWeierstrassB_def (n : K) :
    shortWeierstrassB n =
      (27 * shortWeierstrassShiftC n - 9 * shortWeierstrassShiftA n * shortWeierstrassShiftB n +
        2 * shortWeierstrassShiftA n ^ 3) / 27 := rfl

/-- The short Weierstrass curve $E_{k \neq 2, 3}(X', Y) : Y^2 = X'^3 + a X' + b$ constructed
via `WeierstrassCurve.shortCurve`. -/
@[expose]
def shortWeierstrassModel (n : K) : WeierstrassCurve K :=
  WeierstrassCurve.shortCurve (shortWeierstrassA n) (shortWeierstrassB n)

/-- Definitional unfolding of `shortWeierstrassModel`. -/
theorem shortWeierstrassModel_def (n : K) :
    shortWeierstrassModel n =
      WeierstrassCurve.shortCurve (shortWeierstrassA n) (shortWeierstrassB n) := rfl

/-- The $a_1$-coefficient of `shortWeierstrassModel n`. -/
@[simp, grind =] theorem shortWeierstrassModel_a₁ (n : K) :
    (shortWeierstrassModel n).a₁ = 0 := by
  rw [shortWeierstrassModel_def]; simp

/-- The $a_2$-coefficient of `shortWeierstrassModel n`. -/
@[simp, grind =] theorem shortWeierstrassModel_a₂ (n : K) :
    (shortWeierstrassModel n).a₂ = 0 := by
  rw [shortWeierstrassModel_def]; simp

/-- The $a_3$-coefficient of `shortWeierstrassModel n`. -/
@[simp, grind =] theorem shortWeierstrassModel_a₃ (n : K) :
    (shortWeierstrassModel n).a₃ = 0 := by
  rw [shortWeierstrassModel_def]; simp

/-- The $a_4$-coefficient of `shortWeierstrassModel n`. -/
@[simp, grind =] theorem shortWeierstrassModel_a₄ (n : K) :
    (shortWeierstrassModel n).a₄ = shortWeierstrassA n := by
  rw [shortWeierstrassModel_def]; simp

/-- The $a_6$-coefficient of `shortWeierstrassModel n`. -/
@[simp, grind =] theorem shortWeierstrassModel_a₆ (n : K) :
    (shortWeierstrassModel n).a₆ = shortWeierstrassB n := by
  rw [shortWeierstrassModel_def]; simp

/-- The admissible variable change carrying `weierstrassModel n` to `shortWeierstrassModel n` in
characteristic $\neq 2, 3$. -/
@[expose]
def shortWeierstrassVarChange (n : K) : WeierstrassCurve.VariableChange K where
  u := 1
  r := -shortWeierstrassShiftA n / 3
  s := -(weierstrassModel n).a₁ / 2
  t := (weierstrassModel n).a₁ * shortWeierstrassShiftA n / 6 - (weierstrassModel n).a₃ / 2

/-- Definitional unfolding of `shortWeierstrassVarChange`. -/
theorem shortWeierstrassVarChange_def (n : K) :
    shortWeierstrassVarChange n =
      ⟨1, -shortWeierstrassShiftA n / 3, -(weierstrassModel n).a₁ / 2,
        (weierstrassModel n).a₁ * shortWeierstrassShiftA n / 6 - (weierstrassModel n).a₃ / 2⟩ :=
  rfl

/-- Acting by `shortWeierstrassVarChange n` transforms `weierstrassModel n` into
`shortWeierstrassModel n` over any field of characteristic $\neq 2, 3$. -/
theorem shortWeierstrassVarChange_smul (n : K) [NeZero (2 : K)] [NeZero (3 : K)] :
    shortWeierstrassVarChange n • weierstrassModel n = shortWeierstrassModel n := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h6 : (6 : K) ≠ 0 := six_ne_zero h2 h3
  have h27 : (27 : K) ≠ 0 := twenty_seven_ne_zero h3
  ext <;>
    simp only [WeierstrassCurve.variableChange_def, shortWeierstrassVarChange,
      shortWeierstrassModel, WeierstrassCurve.shortCurve_a₁, WeierstrassCurve.shortCurve_a₂,
      WeierstrassCurve.shortCurve_a₃, WeierstrassCurve.shortCurve_a₄,
      WeierstrassCurve.shortCurve_a₆, shortWeierstrassA, shortWeierstrassB,
      shortWeierstrassShiftA, shortWeierstrassShiftB, shortWeierstrassShiftC,
      inv_one, Units.val_one, one_pow, one_mul] <;>
    field_simp <;>
    ring1

/-- The forward coordinate isomorphism $\mathcal{K} : E_w(x, y) \to E_{k \neq 2, 3}(X', Y)$. -/
@[expose]
def isoWeierstrassToShort (n : K) (p : K × K) : K × K :=
  (p.1 + shortWeierstrassShiftA n / 3,
    p.2 + ((weierstrassModel n).a₁ * p.1 + (weierstrassModel n).a₃) / 2)

/-- Definitional unfolding of `isoWeierstrassToShort`. -/
theorem isoWeierstrassToShort_def (n : K) (p : K × K) :
    isoWeierstrassToShort n p =
      (p.1 + shortWeierstrassShiftA n / 3,
        p.2 + ((weierstrassModel n).a₁ * p.1 + (weierstrassModel n).a₃) / 2) := rfl

/-- First coordinate of `isoWeierstrassToShort`. -/
@[simp, grind =] theorem isoWeierstrassToShort_fst (n : K) (p : K × K) :
    (isoWeierstrassToShort n p).1 = p.1 + shortWeierstrassShiftA n / 3 := rfl

/-- Second coordinate of `isoWeierstrassToShort`. -/
@[simp, grind =] theorem isoWeierstrassToShort_snd (n : K) (p : K × K) :
    (isoWeierstrassToShort n p).2 =
      p.2 + ((weierstrassModel n).a₁ * p.1 + (weierstrassModel n).a₃) / 2 := rfl

/-- The inverse coordinate isomorphism
$\mathcal{K}^{-1} : E_{k \neq 2, 3}(X', Y) \to E_w(x, y)$. -/
@[expose]
def isoShortToWeierstrass (n : K) (p : K × K) : K × K :=
  let x := p.1 - shortWeierstrassShiftA n / 3
  (x, p.2 - ((weierstrassModel n).a₁ * x + (weierstrassModel n).a₃) / 2)

/-- Definitional unfolding of `isoShortToWeierstrass`. -/
theorem isoShortToWeierstrass_def (n : K) (p : K × K) :
    isoShortToWeierstrass n p =
      (p.1 - shortWeierstrassShiftA n / 3,
        p.2 - ((weierstrassModel n).a₁ * (p.1 - shortWeierstrassShiftA n / 3) +
          (weierstrassModel n).a₃) / 2) := rfl

/-- First coordinate of `isoShortToWeierstrass`. -/
@[simp, grind =] theorem isoShortToWeierstrass_fst (n : K) (p : K × K) :
    (isoShortToWeierstrass n p).1 = p.1 - shortWeierstrassShiftA n / 3 := rfl

/-- Second coordinate of `isoShortToWeierstrass`. -/
@[simp, grind =] theorem isoShortToWeierstrass_snd (n : K) (p : K × K) :
    (isoShortToWeierstrass n p).2 =
      p.2 - ((weierstrassModel n).a₁ * (p.1 - shortWeierstrassShiftA n / 3) +
        (weierstrassModel n).a₃) / 2 := rfl

/-- Left-inverse identity $\mathcal{K}^{-1}(\mathcal{K}(p)) = p$ on $K \times K$. -/
theorem isoShortToWeierstrass_isoWeierstrassToShort (n : K) (p : K × K) :
    isoShortToWeierstrass n (isoWeierstrassToShort n p) = p := by
  ext <;> simp only [isoShortToWeierstrass_fst, isoShortToWeierstrass_snd,
    isoWeierstrassToShort_fst, isoWeierstrassToShort_snd] <;> ring1

/-- Right-inverse identity $\mathcal{K}(\mathcal{K}^{-1}(p)) = p$ on $K \times K$. -/
theorem isoWeierstrassToShort_isoShortToWeierstrass (n : K) (p : K × K) :
    isoWeierstrassToShort n (isoShortToWeierstrass n p) = p := by
  ext <;> simp only [isoWeierstrassToShort_fst, isoWeierstrassToShort_snd,
    isoShortToWeierstrass_fst, isoShortToWeierstrass_snd] <;> ring1

private lemma variableChange_equation_iff (C : WeierstrassCurve.VariableChange K)
    (W : WeierstrassCurve K) (x' y' : K) :
    (C • W).toAffine.Equation x' y' ↔
      W.toAffine.Equation (C.u ^ 2 * x' + C.r)
        (C.u ^ 3 * y' + C.u ^ 2 * C.s * x' + C.t) := by
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆]
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp_rw [Units.val_inv_eq_inv_val]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h

/-- Affine Weierstrass equation equivalence under $\mathcal{K}$ over any field of
characteristic $\neq 2, 3$. -/
theorem equation_shortWeierstrass_iff (n : K) [NeZero (2 : K)] [NeZero (3 : K)] (p : K × K) :
    (weierstrassModel n).toAffine.Equation p.1 p.2 ↔
      (shortWeierstrassModel n).toAffine.Equation
        (isoWeierstrassToShort n p).1 (isoWeierstrassToShort n p).2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  have h6 : (6 : K) ≠ 0 := six_ne_zero h2 h3
  rw [← shortWeierstrassVarChange_smul n, variableChange_equation_iff]
  simp only [shortWeierstrassVarChange, Units.val_one, one_pow, one_mul,
    isoWeierstrassToShort]
  have hx : p.1 + shortWeierstrassShiftA n / 3 + -shortWeierstrassShiftA n / 3 = p.1 := by
    ring1
  have hy : p.2 + ((weierstrassModel n).a₁ * p.1 + (weierstrassModel n).a₃) / 2 +
      -(weierstrassModel n).a₁ / 2 * (p.1 + shortWeierstrassShiftA n / 3) +
      ((weierstrassModel n).a₁ * shortWeierstrassShiftA n / 6 -
        (weierstrassModel n).a₃ / 2) = p.2 := by
    field_simp
    ring1
  rw [hx, hy]

/-- Explicit affine equivalence $\mathcal{K} : E_w(x, y) \simeq E_{k \neq 2, 3}(X', Y)$ over
any field $K$ of characteristic $\neq 2, 3$. -/
def equivWeierstrassShort (n : K) [NeZero (2 : K)] [NeZero (3 : K)] :
    {p : K × K // (weierstrassModel n).toAffine.Equation p.1 p.2} ≃
      {p : K × K // (shortWeierstrassModel n).toAffine.Equation p.1 p.2} where
  toFun p :=
    ⟨isoWeierstrassToShort n p.1, (equation_shortWeierstrass_iff n p.1).mp p.2⟩
  invFun q :=
    ⟨isoShortToWeierstrass n q.1, by
      rw [equation_shortWeierstrass_iff, isoWeierstrassToShort_isoShortToWeierstrass]
      exact q.2⟩
  left_inv p := Subtype.ext (isoShortToWeierstrass_isoWeierstrassToShort n p.1)
  right_inv q := Subtype.ext (isoWeierstrassToShort_isoShortToWeierstrass n q.1)

/-- Closed-form evaluation of `shortWeierstrassShiftA n` as `jacobiC n` when $2 \neq 0$ and
$e \neq 0$. -/
theorem shortWeierstrassShiftA_eq {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    shortWeierstrassShiftA n = jacobiC n := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  rw [shortWeierstrassShiftA_def, weierstrassModel_a₂_eq_two_mul_e h2 he,
    weierstrassModel_a₁_of_ne_zero he, jacobiC_def, jacobiE_def]
  field_simp
  ring1

/-- Closed-form evaluation of `shortWeierstrassShiftB n` when $2 \neq 0$ and $e \neq 0$. -/
theorem shortWeierstrassShiftB_eq {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    shortWeierstrassShiftB n = 4 * jacobiE n * (64 * n ^ 2 - jacobiE n) := by
  rw [shortWeierstrassShiftB_def, weierstrassModel_a₁_of_ne_zero he, weierstrassModel_a₃,
    weierstrassModel_a₄, jacobiB_def]
  field_simp
  ring1

/-- Closed-form evaluation of `shortWeierstrassShiftC n` when $2 \neq 0$ and $e \neq 0$. -/
theorem shortWeierstrassShiftC_eq {n : K} (h2 : (2 : K) ≠ 0) (he : jacobiE n ≠ 0) :
    shortWeierstrassShiftC n = 8 * jacobiE n ^ 2 * (32 * n ^ 2 - jacobiE n) := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  rw [shortWeierstrassShiftC_def, weierstrassModel_a₃,
    weierstrassModel_a₆_eq_neg_eight_mul_e_cube h2 he, jacobiB_def]
  field_simp
  ring1

/-- Singularity of $E_{k \neq 2, 3}(X', Y)$: the discriminant of `shortWeierstrassModel n`
vanishes whenever $\mathrm{char}(K) \neq 2, 3$ and $e \neq 0$. -/
theorem shortWeierstrassModel_Δ {n : K} [NeZero (2 : K)] [NeZero (3 : K)]
    (he : jacobiE n ≠ 0) :
    (shortWeierstrassModel n).Δ = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [← shortWeierstrassVarChange_smul n, WeierstrassCurve.variableChange_Δ,
    weierstrassModel_Δ h2 he, mul_zero]

end ShortWeierstrassK

end Papers.arxiv_2304_07474
