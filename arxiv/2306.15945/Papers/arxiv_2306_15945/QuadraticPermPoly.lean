module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, Branislav M. Popovic,
   "Permutation Polynomial Interleaved Zadoff-Chu Sequences", arXiv:2306.15945,
   https://arxiv.org/abs/2306.15945. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.Data.ZMod.Units

/-!
# Inverse, Linear, Quadratic, and Cubic Permutation Polynomials Modulo `N`

This module formalizes the permutation polynomial foundations from Section II and Table I of
Fredrik Berggren and Branislav M. Popović, *Permutation Polynomial Interleaved Zadoff-Chu
Sequences* (IEEE Trans. Inf. Theory, 2024; arXiv:2306.15945):

1. **Inverse permutation polynomials (`Polynomial.IsInversePermPoly`)**: two-sided evaluation
   inverses for univariate permutation polynomials over semirings, compatibility with
   `Polynomial.IsPermutation.toEquiv`, left-inverse reduction, and existence of polynomial inverses
   `Polynomial.exists_isPermutation_inverse` over arbitrary finite commutative semirings via
   iterated polynomial composition up to the permutation order.
2. **Degree-specific permutation polynomials over `ZMod N`**: canonical constructors `ZMod.lppPoly`,
   `ZMod.qppPoly`, and `ZMod.cppPoly` for linear, quadratic, and cubic polynomials in `(ZMod N)[X]`;
   exact-degree permutation predicates `ZMod.IsLinearPermPoly`, `ZMod.IsQuadraticPermPoly`, and
   `ZMod.IsCubicPermPoly`; degree-at-most-$2$ disjunction
   `ZMod.isQuadraticPermPoly_or_isLinearPermPoly_iff` for $N > 1$; and unit/coprimality
   characterizations of linear permutation polynomials (`ZMod.isPermutation_lppPoly_iff`,
   `ZMod.isPermutation_lppPoly_intCast_iff`, `ZMod.isLinearPermPoly_lppPoly_iff`).
3. **Takeshita–Trifina prime-power QPP coefficient criterion (`ZMod.IsQPPCoeffMod`)**: full
   necessary and sufficient arithmetic conditions modulo the prime-power factors of $N$
   (`ZMod.isPermutation_qppPoly_intCast_iff`, `ZMod.isPermutation_qppPoly_iff`,
   `ZMod.isQuadraticPermPoly_qppPoly_intCast_iff`), impossibility of quadratic permutation
   polynomials modulo odd primes $p > 2$ (`ZMod.not_exists_isQuadraticPermPoly_of_odd_prime`) paired
   with the boundary witness $X^2 \in (\mathbb{Z}/2\mathbb{Z})[X]$
   (`ZMod.isQuadraticPermPoly_X_sq_two`), and non-existence of cubic permutation polynomials modulo
   $7$ (`ZMod.not_exists_isCubicPermPoly_seven`).
4. **Irreducible QPPs, Takeshita's criterion, and Trifina's non-existence theorem**:
   irreducibility with respect to linear permutation polynomials (`ZMod.IsIrreducibleQPP`),
   Takeshita's characterization $\gcd(N, 2 f_2) < N$ (`ZMod.isIrreducibleQPP_qppPoly_iff`,
   `ZMod.isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero`), and Trifina's characterization of moduli
   $N$ admitting no irreducible QPP (`ZMod.not_exists_isIrreducibleQPP_iff`).

## Main declarations

- `Polynomial.IsInversePermPoly`, `Polynomial.IsInversePermPoly.symm`,
  `Polynomial.IsInversePermPoly.toEquiv_symm_eq`, `Polynomial.isInversePermPoly_iff_left_inv`,
  `Polynomial.exists_isPermutation_inverse`.
- `ZMod.lppPoly`, `ZMod.qppPoly`, `ZMod.cppPoly`, `ZMod.IsLinearPermPoly`,
  `ZMod.IsQuadraticPermPoly`, `ZMod.IsCubicPermPoly`,
  `ZMod.isQuadraticPermPoly_or_isLinearPermPoly_iff`, `ZMod.isPermutation_lppPoly_iff`,
  `ZMod.isPermutation_lppPoly_intCast_iff`, `ZMod.isLinearPermPoly_lppPoly_iff`.
- `ZMod.IsQPPCoeffMod`, `ZMod.isPermutation_qppPoly_intCast_iff`,
  `ZMod.isPermutation_qppPoly_iff`, `ZMod.isQuadraticPermPoly_qppPoly_intCast_iff`,
  `ZMod.isQuadraticPermPoly_X_sq_two`, `ZMod.not_exists_isQuadraticPermPoly_of_odd_prime`,
  `ZMod.not_exists_isCubicPermPoly_seven`.
- `ZMod.IsIrreducibleQPP`, `ZMod.isIrreducibleQPP_iff_not_exists_lppPoly_eval_eq`,
  `ZMod.isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero`, `ZMod.isIrreducibleQPP_qppPoly_iff`,
  `ZMod.exists_isIrreducibleQPP_iff`, `ZMod.not_exists_isIrreducibleQPP_iff`.

## Source correspondence

- `Permutation_Polynomial_Interleaved_Zadoff-Chu_Sequences.tex`:
  - Section II, `\label{eq:pipol}` (lines 85–89): `Polynomial.IsInversePermPoly`,
    `Polynomial.exists_isPermutation_inverse`, `ZMod.lppPoly`, `ZMod.qppPoly`, `ZMod.cppPoly`,
    `ZMod.IsLinearPermPoly`, `ZMod.IsQuadraticPermPoly`, `ZMod.IsCubicPermPoly`,
    `ZMod.isQuadraticPermPoly_or_isLinearPermPoly_iff`, `ZMod.isPermutation_lppPoly_iff`,
    `ZMod.isPermutation_lppPoly_intCast_iff`, `ZMod.isLinearPermPoly_lppPoly_iff`.
  - Section II, `\label{eq:qppc3}` (lines 90–95):
    `ZMod.IsQPPCoeffMod`, `ZMod.isPermutation_qppPoly_intCast_iff`,
    `ZMod.isPermutation_qppPoly_iff`, `ZMod.isQuadraticPermPoly_qppPoly_intCast_iff`,
    `ZMod.isQuadraticPermPoly_X_sq_two`, `ZMod.not_exists_isQuadraticPermPoly_of_odd_prime`.
  - Section II (lines 95–96): `ZMod.IsIrreducibleQPP`,
    `ZMod.isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero`, `ZMod.isIrreducibleQPP_qppPoly_iff`,
    `ZMod.exists_isIrreducibleQPP_iff`, `ZMod.not_exists_isIrreducibleQPP_iff`.
  - Section III-A, `\label{table:perms}` ($N = 7$ row, line 241):
    `ZMod.not_exists_isCubicPermPoly_seven`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- Two univariate polynomials $f, g \in R[X]$ over a semiring $R$ are *inverse permutation
polynomials* if both $f$ and $g$ are permutation polynomials and their evaluation maps are mutual
two-sided inverses on $R$. -/
def IsInversePermPoly (f g : R[X]) : Prop :=
  f.IsPermutation ∧ g.IsPermutation ∧
    (∀ x : R, g.eval (f.eval x) = x) ∧ (∀ y : R, f.eval (g.eval y) = y)

/-- Definitional formula for `Polynomial.IsInversePermPoly`. -/
theorem isInversePermPoly_def (f g : R[X]) :
    IsInversePermPoly f g =
      (f.IsPermutation ∧ g.IsPermutation ∧
        (∀ x : R, g.eval (f.eval x) = x) ∧ (∀ y : R, f.eval (g.eval y) = y)) :=
  rfl

/-- Equivalence characterization of `Polynomial.IsInversePermPoly`. -/
@[grind =]
theorem isInversePermPoly_iff {f g : R[X]} :
    IsInversePermPoly f g ↔
      f.IsPermutation ∧ g.IsPermutation ∧
        (∀ x : R, g.eval (f.eval x) = x) ∧ (∀ y : R, f.eval (g.eval y) = y) :=
  Iff.rfl

/-- First permutation polynomial projection from `Polynomial.IsInversePermPoly`. -/
theorem IsInversePermPoly.left {f g : R[X]} (h : IsInversePermPoly f g) : f.IsPermutation :=
  h.1

/-- Second permutation polynomial projection from `Polynomial.IsInversePermPoly`. -/
theorem IsInversePermPoly.right {f g : R[X]} (h : IsInversePermPoly f g) : g.IsPermutation :=
  h.2.1

/-- Left evaluation inverse identity $g(f(x)) = x$ for `Polynomial.IsInversePermPoly`. -/
@[simp, grind =]
theorem IsInversePermPoly.eval_eval_left {f g : R[X]} (h : IsInversePermPoly f g) (x : R) :
    g.eval (f.eval x) = x :=
  h.2.2.1 x

/-- Right evaluation inverse identity $f(g(y)) = y$ for `Polynomial.IsInversePermPoly`. -/
@[simp, grind =]
theorem IsInversePermPoly.eval_eval_right {f g : R[X]} (h : IsInversePermPoly f g) (y : R) :
    f.eval (g.eval y) = y :=
  h.2.2.2 y

/-- Symmetry of the inverse permutation polynomial relation `Polynomial.IsInversePermPoly`. -/
theorem IsInversePermPoly.symm {f g : R[X]} (h : IsInversePermPoly f g) :
    IsInversePermPoly g f :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetry equivalence for `Polynomial.IsInversePermPoly`. -/
theorem isInversePermPoly_comm {f g : R[X]} :
    IsInversePermPoly f g ↔ IsInversePermPoly g f :=
  ⟨IsInversePermPoly.symm, IsInversePermPoly.symm⟩

/-- Evaluating an inverse permutation polynomial $g$ at $y \in R$ agrees with applying the inverse
of the bundled equivalence `h.1.toEquiv`. -/
theorem IsInversePermPoly.toEquiv_symm_eq {f g : R[X]} (h : IsInversePermPoly f g) (y : R) :
    h.1.toEquiv.symm y = g.eval y := by
  apply h.1.toEquiv.injective
  rw [Equiv.apply_symm_apply, IsPermutation.toEquiv_apply, h.eval_eval_right]

/-- When $f \in R[X]$ is a permutation polynomial, $g \in R[X]$ is an inverse permutation polynomial
to $f$ if and only if $g(f(x)) = x$ for every $x \in R$. -/
theorem isInversePermPoly_iff_left_inv {f g : R[X]} (hf : f.IsPermutation) :
    IsInversePermPoly f g ↔ ∀ x : R, g.eval (f.eval x) = x := by
  refine ⟨fun h ↦ h.2.2.1, fun hleft ↦ ?_⟩
  have hright : ∀ y : R, f.eval (g.eval y) = y := fun y ↦ by
    obtain ⟨x, rfl⟩ := hf.2 y
    rw [hleft x]
  have hg : g.IsPermutation := by
    rw [isPermutation_iff]
    exact Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ f.eval y, hright, hleft⟩
  exact ⟨hf, hg, hleft, hright⟩

/-- Over a finite semiring $R$, $f$ and $g$ are inverse permutation polynomials if and only if
$g(f(x)) = x$ for all $x \in R$. -/
theorem isInversePermPoly_iff_forall_eval_eval [Finite R] {f g : R[X]} :
    IsInversePermPoly f g ↔ ∀ x : R, g.eval (f.eval x) = x := by
  refine ⟨fun h ↦ h.2.2.1, fun hleft ↦ ?_⟩
  have hf : f.IsPermutation := by
    rw [isPermutation_iff_injective]
    exact Function.LeftInverse.injective (g := fun y ↦ g.eval y) (f := fun x ↦ f.eval x) hleft
  exact (isInversePermPoly_iff_left_inv hf).mpr hleft

end Semiring

section CommSemiring

private noncomputable def compPow {R : Type*} [Semiring R] (f : R[X]) : ℕ → R[X]
  | 0 => X
  | n + 1 => f.comp (compPow f n)

private lemma eval_compPow {R : Type*} [CommSemiring R] {f : R[X]} (hf : f.IsPermutation)
    (n : ℕ) (x : R) :
    (compPow f n).eval x = ((hf.toEquiv : Equiv.Perm R) ^ n) x := by
  induction n with
  | zero => simp [compPow]
  | succ n ih =>
    rw [compPow, eval_comp, ih, pow_succ', Equiv.Perm.mul_apply, IsPermutation.toEquiv_apply]

/-- Over any finite commutative semiring $R$, every permutation polynomial $f \in R[X]$ admits at
least one inverse permutation polynomial $g \in R[X]$. -/
theorem exists_isPermutation_inverse {R : Type*} [CommSemiring R] [Finite R] {f : R[X]}
    (hf : f.IsPermutation) : ∃ g : R[X], IsInversePermPoly f g := by
  let e : Equiv.Perm R := hf.toEquiv
  have hpos : 0 < orderOf e := orderOf_pos_iff.mpr (isOfFinOrder_of_finite e)
  refine ⟨compPow f (orderOf e - 1), (isInversePermPoly_iff_left_inv hf).mpr fun x ↦ ?_⟩
  rw [← IsPermutation.toEquiv_apply hf, eval_compPow hf]
  change (e ^ (orderOf e - 1) * e) x = x
  rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one, Equiv.Perm.one_apply]

end CommSemiring

end Polynomial

namespace ZMod

section DegreeConstructors

variable {N : ℕ}

/-- Canonical affine polynomial $f_1 X + f_0 \in (\mathbb{Z}/N\mathbb{Z})[X]$. -/
noncomputable def lppPoly (f₁ f₀ : ZMod N) : (ZMod N)[X] :=
  C f₁ * X + C f₀

/-- Definitional formula for `ZMod.lppPoly`. -/
theorem lppPoly_def (f₁ f₀ : ZMod N) : lppPoly f₁ f₀ = C f₁ * X + C f₀ :=
  rfl

/-- Pointwise evaluation formula for `ZMod.lppPoly`. -/
@[simp, grind =]
theorem eval_lppPoly (f₁ f₀ k : ZMod N) : (lppPoly f₁ f₀).eval k = f₁ * k + f₀ := by
  simp [lppPoly]

/-- Constant coefficient of `ZMod.lppPoly`. -/
@[simp]
theorem coeff_lppPoly_zero (f₁ f₀ : ZMod N) : (lppPoly f₁ f₀).coeff 0 = f₀ := by
  simp [lppPoly]

/-- Linear coefficient of `ZMod.lppPoly`. -/
@[simp]
theorem coeff_lppPoly_one (f₁ f₀ : ZMod N) : (lppPoly f₁ f₀).coeff 1 = f₁ := by
  simp [lppPoly]

/-- All coefficients of `ZMod.lppPoly` at degree $n \ge 2$ vanish. -/
theorem coeff_lppPoly_of_two_le {n : ℕ} (hn : 2 ≤ n) (f₁ f₀ : ZMod N) :
    (lppPoly f₁ f₀).coeff n = 0 := by
  rw [lppPoly, coeff_add, coeff_C_mul, coeff_X, coeff_C, ite_eq_right (by omega),
    ite_eq_right (by omega), mul_zero, add_zero]

/-- Every polynomial constructed via `ZMod.lppPoly` has natural degree at most $1$. -/
theorem natDegree_lppPoly_le (f₁ f₀ : ZMod N) : (lppPoly f₁ f₀).natDegree ≤ 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_lppPoly_of_two_le hn f₁ f₀

/-- When $f_1 \neq 0$ in `ZMod N`, `ZMod.lppPoly f₁ f₀` has natural degree $1$. -/
theorem natDegree_lppPoly_of_ne_zero {f₁ f₀ : ZMod N} (hf₁ : f₁ ≠ 0) :
    (lppPoly f₁ f₀).natDegree = 1 :=
  le_antisymm (natDegree_lppPoly_le f₁ f₀) (le_natDegree_of_ne_zero (by simpa using hf₁))

/-- `ZMod.lppPoly f₁ f₀` has natural degree $1$ if and only if $f_1 \neq 0$. -/
theorem natDegree_lppPoly_eq_one_iff (f₁ f₀ : ZMod N) :
    (lppPoly f₁ f₀).natDegree = 1 ↔ f₁ ≠ 0 := by
  refine ⟨fun hd h0 ↦ ?_, natDegree_lppPoly_of_ne_zero⟩
  rw [h0, lppPoly, map_zero, zero_mul, zero_add, natDegree_C] at hd
  omega

/-- Canonical quadratic polynomial $f_2 X^2 + f_1 X + f_0 \in (\mathbb{Z}/N\mathbb{Z})[X]$. -/
noncomputable def qppPoly (f₂ f₁ f₀ : ZMod N) : (ZMod N)[X] :=
  C f₂ * X ^ 2 + C f₁ * X + C f₀

/-- Definitional formula for `ZMod.qppPoly`. -/
theorem qppPoly_def (f₂ f₁ f₀ : ZMod N) :
    qppPoly f₂ f₁ f₀ = C f₂ * X ^ 2 + C f₁ * X + C f₀ :=
  rfl

/-- At $f_2 = 0$, `ZMod.qppPoly` reduces to `ZMod.lppPoly`. -/
@[simp]
theorem qppPoly_zero_left (f₁ f₀ : ZMod N) : qppPoly 0 f₁ f₀ = lppPoly f₁ f₀ := by
  simp [qppPoly, lppPoly]

/-- Pointwise evaluation formula for `ZMod.qppPoly`. -/
@[simp, grind =]
theorem eval_qppPoly (f₂ f₁ f₀ k : ZMod N) :
    (qppPoly f₂ f₁ f₀).eval k = f₂ * k ^ 2 + f₁ * k + f₀ := by
  simp [qppPoly]

/-- Constant coefficient of `ZMod.qppPoly`. -/
@[simp]
theorem coeff_qppPoly_zero (f₂ f₁ f₀ : ZMod N) : (qppPoly f₂ f₁ f₀).coeff 0 = f₀ := by
  simp [qppPoly]

/-- Linear coefficient of `ZMod.qppPoly`. -/
@[simp]
theorem coeff_qppPoly_one (f₂ f₁ f₀ : ZMod N) : (qppPoly f₂ f₁ f₀).coeff 1 = f₁ := by
  simp [qppPoly]

/-- Quadratic coefficient of `ZMod.qppPoly`. -/
@[simp]
theorem coeff_qppPoly_two (f₂ f₁ f₀ : ZMod N) : (qppPoly f₂ f₁ f₀).coeff 2 = f₂ := by
  simp [qppPoly]

/-- All coefficients of `ZMod.qppPoly` at degree $n \ge 3$ vanish. -/
theorem coeff_qppPoly_of_three_le {n : ℕ} (hn : 3 ≤ n) (f₂ f₁ f₀ : ZMod N) :
    (qppPoly f₂ f₁ f₀).coeff n = 0 := by
  have hrew : qppPoly f₂ f₁ f₀ = C f₂ * X ^ 2 + lppPoly f₁ f₀ := by
    simp only [qppPoly, lppPoly, add_assoc]
  rw [hrew, coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, zero_add,
    coeff_lppPoly_of_two_le (by omega)]

/-- Every polynomial constructed via `ZMod.qppPoly` has natural degree at most $2$. -/
theorem natDegree_qppPoly_le (f₂ f₁ f₀ : ZMod N) : (qppPoly f₂ f₁ f₀).natDegree ≤ 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_qppPoly_of_three_le hn f₂ f₁ f₀

/-- When $f_2 \neq 0$ in `ZMod N`, `ZMod.qppPoly f₂ f₁ f₀` has natural degree $2$. -/
theorem natDegree_qppPoly_of_ne_zero {f₂ f₁ f₀ : ZMod N} (hf₂ : f₂ ≠ 0) :
    (qppPoly f₂ f₁ f₀).natDegree = 2 :=
  le_antisymm (natDegree_qppPoly_le f₂ f₁ f₀) (le_natDegree_of_ne_zero (by simpa using hf₂))

/-- `ZMod.qppPoly f₂ f₁ f₀` has natural degree $2$ if and only if $f_2 \neq 0$. -/
theorem natDegree_qppPoly_eq_two_iff (f₂ f₁ f₀ : ZMod N) :
    (qppPoly f₂ f₁ f₀).natDegree = 2 ↔ f₂ ≠ 0 := by
  refine ⟨fun hd h0 ↦ ?_, natDegree_qppPoly_of_ne_zero⟩
  rw [h0, qppPoly_zero_left] at hd
  exact absurd (hd ▸ natDegree_lppPoly_le f₁ f₀) (by omega)

/-- Canonical cubic polynomial
$f_3 X^3 + f_2 X^2 + f_1 X + f_0 \in (\mathbb{Z}/N\mathbb{Z})[X]$. -/
noncomputable def cppPoly (f₃ f₂ f₁ f₀ : ZMod N) : (ZMod N)[X] :=
  C f₃ * X ^ 3 + C f₂ * X ^ 2 + C f₁ * X + C f₀

/-- Definitional formula for `ZMod.cppPoly`. -/
theorem cppPoly_def (f₃ f₂ f₁ f₀ : ZMod N) :
    cppPoly f₃ f₂ f₁ f₀ = C f₃ * X ^ 3 + C f₂ * X ^ 2 + C f₁ * X + C f₀ :=
  rfl

/-- At $f_3 = 0$, `ZMod.cppPoly` reduces to `ZMod.qppPoly`. -/
@[simp]
theorem cppPoly_zero_left (f₂ f₁ f₀ : ZMod N) : cppPoly 0 f₂ f₁ f₀ = qppPoly f₂ f₁ f₀ := by
  simp [cppPoly, qppPoly]

/-- Pointwise evaluation formula for `ZMod.cppPoly`. -/
@[simp, grind =]
theorem eval_cppPoly (f₃ f₂ f₁ f₀ k : ZMod N) :
    (cppPoly f₃ f₂ f₁ f₀).eval k = f₃ * k ^ 3 + f₂ * k ^ 2 + f₁ * k + f₀ := by
  simp [cppPoly]

/-- Constant coefficient of `ZMod.cppPoly`. -/
@[simp]
theorem coeff_cppPoly_zero (f₃ f₂ f₁ f₀ : ZMod N) : (cppPoly f₃ f₂ f₁ f₀).coeff 0 = f₀ := by
  simp [cppPoly]

/-- Linear coefficient of `ZMod.cppPoly`. -/
@[simp]
theorem coeff_cppPoly_one (f₃ f₂ f₁ f₀ : ZMod N) : (cppPoly f₃ f₂ f₁ f₀).coeff 1 = f₁ := by
  simp [cppPoly]

/-- Quadratic coefficient of `ZMod.cppPoly`. -/
@[simp]
theorem coeff_cppPoly_two (f₃ f₂ f₁ f₀ : ZMod N) : (cppPoly f₃ f₂ f₁ f₀).coeff 2 = f₂ := by
  simp [cppPoly]

/-- Cubic coefficient of `ZMod.cppPoly`. -/
@[simp]
theorem coeff_cppPoly_three (f₃ f₂ f₁ f₀ : ZMod N) : (cppPoly f₃ f₂ f₁ f₀).coeff 3 = f₃ := by
  simp [cppPoly]

/-- All coefficients of `ZMod.cppPoly` at degree $n \ge 4$ vanish. -/
theorem coeff_cppPoly_of_four_le {n : ℕ} (hn : 4 ≤ n) (f₃ f₂ f₁ f₀ : ZMod N) :
    (cppPoly f₃ f₂ f₁ f₀).coeff n = 0 := by
  have hrew : cppPoly f₃ f₂ f₁ f₀ = C f₃ * X ^ 3 + qppPoly f₂ f₁ f₀ := by
    simp only [cppPoly, qppPoly, add_assoc]
  rw [hrew, coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, zero_add,
    coeff_qppPoly_of_three_le (by omega)]

/-- Every polynomial constructed via `ZMod.cppPoly` has natural degree at most $3$. -/
theorem natDegree_cppPoly_le (f₃ f₂ f₁ f₀ : ZMod N) : (cppPoly f₃ f₂ f₁ f₀).natDegree ≤ 3 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_cppPoly_of_four_le hn f₃ f₂ f₁ f₀

/-- When $f_3 \neq 0$ in `ZMod N`, `ZMod.cppPoly f₃ f₂ f₁ f₀` has natural degree $3$. -/
theorem natDegree_cppPoly_of_ne_zero {f₃ f₂ f₁ f₀ : ZMod N} (hf₃ : f₃ ≠ 0) :
    (cppPoly f₃ f₂ f₁ f₀).natDegree = 3 :=
  le_antisymm (natDegree_cppPoly_le f₃ f₂ f₁ f₀) (le_natDegree_of_ne_zero (by simpa using hf₃))

/-- `ZMod.cppPoly f₃ f₂ f₁ f₀` has natural degree $3$ if and only if $f_3 \neq 0$. -/
theorem natDegree_cppPoly_eq_three_iff (f₃ f₂ f₁ f₀ : ZMod N) :
    (cppPoly f₃ f₂ f₁ f₀).natDegree = 3 ↔ f₃ ≠ 0 := by
  refine ⟨fun hd h0 ↦ ?_, natDegree_cppPoly_of_ne_zero⟩
  rw [h0, cppPoly_zero_left] at hd
  exact absurd (hd ▸ natDegree_qppPoly_le f₂ f₁ f₀) (by omega)

/-- Every polynomial of natural degree at most $1$ in `(ZMod N)[X]` equals
`lppPoly (f.coeff 1) (f.coeff 0)`. -/
theorem eq_lppPoly_of_natDegree_le_one {f : (ZMod N)[X]} (hd : f.natDegree ≤ 1) :
    f = lppPoly (f.coeff 1) (f.coeff 0) := by
  ext n
  rcases n with _ | _ | n <;> first | simp |
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_lppPoly_of_two_le (by omega)]

/-- Every polynomial of natural degree at most $2$ in `(ZMod N)[X]` equals
`qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)`. -/
theorem eq_qppPoly_of_natDegree_le_two {f : (ZMod N)[X]} (hd : f.natDegree ≤ 2) :
    f = qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n <;> first | simp |
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_qppPoly_of_three_le (by omega)]

/-- Every polynomial of natural degree at most $3$ in `(ZMod N)[X]` equals
`cppPoly (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0)`. -/
theorem eq_cppPoly_of_natDegree_le_three {f : (ZMod N)[X]} (hd : f.natDegree ≤ 3) :
    f = cppPoly (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | _ | n <;> first | simp |
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_cppPoly_of_four_le (by omega)]

/-- A polynomial $f \in (\mathbb{Z}/N\mathbb{Z})[X]$ is a *linear permutation polynomial* (LPP) if
it has natural degree $1$ and induces a bijection on $\mathbb{Z}/N\mathbb{Z}$. -/
def IsLinearPermPoly (f : (ZMod N)[X]) : Prop :=
  f.natDegree = 1 ∧ f.IsPermutation

/-- Definitional formula for `ZMod.IsLinearPermPoly`. -/
theorem isLinearPermPoly_def (f : (ZMod N)[X]) :
    IsLinearPermPoly f = (f.natDegree = 1 ∧ f.IsPermutation) :=
  rfl

/-- Equivalence characterization of `ZMod.IsLinearPermPoly`. -/
@[grind =]
theorem isLinearPermPoly_iff {f : (ZMod N)[X]} :
    IsLinearPermPoly f ↔ f.natDegree = 1 ∧ f.IsPermutation :=
  Iff.rfl

/-- Natural degree projection from `ZMod.IsLinearPermPoly`. -/
theorem IsLinearPermPoly.natDegree_eq {f : (ZMod N)[X]} (hf : IsLinearPermPoly f) :
    f.natDegree = 1 :=
  hf.1

/-- Permutation polynomial projection from `ZMod.IsLinearPermPoly`. -/
theorem IsLinearPermPoly.isPermutation {f : (ZMod N)[X]} (hf : IsLinearPermPoly f) :
    f.IsPermutation :=
  hf.2

/-- Every linear permutation polynomial decomposes as `lppPoly (f.coeff 1) (f.coeff 0)`. -/
theorem IsLinearPermPoly.eq_lppPoly {f : (ZMod N)[X]} (hf : IsLinearPermPoly f) :
    f = lppPoly (f.coeff 1) (f.coeff 0) :=
  eq_lppPoly_of_natDegree_le_one hf.1.le

/-- Characterization of `ZMod.IsLinearPermPoly` on `lppPoly f₁ f₀` via $f_1 \neq 0$ and
`Polynomial.IsPermutation`. -/
theorem isLinearPermPoly_lppPoly_iff_ne_zero {f₁ f₀ : ZMod N} :
    IsLinearPermPoly (lppPoly f₁ f₀) ↔ f₁ ≠ 0 ∧ (lppPoly f₁ f₀).IsPermutation := by
  rw [isLinearPermPoly_iff, natDegree_lppPoly_eq_one_iff]

/-- A polynomial $f \in (\mathbb{Z}/N\mathbb{Z})[X]$ is a *quadratic permutation polynomial* (QPP)
if it has natural degree $2$ and induces a bijection on $\mathbb{Z}/N\mathbb{Z}$. -/
def IsQuadraticPermPoly (f : (ZMod N)[X]) : Prop :=
  f.natDegree = 2 ∧ f.IsPermutation

/-- Definitional formula for `ZMod.IsQuadraticPermPoly`. -/
theorem isQuadraticPermPoly_def (f : (ZMod N)[X]) :
    IsQuadraticPermPoly f = (f.natDegree = 2 ∧ f.IsPermutation) :=
  rfl

/-- Equivalence characterization of `ZMod.IsQuadraticPermPoly`. -/
@[grind =]
theorem isQuadraticPermPoly_iff {f : (ZMod N)[X]} :
    IsQuadraticPermPoly f ↔ f.natDegree = 2 ∧ f.IsPermutation :=
  Iff.rfl

/-- Natural degree projection from `ZMod.IsQuadraticPermPoly`. -/
theorem IsQuadraticPermPoly.natDegree_eq {f : (ZMod N)[X]} (hf : IsQuadraticPermPoly f) :
    f.natDegree = 2 :=
  hf.1

/-- Permutation polynomial projection from `ZMod.IsQuadraticPermPoly`. -/
theorem IsQuadraticPermPoly.isPermutation {f : (ZMod N)[X]} (hf : IsQuadraticPermPoly f) :
    f.IsPermutation :=
  hf.2

/-- Every quadratic permutation polynomial decomposes as
`qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)`. -/
theorem IsQuadraticPermPoly.eq_qppPoly {f : (ZMod N)[X]} (hf : IsQuadraticPermPoly f) :
    f = qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0) :=
  eq_qppPoly_of_natDegree_le_two hf.1.le

/-- The quadratic coefficient `f.coeff 2` of any `ZMod.IsQuadraticPermPoly` is non-zero. -/
theorem IsQuadraticPermPoly.coeff_two_ne_zero {f : (ZMod N)[X]} (hf : IsQuadraticPermPoly f) :
    f.coeff 2 ≠ 0 := by
  have hd := hf.1
  rw [hf.eq_qppPoly] at hd
  have := (natDegree_qppPoly_eq_two_iff _ _ _).mp hd
  simpa using this

/-- Characterization of `IsQuadraticPermPoly` on `qppPoly f₂ f₁ f₀`. -/
theorem isQuadraticPermPoly_qppPoly_iff {f₂ f₁ f₀ : ZMod N} :
    IsQuadraticPermPoly (qppPoly f₂ f₁ f₀) ↔ f₂ ≠ 0 ∧ (qppPoly f₂ f₁ f₀).IsPermutation := by
  rw [isQuadraticPermPoly_iff, natDegree_qppPoly_eq_two_iff]

/-- A polynomial $f \in (\mathbb{Z}/N\mathbb{Z})[X]$ is a *cubic permutation polynomial* (CPP) if
it has natural degree $3$ and induces a bijection on $\mathbb{Z}/N\mathbb{Z}$. -/
def IsCubicPermPoly (f : (ZMod N)[X]) : Prop :=
  f.natDegree = 3 ∧ f.IsPermutation

/-- Definitional formula for `ZMod.IsCubicPermPoly`. -/
theorem isCubicPermPoly_def (f : (ZMod N)[X]) :
    IsCubicPermPoly f = (f.natDegree = 3 ∧ f.IsPermutation) :=
  rfl

/-- Equivalence characterization of `ZMod.IsCubicPermPoly`. -/
@[grind =]
theorem isCubicPermPoly_iff {f : (ZMod N)[X]} :
    IsCubicPermPoly f ↔ f.natDegree = 3 ∧ f.IsPermutation :=
  Iff.rfl

/-- Natural degree projection from `ZMod.IsCubicPermPoly`. -/
theorem IsCubicPermPoly.natDegree_eq {f : (ZMod N)[X]} (hf : IsCubicPermPoly f) :
    f.natDegree = 3 :=
  hf.1

/-- Permutation polynomial projection from `ZMod.IsCubicPermPoly`. -/
theorem IsCubicPermPoly.isPermutation {f : (ZMod N)[X]} (hf : IsCubicPermPoly f) :
    f.IsPermutation :=
  hf.2

/-- Every cubic permutation polynomial decomposes as
`cppPoly (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0)`. -/
theorem IsCubicPermPoly.eq_cppPoly {f : (ZMod N)[X]} (hf : IsCubicPermPoly f) :
    f = cppPoly (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) :=
  eq_cppPoly_of_natDegree_le_three hf.1.le

/-- Characterization of `IsCubicPermPoly` on `cppPoly f₃ f₂ f₁ f₀`. -/
theorem isCubicPermPoly_cppPoly_iff {f₃ f₂ f₁ f₀ : ZMod N} :
    IsCubicPermPoly (cppPoly f₃ f₂ f₁ f₀) ↔ f₃ ≠ 0 ∧ (cppPoly f₃ f₂ f₁ f₀).IsPermutation := by
  rw [isCubicPermPoly_iff, natDegree_cppPoly_eq_three_iff]

/-- For $N > 1$, a polynomial $f \in (\mathbb{Z}/N\mathbb{Z})[X]$ is either a QPP or an LPP if and
only if it is a permutation polynomial of natural degree at most $2$. -/
theorem isQuadraticPermPoly_or_isLinearPermPoly_iff (hN : 1 < N) {f : (ZMod N)[X]} :
    IsQuadraticPermPoly f ∨ IsLinearPermPoly f ↔ f.natDegree ≤ 2 ∧ f.IsPermutation := by
  have : Fact (1 < N) := ⟨hN⟩
  rw [isQuadraticPermPoly_iff, isLinearPermPoly_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hd, hperm⟩ ↦ ?_⟩
  · rcases h with ⟨hd, hp⟩ | ⟨hd, hp⟩ <;> exact ⟨by omega, hp⟩
  · have hd0 : f.natDegree ≠ 0 := fun h0 ↦
      Polynomial.not_isPermutation_C (f.coeff 0) (eq_C_of_natDegree_eq_zero h0 ▸ hperm)
    rcases ( by omega : f.natDegree = 2 ∨ f.natDegree = 1 ) with h2 | h1
    · exact Or.inl ⟨h2, hperm⟩
    · exact Or.inr ⟨h1, hperm⟩

/-- An affine polynomial $f_1 X + f_0 \in (\mathbb{Z}/N\mathbb{Z})[X]$ is a permutation polynomial
if and only if $f_1$ is a unit in $\mathbb{Z}/N\mathbb{Z}$. -/
theorem isPermutation_lppPoly_iff (f₁ f₀ : ZMod N) :
    (lppPoly f₁ f₀).IsPermutation ↔ IsUnit f₁ := by
  refine ⟨fun hperm ↦ ?_, fun hu ↦ hu.isPermutation_C_mul_X_add_C f₀⟩
  obtain ⟨k, hk⟩ := hperm.2 (1 + f₀)
  have hk' : (lppPoly f₁ f₀).eval k = 1 + f₀ := hk
  rw [eval_lppPoly, add_left_inj] at hk'
  exact isUnit_iff_exists_inv.mpr ⟨k, hk'⟩

/-- An integer-coefficient affine polynomial $f_1 X + f_0 \pmod N$ is a permutation polynomial on
$\mathbb{Z}/N\mathbb{Z}$ if and only if $\gcd(f_1, N) = 1$. -/
theorem isPermutation_lppPoly_intCast_iff (f₁ f₀ : ℤ) :
    (lppPoly (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation ↔ Int.gcd f₁ N = 1 :=
  (isPermutation_lppPoly_iff _ _).trans Int.isUnit_intCast_iff_gcd_eq_one

/-- For $N > 1$, `lppPoly f₁ f₀` is a linear permutation polynomial if and only if $f_1$ is a unit
in $\mathbb{Z}/N\mathbb{Z}$. -/
theorem isLinearPermPoly_lppPoly_iff (hN : 1 < N) (f₁ f₀ : ZMod N) :
    IsLinearPermPoly (lppPoly f₁ f₀) ↔ IsUnit f₁ := by
  have : Fact (1 < N) := ⟨hN⟩
  rw [isLinearPermPoly_lppPoly_iff_ne_zero, isPermutation_lppPoly_iff]
  exact ⟨fun h ↦ h.2, fun hu ↦ ⟨hu.ne_zero, hu⟩⟩

/-- For $N > 1$, an integer-cast affine polynomial $f_1 X + f_0 \pmod N$ is a linear permutation
polynomial if and only if $\gcd(f_1, N) = 1$. -/
theorem isLinearPermPoly_lppPoly_intCast_iff (hN : 1 < N) (f₁ f₀ : ℤ) :
    IsLinearPermPoly (lppPoly (f₁ : ZMod N) (f₀ : ZMod N)) ↔ Int.gcd f₁ N = 1 :=
  (isLinearPermPoly_lppPoly_iff hN _ _).trans Int.isUnit_intCast_iff_gcd_eq_one

end DegreeConstructors

section QPPCoeffCharacterization

/-- Arithmetic prime-power conditions on the quadratic and linear coefficients $(f_2, f_1)$ for
$f_2 X^2 + f_1 X + f_0 \pmod N$ to permute $\mathbb{Z}/N\mathbb{Z}$:
- if $2 \mid N$ and $4 \nmid N$, then $f_1 + f_2 \not\equiv 0 \pmod 2$;
- if $4 \mid N$, then $f_1 \not\equiv 0 \pmod 2$ and $f_2 \equiv 0 \pmod 2$;
- for every odd prime $p > 2$ dividing $N$, $f_1 \not\equiv 0 \pmod p$ and
  $f_2 \equiv 0 \pmod p$. -/
def IsQPPCoeffMod (N : ℕ) (f₂ f₁ : ℤ) : Prop :=
  (2 ∣ N ∧ ¬ 4 ∣ N → ¬ (2 : ℤ) ∣ (f₁ + f₂)) ∧
  (4 ∣ N → ¬ (2 : ℤ) ∣ f₁ ∧ (2 : ℤ) ∣ f₂) ∧
  (∀ p : ℕ, p.Prime → 2 < p → p ∣ N → ¬ (p : ℤ) ∣ f₁ ∧ (p : ℤ) ∣ f₂)

/-- Definitional formula for `ZMod.IsQPPCoeffMod`. -/
theorem isQPPCoeffMod_def (N : ℕ) (f₂ f₁ : ℤ) :
    IsQPPCoeffMod N f₂ f₁ =
      ((2 ∣ N ∧ ¬ 4 ∣ N → ¬ (2 : ℤ) ∣ (f₁ + f₂)) ∧
       (4 ∣ N → ¬ (2 : ℤ) ∣ f₁ ∧ (2 : ℤ) ∣ f₂) ∧
       (∀ p : ℕ, p.Prime → 2 < p → p ∣ N → ¬ (p : ℤ) ∣ f₁ ∧ (p : ℤ) ∣ f₂)) :=
  rfl

/-- Equivalence characterization of `ZMod.IsQPPCoeffMod`. -/
@[grind =]
theorem isQPPCoeffMod_iff {N : ℕ} {f₂ f₁ : ℤ} :
    IsQPPCoeffMod N f₂ f₁ ↔
      (2 ∣ N ∧ ¬ 4 ∣ N → ¬ (2 : ℤ) ∣ (f₁ + f₂)) ∧
      (4 ∣ N → ¬ (2 : ℤ) ∣ f₁ ∧ (2 : ℤ) ∣ f₂) ∧
      (∀ p : ℕ, p.Prime → 2 < p → p ∣ N → ¬ (p : ℤ) ∣ f₁ ∧ (p : ℤ) ∣ f₂) :=
  Iff.rfl

/-- Singly-even modulus projection (`2 ∣ N ∧ ¬ 4 ∣ N`) from `ZMod.IsQPPCoeffMod`. -/
theorem IsQPPCoeffMod.not_two_dvd_add {N : ℕ} {f₂ f₁ : ℤ} (h : IsQPPCoeffMod N f₂ f₁)
    (h2 : 2 ∣ N) (h4 : ¬ 4 ∣ N) : ¬ (2 : ℤ) ∣ (f₁ + f₂) :=
  h.1 ⟨h2, h4⟩

/-- Doubly-even modulus projection (`4 ∣ N`) from `ZMod.IsQPPCoeffMod`. -/
theorem IsQPPCoeffMod.four_dvd {N : ℕ} {f₂ f₁ : ℤ} (h : IsQPPCoeffMod N f₂ f₁) (h4 : 4 ∣ N) :
    ¬ (2 : ℤ) ∣ f₁ ∧ (2 : ℤ) ∣ f₂ :=
  h.2.1 h4

/-- Oddness of $f_1$ when $4 \mid N$ under `ZMod.IsQPPCoeffMod`. -/
theorem IsQPPCoeffMod.not_two_dvd_left_of_four_dvd {N : ℕ} {f₂ f₁ : ℤ}
    (h : IsQPPCoeffMod N f₂ f₁) (h4 : 4 ∣ N) : ¬ (2 : ℤ) ∣ f₁ :=
  (h.four_dvd h4).1

/-- Evenness of $f_2$ when $4 \mid N$ under `ZMod.IsQPPCoeffMod`. -/
theorem IsQPPCoeffMod.two_dvd_right_of_four_dvd {N : ℕ} {f₂ f₁ : ℤ}
    (h : IsQPPCoeffMod N f₂ f₁) (h4 : 4 ∣ N) : (2 : ℤ) ∣ f₂ :=
  (h.four_dvd h4).2

/-- Odd-prime divisor projection (`p.Prime`, `2 < p`, `p ∣ N`) from `ZMod.IsQPPCoeffMod`. -/
theorem IsQPPCoeffMod.odd_prime_dvd {N : ℕ} {f₂ f₁ : ℤ} (h : IsQPPCoeffMod N f₂ f₁)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpN : p ∣ N) :
    ¬ (p : ℤ) ∣ f₁ ∧ (p : ℤ) ∣ f₂ :=
  h.2.2 p hp hp2 hpN

/-- Non-divisibility of $f_1$ by any odd prime factor $p > 2$ of $N$ under `ZMod.IsQPPCoeffMod`. -/
theorem IsQPPCoeffMod.not_prime_dvd_left_of_odd {N : ℕ} {f₂ f₁ : ℤ}
    (h : IsQPPCoeffMod N f₂ f₁) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpN : p ∣ N) :
    ¬ (p : ℤ) ∣ f₁ :=
  (h.odd_prime_dvd hp hp2 hpN).1

/-- Divisibility of $f_2$ by any odd prime factor $p > 2$ of $N$ under `ZMod.IsQPPCoeffMod`. -/
theorem IsQPPCoeffMod.prime_dvd_right_of_odd {N : ℕ} {f₂ f₁ : ℤ}
    (h : IsQPPCoeffMod N f₂ f₁) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpN : p ∣ N) :
    (p : ℤ) ∣ f₂ :=
  (h.odd_prime_dvd hp hp2 hpN).2

/-- Under `IsQPPCoeffMod N f₂ f₁`, every prime factor $p \mid N$ divides $2 f_2$. -/
theorem IsQPPCoeffMod.prime_dvd_two_mul_right {N : ℕ} {f₂ f₁ : ℤ} (h : IsQPPCoeffMod N f₂ f₁)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) : (p : ℤ) ∣ 2 * f₂ := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact dvd_mul_right 2 f₂
  · have hlt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
    exact dvd_mul_of_dvd_right (h.prime_dvd_right_of_odd hp hlt hpN) 2

private lemma dvd_iff_of_dvd_sub {d a b : ℤ} (hd : d ∣ a - b) : d ∣ a ↔ d ∣ b :=
  ⟨fun ha ↦ by simpa using dvd_sub ha hd, fun hb ↦ by simpa using dvd_add hb hd⟩

/-- Congruence invariance of `ZMod.IsQPPCoeffMod` modulo $N$ in both $f_2$ and $f_1$. -/
theorem IsQPPCoeffMod.congr_modEq {N : ℕ} {f₂ g₂ f₁ g₁ : ℤ}
    (h₂ : f₂ ≡ g₂ [ZMOD N]) (h₁ : f₁ ≡ g₁ [ZMOD N]) :
    IsQPPCoeffMod N f₂ f₁ ↔ IsQPPCoeffMod N g₂ g₁ := by
  have hd₂ : (N : ℤ) ∣ f₂ - g₂ := h₂.symm.dvd
  have hd₁ : (N : ℤ) ∣ f₁ - g₁ := h₁.symm.dvd
  have hd_add : (N : ℤ) ∣ (f₁ + f₂) - (g₁ + g₂) := by
    simpa [add_sub_add_comm] using dvd_add hd₁ hd₂
  have h2_of_4 : 4 ∣ N → 2 ∣ N := fun h4 ↦ dvd_trans (by decide : 2 ∣ 4) h4
  rw [isQPPCoeffMod_iff, isQPPCoeffMod_iff]
  refine and_congr ?_ (and_congr ?_ (forall_congr' fun p ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun hpN ↦ ?_))
  · refine imp_congr_right fun ⟨h2, _⟩ ↦ not_congr ?_
    exact dvd_iff_of_dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr h2) hd_add)
  · refine imp_congr_right fun h4 ↦ and_congr (not_congr ?_) ?_
    · exact dvd_iff_of_dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr (h2_of_4 h4)) hd₁)
    · exact dvd_iff_of_dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr (h2_of_4 h4)) hd₂)
  · refine and_congr (not_congr ?_) ?_
    · exact dvd_iff_of_dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr hpN) hd₁)
    · exact dvd_iff_of_dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr hpN) hd₂)

/-- Congruence invariance of `ZMod.IsQPPCoeffMod` across equal integer casts in `ZMod N`. -/
theorem isQPPCoeffMod_congr_intCast {N : ℕ} {f₂ g₂ f₁ g₁ : ℤ}
    (h₂ : (f₂ : ZMod N) = (g₂ : ZMod N)) (h₁ : (f₁ : ZMod N) = (g₁ : ZMod N)) :
    IsQPPCoeffMod N f₂ f₁ ↔ IsQPPCoeffMod N g₂ g₁ :=
  IsQPPCoeffMod.congr_modEq
    ((ZMod.intCast_eq_intCast_iff f₂ g₂ N).mp h₂)
    ((ZMod.intCast_eq_intCast_iff f₁ g₁ N).mp h₁)

private lemma isPermutation_qppPoly_const_iff {N : ℕ} (f₂ f₁ f₀ : ZMod N) :
    (qppPoly f₂ f₁ f₀).IsPermutation ↔ (qppPoly f₂ f₁ 0).IsPermutation := by
  rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff]
  have hcomp : (fun x : ZMod N ↦ (qppPoly f₂ f₁ f₀).eval x) =
      (Equiv.addRight f₀) ∘ (fun x : ZMod N ↦ (qppPoly f₂ f₁ 0).eval x) := by
    ext x
    simp
  rw [hcomp]
  exact (Equiv.addRight f₀).comp_bijective _

private lemma map_intCast_qppPoly_zero (N : ℕ) (f₂ f₁ : ℤ) :
    (C f₂ * X ^ 2 + C f₁ * X : ℤ[X]).map (Int.castRingHom (ZMod N)) =
      qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0 := by
  simp [qppPoly]

private lemma isPermutation_map_zmod_of_dvd {d M : ℕ} [NeZero M] (hdM : d ∣ M) {F : ℤ[X]}
    (hM : (F.map (Int.castRingHom (ZMod M))).IsPermutation) :
    (F.map (Int.castRingHom (ZMod d))).IsPermutation := by
  have : NeZero d := ⟨fun hd0 ↦ NeZero.ne M (eq_zero_of_zero_dvd (hd0 ▸ hdM))⟩
  rw [Polynomial.isPermutation_iff_surjective]
  intro z
  obtain ⟨w, rfl⟩ := ZMod.castHom_surjective hdM z
  obtain ⟨x, hx⟩ := hM.2 w
  have hx' : (F.map (Int.castRingHom (ZMod M))).eval x = w := hx
  refine ⟨ZMod.castHom hdM (ZMod d) x, ?_⟩
  have hhom : (ZMod.castHom hdM (ZMod d)).comp (Int.castRingHom (ZMod M)) =
      Int.castRingHom (ZMod d) := Subsingleton.elim _ _
  have hcast := congrArg (ZMod.castHom hdM (ZMod d)) hx'
  rw [eval_map, Polynomial.hom_eval₂, hhom] at hcast
  dsimp only
  rwa [eval_map]

private lemma isPermutation_qppPoly_prime_pow_of_not_dvd_of_dvd {p k : ℕ} (hp : p.Prime)
    {f₂ f₁ : ℤ} (hf₁ : ¬ (p : ℤ) ∣ f₁) (hf₂ : (p : ℤ) ∣ f₂) :
    (qppPoly (f₂ : ZMod (p ^ k)) (f₁ : ZMod (p ^ k)) 0).IsPermutation := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [Polynomial.isPermutation_iff_injective]
  obtain ⟨c, rfl⟩ := hf₂
  have hndvd : ¬ p ∣ f₁.natAbs := fun hd ↦
    hf₁ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  have hcop : Nat.Coprime f₁.natAbs (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hu₁ : IsUnit (f₁ : ZMod (p ^ k)) := by
    rw [Int.isUnit_intCast_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact hcop
  intro x y hxy
  have hxy' : (qppPoly ((p * c : ℤ) : ZMod (p ^ k)) (f₁ : ZMod (p ^ k)) 0).eval x =
      (qppPoly ((p * c : ℤ) : ZMod (p ^ k)) (f₁ : ZMod (p ^ k)) 0).eval y := hxy
  simp only [eval_qppPoly, add_zero, Int.cast_mul, Int.cast_natCast] at hxy'
  have hprod : (x - y) * ((p : ZMod (p ^ k)) * ((c : ZMod (p ^ k)) * (x + y)) +
      (f₁ : ZMod (p ^ k))) = 0 := by
    linear_combination hxy'
  have hunit : IsUnit ((p : ZMod (p ^ k)) * ((c : ZMod (p ^ k)) * (x + y)) +
      (f₁ : ZMod (p ^ k))) :=
    ZMod.isUnit_natCast_mul_add hu₁
  exact sub_eq_zero.mp (hunit.mul_left_eq_zero.mp (mul_comm (x - y) _ ▸ hprod))

private lemma isPermutation_qppPoly_two_nec {f₂ f₁ : ℤ}
    (h : (qppPoly (f₂ : ZMod 2) (f₁ : ZMod 2) 0).IsPermutation) :
    ¬ (2 : ℤ) ∣ (f₁ + f₂) := by
  intro hdvd
  have hcast : ((f₁ + f₂ : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (f₁ + f₂) 2).mpr hdvd
  have heval : (qppPoly (f₂ : ZMod 2) (f₁ : ZMod 2) 0).eval 1 =
      (qppPoly (f₂ : ZMod 2) (f₁ : ZMod 2) 0).eval 0 := by
    simp only [eval_qppPoly, mul_one, add_zero, sq, mul_zero]
    rw [add_comm]
    exact_mod_cast hcast
  exact absurd (h.1 heval) (by decide)

private lemma isPermutation_qppPoly_four_nec {f₂ f₁ : ℤ}
    (h4 : (qppPoly (f₂ : ZMod 4) (f₁ : ZMod 4) 0).IsPermutation)
    (h2 : (qppPoly (f₂ : ZMod 2) (f₁ : ZMod 2) 0).IsPermutation) :
    ¬ (2 : ℤ) ∣ f₁ ∧ (2 : ℤ) ∣ f₂ := by
  have hn2f₁ : ¬ (2 : ℤ) ∣ f₁ := by
    intro ⟨c, hc⟩
    have heval : (qppPoly (f₂ : ZMod 4) (f₁ : ZMod 4) 0).eval 2 =
        (qppPoly (f₂ : ZMod 4) (f₁ : ZMod 4) 0).eval 0 := by
      rw [hc]
      simp only [eval_qppPoly, add_zero, Int.cast_mul, Int.cast_ofNat, mul_zero]
      have h4zero : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
      calc (f₂ : ZMod 4) * (2 : ZMod 4) ^ 2 + 2 * (c : ZMod 4) * 2
          = ((f₂ : ZMod 4) + (c : ZMod 4)) * ((4 : ℕ) : ZMod 4) := by push_cast; ring
        _ = 0 := by rw [h4zero, mul_zero]
    exact absurd (h4.1 heval) (by decide)
  have hn2add : ¬ (2 : ℤ) ∣ (f₁ + f₂) := isPermutation_qppPoly_two_nec h2
  refine ⟨hn2f₁, ?_⟩
  omega

private lemma isPermutation_qppPoly_odd_prime_nec {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {f₂ f₁ : ℤ} (h : (qppPoly (f₂ : ZMod p) (f₁ : ZMod p) 0).IsPermutation) :
    ¬ (p : ℤ) ∣ f₁ ∧ (p : ℤ) ∣ f₂ := by
  have : Fact p.Prime := ⟨hp⟩
  set a : ZMod p := (f₂ : ZMod p)
  set b : ZMod p := (f₁ : ZMod p)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hp2
  have ha0 : a = 0 := by
    by_contra ha
    by_cases hb : b = 0
    · have heq : (qppPoly a b 0).eval 1 = (qppPoly a b 0).eval (-1) := by
        simp [hb]
      have h1m1 : (1 : ZMod p) = -1 := h.1 heq
      exact h2ne0 (by linear_combination h1m1)
    · have hxne : -b * a⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hb) (inv_ne_zero ha)
      have heq : (qppPoly a b 0).eval (-b * a⁻¹) = (qppPoly a b 0).eval 0 := by
        simp only [eval_qppPoly, add_zero, sq, mul_zero]
        field_simp [ha]
        ring
      exact hxne (h.1 heq)
  have hb0 : b ≠ 0 := by
    intro hb
    have heq : (qppPoly a b 0).eval 1 = (qppPoly a b 0).eval 0 := by
      simp [ha0, hb]
    exact one_ne_zero (h.1 heq)
  exact ⟨by rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd],
    (ZMod.intCast_zmod_eq_zero_iff_dvd f₂ p).mp ha0⟩

private lemma pi_bijective_of_coord {ι : Type*} {A : ι → Type*} {φ : ∀ i, A i → A i}
    (h : ∀ i, Function.Bijective (φ i)) :
    Function.Bijective (fun (y : ∀ i, A i) i ↦ φ i (y i)) := by
  refine ⟨fun y₁ y₂ heq ↦ funext fun i ↦ (h i).1 (congrFun heq i), fun z ↦ ?_⟩
  choose x hx using fun i ↦ (h i).2 (z i)
  exact ⟨x, funext hx⟩

/-- **Takeshita–Trifina QPP coefficient theorem** (integer-cast form): for $N \neq 0$, the
polynomial $f_2 X^2 + f_1 X + f_0 \pmod N$ is a permutation polynomial of $\mathbb{Z}/N\mathbb{Z}$
if and only if $(f_2, f_1)$ satisfies `ZMod.IsQPPCoeffMod N f₂ f₁`. -/
theorem isPermutation_qppPoly_intCast_iff {N : ℕ} [NeZero N] (f₂ f₁ f₀ : ℤ) :
    (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation ↔
      IsQPPCoeffMod N f₂ f₁ := by
  rw [isPermutation_qppPoly_const_iff]
  let F : ℤ[X] := C f₂ * X ^ 2 + C f₁ * X
  refine ⟨fun hperm ↦ ?_, fun hcoeff ↦ ?_⟩
  · have hF : (F.map (Int.castRingHom (ZMod N))).IsPermutation := by
      rwa [map_intCast_qppPoly_zero]
    refine ⟨fun ⟨h2, _⟩ ↦ ?_, fun h4 ↦ ?_, fun p hp hp2 hpN ↦ ?_⟩
    · have hperm2 := isPermutation_map_zmod_of_dvd h2 hF
      rw [map_intCast_qppPoly_zero] at hperm2
      exact isPermutation_qppPoly_two_nec hperm2
    · have hperm4 := isPermutation_map_zmod_of_dvd h4 hF
      have hperm2 := isPermutation_map_zmod_of_dvd (dvd_trans (by decide : 2 ∣ 4) h4) hF
      rw [map_intCast_qppPoly_zero] at hperm4 hperm2
      exact isPermutation_qppPoly_four_nec hperm4 hperm2
    · have hpermp := isPermutation_map_zmod_of_dvd hpN hF
      rw [map_intCast_qppPoly_zero] at hpermp
      exact isPermutation_qppPoly_odd_prime_nec hp hp2 hpermp
  · classical
    let e := ZMod.equivPi N (NeZero.ne N)
    let φ : ∀ p : N.primeFactors,
        ZMod ((p : ℕ) ^ N.factorization p) → ZMod ((p : ℕ) ^ N.factorization p) :=
      fun p y ↦ (qppPoly (f₂ : ZMod ((p : ℕ) ^ N.factorization p))
        (f₁ : ZMod ((p : ℕ) ^ N.factorization p)) 0).eval y
    have hcoord_eq : ∀ x : ZMod N, ∀ p : N.primeFactors,
        e ((qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval x) p = φ p (e x p) := by
      intro x p
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      have he_int : ∀ m : ℤ, e (m : ZMod N) p = (m : ZMod ((p : ℕ) ^ N.factorization p)) :=
        fun m ↦ by simp [e]
      simp only [φ, eval_qppPoly, add_zero]
      rw [← Int.cast_pow, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, he_int, he_int]
      push_cast
      rfl
    have hcoord_bij : ∀ p : N.primeFactors, Function.Bijective (φ p) := by
      intro ⟨p, hp_mem⟩
      rw [← Polynomial.isPermutation_iff]
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
      have hk1 : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd (NeZero.ne N) hpN
      rcases eq_or_ne p 2 with rfl | hp2
      · rcases eq_or_lt_of_le hk1 with hk_eq | hk_gt
        · have hn4 : ¬ 4 ∣ N := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl,
              Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne N)]
            omega
          have hodd := hcoeff.not_two_dvd_add hpN hn4
          rw [← hk_eq, pow_one]
          rw [Polynomial.isPermutation_iff]
          have hlin : (fun y : ZMod 2 ↦ (qppPoly (f₂ : ZMod 2) (f₁ : ZMod 2) 0).eval y) =
              fun y : ZMod 2 ↦ (((f₁ + f₂ : ℤ) : ZMod 2)) * y := by
            ext y
            have hy : y = 0 ∨ y = 1 := by
              have hlt : y.val < 2 := ZMod.val_lt y
              have hval := ZMod.natCast_zmod_val y
              rcases heq : y.val with _ | _ | _
              · exact Or.inl (by simpa [heq] using hval.symm)
              · exact Or.inr (by simpa [heq] using hval.symm)
              · omega
            rcases hy with rfl | rfl <;>
              · rw [eval_qppPoly]
                push_cast
                ring
          rw [hlin]
          have hne0 : ((f₁ + f₂ : ℤ) : ZMod 2) ≠ 0 := by
            rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact (IsUnit.mk0 _ hne0).isPermutation_C_mul_X |>.imp (by simp) (by simp)
        · have h4 : 4 ∣ N := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl,
              Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne N)]
            omega
          exact isPermutation_qppPoly_prime_pow_of_not_dvd_of_dvd Nat.prime_two
            (hcoeff.not_two_dvd_left_of_four_dvd h4) (hcoeff.two_dvd_right_of_four_dvd h4)
      · have hlt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
        exact isPermutation_qppPoly_prime_pow_of_not_dvd_of_dvd hp
          (hcoeff.not_prime_dvd_left_of_odd hp hlt hpN)
          (hcoeff.prime_dvd_right_of_odd hp hlt hpN)
    rw [Polynomial.isPermutation_iff]
    have hconj : (fun x : ZMod N ↦ (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) 0).eval x) =
        e.symm ∘ (fun y p ↦ φ p (y p)) ∘ e := by
      ext x
      apply e.injective
      rw [Function.comp_apply, Function.comp_apply, RingEquiv.apply_symm_apply]
      exact funext (hcoord_eq x)
    rw [hconj]
    exact e.symm.bijective.comp ((pi_bijective_of_coord hcoord_bij).comp e.bijective)

/-- **Takeshita–Trifina QPP coefficient theorem** (`ZMod N` form): for $N \neq 0$,
`qppPoly f₂ f₁ f₀` permutes `ZMod N` if and only if the canonical lifts `(f₂.val : ℤ)` and
`(f₁.val : ℤ)` satisfy `ZMod.IsQPPCoeffMod N`. -/
theorem isPermutation_qppPoly_iff {N : ℕ} [NeZero N] (f₂ f₁ f₀ : ZMod N) :
    (qppPoly f₂ f₁ f₀).IsPermutation ↔ IsQPPCoeffMod N (f₂.val : ℤ) (f₁.val : ℤ) := by
  have hcast : ∀ a : ZMod N, ((a.val : ℤ) : ZMod N) = a := fun a ↦ by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simpa only [hcast] using
    isPermutation_qppPoly_intCast_iff (N := N) (f₂.val : ℤ) (f₁.val : ℤ) (f₀.val : ℤ)

/-- Exact-degree quadratic permutation polynomial characterization for integer-cast coefficients
modulo $N \neq 0$. -/
theorem isQuadraticPermPoly_qppPoly_intCast_iff {N : ℕ} [NeZero N] (f₂ f₁ f₀ : ℤ) :
    IsQuadraticPermPoly (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)) ↔
      ¬ (N : ℤ) ∣ f₂ ∧ IsQPPCoeffMod N f₂ f₁ := by
  rw [isQuadraticPermPoly_qppPoly_iff, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd,
    isPermutation_qppPoly_intCast_iff]

/-- Characterization of `ZMod.IsQuadraticPermPoly` on `qppPoly f₂ f₁ f₀` via $f_2 \neq 0$ and
`ZMod.IsQPPCoeffMod` for $N \neq 0$. -/
theorem isQuadraticPermPoly_qppPoly_iff_isQPPCoeffMod {N : ℕ} [NeZero N] (f₂ f₁ f₀ : ZMod N) :
    IsQuadraticPermPoly (qppPoly f₂ f₁ f₀) ↔
      f₂ ≠ 0 ∧ IsQPPCoeffMod N (f₂.val : ℤ) (f₁.val : ℤ) := by
  rw [isQuadraticPermPoly_qppPoly_iff, isPermutation_qppPoly_iff]

/-- The canonical coefficient lifts of any QPP over `ZMod N` ($N \neq 0$) satisfy
`ZMod.IsQPPCoeffMod N`. -/
theorem IsQuadraticPermPoly.isQPPCoeffMod_val {N : ℕ} [NeZero N] {f : (ZMod N)[X]}
    (hf : IsQuadraticPermPoly f) :
    IsQPPCoeffMod N ((f.coeff 2).val : ℤ) ((f.coeff 1).val : ℤ) := by
  have hf' : IsQuadraticPermPoly (qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)) :=
    hf.eq_qppPoly ▸ hf
  exact ((isQuadraticPermPoly_qppPoly_iff_isQPPCoeffMod _ _ _).mp hf').2

/-- Modulo $2$, $X^2 \in (\mathbb{Z}/2\mathbb{Z})[X]$ is a quadratic permutation polynomial,
showing that the hypothesis $2 < p$ in `ZMod.not_exists_isQuadraticPermPoly_of_odd_prime` is
sharp. -/
theorem isQuadraticPermPoly_X_sq_two : IsQuadraticPermPoly (X ^ 2 : (ZMod 2)[X]) := by
  have hrew : (X ^ 2 : (ZMod 2)[X]) = qppPoly (1 : ℤ) (0 : ℤ) (0 : ℤ) := by
    simp [qppPoly]
  rw [hrew, isQuadraticPermPoly_qppPoly_intCast_iff]
  refine ⟨by omega, ?_⟩
  rw [isQPPCoeffMod_iff]
  refine ⟨fun _ ↦ by omega, fun h4 ↦ absurd h4 (by decide), fun p hp hp2 hp2dvd ↦ ?_⟩
  have hle := Nat.le_of_dvd (by omega) hp2dvd
  omega

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for any odd prime $p > 2$, no quadratic permutation polynomial
exists. -/
theorem not_exists_isQuadraticPermPoly_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ ∃ f : (ZMod p)[X], IsQuadraticPermPoly f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rintro ⟨f, hf⟩
  have hdvd : (p : ℤ) ∣ ((f.coeff 2).val : ℤ) :=
    hf.isQPPCoeffMod_val.prime_dvd_right_of_odd hp hp2 dvd_rfl
  have hzero : (f.coeff 2 : ZMod p) = 0 := by
    rw [← ZMod.natCast_zmod_val (f.coeff 2), ← Int.cast_natCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  exact hf.coeff_two_ne_zero hzero

private lemma exists_pair_cube_add_mul_eq_seven (m : ZMod 7) :
    ∃ x y : ZMod 7, x ≠ y ∧ x ^ 3 + m * x = y ^ 3 + m * y := by
  fin_cases m
  · exact ⟨1, 2, by decide, by decide⟩
  · exact ⟨1, 3, by decide, by decide⟩
  · exact ⟨2, 3, by decide, by decide⟩
  · exact ⟨2, 0, by decide, by decide⟩
  · exact ⟨2, 6, by decide, by decide⟩
  · exact ⟨3, 0, by decide, by decide⟩
  · exact ⟨1, 0, by decide, by decide⟩

/-- Over $\mathbb{Z}/7\mathbb{Z}$, no cubic permutation polynomial exists. -/
theorem not_exists_isCubicPermPoly_seven : ¬ ∃ f : (ZMod 7)[X], IsCubicPermPoly f := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rintro ⟨f, hf⟩
  have hf_eq := hf.eq_cppPoly
  set a : ZMod 7 := f.coeff 3
  set b : ZMod 7 := f.coeff 2
  set c : ZMod 7 := f.coeff 1
  set d : ZMod 7 := f.coeff 0
  have hcpp : IsCubicPermPoly (cppPoly a b c d) := hf_eq ▸ hf
  obtain ⟨ha, hperm⟩ := isCubicPermPoly_cppPoly_iff.mp hcpp
  let s : ZMod 7 := -b * (3 * a)⁻¹
  let m : ZMod 7 := a⁻¹ * (3 * a * s ^ 2 + 2 * b * s + c)
  have h3as : 3 * a * s + b = 0 := by
    dsimp only [s]
    field_simp [h3, ha]
    ring
  have hdepress : ∀ x : ZMod 7,
      a⁻¹ * ((cppPoly a b c d).eval (x + s) - (cppPoly a b c d).eval s) = x ^ 3 + m * x := by
    intro x
    simp only [eval_cppPoly, m]
    have hdiff : a * (x + s) ^ 3 + b * (x + s) ^ 2 + c * (x + s) + d -
        (a * s ^ 3 + b * s ^ 2 + c * s + d) =
        a * x ^ 3 + (3 * a * s + b) * x ^ 2 + (3 * a * s ^ 2 + 2 * b * s + c) * x := by ring
    rw [hdiff, h3as, zero_mul, add_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul,
      ← mul_assoc]
  obtain ⟨x, y, hxy, hval⟩ := exists_pair_cube_add_mul_eq_seven m
  have heval_eq : (cppPoly a b c d).eval (x + s) = (cppPoly a b c d).eval (y + s) := by
    have h1 := (hdepress x).trans (hval.trans (hdepress y).symm)
    have h2 := mul_left_cancel₀ (inv_ne_zero ha) h1
    exact sub_left_inj.mp h2
  exact hxy (add_right_cancel (hperm.1 heval_eq))

end QPPCoeffCharacterization

section IrreducibleQPP

variable {N : ℕ}

/-- A polynomial $f \in (\mathbb{Z}/N\mathbb{Z})[X]$ is an *irreducible quadratic permutation
polynomial* if $f$ is a quadratic permutation polynomial whose evaluation permutation cannot be
obtained from any linear permutation polynomial modulo $N$. -/
def IsIrreducibleQPP (f : (ZMod N)[X]) : Prop :=
  IsQuadraticPermPoly f ∧
    ¬ ∃ a₁ a₀ : ZMod N, (lppPoly a₁ a₀).IsPermutation ∧
      ∀ k : ZMod N, f.eval k = (lppPoly a₁ a₀).eval k

/-- Definitional formula for `ZMod.IsIrreducibleQPP`. -/
theorem isIrreducibleQPP_def (f : (ZMod N)[X]) :
    IsIrreducibleQPP f =
      (IsQuadraticPermPoly f ∧
        ¬ ∃ a₁ a₀ : ZMod N, (lppPoly a₁ a₀).IsPermutation ∧
          ∀ k : ZMod N, f.eval k = (lppPoly a₁ a₀).eval k) :=
  rfl

/-- Equivalence characterization of `ZMod.IsIrreducibleQPP`. -/
@[grind =]
theorem isIrreducibleQPP_iff {f : (ZMod N)[X]} :
    IsIrreducibleQPP f ↔
      IsQuadraticPermPoly f ∧
        ¬ ∃ a₁ a₀ : ZMod N, (lppPoly a₁ a₀).IsPermutation ∧
          ∀ k : ZMod N, f.eval k = (lppPoly a₁ a₀).eval k :=
  Iff.rfl

/-- Projection from `ZMod.IsIrreducibleQPP` to `ZMod.IsQuadraticPermPoly`. -/
theorem IsIrreducibleQPP.isQuadraticPermPoly {f : (ZMod N)[X]} (hf : IsIrreducibleQPP f) :
    IsQuadraticPermPoly f :=
  hf.1

/-- Projection from `ZMod.IsIrreducibleQPP` to `Polynomial.IsPermutation`. -/
theorem IsIrreducibleQPP.isPermutation {f : (ZMod N)[X]} (hf : IsIrreducibleQPP f) :
    f.IsPermutation :=
  hf.1.2

/-- Equivalence characterization of `ZMod.IsIrreducibleQPP` omitting the redundant
`(lppPoly a₁ a₀).IsPermutation` clause. -/
theorem isIrreducibleQPP_iff_not_exists_lppPoly_eval_eq {f : (ZMod N)[X]} :
    IsIrreducibleQPP f ↔
      IsQuadraticPermPoly f ∧
        ¬ ∃ a₁ a₀ : ZMod N, ∀ k : ZMod N, f.eval k = (lppPoly a₁ a₀).eval k := by
  rw [isIrreducibleQPP_iff]
  refine and_congr_right fun hf ↦ not_congr ⟨fun ⟨a₁, a₀, _, heq⟩ ↦ ⟨a₁, a₀, heq⟩,
    fun ⟨a₁, a₀, heq⟩ ↦ ⟨a₁, a₀, ?_, heq⟩⟩
  rw [Polynomial.isPermutation_iff]
  have hfn : (fun k : ZMod N ↦ (lppPoly a₁ a₀).eval k) = fun k ↦ f.eval k :=
    funext fun k ↦ (heq k).symm
  rw [hfn]
  exact hf.2

/-- Algebraic form of **Takeshita's irreducibility criterion**: `qppPoly f₂ f₁ f₀` is an
irreducible QPP if and only if it is a permutation polynomial and $2 f_2 \neq 0$ in `ZMod N`. -/
theorem isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero (f₂ f₁ f₀ : ZMod N) :
    IsIrreducibleQPP (qppPoly f₂ f₁ f₀) ↔
      (qppPoly f₂ f₁ f₀).IsPermutation ∧ (2 * f₂ : ZMod N) ≠ 0 := by
  rw [isIrreducibleQPP_iff_not_exists_lppPoly_eval_eq, isQuadraticPermPoly_qppPoly_iff]
  refine ⟨fun ⟨⟨_, hperm⟩, hnot⟩ ↦ ⟨hperm, fun h2z ↦ hnot ?_⟩,
    fun ⟨hperm, h2ne⟩ ↦ ⟨⟨fun hf₂0 ↦ h2ne (by simp [hf₂0]), hperm⟩, ?_⟩⟩
  · refine ⟨f₂ + f₁, f₀, fun k ↦ ?_⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
    obtain ⟨m, hm⟩ : Even (n * (n - 1)) := by
      rcases Int.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r - 1), by ring⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
    have hsq : (n : ZMod N) ^ 2 - (n : ZMod N) = 2 * (m : ZMod N) := by
      have hm' : n ^ 2 - n = 2 * m := by linear_combination hm
      simpa using congrArg (Int.cast : ℤ → ZMod N) hm'
    simp only [eval_qppPoly, eval_lppPoly]
    calc f₂ * (n : ZMod N) ^ 2 + f₁ * (n : ZMod N) + f₀
        = f₂ * ((n : ZMod N) ^ 2 - (n : ZMod N)) + (f₂ + f₁) * (n : ZMod N) + f₀ := by ring
      _ = (2 * f₂) * (m : ZMod N) + (f₂ + f₁) * (n : ZMod N) + f₀ := by rw [hsq]; ring
      _ = (f₂ + f₁) * (n : ZMod N) + f₀ := by rw [h2z, zero_mul, zero_add]
  · rintro ⟨a₁, a₀, heq⟩
    have h0 := heq 0
    have h1 := heq 1
    have hm1 := heq (-1)
    simp only [eval_qppPoly, eval_lppPoly] at h0 h1 hm1
    exact h2ne (by linear_combination h1 + hm1 - 2 * h0)

/-- **Takeshita's irreducibility criterion**: for $N \neq 0$, `qppPoly f₂ f₁ f₀` is an irreducible
QPP on $\mathbb{Z}/N\mathbb{Z}$ if and only if it is a permutation polynomial and
$\gcd(N, 2 f_2) < N$. -/
theorem isIrreducibleQPP_qppPoly_iff [NeZero N] (f₂ f₁ f₀ : ZMod N) :
    IsIrreducibleQPP (qppPoly f₂ f₁ f₀) ↔
      (qppPoly f₂ f₁ f₀).IsPermutation ∧ Nat.gcd N (2 * f₂.val) < N := by
  rw [isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero]
  refine and_congr_right fun _ ↦ ?_
  have hle : Nat.gcd N (2 * f₂.val) ≤ N :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.gcd_dvd_left N (2 * f₂.val))
  have hcast : (2 * f₂ : ZMod N) = ((2 * f₂.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [hcast, Ne, ZMod.natCast_eq_zero_iff, ← Nat.gcd_eq_left_iff_dvd]
  omega

/-- Integer-cast coefficient criterion for `ZMod.IsIrreducibleQPP` modulo $N \neq 0$. -/
theorem isIrreducibleQPP_qppPoly_intCast_iff [NeZero N] (f₂ f₁ f₀ : ℤ) :
    IsIrreducibleQPP (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)) ↔
      IsQPPCoeffMod N f₂ f₁ ∧ ¬ (N : ℤ) ∣ 2 * f₂ := by
  rw [isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero, isPermutation_qppPoly_intCast_iff,
    show (2 * (f₂ : ZMod N) : ZMod N) = ((2 * f₂ : ℤ) : ZMod N) by push_cast; rfl,
    Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Trifina's existence criterion for irreducible QPPs**: for $N \neq 0$, there exists an
irreducible QPP over $\mathbb{Z}/N\mathbb{Z}$ if and only if $8 \mid N$ or $p^2 \mid N$ for some
odd prime $p > 2$. -/
theorem exists_isIrreducibleQPP_iff [NeZero N] :
    (∃ f : (ZMod N)[X], IsIrreducibleQPP f) ↔
      8 ∣ N ∨ ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ^ 2 ∣ N := by
  have hN0 : N ≠ 0 := NeZero.ne N
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · by_contra! hno
    obtain ⟨hn8, hnodd⟩ := hno
    have hf_eq := hf.1.eq_qppPoly
    have hirr : IsIrreducibleQPP (qppPoly (f.coeff 2) (f.coeff 1) (f.coeff 0)) := hf_eq ▸ hf
    obtain ⟨hperm, h2ne⟩ := (isIrreducibleQPP_qppPoly_iff_two_mul_ne_zero _ _ _).mp hirr
    have hcoeff : IsQPPCoeffMod N ((f.coeff 2).val : ℤ) ((f.coeff 1).val : ℤ) :=
      (isPermutation_qppPoly_iff _ _ _).mp hperm
    have hN_dvd : N ∣ 2 * (f.coeff 2).val := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hpk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact one_dvd _
      rcases eq_or_ne p 2 with rfl | hp2
      · rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
        · exact dvd_mul_right 2 _
        · have h2f₂ : 2 ∣ (f.coeff 2).val :=
            Int.natCast_dvd_natCast.mp (hcoeff.two_dvd_right_of_four_dvd hpk)
          exact mul_dvd_mul_left 2 h2f₂
        · exact absurd (dvd_trans (pow_dvd_pow 2 hk3) hpk) hn8
      · have hlt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
        rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
        · rw [pow_one] at hpk ⊢
          have hpf₂ : p ∣ (f.coeff 2).val :=
            Int.natCast_dvd_natCast.mp (hcoeff.prime_dvd_right_of_odd hp hlt hpk)
          exact dvd_mul_of_dvd_right hpf₂ 2
        · exact absurd (dvd_trans (pow_dvd_pow p hk2) hpk) (hnodd p hp hlt)
    have hzero : (2 * f.coeff 2 : ZMod N) = 0 := by
      rw [show (2 * f.coeff 2 : ZMod N) = ((2 * (f.coeff 2).val : ℕ) : ZMod N) by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hN_dvd
    exact h2ne hzero
  · classical
    let oddPrimes : Finset ℕ := N.primeFactors.filter (2 < ·)
    let P : ℕ := ∏ q ∈ oddPrimes, q
    refine ⟨qppPoly ((2 * (P : ℤ) : ℤ) : ZMod N) (1 : ℤ) (0 : ℤ), ?_⟩
    rw [isIrreducibleQPP_qppPoly_intCast_iff]
    refine ⟨?_, ?_⟩
    · rw [isQPPCoeffMod_iff]
      refine ⟨fun _ ↦ by omega, fun _ ↦ ⟨by omega, ⟨P, rfl⟩⟩, fun q hq hq2 hqN ↦ ⟨?_, ?_⟩⟩
      · intro hq1
        have : (q : ℤ) ≤ 1 := Int.le_of_dvd one_pos hq1
        omega
      · have hq_mem : q ∈ oddPrimes :=
          mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqN, hN0⟩, hq2⟩
        have hqP : q ∣ P := dvd_prod_of_mem _ hq_mem
        exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqP) 2
    · intro hNdvd
      have hNdvd_nat : N ∣ 4 * P := by
        have hrew : (2 : ℤ) * (2 * (P : ℤ)) = ((4 * P : ℕ) : ℤ) := by push_cast; ring
        rw [hrew, Int.natCast_dvd_natCast] at hNdvd
        exact hNdvd
      rcases hcond with h8 | ⟨p, hp, hp2, hp2N⟩
      · have h8_4P : 8 ∣ 4 * P := dvd_trans h8 hNdvd_nat
        have h2P : 2 ∣ P := by omega
        obtain ⟨q, hq_mem, h2q⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h2P
        have hq : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq_mem).1
        have hq2 : 2 < q := (mem_filter.mp hq_mem).2
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
        omega
      · have hp2_4P : p ^ 2 ∣ 4 * P := dvd_trans hp2N hNdvd_nat
        have hcop_p4 : Nat.Coprime (p ^ 2) 4 := by
          have hp_odd : Nat.Coprime p 2 :=
            (Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp2)
          simpa using hp_odd.pow 2 2
        have hp2_P : p ^ 2 ∣ P := hcop_p4.dvd_of_dvd_mul_left hp2_4P
        have hp_mem : p ∈ oddPrimes :=
          mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by decide)) hp2N,
            hN0⟩, hp2⟩
        have hP_split : P = p * ∏ q ∈ oddPrimes.erase p, q :=
          (mul_prod_erase oddPrimes id hp_mem).symm
        rw [sq, hP_split, mul_dvd_mul_iff_left hp.ne_zero] at hp2_P
        obtain ⟨q, hq_er, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp2_P
        have hq : q.Prime :=
          Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_of_mem_erase hq_er)).1
        exact (mem_erase.mp hq_er).1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq).symm

/-- **Trifina's non-existence criterion for irreducible QPPs**: for $N \neq 0$, there exists no
irreducible QPP over $\mathbb{Z}/N\mathbb{Z}$ if and only if $8 \nmid N$ and $p^2 \nmid N$ for
every odd prime $p > 2$. -/
theorem not_exists_isIrreducibleQPP_iff [NeZero N] :
    (¬ ∃ f : (ZMod N)[X], IsIrreducibleQPP f) ↔
      ¬ 8 ∣ N ∧ ∀ p : ℕ, p.Prime → 2 < p → ¬ p ^ 2 ∣ N := by
  rw [exists_isIrreducibleQPP_iff]
  push Not
  rfl

end IrreducibleQPP

end ZMod
