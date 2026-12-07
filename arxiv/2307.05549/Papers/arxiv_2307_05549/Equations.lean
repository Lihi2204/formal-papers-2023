module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Characterization of solutions of refined Fermat-type functional equations in $ \mathbb{C}^n
   $", arXiv:2307.05549, https://arxiv.org/abs/2307.05549. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fermat-Type Functional Equations, Linear Forms, and Algebraic Factorizations

This module defines the five Fermat-type difference, partial differential-difference, and
quadratic trinomial functional equations on $\mathbb{C}^n$ studied in `arXiv:2307.05549v1`,
together with homogeneous linear multivariate polynomial forms, shift-difference decomposition
helpers, and quadratic/trinomial algebraic factorization and inversion identities.

## Main declarations

* `Papers.arxiv_2307_05549.SatisfiesEq31`: the Fermat-type difference equation (2.2).
* `Papers.arxiv_2307_05549.SatisfiesEq32`: the Fermat-type partial differential-difference
  equation (2.3).
* `Papers.arxiv_2307_05549.SatisfiesEq33`: the quadratic trinomial difference equation (2.4).
* `Papers.arxiv_2307_05549.SatisfiesEq36`: the linear-exponential difference equation (3.1)
  arising in the degenerate discriminant case $\omega^2 = ab$.
* `Papers.arxiv_2307_05549.SatisfiesEq37`: the binomial difference equation (3.2)
  arising when $\omega = 0$, together with `satisfiesEq37_iff_satisfiesEq33_zero`.
* `Papers.arxiv_2307_05549.linForm`: homogeneous linear polynomial `∑ i, C (α i) * X i` with
  evaluation, shift, linearity, and partial-derivative APIs.
* `Papers.arxiv_2307_05549.exists_linForm_add_isShiftInvariant_of_forall_eval_sub_eq_const`,
  `Papers.arxiv_2307_05549.exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const`,
  `Papers.arxiv_2307_05549.exists_linForm_add_aeval_fin_two_of_forall_eval_sub_eq_const`,
  `Papers.arxiv_2307_05549.eq_C_of_shiftAlgEquiv_add_eq_C`: shift-difference and shift-sum
  decompositions for polynomials in `MvPolynomial (Fin n) ℂ`.
* `Papers.arxiv_2307_05549.trinomial_factor_of_roots`,
  `Papers.arxiv_2307_05549.trinomial_solve_FG`,
  `Papers.arxiv_2307_05549.binomial_factor_of_sq`,
  `Papers.arxiv_2307_05549.binomial_solve_UV`: quadratic and trinomial factorization and linear
  recovery identities.

## Source correspondence

In `main.tex` (`arXiv:2307.05549v1`):

* Equation (2.2): `SatisfiesEq31`.
* Equation (2.3): `SatisfiesEq32`.
* Equation (2.4): `SatisfiesEq33`.
* Equation (3.1): `SatisfiesEq36`.
* Equation (3.2): `SatisfiesEq37`.
* Section 4 shift-difference decompositions and quadratic/trinomial factorizations:
  `linForm`, `exists_linForm_add_isShiftInvariant_of_forall_eval_sub_eq_const`,
  `exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const`,
  `exists_linForm_add_aeval_fin_two_of_forall_eval_sub_eq_const`, `eq_C_of_shiftAlgEquiv_add_eq_C`,
  `trinomial_factor_of_roots`, `trinomial_solve_FG`, `binomial_factor_of_sq`,
  `binomial_solve_UV`.
-/

public section

namespace Papers.arxiv_2307_05549

open MvPolynomial

/-! ### Compiled functional equations -/

/-- Predicate asserting that `f : (Fin n → ℂ) → ℂ` satisfies the Fermat-type difference equation
`a * (f z) ^ 2 + b * (eval z P) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2 = eval z Q * exp (eval z g)`
for all `z : Fin n → ℂ`. -/
def SatisfiesEq31 (n : ℕ) (a b a₁ a₀ : ℂ) (c : Fin n → ℂ) (P Q g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ z : Fin n → ℂ,
    a * (f z) ^ 2 + b * (eval z P) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2 =
      eval z Q * Complex.exp (eval z g)

theorem satisfiesEq31_def (n : ℕ) (a b a₁ a₀ : ℂ) (c : Fin n → ℂ) (P Q g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq31 n a b a₁ a₀ c P Q g f ↔
      ∀ z : Fin n → ℂ,
        a * (f z) ^ 2 + b * (eval z P) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2 =
          eval z Q * Complex.exp (eval z g) := by
  rfl

@[simp, grind =] theorem satisfiesEq31_iff (n : ℕ) (a b a₁ a₀ : ℂ) (c : Fin n → ℂ)
    (P Q g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq31 n a b a₁ a₀ c P Q g f ↔
      ∀ z : Fin n → ℂ,
        a * (f z) ^ 2 + b * (eval z P) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2 =
          eval z Q * Complex.exp (eval z g) := by
  rfl

theorem SatisfiesEq31.apply {n : ℕ} {a b a₁ a₀ : ℂ} {c : Fin n → ℂ}
    {P Q g : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : SatisfiesEq31 n a b a₁ a₀ c P Q g f) (z : Fin n → ℂ) :
    a * (f z) ^ 2 + b * (eval z P) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2 =
      eval z Q * Complex.exp (eval z g) :=
  hf z

/-- Predicate asserting that `f : (Fin n → ℂ) → ℂ` satisfies the Fermat-type partial
differential-difference equation
`a * (f (z + c)) ^ 2 + b * (eval z P) ^ 2 * (TauCeti.partialDeriv i f z) ^ 2 =`
`eval z Q * exp (eval z g)` for all `z : Fin n → ℂ`. -/
def SatisfiesEq32 (n : ℕ) (i : Fin n) (a b : ℂ) (c : Fin n → ℂ) (P Q g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ z : Fin n → ℂ,
    a * (f (z + c)) ^ 2 + b * (eval z P) ^ 2 * (TauCeti.partialDeriv i f z) ^ 2 =
      eval z Q * Complex.exp (eval z g)

theorem satisfiesEq32_def (n : ℕ) (i : Fin n) (a b : ℂ) (c : Fin n → ℂ)
    (P Q g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq32 n i a b c P Q g f ↔
      ∀ z : Fin n → ℂ,
        a * (f (z + c)) ^ 2 + b * (eval z P) ^ 2 * (TauCeti.partialDeriv i f z) ^ 2 =
          eval z Q * Complex.exp (eval z g) := by
  rfl

@[simp, grind =] theorem satisfiesEq32_iff (n : ℕ) (i : Fin n) (a b : ℂ) (c : Fin n → ℂ)
    (P Q g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq32 n i a b c P Q g f ↔
      ∀ z : Fin n → ℂ,
        a * (f (z + c)) ^ 2 + b * (eval z P) ^ 2 * (TauCeti.partialDeriv i f z) ^ 2 =
          eval z Q * Complex.exp (eval z g) := by
  rfl

theorem SatisfiesEq32.apply {n : ℕ} {i : Fin n} {a b : ℂ} {c : Fin n → ℂ}
    {P Q g : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : SatisfiesEq32 n i a b c P Q g f) (z : Fin n → ℂ) :
    a * (f (z + c)) ^ 2 + b * (eval z P) ^ 2 * (TauCeti.partialDeriv i f z) ^ 2 =
      eval z Q * Complex.exp (eval z g) :=
  hf z

/-- Predicate asserting that `f : (Fin n → ℂ) → ℂ` satisfies the quadratic trinomial difference
equation
`a * (f z) ^ 2 + 2 * ω * f z * (γ₁ * f (z + c) + γ₂ * f z) +`
`b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 = exp (eval z g)` for all `z : Fin n → ℂ`. -/
def SatisfiesEq33 (n : ℕ) (a b ω γ₁ γ₂ : ℂ) (c : Fin n → ℂ) (g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ z : Fin n → ℂ,
    a * (f z) ^ 2 + 2 * ω * f z * (γ₁ * f (z + c) + γ₂ * f z) +
        b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 =
      Complex.exp (eval z g)

theorem satisfiesEq33_def (n : ℕ) (a b ω γ₁ γ₂ : ℂ) (c : Fin n → ℂ) (g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq33 n a b ω γ₁ γ₂ c g f ↔
      ∀ z : Fin n → ℂ,
        a * (f z) ^ 2 + 2 * ω * f z * (γ₁ * f (z + c) + γ₂ * f z) +
            b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 =
          Complex.exp (eval z g) := by
  rfl

@[simp, grind =] theorem satisfiesEq33_iff (n : ℕ) (a b ω γ₁ γ₂ : ℂ) (c : Fin n → ℂ)
    (g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq33 n a b ω γ₁ γ₂ c g f ↔
      ∀ z : Fin n → ℂ,
        a * (f z) ^ 2 + 2 * ω * f z * (γ₁ * f (z + c) + γ₂ * f z) +
            b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 =
          Complex.exp (eval z g) := by
  rfl

theorem SatisfiesEq33.apply {n : ℕ} {a b ω γ₁ γ₂ : ℂ} {c : Fin n → ℂ}
    {g : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : SatisfiesEq33 n a b ω γ₁ γ₂ c g f) (z : Fin n → ℂ) :
    a * (f z) ^ 2 + 2 * ω * f z * (γ₁ * f (z + c) + γ₂ * f z) +
        b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 =
      Complex.exp (eval z g) :=
  hf z

/-- Predicate asserting that `f : (Fin n → ℂ) → ℂ` satisfies the linear-exponential difference
equation
`sa * f z + sgn₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) = sgn₂ * exp (eval z g / 2)`
for all `z : Fin n → ℂ`. -/
def SatisfiesEq36 (n : ℕ) (sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ) (c : Fin n → ℂ) (g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ z : Fin n → ℂ,
    sa * f z + sgn₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) =
      sgn₂ * Complex.exp (eval z g / 2)

theorem satisfiesEq36_def (n : ℕ) (sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ) (c : Fin n → ℂ)
    (g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f ↔
      ∀ z : Fin n → ℂ,
        sa * f z + sgn₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) =
          sgn₂ * Complex.exp (eval z g / 2) := by
  rfl

@[simp, grind =] theorem satisfiesEq36_iff (n : ℕ) (sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ) (c : Fin n → ℂ)
    (g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f ↔
      ∀ z : Fin n → ℂ,
        sa * f z + sgn₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) =
          sgn₂ * Complex.exp (eval z g / 2) := by
  rfl

theorem SatisfiesEq36.apply {n : ℕ} {sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ} {c : Fin n → ℂ}
    {g : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f) (z : Fin n → ℂ) :
    sa * f z + sgn₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) =
      sgn₂ * Complex.exp (eval z g / 2) :=
  hf z

/-- Every solution of the linear-exponential difference equation `SatisfiesEq36` solves the
degenerate-discriminant trinomial equation `SatisfiesEq33` with `ω = sgn₁ * sa * sb` when
`sa ^ 2 = a`, `sb ^ 2 = b`, `sgn₁ ^ 2 = 1`, and `sgn₂ ^ 2 = 1`. -/
theorem SatisfiesEq36.toSatisfiesEq33 {n : ℕ} {a b sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ} {c : Fin n → ℂ}
    {g : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b) (hsgn₁ : sgn₁ ^ 2 = 1) (hsgn₂ : sgn₂ ^ 2 = 1)
    (hf : SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f) :
    SatisfiesEq33 n a b (sgn₁ * sa * sb) γ₁ γ₂ c g f := by
  intro z
  have hsq := congrArg (fun w : ℂ ↦ w ^ 2) (hf z)
  have hexp : (Complex.exp (eval z g / 2)) ^ 2 = Complex.exp (eval z g) := by
    rw [sq, ← Complex.exp_add, add_halves]
  calc
    a * (f z) ^ 2 + 2 * (sgn₁ * sa * sb) * f z * (γ₁ * f (z + c) + γ₂ * f z) +
        b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2
      = (sa * f z + sgn₁ * sb * (γ₁ * f (z + c) + γ₂ * f z)) ^ 2 -
          (sa ^ 2 - a) * (f z) ^ 2 -
          (sgn₁ ^ 2 * sb ^ 2 - b) * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 := by ring
    _ = (sgn₂ * Complex.exp (eval z g / 2)) ^ 2 := by rw [hsq, hsa, hsb, hsgn₁]; ring
    _ = Complex.exp (eval z g) := by
      rw [mul_pow, hsgn₂, one_mul, hexp]

/-- Predicate asserting that `f : (Fin n → ℂ) → ℂ` satisfies the binomial difference equation
`a * (f z) ^ 2 + b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 = exp (eval z g)`
for all `z : Fin n → ℂ`. -/
def SatisfiesEq37 (n : ℕ) (a b γ₁ γ₂ : ℂ) (c : Fin n → ℂ) (g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ z : Fin n → ℂ,
    a * (f z) ^ 2 + b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 = Complex.exp (eval z g)

theorem satisfiesEq37_def (n : ℕ) (a b γ₁ γ₂ : ℂ) (c : Fin n → ℂ) (g : MvPolynomial (Fin n) ℂ)
    (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq37 n a b γ₁ γ₂ c g f ↔
      ∀ z : Fin n → ℂ,
        a * (f z) ^ 2 + b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 = Complex.exp (eval z g) := by
  rfl

@[simp, grind =] theorem satisfiesEq37_iff (n : ℕ) (a b γ₁ γ₂ : ℂ) (c : Fin n → ℂ)
    (g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq37 n a b γ₁ γ₂ c g f ↔
      ∀ z : Fin n → ℂ,
        a * (f z) ^ 2 + b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 = Complex.exp (eval z g) := by
  rfl

theorem SatisfiesEq37.apply {n : ℕ} {a b γ₁ γ₂ : ℂ} {c : Fin n → ℂ}
    {g : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : SatisfiesEq37 n a b γ₁ γ₂ c g f) (z : Fin n → ℂ) :
    a * (f z) ^ 2 + b * (γ₁ * f (z + c) + γ₂ * f z) ^ 2 = Complex.exp (eval z g) :=
  hf z

/-- The binomial difference equation `SatisfiesEq37` is the `ω = 0` specialization of the
quadratic trinomial difference equation `SatisfiesEq33`. -/
theorem satisfiesEq37_iff_satisfiesEq33_zero (n : ℕ) (a b γ₁ γ₂ : ℂ) (c : Fin n → ℂ)
    (g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ) :
    SatisfiesEq37 n a b γ₁ γ₂ c g f ↔ SatisfiesEq33 n a b 0 γ₁ γ₂ c g f := by
  simp [SatisfiesEq37, SatisfiesEq33]

/-! ### Linear forms and shift-difference decompositions -/

/-- The homogeneous linear multivariate polynomial `∑ i : Fin n, C (α i) * X i` in
`MvPolynomial (Fin n) ℂ` with coefficient vector `α : Fin n → ℂ`. -/
noncomputable def linForm {n : ℕ} (α : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ i : Fin n, C (α i) * X i

theorem linForm_def {n : ℕ} (α : Fin n → ℂ) : linForm α = ∑ i : Fin n, C (α i) * X i := by
  rfl

@[simp, grind =] theorem eval_linForm {n : ℕ} (α z : Fin n → ℂ) :
    eval z (linForm α) = ∑ i : Fin n, α i * z i := by
  simp [linForm_def]

@[simp, grind =] theorem shiftAlgEquiv_linForm {n : ℕ} (c α : Fin n → ℂ) :
    shiftAlgEquiv c (linForm α) = linForm α + C (∑ i : Fin n, α i * c i) := by
  rw [linForm_def, map_sum, map_sum]
  calc ∑ i : Fin n, shiftAlgEquiv c (C (α i) * X i)
      = ∑ i : Fin n, (C (α i) * X i + C (α i * c i)) := Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul, shiftAlgEquiv_C, shiftAlgEquiv_X, mul_add, ← C_mul]
    _ = (∑ i : Fin n, C (α i) * X i) + ∑ i : Fin n, C (α i * c i) := Finset.sum_add_distrib

@[simp] theorem linForm_zero {n : ℕ} : linForm (0 : Fin n → ℂ) = 0 := by
  simp [linForm_def]

/-- Addition of coefficient vectors corresponds to addition of homogeneous linear forms. -/
theorem linForm_add {n : ℕ} (α β : Fin n → ℂ) : linForm (α + β) = linForm α + linForm β := by
  simp [linForm_def, map_add, add_mul, Finset.sum_add_distrib]

/-- Subtraction of coefficient vectors corresponds to subtraction of homogeneous linear forms. -/
theorem linForm_sub {n : ℕ} (α β : Fin n → ℂ) : linForm (α - β) = linForm α - linForm β := by
  simp [linForm_def, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- Scalar multiplication of a coefficient vector scales the homogeneous linear form. -/
theorem linForm_smul {n : ℕ} (r : ℂ) (α : Fin n → ℂ) : linForm (r • α) = r • linForm α := by
  simp [linForm_def, Algebra.smul_def, algebraMap_eq, Finset.mul_sum, mul_assoc]

/-- The formal partial derivative `pderiv i` of `linForm α` is the constant polynomial `C (α i)`. -/
@[simp] theorem pderiv_linForm {n : ℕ} (i : Fin n) (α : Fin n → ℂ) :
    pderiv i (linForm α) = C (α i) := by
  simp only [linForm_def, map_sum, pderiv_C_mul]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- If `c ≠ 0` and `eval (z + c) P - eval z P = η` for all `z : Fin n → ℂ`, then `P` decomposes as
`linForm α + H` where `H` is `c`-shift-invariant and `∑ i, α i * c i = η`. -/
theorem exists_linForm_add_isShiftInvariant_of_forall_eval_sub_eq_const {n : ℕ}
    {c : Fin n → ℂ} (hc : c ≠ 0) {P : MvPolynomial (Fin n) ℂ} {η : ℂ}
    (h : ∀ z : Fin n → ℂ, eval (z + c) P - eval z P = η) :
    ∃ (α : Fin n → ℂ) (H : MvPolynomial (Fin n) ℂ),
      H.IsShiftInvariant c ∧ ∑ i : Fin n, α i * c i = η ∧ P = linForm α + H := by
  simpa only [linForm_def] using (forall_eval_add_sub_eval_eq_iff hc).mp h

/-- Normalized shift-difference decomposition: if `c ≠ 0` and `eval (z + c) P - eval z P = η` for
all `z : Fin n → ℂ`, then `P = linForm α + H₀ + C B` where `H₀` is `c`-shift-invariant with
`eval 0 H₀ = 0` and `∑ i, α i * c i = η`. -/
theorem exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const {n : ℕ}
    {c : Fin n → ℂ} (hc : c ≠ 0) {P : MvPolynomial (Fin n) ℂ} {η : ℂ}
    (h : ∀ z : Fin n → ℂ, eval (z + c) P - eval z P = η) :
    ∃ (α : Fin n → ℂ) (H₀ : MvPolynomial (Fin n) ℂ) (B : ℂ),
      H₀.IsShiftInvariant c ∧ eval 0 H₀ = 0 ∧ ∑ i : Fin n, α i * c i = η ∧
        P = linForm α + H₀ + C B := by
  simpa only [linForm_def] using (forall_eval_add_sub_eval_eq_iff_eval_zero_eq_zero hc).mp h

/-- Two-variable shift-difference decomposition: if `c : Fin 2 → ℂ` is nonzero and
`eval (z + c) P - eval z P = η` for all `z : Fin 2 → ℂ`, then `P` decomposes as
`linForm α + Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) H + C B` with
`∑ i, α i * c i = η`. -/
theorem exists_linForm_add_aeval_fin_two_of_forall_eval_sub_eq_const
    {c : Fin 2 → ℂ} (hc : c ≠ 0) {P : MvPolynomial (Fin 2) ℂ} {η : ℂ}
    (h : ∀ z : Fin 2 → ℂ, eval (z + c) P - eval z P = η) :
    ∃ (α : Fin 2 → ℂ) (H : Polynomial ℂ) (B : ℂ),
      ∑ i : Fin 2, α i * c i = η ∧
        P = linForm α + Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) H + C B := by
  obtain ⟨α, H', hH', hα, rfl⟩ :=
    exists_linForm_add_isShiftInvariant_of_forall_eval_sub_eq_const hc h
  obtain ⟨H, rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH'
  exact ⟨α, H, 0, hα, by simp⟩

/-- If `shiftAlgEquiv c P + P = C η`, then `P` is the constant polynomial `C (η / 2)`. -/
theorem eq_C_of_shiftAlgEquiv_add_eq_C {n : ℕ} {c : Fin n → ℂ} {P : MvPolynomial (Fin n) ℂ} {η : ℂ}
    (h : shiftAlgEquiv c P + P = C η) : P = C (η / 2) := by
  have h2 : shiftAlgEquiv ((2 : ℂ) • c) P = P := by
    have hshift := congrArg (shiftAlgEquiv c) h
    rw [map_add, shiftAlgEquiv_C, shiftAlgEquiv_apply_shiftAlgEquiv, ← two_smul ℂ c] at hshift
    linear_combination hshift - h
  have hinv : shiftAlgEquiv c P = P :=
    isShiftInvariant_iff.mp ((isShiftInvariant_two_smul_iff).mp (isShiftInvariant_iff.mpr h2))
  rw [hinv, ← two_mul] at h
  calc
    P = C (1 : ℂ) * P := by rw [map_one, one_mul]
    _ = C (2⁻¹ * 2) * P := by norm_num
    _ = C (2⁻¹) * (2 * P) := by rw [map_mul, map_ofNat, mul_assoc]
    _ = C (2⁻¹) * C η := by rw [h]
    _ = C (η / 2) := by rw [← map_mul, div_eq_inv_mul]

/-! ### Quadratic and trinomial factorization algebra -/

/-- Factorizes a quadratic trinomial `a * F ^ 2 + 2 * ω * F * G + b * G ^ 2` into
`(sa * F - ω₁ * sb * G) * (sa * F - ω₂ * sb * G)` given square roots `sa ^ 2 = a`, `sb ^ 2 = b`
(`sa, sb ≠ 0`) and Vieta relations `ω₁ + ω₂ = -(2 * ω) / (sa * sb)` and `ω₁ * ω₂ = 1`. -/
theorem trinomial_factor_of_roots {a b ω sa sb ω₁ ω₂ F G : ℂ}
    (hsa2 : sa ^ 2 = a) (hsb2 : sb ^ 2 = b)
    (hsum : ω₁ + ω₂ = -(2 * ω) / (sa * sb)) (hprod : ω₁ * ω₂ = 1)
    (hsa : sa ≠ 0) (hsb : sb ≠ 0) :
    (sa * F - ω₁ * sb * G) * (sa * F - ω₂ * sb * G) = a * F ^ 2 + 2 * ω * F * G + b * G ^ 2 := by
  have hvieta : sa * sb * (ω₁ + ω₂) = -(2 * ω) := by
    rw [hsum]; field_simp
  calc
    (sa * F - ω₁ * sb * G) * (sa * F - ω₂ * sb * G)
      = sa ^ 2 * F ^ 2 - (sa * sb * (ω₁ + ω₂)) * F * G + (ω₁ * ω₂) * sb ^ 2 * G ^ 2 := by ring
    _ = a * F ^ 2 + 2 * ω * F * G + b * G ^ 2 := by
      rw [hsa2, hsb2, hvieta, hprod]; ring

/-- Recovers `F` and `G` from the linear trinomial factors `sa * F - ω₁ * sb * G = U` and
`sa * F - ω₂ * sb * G = V` when `ω₁ ≠ ω₂`, `sa ≠ 0`, and `sb ≠ 0`. -/
theorem trinomial_solve_FG {sa sb ω₁ ω₂ F G U V : ℂ}
    (hω : ω₁ ≠ ω₂) (hsa : sa ≠ 0) (hsb : sb ≠ 0)
    (hU : sa * F - ω₁ * sb * G = U) (hV : sa * F - ω₂ * sb * G = V) :
    F = (ω₂ * U - ω₁ * V) / (sa * (ω₂ - ω₁)) ∧
      G = (U - V) / (sb * (ω₂ - ω₁)) := by
  have hω_sub : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr hω.symm
  refine ⟨?_, ?_⟩
  · have hF : sa * (ω₂ - ω₁) * F = ω₂ * U - ω₁ * V := by
      rw [← hU, ← hV]; ring
    exact eq_div_of_mul_eq (mul_ne_zero hsa hω_sub) (by linear_combination hF)
  · have hG : sb * (ω₂ - ω₁) * G = U - V := by
      rw [← hU, ← hV]; ring
    exact eq_div_of_mul_eq (mul_ne_zero hsb hω_sub) (by linear_combination hG)

/-- Factorizes a sum of weighted squares `a * U ^ 2 + b * V ^ 2` over `ℂ` into
`(sa * U + Complex.I * sb * V) * (sa * U - Complex.I * sb * V)` given `sa ^ 2 = a` and
`sb ^ 2 = b`. -/
theorem binomial_factor_of_sq {a b sa sb U V : ℂ} (hsa2 : sa ^ 2 = a) (hsb2 : sb ^ 2 = b) :
    (sa * U + Complex.I * sb * V) * (sa * U - Complex.I * sb * V) = a * U ^ 2 + b * V ^ 2 := by
  calc
    (sa * U + Complex.I * sb * V) * (sa * U - Complex.I * sb * V)
      = sa ^ 2 * U ^ 2 - Complex.I ^ 2 * sb ^ 2 * V ^ 2 := by ring
    _ = a * U ^ 2 + b * V ^ 2 := by
      rw [hsa2, hsb2, Complex.I_sq]; ring

/-- Recovers `U` and `V` from the complex-conjugate binomial factors
`sa * U + Complex.I * sb * V = W₁` and `sa * U - Complex.I * sb * V = W₂` when `sa ≠ 0` and
`sb ≠ 0`. -/
theorem binomial_solve_UV {sa sb U V W₁ W₂ : ℂ} (hsa : sa ≠ 0) (hsb : sb ≠ 0)
    (hW₁ : sa * U + Complex.I * sb * V = W₁) (hW₂ : sa * U - Complex.I * sb * V = W₂) :
    U = (W₁ + W₂) / (2 * sa) ∧ V = (W₁ - W₂) / (2 * Complex.I * sb) := by
  refine ⟨?_, ?_⟩
  · have hU : 2 * sa * U = W₁ + W₂ := by
      rw [← hW₁, ← hW₂]; ring
    exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hsa) (by linear_combination hU)
  · have hV : 2 * Complex.I * sb * V = W₁ - W₂ := by
      rw [← hW₁, ← hW₂]; ring
    exact eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsb)
      (by linear_combination hV)

end Papers.arxiv_2307_05549
