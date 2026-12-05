module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michel Waldschmidt, "Lidstone interpolation I. One variable", arXiv:2303.04514v1,
https://arxiv.org/abs/2303.04514v1. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2303_04514/README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Univariate Lidstone Polynomials

This module develops the algebraic and differential theory of the univariate Lidstone polynomials
$\Lambda_{2k, 1}$ and $\Lambda_{2k, 0}$ for $k \in \mathbb{N}$, covering polynomial unicity,
existence and uniqueness of Lidstone interpolation on $\mathbb{C}[X]$, the Lidstone expansion of
polynomials, the characterizing second-order differential recurrence, explicit low-degree formulas,
binomial-type recurrences, and the relation with Bernoulli polynomials.

## Main declarations

- `Lidstone.lidstonePolyOneQ`, `Lidstone.lidstonePolyZeroQ`: rational Lidstone polynomials
  $\Lambda_{2k, 1}, \Lambda_{2k, 0} \in \mathbb{Q}[X]$ defined via `Polynomial.bernoulli`.
- `Lidstone.lidstonePolyOne`, `Lidstone.lidstonePolyZero`: complex Lidstone polynomials
  $\Lambda_{2k, 1}, \Lambda_{2k, 0} \in \mathbb{C}[X]$.
- `Lidstone.iteratedDeriv_polynomial_eval`: bridge between analytic `iteratedDeriv` and algebraic
  iterated `Polynomial.derivative` for complex polynomials.
- `Lidstone.eq_zero_of_iteratedDeriv_even_eval_zero_one`,
  `Lidstone.eq_zero_of_iteratedDeriv_even_zero_one`: polynomial unicity from vanishing even-order
  derivatives at $0$ and $1$.
- `Lidstone.lidstoneEvalLinearEquiv`: linear isomorphism from polynomials of degree at most
  $2m + 1$ to the $(2m + 2)$-tuple of even derivatives at $0$ and $1$.
- `Lidstone.existsUnique_polynomial_iteratedDeriv_even_eq`: unique polynomial interpolation of
  finitely supported even-order derivative data at $0$ and $1$.
- `Lidstone.existsUnique_lidstonePolyOne`, `Lidstone.existsUnique_lidstonePolyZero`: Kronecker
  delta characterization and uniqueness of $\Lambda_{2k, 1}$ and $\Lambda_{2k, 0}$.
- `Lidstone.lidstone_expansion_polynomial`, `Lidstone.lidstone_expansion_polynomial_eval`,
  `Lidstone.hasSum_lidstone_expansion_polynomial_eval`,
  `Lidstone.lidstone_expansion_polynomial_eval_tsum`, `Lidstone.exists_lidstone_basis_sequences`:
  finite and `tsum` forms of the Lidstone expansion for polynomials.
- `Lidstone.eq_lidstonePolyOne_of_ode`, `Lidstone.existsUnique_seq_of_ode_initial`: differential
  equation characterization and sharpness with arbitrary initial polynomial.
- `Lidstone.lidstonePolyOne_comp_neg`, `Lidstone.natDegree_lidstonePolyOne`,
  `Lidstone.leadingCoeff_lidstonePolyOne`: parity, degree, and leading coefficient.
- `Lidstone.lidstonePolyOne_one`, `Lidstone.lidstonePolyZero_one`,
  `Lidstone.lidstonePolyOne_two`, `Lidstone.lidstonePolyZero_two`: explicit formulas for
  $\Lambda_{2, 1}, \Lambda_{2, 0}, \Lambda_{4, 1}, \Lambda_{4, 0}$ and their factorizations.
- `Lidstone.X_pow_two_mul_add_one_eq_sum_lidstonePolyOne`,
  `Lidstone.lidstonePolyOne_recurrence`,
  `Lidstone.X_pow_two_mul_div_factorial_eq_lidstonePolyZero_add_sum`: recurrence formulas.
- `Lidstone.lidstonePolyOne_eval_eq_bernoulli`, `Lidstone.lidstonePolyOne_shift_sub`,
  `Lidstone.lidstonePolyOne_eval_shift_sub`: Bernoulli representation and shift identity.

## Source correspondence

Corresponds to Sections 2–4 and the Bernoulli/shift polynomial identities of Section 6 of
Michel Waldschmidt, *"Lidstone interpolation I. One variable"*, `arXiv:2303.04514v1`:
- `Lemma:UneVariable` (`equation:lemme1`): `eq_zero_of_iteratedDeriv_even_eval_zero_one`,
  `eq_zero_of_iteratedDeriv_even_zero_one`, `comp_neg_X_eq_neg_of_iteratedDeriv_even_zero`.
- Section 2 linear isomorphism & interpolation: `lidstoneEvalLinearEquiv`,
  `existsUnique_polynomial_iteratedDeriv_even_eq`, `existsUnique_lidstonePolyOne`,
  `existsUnique_lidstonePolyZero`.
- `Theorem:Lidstone` (`Equation:LidstoneExpansionUneVariable`): `lidstone_expansion_polynomial`,
  `lidstone_expansion_polynomial_eval`, `lidstone_expansion_polynomial_eval_tsum`,
  `exists_lidstone_basis_sequences`.
- `Lemma:equadiffunevariable` & Section 3 remarks/formulas (`eq:Lambda40`):
  `lidstonePolyOne_zero`, `derivative_derivative_lidstonePolyOne_succ`,
  `lidstonePolyOne_eval_zero`, `lidstonePolyOne_eval_one_succ`, `eq_lidstonePolyOne_of_ode`,
  `existsUnique_seq_of_ode_initial`, `lidstonePolyOne_comp_neg`, `natDegree_lidstonePolyOne`,
  `leadingCoeff_lidstonePolyOne`, and the explicit `k = 1, 2` formulas.
- Section 4 (`inductiveformulaunevariable`, `inductiveformulaunevariableLambdat0`):
  `X_pow_two_mul_add_one_eq_sum_lidstonePolyOne`, `lidstonePolyOne_recurrence`,
  `X_pow_two_mul_div_factorial_eq_lidstonePolyZero_add_sum`.
- Section 6 Bernoulli & shift identities: `lidstonePolyOne_eval_eq_bernoulli`,
  `lidstonePolyOne_shift_sub`, `lidstonePolyOne_eval_shift_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_04514.Lidstone

open scoped Polynomial

/-! ### Definitions of Lidstone polynomials -/

/-- The `k`-th rational Lidstone polynomial $\Lambda_{2k, 1} \in \mathbb{Q}[X]$, defined in terms
of the Bernoulli polynomial $B_{2k + 1}$ by
$\Lambda_{2k, 1}(X) = \frac{2^{2k + 1}}{(2k + 1)!} B_{2k + 1}\!\left(\frac{1 + X}{2}\right)$. -/
noncomputable def lidstonePolyOneQ (k : ℕ) : ℚ[X] :=
  Polynomial.C ((2 : ℚ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℚ)) *
    (Polynomial.bernoulli (2 * k + 1)).comp (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X))

/-- The `k`-th complementary rational Lidstone polynomial
$\Lambda_{2k, 0}(X) = \Lambda_{2k, 1}(1 - X) \in \mathbb{Q}[X]$. -/
noncomputable def lidstonePolyZeroQ (k : ℕ) : ℚ[X] :=
  (lidstonePolyOneQ k).comp (1 - Polynomial.X)

/-- The `k`-th complex Lidstone polynomial $\Lambda_{2k, 1} \in \mathbb{C}[X]$. -/
noncomputable def lidstonePolyOne (k : ℕ) : ℂ[X] :=
  (lidstonePolyOneQ k).map (algebraMap ℚ ℂ)

/-- The `k`-th complementary complex Lidstone polynomial
$\Lambda_{2k, 0} \in \mathbb{C}[X]$. -/
noncomputable def lidstonePolyZero (k : ℕ) : ℂ[X] :=
  (lidstonePolyZeroQ k).map (algebraMap ℚ ℂ)

theorem lidstonePolyOneQ_def (k : ℕ) :
    lidstonePolyOneQ k =
      Polynomial.C ((2 : ℚ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℚ)) *
        (Polynomial.bernoulli (2 * k + 1)).comp (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)) := by
  rfl

theorem lidstonePolyZeroQ_def (k : ℕ) :
    lidstonePolyZeroQ k = (lidstonePolyOneQ k).comp (1 - Polynomial.X) := by
  rfl

theorem lidstonePolyOne_def (k : ℕ) :
    lidstonePolyOne k = (lidstonePolyOneQ k).map (algebraMap ℚ ℂ) := by
  rfl

theorem lidstonePolyZero_def (k : ℕ) :
    lidstonePolyZero k = (lidstonePolyZeroQ k).map (algebraMap ℚ ℂ) := by
  rfl

/-- The complex Lidstone polynomial $\Lambda_{2k, 0}$ is obtained from $\Lambda_{2k, 1}$ by
substituting $1 - X$. -/
theorem lidstonePolyZero_eq_comp_one_sub (k : ℕ) :
    lidstonePolyZero k = (lidstonePolyOne k).comp (1 - Polynomial.X) := by
  rw [lidstonePolyZero_def, lidstonePolyZeroQ_def, lidstonePolyOne_def,
    Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]

/-- Pointwise relation $\Lambda_{2k, 0}(z) = \Lambda_{2k, 1}(1 - z)$ for all $z \in \mathbb{C}$. -/
@[simp]
theorem lidstonePolyZero_eval_eq_one_sub (k : ℕ) (z : ℂ) :
    (lidstonePolyZero k).eval z = (lidstonePolyOne k).eval (1 - z) := by
  rw [lidstonePolyZero_eq_comp_one_sub, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]

/-- The `n`-th coefficient of $\Lambda_{2k, 1} \in \mathbb{C}[X]$ is the rational cast of the
`n`-th coefficient of $\Lambda_{2k, 1} \in \mathbb{Q}[X]$. -/
@[simp]
theorem lidstonePolyOne_coeff_eq_ratCast (k n : ℕ) :
    (lidstonePolyOne k).coeff n = ((lidstonePolyOneQ k).coeff n : ℂ) := by
  rw [lidstonePolyOne_def, Polynomial.coeff_map, eq_ratCast]

/-- The `n`-th coefficient of $\Lambda_{2k, 0} \in \mathbb{C}[X]$ is the rational cast of the
`n`-th coefficient of $\Lambda_{2k, 0} \in \mathbb{Q}[X]$. -/
@[simp]
theorem lidstonePolyZero_coeff_eq_ratCast (k n : ℕ) :
    (lidstonePolyZero k).coeff n = ((lidstonePolyZeroQ k).coeff n : ℂ) := by
  rw [lidstonePolyZero_def, Polynomial.coeff_map, eq_ratCast]

/-! ### Analytic and algebraic iterated derivatives of polynomials -/

/-- The analytic `n`-th iterated derivative of `f.eval` agrees with the algebraic `n`-th
polynomial derivative evaluated at `z`. -/
theorem iteratedDeriv_polynomial_eval (f : ℂ[X]) (n : ℕ) (z : ℂ) :
    iteratedDeriv n f.eval z = (Polynomial.derivative^[n] f).eval z := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv f.eval = f.derivative.eval := by
      ext w
      exact Polynomial.deriv f
    rw [hderiv, ih f.derivative]

/-! ### Polynomial unicity from even-order derivatives at `0` and `1` -/

private lemma iterate_derivative_add {p q : ℂ[X]} (n : ℕ) :
    Polynomial.derivative^[n] (p + q) =
      Polynomial.derivative^[n] p + Polynomial.derivative^[n] q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, Polynomial.derivative_add, ih]

private lemma eq_zero_of_natDegree_le_one_eval_zero_one {f : ℂ[X]}
    (hdeg : f.natDegree ≤ 1) (h0 : f.eval 0 = 0) (h1 : f.eval 1 = 0) : f = 0 := by
  have hc0 : f.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hf : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hgt : f.natDegree < n + 2 := lt_of_le_of_lt hdeg (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
        Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      simp
  have hc1 : f.coeff 1 = 0 := by
    have h1' := congrArg (Polynomial.eval 1) hf
    simp [h1, hc0] at h1'
    exact h1'.symm
  rw [hf, hc0, hc1]
  simp

private lemma eq_zero_of_second_derivative_eq_zero_eval_zero_one {g : ℂ[X]}
    (hdd : Polynomial.derivative (Polynomial.derivative g) = 0)
    (h0 : g.eval 0 = 0) (h1 : g.eval 1 = 0) : g = 0 := by
  have hdeg1 : g.natDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hne : g ≠ 0 := by
      intro hg0
      rw [hg0, Polynomial.natDegree_zero] at hgt
      omega
    have hdd2 : Polynomial.derivative^[2] g = 0 := by
      simpa only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] using hdd
    have hlead : (Polynomial.derivative^[2] g).coeff (g.natDegree - 2) ≠ 0 := by
      rw [Polynomial.coeff_iterate_derivative, show g.natDegree - 2 + 2 = g.natDegree by omega,
        Polynomial.coeff_natDegree, nsmul_eq_mul]
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
      · exact Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [hdd2, Polynomial.coeff_zero] at hlead
    exact hlead rfl
  exact eq_zero_of_natDegree_le_one_eval_zero_one hdeg1 h0 h1

private lemma eq_zero_of_degree_le_eval_zero_one :
    ∀ d : ℕ, ∀ f : ℂ[X], f.natDegree ≤ d →
      (∀ k : ℕ, (Polynomial.derivative^[2 * k] f).eval 0 = 0 ∧
        (Polynomial.derivative^[2 * k] f).eval 1 = 0) → f = 0
  | 0, f, hdeg, h =>
    eq_zero_of_natDegree_le_one_eval_zero_one (le_trans hdeg (by omega)) (h 0).1 (h 0).2
  | 1, f, hdeg, h =>
    eq_zero_of_natDegree_le_one_eval_zero_one hdeg (h 0).1 (h 0).2
  | d + 2, f, hdeg, h => by
    have hdd_deg : (Polynomial.derivative^[2] f).natDegree ≤ d := by
      have := Polynomial.natDegree_iterate_derivative f 2
      omega
    have hdd_vanish : ∀ k : ℕ,
        (Polynomial.derivative^[2 * k] (Polynomial.derivative^[2] f)).eval 0 = 0 ∧
        (Polynomial.derivative^[2 * k] (Polynomial.derivative^[2] f)).eval 1 = 0 := by
      intro k
      rw [← Function.iterate_add_apply, show 2 * k + 2 = 2 * (k + 1) by omega]
      exact h (k + 1)
    have hdd_zero : Polynomial.derivative (Polynomial.derivative f) = 0 := by
      have h2 := eq_zero_of_degree_le_eval_zero_one d (Polynomial.derivative^[2] f)
        hdd_deg hdd_vanish
      simpa only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] using h2
    exact eq_zero_of_second_derivative_eq_zero_eval_zero_one hdd_zero (h 0).1 (h 0).2

/-- A complex polynomial whose even-order algebraic derivatives all vanish at `0` and `1` is the
zero polynomial. -/
theorem eq_zero_of_iteratedDeriv_even_eval_zero_one {f : ℂ[X]}
    (h : ∀ k : ℕ, (Polynomial.derivative^[2 * k] f).eval 0 = 0 ∧
      (Polynomial.derivative^[2 * k] f).eval 1 = 0) : f = 0 :=
  eq_zero_of_degree_le_eval_zero_one f.natDegree f le_rfl h

/-- Analytic form of polynomial unicity: a complex polynomial whose even-order `iteratedDeriv`
values all vanish at `0` and `1` is identically zero. -/
theorem eq_zero_of_iteratedDeriv_even_zero_one {f : ℂ[X]}
    (h : ∀ k : ℕ, iteratedDeriv (2 * k) f.eval 0 = 0 ∧ iteratedDeriv (2 * k) f.eval 1 = 0) :
    f = 0 := by
  apply eq_zero_of_iteratedDeriv_even_eval_zero_one
  intro k
  simpa only [iteratedDeriv_polynomial_eval] using h k

/-- A complex polynomial whose even-order algebraic derivatives vanish at `0` is odd:
`f.comp (-X) = -f`. -/
theorem comp_neg_X_eq_neg_of_iteratedDeriv_even_zero {f : ℂ[X]}
    (h : ∀ k : ℕ, (Polynomial.derivative^[2 * k] f).eval 0 = 0) :
    f.comp (-Polynomial.X) = -f := by
  ext n
  have hcomp : (f.comp (-Polynomial.X)).coeff n = (-1 : ℂ) ^ n * f.coeff n := by
    rw [show (-Polynomial.X : ℂ[X]) = Polynomial.C (-1 : ℂ) * Polynomial.X by simp,
      Polynomial.comp_C_mul_X_coeff, mul_comm]
  rw [hcomp, Polynomial.coeff_neg]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hcoeff : f.coeff (k + k) = 0 := by
      have hk := h k
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
        nsmul_eq_mul, Nat.descFactorial_self, two_mul] at hk
      have hfac : ((k + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (mul_eq_zero.mp hk).resolve_left hfac
    simp [hcoeff]
  · simp [pow_succ, pow_mul]

/-! ### Linear isomorphism on `Polynomial.degreeLE ℂ (2 * m + 1)` and interpolation -/

private noncomputable def lidstoneEvalLinearMap (m : ℕ) :
    Polynomial.degreeLE ℂ (2 * m + 1) →ₗ[ℂ] (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) where
  toFun p :=
    (fun k : Fin (m + 1) ↦ (Polynomial.derivative^[2 * k.val] p.1).eval 0,
     fun k : Fin (m + 1) ↦ (Polynomial.derivative^[2 * k.val] p.1).eval 1)
  map_add' p q := by
    ext k <;> simp
  map_smul' c p := by
    ext k <;> simp

private lemma lidstoneEvalLinearMap_injective (m : ℕ) :
    Function.Injective (lidstoneEvalLinearMap m) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  apply Subtype.ext
  apply eq_zero_of_iteratedDeriv_even_eval_zero_one
  intro k
  by_cases hk : k < m + 1
  · have h0 := congrFun (congrArg Prod.fst hp) ⟨k, hk⟩
    have h1 := congrFun (congrArg Prod.snd hp) ⟨k, hk⟩
    exact ⟨h0, h1⟩
  · have hdeg : p.1.natDegree < 2 * k := by
      have hp_le : p.1.degree ≤ (2 * m + 1 : ℕ) := Polynomial.mem_degreeLE.mp p.2
      have hnat : p.1.natDegree ≤ 2 * m + 1 := Polynomial.natDegree_le_of_degree_le hp_le
      omega
    rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, Polynomial.eval_zero]
    exact ⟨rfl, rfl⟩

private lemma finrank_degreeLE_complex (n : ℕ) :
    Module.finrank ℂ (Polynomial.degreeLE ℂ (n : WithBot ℕ)) = n + 1 := by
  have heq : Polynomial.degreeLT ℂ (n + 1) = Polynomial.degreeLE ℂ (n : WithBot ℕ) :=
    Polynomial.degreeLT_succ_eq_degreeLE
  let e1 : Polynomial.degreeLE ℂ (n : WithBot ℕ) ≃ₗ[ℂ] Polynomial.degreeLT ℂ (n + 1) :=
    LinearEquiv.ofEq _ _ heq.symm
  let e2 := e1.trans (Polynomial.degreeLTEquiv ℂ (n + 1))
  rw [e2.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma finiteDimensional_degreeLE_complex (n : ℕ) :
    FiniteDimensional ℂ (Polynomial.degreeLE ℂ (n : WithBot ℕ)) := by
  have heq : Polynomial.degreeLT ℂ (n + 1) = Polynomial.degreeLE ℂ (n : WithBot ℕ) :=
    Polynomial.degreeLT_succ_eq_degreeLE
  let e : Polynomial.degreeLE ℂ (n : WithBot ℕ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    (LinearEquiv.ofEq _ _ heq.symm).trans (Polynomial.degreeLTEquiv ℂ (n + 1))
  exact e.symm.finiteDimensional

/-- The linear isomorphism sending a complex polynomial of degree at most `2 * m + 1` to the
pair of its even-order derivatives `f^(2k)(0)` and `f^(2k)(1)` for `0 ≤ k ≤ m`. -/
noncomputable def lidstoneEvalLinearEquiv (m : ℕ) :
    Polynomial.degreeLE ℂ (2 * m + 1) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) := by
  have hcast : ((2 * m + 1 : ℕ) : WithBot ℕ) = 2 * (m : WithBot ℕ) + 1 := by
    norm_cast
  have : FiniteDimensional ℂ (Polynomial.degreeLE ℂ (2 * m + 1)) := by
    rw [← hcast]
    exact finiteDimensional_degreeLE_complex (2 * m + 1)
  refine LinearMap.linearEquivOfInjective (lidstoneEvalLinearMap m)
    (lidstoneEvalLinearMap_injective m) ?_
  rw [← hcast, finrank_degreeLE_complex, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin]
  omega

@[simp]
theorem lidstoneEvalLinearEquiv_apply (m : ℕ) (p : Polynomial.degreeLE ℂ (2 * m + 1)) :
    lidstoneEvalLinearEquiv m p =
      (fun k : Fin (m + 1) ↦ (Polynomial.derivative^[2 * k.val] p.1).eval 0,
       fun k : Fin (m + 1) ↦ (Polynomial.derivative^[2 * k.val] p.1).eval 1) := by
  simp only [lidstoneEvalLinearEquiv, LinearMap.linearEquivOfInjective_apply,
    lidstoneEvalLinearMap, LinearMap.coe_mk, AddHom.coe_mk]

/-- Given finitely supported sequences `a, b : ℕ → ℂ`, there exists a unique complex polynomial
`f` whose `2k`-th algebraic derivatives at `0` and `1` equal `a k` and `b k` for all `k : ℕ`. -/
theorem existsUnique_polynomial_iteratedDeriv_even_eq (a b : ℕ → ℂ)
    (ha : a.support.Finite) (hb : b.support.Finite) :
    ∃! f : ℂ[X], ∀ k : ℕ,
      (Polynomial.derivative^[2 * k] f).eval 0 = a k ∧
      (Polynomial.derivative^[2 * k] f).eval 1 = b k := by
  let S : Finset ℕ := ha.toFinset ∪ hb.toFinset
  let m : ℕ := S.sup id
  let p : Polynomial.degreeLE ℂ (2 * m + 1) :=
    (lidstoneEvalLinearEquiv m).symm
      (fun k : Fin (m + 1) ↦ a k.val, fun k : Fin (m + 1) ↦ b k.val)
  have hp_spec : ∀ k : ℕ,
      (Polynomial.derivative^[2 * k] p.1).eval 0 = a k ∧
      (Polynomial.derivative^[2 * k] p.1).eval 1 = b k := by
    intro k
    by_cases hk : k < m + 1
    · have hp : lidstoneEvalLinearEquiv m p =
          (fun j : Fin (m + 1) ↦ a j.val, fun j : Fin (m + 1) ↦ b j.val) :=
        (lidstoneEvalLinearEquiv m).apply_symm_apply _
      rw [lidstoneEvalLinearEquiv_apply] at hp
      exact ⟨congrFun (congrArg Prod.fst hp) ⟨k, hk⟩,
        congrFun (congrArg Prod.snd hp) ⟨k, hk⟩⟩
    · have hnotS : k ∉ S := by
        intro hkS
        have hle : k ≤ m := Finset.le_sup (f := id) hkS
        omega
      have ha0 : a k = 0 := by
        by_contra hne
        exact hnotS (Finset.mem_union_left _ (ha.mem_toFinset.mpr hne))
      have hb0 : b k = 0 := by
        by_contra hne
        exact hnotS (Finset.mem_union_right _ (hb.mem_toFinset.mpr hne))
      have hdeg : p.1.natDegree < 2 * k := by
        have hp_le : p.1.degree ≤ (2 * m + 1 : ℕ) := Polynomial.mem_degreeLE.mp p.2
        have hnat : p.1.natDegree ≤ 2 * m + 1 := Polynomial.natDegree_le_of_degree_le hp_le
        omega
      rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, Polynomial.eval_zero,
        ha0, hb0]
      exact ⟨rfl, rfl⟩
  refine ⟨p.1, hp_spec, ?_⟩
  intro g hg
  have hdiff : g - p.1 = 0 := by
    apply eq_zero_of_iteratedDeriv_even_eval_zero_one
    intro k
    rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      (hg k).1, (hg k).2, (hp_spec k).1, (hp_spec k).2, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  exact sub_eq_zero.mp hdiff

/-! ### Differential equations, structural properties, and Kronecker delta characterization -/

private lemma derivative_scaled_bernoulli (n : ℕ) :
    Polynomial.derivative
      (Polynomial.C ((2 : ℚ) ^ (n + 1) / ((n + 1).factorial : ℚ)) *
        (Polynomial.bernoulli (n + 1)).comp (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X))) =
      Polynomial.C ((2 : ℚ) ^ n / (n.factorial : ℚ)) *
        (Polynomial.bernoulli n).comp (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)) := by
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp]
  have hinner : Polynomial.derivative (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)) =
      Polynomial.C (2⁻¹ : ℚ) := by
    simp
  rw [hinner, Polynomial.derivative_bernoulli_add_one, Polynomial.mul_comp]
  have hconst : ((n : ℚ[X]) + 1).comp (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) := by
    have hnat : ((n : ℚ[X]) + 1) = Polynomial.C ((n + 1 : ℕ) : ℚ) := by
      rw [← Nat.cast_succ, Polynomial.C_eq_natCast]
    rw [hnat, Polynomial.C_comp]
  rw [hconst]
  set B := (Polynomial.bernoulli n).comp (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X))
  have hcomm :
      Polynomial.C ((2 : ℚ) ^ (n + 1) / ((n + 1).factorial : ℚ)) *
        (Polynomial.C (2⁻¹ : ℚ) * (Polynomial.C ((n + 1 : ℕ) : ℚ) * B)) =
      Polynomial.C ((2 : ℚ) ^ (n + 1) / ((n + 1).factorial : ℚ) *
        (2⁻¹ : ℚ) * ((n + 1 : ℕ) : ℚ)) * B := by
    simp only [map_mul]
    ring
  rw [hcomm]
  congr 2
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

private lemma derivative_derivative_lidstonePolyOneQ_succ (k : ℕ) :
    Polynomial.derivative (Polynomial.derivative (lidstonePolyOneQ (k + 1))) =
      lidstonePolyOneQ k := by
  rw [lidstonePolyOneQ_def, lidstonePolyOneQ_def,
    show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
    derivative_scaled_bernoulli (2 * k + 2),
    show 2 * k + 2 = (2 * k + 1) + 1 by omega,
    derivative_scaled_bernoulli (2 * k + 1)]

private lemma lidstonePolyOneQ_zero : lidstonePolyOneQ 0 = Polynomial.X := by
  rw [lidstonePolyOneQ_def]
  simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    Polynomial.bernoulli_one, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0),
    map_one, one_mul]
  ring

private lemma lidstonePolyOneQ_comp_neg (k : ℕ) :
    (lidstonePolyOneQ k).comp (-Polynomial.X) = -lidstonePolyOneQ k := by
  rw [lidstonePolyOneQ_def, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc]
  have harg : (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)).comp (-Polynomial.X) =
      ((1 : ℚ[X]) - Polynomial.X).comp (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)) := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.one_comp,
      Polynomial.X_comp, Polynomial.sub_comp]
    rw [mul_add, mul_one, mul_add, mul_one, mul_neg, sub_add_eq_sub_sub]
    have h1 : (1 : ℚ[X]) - Polynomial.C (2⁻¹ : ℚ) = Polynomial.C (2⁻¹ : ℚ) := by
      rw [← map_one Polynomial.C, ← map_sub]
      norm_num
    rw [h1]
    ring
  rw [harg, ← Polynomial.comp_assoc, Polynomial.bernoulli_comp_one_sub_X]
  have hneg : ((-1 : ℚ[X]) ^ (2 * k + 1)) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hneg, neg_one_mul, Polynomial.neg_comp, mul_neg]

private lemma lidstonePolyOneQ_eval_zero (k : ℕ) : (lidstonePolyOneQ k).eval 0 = 0 := by
  have h := congrArg (Polynomial.eval 0) (lidstonePolyOneQ_comp_neg k)
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero] at h
  linarith

private lemma lidstonePolyOneQ_eval_one_succ (k : ℕ) :
    (lidstonePolyOneQ (k + 1)).eval 1 = 0 := by
  rw [lidstonePolyOneQ_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X]
  have harg : (2⁻¹ : ℚ) * (1 + 1) = 1 := by norm_num
  rw [harg, Polynomial.bernoulli_eval_one,
    bernoulli'_eq_zero_of_odd ⟨k + 1, by omega⟩ (by omega), mul_zero]

/-- The base Lidstone polynomial is $\Lambda_{0, 1}(X) = X$. -/
@[simp]
theorem lidstonePolyOne_zero : lidstonePolyOne 0 = Polynomial.X := by
  rw [lidstonePolyOne_def, lidstonePolyOneQ_zero, Polynomial.map_X]

/-- The base complementary Lidstone polynomial is $\Lambda_{0, 0}(X) = 1 - X$. -/
@[simp]
theorem lidstonePolyZero_zero : lidstonePolyZero 0 = 1 - Polynomial.X := by
  rw [lidstonePolyZero_eq_comp_one_sub, lidstonePolyOne_zero, Polynomial.X_comp]

/-- The second derivative of $\Lambda_{2(k + 1), 1}$ equals $\Lambda_{2k, 1}$. -/
@[simp]
theorem derivative_derivative_lidstonePolyOne_succ (k : ℕ) :
    Polynomial.derivative (Polynomial.derivative (lidstonePolyOne (k + 1))) =
      lidstonePolyOne k := by
  rw [lidstonePolyOne_def, lidstonePolyOne_def, Polynomial.derivative_map,
    Polynomial.derivative_map, derivative_derivative_lidstonePolyOneQ_succ]

/-- The `2j`-th derivative of $\Lambda_{2k, 1}$ is $\Lambda_{2(k - j), 1}$ when `j ≤ k` and `0`
otherwise. -/
theorem iterate_derivative_even_lidstonePolyOne (k j : ℕ) :
    Polynomial.derivative^[2 * j] (lidstonePolyOne k) =
      if j ≤ k then lidstonePolyOne (k - j) else 0 := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply, Function.iterate_one]
    cases k with
    | zero =>
      simp [lidstonePolyOne_zero]
    | succ k =>
      rw [derivative_derivative_lidstonePolyOne_succ, ih k]
      simp

/-- Every Lidstone polynomial $\Lambda_{2k, 1}$ vanishes at `0`. -/
@[simp]
theorem lidstonePolyOne_eval_zero (k : ℕ) : (lidstonePolyOne k).eval 0 = 0 := by
  rw [lidstonePolyOne_def, ← map_zero (algebraMap ℚ ℂ), Polynomial.eval_map_apply,
    lidstonePolyOneQ_eval_zero, map_zero]

/-- For every `k : ℕ`, $\Lambda_{2(k + 1), 1}(1) = 0$. -/
@[simp]
theorem lidstonePolyOne_eval_one_succ (k : ℕ) : (lidstonePolyOne (k + 1)).eval 1 = 0 := by
  rw [lidstonePolyOne_def, ← map_one (algebraMap ℚ ℂ), Polynomial.eval_map_apply,
    lidstonePolyOneQ_eval_one_succ, map_zero]

/-- All even-order algebraic derivatives of $\Lambda_{2k, 1}$ vanish at `0`. -/
@[simp]
theorem iteratedDeriv_even_lidstonePolyOne_zero (k j : ℕ) :
    (Polynomial.derivative^[2 * j] (lidstonePolyOne k)).eval 0 = 0 := by
  rw [iterate_derivative_even_lidstonePolyOne]
  split_ifs
  · exact lidstonePolyOne_eval_zero _
  · exact Polynomial.eval_zero

/-- The `2j`-th algebraic derivative of $\Lambda_{2k, 1}$ at `1` equals the Kronecker delta
`if j = k then 1 else 0`. -/
@[simp]
theorem iteratedDeriv_even_lidstonePolyOne_one (k j : ℕ) :
    (Polynomial.derivative^[2 * j] (lidstonePolyOne k)).eval 1 = if j = k then 1 else 0 := by
  rw [iterate_derivative_even_lidstonePolyOne]
  by_cases hjk : j = k
  · subst hjk
    simp
  · split_ifs with hle
    · have hpos : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
      rcases hpos with ⟨d, hd⟩
      rw [hd]
      exact lidstonePolyOne_eval_one_succ d
    · exact Polynomial.eval_zero

/-- The `2j`-th algebraic derivative of $\Lambda_{2k, 0}$ at `0` equals the Kronecker delta
`if j = k then 1 else 0`. -/
@[simp]
theorem iteratedDeriv_even_lidstonePolyZero_zero (k j : ℕ) :
    (Polynomial.derivative^[2 * j] (lidstonePolyZero k)).eval 0 = if j = k then 1 else 0 := by
  rw [lidstonePolyZero_eq_comp_one_sub, Polynomial.iterate_derivative_comp_one_sub_X]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, sub_zero]
  rw [pow_mul, neg_one_sq, one_pow, one_mul, iteratedDeriv_even_lidstonePolyOne_one]

/-- All even-order algebraic derivatives of $\Lambda_{2k, 0}$ vanish at `1`. -/
@[simp]
theorem iteratedDeriv_even_lidstonePolyZero_one (k j : ℕ) :
    (Polynomial.derivative^[2 * j] (lidstonePolyZero k)).eval 1 = 0 := by
  rw [lidstonePolyZero_eq_comp_one_sub, Polynomial.iterate_derivative_comp_one_sub_X]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, sub_self]
  rw [iteratedDeriv_even_lidstonePolyOne_zero, mul_zero]

/-- Analytic `iteratedDeriv` form: all even-order derivatives of $\Lambda_{2k, 1}$ vanish at `0`. -/
@[simp]
theorem iteratedDeriv_even_lidstonePolyOne_eval_zero (k j : ℕ) :
    iteratedDeriv (2 * j) (lidstonePolyOne k).eval 0 = 0 := by
  rw [iteratedDeriv_polynomial_eval, iteratedDeriv_even_lidstonePolyOne_zero]

/-- Analytic `iteratedDeriv` form: the `2j`-th derivative of $\Lambda_{2k, 1}$ at `1` equals
`if j = k then 1 else 0`. -/
@[simp]
theorem iteratedDeriv_even_lidstonePolyOne_eval_one (k j : ℕ) :
    iteratedDeriv (2 * j) (lidstonePolyOne k).eval 1 = if j = k then 1 else 0 := by
  rw [iteratedDeriv_polynomial_eval, iteratedDeriv_even_lidstonePolyOne_one]

/-- Analytic `iteratedDeriv` form: the `2j`-th derivative of $\Lambda_{2k, 0}$ at `0` equals
`if j = k then 1 else 0`. -/
theorem iteratedDeriv_even_lidstonePolyZero_eval_zero (k j : ℕ) :
    iteratedDeriv (2 * j) (lidstonePolyZero k).eval 0 = if j = k then 1 else 0 := by
  rw [iteratedDeriv_polynomial_eval, iteratedDeriv_even_lidstonePolyZero_zero]

/-- Analytic `iteratedDeriv` form: all even-order derivatives of $\Lambda_{2k, 0}$ vanish at `1`. -/
theorem iteratedDeriv_even_lidstonePolyZero_eval_one (k j : ℕ) :
    iteratedDeriv (2 * j) (lidstonePolyZero k).eval 1 = 0 := by
  rw [iteratedDeriv_polynomial_eval, iteratedDeriv_even_lidstonePolyZero_one]

/-- Uniqueness characterization of $\Lambda_{2k, 1}$: any complex polynomial whose even-order
derivatives vanish at `0` and equal $\delta_{j, k}$ at `1` equals `lidstonePolyOne k`. -/
theorem eq_lidstonePolyOne_of_iteratedDeriv_even {k : ℕ} {p : ℂ[X]}
    (hp : ∀ j : ℕ, (Polynomial.derivative^[2 * j] p).eval 0 = 0 ∧
      (Polynomial.derivative^[2 * j] p).eval 1 = if j = k then 1 else 0) :
    p = lidstonePolyOne k := by
  have hdiff : p - lidstonePolyOne k = 0 := by
    apply eq_zero_of_iteratedDeriv_even_eval_zero_one
    intro j
    rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      (hp j).1, (hp j).2, iteratedDeriv_even_lidstonePolyOne_zero,
      iteratedDeriv_even_lidstonePolyOne_one, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  exact sub_eq_zero.mp hdiff

/-- Uniqueness characterization of $\Lambda_{2k, 0}$: any complex polynomial whose even-order
derivatives equal $\delta_{j, k}$ at `0` and vanish at `1` equals `lidstonePolyZero k`. -/
theorem eq_lidstonePolyZero_of_iteratedDeriv_even {k : ℕ} {p : ℂ[X]}
    (hp : ∀ j : ℕ, (Polynomial.derivative^[2 * j] p).eval 0 = (if j = k then 1 else 0) ∧
      (Polynomial.derivative^[2 * j] p).eval 1 = 0) :
    p = lidstonePolyZero k := by
  have hdiff : p - lidstonePolyZero k = 0 := by
    apply eq_zero_of_iteratedDeriv_even_eval_zero_one
    intro j
    rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      (hp j).1, (hp j).2, iteratedDeriv_even_lidstonePolyZero_zero,
      iteratedDeriv_even_lidstonePolyZero_one, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  exact sub_eq_zero.mp hdiff

/-- Existence and uniqueness of the `k`-th Lidstone polynomial $\Lambda_{2k, 1}$ characterized
by its Kronecker delta even-order derivatives at `0` and `1`. -/
theorem existsUnique_lidstonePolyOne (k : ℕ) :
    ∃! p : ℂ[X], ∀ j : ℕ,
      (Polynomial.derivative^[2 * j] p).eval 0 = 0 ∧
      (Polynomial.derivative^[2 * j] p).eval 1 = if j = k then 1 else 0 :=
  ⟨lidstonePolyOne k,
    fun j ↦ ⟨iteratedDeriv_even_lidstonePolyOne_zero k j,
      iteratedDeriv_even_lidstonePolyOne_one k j⟩,
    fun _ hp ↦ eq_lidstonePolyOne_of_iteratedDeriv_even hp⟩

/-- Existence and uniqueness of the `k`-th complementary Lidstone polynomial $\Lambda_{2k, 0}$
characterized by its Kronecker delta even-order derivatives at `0` and `1`. -/
theorem existsUnique_lidstonePolyZero (k : ℕ) :
    ∃! p : ℂ[X], ∀ j : ℕ,
      (Polynomial.derivative^[2 * j] p).eval 0 = (if j = k then 1 else 0) ∧
      (Polynomial.derivative^[2 * j] p).eval 1 = 0 :=
  ⟨lidstonePolyZero k,
    fun j ↦ ⟨iteratedDeriv_even_lidstonePolyZero_zero k j,
      iteratedDeriv_even_lidstonePolyZero_one k j⟩,
    fun _ hp ↦ eq_lidstonePolyZero_of_iteratedDeriv_even hp⟩

/-! ### Lidstone expansion of polynomials -/

/-- The Lidstone expansion of an arbitrary complex polynomial `f` as a finite linear combination
of the Lidstone polynomials $\Lambda_{2k, 0}$ and $\Lambda_{2k, 1}$. -/
theorem lidstone_expansion_polynomial (f : ℂ[X]) :
    f =
      ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
        Polynomial.C ((Polynomial.derivative^[2 * k] f).eval 0) * lidstonePolyZero k +
      ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
        Polynomial.C ((Polynomial.derivative^[2 * k] f).eval 1) * lidstonePolyOne k := by
  set rhs : ℂ[X] :=
    ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
      Polynomial.C ((Polynomial.derivative^[2 * k] f).eval 0) * lidstonePolyZero k +
    ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
      Polynomial.C ((Polynomial.derivative^[2 * k] f).eval 1) * lidstonePolyOne k
  have hdiff : f - rhs = 0 := by
    apply eq_zero_of_iteratedDeriv_even_eval_zero_one
    intro j
    have hrhs0 : (Polynomial.derivative^[2 * j] rhs).eval 0 =
        (Polynomial.derivative^[2 * j] f).eval 0 := by
      simp only [rhs, iterate_derivative_add, Polynomial.iterate_derivative_sum,
        Polynomial.iterate_derivative_C_mul, Polynomial.eval_add, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, iteratedDeriv_even_lidstonePolyZero_zero,
        iteratedDeriv_even_lidstonePolyOne_zero, mul_zero, Finset.sum_const_zero, add_zero,
        mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hj
      · rfl
      · have hgt : f.natDegree < 2 * j := by omega
        rw [Polynomial.iterate_derivative_eq_zero hgt, Polynomial.eval_zero]
    have hrhs1 : (Polynomial.derivative^[2 * j] rhs).eval 1 =
        (Polynomial.derivative^[2 * j] f).eval 1 := by
      simp only [rhs, iterate_derivative_add, Polynomial.iterate_derivative_sum,
        Polynomial.iterate_derivative_C_mul, Polynomial.eval_add, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, iteratedDeriv_even_lidstonePolyZero_one,
        iteratedDeriv_even_lidstonePolyOne_one, mul_zero, Finset.sum_const_zero, zero_add,
        mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hj
      · rfl
      · have hgt : f.natDegree < 2 * j := by omega
        rw [Polynomial.iterate_derivative_eq_zero hgt, Polynomial.eval_zero]
    rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      hrhs0, hrhs1, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  exact sub_eq_zero.mp hdiff

/-- Pointwise finite Lidstone expansion of a complex polynomial `f` using analytic iterated
derivatives. -/
theorem lidstone_expansion_polynomial_eval (f : ℂ[X]) (z : ℂ) :
    f.eval z =
      ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
        iteratedDeriv (2 * k) f.eval 0 * (lidstonePolyZero k).eval z +
      ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
        iteratedDeriv (2 * k) f.eval 1 * (lidstonePolyOne k).eval z := by
  have h := congrArg (Polynomial.eval z) (lidstone_expansion_polynomial f)
  simpa only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, iteratedDeriv_polynomial_eval] using h

/-- `HasSum` form of the Lidstone expansion of a complex polynomial at `z : ℂ`. -/
theorem hasSum_lidstone_expansion_polynomial_eval (f : ℂ[X]) (z : ℂ) :
    HasSum
      (fun k : ℕ ↦
        iteratedDeriv (2 * k) f.eval 0 * (lidstonePolyZero k).eval z +
        iteratedDeriv (2 * k) f.eval 1 * (lidstonePolyOne k).eval z)
      (f.eval z) := by
  rw [lidstone_expansion_polynomial_eval f z, ← Finset.sum_add_distrib]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [Finset.mem_range] at hk
  have hgt : f.natDegree < 2 * k := by omega
  rw [iteratedDeriv_polynomial_eval, iteratedDeriv_polynomial_eval,
    Polynomial.iterate_derivative_eq_zero hgt, Polynomial.eval_zero, Polynomial.eval_zero,
    zero_mul, zero_mul, add_zero]

/-- Unconditional series (`tsum`) form of the Lidstone expansion of a complex polynomial `f`. -/
theorem lidstone_expansion_polynomial_eval_tsum (f : ℂ[X]) (z : ℂ) :
    f.eval z =
      (∑' k : ℕ, iteratedDeriv (2 * k) f.eval 0 * (lidstonePolyZero k).eval z) +
      (∑' k : ℕ, iteratedDeriv (2 * k) f.eval 1 * (lidstonePolyOne k).eval z) := by
  have h0 : (∑' k : ℕ, iteratedDeriv (2 * k) f.eval 0 * (lidstonePolyZero k).eval z) =
      ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
        iteratedDeriv (2 * k) f.eval 0 * (lidstonePolyZero k).eval z := by
    apply tsum_eq_sum
    intro k hk
    rw [Finset.mem_range] at hk
    have hgt : f.natDegree < 2 * k := by omega
    rw [iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_eq_zero hgt,
      Polynomial.eval_zero, zero_mul]
  have h1 : (∑' k : ℕ, iteratedDeriv (2 * k) f.eval 1 * (lidstonePolyOne k).eval z) =
      ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
        iteratedDeriv (2 * k) f.eval 1 * (lidstonePolyOne k).eval z := by
    apply tsum_eq_sum
    intro k hk
    rw [Finset.mem_range] at hk
    have hgt : f.natDegree < 2 * k := by omega
    rw [iteratedDeriv_polynomial_eval, Polynomial.iterate_derivative_eq_zero hgt,
      Polynomial.eval_zero, zero_mul]
  rw [h0, h1, lidstone_expansion_polynomial_eval]

/-- Existential formulation of Lidstone's theorem: there exist two sequences of complex
polynomials `Λ₀, Λ₁ : ℕ → ℂ[X]` such that every complex polynomial `f` is expanded as a finite
Lidstone sum in terms of its even-order derivatives at `0` and `1`. -/
theorem exists_lidstone_basis_sequences :
    ∃ Λ₀ Λ₁ : ℕ → ℂ[X], ∀ (f : ℂ[X]) (z : ℂ),
      f.eval z =
        ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
          iteratedDeriv (2 * k) f.eval 0 * (Λ₀ k).eval z +
        ∑ k ∈ Finset.range (f.natDegree / 2 + 1),
          iteratedDeriv (2 * k) f.eval 1 * (Λ₁ k).eval z :=
  ⟨lidstonePolyZero, lidstonePolyOne, lidstone_expansion_polynomial_eval⟩

/-! ### Differential equation characterization and sharpness -/

/-- Any sequence `L : ℕ → ℂ[X]` satisfying `L 0 = X`, `L''_{k+1} = L_k`, and
`L_{k+1}(0) = L_{k+1}(1) = 0` for all `k` coincides with `lidstonePolyOne`. -/
theorem eq_lidstonePolyOne_of_ode (L : ℕ → ℂ[X])
    (h0 : L 0 = Polynomial.X)
    (hode : ∀ k : ℕ, Polynomial.derivative (Polynomial.derivative (L (k + 1))) = L k)
    (hb0 : ∀ k : ℕ, (L (k + 1)).eval 0 = 0)
    (hb1 : ∀ k : ℕ, (L (k + 1)).eval 1 = 0) :
    ∀ k : ℕ, L k = lidstonePolyOne k := by
  intro k
  induction k with
  | zero => rw [h0, lidstonePolyOne_zero]
  | succ k ih =>
    have hdiff_dd :
        Polynomial.derivative
          (Polynomial.derivative (L (k + 1) - lidstonePolyOne (k + 1))) = 0 := by
      simp only [Polynomial.derivative_sub, hode k, derivative_derivative_lidstonePolyOne_succ k,
        ih, sub_self]
    have hzero : L (k + 1) - lidstonePolyOne (k + 1) = 0 :=
      eq_zero_of_second_derivative_eq_zero_eval_zero_one hdiff_dd
        (by rw [Polynomial.eval_sub, hb0, lidstonePolyOne_eval_zero, sub_self])
        (by rw [Polynomial.eval_sub, hb1, lidstonePolyOne_eval_one_succ, sub_self])
    exact sub_eq_zero.mp hzero

private noncomputable def integratePoly (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i / ((i + 1 : ℕ) : ℂ)) * Polynomial.X ^ (i + 1)

private lemma derivative_integratePoly (p : ℂ[X]) :
    Polynomial.derivative (integratePoly p) = p := by
  rw [integratePoly, Polynomial.derivative_sum]
  ext n
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i : ℕ,
      (Polynomial.derivative
        (Polynomial.C (p.coeff i / ((i + 1 : ℕ) : ℂ)) * Polynomial.X ^ (i + 1))).coeff n =
      if i = n then p.coeff n else 0 := by
    intro i
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← Polynomial.C_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)),
      Nat.add_sub_cancel, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2
    · subst h1; rfl
    · omega
    · omega
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Finset.mem_range] at hn
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private noncomputable def doubleIntegralZeroOne (p : ℂ[X]) : ℂ[X] :=
  let q := integratePoly (integratePoly p)
  q - Polynomial.C (q.eval 0) - Polynomial.C (q.eval 1 - q.eval 0) * Polynomial.X

private lemma derivative_derivative_doubleIntegralZeroOne (p : ℂ[X]) :
    Polynomial.derivative (Polynomial.derivative (doubleIntegralZeroOne p)) = p := by
  dsimp only [doubleIntegralZeroOne]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one,
    derivative_integratePoly]

private lemma doubleIntegralZeroOne_eval_zero (p : ℂ[X]) :
    (doubleIntegralZeroOne p).eval 0 = 0 := by
  dsimp only [doubleIntegralZeroOne]
  simp

private lemma doubleIntegralZeroOne_eval_one (p : ℂ[X]) :
    (doubleIntegralZeroOne p).eval 1 = 0 := by
  dsimp only [doubleIntegralZeroOne]
  simp

/-- Sharpness of the initial condition `L 0 = X`: for any initial polynomial `A : ℂ[X]`, there is
a unique sequence `L : ℕ → ℂ[X]` satisfying `L 0 = A`, `L''_{k+1} = L_k`, and
`L_{k+1}(0) = L_{k+1}(1) = 0` for all `k`. -/
theorem existsUnique_seq_of_ode_initial (A : ℂ[X]) :
    ∃! L : ℕ → ℂ[X],
      L 0 = A ∧
      (∀ k : ℕ, Polynomial.derivative (Polynomial.derivative (L (k + 1))) = L k) ∧
      (∀ k : ℕ, (L (k + 1)).eval 0 = 0) ∧
      (∀ k : ℕ, (L (k + 1)).eval 1 = 0) := by
  let L0 : ℕ → ℂ[X] := fun k ↦ Nat.rec A (fun _ prev ↦ doubleIntegralZeroOne prev) k
  refine ⟨L0, ⟨rfl, fun k ↦ derivative_derivative_doubleIntegralZeroOne (L0 k),
    fun k ↦ doubleIntegralZeroOne_eval_zero (L0 k),
    fun k ↦ doubleIntegralZeroOne_eval_one (L0 k)⟩, ?_⟩
  rintro L ⟨h0, hode, hb0, hb1⟩
  funext k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hL0 : L0 (k + 1) = doubleIntegralZeroOne (L0 k) := rfl
    have hdiff_dd :
        Polynomial.derivative (Polynomial.derivative (L (k + 1) - L0 (k + 1))) = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_sub, hode k, hL0,
        derivative_derivative_doubleIntegralZeroOne (L0 k), ih, sub_self]
    have hzero : L (k + 1) - L0 (k + 1) = 0 :=
      eq_zero_of_second_derivative_eq_zero_eval_zero_one hdiff_dd
        (by rw [Polynomial.eval_sub, hb0, hL0, doubleIntegralZeroOne_eval_zero, sub_self])
        (by rw [Polynomial.eval_sub, hb1, hL0, doubleIntegralZeroOne_eval_one, sub_self])
    exact sub_eq_zero.mp hzero

/-! ### Parity, degree, leading coefficient, and nonvanishing -/

/-- Every Lidstone polynomial $\Lambda_{2k, 1}$ is odd:
$\Lambda_{2k, 1}(-X) = -\Lambda_{2k, 1}(X)$. -/
theorem lidstonePolyOne_comp_neg (k : ℕ) :
    (lidstonePolyOne k).comp (-Polynomial.X) = -lidstonePolyOne k := by
  rw [lidstonePolyOne_def, ← Polynomial.map_X (algebraMap ℚ ℂ), ← Polynomial.map_neg,
    ← Polynomial.map_comp, lidstonePolyOneQ_comp_neg, Polynomial.map_neg]

/-- Pointwise oddness: $\Lambda_{2k, 1}(-z) = -\Lambda_{2k, 1}(z)$ for all $z \in \mathbb{C}$. -/
@[simp]
theorem lidstonePolyOne_eval_neg (k : ℕ) (z : ℂ) :
    (lidstonePolyOne k).eval (-z) = -(lidstonePolyOne k).eval z := by
  have h := congrArg (Polynomial.eval z) (lidstonePolyOne_comp_neg k)
  simpa only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] using h

private lemma natDegree_bernoulli (n : ℕ) : (Polynomial.bernoulli n).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [Polynomial.coeff_bernoulli]
    simp [show ¬ m ≤ n by omega]
  · rw [Polynomial.coeff_bernoulli]
    simp

private lemma leadingCoeff_bernoulli (n : ℕ) : (Polynomial.bernoulli n).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_bernoulli, Polynomial.coeff_bernoulli]
  simp

private lemma natDegree_lidstonePolyOneQ (k : ℕ) :
    (lidstonePolyOneQ k).natDegree = 2 * k + 1 := by
  rw [lidstonePolyOneQ_def]
  have hc : (2 : ℚ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
  have hlin_deg : (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (2⁻¹ : ℚ) ≠ 0), add_comm,
      ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp, natDegree_bernoulli, hlin_deg,
    mul_one]

private lemma leadingCoeff_lidstonePolyOneQ (k : ℕ) :
    (lidstonePolyOneQ k).leadingCoeff = (((2 * k + 1).factorial : ℚ))⁻¹ := by
  rw [lidstonePolyOneQ_def]
  have hlin_deg : (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (2⁻¹ : ℚ) ≠ 0), add_comm,
      ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hlin_lead : (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)).leadingCoeff = 2⁻¹ := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, add_comm,
      ← Polynomial.C_1, Polynomial.leadingCoeff_X_add_C, mul_one]
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_comp (by omega), leadingCoeff_bernoulli, natDegree_bernoulli,
    hlin_lead, one_mul, inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity), one_div]

/-- The degree of $\Lambda_{2k, 1}$ is $2k + 1$. -/
@[simp]
theorem natDegree_lidstonePolyOne (k : ℕ) : (lidstonePolyOne k).natDegree = 2 * k + 1 := by
  rw [lidstonePolyOne_def, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
    natDegree_lidstonePolyOneQ]

/-- The degree of $\Lambda_{2k, 0}$ is $2k + 1$. -/
@[simp]
theorem natDegree_lidstonePolyZero (k : ℕ) : (lidstonePolyZero k).natDegree = 2 * k + 1 := by
  rw [lidstonePolyZero_eq_comp_one_sub, Polynomial.natDegree_comp, natDegree_lidstonePolyOne]
  have hdeg : (1 - Polynomial.X : ℂ[X]).natDegree = 1 := by
    rw [show (1 - Polynomial.X : ℂ[X]) = Polynomial.C (-1 : ℂ) * Polynomial.X + Polynomial.C 1 by
      simp [sub_eq_add_neg, add_comm]]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X (-1 : ℂ) (by norm_num)]
  rw [hdeg, mul_one]

/-- The leading coefficient of $\Lambda_{2k, 1}$ is $\frac{1}{(2k + 1)!}$. -/
@[simp]
theorem leadingCoeff_lidstonePolyOne (k : ℕ) :
    (lidstonePolyOne k).leadingCoeff = (((2 * k + 1).factorial : ℂ))⁻¹ := by
  rw [lidstonePolyOne_def, Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective,
    leadingCoeff_lidstonePolyOneQ]
  simp

/-- Every Lidstone polynomial $\Lambda_{2k, 1}$ is nonzero. -/
theorem lidstonePolyOne_ne_zero (k : ℕ) : lidstonePolyOne k ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_lidstonePolyOne, Polynomial.natDegree_zero] at this
  omega

/-- Every complementary Lidstone polynomial $\Lambda_{2k, 0}$ is nonzero. -/
theorem lidstonePolyZero_ne_zero (k : ℕ) : lidstonePolyZero k ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_lidstonePolyZero, Polynomial.natDegree_zero] at this
  omega

/-! ### Explicit low-degree Lidstone polynomials (`k = 1, 2`) -/

private lemma eq_lidstonePolyOne_succ_of_ode (k : ℕ) (p : ℂ[X])
    (hdd : Polynomial.derivative (Polynomial.derivative p) = lidstonePolyOne k)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) : p = lidstonePolyOne (k + 1) := by
  have hdiff_dd :
      Polynomial.derivative (Polynomial.derivative (p - lidstonePolyOne (k + 1))) = 0 := by
    simp only [Polynomial.derivative_sub, hdd, derivative_derivative_lidstonePolyOne_succ k,
      sub_self]
  exact sub_eq_zero.mp <| eq_zero_of_second_derivative_eq_zero_eval_zero_one hdiff_dd
    (by rw [Polynomial.eval_sub, h0, lidstonePolyOne_eval_zero, sub_self])
    (by rw [Polynomial.eval_sub, h1, lidstonePolyOne_eval_one_succ k, sub_self])

/-- Explicit formula $\Lambda_{2, 1}(X) = \frac{1}{6}(X^3 - X)$. -/
theorem lidstonePolyOne_one :
    lidstonePolyOne 1 = Polynomial.C (1 / 6 : ℂ) * (Polynomial.X ^ 3 - Polynomial.X) := by
  symm
  apply eq_lidstonePolyOne_succ_of_ode 0
  · rw [lidstonePolyOne_zero]
    simp only [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    norm_num
  · simp
  · simp

/-- Factored form $\Lambda_{2, 1}(X) = \frac{1}{6} X (X - 1)(X + 1)$. -/
theorem lidstonePolyOne_one_factored :
    lidstonePolyOne 1 =
      Polynomial.C (1 / 6 : ℂ) * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1) := by
  rw [lidstonePolyOne_one]
  ring

/-- Explicit formula $\Lambda_{2, 0}(X) = -\frac{1}{6} X^3 + \frac{1}{2} X^2 - \frac{1}{3} X$. -/
theorem lidstonePolyZero_one :
    lidstonePolyZero 1 =
      Polynomial.C (-1 / 6 : ℂ) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 3 : ℂ) * Polynomial.X := by
  rw [lidstonePolyZero_eq_comp_one_sub, lidstonePolyOne_one]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp]
  have h1 : Polynomial.C (-1 / 6 : ℂ) = -Polynomial.C (1 / 6 : ℂ) := by
    rw [← map_neg]; norm_num
  have h2 : Polynomial.C (1 / 2 : ℂ) = Polynomial.C (3 : ℂ) * Polynomial.C (1 / 6 : ℂ) := by
    rw [← map_mul]; norm_num
  have h3 : Polynomial.C (1 / 3 : ℂ) = Polynomial.C (2 : ℂ) * Polynomial.C (1 / 6 : ℂ) := by
    rw [← map_mul]; norm_num
  rw [h1, h2, h3]
  norm_num [map_ofNat]
  ring

/-- Factored form $\Lambda_{2, 0}(X) = -\frac{1}{6} X (X - 1)(X - 2)$. -/
theorem lidstonePolyZero_one_factored :
    lidstonePolyZero 1 =
      Polynomial.C (-1 / 6 : ℂ) * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  rw [lidstonePolyZero_one]
  have h2 : Polynomial.C (1 / 2 : ℂ) = Polynomial.C (-3 : ℂ) * Polynomial.C (-1 / 6 : ℂ) := by
    rw [← map_mul]; norm_num
  have h3 : Polynomial.C (1 / 3 : ℂ) = Polynomial.C (-2 : ℂ) * Polynomial.C (-1 / 6 : ℂ) := by
    rw [← map_mul]; norm_num
  rw [h2, h3]
  norm_num [map_ofNat]
  ring

/-- Explicit formula
$\Lambda_{4, 1}(X) = \frac{1}{120} X^5 - \frac{1}{36} X^3 + \frac{7}{360} X$. -/
theorem lidstonePolyOne_two :
    lidstonePolyOne 2 =
      Polynomial.C (1 / 120 : ℂ) * Polynomial.X ^ 5 -
      Polynomial.C (1 / 36 : ℂ) * Polynomial.X ^ 3 +
      Polynomial.C (7 / 360 : ℂ) * Polynomial.X := by
  symm
  apply eq_lidstonePolyOne_succ_of_ode 1
  · rw [lidstonePolyOne_one]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C, mul_one,
      add_zero]
    simp only [← mul_assoc, ← Polynomial.C_mul]
    have hc1 : Polynomial.C ((1 / 120 : ℂ) * (5 : ℕ) * ((5 - 1 : ℕ) : ℂ)) =
        Polynomial.C (1 / 6 : ℂ) := by
      congr 1; norm_num
    have hc2 : Polynomial.C ((1 / 36 : ℂ) * (3 : ℕ) * ((3 - 1 : ℕ) : ℂ)) =
        Polynomial.C (1 / 6 : ℂ) := by
      congr 1; norm_num
    rw [hc1, hc2]
    norm_num
    ring
  · simp
  · simp; norm_num

/-- Factored form $\Lambda_{4, 1}(X) = \frac{1}{360} X (X^2 - 1)(3 X^2 - 7)$. -/
theorem lidstonePolyOne_two_factored :
    lidstonePolyOne 2 =
      Polynomial.C (1 / 360 : ℂ) * Polynomial.X *
        (Polynomial.X ^ 2 - 1) * (3 * Polynomial.X ^ 2 - 7) := by
  rw [lidstonePolyOne_two]
  have h1 : Polynomial.C (1 / 120 : ℂ) = Polynomial.C (3 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h2 : Polynomial.C (1 / 36 : ℂ) = Polynomial.C (10 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h3 : Polynomial.C (7 / 360 : ℂ) = Polynomial.C (7 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  rw [h1, h2, h3]
  norm_num [map_ofNat]
  ring

/-- Explicit formula
$\Lambda_{4, 0}(X) = -\frac{1}{120} X^5 + \frac{1}{24} X^4 - \frac{1}{18} X^3 + \frac{1}{45} X$. -/
theorem lidstonePolyZero_two :
    lidstonePolyZero 2 =
      Polynomial.C (-1 / 120 : ℂ) * Polynomial.X ^ 5 +
      Polynomial.C (1 / 24 : ℂ) * Polynomial.X ^ 4 -
      Polynomial.C (1 / 18 : ℂ) * Polynomial.X ^ 3 +
      Polynomial.C (1 / 45 : ℂ) * Polynomial.X := by
  rw [lidstonePolyZero_eq_comp_one_sub, lidstonePolyOne_two]
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]
  have ha : Polynomial.C (1 / 120 : ℂ) = Polynomial.C (3 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have hb : Polynomial.C (1 / 36 : ℂ) = Polynomial.C (10 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have hc : Polynomial.C (7 / 360 : ℂ) = Polynomial.C (7 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h1 : Polynomial.C (-1 / 120 : ℂ) =
      Polynomial.C (-3 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h2 : Polynomial.C (1 / 24 : ℂ) =
      Polynomial.C (15 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h3 : Polynomial.C (1 / 18 : ℂ) =
      Polynomial.C (20 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h4 : Polynomial.C (1 / 45 : ℂ) =
      Polynomial.C (8 : ℂ) * Polynomial.C (1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  rw [ha, hb, hc, h1, h2, h3, h4]
  norm_num [map_ofNat]
  ring

/-- Factored form $\Lambda_{4, 0}(X) = -\frac{1}{360} X (X - 1)(X - 2)(3 X^2 - 6 X - 4)$. -/
theorem lidstonePolyZero_two_factored :
    lidstonePolyZero 2 =
      Polynomial.C (-1 / 360 : ℂ) * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) *
        (3 * Polynomial.X ^ 2 - 6 * Polynomial.X - 4) := by
  rw [lidstonePolyZero_two]
  have h1 : Polynomial.C (-1 / 120 : ℂ) =
      Polynomial.C (3 : ℂ) * Polynomial.C (-1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h2 : Polynomial.C (1 / 24 : ℂ) =
      Polynomial.C (-15 : ℂ) * Polynomial.C (-1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h3 : Polynomial.C (1 / 18 : ℂ) =
      Polynomial.C (-20 : ℂ) * Polynomial.C (-1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  have h4 : Polynomial.C (1 / 45 : ℂ) =
      Polynomial.C (-8 : ℂ) * Polynomial.C (-1 / 360 : ℂ) := by
    rw [← map_mul]; norm_num
  rw [h1, h2, h3, h4]
  norm_num [map_ofNat]
  ring

/-! ### Recurrence formulas (Section 4) -/

private lemma descFactorial_eq_div_factorial_complex {n r : ℕ} (hr : r ≤ n) :
    ((n.descFactorial r : ℕ) : ℂ) = (n.factorial : ℂ) / ((n - r).factorial : ℂ) := by
  have h := Nat.factorial_mul_descFactorial hr
  have hne : ((n - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hne]
  exact_mod_cast (mul_comm _ _).trans h

/-- Expansion of odd monomials in the Lidstone basis:
$X^{2k + 1} = \sum_{j = 0}^{k} \frac{(2k + 1)!}{(2k - 2j + 1)!} \Lambda_{2j, 1}(X)$. -/
theorem X_pow_two_mul_add_one_eq_sum_lidstonePolyOne (k : ℕ) :
    (Polynomial.X : ℂ[X]) ^ (2 * k + 1) =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (((2 * k + 1).factorial : ℂ) / ((2 * k - 2 * j + 1).factorial : ℂ)) *
          lidstonePolyOne j := by
  have hexp := lidstone_expansion_polynomial ((Polynomial.X : ℂ[X]) ^ (2 * k + 1))
  have hdeg : ((Polynomial.X : ℂ[X]) ^ (2 * k + 1)).natDegree / 2 + 1 = k + 1 := by
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [hdeg] at hexp
  have hsum0 : ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((Polynomial.derivative^[2 * j] ((Polynomial.X : ℂ[X]) ^ (2 * k + 1))).eval 0) *
        lidstonePolyZero j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), mul_zero, map_zero, zero_mul]
  rw [hsum0, zero_add] at hexp
  rw [hexp]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    descFactorial_eq_div_factorial_complex (by omega),
    show 2 * k + 1 - 2 * j = 2 * k - 2 * j + 1 by omega]

/-- Inductive recurrence formula for the Lidstone polynomials:
$\Lambda_{2k, 1}(X) = \frac{X^{2k + 1}}{(2k + 1)!}
- \sum_{j = 0}^{k - 1} \frac{1}{(2k - 2j + 1)!} \Lambda_{2j, 1}(X)$. -/
theorem lidstonePolyOne_recurrence (k : ℕ) :
    lidstonePolyOne k =
      Polynomial.C ((((2 * k + 1).factorial : ℂ))⁻¹) * Polynomial.X ^ (2 * k + 1) -
      ∑ j ∈ Finset.range k,
        Polynomial.C ((((2 * k - 2 * j + 1).factorial : ℂ))⁻¹) * lidstonePolyOne j := by
  have h := X_pow_two_mul_add_one_eq_sum_lidstonePolyOne k
  rw [Finset.sum_range_succ] at h
  have hlast :
      Polynomial.C (((2 * k + 1).factorial : ℂ) / ((2 * k - 2 * k + 1).factorial : ℂ)) *
        lidstonePolyOne k =
      Polynomial.C (((2 * k + 1).factorial : ℂ)) * lidstonePolyOne k := by
    simp
  rw [hlast] at h
  have hscale := congrArg (fun p ↦ Polynomial.C ((((2 * k + 1).factorial : ℂ))⁻¹) * p) h
  rw [mul_add, Finset.mul_sum, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one, one_mul] at hscale
  have hsum :
      ∑ j ∈ Finset.range k,
        Polynomial.C ((((2 * k + 1).factorial : ℂ))⁻¹) *
          (Polynomial.C (((2 * k + 1).factorial : ℂ) / ((2 * k - 2 * j + 1).factorial : ℂ)) *
            lidstonePolyOne j) =
      ∑ j ∈ Finset.range k,
        Polynomial.C ((((2 * k - 2 * j + 1).factorial : ℂ))⁻¹) * lidstonePolyOne j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hfac : ((2 * k + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [hsum] at hscale
  exact eq_sub_of_add_eq' hscale.symm

/-- Recurrence relating even powers to $\Lambda_{2k, 0}$ and $\Lambda_{2j, 1}$:
$\frac{X^{2k}}{(2k)!} = \Lambda_{2k, 0}(X)
+ \sum_{j = 0}^{k} \frac{1}{(2k - 2j)!} \Lambda_{2j, 1}(X)$. -/
theorem X_pow_two_mul_div_factorial_eq_lidstonePolyZero_add_sum (k : ℕ) :
    Polynomial.C ((((2 * k).factorial : ℂ))⁻¹) * Polynomial.X ^ (2 * k) =
      lidstonePolyZero k +
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((((2 * k - 2 * j).factorial : ℂ))⁻¹) * lidstonePolyOne j := by
  have hexp := lidstone_expansion_polynomial ((Polynomial.X : ℂ[X]) ^ (2 * k))
  have hdeg : ((Polynomial.X : ℂ[X]) ^ (2 * k)).natDegree / 2 + 1 = k + 1 := by
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [hdeg] at hexp
  have hsum0 : ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((Polynomial.derivative^[2 * j] ((Polynomial.X : ℂ[X]) ^ (2 * k))).eval 0) *
        lidstonePolyZero j =
      Polynomial.C (((2 * k).factorial : ℂ)) * lidstonePolyZero k := by
    rw [Finset.sum_range_succ]
    have hprev : ∑ j ∈ Finset.range k,
        Polynomial.C ((Polynomial.derivative^[2 * j] ((Polynomial.X : ℂ[X]) ^ (2 * k))).eval 0) *
          lidstonePolyZero j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), mul_zero, map_zero, zero_mul]
    rw [hprev, zero_add, Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self]
  have hsum1 : ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((Polynomial.derivative^[2 * j] ((Polynomial.X : ℂ[X]) ^ (2 * k))).eval 1) *
        lidstonePolyOne j =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (((2 * k).factorial : ℂ) / ((2 * k - 2 * j).factorial : ℂ)) *
          lidstonePolyOne j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
      descFactorial_eq_div_factorial_complex (by omega)]
  rw [hsum0, hsum1] at hexp
  have hscale := congrArg (fun p ↦ Polynomial.C ((((2 * k).factorial : ℂ))⁻¹) * p) hexp
  rw [mul_add, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one, one_mul,
    Finset.mul_sum] at hscale
  rw [hscale]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  have hfac : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-! ### Bernoulli representation and shift identities (Section 6) -/

/-- Pointwise Bernoulli polynomial formula for $\Lambda_{2k, 1}$:
$\Lambda_{2k, 1}(z) = \frac{2^{2k + 1}}{(2k + 1)!} B_{2k + 1}\!\left(\frac{1 + z}{2}\right)$. -/
theorem lidstonePolyOne_eval_eq_bernoulli (k : ℕ) (z : ℂ) :
    (lidstonePolyOne k).eval z =
      ((2 : ℂ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) *
        ((Polynomial.bernoulli (2 * k + 1)).map (algebraMap ℚ ℂ)).eval ((1 + z) / 2) := by
  rw [lidstonePolyOne_def, lidstonePolyOneQ_def, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X]
  simp only [map_div₀, map_pow, map_ofNat, map_natCast, map_inv₀]
  rw [inv_mul_eq_div]

/-- Polynomial shift identity:
$\Lambda_{2k, 1}(X + 1) - \Lambda_{2k, 1}(X - 1) = \frac{2}{(2k)!} X^{2k}$. -/
theorem lidstonePolyOne_shift_sub (k : ℕ) :
    (lidstonePolyOne k).comp (Polynomial.X + 1) - (lidstonePolyOne k).comp (Polynomial.X - 1) =
      Polynomial.C ((2 : ℂ) / ((2 * k).factorial : ℂ)) * Polynomial.X ^ (2 * k) := by
  have hQ :
      (lidstonePolyOneQ k).comp (Polynomial.X + 1) -
        (lidstonePolyOneQ k).comp (Polynomial.X - 1) =
      Polynomial.C ((2 : ℚ) / ((2 * k).factorial : ℚ)) * Polynomial.X ^ (2 * k) := by
    rw [lidstonePolyOneQ_def, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.comp_assoc, ← mul_sub]
    have hplus : (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)).comp (Polynomial.X + 1) =
        ((1 : ℚ[X]) + Polynomial.X).comp (Polynomial.C (2⁻¹ : ℚ) * Polynomial.X) := by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
        Polynomial.one_comp, Polynomial.X_comp]
      have hhalf : Polynomial.C (2⁻¹ : ℚ) + Polynomial.C (2⁻¹ : ℚ) = (1 : ℚ[X]) := by
        rw [← map_add, ← map_one Polynomial.C]
        congr 1
        norm_num
      calc Polynomial.C (2⁻¹ : ℚ) * (1 + (Polynomial.X + 1))
          = (Polynomial.C (2⁻¹ : ℚ) + Polynomial.C (2⁻¹ : ℚ)) +
              Polynomial.C (2⁻¹ : ℚ) * Polynomial.X := by ring
        _ = 1 + Polynomial.C (2⁻¹ : ℚ) * Polynomial.X := by rw [hhalf]
    have hminus : (Polynomial.C (2⁻¹ : ℚ) * (1 + Polynomial.X)).comp (Polynomial.X - 1) =
        Polynomial.C (2⁻¹ : ℚ) * Polynomial.X := by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
        Polynomial.one_comp, Polynomial.X_comp]
      ring
    rw [hplus, hminus, ← Polynomial.comp_assoc, Polynomial.bernoulli_comp_one_add_X,
      Polynomial.add_comp, add_sub_cancel_left, nsmul_eq_mul, Polynomial.mul_comp,
      Polynomial.natCast_comp, Polynomial.pow_comp, Polynomial.X_comp,
      show 2 * k + 1 - 1 = 2 * k by omega, mul_pow, ← map_pow]
    rw [← mul_assoc, ← mul_assoc,
      show ((2 * k + 1 : ℕ) : ℚ[X]) = Polynomial.C ((2 * k + 1 : ℕ) : ℚ) by
        exact (Polynomial.C_eq_natCast _).symm,
      ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, inv_pow]
    have hfac : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hQ
  simp only [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    map_div₀, map_ofNat, map_natCast] at hmap
  exact hmap

/-- Pointwise shift identity:
$\Lambda_{2k, 1}(z + 1) - \Lambda_{2k, 1}(z - 1) = 2 \frac{z^{2k}}{(2k)!}$ for all
$z \in \mathbb{C}$. -/
theorem lidstonePolyOne_eval_shift_sub (k : ℕ) (z : ℂ) :
    (lidstonePolyOne k).eval (z + 1) - (lidstonePolyOne k).eval (z - 1) =
      2 * (z ^ (2 * k) / ((2 * k).factorial : ℂ)) := by
  have h := congrArg (Polynomial.eval z) (lidstonePolyOne_shift_sub k)
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at h
  rw [h]
  ring

end Papers.arxiv_2303_04514.Lidstone
