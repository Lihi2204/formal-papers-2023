module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On common index divisor of the number fields defined by $x^7+ax+b$",
   arXiv:2301.00365, https://arxiv.org/abs/2301.00365. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor
public import TauCeti.NumberTheory.NumberField.Index.Discriminant
public import TauCeti.NumberTheory.NumberField.Monogenic
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.NumberTheory.NumberField.Index.PowerBasis
import TauCeti.NumberTheory.NumberField.Minpoly

/-!
# Shared Definitions and Arithmetic API for $x^7 + ax + b$

This module provides the foundational definitions and arithmetic lemmas for the septic trinomial
$f(x) = x^7 + ax + b \in \mathbb{Z}[x]$ and the associated degree-$7$ algebraic number field
$K = \mathbb{Q}(\theta)$, proved under standard Lean axioms.

## Main definitions

* `trinomial a b` — the polynomial $x^7 + ax + b \in \mathbb{Z}[x]$.
* `SatisfiesAssumption1 a b` — the minimality hypothesis $\neg (p^6 \mid a \land p^7 \mid b)$
  for every prime $p$.
* `trinomialDiscr a b` — the discriminant expression $-7^7 b^6 - 6^6 a^7$.
* `primeFreePart p n` — the $p$-free part $n / p^{v_p(n)}$ of an integer $n$.
* `Thm1_1_Condition a b` — the 8-clause criterion for $2 \mid i(K)$.
* `Thm1_2_Condition a b` — the 9-clause criterion for $3 \mid i(K)$.
* `primeVal Q x` — the $\mathfrak{Q}$-adic valuation of $x \in \mathcal{O}_K$.

## Main results

* `discr_trinomial` — proves $\mathrm{discr}(x^7 + ax + b) = -7^7 b^6 - 6^6 a^7$.
* `exists_reduced_trinomial` — reduces any root of $x^7 + ax + b$ to one satisfying
  `SatisfiesAssumption1`.
* `padicValInt_norm_eq_sum` — relates $v_p(N_{K/\mathbb{Q}}(x))$ to the sum of
  $f(\mathfrak{Q}/p) \cdot v_{\mathfrak{Q}}(x)$ over primes $\mathfrak{Q} \mid p$.
* `norm_eq_neg_coeff_zero_of_aeval_eq_zero`, `norm_theta`, `norm_theta_sub`, `norm_theta_add` —
  norm formulas in degree-$7$ number fields.
* `exists_numberField_of_irreducible_trinomial` — constructs $K = \mathbb{Q}(\theta)$ from an
  irreducible trinomial.
-/

public section

namespace Papers.arxiv_2301_00365

open Polynomial
open scoped NumberField

/-! ### Section 1: The Trinomial $x^7 + ax + b$ -/

/-- The septic trinomial $f(x) = x^7 + ax + b \in \mathbb{Z}[x]$. -/
noncomputable def trinomial (a b : ℤ) : ℤ[X] :=
  X ^ 7 + C a * X + C b

/-- Definitional unfolding of `trinomial`. -/
theorem trinomial_def (a b : ℤ) : trinomial a b = X ^ 7 + C a * X + C b := by
  rfl

/-- The septic trinomial $x^7 + ax + b$ is monic. -/
@[simp]
theorem trinomial_monic (a b : ℤ) : (trinomial a b).Monic := by
  rw [trinomial_def]
  have hdeg : (C a * X + C b).degree < (7 : WithBot ℕ) := by
    calc (C a * X + C b).degree
        ≤ max (C a * X).degree (C b).degree := degree_add_le _ _
      _ < (7 : WithBot ℕ) := by
          rw [max_lt_iff]
          constructor
          · calc (C a * X).degree ≤ (C a).degree + X.degree := degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
              _ < 7 := by decide
          · exact lt_of_le_of_lt degree_C_le (by decide)
  rw [add_assoc]
  exact monic_X_pow_add hdeg

/-- The septic trinomial $x^7 + ax + b$ has natural degree $7$. -/
@[simp]
theorem trinomial_natDegree (a b : ℤ) : (trinomial a b).natDegree = 7 := by
  rw [trinomial_def]
  compute_degree!

/-- The septic trinomial $x^7 + ax + b$ is nonzero. -/
@[simp]
theorem trinomial_ne_zero (a b : ℤ) : trinomial a b ≠ 0 :=
  (trinomial_monic a b).ne_zero

/-- The constant term of $x^7 + ax + b$ is $b$. -/
@[simp]
theorem trinomial_coeff_zero (a b : ℤ) : (trinomial a b).coeff 0 = b := by
  simp [trinomial_def]

/-- Evaluation of `trinomial a b` at an integer. -/
@[simp]
theorem trinomial_eval (a b x : ℤ) : (trinomial a b).eval x = x ^ 7 + a * x + b := by
  simp [trinomial_def]

/-- Algebraic evaluation of `trinomial a b` in any commutative ring. -/
theorem trinomial_aeval {R : Type*} [CommRing R] (a b : ℤ) (x : R) :
    Polynomial.aeval x (trinomial a b) = x ^ 7 + (a : R) * x + (b : R) := by
  simp [trinomial_def]

/-- Negation symmetry $f(-x) = -(x^7 + ax - b)$ for the septic trinomial. -/
theorem trinomial_neg (a b : ℤ) : (trinomial a b).comp (-X) = -trinomial a (-b) := by
  rw [trinomial_def, trinomial_def, add_comp, add_comp, pow_comp, mul_comp, C_comp, C_comp, X_comp]
  have h7 : (-X : ℤ[X]) ^ 7 = -(X ^ 7) := by ring
  rw [h7, map_neg]
  ring

/-! ### Section 2: Minimality Assumption and Scaling Reduction -/

/-- The trinomial minimality assumption: for every prime $p$, either $v_p(a) \le 5$ or
$v_p(b) \le 6$, equivalently $\neg(p^6 \mid a \land p^7 \mid b)$. -/
def SatisfiesAssumption1 (a b : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 6 ∣ a ∧ (p : ℤ) ^ 7 ∣ b)

/-- Characterization of `SatisfiesAssumption1`. -/
@[simp]
theorem satisfiesAssumption1_iff (a b : ℤ) :
    SatisfiesAssumption1 a b ↔ ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 6 ∣ a ∧ (p : ℤ) ^ 7 ∣ b) := by
  rfl

/-- Scaling reduction: if $p^6 \mid a$ and $p^7 \mid b$ with $p \ne 0$, then $\theta / p$ is a root
of $x^7 + (a / p^6) x + (b / p^7)$. -/
theorem scaling_reduction {K : Type*} [Field K] [CharZero K] {a b : ℤ} {θ : K} {p : ℤ}
    (hp : p ≠ 0) (ha : p ^ 6 ∣ a) (hb : p ^ 7 ∣ b)
    (hroot : θ ^ 7 + (a : K) * θ + (b : K) = 0) :
    (θ / p) ^ 7 + ((a / p ^ 6 : ℤ) : K) * (θ / p) + ((b / p ^ 7 : ℤ) : K) = 0 := by
  have hpK : (p : K) ≠ 0 := Int.cast_ne_zero.mpr hp
  have haK : ((a / p ^ 6 : ℤ) : K) * (p : K) ^ 6 = (a : K) := by
    have h := Int.ediv_mul_cancel ha
    exact_mod_cast h
  have hbK : ((b / p ^ 7 : ℤ) : K) * (p : K) ^ 7 = (b : K) := by
    have h := Int.ediv_mul_cancel hb
    exact_mod_cast h
  have hmul :
      ((θ / p) ^ 7 + ((a / p ^ 6 : ℤ) : K) * (θ / p) + ((b / p ^ 7 : ℤ) : K)) * (p : K) ^ 7 =
        θ ^ 7 + (a : K) * θ + (b : K) := by
    have h1 : (θ / p) ^ 7 * (p : K) ^ 7 = θ ^ 7 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hpK)]
    have h2 : ((a / p ^ 6 : ℤ) : K) * (θ / p) * (p : K) ^ 7 = (a : K) * θ := by
      calc ((a / p ^ 6 : ℤ) : K) * (θ / p) * (p : K) ^ 7
          = (((a / p ^ 6 : ℤ) : K) * (p : K) ^ 6) * ((θ / p) * (p : K)) := by ring
        _ = (a : K) * θ := by rw [haK, div_mul_cancel₀ _ hpK]
    calc ((θ / p) ^ 7 + ((a / p ^ 6 : ℤ) : K) * (θ / p) + ((b / p ^ 7 : ℤ) : K)) * (p : K) ^ 7
        = (θ / p) ^ 7 * (p : K) ^ 7 + ((a / p ^ 6 : ℤ) : K) * (θ / p) * (p : K) ^ 7 +
            ((b / p ^ 7 : ℤ) : K) * (p : K) ^ 7 := by ring
      _ = θ ^ 7 + (a : K) * θ + (b : K) := by rw [h1, h2, hbK]
  have hzero :
      ((θ / p) ^ 7 + ((a / p ^ 6 : ℤ) : K) * (θ / p) + ((b / p ^ 7 : ℤ) : K)) * (p : K) ^ 7 = 0 :=
    hmul.trans hroot
  exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 7 hpK)

/-! ### Section 3: Discriminant Formulas -/

/-- The discriminant expression $-7^7 b^6 - 6^6 a^7$ of $x^7 + ax + b$. -/
def trinomialDiscr (a b : ℤ) : ℤ :=
  -7 ^ 7 * b ^ 6 - 6 ^ 6 * a ^ 7

/-- Definitional unfolding of `trinomialDiscr`. -/
theorem trinomialDiscr_def (a b : ℤ) : trinomialDiscr a b = -7 ^ 7 * b ^ 6 - 6 ^ 6 * a ^ 7 := by
  rfl

/-- Discriminant formula for $f(x) = x^7 + ax + b$:
$\mathrm{discr}(x^7 + ax + b) = -7^7 b^6 - 6^6 a^7$. -/
theorem discr_trinomial (a b : ℤ) : (trinomial a b).discr = -7 ^ 7 * b ^ 6 - 6 ^ 6 * a ^ 7 := by
  by_cases ha : a = 0
  · subst ha
    have htr : trinomial 0 b = X ^ 7 - C (-b) := by
      simp [trinomial_def, sub_eq_add_neg]
    rw [htr, Polynomial.discr_X_pow_sub_C]
    norm_num
  by_cases hb : b = 0
  · subst hb
    have htr : trinomial a 0 = (X - C 0) * (X ^ 6 - C (-a)) := by
      simp [trinomial_def]
      ring
    have hm1 : (X - C (0 : ℤ)).Monic := monic_X_sub_C 0
    have hm2 : (X ^ 6 - C (-a) : ℤ[X]).Monic := by
      rw [sub_eq_add_neg, ← map_neg]
      exact monic_X_pow_add (lt_of_le_of_lt degree_C_le (by decide))
    rw [htr, hm1.discr_mul hm2]
    have hd1 : (X - C (0 : ℤ)).discr = 1 := by
      simpa using Polynomial.discr_X_pow_sub_C (0 : ℤ) 1
    have hd2 : (X ^ 6 - C (-a) : ℤ[X]).discr = -6 ^ 6 * a ^ 5 := by
      rw [Polynomial.discr_X_pow_sub_C]
      norm_num
    have hres : (X - C (0 : ℤ)).resultant (X ^ 6 - C (-a)) = a := by
      have hdeg1 : (X - C (0 : ℤ)).natDegree = 1 := natDegree_X_sub_C 0
      have hdeg2 : (X ^ 6 - C (-a) : ℤ[X]).natDegree = 6 := by compute_degree!
      change (X - C (0 : ℤ)).resultant (X ^ 6 - C (-a))
        (X - C (0 : ℤ)).natDegree (X ^ 6 - C (-a)).natDegree = a
      rw [hdeg1, hdeg2, Polynomial.resultant_X_sub_C_left (r := (0 : ℤ)) (g := X ^ 6 - C (-a))
        (n := 6) (by rw [hdeg2])]
      simp
    rw [hd1, hd2, hres]
    ring
  apply Int.cast_injective (α := ℂ)
  let φ := Int.castRingHom ℂ
  let f : ℂ[X] := (trinomial a b).map φ
  have hmon : f.Monic := (trinomial_monic a b).map φ
  have hdeg : f.natDegree = 7 := by
    rw [(trinomial_monic a b).natDegree_map, trinomial_natDegree]
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hprod_deriv : (f.roots.map fun r ↦ f.derivative.eval r).prod = -f.discr := by
    have h := hmon.prod_roots_eval_derivative hsplit
    rw [hdeg] at h
    norm_num at h
    exact h
  have hf_eq : f = (f.roots.map fun r ↦ X - C r).prod := by
    simpa [hmon.leadingCoeff] using hsplit.eq_prod_roots_of_monic hmon
  have hcard : f.roots.card = 7 := by
    rw [← hdeg]
    exact hsplit.natDegree_eq_card_roots.symm
  have hf_eval : ∀ z : ℂ, f.eval z = z ^ 7 + (a : ℂ) * z + (b : ℂ) := by
    intro z
    simp [f, trinomial_def, φ]
  have hf_deriv : ∀ z : ℂ, f.derivative.eval z = 7 * z ^ 6 + (a : ℂ) := by
    intro z
    have hderiv : f.derivative = C 7 * X ^ 6 + C (a : ℂ) := by
      simp only [f, trinomial_def, φ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, derivative_add, derivative_mul, derivative_C,
        derivative_X, derivative_X_pow, zero_mul, mul_one, zero_add, add_zero]
      simp
    rw [hderiv]
    simp
  have hprod_roots : f.roots.prod = -(b : ℂ) := by
    have h0 : f.eval 0 = (f.roots.map fun r ↦ -r).prod := by
      conv_lhs => rw [hf_eq]
      rw [eval_multiset_prod, Multiset.map_map]
      simp
    have hneg : (f.roots.map fun r ↦ -r).prod = (-1 : ℂ) ^ f.roots.card * f.roots.prod := by
      have : (f.roots.map fun r ↦ -r) = f.roots.map (fun r ↦ (-1 : ℂ) * r) := by
        simp
      rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id']
    rw [hf_eval 0, hneg, hcard] at h0
    norm_num at h0
    linear_combination h0
  have haC : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have h6a : (6 * (a : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) haC
  let z₀ : ℂ := -(7 * (b : ℂ)) / (6 * (a : ℂ))
  have hterm : ∀ r ∈ f.roots, r * f.derivative.eval r = (6 * (a : ℂ)) * (z₀ - r) := by
    intro r hr
    have hroot : r ^ 7 + (a : ℂ) * r + (b : ℂ) = 0 := by
      rw [← hf_eval r]
      exact (mem_roots hmon.ne_zero).mp hr
    rw [hf_deriv r]
    dsimp [z₀]
    field_simp [h6a]
    linear_combination 7 * hroot
  have hLHS :
      (f.roots.map fun r ↦ r * f.derivative.eval r).prod = (b : ℂ) * f.discr := by
    rw [Multiset.prod_map_mul, Multiset.map_id', hprod_roots, hprod_deriv]
    ring
  have hRHS :
      (f.roots.map fun r ↦ r * f.derivative.eval r).prod =
        (6 * (a : ℂ)) ^ 7 * f.eval z₀ := by
    have hmap : (f.roots.map fun r ↦ r * f.derivative.eval r) =
        f.roots.map (fun r ↦ (6 * (a : ℂ)) * (z₀ - r)) :=
      Multiset.map_congr rfl hterm
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
    congr 1
    conv_rhs => rw [hf_eq]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  have heval_z₀ :
      (6 * (a : ℂ)) ^ 7 * f.eval z₀ =
        (b : ℂ) * (-7 ^ 7 * (b : ℂ) ^ 6 - 6 ^ 6 * (a : ℂ) ^ 7) := by
    rw [hf_eval z₀]
    dsimp [z₀]
    field_simp [h6a]
    ring
  have hdiscrC : f.discr = -7 ^ 7 * (b : ℂ) ^ 6 - 6 ^ 6 * (a : ℂ) ^ 7 := by
    apply mul_left_cancel₀ hbC
    rw [← hLHS, hRHS, heval_z₀]
  have hmap_discr : f.discr = φ (trinomial a b).discr :=
    (trinomial_monic a b).discr_map φ
  rw [hmap_discr] at hdiscrC
  norm_num at hdiscrC
  simpa [φ] using hdiscrC

/-- Relates the discriminant $-7^7 b^6 - 6^6 a^7$ of $x^7 + ax + b$ to the index of $\theta$
and the field discriminant: $-7^7 b^6 - 6^6 a^7 = (\mathrm{ind}\, \theta)^2 \cdot d_K$. -/
theorem discr_trinomial_eq_index_sq_mul_discr {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = trinomial a b) :
    -7 ^ 7 * b ^ 6 - 6 ^ 6 * a ^ 7 = (θ.index : ℤ) ^ 2 * NumberField.discr K := by
  have h := θ.discr_minpoly_eq_index_sq_mul_discr
  rw [hmin, discr_trinomial] at h
  exact h

/-! ### Section 4: $p$-Free Part and Common Index Divisor Criteria -/

/-- The $p$-free part $n_p = n / p^{v_p(n)}$ of an integer $n$. -/
noncomputable def primeFreePart (p : ℕ) (n : ℤ) : ℤ :=
  n / (p : ℤ) ^ padicValInt p n

/-- Definitional unfolding of `primeFreePart`. -/
theorem primeFreePart_def (p : ℕ) (n : ℤ) :
    primeFreePart p n = n / (p : ℤ) ^ padicValInt p n := by
  rfl

/-- Multiplying the $p$-free part by $p^{v_p(n)}$ recovers $n$. -/
theorem primeFreePart_mul_pow (p : ℕ) (n : ℤ) :
    primeFreePart p n * (p : ℤ) ^ padicValInt p n = n :=
  Int.ediv_mul_cancel (padicValInt_dvd n)

/-- The $p$-free part of a nonzero integer is not divisible by the prime $p$. -/
theorem not_dvd_primeFreePart {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : n ≠ 0) :
    ¬ (p : ℤ) ∣ primeFreePart p n := by
  intro hdvd
  have hpow : (p : ℤ) ^ (padicValInt p n + 1) ∣ n := by
    rw [pow_succ']
    conv_rhs => rw [← primeFreePart_mul_pow p n]
    exact mul_dvd_mul_right hdvd _
  have hle := ((padicValInt_dvd_iff (padicValInt p n + 1) n).mp hpow).resolve_left hn
  omega

/-- The 8-clause arithmetic condition characterizing when $2$ is a common index divisor of the
field defined by $x^7 + ax + b$. -/
def Thm1_1_Condition (a b : ℤ) : Prop :=
  let D : ℤ := trinomialDiscr a b
  let u : ℤ := ((padicValInt 2 D : ℤ) - 6) / 2
  let ρ : ℚ := (2 : ℚ) ^ u + (7 * b : ℚ) / (6 * a : ℚ)
  (a ≡ 3 [ZMOD 4] ∧ b ≡ 0 [ZMOD 8]) ∨
  (a ≡ 3 [ZMOD 8] ∧ b ≡ 4 [ZMOD 8]) ∨
  (a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4]) ∨
  (a ≡ 1 [ZMOD 4] ∧ b ≡ 2 [ZMOD 4] ∧ Odd (padicValInt 2 D)) ∨
  (a ≡ 1 [ZMOD 4] ∧ b ≡ 2 [ZMOD 4] ∧ Even (padicValInt 2 D) ∧
    padicValRat 2 (ρ ^ 7 + (a : ℚ) * ρ + (b : ℚ)) = 2 * u + 1) ∨
  (a ≡ 1 [ZMOD 4] ∧ b ≡ 2 [ZMOD 4] ∧ Even (padicValInt 2 D) ∧
    2 * u + 3 ≤ padicValRat 2 (ρ ^ 7 + (a : ℚ) * ρ + (b : ℚ))) ∨
  (a ≡ 28 [ZMOD 32] ∧ b ≡ 0 [ZMOD 32]) ∨
  (a ≡ 48 [ZMOD 64] ∧ b ≡ 0 [ZMOD 128])

/-- Unfolding characterization of `Thm1_1_Condition`. -/
theorem thm1_1_Condition_iff (a b : ℤ) :
    Thm1_1_Condition a b ↔
      let D : ℤ := trinomialDiscr a b
      let u : ℤ := ((padicValInt 2 D : ℤ) - 6) / 2
      let ρ : ℚ := (2 : ℚ) ^ u + (7 * b : ℚ) / (6 * a : ℚ)
      (a ≡ 3 [ZMOD 4] ∧ b ≡ 0 [ZMOD 8]) ∨
      (a ≡ 3 [ZMOD 8] ∧ b ≡ 4 [ZMOD 8]) ∨
      (a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4]) ∨
      (a ≡ 1 [ZMOD 4] ∧ b ≡ 2 [ZMOD 4] ∧ Odd (padicValInt 2 D)) ∨
      (a ≡ 1 [ZMOD 4] ∧ b ≡ 2 [ZMOD 4] ∧ Even (padicValInt 2 D) ∧
        padicValRat 2 (ρ ^ 7 + (a : ℚ) * ρ + (b : ℚ)) = 2 * u + 1) ∨
      (a ≡ 1 [ZMOD 4] ∧ b ≡ 2 [ZMOD 4] ∧ Even (padicValInt 2 D) ∧
        2 * u + 3 ≤ padicValRat 2 (ρ ^ 7 + (a : ℚ) * ρ + (b : ℚ))) ∨
      (a ≡ 28 [ZMOD 32] ∧ b ≡ 0 [ZMOD 32]) ∨
      (a ≡ 48 [ZMOD 64] ∧ b ≡ 0 [ZMOD 128]) := by
  rfl

/-- The 9-clause arithmetic condition characterizing when $3$ is a common index divisor of the
field defined by $x^7 + ax + b$. -/
def Thm1_2_Condition (a b : ℤ) : Prop :=
  (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ 1 [ZMOD 3] ∧
    padicValInt 3 (a + 7) = 2 ∧ 3 ≤ padicValInt 3 (b - a - 1)) ∨
  (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ 1 [ZMOD 3] ∧
    3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b - a - 1) ∧
    padicValInt 3 (b - a - 1) + 1 < 2 * padicValInt 3 (a + 7) ∧
    primeFreePart 3 (b - a - 1) ≡ -1 [ZMOD 3]) ∨
  (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ 1 [ZMOD 3] ∧
    3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b - a - 1) ∧
    2 * padicValInt 3 (a + 7) < padicValInt 3 (b - a - 1) + 1) ∨
  (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ -1 [ZMOD 3] ∧
    padicValInt 3 (a + 7) = 2 ∧ 3 ≤ padicValInt 3 (b + a + 1)) ∨
  (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ -1 [ZMOD 3] ∧
    3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b + a + 1) ∧
    padicValInt 3 (a + b + 1) + 1 < 2 * padicValInt 3 (a + 7) ∧
    primeFreePart 3 (b + a + 1) ≡ -1 [ZMOD 3]) ∨
  (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ -1 [ZMOD 3] ∧
    3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b + a + 1) ∧
    2 * padicValInt 3 (a + 7) = padicValInt 3 (a + b + 1) + 1) ∨
  (a ≡ 5 [ZMOD 9] ∧ padicValInt 3 b = 1) ∨
  (1 < padicValInt 3 (a + 1) ∧ 1 < padicValInt 3 b ∧
    ((primeFreePart 3 (a + 1) ≡ -1 [ZMOD 3] ∧ primeFreePart 3 b ≡ 1 [ZMOD 3]) ∨
     (primeFreePart 3 (a + 1) ≡ 1 [ZMOD 3] ∧ primeFreePart 3 b ≡ -1 [ZMOD 3]))) ∨
  (1 < padicValInt 3 (a + 1) ∧ 1 < padicValInt 3 b ∧
    ((primeFreePart 3 (a + 1) ≡ -1 [ZMOD 3] ∧ primeFreePart 3 b ≡ -1 [ZMOD 3]) ∨
     (primeFreePart 3 (a + 1) ≡ 1 [ZMOD 3] ∧ primeFreePart 3 b ≡ 1 [ZMOD 3])))

/-- Unfolding characterization of `Thm1_2_Condition`. -/
theorem thm1_2_Condition_iff (a b : ℤ) :
    Thm1_2_Condition a b ↔
      (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ 1 [ZMOD 3] ∧
        padicValInt 3 (a + 7) = 2 ∧ 3 ≤ padicValInt 3 (b - a - 1)) ∨
      (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ 1 [ZMOD 3] ∧
        3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b - a - 1) ∧
        padicValInt 3 (b - a - 1) + 1 < 2 * padicValInt 3 (a + 7) ∧
        primeFreePart 3 (b - a - 1) ≡ -1 [ZMOD 3]) ∨
      (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ 1 [ZMOD 3] ∧
        3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b - a - 1) ∧
        2 * padicValInt 3 (a + 7) < padicValInt 3 (b - a - 1) + 1) ∨
      (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ -1 [ZMOD 3] ∧
        padicValInt 3 (a + 7) = 2 ∧ 3 ≤ padicValInt 3 (b + a + 1)) ∨
      (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ -1 [ZMOD 3] ∧
        3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b + a + 1) ∧
        padicValInt 3 (a + b + 1) + 1 < 2 * padicValInt 3 (a + 7) ∧
        primeFreePart 3 (b + a + 1) ≡ -1 [ZMOD 3]) ∨
      (a ≡ 2 [ZMOD 9] ∧ padicValInt 3 b = 1 ∧ primeFreePart 3 b ≡ -1 [ZMOD 3] ∧
        3 ≤ padicValInt 3 (a + 7) ∧ 3 ≤ padicValInt 3 (b + a + 1) ∧
        2 * padicValInt 3 (a + 7) = padicValInt 3 (a + b + 1) + 1) ∨
      (a ≡ 5 [ZMOD 9] ∧ padicValInt 3 b = 1) ∨
      (1 < padicValInt 3 (a + 1) ∧ 1 < padicValInt 3 b ∧
        ((primeFreePart 3 (a + 1) ≡ -1 [ZMOD 3] ∧ primeFreePart 3 b ≡ 1 [ZMOD 3]) ∨
         (primeFreePart 3 (a + 1) ≡ 1 [ZMOD 3] ∧ primeFreePart 3 b ≡ -1 [ZMOD 3]))) ∨
      (1 < padicValInt 3 (a + 1) ∧ 1 < padicValInt 3 b ∧
        ((primeFreePart 3 (a + 1) ≡ -1 [ZMOD 3] ∧ primeFreePart 3 b ≡ -1 [ZMOD 3]) ∨
         (primeFreePart 3 (a + 1) ≡ 1 [ZMOD 3] ∧ primeFreePart 3 b ≡ 1 [ZMOD 3]))) := by
  rfl

/-! ### Section 5: Degree-7 Field Structure, Prime Valuations, and Norms -/

section DegreeSeven

variable {K : Type*} [Field K] [NumberField K]

/-- If $\theta$ is an integral primitive element with minimal polynomial $x^7 + ax + b$, then
$[K : \mathbb{Q}] = 7$. -/
theorem finrank_eq_seven {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) : Module.finrank ℚ K = 7 := by
  have hdim : Module.finrank ℚ K = θ.powerBasis.dim := θ.powerBasis.finrank
  have hdeg : (minpoly ℚ θ.powerBasis.gen).natDegree = θ.powerBasis.dim :=
    PowerBasis.natDegree_minpoly θ.powerBasis
  rw [hdim, ← hdeg, θ.powerBasis_gen, NumberField.RingOfIntegers.minpoly_rat_coe, hmin,
    (trinomial_monic a b).natDegree_map, trinomial_natDegree]

/-- The integral primitive element $\theta$ satisfies $\theta^7 + a\theta + b = 0$ in
$\mathcal{O}_K$. -/
theorem theta_eq_zero {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) :
    θ.1 ^ 7 + (a : 𝓞 K) * θ.1 + (b : 𝓞 K) = 0 := by
  have h := minpoly.aeval ℤ θ.1
  rw [hmin, trinomial_aeval] at h
  exact h

private theorem not_mem_range_int_of_adjoin_eq_top (hK : Module.finrank ℚ K = 7) {β : 𝓞 K}
    (hprim : Algebra.adjoin ℚ {(β : K)} = ⊤) :
    β ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
  rintro ⟨k, hk⟩
  have htop : Algebra.adjoin ℚ {(β : K)} = ⊥ := by
    rw [eq_bot_iff]
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff, ← hk]
    change (algebraMap ℤ K k) ∈ (⊥ : Subalgebra ℚ K)
    rw [IsScalarTower.algebraMap_apply ℤ ℚ K]
    exact Subalgebra.algebraMap_mem (⊥ : Subalgebra ℚ K) (k : ℚ)
  rw [hprim] at htop
  have hfin := congrArg (fun S : Subalgebra ℚ K ↦ Module.finrank ℚ S) htop
  rw [Subalgebra.finrank_bot] at hfin
  have hfin_top : Module.finrank ℚ (⊤ : Subalgebra ℚ K) = Module.finrank ℚ K := by
    exact finrank_top ℚ K
  omega

/-- Any algebraic integer $\beta \in \mathcal{O}_K \setminus \mathbb{Z}$ in a degree-$7$ number
field is a primitive element over $\mathbb{Q}$. -/
theorem isIntegralPrimitive_of_not_mem_range_int (hK : Module.finrank ℚ K = 7) {β : 𝓞 K}
    (hβ : β ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    Algebra.adjoin ℚ {(β : K)} = ⊤ := by
  have hβQ : (β : K) ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨q, hq⟩
    have hint : IsIntegral ℤ q := by
      have h1 : IsIntegral ℤ (algebraMap ℚ K q) := hq ▸ β.2
      exact isIntegral_algebraMap_iff.mp h1
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    apply hβ
    refine ⟨n, Subtype.ext ?_⟩
    change ((algebraMap ℤ (𝓞 K) n : 𝓞 K) : K) = (β : K)
    rw [← hq, ← hn]
    simp
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ {(β : K)}
  have hmul : Module.finrank ℚ L * Module.finrank L K = 7 := by
    rw [Module.finrank_mul_finrank, hK]
  have hdvd : Module.finrank ℚ L ∣ 7 := ⟨Module.finrank L K, hmul.symm⟩
  have h1 : Module.finrank ℚ L ≠ 1 := by
    intro hfin1
    have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfin1
    have hmem : (β : K) ∈ (⊥ : IntermediateField ℚ K) := by
      rw [← hbot]
      exact IntermediateField.mem_adjoin_simple_self ℚ (β : K)
    exact hβQ (IntermediateField.mem_bot.mp hmem)
  have h7 : Module.finrank ℚ L = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with h | h
    · exact absurd h h1
    · exact h
  have hLK1 : Module.finrank L K = 1 := by
    rw [h7] at hmul
    omega
  have hLtop : L = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp hLK1
  rw [← IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (fun x _ ↦ IsAlgebraic.of_finite ℚ x)]
  exact hLtop

/-- If $\beta \in \mathcal{O}_K \setminus \mathbb{Z}$ is a root of a monic degree-$7$ polynomial
$P \in \mathbb{Z}[x]$ in a degree-$7$ number field $K$, then $\mathrm{minpoly}_{\mathbb{Z}}(\beta)
= P$. -/
theorem minpoly_eq_of_aeval_eq_zero (hK : Module.finrank ℚ K = 7) {β : 𝓞 K} {P : ℤ[X]}
    (hP : P.Monic) (hdeg : P.natDegree = 7) (hroot : Polynomial.aeval β P = 0)
    (hβ : β ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    minpoly ℤ β = P := by
  let θ' : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨β, isIntegralPrimitive_of_not_mem_range_int hK hβ⟩
  have hdeg_min : (minpoly ℚ (β : K)).natDegree = 7 := by
    have h1 := PowerBasis.natDegree_minpoly θ'.powerBasis
    have h2 := θ'.powerBasis.finrank
    rw [hK] at h2
    rw [θ'.powerBasis_gen] at h1
    exact h1.trans h2.symm
  have haevalQ : Polynomial.aeval (β : K) (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have := congrArg (algebraMap (𝓞 K) K) hroot
    simpa [Polynomial.aeval_algebraMap_apply] using this
  have hdvd : minpoly ℚ (β : K) ∣ P.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ (β : K) haevalQ
  have hPmap_mon : (P.map (algebraMap ℤ ℚ)).Monic := hP.map _
  have hmin_mon : (minpoly ℚ (β : K)).Monic :=
    minpoly.monic (IsIntegral.of_finite ℚ (β : K))
  have hPmap_deg : (P.map (algebraMap ℤ ℚ)).natDegree = 7 := by
    rw [hP.natDegree_map, hdeg]
  have heqQ : minpoly ℚ (β : K) = P.map (algebraMap ℤ ℚ) := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hPmap_mon.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have hmul_deg := Polynomial.natDegree_mul hmin_mon.ne_zero hq_ne
      rw [← hq, hPmap_deg, hdeg_min] at hmul_deg
      omega
    have hq_mon : q.Monic := by
      have hlc : (minpoly ℚ (β : K) * q).leadingCoeff = 1 := by
        rw [← hq]; exact hPmap_mon.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
    rw [hq, hq1, mul_one]
  rw [NumberField.RingOfIntegers.minpoly_rat_coe] at heqQ
  exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective heqQ

/-- Scaling reduction to `SatisfiesAssumption1`: every degree-$7$ number field defined by a root of
$x^7 + ax + b$ admits an integral primitive element whose minimal polynomial is a trinomial
$x^7 + a'x + b'$ satisfying `SatisfiesAssumption1`. -/
theorem exists_reduced_trinomial {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) :
    ∃ (a' b' : ℤ) (θ' : TauCeti.NumberField.IntegralPrimitiveElement K),
      SatisfiesAssumption1 a' b' ∧ minpoly ℤ θ'.1 = trinomial a' b' := by
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  suffices ∀ (n : ℕ) (a b : ℤ) (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
      b.natAbs = n → minpoly ℤ θ.1 = trinomial a b →
      ∃ (a' b' : ℤ) (θ' : TauCeti.NumberField.IntegralPrimitiveElement K),
        SatisfiesAssumption1 a' b' ∧ minpoly ℤ θ'.1 = trinomial a' b' by
    exact this b.natAbs a b θ rfl hmin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b θ hbn hmin_θ
    by_cases hass : SatisfiesAssumption1 a b
    · exact ⟨a, b, θ, hass, hmin_θ⟩
    · rw [satisfiesAssumption1_iff] at hass
      push Not at hass
      obtain ⟨p, hp, ha, hb⟩ := hass
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hirr : Irreducible (trinomial a 0) := by
          rw [← hb0, ← hmin_θ]
          exact minpoly.irreducible (Algebra.IsIntegral.isIntegral θ.1)
        have hfac : trinomial a 0 = X * (X ^ 6 + C a) := by
          simp [trinomial_def]; ring
        rw [hfac] at hirr
        rcases hirr.isUnit_or_isUnit rfl with hX | h6
        · have := Polynomial.natDegree_eq_zero_of_isUnit hX
          simp at this
        · have hdeg6 : (X ^ 6 + C a : ℤ[X]).natDegree = 6 := by compute_degree!
          have := Polynomial.natDegree_eq_zero_of_isUnit h6
          omega
      let a₁ : ℤ := a / (p : ℤ) ^ 6
      let b₁ : ℤ := b / (p : ℤ) ^ 7
      have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      have hrootK : (θ.1 : K) ^ 7 + (a : K) * (θ.1 : K) + (b : K) = 0 := by
        have h0 := congrArg (algebraMap (𝓞 K) K) (theta_eq_zero hmin_θ)
        simpa using h0
      let α : K := (θ.1 : K) / ((p : ℤ) : K)
      have hα_root : α ^ 7 + (a₁ : K) * α + (b₁ : K) = 0 :=
        scaling_reduction hp_ne ha hb hrootK
      have hα_int : IsIntegral ℤ α := by
        refine ⟨trinomial a₁ b₁, trinomial_monic a₁ b₁, ?_⟩
        rw [← Polynomial.aeval_def, trinomial_aeval]
        exact hα_root
      let β : 𝓞 K := ⟨α, hα_int⟩
      have hβ_prim : Algebra.adjoin ℚ {(β : K)} = ⊤ := by
        have hβval : (β : K) = (θ.1 : K) / ((p : ℤ) : K) := rfl
        have hθ_eq : (θ.1 : K) = algebraMap ℚ K p * (β : K) := by
          rw [hβval, map_natCast, Int.cast_natCast,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
        have hmem : (θ.1 : K) ∈ Algebra.adjoin ℚ {(β : K)} := by
          rw [hθ_eq]
          exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
            (Algebra.subset_adjoin rfl)
        rw [eq_top_iff, ← θ.2]
        exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)
      let θ₁ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨β, hβ_prim⟩
      have hβ_not_int : β ∉ Set.range (algebraMap ℤ (𝓞 K)) :=
        not_mem_range_int_of_adjoin_eq_top hK hβ_prim
      have hβ_aeval : Polynomial.aeval β (trinomial a₁ b₁) = 0 := by
        rw [trinomial_aeval]
        apply Subtype.ext
        change (algebraMap (𝓞 K) K) (β ^ 7 + (a₁ : 𝓞 K) * β + (b₁ : 𝓞 K)) = 0
        simp only [map_add, map_mul, map_pow, map_intCast]
        exact hα_root
      have hmin₁ : minpoly ℤ θ₁.1 = trinomial a₁ b₁ :=
        minpoly_eq_of_aeval_eq_zero hK (trinomial_monic a₁ b₁) (trinomial_natDegree a₁ b₁)
          hβ_aeval hβ_not_int
      have hlt : b₁.natAbs < n := by
        rw [← hbn]
        have hmul : b₁ * (p : ℤ) ^ 7 = b := Int.ediv_mul_cancel hb
        have habs : b₁.natAbs * p ^ 7 = b.natAbs := by
          have := congrArg Int.natAbs hmul
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        have hp7 : 1 < p ^ 7 := one_lt_pow₀ hp.one_lt (by decide)
        have hb1_pos : 0 < b₁.natAbs := by
          apply Nat.pos_of_ne_zero
          intro h0
          rw [h0, zero_mul] at habs
          exact hb_ne (Int.natAbs_eq_zero.mp habs.symm)
        calc b₁.natAbs = b₁.natAbs * 1 := (mul_one _).symm
          _ < b₁.natAbs * p ^ 7 := Nat.mul_lt_mul_of_pos_left hp7 hb1_pos
          _ = b.natAbs := habs
      exact ih b₁.natAbs hlt a₁ b₁ θ₁ rfl hmin₁

/-- Fundamental equality $\sum_{\mathfrak{Q} \mid p} e(\mathfrak{Q}/p) f(\mathfrak{Q}/p) = 7$
for a degree-$7$ number field defined by $x^7 + ax + b$. -/
theorem sum_ramification_inertia_eq_seven {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (p : ℕ) [Fact p.Prime] (hmin : minpoly ℤ θ.1 = trinomial a b) :
    ∑ Q ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
      Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 7 := by
  classical
  have hp : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.mpr
      (by simpa using (Fact.out : p.Prime))).irreducible
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K)
    (p := Ideal.span {(p : ℤ)})
  have hfin : Module.finrank ℤ (𝓞 K) = 7 := by
    rw [NumberField.RingOfIntegers.rank, finrank_eq_seven hmin]
  rw [hfin] at hsum
  rw [← hsum]
  simpa using Finset.sum_subtype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset
    (fun Q ↦ Set.mem_toFinset) (fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)

/-- The $\mathfrak{Q}$-adic valuation of $x \in \mathcal{O}_K$, defined as the multiplicity of
$\mathfrak{Q}$ in the prime factorization of the principal ideal $(x)$. -/
noncomputable def primeVal (Q : Ideal (𝓞 K)) (x : 𝓞 K) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count Q

/-- Definitional unfolding of `primeVal`. -/
theorem primeVal_def (Q : Ideal (𝓞 K)) (x : 𝓞 K) :
    primeVal Q x = (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count Q := by
  rfl

/-- `primeVal Q x` is positive if and only if $x \in \mathfrak{Q}$ (for $x \ne 0$ and nonzero prime
$\mathfrak{Q}$). -/
theorem primeVal_pos_iff {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥) {x : 𝓞 K} (hx : x ≠ 0) :
    0 < primeVal Q x ↔ x ∈ Q := by
  rw [primeVal_def, Multiset.count_pos]
  have hspan : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff hspan]
  constructor
  · rintro ⟨_, hdvd⟩
    rw [Ideal.dvd_iff_le] at hdvd
    exact hdvd (Ideal.subset_span rfl)
  · intro hxQ
    refine ⟨Ideal.prime_of_isPrime hQ inferInstance, ?_⟩
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hxQ

/-- Multiplicativity of `primeVal`: $v_{\mathfrak{Q}}(xy) = v_{\mathfrak{Q}}(x) +
v_{\mathfrak{Q}}(y)$ for nonzero $x, y \in \mathcal{O}_K$. -/
theorem primeVal_mul {Q : Ideal (𝓞 K)} {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeVal Q (x * y) = primeVal Q x + primeVal Q y := by
  have hx' : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hy' : Ideal.span {y} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hy
  rw [primeVal_def, primeVal_def, primeVal_def, ← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul hx' hy', Multiset.count_add]

/-- Power rule for `primeVal`: $v_{\mathfrak{Q}}(x^n) = n \cdot v_{\mathfrak{Q}}(x)$. -/
theorem primeVal_pow {Q : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ≠ 0) (n : ℕ) :
    primeVal Q (x ^ n) = n * primeVal Q x := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, primeVal_def, Ideal.span_singleton_one, ← Ideal.one_eq_top,
      UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  | succ k ih =>
    rw [pow_succ, primeVal_mul (pow_ne_zero k hx) hx, ih]
    ring

private theorem le_primeVal_iff_mem_pow {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    {x : 𝓞 K} (hx : x ≠ 0) (k : ℕ) :
    k ≤ primeVal Q x ↔ x ∈ Q ^ k := by
  rw [primeVal_def, ← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  have hspan : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hQirr : Irreducible Q := (Ideal.prime_of_isPrime hQ inferInstance).irreducible
  constructor
  · intro hk
    have h1 : Q ^ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count Q ∣
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).prod := by
      have hle : Multiset.replicate
          ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).count Q) Q ≤
          UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}) :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      simpa [Multiset.prod_replicate] using Multiset.prod_dvd_prod_of_le hle
    rw [Ideal.prod_normalizedFactors_eq_self hspan] at h1
    exact dvd_trans (pow_dvd_pow Q hk) h1
  · intro hdvd
    obtain ⟨J, hJ⟩ := hdvd
    have hJ_ne : J ≠ ⊥ := by
      intro hJ0
      rw [hJ0, Ideal.mul_bot] at hJ
      exact hspan hJ
    have hQ_ne : Q ^ k ≠ ⊥ := pow_ne_zero k hQ
    rw [hJ, UniqueFactorizationMonoid.normalizedFactors_mul hQ_ne hJ_ne, Multiset.count_add,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hQirr]
    have hnormQ : normalize Q = Q := by
      rw [normalize_apply, Subsingleton.elim (normUnit Q) 1, Units.val_one, mul_one]
    rw [hnormQ]
    simp

/-- Ultrametric inequality for `primeVal`:
$\min(v_{\mathfrak{Q}}(x), v_{\mathfrak{Q}}(y)) \le v_{\mathfrak{Q}}(x + y)$. -/
theorem primeVal_add_ge_min {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥) {x y : 𝓞 K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (primeVal Q x) (primeVal Q y) ≤ primeVal Q (x + y) := by
  rw [le_primeVal_iff_mem_pow hQ hxy]
  have hx' : x ∈ Q ^ min (primeVal Q x) (primeVal Q y) :=
    (le_primeVal_iff_mem_pow hQ hx _).mp (min_le_left _ _)
  have hy' : y ∈ Q ^ min (primeVal Q x) (primeVal Q y) :=
    (le_primeVal_iff_mem_pow hQ hy _).mp (min_le_right _ _)
  exact Submodule.add_mem _ hx' hy'

/-- Strict ultrametric equality for `primeVal`: if $v_{\mathfrak{Q}}(x) < v_{\mathfrak{Q}}(y)$
with $x, y \ne 0$, then $x + y \ne 0$ and $v_{\mathfrak{Q}}(x + y) = v_{\mathfrak{Q}}(x)$. -/
theorem primeVal_add_eq_left {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥) {x y : 𝓞 K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : primeVal Q x < primeVal Q y) :
    x + y ≠ 0 ∧ primeVal Q (x + y) = primeVal Q x := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    have heq : primeVal Q y = primeVal Q x := by
      rw [hyx, primeVal_def, primeVal_def, Ideal.span_singleton_neg]
    omega
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    have h1 : x + y ∈ Q ^ (primeVal Q x + 1) :=
      (le_primeVal_iff_mem_pow hQ hxy _).mp hgt
    have h2 : y ∈ Q ^ (primeVal Q x + 1) :=
      (le_primeVal_iff_mem_pow hQ hy _).mp hlt
    have h3 : x ∈ Q ^ (primeVal Q x + 1) := by
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    have h4 := (le_primeVal_iff_mem_pow hQ hx _).mpr h3
    omega
  · have := primeVal_add_ge_min hQ hx hy hxy
    rwa [min_eq_left (le_of_lt hlt)] at this

/-- For $\mathfrak{Q}$ lying over $(p)$, $v_{\mathfrak{Q}}(p) = e(\mathfrak{Q}/p)$. -/
theorem primeVal_prime_eq_ramificationIdx {p : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 K)}
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    primeVal Q (p : 𝓞 K) = Q.ramificationIdx ℤ := by
  rw [primeVal_def]
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [hmap]
    exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [← hmap, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span {(p : ℤ)}) Q hne]

/-- For $\mathfrak{Q}$ lying over $(p)$ and $n \in \mathbb{Z} \setminus \{0\}$,
$v_{\mathfrak{Q}}(n) = v_p(n) \cdot e(\mathfrak{Q}/p)$. -/
theorem primeVal_intCast {p : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 K)}
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {n : ℤ} (hn : n ≠ 0) :
    primeVal Q (n : 𝓞 K) = padicValInt p n * Q.ramificationIdx ℤ := by
  have hp : p.Prime := Fact.out
  have hQ : Q ≠ ⊥ := by
    intro hbot
    have hover := Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := Q)
    rw [hbot] at hover
    have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [hover] at hp_mem
    have h0 : algebraMap ℤ (𝓞 K) p = 0 := Ideal.mem_bot.mp hp_mem
    exact hp.ne_zero (by simpa using h0)
  have hfac : primeFreePart p n * (p : ℤ) ^ padicValInt p n = n :=
    primeFreePart_mul_pow p n
  have hpf_ne : primeFreePart p n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfac; exact hn hfac.symm
  have hpf_not_mem : (primeFreePart p n : 𝓞 K) ∉ Q := by
    intro hmem
    have hunder : primeFreePart p n ∈ Ideal.span {(p : ℤ)} := by
      rw [Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := Q)]
      simpa using hmem
    rw [Ideal.mem_span_singleton] at hunder
    exact not_dvd_primeFreePart hn hunder
  have hpf_val : primeVal Q (primeFreePart p n : 𝓞 K) = 0 := by
    by_contra hpos
    exact hpf_not_mem ((primeVal_pos_iff hQ (Int.cast_ne_zero.mpr hpf_ne)).mp
      (Nat.pos_of_ne_zero hpos))
  have hcast : (n : 𝓞 K) = (primeFreePart p n : 𝓞 K) * ((p : 𝓞 K) ^ padicValInt p n) := by
    conv_lhs => rw [← hfac]
    push_cast
    rfl
  rw [hcast, primeVal_mul (Int.cast_ne_zero.mpr hpf_ne)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)), hpf_val, zero_add,
    primeVal_pow (Nat.cast_ne_zero.mpr hp.ne_zero), primeVal_prime_eq_ramificationIdx]

private theorem multiplicity_multiset_prod {p : ℕ} [Fact p.Prime] (s : Multiset ℕ)
    (hs : ∀ a ∈ s, a ≠ 0) :
    multiplicity p s.prod = (s.map (multiplicity p)).sum := by
  have hp : p.Prime := Fact.out
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
    exact multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  | cons a t ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    have htp : t.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 ↦ ht 0 h0 rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Nat.multiplicity_mul ha htp, ih ht]

/-- Key norm-valuation identity: for any nonzero $x \in \mathcal{O}_K$ and prime $p$,
$v_p(N_{K/\mathbb{Q}}(x)) = \sum_{\mathfrak{Q} \mid p} f(\mathfrak{Q}/p) \cdot
v_{\mathfrak{Q}}(x)$. -/
theorem padicValInt_norm_eq_sum {p : ℕ} [Fact p.Prime] {x : 𝓞 K} (hx : x ≠ 0) :
    padicValInt p (Algebra.norm ℤ x) =
      ∑ Q ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
        Q.inertiaDeg ℤ * primeVal Q x := by
  classical
  have hp : p.Prime := Fact.out
  have hspan : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have habs : (Algebra.norm ℤ x).natAbs = Ideal.absNorm (Ideal.span {x}) :=
    (Ideal.absNorm_span_singleton x).symm
  rw [padicValInt, habs]
  set fs := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
  have hprod : fs.prod = Ideal.span {x} := Ideal.prod_normalizedFactors_eq_self hspan
  rw [← hprod, map_multiset_prod]
  have hnonzero : ∀ a ∈ fs.map Ideal.absNorm, a ≠ 0 := by
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨Q, hQmem, rfl⟩ := ha
    have hQne : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQmem
    exact mt Ideal.absNorm_eq_zero_iff.mp hQne
  rw [multiplicity_multiset_prod _ hnonzero, Multiset.map_map]
  have hterm : ∀ Q ∈ fs,
      multiplicity p (Ideal.absNorm Q) =
        if Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) then Q.inertiaDeg ℤ else 0 := by
    intro Q hQmem
    have hQirr : Irreducible Q := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQmem
    have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQirr.prime
    have hQne : Q ≠ ⊥ := hQirr.ne_zero
    have hunder_prime : (Q.under ℤ).IsPrime := Ideal.IsPrime.under ℤ Q
    have hunder_ne : Q.under ℤ ≠ ⊥ := by
      have hne0 : Ideal.absNorm Q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hQne
      have hmem : ((Ideal.absNorm Q : ℕ) : ℤ) ∈ Q.under ℤ := by
        rw [Ideal.mem_comap]
        simpa using Ideal.absNorm_mem Q
      intro hbot
      rw [hbot, Ideal.mem_bot] at hmem
      exact hne0 (Int.natCast_eq_zero.mp hmem)
    obtain ⟨q, hq_gen⟩ := IsPrincipalIdealRing.principal (Q.under ℤ)
    have hq_span : Q.under ℤ = Ideal.span {q} := hq_gen
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, Ideal.span_singleton_zero] at hq_span
      exact hunder_ne hq_span
    have hq_prime : Prime q :=
      (Ideal.span_singleton_prime hq_ne).mp (hq_span ▸ hunder_prime)
    have hq_nat_prime : q.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hq_prime
    have hunder_eq : Q.under ℤ = Ideal.span {(q.natAbs : ℤ)} := by
      rw [hq_span, Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs q
    have : Q.LiesOver (Ideal.span {(q.natAbs : ℤ)}) := ⟨hunder_eq.symm⟩
    have habsQ : Ideal.absNorm Q = q.natAbs ^ Q.inertiaDeg ℤ := by
      have h := Ideal.natAbs_pow_inertiaDeg (R := 𝓞 K) (q.natAbs : ℤ) Q
      rw [Int.natAbs_natCast] at h
      exact h.symm
    rw [habsQ]
    split_ifs with hmem
    · have hqp : q.natAbs = p := by
        have hover : Q.under ℤ = Ideal.span {(p : ℤ)} := hmem.2.over.symm
        rw [hunder_eq, Ideal.span_singleton_eq_span_singleton] at hover
        have hass := Int.associated_iff_natAbs.mp hover
        rw [Int.natAbs_natCast, Int.natAbs_natCast] at hass
        exact hass
      rw [hqp, multiplicity_pow_self hp.ne_zero hp.prime.not_isUnit]
    · have hqp : q.natAbs ≠ p := by
        intro heq
        apply hmem
        refine ⟨hQprime, ⟨?_⟩⟩
        rw [← heq, hunder_eq]
      have hndvd : ¬ p ∣ q.natAbs ^ Q.inertiaDeg ℤ := fun hdvd ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq_nat_prime).mp (hp.dvd_of_dvd_pow hdvd)).symm
      exact multiplicity_eq_zero_of_not_dvd hndvd
  have hsum_eq :
      (fs.map (fun Q ↦ multiplicity p (Ideal.absNorm Q))).sum =
        (fs.map (fun Q ↦
          if Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) then Q.inertiaDeg ℤ else 0)).sum := by
    congr 1
    exact Multiset.map_congr rfl hterm
  rw [Function.comp_def, hsum_eq, Finset.sum_multiset_map_count]
  let S := ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset
  have h1 :
      ∑ Q ∈ fs.toFinset, fs.count Q •
          (if Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) then Q.inertiaDeg ℤ else 0) =
        ∑ Q ∈ fs.toFinset ∩ S, Q.inertiaDeg ℤ * fs.count Q := by
    have hcongr :
        ∑ Q ∈ fs.toFinset, fs.count Q •
            (if Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) then Q.inertiaDeg ℤ else 0) =
          ∑ Q ∈ fs.toFinset, if Q ∈ S then Q.inertiaDeg ℤ * fs.count Q else 0 := by
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      by_cases hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)
      · simp [S, hQ, smul_eq_mul, mul_comm]
      · simp [S, hQ]
    rw [hcongr, Finset.sum_ite_mem]
  have h2 :
      ∑ Q ∈ fs.toFinset ∩ S, Q.inertiaDeg ℤ * fs.count Q =
        ∑ Q ∈ S, Q.inertiaDeg ℤ * fs.count Q := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro Q hQS hQnot
    have hnotmem : Q ∉ fs := by
      intro hmem
      exact hQnot (Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr hmem, hQS⟩)
    simp [Multiset.count_eq_zero.mpr hnotmem]
  rw [h1, h2]
  rfl

/-- If $p \mid N_{K/\mathbb{Q}}(x)$ for nonzero $x \in \mathcal{O}_K$, then $x$ belongs to some
prime ideal $\mathfrak{Q}$ lying over $(p)$. -/
theorem exists_primeOver_mem_of_dvd_norm {p : ℕ} [Fact p.Prime] {x : 𝓞 K} (hx : x ≠ 0)
    (hdvd : (p : ℤ) ∣ Algebra.norm ℤ x) :
    ∃ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), x ∈ Q := by
  classical
  have hnorm_ne : Algebra.norm ℤ x ≠ 0 := by
    intro h0
    exact hx ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mp h0)
  have hpos : 0 < padicValInt p (Algebra.norm ℤ x) := by
    have h := (padicValInt_dvd_iff 1 (Algebra.norm ℤ x)).mp (by simpa using hdvd)
    exact Nat.succ_le_iff.mp (h.resolve_left hnorm_ne)
  rw [padicValInt_norm_eq_sum hx] at hpos
  obtain ⟨Q, hQmem, hQpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  have hQover : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := Set.mem_toFinset.mp hQmem
  have : Q.IsPrime := hQover.1
  have hQne : Q ≠ ⊥ := by
    intro hbot
    have hover := hQover.2.over
    rw [hbot] at hover
    have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [hover] at hp_mem
    have h0 : algebraMap ℤ (𝓞 K) p = 0 := Ideal.mem_bot.mp hp_mem
    exact (Fact.out : p.Prime).ne_zero (by simpa using h0)
  have hval_pos : 0 < primeVal Q x := Nat.pos_of_ne_zero (right_ne_zero_of_mul hQpos)
  exact ⟨Q, hQover, (primeVal_pos_iff hQne hx).mp hval_pos⟩

/-- General norm formula in a degree-$7$ number field: if $\beta \in \mathcal{O}_K \setminus
\mathbb{Z}$ satisfies a monic degree-$7$ polynomial $P \in \mathbb{Z}[x]$, then
$N_{K/\mathbb{Q}}(\beta) = -P(0)$. -/
theorem norm_eq_neg_coeff_zero_of_aeval_eq_zero {β : 𝓞 K} (hK : Module.finrank ℚ K = 7)
    {P : ℤ[X]} (hP : P.Monic) (hdeg : P.natDegree = 7) (hroot : Polynomial.aeval β P = 0)
    (hβ : β ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    Algebra.norm ℤ β = -P.coeff 0 := by
  let θ' : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨β, isIntegralPrimitive_of_not_mem_range_int hK hβ⟩
  have hmin : minpoly ℤ β = P :=
    minpoly_eq_of_aeval_eq_zero hK hP hdeg hroot hβ
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int β]
  have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly θ'.powerBasis
  have hdim : θ'.powerBasis.dim = 7 := by
    rw [← θ'.powerBasis.finrank, hK]
  rw [θ'.powerBasis_gen, hdim, NumberField.RingOfIntegers.minpoly_rat_coe, hmin] at hpb
  rw [hpb]
  simp [Polynomial.coeff_map]
  norm_num

/-- The norm of $\theta$ is $-b$. -/
theorem norm_theta {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) :
    Algebra.norm ℤ θ.1 = -b := by
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  have hθ_not_int : θ.1 ∉ Set.range (algebraMap ℤ (𝓞 K)) :=
    not_mem_range_int_of_adjoin_eq_top hK θ.2
  have hroot : Polynomial.aeval θ.1 (trinomial a b) = 0 := by
    rw [← hmin]; exact minpoly.aeval ℤ θ.1
  have h := norm_eq_neg_coeff_zero_of_aeval_eq_zero hK (trinomial_monic a b)
    (trinomial_natDegree a b) hroot hθ_not_int
  simpa using h

/-- For any integer $c$, $N_{K/\mathbb{Q}}(\theta - c) = -(c^7 + ac + b)$. -/
theorem norm_theta_sub {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (c : ℤ) :
    Algebra.norm ℤ (θ.1 - (c : 𝓞 K)) = -(c ^ 7 + a * c + b) := by
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  let P : ℤ[X] := (trinomial a b).comp (X + C c)
  have hP_mon : P.Monic :=
    (trinomial_monic a b).comp (monic_X_add_C c) (by rw [natDegree_X_add_C]; decide)
  have hP_deg : P.natDegree = 7 := by
    dsimp [P]
    rw [Polynomial.natDegree_comp, trinomial_natDegree, natDegree_X_add_C, mul_one]
  have hroot : Polynomial.aeval (θ.1 - (c : 𝓞 K)) P = 0 := by
    dsimp [P]
    rw [Polynomial.aeval_comp]
    have hsub : Polynomial.aeval (θ.1 - (c : 𝓞 K)) (X + C c) = θ.1 := by
      simp
    rw [hsub, ← hmin]
    exact minpoly.aeval ℤ θ.1
  have hnot_int : θ.1 - (c : 𝓞 K) ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
    rintro ⟨k, hk⟩
    apply not_mem_range_int_of_adjoin_eq_top hK θ.2
    refine ⟨k + c, ?_⟩
    rw [map_add, hk]
    simp
  have h := norm_eq_neg_coeff_zero_of_aeval_eq_zero hK hP_mon hP_deg hroot hnot_int
  have hcoeff0 : P.coeff 0 = c ^ 7 + a * c + b := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hev : P.eval 0 = (trinomial a b).eval c := by
      simp [P, Polynomial.eval_comp]
    rw [hev, trinomial_eval]
  rw [hcoeff0] at h
  exact h

/-- For any integer $c$, $N_{K/\mathbb{Q}}(\theta + c) = -((-c)^7 + a(-c) + b)$. -/
theorem norm_theta_add {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (c : ℤ) :
    Algebra.norm ℤ (θ.1 + (c : 𝓞 K)) = -((-c) ^ 7 + a * (-c) + b) := by
  have h := norm_theta_sub hmin (-c)
  simpa [sub_neg_eq_add] using h

end DegreeSeven

/-- Existence of a number field $K = \mathbb{Q}(\theta)$ with an integral primitive element
$\theta$ having minimal polynomial $x^7 + ax + b$, whenever $x^7 + ax + b$ is irreducible in
$\mathbb{Z}[x]$. -/
theorem exists_numberField_of_irreducible_trinomial {a b : ℤ}
    (hirr : Irreducible (trinomial a b)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
      minpoly ℤ θ.1 = trinomial a b := by
  let fQ : ℚ[X] := (trinomial a b).map (algebraMap ℤ ℚ)
  have hfQ_mon : fQ.Monic := (trinomial_monic a b).map _
  have hfQ_irr : Irreducible fQ := by
    have hprim : (trinomial a b).IsPrimitive := (trinomial_monic a b).isPrimitive
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have : Fact (Irreducible fQ) := ⟨hfQ_irr⟩
  have hfin : FiniteDimensional ℚ (AdjoinRoot fQ) := (AdjoinRoot.powerBasis hfQ_irr.ne_zero).finite
  have hcz : CharZero (AdjoinRoot fQ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot fQ)).injective
  have hnf : NumberField (AdjoinRoot fQ) := { to_charZero := hcz, to_finiteDimensional := hfin }
  let r : AdjoinRoot fQ := AdjoinRoot.root fQ
  have hr_rootQ : Polynomial.aeval r fQ = 0 := by
    have h1 : @Polynomial.aeval ℚ (AdjoinRoot fQ) _ _ (AdjoinRoot.instAlgebra fQ) r fQ = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have halg : (AdjoinRoot.instAlgebra fQ : Algebra ℚ (AdjoinRoot fQ)) =
        DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    rwa [halg] at h1
  have hr_int : IsIntegral ℤ r := by
    refine ⟨trinomial a b, trinomial_monic a b, ?_⟩
    have h := hr_rootQ
    simp only [fQ, trinomial_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, map_add, map_pow, map_mul, aeval_X, aeval_C] at h
    rw [trinomial_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simpa using h
  let θ_val : 𝓞 (AdjoinRoot fQ) := ⟨r, hr_int⟩
  have hprim : Algebra.adjoin ℚ {(θ_val : AdjoinRoot fQ)} = ⊤ := by
    have h1 := AdjoinRoot.adjoinRoot_eq_top (f := fQ)
    have halg : (AdjoinRoot.instAlgebra fQ : Algebra ℚ (AdjoinRoot fQ)) =
        DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    rwa [halg] at h1
  let θ : TauCeti.NumberField.IntegralPrimitiveElement (AdjoinRoot fQ) := ⟨θ_val, hprim⟩
  have hminQ : minpoly ℚ (θ.1 : AdjoinRoot fQ) = fQ := by
    have h := AdjoinRoot.minpoly_root hfQ_irr.ne_zero
    rw [hfQ_mon.leadingCoeff, inv_one, map_one, mul_one] at h
    have halg : (AdjoinRoot.instAlgebra fQ : Algebra ℚ (AdjoinRoot fQ)) =
        DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    rwa [halg] at h
  have hminZ : minpoly ℤ θ.1 = trinomial a b := by
    rw [NumberField.RingOfIntegers.minpoly_rat_coe] at hminQ
    exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hminQ
  exact ⟨AdjoinRoot fQ, inferInstance, hnf, θ, hminZ⟩

end Papers.arxiv_2301_00365
