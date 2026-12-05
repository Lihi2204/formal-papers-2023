module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Papers.arxiv_2309_11229.WeilAndQuartic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four

/-!
# Linear Kernel Distribution of Second Derivatives of $\mathrm{tr}_n(x^{15})$

This module formalizes the linear-kernel equations and root-count distribution for the second-order
derivatives $D_{ab} D_a f$ of $f(x) = \mathrm{tr}_n(x^{15})$ over $\mathbb{F}_{2^n}$
(`arXiv:2309.11229v1`, Section 4, `main.tex:1069-1269`), proved under standard Lean axioms.

## Main results

- `quarticFifteenFunc`, `isQuadraticFunction_secondDeriv_quarticFifteenFunc`: $f(x) =
  \mathrm{tr}_n(x^{15})$ lies in $\mathrm{RM}(4, n)$, so every second derivative $D_c D_a f$ is
  quadratic.
- `quarticFifteenR`, `quarticFifteenQ`, `quarticFifteenP`,
  `mem_linearKernel_secondDeriv_comp_mul_iff`, `mul_mem_linearKernel_secondDeriv_iff`: repaired
  `Lemma \ref{lem:PQR}` characterizing $\mathcal{E}_{(D_{ab} D_a f)(a\,\cdot)}$ and
  $\mathcal{E}_{D_{ab} D_a f}$ via $P(x, a, b) = 0$.
- `numRootsP_eq_add`, `numRootsQ_eq_add`, `numRootsR_mem_range`, `numRootsQ_mem_range`,
  `numRootsP_mem_range_even`, `numRootsP_mem_range_odd`: `Lemma \ref{lem:N_PQR_range}`.
- `numRootsP_le_sixteen_of_numRootsR_eq_four`, `card_numRootsR_eq_four_even_ge`,
  `finrank_linearKernelSubmodule_secondDeriv_even`, `numRootsP_le_eight_of_numRootsR_eq_four`:
  `Lemma \ref{dim_4_even}`, `Theorem \ref{th:N_R_even}`, `Theorem \ref{dim4_even}`, and
  `Lemma \ref{dim4_odd_prev}`.

## Formalization notes

- `Lemma \ref{lem:PQR}` (`main.tex:1071`, `1099`): `mul_mem_linearKernel_secondDeriv_iff` restores
  the omitted scaling factor $a$ on $x$ ($a x \in \mathcal{E}_{D_{ab} D_a f} \iff P(x, a, b) = 0$).
- `Theorem \ref{dim4_even}` (`main.tex:1203-1219`): for $n = 6$, the two degenerate elements
  $b \in \{0, 1\}$ also have $\dim(\mathcal{E}_{D_{ab} D_a f}) = n = 6$, so the upper bound
  applies to $b \in \mathbb{F}_{2^n} \setminus \{0, 1\}$ with $\dim = 6$.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2309_11229

section DefinitionsAndPQR

private lemma charP_two_of_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- The quartic trace monomial Boolean function $f(x) = \mathrm{tr}_n(x^{15})$ on $F$. -/
noncomputable def quarticFifteenFunc (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    ZMod 2 :=
  absTrace F (x ^ 15)

lemma quarticFifteenFunc_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    quarticFifteenFunc F x = absTrace F (x ^ 15) := by rw [quarticFifteenFunc]

@[simp]
lemma quarticFifteenFunc_apply (F : Type*) [Field F] [Algebra (ZMod 2) F] (x : F) :
    quarticFifteenFunc F x = absTrace F (x ^ 15) := by rw [quarticFifteenFunc]

lemma binaryWeight_fifteen : binaryWeight 15 = 4 := by
  rw [show (15 : ℕ) = 2 ^ 4 - 1 by rfl, binaryWeight_two_pow_sub_one]

lemma quarticFifteenFunc_mem_rmCodeOver (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    quarticFifteenFunc F ∈ rmCodeOver F 4 := by
  have h := absTrace_mul_pow_mem_rmCodeOver (F := F) (1 : F) 15
  rw [binaryWeight_fifteen] at h
  rwa [show quarticFifteenFunc F = fun x : F ↦ absTrace F (1 * x ^ 15) by
    ext x; simp [quarticFifteenFunc_apply]]

lemma deriv_quarticFifteenFunc_mem_rmCodeOver {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a : F) :
    deriv a (quarticFifteenFunc F) ∈ rmCodeOver F 3 := by
  simpa using deriv_mem_rmCodeOver (quarticFifteenFunc_mem_rmCodeOver F) a

/-- Every second-order derivative $D_c D_a(\mathrm{tr}_n(x^{15}))$ is quadratic. -/
theorem isQuadraticFunction_secondDeriv_quarticFifteenFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a c : F) :
    IsQuadraticFunction F (deriv c (deriv a (quarticFifteenFunc F))) := by
  rw [isQuadraticFunction_iff]
  simpa using deriv_mem_rmCodeOver (deriv_quarticFifteenFunc_mem_rmCodeOver a) c

/-- Every second-order derivative $D_{ab} D_a(\mathrm{tr}_n(x^{15}))$ is quadratic. -/
theorem isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a b : F) :
    IsQuadraticFunction F (deriv (a * b) (deriv a (quarticFifteenFunc F))) :=
  isQuadraticFunction_secondDeriv_quarticFifteenFunc a (a * b)

/-- Auxiliary polynomial value $R(x, a, b)$ (`main.tex:1084`). -/
def quarticFifteenR {F : Type*} [CommRing F] (a b x : F) : F :=
  let u := (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)
  a ^ 30 * (b ^ 2 + b) ^ 6 * u ^ 4 + a ^ 15 * (b ^ 2 + b) ^ 5 * u

lemma quarticFifteenR_def {F : Type*} [CommRing F] (a b x : F) :
    quarticFifteenR a b x =
      a ^ 30 * (b ^ 2 + b) ^ 6 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) ^ 4 +
        a ^ 15 * (b ^ 2 + b) ^ 5 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) := by
  rw [quarticFifteenR]

@[simp]
lemma quarticFifteenR_apply {F : Type*} [CommRing F] (a b x : F) :
    quarticFifteenR a b x =
      a ^ 30 * (b ^ 2 + b) ^ 6 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) ^ 4 +
        a ^ 15 * (b ^ 2 + b) ^ 5 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) := by
  rw [quarticFifteenR]

/-- Auxiliary polynomial value $Q(x, a, b)$ (`main.tex:1079`). -/
def quarticFifteenQ {F : Type*} [Field F] (a b x : F) : F :=
  ((b ^ 2 + b) ^ 4)⁻¹ * quarticFifteenR a b x * (quarticFifteenR a b x + 1)

lemma quarticFifteenQ_def {F : Type*} [Field F] (a b x : F) :
    quarticFifteenQ a b x =
      ((b ^ 2 + b) ^ 4)⁻¹ * quarticFifteenR a b x * (quarticFifteenR a b x + 1) := by
  rw [quarticFifteenQ]

@[simp]
lemma quarticFifteenQ_apply {F : Type*} [Field F] (a b x : F) :
    quarticFifteenQ a b x =
      ((b ^ 2 + b) ^ 4)⁻¹ * quarticFifteenR a b x * (quarticFifteenR a b x + 1) := by
  rw [quarticFifteenQ]

/-- Auxiliary polynomial value $P(x, a, b)$ (`main.tex:1074`). -/
def quarticFifteenP {F : Type*} [Field F] (a b x : F) : F :=
  quarticFifteenQ a b x * (quarticFifteenQ a b x + 1)

lemma quarticFifteenP_def {F : Type*} [Field F] (a b x : F) :
    quarticFifteenP a b x = quarticFifteenQ a b x * (quarticFifteenQ a b x + 1) := by
  rw [quarticFifteenP]

@[simp]
lemma quarticFifteenP_apply {F : Type*} [Field F] (a b x : F) :
    quarticFifteenP a b x = quarticFifteenQ a b x * (quarticFifteenQ a b x + 1) := by
  rw [quarticFifteenP]

lemma secondDeriv_quarticFifteenFunc_eq_zero_of_eq_zero {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {a : F} (ha : a = 0) (b : F) :
    deriv (a * b) (deriv a (quarticFifteenFunc F)) = 0 := by subst ha; simp

lemma secondDeriv_quarticFifteenFunc_eq_zero_of_mul_eq_zero {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (a : F) {b : F} (hb : b = 0) :
    deriv (a * b) (deriv a (quarticFifteenFunc F)) = 0 := by subst hb; simp

lemma secondDeriv_quarticFifteenFunc_eq_zero_of_mul_eq_self {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {a b : F} (hab : a * b = a) :
    deriv (a * b) (deriv a (quarticFifteenFunc F)) = 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F); rw [hab, deriv_self]

lemma linearKernel_zero_eq_univ {F : Type*} [Add F] :
    linearKernel F (0 : F → ZMod 2) = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, mem_linearKernel_iff]
  exact Or.inl fun y ↦ by simp

lemma linearKernel_secondDeriv_quarticFifteenFunc_eq_univ {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {a b : F} (h : a = 0 ∨ b = 0 ∨ b = 1) :
    linearKernel F (deriv (a * b) (deriv a (quarticFifteenFunc F))) = Set.univ := by
  rcases h with rfl | rfl | rfl
  · rw [secondDeriv_quarticFifteenFunc_eq_zero_of_eq_zero rfl b, linearKernel_zero_eq_univ]
  · rw [secondDeriv_quarticFifteenFunc_eq_zero_of_mul_eq_zero a rfl, linearKernel_zero_eq_univ]
  · rw [secondDeriv_quarticFifteenFunc_eq_zero_of_mul_eq_self (mul_one a),
      linearKernel_zero_eq_univ]

lemma quarticFifteenP_eq_zero_of_degenerate {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {a b : F} (h : a = 0 ∨ b = 0 ∨ b = 1) (x : F) :
    quarticFifteenP a b x = 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  rcases h with rfl | rfl | rfl
  · simp
  · simp
  · have h1 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1; simp [h1]

private lemma sq_add_self_ne_zero_of_ne_zero_ne_one {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) : b ^ 2 + b ≠ 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F); intro h
  rcases mul_eq_zero.mp (by linear_combination h : b * (b + 1) = 0) with rfl | hb1'
  · exact hb0 rfl
  · exact hb1 (CharTwo.add_eq_zero.mp hb1')

private lemma of_ring_two_mul {F : Type*} [CommRing F] [CharP F 2] {a b q : F}
    (h : a = 2 * q + b) : a = b := by
  rw [h, CharTwo.two_eq_zero (R := F), zero_mul, zero_add]

private lemma pow_four_add_charTwo {F : Type*} [CommRing F] [CharP F 2] (u v : F) :
    (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, add_pow_char u v 2,
    add_pow_char (u ^ 2) (v ^ 2) 2, ← pow_mul, ← pow_mul]

private lemma pow_eight_add_charTwo {F : Type*} [CommRing F] [CharP F 2] (u v : F) :
    (u + v) ^ 8 = u ^ 8 + v ^ 8 := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, pow_four_add_charTwo u v,
    add_pow_char (u ^ 4) (v ^ 4) 2, ← pow_mul, ← pow_mul]

private lemma add_pow_fifteen_charTwo {F : Type*} [CommRing F] [CharP F 2] (z u : F) :
    (z + u) ^ 15 =
      z ^ 15 + z ^ 14 * u + z ^ 13 * u ^ 2 + z ^ 12 * u ^ 3 +
      z ^ 11 * u ^ 4 + z ^ 10 * u ^ 5 + z ^ 9 * u ^ 6 + z ^ 8 * u ^ 7 +
      z ^ 7 * u ^ 8 + z ^ 6 * u ^ 9 + z ^ 5 * u ^ 10 + z ^ 4 * u ^ 11 +
      z ^ 3 * u ^ 12 + z ^ 2 * u ^ 13 + z * u ^ 14 + u ^ 15 := by
  have h3 : (z + u) ^ 3 = z ^ 3 + z ^ 2 * u + z * u ^ 2 + u ^ 3 := by
    rw [show (z + u) ^ 3 = (z + u) * (z + u) ^ 2 by ring, add_pow_char z u 2]; ring
  have h12 : (z + u) ^ 12 = z ^ 12 + z ^ 8 * u ^ 4 + z ^ 4 * u ^ 8 + u ^ 12 := by
    rw [show (z + u) ^ 12 = (z + u) ^ 4 * (z + u) ^ 8 by ring,
      pow_four_add_charTwo z u, pow_eight_add_charTwo z u]; ring
  rw [show (z + u) ^ 15 = (z + u) ^ 3 * (z + u) ^ 12 by ring, h3, h12]; ring

private lemma z_sum3 {F : Type*} [CommRing F] (z c1 c2 c3 c : F)
    (h : c1 + c2 + c3 = c) : z * c1 + z * c2 + z * c3 = c * z := by
  rw [← mul_add, ← mul_add, h, mul_comm]

private lemma fourth_diff_pow_fifteen {F : Type*} [CommRing F] [CharP F 2] (b x y : F) :
    (0 ^ 15 + (0 + 1) ^ 15 + (0 + b) ^ 15 + (0 + b + 1) ^ 15) +
      (x ^ 15 + (x + 1) ^ 15 + (x + b) ^ 15 + (x + b + 1) ^ 15) +
      (y ^ 15 + (y + 1) ^ 15 + (y + b) ^ 15 + (y + b + 1) ^ 15) +
      ((x + y) ^ 15 + (x + y + 1) ^ 15 + (x + y + b) ^ 15 + (x + y + b + 1) ^ 15) =
      ((b ^ 2 + b) * x ^ 4 + (b ^ 4 + b) * x ^ 2 + (b ^ 4 + b ^ 2) * x) * y ^ 8 +
        ((b ^ 2 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 2 + (b ^ 8 + b ^ 2) * x) * y ^ 4 +
        ((b ^ 4 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 4 + (b ^ 8 + b ^ 4) * x) * y ^ 2 +
        ((b ^ 4 + b ^ 2) * x ^ 8 + (b ^ 8 + b ^ 2) * x ^ 4 + (b ^ 8 + b ^ 4) * x ^ 2) * y := by
  have hb1 : 1 + b + (b + 1) = 0 := of_ring_two_mul (q := b + 1) (by ring)
  have hb2 : 1 + b ^ 2 + (b + 1) ^ 2 = 0 := by
    rw [add_pow_char b 1 2]; exact of_ring_two_mul (q := b ^ 2 + 1) (by ring)
  have hb4 : 1 + b ^ 4 + (b + 1) ^ 4 = 0 := by
    rw [pow_four_add_charTwo b 1]; exact of_ring_two_mul (q := b ^ 4 + 1) (by ring)
  have hb8 : 1 + b ^ 8 + (b + 1) ^ 8 = 0 := by
    rw [pow_eight_add_charTwo b 1]; exact of_ring_two_mul (q := b ^ 8 + 1) (by ring)
  have hb3 : 1 + b ^ 3 + (b + 1) ^ 3 = b ^ 2 + b := by
    rw [show (b + 1) ^ 3 = (b + 1) * (b + 1) ^ 2 by ring, add_pow_char b 1 2]
    exact of_ring_two_mul (q := b ^ 3 + 1) (by ring)
  have hb5 : 1 + b ^ 5 + (b + 1) ^ 5 = b ^ 4 + b := by
    rw [show (b + 1) ^ 5 = (b + 1) * (b + 1) ^ 4 by ring, pow_four_add_charTwo b 1]
    exact of_ring_two_mul (q := b ^ 5 + 1) (by ring)
  have hb6 : 1 + b ^ 6 + (b + 1) ^ 6 = b ^ 4 + b ^ 2 := by
    rw [show (b + 1) ^ 6 = (b + 1) ^ 2 * (b + 1) ^ 4 by ring,
      add_pow_char b 1 2, pow_four_add_charTwo b 1]
    exact of_ring_two_mul (q := b ^ 6 + 1) (by ring)
  have hb9 : 1 + b ^ 9 + (b + 1) ^ 9 = b ^ 8 + b := by
    rw [show (b + 1) ^ 9 = (b + 1) * (b + 1) ^ 8 by ring, pow_eight_add_charTwo b 1]
    exact of_ring_two_mul (q := b ^ 9 + 1) (by ring)
  have hb10 : 1 + b ^ 10 + (b + 1) ^ 10 = b ^ 8 + b ^ 2 := by
    rw [show (b + 1) ^ 10 = (b + 1) ^ 2 * (b + 1) ^ 8 by ring,
      add_pow_char b 1 2, pow_eight_add_charTwo b 1]
    exact of_ring_two_mul (q := b ^ 10 + 1) (by ring)
  have hb12 : 1 + b ^ 12 + (b + 1) ^ 12 = b ^ 8 + b ^ 4 := by
    rw [show (b + 1) ^ 12 = (b + 1) ^ 4 * (b + 1) ^ 8 by ring,
      pow_four_add_charTwo b 1, pow_eight_add_charTwo b 1]
    exact of_ring_two_mul (q := b ^ 12 + 1) (by ring)
  have hH : ∀ z : F, z ^ 15 + (z + 1) ^ 15 + (z + b) ^ 15 + (z + b + 1) ^ 15 =
      (1 + b ^ 15 + (b + 1) ^ 15) + (1 + b ^ 14 + (b + 1) ^ 14) * z +
      (1 + b ^ 13 + (b + 1) ^ 13) * z ^ 2 + (b ^ 8 + b ^ 4) * z ^ 3 +
      (1 + b ^ 11 + (b + 1) ^ 11) * z ^ 4 + (b ^ 8 + b ^ 2) * z ^ 5 +
      (b ^ 8 + b) * z ^ 6 + (1 + b ^ 7 + (b + 1) ^ 7) * z ^ 8 +
      (b ^ 4 + b ^ 2) * z ^ 9 + (b ^ 4 + b) * z ^ 10 + (b ^ 2 + b) * z ^ 12 := fun z ↦ by
    rw [add_assoc z b 1, add_pow_fifteen_charTwo z 1, add_pow_fifteen_charTwo z b,
      add_pow_fifteen_charTwo z (b + 1)]
    simp only [one_pow, mul_one]
    have hz15 : z ^ 15 + z ^ 15 + z ^ 15 + z ^ 15 = 0 := of_ring_two_mul (q := 2 * z ^ 15) (by ring)
    have hz14 := z_sum3 (z ^ 14) 1 b (b + 1) 0 hb1
    have hz13 := z_sum3 (z ^ 13) 1 (b ^ 2) ((b + 1) ^ 2) 0 hb2
    have hz11 := z_sum3 (z ^ 11) 1 (b ^ 4) ((b + 1) ^ 4) 0 hb4
    have hz7 := z_sum3 (z ^ 7) 1 (b ^ 8) ((b + 1) ^ 8) 0 hb8
    have hz12 := z_sum3 (z ^ 12) 1 (b ^ 3) ((b + 1) ^ 3) (b ^ 2 + b) hb3
    have hz10 := z_sum3 (z ^ 10) 1 (b ^ 5) ((b + 1) ^ 5) (b ^ 4 + b) hb5
    have hz9 := z_sum3 (z ^ 9) 1 (b ^ 6) ((b + 1) ^ 6) (b ^ 4 + b ^ 2) hb6
    have hz6 := z_sum3 (z ^ 6) 1 (b ^ 9) ((b + 1) ^ 9) (b ^ 8 + b) hb9
    have hz5 := z_sum3 (z ^ 5) 1 (b ^ 10) ((b + 1) ^ 10) (b ^ 8 + b ^ 2) hb10
    have hz3 := z_sum3 (z ^ 3) 1 (b ^ 12) ((b + 1) ^ 12) (b ^ 8 + b ^ 4) hb12
    linear_combination hz15 + hz14 + hz13 + hz11 + hz7 + hz12 + hz10 + hz9 + hz6 + hz5 + hz3
  have hH0 : 0 ^ 15 + (0 + 1) ^ 15 + (0 + b) ^ 15 + (0 + b + 1) ^ 15 =
      1 + b ^ 15 + (b + 1) ^ 15 := by
    rw [hH 0]
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0), zero_pow (by decide : 6 ≠ 0),
      zero_pow (by decide : 8 ≠ 0), zero_pow (by decide : 9 ≠ 0), zero_pow (by decide : 10 ≠ 0),
      zero_pow (by decide : 12 ≠ 0), add_zero]
  have d0 : (1 : F) + 1 + 1 + 1 = 0 := of_ring_two_mul (q := 2) (by ring)
  have d1 : (0 : F) + x + y + (x + y) = 0 := of_ring_two_mul (q := x + y) (by ring)
  have d2 : (0 : F) ^ 2 + x ^ 2 + y ^ 2 + (x + y) ^ 2 = 0 := by
    rw [add_pow_char x y 2]; exact of_ring_two_mul (q := x ^ 2 + y ^ 2) (by ring)
  have d4 : (0 : F) ^ 4 + x ^ 4 + y ^ 4 + (x + y) ^ 4 = 0 := by
    rw [pow_four_add_charTwo x y]; exact of_ring_two_mul (q := x ^ 4 + y ^ 4) (by ring)
  have d8 : (0 : F) ^ 8 + x ^ 8 + y ^ 8 + (x + y) ^ 8 = 0 := by
    rw [pow_eight_add_charTwo x y]; exact of_ring_two_mul (q := x ^ 8 + y ^ 8) (by ring)
  have d3 : (0 : F) ^ 3 + x ^ 3 + y ^ 3 + (x + y) ^ 3 = x ^ 2 * y + x * y ^ 2 := by
    rw [show (x + y) ^ 3 = (x + y) * (x + y) ^ 2 by ring, add_pow_char x y 2]
    exact of_ring_two_mul (q := x ^ 3 + y ^ 3) (by ring)
  have d5 : (0 : F) ^ 5 + x ^ 5 + y ^ 5 + (x + y) ^ 5 = x ^ 4 * y + x * y ^ 4 := by
    rw [show (x + y) ^ 5 = (x + y) * (x + y) ^ 4 by ring, pow_four_add_charTwo x y]
    exact of_ring_two_mul (q := x ^ 5 + y ^ 5) (by ring)
  have d6 : (0 : F) ^ 6 + x ^ 6 + y ^ 6 + (x + y) ^ 6 = x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 := by
    rw [show (x + y) ^ 6 = (x + y) ^ 2 * (x + y) ^ 4 by ring,
      add_pow_char x y 2, pow_four_add_charTwo x y]
    exact of_ring_two_mul (q := x ^ 6 + y ^ 6) (by ring)
  have d9 : (0 : F) ^ 9 + x ^ 9 + y ^ 9 + (x + y) ^ 9 = x ^ 8 * y + x * y ^ 8 := by
    rw [show (x + y) ^ 9 = (x + y) * (x + y) ^ 8 by ring, pow_eight_add_charTwo x y]
    exact of_ring_two_mul (q := x ^ 9 + y ^ 9) (by ring)
  have d10 : (0 : F) ^ 10 + x ^ 10 + y ^ 10 + (x + y) ^ 10 =
      x ^ 8 * y ^ 2 + x ^ 2 * y ^ 8 := by
    rw [show (x + y) ^ 10 = (x + y) ^ 2 * (x + y) ^ 8 by ring,
      add_pow_char x y 2, pow_eight_add_charTwo x y]
    exact of_ring_two_mul (q := x ^ 10 + y ^ 10) (by ring)
  have d12 : (0 : F) ^ 12 + x ^ 12 + y ^ 12 + (x + y) ^ 12 =
      x ^ 8 * y ^ 4 + x ^ 4 * y ^ 8 := by
    rw [show (x + y) ^ 12 = (x + y) ^ 4 * (x + y) ^ 8 by ring,
      pow_four_add_charTwo x y, pow_eight_add_charTwo x y]
    exact of_ring_two_mul (q := x ^ 12 + y ^ 12) (by ring)
  have hgroup : ∀ c0 c1 c2 c3 c4 c5 c6 c8 c9 c10 c12 : F,
      c0 + (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 + c6 * x ^ 6 +
        c8 * x ^ 8 + c9 * x ^ 9 + c10 * x ^ 10 + c12 * x ^ 12) +
      (c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5 + c6 * y ^ 6 +
        c8 * y ^ 8 + c9 * y ^ 9 + c10 * y ^ 10 + c12 * y ^ 12) +
      (c0 + c1 * (x + y) + c2 * (x + y) ^ 2 + c3 * (x + y) ^ 3 + c4 * (x + y) ^ 4 +
        c5 * (x + y) ^ 5 + c6 * (x + y) ^ 6 + c8 * (x + y) ^ 8 + c9 * (x + y) ^ 9 +
        c10 * (x + y) ^ 10 + c12 * (x + y) ^ 12) =
      c0 * (1 + 1 + 1 + 1) + c1 * (0 + x + y + (x + y)) +
        c2 * (0 ^ 2 + x ^ 2 + y ^ 2 + (x + y) ^ 2) + c3 * (0 ^ 3 + x ^ 3 + y ^ 3 + (x + y) ^ 3) +
        c4 * (0 ^ 4 + x ^ 4 + y ^ 4 + (x + y) ^ 4) + c5 * (0 ^ 5 + x ^ 5 + y ^ 5 + (x + y) ^ 5) +
        c6 * (0 ^ 6 + x ^ 6 + y ^ 6 + (x + y) ^ 6) + c8 * (0 ^ 8 + x ^ 8 + y ^ 8 + (x + y) ^ 8) +
        c9 * (0 ^ 9 + x ^ 9 + y ^ 9 + (x + y) ^ 9) +
        c10 * (0 ^ 10 + x ^ 10 + y ^ 10 + (x + y) ^ 10) +
        c12 * (0 ^ 12 + x ^ 12 + y ^ 12 + (x + y) ^ 12) := by
    intros
    simp only [mul_add, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 8 ≠ 0), zero_pow (by decide : 9 ≠ 0),
      zero_pow (by decide : 10 ≠ 0), zero_pow (by decide : 12 ≠ 0)]
    abel
  rw [hH0, hH x, hH y, hH (x + y), hgroup, d0, d1, d2, d3, d4, d5, d6, d8, d9, d10, d12]
  simp only [mul_zero, zero_add]
  ring

private lemma quarticFifteenP_eq_frobenius_comb {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {b : F} (hb0 : b ≠ 0) (hb1 : b ≠ 1) (a x : F) :
    quarticFifteenP a b x =
      a ^ 15 * ((b ^ 2 + b) * x ^ 4 + (b ^ 4 + b) * x ^ 2 + (b ^ 4 + b ^ 2) * x) +
        (a ^ 15 * ((b ^ 2 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 2 + (b ^ 8 + b ^ 2) * x)) ^ 2 +
        (a ^ 15 * ((b ^ 4 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 4 + (b ^ 8 + b ^ 4) * x)) ^ 4 +
        (a ^ 15 * ((b ^ 4 + b ^ 2) * x ^ 8 + (b ^ 8 + b ^ 2) * x ^ 4 +
          (b ^ 8 + b ^ 4) * x ^ 2)) ^ 8 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have ht4 : (b ^ 2 + b) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1)
  have ht2 : b ^ 4 + b ^ 2 = (b ^ 2 + b) ^ 2 := by rw [add_pow_char (b ^ 2) b 2]; ring
  have ht4' : b ^ 8 + b ^ 4 = (b ^ 2 + b) ^ 4 := by
    rw [show b ^ 8 + b ^ 4 = (b ^ 4 + b ^ 2) ^ 2 by rw [add_pow_char (b ^ 4) (b ^ 2) 2]; ring, ht2]
    ring
  have hz2 : x ^ 4 + x ^ 2 = (x ^ 2 + x) ^ 2 := by rw [add_pow_char (x ^ 2) x 2]; ring
  have hz4 : x ^ 8 + x ^ 4 = (x ^ 2 + x) ^ 4 := by
    rw [show x ^ 8 + x ^ 4 = (x ^ 4 + x ^ 2) ^ 2 by rw [add_pow_char (x ^ 4) (x ^ 2) 2]; ring, hz2]
    ring
  have hc1_pre : (b ^ 2 + b) * x ^ 4 + (b ^ 4 + b) * x ^ 2 + (b ^ 4 + b ^ 2) * x =
      (b ^ 2 + b) * (x ^ 2 + x) ^ 2 + (b ^ 2 + b) ^ 2 * (x ^ 2 + x) := by
    rw [(of_ring_two_mul (q := b ^ 2 * x ^ 2) (by ring :
      (b ^ 2 + b) * (x ^ 4 + x ^ 2) + (b ^ 4 + b ^ 2) * (x ^ 2 + x) =
        2 * (b ^ 2 * x ^ 2) + ((b ^ 2 + b) * x ^ 4 + (b ^ 4 + b) * x ^ 2 +
          (b ^ 4 + b ^ 2) * x))).symm, hz2, ht2]
  have hc2_pre : (b ^ 2 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 2 + (b ^ 8 + b ^ 2) * x =
      (b ^ 2 + b) * ((x ^ 2 + x) ^ 4 + (x ^ 2 + x) ^ 2) +
        ((b ^ 2 + b) ^ 4 + (b ^ 2 + b) ^ 2) * (x ^ 2 + x) := by
    rw [(of_ring_two_mul
      (q := b * x ^ 4 + b ^ 2 * x ^ 2 + b ^ 2 * x ^ 4 + b ^ 4 * x + b ^ 4 * x ^ 2)
      (by ring : (b ^ 2 + b) * ((x ^ 8 + x ^ 4) + (x ^ 4 + x ^ 2)) +
          ((b ^ 8 + b ^ 4) + (b ^ 4 + b ^ 2)) * (x ^ 2 + x) =
        2 * (b * x ^ 4 + b ^ 2 * x ^ 2 + b ^ 2 * x ^ 4 + b ^ 4 * x + b ^ 4 * x ^ 2) +
          ((b ^ 2 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 2 + (b ^ 8 + b ^ 2) * x))).symm,
      hz4, hz2, ht4', ht2]
  have hc4_pre : (b ^ 4 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 4 + (b ^ 8 + b ^ 4) * x =
      ((b ^ 2 + b) ^ 2 + (b ^ 2 + b)) * (x ^ 2 + x) ^ 4 +
        (b ^ 2 + b) ^ 4 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x)) := by
    rw [(of_ring_two_mul (q := b ^ 2 * x ^ 4 + b ^ 2 * x ^ 8 + b ^ 4 * x ^ 2 + b ^ 4 * x ^ 4 +
        b ^ 8 * x ^ 2)
      (by ring : ((b ^ 4 + b ^ 2) + (b ^ 2 + b)) * (x ^ 8 + x ^ 4) +
          (b ^ 8 + b ^ 4) * ((x ^ 4 + x ^ 2) + (x ^ 2 + x)) =
        2 * (b ^ 2 * x ^ 4 + b ^ 2 * x ^ 8 + b ^ 4 * x ^ 2 + b ^ 4 * x ^ 4 + b ^ 8 * x ^ 2) +
          ((b ^ 4 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 4 + (b ^ 8 + b ^ 4) * x))).symm,
      ht2, hz4, ht4', hz2]
  have hc8_pre : (b ^ 4 + b ^ 2) * x ^ 8 + (b ^ 8 + b ^ 2) * x ^ 4 + (b ^ 8 + b ^ 4) * x ^ 2 =
      (b ^ 2 + b) ^ 2 * (x ^ 2 + x) ^ 4 + (b ^ 2 + b) ^ 4 * (x ^ 2 + x) ^ 2 := by
    rw [(of_ring_two_mul (q := b ^ 4 * x ^ 4) (by ring :
      (b ^ 4 + b ^ 2) * (x ^ 8 + x ^ 4) + (b ^ 8 + b ^ 4) * (x ^ 4 + x ^ 2) =
        2 * (b ^ 4 * x ^ 4) + ((b ^ 4 + b ^ 2) * x ^ 8 + (b ^ 8 + b ^ 2) * x ^ 4 +
          (b ^ 8 + b ^ 4) * x ^ 2))).symm, ht2, hz4, ht4', hz2]
  rw [quarticFifteenP_apply, quarticFifteenQ_apply, quarticFifteenR_apply,
    hc1_pre, hc2_pre, hc4_pre, hc8_pre]
  have hinv : ((b ^ 2 + b) ^ 4)⁻¹ *
      (a ^ 30 * (b ^ 2 + b) ^ 6 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) ^ 4 +
        a ^ 15 * (b ^ 2 + b) ^ 5 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b))) =
      (b ^ 2 + b) * ((a ^ 15) ^ 2 * (b ^ 2 + b) *
        ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) ^ 4 +
        a ^ 15 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b))) := by
    rw [show a ^ 30 * (b ^ 2 + b) ^ 6 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) ^ 4 +
          a ^ 15 * (b ^ 2 + b) ^ 5 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) =
        (b ^ 2 + b) ^ 4 * ((b ^ 2 + b) * ((a ^ 15) ^ 2 * (b ^ 2 + b) *
          ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) ^ 4 +
          a ^ 15 * ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)))) by ring,
      ← mul_assoc, inv_mul_cancel₀ ht4, one_mul]
  rw [hinv, show a ^ 30 = (a ^ 15) ^ 2 by ring]
  generalize b ^ 2 + b = t, x ^ 2 + x = z, a ^ 15 = α
  have hu2 : (z ^ 2 + z * t) ^ 2 = z ^ 4 + t ^ 2 * z ^ 2 := by
    rw [add_pow_char (z ^ 2) (z * t) 2]; ring
  have hc2 : t * (z ^ 4 + z ^ 2) + (t ^ 4 + t ^ 2) * z =
      t * (z ^ 2 + z * t) ^ 2 + (t ^ 3 + t) * (z ^ 2 + z * t) := by
    rw [hu2]; exact (of_ring_two_mul (q := t ^ 3 * z ^ 2) (by ring)).symm
  have hc4 : (t ^ 2 + t) * z ^ 4 + t ^ 4 * (z ^ 2 + z) =
      (t ^ 2 + t) * (z ^ 2 + z * t) ^ 2 + t ^ 3 * (z ^ 2 + z * t) := by
    rw [hu2]; exact (of_ring_two_mul (q := t ^ 3 * z ^ 2) (by ring)).symm
  have hc8 : t ^ 2 * z ^ 4 + t ^ 4 * z ^ 2 = t ^ 2 * (z ^ 2 + z * t) ^ 2 := by
    rw [hu2]; ring
  rw [hc2, hc4, hc8, show t * z ^ 2 + t ^ 2 * z = t * (z ^ 2 + z * t) by ring]
  generalize z ^ 2 + z * t = u
  have hr2 : (α ^ 2 * t * u ^ 4 + α * u) ^ 2 = α ^ 4 * t ^ 2 * u ^ 8 + α ^ 2 * u ^ 2 := by
    rw [add_pow_char _ _ 2]; ring
  have hr4 : (α ^ 2 * t * u ^ 4 + α * u) ^ 4 = α ^ 8 * t ^ 4 * u ^ 16 + α ^ 4 * u ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2, add_pow_char _ _ 2]; ring
  have hq : t * (α ^ 2 * t * u ^ 4 + α * u) * (α ^ 2 * t ^ 6 * u ^ 4 + α * t ^ 5 * u + 1) *
      (t * (α ^ 2 * t * u ^ 4 + α * u) * (α ^ 2 * t ^ 6 * u ^ 4 + α * t ^ 5 * u + 1) + 1) =
      (t ^ 6 * (α ^ 2 * t * u ^ 4 + α * u) ^ 2 + t * (α ^ 2 * t * u ^ 4 + α * u)) ^ 2 +
        (t ^ 6 * (α ^ 2 * t * u ^ 4 + α * u) ^ 2 + t * (α ^ 2 * t * u ^ 4 + α * u)) := by ring
  rw [hq, add_pow_char (t ^ 6 * (α ^ 2 * t * u ^ 4 + α * u) ^ 2) _ 2,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, hr4, hr2, mul_pow, mul_pow, mul_pow,
    add_pow_char (t * u ^ 2) ((t ^ 3 + t) * u) 2,
    pow_four_add_charTwo ((t ^ 2 + t) * u ^ 2) (t ^ 3 * u),
    mul_pow, mul_pow, mul_pow, mul_pow, add_pow_char (t ^ 3) t 2, pow_four_add_charTwo (t ^ 2) t]
  ring

/-- Repaired `Lemma \ref{lem:PQR}` (`main.tex:1071`, `1099`): `x` lies in the linear kernel of
`(D_{ab} D_a f)(a ·)` iff `quarticFifteenP a b x = 0`. -/
theorem mem_linearKernel_secondDeriv_comp_mul_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] (a b x : F) :
    x ∈ linearKernel F (fun y ↦ deriv (a * b) (deriv a (quarticFifteenFunc F)) (a * y)) ↔
      quarticFifteenP a b x = 0 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  by_cases ha : a = 0
  · subst ha
    have h0 : (fun y : F ↦ deriv (0 * b) (deriv 0 (quarticFifteenFunc F)) (0 * y)) = 0 := by
      ext y; simp
    rw [h0, linearKernel_zero_eq_univ]; simp only [Set.mem_univ, true_iff]
    exact quarticFifteenP_eq_zero_of_degenerate (Or.inl rfl) x
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : (fun y : F ↦ deriv (a * 0) (deriv a (quarticFifteenFunc F)) (a * y)) = 0 := by
      ext y; simp only [mul_zero, deriv_apply, add_zero, Pi.zero_apply]
      exact CharTwo.add_self_eq_zero _
    rw [h0, linearKernel_zero_eq_univ]; simp only [Set.mem_univ, true_iff]
    exact quarticFifteenP_eq_zero_of_degenerate (Or.inr (Or.inl rfl)) x
  by_cases hb1 : b = 1
  · subst hb1
    have h0 : (fun y : F ↦ deriv (a * 1) (deriv a (quarticFifteenFunc F)) (a * y)) = 0 := by
      ext y; rw [secondDeriv_quarticFifteenFunc_eq_zero_of_mul_eq_self (mul_one a)]; rfl
    rw [h0, linearKernel_zero_eq_univ]; simp only [Set.mem_univ, true_iff]
    exact quarticFifteenP_eq_zero_of_degenerate (Or.inr (Or.inr rfl)) x
  have hg_eval : ∀ z : F, deriv (a * b) (deriv a (quarticFifteenFunc F)) (a * z) =
      absTrace F (a ^ 15 * (z ^ 15 + (z + 1) ^ 15 + (z + b) ^ 15 + (z + b + 1) ^ 15)) := by
    intro z
    simp only [deriv_apply, quarticFifteenFunc_apply, ← absTrace_add]
    congr 1
    rw [show a * z + a = a * (z + 1) by ring, show a * z + a * b = a * (z + b) by ring,
      show a * (z + b) + a = a * (z + b + 1) by ring, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  have hpolar : ∀ y : F,
      polarMap (fun z ↦ deriv (a * b) (deriv a (quarticFifteenFunc F)) (a * z)) y x =
        absTrace F (quarticFifteenP a b x * y ^ 8) := by
    intro y
    rw [polarMap_apply, add_comm y x, hg_eval 0, hg_eval y, hg_eval x, hg_eval (x + y),
      ← absTrace_add, ← absTrace_add, ← absTrace_add]
    have hsum : a ^ 15 * (0 ^ 15 + (0 + 1) ^ 15 + (0 + b) ^ 15 + (0 + b + 1) ^ 15) +
        a ^ 15 * (y ^ 15 + (y + 1) ^ 15 + (y + b) ^ 15 + (y + b + 1) ^ 15) +
        a ^ 15 * (x ^ 15 + (x + 1) ^ 15 + (x + b) ^ 15 + (x + b + 1) ^ 15) +
        a ^ 15 * ((x + y) ^ 15 + (x + y + 1) ^ 15 + (x + y + b) ^ 15 + (x + y + b + 1) ^ 15) =
        (a ^ 15 * ((b ^ 2 + b) * x ^ 4 + (b ^ 4 + b) * x ^ 2 + (b ^ 4 + b ^ 2) * x)) * y ^ 8 +
          (a ^ 15 * ((b ^ 2 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 2 + (b ^ 8 + b ^ 2) * x)) * y ^ 4 +
          (a ^ 15 * ((b ^ 4 + b) * x ^ 8 + (b ^ 8 + b) * x ^ 4 + (b ^ 8 + b ^ 4) * x)) * y ^ 2 +
          (a ^ 15 * ((b ^ 4 + b ^ 2) * x ^ 8 + (b ^ 8 + b ^ 2) * x ^ 4 +
            (b ^ 8 + b ^ 4) * x ^ 2)) * y := by
      have hcomm : (0 ^ 15 + (0 + 1) ^ 15 + (0 + b) ^ 15 + (0 + b + 1) ^ 15) +
          (y ^ 15 + (y + 1) ^ 15 + (y + b) ^ 15 + (y + b + 1) ^ 15) +
          (x ^ 15 + (x + 1) ^ 15 + (x + b) ^ 15 + (x + b + 1) ^ 15) +
          ((x + y) ^ 15 + (x + y + 1) ^ 15 + (x + y + b) ^ 15 + (x + y + b + 1) ^ 15) =
          (0 ^ 15 + (0 + 1) ^ 15 + (0 + b) ^ 15 + (0 + b + 1) ^ 15) +
          (x ^ 15 + (x + 1) ^ 15 + (x + b) ^ 15 + (x + b + 1) ^ 15) +
          (y ^ 15 + (y + 1) ^ 15 + (y + b) ^ 15 + (y + b + 1) ^ 15) +
          ((x + y) ^ 15 + (x + y + 1) ^ 15 + (x + y + b) ^ 15 + (x + y + b + 1) ^ 15) := by abel
      rw [← mul_add, ← mul_add, ← mul_add, hcomm, fourth_diff_pow_fifteen b x y,
        mul_add, mul_add, mul_add]
      simp only [mul_assoc]
    rw [hsum, absTrace_add, absTrace_add, absTrace_add, ← absTrace_sq (_ * y ^ 4),
      ← absTrace_pow_two_pow 2 (_ * y ^ 2), ← absTrace_pow_two_pow 3 (_ * y),
      show ∀ c : F, (c * y ^ 4) ^ 2 = c ^ 2 * y ^ 8 by intro c; ring,
      show ∀ c : F, (c * y ^ 2) ^ (2 ^ 2) = c ^ 4 * y ^ 8 by intro c; ring,
      show ∀ c : F, (c * y) ^ (2 ^ 3) = c ^ 8 * y ^ 8 by intro c; ring,
      ← absTrace_add, ← absTrace_add, ← absTrace_add, ← add_mul, ← add_mul, ← add_mul,
      ← quarticFifteenP_eq_frobenius_comb hb0 hb1 a x]
  rw [mem_linearKernel_iff_polarMap_eq_zero]
  have hiff : (∀ y : F,
      polarMap (fun z ↦ deriv (a * b) (deriv a (quarticFifteenFunc F)) (a * z)) y x = 0) ↔
      ∀ y : F, absTrace F (quarticFifteenP a b x * y ^ 8) = 0 :=
    forall_congr' fun y ↦ by rw [hpolar y]
  rw [hiff]
  have hsurj8 : Function.Surjective (fun y : F ↦ y ^ 8) := by
    have h2 : Function.Surjective (fun y : F ↦ y ^ 2) :=
      (Finite.injective_iff_bijective.mp fun u v huv ↦ by
        have hsub : (u + v) ^ 2 = 0 := by
          rw [add_pow_char u v 2, huv, CharTwo.add_self_eq_zero]
        exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsub)).2
    intro z
    obtain ⟨z1, rfl⟩ := h2 z; obtain ⟨z2, rfl⟩ := h2 z1; obtain ⟨z3, rfl⟩ := h2 z2
    exact ⟨z3, by ring⟩
  exact ⟨fun hall ↦ eq_zero_of_forall_absTrace_mul_eq_zero fun z ↦
    let ⟨y, hy⟩ := hsurj8 z; hy ▸ hall y, fun hP0 y ↦ by rw [hP0, zero_mul, absTrace_zero]⟩

/-- Sharp repaired `Lemma \ref{lem:PQR}` (`main.tex:1071`): for `a ≠ 0`, `a * x` lies in the
linear kernel of `D_{ab} D_a f` iff `quarticFifteenP a b x = 0`. -/
theorem mul_mem_linearKernel_secondDeriv_iff {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {a : F} (ha : a ≠ 0) (b x : F) :
    a * x ∈ linearKernel F (deriv (a * b) (deriv a (quarticFifteenFunc F))) ↔
      quarticFifteenP a b x = 0 := by
  rw [← linearKernel_comp_mul_left _ ha]
  exact mem_linearKernel_secondDeriv_comp_mul_iff a b x

/-- Characterization of non-trivial roots of $R(x, a, b) = 0$ (`main.tex:1169-1173`). -/
theorem quarticFifteenR_eq_zero_iff_cube {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {a b x : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxb : x ≠ b) (hxb1 : x ≠ b + 1) :
    quarticFifteenR a b x = 0 ↔
      ((x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)) ^ 3 = (a ^ 15 * (b ^ 2 + b))⁻¹ := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  set t := b ^ 2 + b
  set u := (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * t
  have ht : t ≠ 0 := sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1
  have hu : u ≠ 0 := by
    have hfac : u = x * (x + 1) * (x + b) * (x + b + 1) := by
      have hxb_sq : (x + b) * (x + b + 1) = (x ^ 2 + x) + (b ^ 2 + b) := by
        rw [show (x + b) * (x + b + 1) = (x + b) ^ 2 + (x + b) by ring, add_pow_char x b 2]; ring
      calc
        u = (x ^ 2 + x) * ((x ^ 2 + x) + (b ^ 2 + b)) := by dsimp only [u, t]; ring
        _ = (x * (x + 1)) * ((x + b) * (x + b + 1)) := by rw [hxb_sq]; ring
        _ = x * (x + 1) * (x + b) * (x + b + 1) := by ring
    rw [hfac]
    have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
    have hxb' : x + b ≠ 0 := fun h ↦ hxb (CharTwo.add_eq_zero.mp h)
    have hxb1' : x + b + 1 ≠ 0 :=
      fun h ↦ hxb1 (CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx0 hx1') hxb') hxb1'
  have hR_fac : quarticFifteenR a b x = a ^ 15 * t ^ 5 * u * (a ^ 15 * t * u ^ 3 + 1) := by
    rw [quarticFifteenR_apply]; dsimp only [u, t]; ring
  have hpre : a ^ 15 * t ^ 5 * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 15 ha) (pow_ne_zero 5 ht)) hu
  have hat : a ^ 15 * t ≠ 0 := mul_ne_zero (pow_ne_zero 15 ha) ht
  rw [hR_fac, mul_eq_zero, or_iff_right hpre, CharTwo.add_eq_zero]
  exact ⟨fun h ↦ mul_left_cancel₀ hat (by rw [mul_inv_cancel₀ hat, h]),
    fun h ↦ by rw [h, mul_inv_cancel₀ hat]⟩

end DefinitionsAndPQR

section RootCountsAndLinearized

private lemma two_pow_le_iff_le {k m : ℕ} : 2 ^ k ≤ 2 ^ m ↔ k ≤ m :=
  Nat.pow_le_pow_iff_right (by decide : 1 < 2)

private lemma card_filter_eval_eq_zero_le_natDegree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {P : F[X]} (hP : P ≠ 0) :
    #(Finset.univ.filter fun x : F ↦ P.eval x = 0) ≤ P.natDegree := by
  have hsub : (Finset.univ.filter fun x : F ↦ P.eval x = 0) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le P.roots).trans P.card_roots')

private lemma card_filter_eq_zero_le_of_poly {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (f : F → F) (P : F[X]) (heval : ∀ x, P.eval x = f x) {d : ℕ}
    (hdeg : P.natDegree = d) (hd : 0 < d) :
    #(Finset.univ.filter fun x : F ↦ f x = 0) ≤ d := by
  have hne : P ≠ 0 := fun h ↦ by rw [h] at hdeg; simp at hdeg; omega
  have heq : (Finset.univ.filter fun x : F ↦ f x = 0) =
      Finset.univ.filter fun x : F ↦ P.eval x = 0 := by ext x; simp [heval]
  rw [heq, ← hdeg]
  exact card_filter_eval_eq_zero_le_natDegree hne

private lemma card_filter_eq_two_pow_of_poly {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (f : F → F) (P : F[X])
    (heval : ∀ x, P.eval x = f x) (hP : P.IsQLinearized 2) :
    ∃ k, #(Finset.univ.filter fun x : F ↦ f x = 0) = 2 ^ k :=
  let ⟨k, _, hk⟩ := card_roots_isTwoLinearized hP
  ⟨k, by rwa [show (Finset.univ.filter fun x : F ↦ f x = 0) =
    Finset.univ.filter fun x : F ↦ P.eval x = 0 by ext x; simp [heval]]⟩

private lemma isQLinearized_two_sq {F : Type*} [Field F] [CharP F 2] {P : F[X]}
    (hP : P.IsQLinearized 2) : (P ^ 2).IsQLinearized 2 := by
  have hsq_sum : ∀ s : Finset ℕ, (∑ m ∈ s, monomial m (P.coeff m)) ^ 2 =
      ∑ m ∈ s, (monomial m (P.coeff m)) ^ 2 := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char _ _ 2, ih, Finset.sum_insert ha]
  have hP_eq : P ^ 2 = ∑ m ∈ P.support, monomial (2 * m) (P.coeff m ^ 2) := by
    conv_lhs => rw [P.as_sum_support]
    rw [hsq_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [sq, monomial_mul_monomial, two_mul, sq]
  rw [hP_eq]
  intro k hk
  rw [finsetSum_coeff] at hk
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [coeff_monomial, Finsupp.single_apply] at hm0
  split_ifs at hm0 with hmk
  · obtain ⟨i, rfl⟩ := hP m (mem_support_iff.mp hm)
    exact ⟨i + 1, by simp [pow_succ', hmk]⟩
  · exact absurd rfl hm0

private noncomputable def polyU {F : Type*} [CommRing F] (b : F) : F[X] :=
  X ^ 4 + C (b ^ 2 + b + 1) * X ^ 2 + C (b ^ 2 + b) * X

private lemma polyU_eval {F : Type*} [CommRing F] [CharP F 2] (b x : F) :
    (polyU b).eval x = (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b) := by
  simp only [polyU, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  rw [add_pow_char (x ^ 2) x 2]; ring

private lemma polyU_isTwoLinearized {F : Type*} [CommRing F] (b : F) :
    (polyU b).IsQLinearized 2 := by
  dsimp only [polyU]
  rw [show (X ^ 4 : F[X]) = X ^ 2 ^ 2 by norm_num, show (X ^ 2 : F[X]) = X ^ 2 ^ 1 by norm_num]
  exact ((IsQLinearized.X_pow 2 2).add (IsQLinearized.C_mul_X_pow 2 1 _)).add
    (IsQLinearized.C_mul_X 2 _)

private lemma polyU_coeff_four {F : Type*} [CommRing F] (b : F) : (polyU b).coeff 4 = 1 := by
  simp only [polyU, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X]; norm_num

private lemma polyU_natDegree {F : Type*} [Field F] (b : F) : (polyU b).natDegree = 4 := by
  apply le_antisymm
  · dsimp only [polyU]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact le_natDegree_of_ne_zero (by rw [polyU_coeff_four]; exact one_ne_zero)

private noncomputable def polyR {F : Type*} [CommRing F] (a b : F) : F[X] :=
  C (a ^ 30 * (b ^ 2 + b) ^ 6) * (polyU b ^ 4) + C (a ^ 15 * (b ^ 2 + b) ^ 5) * polyU b

private lemma polyR_eval {F : Type*} [CommRing F] [CharP F 2] (a b x : F) :
    (polyR a b).eval x = quarticFifteenR a b x := by
  simp only [polyR, eval_add, eval_mul, eval_C, eval_pow, polyU_eval, quarticFifteenR_apply]

private lemma polyR_isTwoLinearized {F : Type*} [Field F] [CharP F 2] (a b : F) :
    (polyR a b).IsQLinearized 2 := by
  have hu2 := isQLinearized_two_sq (polyU_isTwoLinearized b)
  have hu4 : (polyU b ^ 4).IsQLinearized 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact isQLinearized_two_sq hu2
  exact (hu4.C_mul _).add ((polyU_isTwoLinearized b).C_mul _)

private lemma polyR_natDegree {F : Type*} [Field F] [Algebra (ZMod 2) F] {a b : F} (ha : a ≠ 0)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) : (polyR a b).natDegree = 16 := by
  have hc : a ^ 30 * (b ^ 2 + b) ^ 6 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 30 ha) (pow_ne_zero 6 (sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1))
  have h1 : (C (a ^ 30 * (b ^ 2 + b) ^ 6) * (polyU b ^ 4)).natDegree = 16 := by
    rw [natDegree_C_mul hc, natDegree_pow, polyU_natDegree]
  have h2 : (C (a ^ 15 * (b ^ 2 + b) ^ 5) * polyU b).natDegree < 16 :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [polyU_natDegree]; omega)
  rw [polyR, natDegree_add_eq_left_of_natDegree_lt (h1 ▸ h2), h1]

private noncomputable def polyQ {F : Type*} [Field F] (a b : F) : F[X] :=
  C (((b ^ 2 + b) ^ 4)⁻¹) * (polyR a b ^ 2 + polyR a b)

private lemma polyQ_eval {F : Type*} [Field F] [CharP F 2] (a b x : F) :
    (polyQ a b).eval x = quarticFifteenQ a b x := by
  simp only [polyQ, eval_mul, eval_C, eval_add, eval_pow, polyR_eval, quarticFifteenQ_apply]; ring

private lemma polyQ_isTwoLinearized {F : Type*} [Field F] [CharP F 2] (a b : F) :
    (polyQ a b).IsQLinearized 2 :=
  ((isQLinearized_two_sq (polyR_isTwoLinearized a b)).add (polyR_isTwoLinearized a b)).C_mul _

private lemma polyQ_natDegree {F : Type*} [Field F] [Algebra (ZMod 2) F] {a b : F} (ha : a ≠ 0)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) : (polyQ a b).natDegree = 32 := by
  have hc : ((b ^ 2 + b) ^ 4)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 4 (sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1))
  have hR1 := polyR_natDegree ha hb0 hb1
  have hR2 : (polyR a b ^ 2).natDegree = 32 := by rw [natDegree_pow, hR1]
  rw [polyQ, natDegree_C_mul hc, natDegree_add_eq_left_of_natDegree_lt (by rw [hR1, hR2]; decide),
    hR2]

private noncomputable def polyP {F : Type*} [Field F] (a b : F) : F[X] :=
  polyQ a b ^ 2 + polyQ a b

private lemma polyP_eval {F : Type*} [Field F] [CharP F 2] (a b x : F) :
    (polyP a b).eval x = quarticFifteenP a b x := by
  simp only [polyP, eval_add, eval_pow, polyQ_eval, quarticFifteenP_apply]; ring

private lemma polyP_natDegree {F : Type*} [Field F] [Algebra (ZMod 2) F] {a b : F} (ha : a ≠ 0)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) : (polyP a b).natDegree = 64 := by
  have hQ1 := polyQ_natDegree ha hb0 hb1
  have hQ2 : (polyQ a b ^ 2).natDegree = 64 := by rw [natDegree_pow, hQ1]
  rw [polyP, natDegree_add_eq_left_of_natDegree_lt (by rw [hQ1, hQ2]; decide), hQ2]

/-- Number of roots $N_R(a, b)$ of $R(x, a, b) = 0$ in `F`. -/
noncomputable def numRootsR {F : Type*} [CommRing F] [Fintype F] (a b : F) : ℕ := by
  classical exact #(Finset.univ.filter fun x : F ↦ quarticFifteenR a b x = 0)

lemma numRootsR_def {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] (a b : F) :
    numRootsR a b = #(Finset.univ.filter fun x : F ↦ quarticFifteenR a b x = 0) := by
  unfold numRootsR; congr 1; ext x; simp

/-- Number of roots $N_{R+1}(a, b)$ of $R(x, a, b) + 1 = 0$ in `F`. -/
noncomputable def numRootsRAddOne {F : Type*} [CommRing F] [Fintype F] (a b : F) : ℕ := by
  classical exact #(Finset.univ.filter fun x : F ↦ quarticFifteenR a b x + 1 = 0)

lemma numRootsRAddOne_def {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] (a b : F) :
    numRootsRAddOne a b = #(Finset.univ.filter fun x : F ↦ quarticFifteenR a b x + 1 = 0) := by
  unfold numRootsRAddOne; congr 1; ext x; simp

/-- Number of roots $N_Q(a, b)$ of $Q(x, a, b) = 0$ in `F`. -/
noncomputable def numRootsQ {F : Type*} [Field F] [Fintype F] (a b : F) : ℕ := by
  classical exact #(Finset.univ.filter fun x : F ↦ quarticFifteenQ a b x = 0)

lemma numRootsQ_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F) :
    numRootsQ a b = #(Finset.univ.filter fun x : F ↦ quarticFifteenQ a b x = 0) := by
  unfold numRootsQ; congr 1; ext x; simp

/-- Number of roots $N_{Q+1}(a, b)$ of $Q(x, a, b) + 1 = 0$ in `F`. -/
noncomputable def numRootsQAddOne {F : Type*} [Field F] [Fintype F] (a b : F) : ℕ := by
  classical exact #(Finset.univ.filter fun x : F ↦ quarticFifteenQ a b x + 1 = 0)

lemma numRootsQAddOne_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F) :
    numRootsQAddOne a b = #(Finset.univ.filter fun x : F ↦ quarticFifteenQ a b x + 1 = 0) := by
  unfold numRootsQAddOne; congr 1; ext x; simp

/-- Number of roots $N_P(a, b)$ of $P(x, a, b) = 0$ in `F`. -/
noncomputable def numRootsP {F : Type*} [Field F] [Fintype F] (a b : F) : ℕ := by
  classical exact #(Finset.univ.filter fun x : F ↦ quarticFifteenP a b x = 0)

lemma numRootsP_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F) :
    numRootsP a b = #(Finset.univ.filter fun x : F ↦ quarticFifteenP a b x = 0) := by
  unfold numRootsP; congr 1; ext x; simp

/-- `Lemma \ref{lem:N_PQR_range}`: $N_P(a, b) = N_Q(a, b) + N_{Q+1}(a, b)$. -/
theorem numRootsP_eq_add {F : Type*} [Field F] [Fintype F] (a b : F) :
    numRootsP a b = numRootsQ a b + numRootsQAddOne a b := by
  classical
  rw [numRootsP_def, numRootsQ_def, numRootsQAddOne_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      quarticFifteenP_apply, mul_eq_zero]
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2; rw [h1, zero_add] at h2; exact one_ne_zero h2

/-- `Lemma \ref{lem:N_PQR_range}`: $N_Q(a, b) = N_R(a, b) + N_{R+1}(a, b)$ for $b \notin \{0, 1\}$.
-/
theorem numRootsQ_eq_add {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] (a : F) {b : F}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    numRootsQ a b = numRootsR a b + numRootsRAddOne a b := by
  classical
  have ht4 : ((b ^ 2 + b) ^ 4)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 4 (sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1))
  rw [numRootsQ_def, numRootsR_def, numRootsRAddOne_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      quarticFifteenQ_apply, mul_eq_zero, ht4, false_or]
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2; rw [h1, zero_add] at h2; exact one_ne_zero h2

/-- When $b \notin \{0, 1\}$, $0, 1, b, b + 1$ are four distinct roots of $R(x, a, b) = 0$. -/
theorem four_le_numRootsR {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] (a : F) {b : F}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    4 ≤ numRootsR a b := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have h0b1 : (0 : F) ≠ b + 1 := fun h ↦ hb1 (CharTwo.add_eq_zero.mp h.symm)
  have h1b1 : (1 : F) ≠ b + 1 :=
    fun h ↦ hb0 (add_right_cancel (by simpa using h : 0 + 1 = b + 1)).symm
  have hbb1 : b ≠ b + 1 := fun h ↦ one_ne_zero (add_left_cancel (by simp at h : b + 0 = b + 1)).symm
  let S : Finset F := {0, 1, b, b + 1}
  have hScard : #S = 4 := by
    change #(insert 0 (insert 1 (insert b {b + 1}))) = 4
    rw [Finset.card_insert_of_notMem (by simp [hb0.symm, h0b1]),
      Finset.card_insert_of_notMem (by simp [hb1.symm, h1b1]),
      Finset.card_insert_of_notMem (by simp [hbb1]), Finset.card_singleton]
  have hsub : S ⊆ Finset.univ.filter fun x : F ↦ quarticFifteenR a b x = 0 := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    have hu : (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b) = 0 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · rw [one_pow, CharTwo.add_self_eq_zero 1]; ring
      · rw [← sq, CharTwo.add_self_eq_zero]
      · have heq : (b + 1) ^ 2 + (b + 1) = b ^ 2 + b := by
          rw [add_pow_char b 1 2, one_pow, add_assoc, add_left_comm 1 b 1,
            CharTwo.add_self_eq_zero, add_zero]
        rw [heq, ← sq, CharTwo.add_self_eq_zero]
    rw [quarticFifteenR_apply, hu]; simp
  rw [numRootsR_def, ← hScard]
  exact Finset.card_le_card hsub

/-- For $a \neq 0$, $N_P(a, b) = 2^{\dim \mathcal{E}_{D_{ab} D_a f}}$. -/
theorem numRootsP_eq_two_pow_finrank {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {a : F} (ha : a ≠ 0) (b : F)
    (hq : IsQuadraticFunction F (deriv (a * b) (deriv a (quarticFifteenFunc F)))) :
    numRootsP a b = 2 ^ Module.finrank (ZMod 2) (linearKernelSubmodule hq) := by
  classical
  rw [numRootsP_def, ← card_linearKernelSubmodule hq, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  refine Finset.card_bij (fun x _ ↦ a * x) ?_ (fun _ _ _ _ h ↦ mul_left_cancel₀ ha h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (mem_linearKernelSubmodule_iff hq).mpr
      ((mul_mem_linearKernel_secondDeriv_iff ha b x).mpr hx.2)⟩
  · intro y hy
    refine ⟨a⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]⟩
    rw [← mul_mem_linearKernel_secondDeriv_iff ha b (a⁻¹ * y),
      ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    exact (mem_linearKernelSubmodule_iff hq).mp (Finset.mem_filter.mp hy).2

/-- `Lemma \ref{lem:N_PQR_range}`: $N_{R+1}(a, b) \le 16$. -/
theorem numRootsRAddOne_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    numRootsRAddOne a b ≤ 16 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hdeg := polyR_natDegree ha hb0 hb1
  rw [numRootsRAddOne_def]
  exact card_filter_eq_zero_le_of_poly _ (polyR a b + 1) (fun x ↦ by simp [polyR_eval])
    (by rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hdeg]), hdeg]) (by decide)

/-- `Lemma \ref{lem:N_PQR_range}`: $N_{Q+1}(a, b) \le 32$. -/
theorem numRootsQAddOne_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    numRootsQAddOne a b ≤ 32 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hdeg := polyQ_natDegree ha hb0 hb1
  rw [numRootsQAddOne_def]
  exact card_filter_eq_zero_le_of_poly _ (polyQ a b + 1) (fun x ↦ by simp [polyQ_eval])
    (by rw [natDegree_add_eq_left_of_natDegree_lt (by simp [hdeg]), hdeg]) (by decide)

/-- `Lemma \ref{lem:N_PQR_range}`: $N_R(a, b) \in \{4, 8, 16\}$. -/
theorem numRootsR_mem_range {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    numRootsR a b ∈ ({4, 8, 16} : Set ℕ) := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hge := four_le_numRootsR a hb0 hb1
  have hle : numRootsR a b ≤ 16 := by
    rw [numRootsR_def]
    exact card_filter_eq_zero_le_of_poly _ (polyR a b) (polyR_eval a b)
      (polyR_natDegree ha hb0 hb1) (by decide)
  obtain ⟨k, hk⟩ := card_filter_eq_two_pow_of_poly _ (polyR a b) (polyR_eval a b)
    (polyR_isTwoLinearized a b)
  rw [numRootsR_def, hk] at hge hle ⊢
  have hk_ge : 2 ≤ k := two_pow_le_iff_le.mp hge
  have hk_le : k ≤ 4 := two_pow_le_iff_le.mp hle
  interval_cases k <;> simp

/-- `Lemma \ref{lem:N_PQR_range}`: $N_Q(a, b) \in \{2, 4, 8, 16, 32\}$. -/
theorem numRootsQ_mem_range {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    numRootsQ a b ∈ ({2, 4, 8, 16, 32} : Set ℕ) := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  have hge : 4 ≤ numRootsQ a b := by
    rw [numRootsQ_eq_add a hb0 hb1]; exact le_add_right (four_le_numRootsR a hb0 hb1)
  have hle : numRootsQ a b ≤ 32 := by
    rw [numRootsQ_def]
    exact card_filter_eq_zero_le_of_poly _ (polyQ a b) (polyQ_eval a b)
      (polyQ_natDegree ha hb0 hb1) (by decide)
  obtain ⟨k, hk⟩ := card_filter_eq_two_pow_of_poly _ (polyQ a b) (polyQ_eval a b)
    (polyQ_isTwoLinearized a b)
  rw [numRootsQ_def, hk] at hge hle ⊢
  have hk_ge : 2 ≤ k := two_pow_le_iff_le.mp hge
  have hk_le : k ≤ 5 := two_pow_le_iff_le.mp hle
  interval_cases k <;> simp

/-- For $b \notin \{0, 1\}$, $4 \le N_P(a, b)$. -/
theorem four_le_numRootsP {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] (a : F) {b : F}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    4 ≤ numRootsP a b := by
  rw [numRootsP_eq_add, numRootsQ_eq_add a hb0 hb1]
  have := four_le_numRootsR a hb0 hb1; omega

private lemma numRootsP_two_pow_bound {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ∃ k, 2 ≤ k ∧ k ≤ 6 ∧ k % 2 = Module.finrank (ZMod 2) F % 2 ∧ numRootsP a b = 2 ^ k := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  let hq := isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b
  have hnum := numRootsP_eq_two_pow_finrank ha b hq
  have hge := four_le_numRootsP a hb0 hb1
  have hle : numRootsP a b ≤ 64 := by
    rw [numRootsP_def]
    exact card_filter_eq_zero_le_of_poly _ (polyP a b) (polyP_eval a b)
      (polyP_natDegree ha hb0 hb1) (by decide)
  have hpar := finrank_linearKernelSubmodule_mod_two hq
  generalize Module.finrank (ZMod 2) (linearKernelSubmodule hq) = k at hnum hpar
  rw [hnum] at hge hle
  exact ⟨k, two_pow_le_iff_le.mp hge, two_pow_le_iff_le.mp hle, hpar, hnum⟩

/-- `Lemma \ref{lem:N_PQR_range}` (even $n$): $N_P(a, b) \in \{4, 16, 64\}$. -/
theorem numRootsP_mem_range_even {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) {a b : F} (ha : a ≠ 0)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    numRootsP a b ∈ ({4, 16, 64} : Set ℕ) := by
  obtain ⟨k, hge, hle, hpar, hnum⟩ := numRootsP_two_pow_bound ha hb0 hb1
  have hev := Nat.even_iff.mp heven
  rw [hnum]
  interval_cases k <;> simp_all

/-- `Lemma \ref{lem:N_PQR_range}` (odd $n$): $N_P(a, b) \in \{2, 8, 32\}$. -/
theorem numRootsP_mem_range_odd {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) {a b : F} (ha : a ≠ 0)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    numRootsP a b ∈ ({2, 8, 32} : Set ℕ) := by
  obtain ⟨k, hge, hle, hpar, hnum⟩ := numRootsP_two_pow_bound ha hb0 hb1
  have hod := Nat.odd_iff.mp hodd
  rw [hnum]
  interval_cases k <;> simp_all

end RootCountsAndLinearized

section EvenAndOddBounds

private lemma card_fiber_eq_of_const {α β : Type*} [DecidableEq β] (S : Finset α)
    (T : Finset β) (g : α → β) (hmap : ∀ x ∈ S, g x ∈ T) {B : ℕ}
    (hfib : ∀ y ∈ T, #(S.filter fun x ↦ g x = y) = B) :
    #S = #T * B := by
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul]

private lemma card_fiber_le_of_bound {α β : Type*} [DecidableEq β] (S : Finset α)
    (T : Finset β) (g : α → β) (hmap : ∀ x ∈ S, g x ∈ T) {B : ℕ}
    (hfib : ∀ y ∈ T, #(S.filter fun x ↦ g x = y) ≤ B) :
    #S ≤ #T * B := by
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  exact (Finset.sum_le_sum hfib).trans (by rw [Finset.sum_const, smul_eq_mul])

/-- `Lemma \ref{dim_4_even}`: for even $n$, $a \ne 0$, and $b \notin \{0, 1\}$, if $N_R(a, b) = 4$
then $N_P(a, b) \le 16$. -/
theorem numRootsP_le_sixteen_of_numRootsR_eq_four {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) {a b : F}
    (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hR : numRootsR a b = 4) :
    numRootsP a b ≤ 16 := by
  have hQ_le : numRootsQ a b ≤ 20 := by
    rw [numRootsQ_eq_add a hb0 hb1, hR]; have := numRootsRAddOne_le ha hb0 hb1; omega
  have hQ_mem := numRootsQ_mem_range ha hb0 hb1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ_mem
  have hP_le : numRootsP a b ≤ 48 := by
    rw [numRootsP_eq_add]; have := numRootsQAddOne_le ha hb0 hb1; omega
  have hP_mem := numRootsP_mem_range_even heven ha hb0 hb1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP_mem
  omega

/-- `Theorem \ref{th:N_R_even}`: for even $n$ and any $a \in \mathbb{F}_{2^n}^*$, at least
$\frac{1}{3}(2^{n+1} - 2^{n/2+1} - 4)$ elements $b \in \mathbb{F}_{2^n} \setminus \{0, 1\}$ satisfy
$N_R(a, b) = 4$. -/
theorem card_numRootsR_eq_four_even_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F)) {a : F} (ha : a ≠ 0) :
    (#(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ numRootsR a b = 4) : ℝ) ≥
      ((2 : ℝ) ^ (Module.finrank (ZMod 2) F + 1) -
        (2 : ℝ) ^ ((Module.finrank (ZMod 2) F : ℝ) / 2 + 1) - 4) / 3 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  set n := Module.finrank (ZMod 2) F
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hcardF : Fintype.card F = 2 ^ n := BooleanFunction.card_eq_two_pow_finrank F
  set S₁ : Finset F := Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ numRootsR a b = 4
  set S₂ : Finset F := Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ ∃ z : F, z ^ 3 = b ^ 2 + b
  set T' : Finset F := Finset.univ.filter fun c : F ↦ c ≠ 0 ∧ absTrace F c = 0 ∧ ∃ z : F, z ^ 3 = c
  set X : Finset F := Finset.univ.filter fun z : F ↦ z ≠ 0 ∧ absTrace F (z ^ 3) = 0
  have hS₁_S₂ : 2 ^ n ≤ #S₁ + #S₂ + 2 := by
    have hsub : Finset.univ \ ({0, 1} : Finset F) ⊆ S₁ ∪ S₂ := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      obtain ⟨hb0, hb1⟩ := hb.2
      rw [Finset.mem_union]
      by_cases hR : numRootsR a b = 4
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1, hR⟩)
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1, ?_⟩
        have hgt : 4 < numRootsR a b := lt_of_le_of_ne (four_le_numRootsR a hb0 hb1) (Ne.symm hR)
        let E : Finset F := {0, 1, b, b + 1}
        have hE_le : #E ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
        have hex : ∃ x ∈ Finset.univ.filter (fun x : F ↦ quarticFifteenR a b x = 0), x ∉ E := by
          by_contra! hall
          have hle := (Finset.card_le_card hall).trans hE_le
          rw [← numRootsR_def] at hle; omega
        obtain ⟨x, hxR, hxE⟩ := hex
        simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hxE
        obtain ⟨hx0, hx1, hxb, hxb1⟩ := hxE
        have hy := (quarticFifteenR_eq_zero_iff_cube ha hb0 hb1 hx0 hx1 hxb hxb1).mp
          (Finset.mem_filter.mp hxR).2
        set y := (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)
        have ht : b ^ 2 + b ≠ 0 := sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1
        have hy0 : y ≠ 0 := fun hyz ↦ by
          rw [hyz, zero_pow (by decide : 3 ≠ 0)] at hy
          exact inv_ne_zero (mul_ne_zero (pow_ne_zero 15 ha) ht) hy.symm
        refine ⟨(a ^ 5 * y)⁻¹, ?_⟩
        rw [inv_pow, show (a ^ 5 * y) ^ 3 = a ^ 15 * y ^ 3 by ring, hy,
          mul_inv, inv_inv, inv_mul_cancel_left₀ (pow_ne_zero 15 ha)]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardF,
      Finset.card_pair zero_ne_one] at hle
    have h2n : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn)
    omega
  have hS₂_eq : #S₂ = 2 * #T' := by
    rw [mul_comm]
    refine card_fiber_eq_of_const S₂ T' (fun b ↦ b ^ 2 + b) (fun b hb ↦ ?_) (fun c hc ↦ ?_)
    · obtain ⟨_, hb0, hb1, z, hz⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1, ?_, z, hz⟩
      rw [absTrace_add, absTrace_sq, CharTwo.add_self_eq_zero]
    · obtain ⟨_, hc0, htrc, z, hz⟩ := Finset.mem_filter.mp hc
      have hfeq : S₂.filter (fun b : F ↦ b ^ 2 + b = c) =
          Finset.univ.filter (fun b : F ↦ b ^ 2 + b = c) := by
        ext b; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.2, fun hbc ↦ ?_⟩
        have hb0 : b ≠ 0 := by rintro rfl; simp [hc0.symm] at hbc
        have hb1 : b ≠ 1 := by
          rintro rfl; rw [one_pow, CharTwo.add_self_eq_zero 1] at hbc; exact hc0 hbc.symm
        exact ⟨⟨hb0, hb1, z, hz.trans hbc.symm⟩, hbc⟩
      rw [hfeq, card_roots_sq_add_self c, ite_eq_left_iff.mpr fun h ↦ absurd htrc h]
  have hX_eq : #X = 3 * #T' := by
    obtain ⟨ω, hω⟩ : ∃ ω : F, ω ^ 2 + ω + 1 = 0 := by
      set F4 := IntermediateField.frobeniusPow (ZMod 2) F 2
      have hdvd : 2 ∣ Module.finrank (ZMod 2) F := even_iff_two_dvd.mp heven
      have hc4 : Nat.card F4 = 4 := by
        have hc := IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod 2) (L := F) hdvd
        rwa [Nat.card_zmod] at hc
      let _ : Fintype F4 := Fintype.ofFinite F4
      obtain ⟨ω₀, hω₀⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hc4
      exact ⟨ω₀.1, by exact_mod_cast hω₀⟩
    have hω0 : ω ≠ 0 := by rintro rfl; norm_num at hω
    have hω1 : ω ≠ 1 := by
      rintro rfl
      have h1 : (1 : F) + 1 + 1 = 0 := by simpa using hω
      rw [CharTwo.add_self_eq_zero, zero_add] at h1; exact one_ne_zero h1
    have hω2 : ω ^ 2 = ω + 1 := CharTwo.add_eq_zero.mp (by linear_combination hω)
    have hω3 : ω ^ 3 = 1 := by
      calc
        ω ^ 3 = ω * ω ^ 2 := by ring
        _ = ω * (ω + 1) := by rw [hω2]
        _ = (ω ^ 2 + ω + 1) + 1 := by
          have hc := CharTwo.add_self_eq_zero (1 : F); linear_combination -hc
        _ = 1 := by rw [hω, zero_add]
    rw [mul_comm]
    refine card_fiber_eq_of_const X T' (fun z ↦ z ^ 3)
      (fun z hz ↦ let ⟨_, hz0, htrz⟩ := Finset.mem_filter.mp hz
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 3 hz0, htrz, z, rfl⟩)
      (fun c hc ↦ ?_)
    obtain ⟨_, hc0, htrc, z₀, hz₀⟩ := Finset.mem_filter.mp hc
    have hz₀0 : z₀ ≠ 0 := by rintro rfl; simp [hc0.symm] at hz₀
    have hle : #(X.filter fun z : F ↦ z ^ 3 = c) ≤ 3 := by
      have hsub : X.filter (fun z : F ↦ z ^ 3 = c) ⊆
          Finset.univ.filter (fun z : F ↦ (Polynomial.X ^ 3 - C c : F[X]).eval z = 0) := by
        intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨Finset.mem_univ z, by simp [hz.2]⟩
      have hmon : (Polynomial.X ^ 3 - C c : F[X]).Monic := monic_X_pow_sub_C c (by decide)
      exact (Finset.card_le_card hsub).trans
        ((card_filter_eval_eq_zero_le_natDegree hmon.ne_zero).trans (natDegree_X_pow_sub_C c).le)
    have hge : 3 ≤ #(X.filter fun z : F ↦ z ^ 3 = c) := by
      let U : Finset F := {z₀, ω * z₀, ω ^ 2 * z₀}
      have h12 : z₀ ≠ ω * z₀ := fun h ↦ hω1 (mul_right_cancel₀ hz₀0 (by simpa using h.symm))
      have h13 : z₀ ≠ ω ^ 2 * z₀ := fun h ↦ by
        have h2 : ω ^ 2 = 1 := mul_right_cancel₀ hz₀0 (by simpa using h.symm)
        rw [hω2] at h2; exact hω0 (add_right_cancel (by simpa using h2 : ω + 1 = 0 + 1))
      have h23 : ω * z₀ ≠ ω ^ 2 * z₀ := fun h ↦
        hω1 (mul_right_cancel₀ hz₀0 (mul_left_cancel₀ hω0 (by
          calc ω * (ω * z₀) = ω ^ 2 * z₀ := by ring
            _ = ω * z₀ := h.symm
            _ = ω * (1 * z₀) := by rw [one_mul])))
      have hUcard : #U = 3 := by
        change #(insert z₀ (insert (ω * z₀) {ω ^ 2 * z₀})) = 3
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hUsub : U ⊆ X.filter (fun z : F ↦ z ^ 3 = c) := by
        intro z hz
        have hz_cube : z ^ 3 = c := by
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hz₀
          · rw [mul_pow, hω3, one_mul, hz₀]
          · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow,
              one_mul, hz₀]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, ?_⟩, hz_cube⟩
        · rintro rfl; simp [hc0.symm] at hz_cube
        · rwa [hz_cube]
      exact (Finset.card_le_card hUsub).trans' hUcard.ge
    omega
  have hX_wt : 1 + #X + hammingWeight (fun z : F ↦ absTrace F (z ^ 3)) = 2 ^ n := by
    rw [hammingWeight_apply]
    set W : Finset F := Finset.univ.filter fun z : F ↦ absTrace F (z ^ 3) ≠ 0
    have hdisj2 : Disjoint (insert 0 X) W := by
      rw [Finset.disjoint_insert_left]
      exact ⟨by simp [W], Finset.disjoint_filter.mpr fun z _ hzX hzW ↦ hzW hzX.2⟩
    have hunion : insert 0 X ∪ W = Finset.univ := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, W, X]
      by_cases hz0 : z = 0
      · exact Or.inl (Or.inl hz0)
      · by_cases htr : absTrace F (z ^ 3) = 0
        · exact Or.inl (Or.inr ⟨hz0, htr⟩)
        · exact Or.inr htr
    have hcard_u : #(insert 0 X ∪ W) = 2 ^ n := by rw [hunion, Finset.card_univ, hcardF]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_insert_of_notMem (by
      rw [Finset.mem_filter]; exact fun h ↦ h.2.1 rfl)] at hcard_u
    omega
  have hwt := hammingWeight_absTrace_pow_ge (F := F) (d := 3) (by decide) ⟨1, rfl⟩
  change (hammingWeight (fun z : F ↦ absTrace F (z ^ 3)) : ℝ) ≥
    (2 : ℝ) ^ (n - 1) - ((3 - 1 : ℕ) : ℝ) / 2 * (2 : ℝ) ^ ((n : ℝ) / 2) at hwt
  have hS₁_real : (2 : ℝ) ^ n ≤ (#S₁ : ℝ) + 2 * (#T' : ℝ) + 2 := by
    exact_mod_cast (by omega : 2 ^ n ≤ #S₁ + 2 * #T' + 2)
  have hT'_real : 1 + 3 * (#T' : ℝ) + (hammingWeight (fun z : F ↦ absTrace F (z ^ 3)) : ℝ) =
      (2 : ℝ) ^ n := by
    exact_mod_cast (by omega : 1 + 3 * #T' + hammingWeight (fun z : F ↦ absTrace F (z ^ 3)) = 2 ^ n)
  have h2n_succ : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + 2 * (2 : ℝ) ^ (n - 1) := by
    rw [pow_succ', show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn]]; ring
  have h2nhalf : (2 : ℝ) ^ ((n : ℝ) / 2 + 1) = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  rw [h2n_succ, h2nhalf]; linarith

/-- `Theorem \ref{dim4_even}` (`main.tex:1203-1219`): for even $n \ge 4$ and
$a \in \mathbb{F}_{2^n}^*$, the dimension distribution of $\mathcal{E}_{D_{ab} D_a f}$ satisfies:
- the $2$ elements $b \in \{0, 1\}$ have $\dim(\mathcal{E}_{D_{ab} D_a f}) = n$;
- at least $\frac{1}{3}(2^{n+1} - 2^{n/2+1} - 4)$ elements
  $b \in \mathbb{F}_{2^n} \setminus \{0, 1\}$ have $\dim(\mathcal{E}_{D_{ab} D_a f}) \in \{2, 4\}$;
- at most $\frac{1}{3}(2^n + 2^{n/2+1} - 2)$ elements $b \in \mathbb{F}_{2^n} \setminus \{0, 1\}$
  have $\dim(\mathcal{E}_{D_{ab} D_a f}) = 6$. -/
theorem finrank_linearKernelSubmodule_secondDeriv_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    {a : F} (ha : a ≠ 0) :
    let n := Module.finrank (ZMod 2) F
    let dimKer := fun b : F ↦ Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b))
    #(Finset.univ.filter fun b : F ↦ b = 0 ∨ b = 1) = 2 ∧
      (∀ b : F, (b = 0 ∨ b = 1) → dimKer b = n) ∧
      (#(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ (dimKer b = 2 ∨ dimKer b = 4)) : ℝ) ≥
        ((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ ((n : ℝ) / 2 + 1) - 4) / 3 ∧
      (#(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ dimKer b = 6) : ℝ) ≤
        ((2 : ℝ) ^ n + (2 : ℝ) ^ ((n : ℝ) / 2 + 1) - 2) / 3 := by
  intro n dimKer
  have hn : 1 ≤ n := Module.finrank_pos (R := ZMod 2) (M := F)
  have hcardF : Fintype.card F = 2 ^ n := BooleanFunction.card_eq_two_pow_finrank F
  have h01 : #(Finset.univ.filter fun b : F ↦ b = 0 ∨ b = 1) = 2 := by
    have heq : (Finset.univ.filter fun b : F ↦ b = 0 ∨ b = 1) = ({0, 1} : Finset F) := by
      ext b; simp
    rw [heq, Finset.card_pair zero_ne_one]
  have hdim01 : ∀ b : F, (b = 0 ∨ b = 1) → dimKer b = n := by
    intro b hb
    let hq := isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b
    have htop : linearKernelSubmodule hq = ⊤ := by
      rw [eq_top_iff]; intro y _
      rw [mem_linearKernelSubmodule_iff,
        linearKernel_secondDeriv_quarticFifteenFunc_eq_univ (Or.inr hb)]
      trivial
    change Module.finrank (ZMod 2) (linearKernelSubmodule hq) = n; rw [htop, finrank_top]
  have hdim_range : ∀ b : F, b ≠ 0 → b ≠ 1 → dimKer b = 2 ∨ dimKer b = 4 ∨ dimKer b = 6 := by
    intro b hb0 hb1
    have hnum := numRootsP_eq_two_pow_finrank ha b
      (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b)
    have hmem := numRootsP_mem_range_even heven ha hb0 hb1
    rw [hnum] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hinj := Nat.pow_right_injective (by decide : 1 < 2)
    rcases hmem with h4 | h16 | h64
    · exact Or.inl (hinj (h4.trans (by norm_num)))
    · exact Or.inr (Or.inl (hinj (h16.trans (by norm_num))))
    · exact Or.inr (Or.inr (hinj (h64.trans (by norm_num))))
  set A : Finset F :=
    Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ (dimKer b = 2 ∨ dimKer b = 4)
  set B : Finset F := Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ dimKer b = 6
  have hA_ge : (#A : ℝ) ≥ ((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ ((n : ℝ) / 2 + 1) - 4) / 3 := by
    have hsub : (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ numRootsR a b = 4) ⊆ A := by
      intro b hb
      obtain ⟨_, hb0, hb1, hR4⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1, ?_⟩
      have hP16 := numRootsP_le_sixteen_of_numRootsR_eq_four heven ha hb0 hb1 hR4
      rw [numRootsP_eq_two_pow_finrank ha b
        (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b)] at hP16
      change 2 ^ dimKer b ≤ 16 at hP16
      rcases hdim_range b hb0 hb1 with h2 | h4 | h6
      · exact Or.inl h2
      · exact Or.inr h4
      · rw [h6] at hP16; omega
    exact (card_numRootsR_eq_four_even_ge heven ha).trans
      (by exact_mod_cast Finset.card_le_card hsub)
  have hpart : #A + #B = 2 ^ n - 2 := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun b _ h1 h2 ↦ by omega
    have hunion : A ∪ B = Finset.univ \ ({0, 1} : Finset F) := by
      ext b; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · rintro (⟨hb0, hb1, _⟩ | ⟨hb0, hb1, _⟩) <;> exact ⟨hb0, hb1⟩
      · rintro ⟨hb0, hb1⟩
        rcases hdim_range b hb0 hb1 with h2 | h4 | h6
        · exact Or.inl ⟨hb0, hb1, Or.inl h2⟩
        · exact Or.inl ⟨hb0, hb1, Or.inr h4⟩
        · exact Or.inr ⟨hb0, hb1, h6⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardF,
      Finset.card_pair zero_ne_one]
  have h2n : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hn)
  have hpart_real : (#A : ℝ) + (#B : ℝ) + 2 = (2 : ℝ) ^ n := by
    exact_mod_cast (by omega : #A + #B + 2 = 2 ^ n)
  have h2n_succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ', mul_comm]
  refine ⟨h01, hdim01, hA_ge, ?_⟩; linarith

/-- `Lemma \ref{dim4_odd_prev}` (`main.tex:1221-1269`): for odd $n$, $a \ne 0$, and
$b \notin \{0, 1\}$, if $N_R(a, b) = 4$ then $N_P(a, b) \le 8$. -/
theorem numRootsP_le_eight_of_numRootsR_eq_four {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F)) {a b : F}
    (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hR : numRootsR a b = 4) :
    numRootsP a b ≤ 8 := by
  classical
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  set t := b ^ 2 + b
  have ht : t ≠ 0 := sq_add_self_ne_zero_of_ne_zero_ne_one hb0 hb1
  let u : F → F := fun x ↦ (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * t
  have hu_fib : ∀ c : F, #(Finset.univ.filter fun x : F ↦ u x = c) ≤ 4 := fun c ↦ by
    let Pc : F[X] := polyU b - C c
    have hcoeff4 : Pc.coeff 4 = 1 := by simp [Pc, polyU_coeff_four]
    have hfeq : (Finset.univ.filter fun x : F ↦ u x = c) =
        Finset.univ.filter fun x : F ↦ u x - c = 0 := by ext x; simp [sub_eq_zero]
    rw [hfeq]
    exact card_filter_eq_zero_le_of_poly (fun x ↦ u x - c) Pc
      (fun x ↦ by simp [Pc, polyU_eval, u, t])
      (le_antisymm ((natDegree_sub_le _ _).trans (max_le (polyU_natDegree b).le (by simp)))
        (le_natDegree_of_ne_zero (by rw [hcoeff4]; exact one_ne_zero)))
      (by decide)
  set c₁ := a ^ 30 * t ^ 6
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (pow_ne_zero 30 ha) (pow_ne_zero 6 ht)
  set ac := a ^ 15 * t ^ 5 * c₁⁻¹
  have hac : ac ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 15 ha) (pow_ne_zero 5 ht))
    (inv_ne_zero hc₁)
  have hR_shift_le : ∀ c : F,
      #(Finset.univ.filter fun x : F ↦ quarticFifteenR a b x + c = 0) ≤ 8 := by
    intro c
    let Y : Finset F := Finset.univ.filter fun y : F ↦ y ^ 4 + ac * y + c * c₁⁻¹ = 0
    have hY_le : #Y ≤ 2 := by
      rcases card_roots_quartic_odd hodd hac (c * c₁⁻¹) with h0 | h2
      · change #Y = 0 at h0; omega
      · change #Y = 2 at h2; omega
    have hle := card_fiber_le_of_bound
      (Finset.univ.filter fun x : F ↦ quarticFifteenR a b x + c = 0) Y u
      (fun x hx ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmul : (quarticFifteenR a b x + c) * c₁⁻¹ = 0 := by
          rw [(Finset.mem_filter.mp hx).2, zero_mul]
        rw [quarticFifteenR_apply] at hmul
        change (c₁ * (u x) ^ 4 + a ^ 15 * t ^ 5 * (u x) + c) * c₁⁻¹ = 0 at hmul
        have hrew : (c₁ * (u x) ^ 4 + a ^ 15 * t ^ 5 * (u x) + c) * c₁⁻¹ =
            (u x) ^ 4 + ac * (u x) + c * c₁⁻¹ := by
          dsimp only [ac]
          have h1 : c₁ * (u x) ^ 4 * c₁⁻¹ = (u x) ^ 4 := by
            rw [mul_right_comm, mul_inv_cancel₀ hc₁, one_mul]
          linear_combination h1
        rwa [hrew] at hmul)
      (fun y _ ↦ (Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩).trans (hu_fib y))
    exact hle.trans (by omega)
  have hR1_le : numRootsRAddOne a b ≤ 8 := by rw [numRootsRAddOne_def]; exact hR_shift_le 1
  have hQ_le : numRootsQ a b ≤ 8 := by
    have hle12 : numRootsQ a b ≤ 12 := by rw [numRootsQ_eq_add a hb0 hb1, hR]; omega
    have hQ_mem := numRootsQ_mem_range ha hb0 hb1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ_mem; omega
  have hQ1_le : numRootsQAddOne a b ≤ 16 := by
    let Cset : Finset F := Finset.univ.filter fun c : F ↦ c ^ 2 + c + t ^ 4 = 0
    have hC_le : #Cset ≤ 2 := by
      let Qc : F[X] := Polynomial.X ^ 2 + Polynomial.X + C (t ^ 4)
      have hcoeff2 : Qc.coeff 2 = 1 := by
        simp only [Qc, coeff_add, coeff_X_pow, coeff_X, coeff_C]; norm_num
      exact card_filter_eq_zero_le_of_poly _ Qc (fun c ↦ by simp [Qc])
        (le_antisymm ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (by simp) (by simp))) (by simp)))
          (le_natDegree_of_ne_zero (by rw [hcoeff2]; exact one_ne_zero)))
        (by decide)
    rw [numRootsQAddOne_def]
    have hle := card_fiber_le_of_bound
      (Finset.univ.filter fun x : F ↦ quarticFifteenQ a b x + 1 = 0) Cset (quarticFifteenR a b)
      (fun x hx ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht
        have hmul : t ^ 4 * (quarticFifteenQ a b x + 1) = 0 := by
          rw [(Finset.mem_filter.mp hx).2, mul_zero]
        rw [quarticFifteenQ_apply] at hmul
        change t ^ 4 * ((t ^ 4)⁻¹ * quarticFifteenR a b x * (quarticFifteenR a b x + 1) + 1) = 0
          at hmul
        have hrew : t ^ 4 * ((t ^ 4)⁻¹ * quarticFifteenR a b x * (quarticFifteenR a b x + 1) + 1) =
            quarticFifteenR a b x ^ 2 + quarticFifteenR a b x + t ^ 4 := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht4, one_mul, mul_one]; ring
        rwa [hrew] at hmul)
      (fun c _ ↦ (Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          by rw [(Finset.mem_filter.mp hx).2, CharTwo.add_self_eq_zero]⟩).trans
        (hR_shift_le c))
    exact hle.trans (by omega)
  have hP_le24 : numRootsP a b ≤ 24 := by rw [numRootsP_eq_add]; omega
  have hP_mem := numRootsP_mem_range_odd hodd ha hb0 hb1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP_mem; omega

end EvenAndOddBounds

end Papers.arxiv_2309_11229
