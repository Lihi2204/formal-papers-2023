module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibekananda Maji, Tithi Sarkar,
   "Zeros of Ramanujan-type Polynomials", arXiv:2306.10283 (v1),
   https://arxiv.org/abs/2306.10283. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.SelfInversive
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Ramanujan-Type Polynomials, Shifted Coefficients, and Preliminary Criteria

This module formalizes the polynomial families, shifted Bernoulli-product coefficients, structural
rescaling identities, and Section 2 preliminary results (together with statement-discrepancy
counterexamples, literal-statement refutations, and repaired formulations) from Bibekananda Maji
and Tithi Sarkar, *"Zeros of Ramanujan-type Polynomials"*, `arXiv:2306.10283v1`.

## Main declarations

- `Papers.«arxiv-2306.10283».ramanujanPoly`, `Papers.«arxiv-2306.10283».aeval_ramanujanPoly`,
  `Papers.«arxiv-2306.10283».eval_ramanujanPoly`,
  `Papers.«arxiv-2306.10283».coeff_ramanujanPoly_zero`,
  `Papers.«arxiv-2306.10283».coeff_ramanujanPoly_top`,
  `Papers.«arxiv-2306.10283».ramanujanPoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_ramanujanPoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_ramanujanPoly`: classical Ramanujan polynomial
  $R_{2k+1}(z)$ of degree $2k + 2$ and its self-reciprocity.
- `Papers.«arxiv-2306.10283».lalinRogersPoly`, `Papers.«arxiv-2306.10283».aeval_lalinRogersPoly`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».aeval_ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».eval_ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_two_comp_div_two`: Lalin–Rogers polynomial, general
  Ramanujan-type polynomial $R_{2k+1, n}(z)$, and the $n = 2$ rescaling bridge.
- `Papers.«arxiv-2306.10283».ramanujanTypeCoeff`,
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff_sub`,
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff_zero_eq_last`,
  `Papers.«arxiv-2306.10283».mul_ramanujanTypeCoeff_pos`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_eq_mul`,
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff_ne_zero`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_pos`: shifted coefficient $A_j$, index
  reflection symmetry, and uniform $(-1)^{k+1}$ sign alternation.
- `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_eq_comp_sq`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_eq_sum_range`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_comp_div_natCast`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_aeval_div_natCast`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_eval_div_natCast`,
  `Papers.«arxiv-2306.10283».coeff_halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».coeff_reducedRamanujanTypePoly_even`,
  `Papers.«arxiv-2306.10283».coeff_reducedRamanujanTypePoly_odd`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_reducedRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_reducedRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_ramanujanTypePoly`: reduced polynomial $H(z)$ and
  half-degree polynomial $\widetilde{H}(w)$ satisfying
  $R_{2k+1, n}(z / n) = z^2 H(z) = z^2 \widetilde{H}(z^2)$.
- `Papers.«arxiv-2306.10283».lakatos_unit_circle_roots`,
  `Papers.«arxiv-2306.10283».lakatos_unit_circle_simple_roots`: Lakatos's unit-circle root location
  and simplicity criterion for real self-reciprocal polynomials.
- `Papers.«arxiv-2306.10283».schinzel_selfInversive_unit_circle_roots`,
  `Papers.«arxiv-2306.10283».schinzel_selfInversive_unit_circle_simple_roots`,
  `Papers.«arxiv-2306.10283».erratum_thm2_2_complex_reciprocal_counterexample`,
  `Papers.«arxiv-2306.10283».erratum_thm2_2_refuted`: Schinzel's unit-circle root criterion for
  self-inversive complex polynomials, quadratic complex self-reciprocal counterexample without
  conjugation, and explicit refutation of the literal complex-reciprocal statement.
- `Papers.«arxiv-2306.10283».bernoulli_even_abs_bounds`: two-sided Abramowitz–Stegun zeta bounds
  for $|B_{2n}|$.
- `Papers.«arxiv-2306.10283».dilcher_bernoulli_convolution_repaired`,
  `Papers.«arxiv-2306.10283».aeval_dilcher_bernoulli_convolution_repaired`,
  `Papers.«arxiv-2306.10283».erratum_lemma2_4_sign_counterexample`,
  `Papers.«arxiv-2306.10283».erratum_lemma2_4_refuted`: Dilcher's Bernoulli polynomial binomial
  convolution identity, verification of the $(a + b - 1)$ sign at $(1, 0, 0)$ and $(2, 0, 0)$, and
  explicit refutation of the printed $(a + b + 1)$ formula.

## Source correspondence

- `main.tex`, Section 1, eq. `\label{1.4}` (and Section 4,
  eq. `\label{Rama_poly}`): `Papers.«arxiv-2306.10283».ramanujanPoly`,
  `Papers.«arxiv-2306.10283».ramanujanPoly_def`, `Papers.«arxiv-2306.10283».aeval_ramanujanPoly`,
  `Papers.«arxiv-2306.10283».eval_ramanujanPoly`,
  `Papers.«arxiv-2306.10283».coeff_ramanujanPoly_zero`,
  `Papers.«arxiv-2306.10283».coeff_ramanujanPoly_top`,
  `Papers.«arxiv-2306.10283».ramanujanPoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_ramanujanPoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_ramanujanPoly`.
- `main.tex`, Section 1,
  eq. `\label{Ramanujan-type polynomial_Lalin_Rogers}`:
  `Papers.«arxiv-2306.10283».lalinRogersPoly`, `Papers.«arxiv-2306.10283».lalinRogersPoly_def`,
  `Papers.«arxiv-2306.10283».aeval_lalinRogersPoly`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_two_comp_div_two`.
- `main.tex`, Section 1, eq. `\label{Ramanujan-type polynomial}` and
  eq. `\label{our polynomial}`: `Papers.«arxiv-2306.10283».ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_def`,
  `Papers.«arxiv-2306.10283».aeval_ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».eval_ramanujanTypePoly`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_zero_left`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_one_right`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_ramanujanTypePoly`.
- `main.tex`, Section 3, eqs. `\label{5.1}`, `\label{5.2}`,
  `\label{5.3}`, `\label{Aj}`, and `\label{5.18}`:
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff`,
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff_def`,
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff_sub`,
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff_zero_eq_last`,
  `Papers.«arxiv-2306.10283».mul_ramanujanTypeCoeff_pos`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_eq_mul`,
  `Papers.«arxiv-2306.10283».ramanujanTypeCoeff_ne_zero`,
  `Papers.«arxiv-2306.10283».abs_ramanujanTypeCoeff_pos`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_def`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_def`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_eq_comp_sq`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_eq_sum_range`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_comp_div_natCast`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_aeval_div_natCast`,
  `Papers.«arxiv-2306.10283».ramanujanTypePoly_eval_div_natCast`,
  `Papers.«arxiv-2306.10283».coeff_halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».coeff_reducedRamanujanTypePoly_even`,
  `Papers.«arxiv-2306.10283».coeff_reducedRamanujanTypePoly_odd`,
  `Papers.«arxiv-2306.10283».halfRamanujanTypePoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_halfRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_reducedRamanujanTypePoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_reducedRamanujanTypePoly`.
- `main.tex`, Section 2, Theorem 2.1 (`\label{thm4.1}`):
  `Papers.«arxiv-2306.10283».lakatos_unit_circle_roots`,
  `Papers.«arxiv-2306.10283».lakatos_unit_circle_simple_roots`.
- `main.tex`, Section 2, Theorem 2.2 (`\label{thm4.2}`):
  `Papers.«arxiv-2306.10283».schinzel_selfInversive_unit_circle_roots`,
  `Papers.«arxiv-2306.10283».schinzel_selfInversive_unit_circle_simple_roots`,
  `Papers.«arxiv-2306.10283».erratum_thm2_2_complex_reciprocal_counterexample`,
  `Papers.«arxiv-2306.10283».erratum_thm2_2_refuted`.
- `main.tex`, Section 2, Lemma 2.3 (`\label{bound_Bernoulli}`):
  `Papers.«arxiv-2306.10283».bernoulli_even_abs_bounds`.
- `main.tex`, Section 2, Lemma 2.4 (`\label{lemma1.1}`):
  `Papers.«arxiv-2306.10283».dilcher_bernoulli_convolution_repaired`,
  `Papers.«arxiv-2306.10283».aeval_dilcher_bernoulli_convolution_repaired`,
  `Papers.«arxiv-2306.10283».erratum_lemma2_4_sign_counterexample`,
  `Papers.«arxiv-2306.10283».erratum_lemma2_4_refuted`.

## Formalization notes

Two statement discrepancies in Section 2 of `arXiv:2306.10283v1` are recorded, explicitly refuted,
and repaired here:
1. **Section 2, Theorem 2.2 (`\label{thm4.2}`)**: The printed statement carries over the
   un-conjugated reciprocal relation $a_j = a_{k-j}$ (`Polynomial.IsSelfReciprocal`) from real
   polynomials to complex coefficients $a_j \in \mathbb{C}$. Schinzel's 2005 theorem requires
   *self-inversiveness* (`Polynomial.IsSelfInversive`, $\overline{a_{k-j}} = \omega a_j$ with
   $|\omega| = 1$). Without conjugation,
   `Papers.«arxiv-2306.10283».erratum_thm2_2_complex_reciprocal_counterexample` shows that
   $p(z) = z^2 + (1 + \mathrm{i}/2) z + 1 \in \mathbb{C}[z]$ satisfies $p \ne 0$, $\deg p = 2$,
   $a_j = a_{2-j}$, and strict Schinzel dominance $< |a_2|$, while every complex root satisfies
   $|z| \ne 1$, and `Papers.«arxiv-2306.10283».erratum_thm2_2_refuted` explicitly refutes the
   literal universally quantified complex-reciprocal statement. The repaired statements for
   self-inversive complex polynomials are
   `Papers.«arxiv-2306.10283».schinzel_selfInversive_unit_circle_roots` and
   `Papers.«arxiv-2306.10283».schinzel_selfInversive_unit_circle_simple_roots` (in Section 3, the
   paper applies Theorem 2.2 only to the real self-reciprocal polynomial $H(z)$, which is
   automatically self-inversive).
2. **Section 2, Lemma 2.4 (`\label{lemma1.1}`)**: The right-hand side prints
   $m(a + b + 1) B_{m-1}(a + b) - (m - 1) B_m(a + b)$ instead of Dilcher's (1996, eq. (3.2))
   $m(a + b - 1) B_{m-1}(a + b) - (m - 1) B_m(a + b)$.
   `Papers.«arxiv-2306.10283».erratum_lemma2_4_sign_counterexample` verifies that the printed
   $(a + b + 1)$ formula fails at $(m, a, b) = (1, 0, 0)$ and $(m, a, b) = (2, 0, 0)$, and
   `Papers.«arxiv-2306.10283».erratum_lemma2_4_refuted` explicitly refutes the universally
   quantified printed identity. The repaired identities are
   `Papers.«arxiv-2306.10283».dilcher_bernoulli_convolution_repaired` and
   `Papers.«arxiv-2306.10283».aeval_dilcher_bernoulli_convolution_repaired` (in Section 3, the
   paper evaluates Lemma 2.4 only at even $m = 2k + 2 \ge 4$ and $a + b \in \{0, 1/2, 1\}$, where
   $B_{2k+1}(a + b) = 0$ so the affected term vanishes).
-/

public section

open Polynomial
open scoped Nat

namespace Papers.arxiv_2306_10283

section PolynomialDefinitions

/-- The classical Ramanujan polynomial
$R_{2k+1}(X) = \sum_{j=0}^{k+1} \frac{B_{2j}}{(2j)!} \frac{B_{2k+2-2j}}{(2k+2-2j)!} X^{2k+2-2j}
\in \mathbb{R}[X]$. -/
@[expose] noncomputable def ramanujanPoly (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 2),
    C (((_root_.bernoulli (2 * j) : ℝ) / ((2 * j)! : ℝ)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j)! : ℝ))) *
    X ^ (2 * k + 2 - 2 * j)

/-- Definitional formula for `Papers.«arxiv-2306.10283».ramanujanPoly`. -/
theorem ramanujanPoly_def (k : ℕ) :
    ramanujanPoly k =
      ∑ j ∈ Finset.range (k + 2),
        C (((_root_.bernoulli (2 * j) : ℝ) / ((2 * j)! : ℝ)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j)! : ℝ))) *
        X ^ (2 * k + 2 - 2 * j) :=
  rfl

/-- Complex evaluation of `Papers.«arxiv-2306.10283».ramanujanPoly k` at $z \in \mathbb{C}$. -/
theorem aeval_ramanujanPoly (k : ℕ) (z : ℂ) :
    (ramanujanPoly k).aeval z =
      ∑ j ∈ Finset.range (k + 2),
        z ^ (2 * k + 2 - 2 * j) *
          (((_root_.bernoulli (2 * j) : ℂ) / ((2 * j)! : ℂ)) *
            ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℂ) / ((2 * k + 2 - 2 * j)! : ℂ))) := by
  rw [ramanujanPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]
  change ((((_root_.bernoulli (2 * j) : ℝ) / ((2 * j)! : ℝ)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j)! : ℝ)) : ℝ) : ℂ) *
    z ^ (2 * k + 2 - 2 * j) = _
  push_cast
  ring

/-- Real evaluation of `Papers.«arxiv-2306.10283».ramanujanPoly k` at $x \in \mathbb{R}$. -/
theorem eval_ramanujanPoly (k : ℕ) (x : ℝ) :
    (ramanujanPoly k).eval x =
      ∑ j ∈ Finset.range (k + 2),
        x ^ (2 * k + 2 - 2 * j) *
          (((_root_.bernoulli (2 * j) : ℝ) / ((2 * j)! : ℝ)) *
            ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) / ((2 * k + 2 - 2 * j)! : ℝ))) := by
  rw [ramanujanPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

/-- Constant coefficient of `Papers.«arxiv-2306.10283».ramanujanPoly k`:
`(ramanujanPoly k).coeff 0 = B_{2k+2} / (2k + 2)!`. -/
theorem coeff_ramanujanPoly_zero (k : ℕ) :
    (ramanujanPoly k).coeff 0 = (_root_.bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2)! : ℝ) := by
  rw [ramanujanPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (k + 1)]
  · rw [ite_eq_left (by omega), show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 - (2 * k + 2) = 0 by omega, _root_.bernoulli_zero, Rat.cast_one,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    exact ite_eq_right (by omega)
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Leading-index coefficient of `Papers.«arxiv-2306.10283».ramanujanPoly k`:
`(ramanujanPoly k).coeff (2 * k + 2) = B_{2k+2} / (2k + 2)!`. -/
theorem coeff_ramanujanPoly_top (k : ℕ) :
    (ramanujanPoly k).coeff (2 * k + 2) =
      (_root_.bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2)! : ℝ) := by
  rw [ramanujanPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left (by omega), mul_zero, Nat.sub_zero, _root_.bernoulli_zero, Rat.cast_one,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    exact ite_eq_right (by omega)
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma coeff_ramanujanPoly_top_ne_zero (k : ℕ) :
    (ramanujanPoly k).coeff (2 * k + 2) ≠ 0 := by
  rw [coeff_ramanujanPoly_top, show 2 * k + 2 = 2 * (k + 1) by omega]
  have hpos := Bernoulli.mul_bernoulli_two_mul_pos (n := k + 1) (by omega)
  have hb_ne : (_root_.bernoulli (2 * (k + 1)) : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  exact div_ne_zero hb_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- For every $k \in \mathbb{N}$, `Papers.«arxiv-2306.10283».ramanujanPoly k` is nonzero. -/
theorem ramanujanPoly_ne_zero (k : ℕ) : ramanujanPoly k ≠ 0 := fun h0 ↦
  coeff_ramanujanPoly_top_ne_zero k (by simp [h0])

/-- For every $k \in \mathbb{N}$, `Papers.«arxiv-2306.10283».ramanujanPoly k` has exact degree
`2 * k + 2`. -/
theorem natDegree_ramanujanPoly (k : ℕ) : (ramanujanPoly k).natDegree = 2 * k + 2 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (le_natDegree_of_ne_zero (coeff_ramanujanPoly_top_ne_zero k))
  rw [ramanujanPoly_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Every classical Ramanujan polynomial `Papers.«arxiv-2306.10283».ramanujanPoly k` is
self-reciprocal. -/
theorem isSelfReciprocal_ramanujanPoly (k : ℕ) : (ramanujanPoly k).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff, natDegree_ramanujanPoly]
  intro m hm
  rw [ramanujanPoly_def, finsetSum_coeff, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow]
  conv_rhs => rw [← Finset.sum_range_reflect _ (k + 2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < k + 2 := Finset.mem_range.mp hj
  have hj1 : k + 2 - 1 - j = k + 1 - j := by omega
  have hexp1 : 2 * (k + 1 - j) = 2 * k + 2 - 2 * j := by omega
  have hexp2 : 2 * k + 2 - (2 * k + 2 - 2 * j) = 2 * j := by omega
  have hcond : (2 * k + 2 - m = 2 * j) ↔ (m = 2 * k + 2 - 2 * j) := by omega
  rw [hj1, hexp1, hexp2]
  by_cases h : m = 2 * k + 2 - 2 * j
  · rw [ite_eq_left h, ite_eq_left (hcond.mpr h)]; ring
  · rw [ite_eq_right h, ite_eq_right (mt hcond.mp h), mul_zero, mul_zero]

/-- The Lalin–Rogers Ramanujan-type polynomial
$\sum_{j=1}^k (2^{2j} - 1)(2^{2k+2-2j} - 1) \frac{B_{2j} B_{2k+2-2j}}{(2j)!(2k+2-2j)!}
X^{2k+2-2j} \in \mathbb{R}[X]$. -/
@[expose] noncomputable def lalinRogersPoly (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc 1 k,
    C (((2 : ℝ) ^ (2 * j) - 1) * ((2 : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
      ((_root_.bernoulli (2 * j) : ℝ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) /
        (((2 * j)! : ℝ) * ((2 * k + 2 - 2 * j)! : ℝ)))) *
    X ^ (2 * k + 2 - 2 * j)

/-- Definitional formula for `Papers.«arxiv-2306.10283».lalinRogersPoly`. -/
theorem lalinRogersPoly_def (k : ℕ) :
    lalinRogersPoly k =
      ∑ j ∈ Finset.Icc 1 k,
        C (((2 : ℝ) ^ (2 * j) - 1) * ((2 : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((_root_.bernoulli (2 * j) : ℝ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) /
            (((2 * j)! : ℝ) * ((2 * k + 2 - 2 * j)! : ℝ)))) *
        X ^ (2 * k + 2 - 2 * j) :=
  rfl

/-- Complex evaluation of `Papers.«arxiv-2306.10283».lalinRogersPoly k` at $z \in \mathbb{C}$. -/
theorem aeval_lalinRogersPoly (k : ℕ) (z : ℂ) :
    (lalinRogersPoly k).aeval z =
      ∑ j ∈ Finset.Icc 1 k,
        ((2 : ℂ) ^ (2 * j) - 1) * ((2 : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((_root_.bernoulli (2 * j) : ℂ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℂ) /
            (((2 * j)! : ℂ) * ((2 * k + 2 - 2 * j)! : ℂ))) *
          z ^ (2 * k + 2 - 2 * j) := by
  rw [lalinRogersPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]
  change (((((2 : ℝ) ^ (2 * j) - 1) * ((2 : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
      ((_root_.bernoulli (2 * j) : ℝ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) /
        (((2 * j)! : ℝ) * ((2 * k + 2 - 2 * j)! : ℝ)))) : ℝ) : ℂ) *
    z ^ (2 * k + 2 - 2 * j) = _
  push_cast
  rfl

/-- The Ramanujan-type polynomial
$R_{2k+1, n}(X) = \sum_{j=1}^k (n^{2j} - 1)(n^{2k+2-2j} - 1)
\frac{B_{2j} B_{2k+2-2j}}{(2j)!(2k+2-2j)!} (n X)^{2k+2-2j} \in \mathbb{R}[X]$. -/
@[expose] noncomputable def ramanujanTypePoly (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc 1 k,
    C (((n : ℝ) ^ (2 * j) - 1) * ((n : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
      ((_root_.bernoulli (2 * j) : ℝ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) /
        (((2 * j)! : ℝ) * ((2 * k + 2 - 2 * j)! : ℝ)))) *
    (C (n : ℝ) * X) ^ (2 * k + 2 - 2 * j)

/-- Definitional formula for `Papers.«arxiv-2306.10283».ramanujanTypePoly`. -/
theorem ramanujanTypePoly_def (k n : ℕ) :
    ramanujanTypePoly k n =
      ∑ j ∈ Finset.Icc 1 k,
        C (((n : ℝ) ^ (2 * j) - 1) * ((n : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((_root_.bernoulli (2 * j) : ℝ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) /
            (((2 * j)! : ℝ) * ((2 * k + 2 - 2 * j)! : ℝ)))) *
        (C (n : ℝ) * X) ^ (2 * k + 2 - 2 * j) :=
  rfl

/-- Complex evaluation of `Papers.«arxiv-2306.10283».ramanujanTypePoly k n` at
$z \in \mathbb{C}$. -/
theorem aeval_ramanujanTypePoly (k n : ℕ) (z : ℂ) :
    (ramanujanTypePoly k n).aeval z =
      ∑ j ∈ Finset.Icc 1 k,
        ((n : ℂ) ^ (2 * j) - 1) * ((n : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((_root_.bernoulli (2 * j) : ℂ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℂ) /
            (((2 * j)! : ℂ) * ((2 * k + 2 - 2 * j)! : ℂ))) *
          ((n : ℂ) * z) ^ (2 * k + 2 - 2 * j) := by
  rw [ramanujanTypePoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.aeval_mul, aeval_C, map_pow, Polynomial.aeval_mul, aeval_C, aeval_X]
  change (((((n : ℝ) ^ (2 * j) - 1) * ((n : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
      ((_root_.bernoulli (2 * j) : ℝ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) /
        (((2 * j)! : ℝ) * ((2 * k + 2 - 2 * j)! : ℝ)))) : ℝ) : ℂ) *
    (((n : ℝ) : ℂ) * z) ^ (2 * k + 2 - 2 * j) = _
  push_cast
  rfl

/-- Real evaluation of `Papers.«arxiv-2306.10283».ramanujanTypePoly k n` at $x \in \mathbb{R}$. -/
theorem eval_ramanujanTypePoly (k n : ℕ) (x : ℝ) :
    (ramanujanTypePoly k n).eval x =
      ∑ j ∈ Finset.Icc 1 k,
        ((n : ℝ) ^ (2 * j) - 1) * ((n : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((_root_.bernoulli (2 * j) : ℝ) * (_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) /
            (((2 * j)! : ℝ) * ((2 * k + 2 - 2 * j)! : ℝ))) *
          ((n : ℝ) * x) ^ (2 * k + 2 - 2 * j) := by
  rw [ramanujanTypePoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_X]

/-- At $k = 0$, `Papers.«arxiv-2306.10283».ramanujanTypePoly 0 n` vanishes identically. -/
@[simp, grind =]
theorem ramanujanTypePoly_zero_left (n : ℕ) : ramanujanTypePoly 0 n = 0 := by
  simp [ramanujanTypePoly_def]

/-- At $n = 1$, `Papers.«arxiv-2306.10283».ramanujanTypePoly k 1` vanishes identically. -/
@[simp, grind =]
theorem ramanujanTypePoly_one_right (k : ℕ) : ramanujanTypePoly k 1 = 0 := by
  simp [ramanujanTypePoly_def]

/-- Rescaling `Papers.«arxiv-2306.10283».ramanujanTypePoly k 2` by $X / 2$ recovers
`Papers.«arxiv-2306.10283».lalinRogersPoly k`. -/
theorem ramanujanTypePoly_two_comp_div_two (k : ℕ) :
    (ramanujanTypePoly k 2).comp (C (1 / 2 : ℝ) * X) = lalinRogersPoly k := by
  have hcomp : (C ((2 : ℕ) : ℝ) * X).comp (C (1 / 2 : ℝ) * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
    norm_num
  rw [ramanujanTypePoly_def, lalinRogersPoly_def, sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, hcomp, Nat.cast_ofNat]

end PolynomialDefinitions

section ShiftedCoefficientsAndReducedPoly

/-- The shifted Bernoulli-product coefficient
$A_j = (n^{2j+2} - 1)(n^{2k-2j} - 1) \frac{B_{2j+2} B_{2k-2j}}{(2j + 2)!(2k - 2j)!}$. -/
@[expose] noncomputable def ramanujanTypeCoeff (k n j : ℕ) : ℝ :=
  ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) *
    ((_root_.bernoulli (2 * j + 2) : ℝ) * (_root_.bernoulli (2 * k - 2 * j) : ℝ) /
      (((2 * j + 2)! : ℝ) * ((2 * k - 2 * j)! : ℝ)))

/-- Definitional formula for `Papers.«arxiv-2306.10283».ramanujanTypeCoeff`. -/
theorem ramanujanTypeCoeff_def (k n j : ℕ) :
    ramanujanTypeCoeff k n j =
      ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) *
        ((_root_.bernoulli (2 * j + 2) : ℝ) * (_root_.bernoulli (2 * k - 2 * j) : ℝ) /
          (((2 * j + 2)! : ℝ) * ((2 * k - 2 * j)! : ℝ))) :=
  rfl

/-- Reflection symmetry $A_{k-1-j} = A_j$ for $j < k$. -/
theorem ramanujanTypeCoeff_sub {k n j : ℕ} (hj : j < k) :
    ramanujanTypeCoeff k n (k - 1 - j) = ramanujanTypeCoeff k n j := by
  rw [ramanujanTypeCoeff_def, ramanujanTypeCoeff_def,
    show 2 * (k - 1 - j) + 2 = 2 * k - 2 * j by omega,
    show 2 * k - 2 * (k - 1 - j) = 2 * j + 2 by omega]
  ring

/-- Endpoint coefficient symmetry $A_0 = A_{k-1}$ for $1 \le k$. -/
theorem ramanujanTypeCoeff_zero_eq_last {k n : ℕ} (hk : 1 ≤ k) :
    ramanujanTypeCoeff k n 0 = ramanujanTypeCoeff k n (k - 1) := by
  simpa using (ramanujanTypeCoeff_sub (k := k) (n := n) (j := 0) hk).symm

/-- Strict sign alternation of `Papers.«arxiv-2306.10283».ramanujanTypeCoeff`: for $2 \le n$ and
$j < k$, $0 < (-1)^{k+1} A_j$. -/
theorem mul_ramanujanTypeCoeff_pos {k n j : ℕ} (hn : 2 ≤ n) (hj : j < k) :
    0 < (-1 : ℝ) ^ (k + 1) * ramanujanTypeCoeff k n j := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hp1 : 0 < (n : ℝ) ^ (2 * j + 2) - 1 :=
    sub_pos.mpr (one_lt_pow₀ hn1 (by omega : 2 * j + 2 ≠ 0))
  have hp2 : 0 < (n : ℝ) ^ (2 * k - 2 * j) - 1 :=
    sub_pos.mpr (one_lt_pow₀ hn1 (by omega : 2 * k - 2 * j ≠ 0))
  have hb1 := Bernoulli.mul_bernoulli_two_mul_pos (n := j + 1) (by omega)
  have hb2 := Bernoulli.mul_bernoulli_two_mul_pos (n := k - j) (by omega)
  have hprod :
      0 < (-1 : ℝ) ^ (k + 1) *
        ((_root_.bernoulli (2 * j + 2) : ℝ) * (_root_.bernoulli (2 * k - 2 * j) : ℝ)) := by
    have heq :
        ((-1 : ℝ) ^ (j + 1 + 1) * (_root_.bernoulli (2 * (j + 1)) : ℝ)) *
          ((-1 : ℝ) ^ (k - j + 1) * (_root_.bernoulli (2 * (k - j)) : ℝ)) =
        (-1 : ℝ) ^ (k + 1) *
          ((_root_.bernoulli (2 * j + 2) : ℝ) * (_root_.bernoulli (2 * k - 2 * j) : ℝ)) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * (k - j) = 2 * k - 2 * j by omega,
        mul_mul_mul_comm, ← pow_add, show j + 1 + 1 + (k - j + 1) = (k + 1) + 2 by omega,
        pow_add, neg_one_sq, mul_one]
    rw [← heq]
    exact mul_pos hb1 hb2
  have hrew :
      (-1 : ℝ) ^ (k + 1) * ramanujanTypeCoeff k n j =
        ((n : ℝ) ^ (2 * j + 2) - 1) * ((n : ℝ) ^ (2 * k - 2 * j) - 1) *
          ((-1 : ℝ) ^ (k + 1) *
            ((_root_.bernoulli (2 * j + 2) : ℝ) * (_root_.bernoulli (2 * k - 2 * j) : ℝ))) /
          (((2 * j + 2)! : ℝ) * ((2 * k - 2 * j)! : ℝ)) := by
    rw [ramanujanTypeCoeff_def]; ring
  rw [hrew]
  positivity

/-- Absolute value of `Papers.«arxiv-2306.10283».ramanujanTypeCoeff` in terms of its uniform sign
$(-1)^{k+1}$ for $2 \le n$ and $j < k$. -/
theorem abs_ramanujanTypeCoeff_eq_mul {k n j : ℕ} (hn : 2 ≤ n) (hj : j < k) :
    |ramanujanTypeCoeff k n j| = (-1 : ℝ) ^ (k + 1) * ramanujanTypeCoeff k n j :=
  calc |ramanujanTypeCoeff k n j|
      = |(-1 : ℝ) ^ (k + 1)| * |ramanujanTypeCoeff k n j| := by simp
    _ = |(-1 : ℝ) ^ (k + 1) * ramanujanTypeCoeff k n j| := (abs_mul _ _).symm
    _ = (-1 : ℝ) ^ (k + 1) * ramanujanTypeCoeff k n j :=
        abs_of_pos (mul_ramanujanTypeCoeff_pos hn hj)

/-- Strict positivity of `|ramanujanTypeCoeff k n j|` for $2 \le n$ and $j < k$. -/
theorem abs_ramanujanTypeCoeff_pos {k n j : ℕ} (hn : 2 ≤ n) (hj : j < k) :
    0 < |ramanujanTypeCoeff k n j| := by
  rw [abs_ramanujanTypeCoeff_eq_mul hn hj]
  exact mul_ramanujanTypeCoeff_pos hn hj

/-- Nonvanishing of `Papers.«arxiv-2306.10283».ramanujanTypeCoeff k n j` for $2 \le n$ and
$j < k$. -/
theorem ramanujanTypeCoeff_ne_zero {k n j : ℕ} (hn : 2 ≤ n) (hj : j < k) :
    ramanujanTypeCoeff k n j ≠ 0 :=
  abs_pos.mp (abs_ramanujanTypeCoeff_pos hn hj)

/-- The reduced Ramanujan-type polynomial
$H(X) = \sum_{j=0}^{k-1} A_j X^{2k-2-2j} \in \mathbb{R}[X]$ obtained after rescaling by $1 / n$
and factoring out $X^2$. -/
@[expose] noncomputable def reducedRamanujanTypePoly (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range k, C (ramanujanTypeCoeff k n j) * X ^ (2 * k - 2 - 2 * j)

/-- Definitional formula for `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly`. -/
theorem reducedRamanujanTypePoly_def (k n : ℕ) :
    reducedRamanujanTypePoly k n =
      ∑ j ∈ Finset.range k, C (ramanujanTypeCoeff k n j) * X ^ (2 * k - 2 - 2 * j) :=
  rfl

/-- The half-degree polynomial
$\widetilde{H}(X) = \sum_{j=0}^{k-1} A_j X^{k-1-j} \in \mathbb{R}[X]$ satisfying
$H(X) = \widetilde{H}(X^2)$. -/
@[expose] noncomputable def halfRamanujanTypePoly (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range k, C (ramanujanTypeCoeff k n j) * X ^ (k - 1 - j)

/-- Definitional formula for `Papers.«arxiv-2306.10283».halfRamanujanTypePoly`. -/
theorem halfRamanujanTypePoly_def (k n : ℕ) :
    halfRamanujanTypePoly k n =
      ∑ j ∈ Finset.range k, C (ramanujanTypeCoeff k n j) * X ^ (k - 1 - j) :=
  rfl

/-- Even-power composition identity $H(X) = \widetilde{H}(X^2)$. -/
theorem reducedRamanujanTypePoly_eq_comp_sq (k n : ℕ) :
    reducedRamanujanTypePoly k n = (halfRamanujanTypePoly k n).comp (X ^ 2) := by
  rw [reducedRamanujanTypePoly_def, halfRamanujanTypePoly_def, sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, show 2 * (k - 1 - j) = 2 * k - 2 - 2 * j by
    omega]

/-- Shifted-index expansion $R_{2k+1, n}(X) = \sum_{j=0}^{k-1} A_j (n X)^{2k-2j}$. -/
theorem ramanujanTypePoly_eq_sum_range (k n : ℕ) :
    ramanujanTypePoly k n =
      ∑ j ∈ Finset.range k, C (ramanujanTypeCoeff k n j) * (C (n : ℝ) * X) ^ (2 * k - 2 * j) := by
  rw [ramanujanTypePoly_def]
  refine (Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [ramanujanTypeCoeff_def, show 2 * (j + 1) = 2 * j + 2 by omega,
      show 2 * k + 2 - (2 * j + 2) = 2 * k - 2 * j by omega]

/-- Rescaled polynomial factorization $R_{2k+1, n}(X / n) = X^2 H(X)$ for $n \ne 0$. -/
theorem ramanujanTypePoly_comp_div_natCast {k n : ℕ} (hn : n ≠ 0) :
    (ramanujanTypePoly k n).comp (C (1 / (n : ℝ)) * X) =
      X ^ 2 * reducedRamanujanTypePoly k n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcomp : (C (n : ℝ) * X).comp (C (1 / (n : ℝ)) * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_one_div_cancel hnR, C_1, one_mul]
  rw [ramanujanTypePoly_eq_sum_range, sum_comp, reducedRamanujanTypePoly_def, Finset.mul_sum]
  simp_rw [mul_comp, C_comp, pow_comp, hcomp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < k := Finset.mem_range.mp hj
  rw [show 2 * k - 2 * j = 2 + (2 * k - 2 - 2 * j) by omega, pow_add]
  ring

/-- Complex evaluation factorization $R_{2k+1, n}(z / n) = z^2 H(z)$ for $n \ne 0$. -/
theorem ramanujanTypePoly_aeval_div_natCast {k n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    (ramanujanTypePoly k n).aeval (z / (n : ℂ)) =
      z ^ 2 * (reducedRamanujanTypePoly k n).aeval z := by
  have hz : z / (n : ℂ) = (C (1 / (n : ℝ)) * X).aeval z := by
    rw [map_mul, aeval_C, aeval_X]
    change z / (n : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) * z
    push_cast
    ring
  rw [hz, ← aeval_comp, ramanujanTypePoly_comp_div_natCast hn, map_mul, map_pow, aeval_X]

/-- Real evaluation factorization $R_{2k+1, n}(x / n) = x^2 H(x)$ for $n \ne 0$. -/
theorem ramanujanTypePoly_eval_div_natCast {k n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    (ramanujanTypePoly k n).eval (x / (n : ℝ)) =
      x ^ 2 * (reducedRamanujanTypePoly k n).eval x := by
  have hx : x / (n : ℝ) = (C (1 / (n : ℝ)) * X).eval x := by
    rw [eval_mul, eval_C, eval_X, one_div_mul_eq_div]
  rw [hx, ← eval_comp, ramanujanTypePoly_comp_div_natCast hn, eval_mul, eval_pow, eval_X]

/-- Coefficient extraction for `Papers.«arxiv-2306.10283».halfRamanujanTypePoly`: for $j < k$, the
$(k - 1 - j)$-th coefficient equals $A_j$. -/
theorem coeff_halfRamanujanTypePoly {k n j : ℕ} (hj : j < k) :
    (halfRamanujanTypePoly k n).coeff (k - 1 - j) = ramanujanTypeCoeff k n j := by
  rw [halfRamanujanTypePoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left rfl
  · intro i hi hne
    rw [Finset.mem_range] at hi
    exact ite_eq_right (by omega)
  · intro hnot
    exact absurd (Finset.mem_range.mpr hj) hnot

/-- Even-degree coefficient extraction for `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly`:
for $j < k$, the $(2k - 2 - 2j)$-th coefficient equals $A_j$. -/
theorem coeff_reducedRamanujanTypePoly_even {k n j : ℕ} (hj : j < k) :
    (reducedRamanujanTypePoly k n).coeff (2 * k - 2 - 2 * j) = ramanujanTypeCoeff k n j := by
  rw [reducedRamanujanTypePoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · exact ite_eq_left rfl
  · intro i hi hne
    rw [Finset.mem_range] at hi
    exact ite_eq_right (by omega)
  · intro hnot
    exact absurd (Finset.mem_range.mpr hj) hnot

/-- Every odd-degree coefficient of `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly`
vanishes. -/
theorem coeff_reducedRamanujanTypePoly_odd {k n m : ℕ} :
    (reducedRamanujanTypePoly k n).coeff (2 * m + 1) = 0 := by
  rw [reducedRamanujanTypePoly_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».halfRamanujanTypePoly k n` is
nonzero. -/
theorem halfRamanujanTypePoly_ne_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    halfRamanujanTypePoly k n ≠ 0 := by
  intro h0
  have hc := coeff_halfRamanujanTypePoly (k := k) (n := n) (j := 0) hk
  rw [h0, coeff_zero] at hc
  exact ramanujanTypeCoeff_ne_zero hn hk hc.symm

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».halfRamanujanTypePoly k n` has exact
degree `k - 1`. -/
theorem natDegree_halfRamanujanTypePoly {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (halfRamanujanTypePoly k n).natDegree = k - 1 := by
  have htop : (halfRamanujanTypePoly k n).coeff (k - 1) ≠ 0 := by
    have hc := coeff_halfRamanujanTypePoly (k := k) (n := n) (j := 0) hk
    rw [Nat.sub_zero] at hc
    exact hc ▸ ramanujanTypeCoeff_ne_zero hn hk
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (le_natDegree_of_ne_zero htop)
  rw [halfRamanujanTypePoly_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma ramanujanTypeCoeff_zero_ne_zero_of_ne_one {k n : ℕ} (hk : 1 ≤ k) (hn : n ≠ 1) :
    ramanujanTypeCoeff k n 0 ≠ 0 := by
  rw [ramanujanTypeCoeff_def, mul_zero, zero_add, Nat.sub_zero]
  have hn2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · exact ne_of_gt (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) two_ne_zero))
  have hn2k : (n : ℝ) ^ (2 * k) - 1 ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.cast_zero, zero_pow (by omega : 2 * k ≠ 0), zero_sub]; norm_num
    · exact ne_of_gt (sub_pos.mpr
        (one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by omega : 2 * k ≠ 0)))
  have hb2 : (_root_.bernoulli 2 : ℝ) ≠ 0 := by norm_num [bernoulli_two]
  have hbk_pos := Bernoulli.mul_bernoulli_two_mul_pos hk
  have hbk : (_root_.bernoulli (2 * k) : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hbk_pos
  exact mul_ne_zero (mul_ne_zero hn2 hn2k)
    (div_ne_zero (mul_ne_zero hb2 hbk)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))

/-- `Papers.«arxiv-2306.10283».halfRamanujanTypePoly k n` is self-reciprocal for all $k, n \in
\mathbb{N}$. -/
theorem isSelfReciprocal_halfRamanujanTypePoly (k n : ℕ) :
    (halfRamanujanTypePoly k n).IsSelfReciprocal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [halfRamanujanTypePoly_def]
  · rcases eq_or_ne n 1 with rfl | hn1
    · have h0 : halfRamanujanTypePoly k 1 = 0 := by
        simp [halfRamanujanTypePoly_def, ramanujanTypeCoeff_def]
      rw [h0]; exact isSelfReciprocal_zero
    · have hdeg : (halfRamanujanTypePoly k n).natDegree = k - 1 := by
        have htop : (halfRamanujanTypePoly k n).coeff (k - 1) ≠ 0 := by
          have hc := coeff_halfRamanujanTypePoly (k := k) (n := n) (j := 0) hk
          rw [Nat.sub_zero] at hc
          exact hc ▸ ramanujanTypeCoeff_zero_ne_zero_of_ne_one hk hn1
        refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
          (le_natDegree_of_ne_zero htop)
        rw [halfRamanujanTypePoly_def, finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      rw [isSelfReciprocal_iff_coeff, hdeg]
      intro m hm
      have hm_lt : m < k := by omega
      have hsub_lt : k - 1 - m < k := by omega
      have hc1 := coeff_halfRamanujanTypePoly (k := k) (n := n) (j := k - 1 - m) hsub_lt
      rw [show k - 1 - (k - 1 - m) = m by omega] at hc1
      rw [hc1, coeff_halfRamanujanTypePoly hm_lt, ramanujanTypeCoeff_sub hm_lt]

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly k n` is
nonzero. -/
theorem reducedRamanujanTypePoly_ne_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    reducedRamanujanTypePoly k n ≠ 0 := by
  intro h0
  have hc := coeff_reducedRamanujanTypePoly_even (k := k) (n := n) (j := 0) hk
  rw [h0, coeff_zero] at hc
  exact ramanujanTypeCoeff_ne_zero hn hk hc.symm

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly k n` has
exact degree `2 * k - 2`. -/
theorem natDegree_reducedRamanujanTypePoly {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (reducedRamanujanTypePoly k n).natDegree = 2 * k - 2 := by
  rw [reducedRamanujanTypePoly_eq_comp_sq, natDegree_comp, natDegree_halfRamanujanTypePoly hk hn,
    natDegree_X_pow, Nat.sub_mul, one_mul, Nat.mul_comm k 2]

/-- `Papers.«arxiv-2306.10283».reducedRamanujanTypePoly k n` is self-reciprocal for all
$k, n \in \mathbb{N}$. -/
theorem isSelfReciprocal_reducedRamanujanTypePoly (k n : ℕ) :
    (reducedRamanujanTypePoly k n).IsSelfReciprocal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [reducedRamanujanTypePoly_def]
  · rcases eq_or_ne n 1 with rfl | hn1
    · have h0 : reducedRamanujanTypePoly k 1 = 0 := by
        simp [reducedRamanujanTypePoly_def, ramanujanTypeCoeff_def]
      rw [h0]; exact isSelfReciprocal_zero
    · have hdeg : (reducedRamanujanTypePoly k n).natDegree = 2 * k - 2 := by
        have htop : (reducedRamanujanTypePoly k n).coeff (2 * k - 2) ≠ 0 := by
          have hc := coeff_reducedRamanujanTypePoly_even (k := k) (n := n) (j := 0) hk
          rw [mul_zero, Nat.sub_zero] at hc
          exact hc ▸ ramanujanTypeCoeff_zero_ne_zero_of_ne_one hk hn1
        refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
          (le_natDegree_of_ne_zero htop)
        rw [reducedRamanujanTypePoly_def, finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      rw [isSelfReciprocal_iff_coeff, hdeg]
      intro m hm
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr_lt : r < k := by omega
        have hsub_lt : k - 1 - r < k := by omega
        have hc1 := coeff_reducedRamanujanTypePoly_even (k := k) (n := n) (j := k - 1 - r) hsub_lt
        rw [show 2 * k - 2 - 2 * (k - 1 - r) = r + r by omega] at hc1
        have hc2 := coeff_reducedRamanujanTypePoly_even (k := k) (n := n) (j := r) hr_lt
        rw [show 2 * k - 2 - 2 * r = 2 * k - 2 - (r + r) by omega] at hc2
        rw [hc1, hc2, ramanujanTypeCoeff_sub hr_lt]
      · obtain ⟨s, hs⟩ : ∃ s : ℕ, 2 * k - 2 - (2 * r + 1) = 2 * s + 1 :=
          ⟨k - 2 - r, by omega⟩
        rw [coeff_reducedRamanujanTypePoly_odd, hs, coeff_reducedRamanujanTypePoly_odd]

private lemma coeff_ramanujanTypePoly_top {k n : ℕ} (hk : 1 ≤ k) :
    (ramanujanTypePoly k n).coeff (2 * k) =
      ramanujanTypeCoeff k n 0 * (n : ℝ) ^ (2 * k) := by
  rw [ramanujanTypePoly_eq_sum_range, finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      (C (ramanujanTypeCoeff k n j) * (C (n : ℝ) * X) ^ (2 * k - 2 * j)).coeff (2 * k) =
        if 2 * k = 2 * k - 2 * j then ramanujanTypeCoeff k n j * (n : ℝ) ^ (2 * k - 2 * j)
        else 0 := fun j ↦ by
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0]
  · rw [mul_zero, Nat.sub_zero, ite_eq_left rfl]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    exact ite_eq_right (by omega)
  · intro hnot
    exact absurd (Finset.mem_range.mpr hk) hnot

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».ramanujanTypePoly k n` is nonzero. -/
theorem ramanujanTypePoly_ne_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ramanujanTypePoly k n ≠ 0 := by
  intro h0
  have hc := coeff_ramanujanTypePoly_top (k := k) (n := n) hk
  rw [h0, coeff_zero] at hc
  have hne : ramanujanTypeCoeff k n 0 * (n : ℝ) ^ (2 * k) ≠ 0 :=
    mul_ne_zero (ramanujanTypeCoeff_ne_zero hn hk)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  exact hne hc.symm

/-- For $1 \le k$ and $2 \le n$, `Papers.«arxiv-2306.10283».ramanujanTypePoly k n` has exact
degree `2 * k`. -/
theorem natDegree_ramanujanTypePoly {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    (ramanujanTypePoly k n).natDegree = 2 * k := by
  have htop : (ramanujanTypePoly k n).coeff (2 * k) ≠ 0 := by
    rw [coeff_ramanujanTypePoly_top hk]
    exact mul_ne_zero (ramanujanTypeCoeff_ne_zero hn hk)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (le_natDegree_of_ne_zero htop)
  rw [ramanujanTypePoly_eq_sum_range, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
    ite_eq_right (by omega), mul_zero]

end ShiftedCoefficientsAndReducedPoly

section PreliminaryCriteriaAndErrata

/-- Lakatos's unit-circle root theorem for real self-reciprocal polynomials: if `p : ℝ[X]` is
nonzero, self-reciprocal of degree `k`, and satisfies
$\sum_{i=0}^k |a_i - a_k| \le |a_k|$, then every complex root `z` of `p` satisfies `‖z‖ = 1`. -/
theorem lakatos_unit_circle_roots {k : ℕ} {p : ℝ[X]} (hp : p.IsSelfReciprocal) (hp0 : p ≠ 0)
    (hdeg : p.natDegree = k)
    (hdom : ∑ i ∈ Finset.range (k + 1), |p.coeff i - p.coeff k| ≤ |p.coeff k|)
    {z : ℂ} (hz : p.aeval z = 0) : ‖z‖ = 1 := by
  subst hdeg
  rw [← leadingCoeff] at hdom
  exact hp.norm_eq_one_of_lakatos hp0 hdom hz

/-- Lakatos's strict unit-circle root simplicity theorem for real self-reciprocal polynomials:
if `p : ℝ[X]` is nonzero, self-reciprocal of degree `k`, and satisfies strict dominance
$\sum_{i=0}^k |a_i - a_k| < |a_k|$, then every complex root `z` of `p` lies on the unit circle and
has multiplicity `1`. -/
theorem lakatos_unit_circle_simple_roots {k : ℕ} {p : ℝ[X]} (hp : p.IsSelfReciprocal)
    (hp0 : p ≠ 0) (hdeg : p.natDegree = k)
    (hdom : ∑ i ∈ Finset.range (k + 1), |p.coeff i - p.coeff k| < |p.coeff k|)
    {z : ℂ} (hz : p.aeval z = 0) :
    ‖z‖ = 1 ∧ (p.map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 := by
  subst hdeg
  rw [← leadingCoeff] at hdom
  exact hp.norm_eq_one_and_rootMultiplicity_eq_one_of_lakatos_lt hp0 hdom hz

/-- Schinzel's unit-circle root theorem for self-inversive complex polynomials: if `p : ℂ[X]` is
nonzero, self-inversive of degree `k`, and satisfies
$\inf_{c, d \in \mathbb{C},\, |d| = 1} \sum_{j=0}^k |c a_j - d^{k-j} a_k| \le |a_k|$, then every
complex root `z` of `p` satisfies `‖z‖ = 1`. -/
theorem schinzel_selfInversive_unit_circle_roots {k : ℕ} {p : ℂ[X]} (hp : p.IsSelfInversive)
    (hp0 : p ≠ 0) (hdeg : p.natDegree = k)
    (hdom : sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
      r = ∑ j ∈ Finset.range (k + 1), ‖c * p.coeff j - d ^ (k - j) * p.coeff k‖} ≤ ‖p.coeff k‖)
    {z : ℂ} (hz : p.IsRoot z) : ‖z‖ = 1 := by
  subst hdeg
  have hinf : p.schinzelInf ≤ ‖p.leadingCoeff‖ := by
    rw [schinzelInf_def]
    simp_rw [schinzelSum_def, leadingCoeff]
    exact hdom
  exact hp.norm_eq_one_of_schinzelInf_le hp0 hinf hz

/-- Schinzel's strict unit-circle root simplicity theorem for self-inversive complex polynomials:
if `p : ℂ[X]` is nonzero, self-inversive of degree `k`, and satisfies strict dominance
$\inf_{c, d \in \mathbb{C},\, |d| = 1} \sum_{j=0}^k |c a_j - d^{k-j} a_k| < |a_k|$, then every
complex root `z` of `p` lies on the unit circle and has multiplicity `1`. -/
theorem schinzel_selfInversive_unit_circle_simple_roots {k : ℕ} {p : ℂ[X]}
    (hp : p.IsSelfInversive) (hp0 : p ≠ 0) (hdeg : p.natDegree = k)
    (hdom : sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
      r = ∑ j ∈ Finset.range (k + 1), ‖c * p.coeff j - d ^ (k - j) * p.coeff k‖} < ‖p.coeff k‖)
    {z : ℂ} (hz : p.IsRoot z) : ‖z‖ = 1 ∧ p.rootMultiplicity z = 1 := by
  subst hdeg
  have hinf : p.schinzelInf < ‖p.leadingCoeff‖ := by
    rw [schinzelInf_def]
    simp_rw [schinzelSum_def, leadingCoeff]
    exact hdom
  exact hp.norm_eq_one_and_rootMultiplicity_eq_one_of_schinzelInf_lt hp0 hinf hz

/-- Counterexample showing that Schinzel's dominance inequality fails for complex self-reciprocal
polynomials (`p.IsSelfReciprocal`, $a_j = a_{k-j}$) that are not self-inversive:
$p(X) = X^2 + (1 + \mathrm{i}/2) X + 1 \in \mathbb{C}[X]$ is nonzero of degree $2$, satisfies
$p.IsSelfReciprocal$ and strict Schinzel dominance $< \|a_2\|$, yet has complex roots and none of
its roots lie on the unit circle. -/
theorem erratum_thm2_2_complex_reciprocal_counterexample :
    let p : ℂ[X] := Polynomial.complexReciprocalCounterexample
    p = X ^ 2 + C (1 + Complex.I / 2) * X + 1 ∧
      p ≠ 0 ∧
      p.natDegree = 2 ∧
      p.IsSelfReciprocal ∧
      ¬ p.IsSelfInversive ∧
      sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
        r = ∑ j ∈ Finset.range 3, ‖c * p.coeff j - d ^ (2 - j) * p.coeff 2‖} < ‖p.coeff 2‖ ∧
      (∃ z : ℂ, p.IsRoot z ∧ ‖z‖ ≠ 1) ∧
      (∀ z : ℂ, p.IsRoot z → ‖z‖ ≠ 1) := by
  dsimp only
  set p : ℂ[X] := Polynomial.complexReciprocalCounterexample
  have hp_deg : p.natDegree = 2 := natDegree_complexReciprocalCounterexample
  have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hp_deg
  have hdom : sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
      r = ∑ j ∈ Finset.range 3, ‖c * p.coeff j - d ^ (2 - j) * p.coeff 2‖} < ‖p.coeff 2‖ := by
    have hlt := schinzelInf_lt_norm_leadingCoeff_complexReciprocalCounterexample
    rw [schinzelInf_def] at hlt
    simp_rw [schinzelSum_def, natDegree_complexReciprocalCounterexample,
      leadingCoeff_complexReciprocalCounterexample, ← coeff_complexReciprocalCounterexample_two]
      at hlt
    exact hlt
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root p
    (by rw [degree_eq_natDegree hp0, hp_deg]; decide)
  exact ⟨complexReciprocalCounterexample_def, hp0, hp_deg,
    isSelfReciprocal_complexReciprocalCounterexample,
    not_isSelfInversive_complexReciprocalCounterexample, hdom,
    ⟨z₀, hz₀, norm_ne_one_of_isRoot_complexReciprocalCounterexample z₀ hz₀⟩,
    norm_ne_one_of_isRoot_complexReciprocalCounterexample⟩

/-- Explicit refutation of the literal printed statement of Theorem 2.2 (`\label{thm4.2}`,
`main.tex` lines 219–230, `arXiv:2306.10283v1`) for complex polynomials satisfying
`p.IsSelfReciprocal` ($a_j = a_{k-j}$) without conjugation: even under strict Schinzel
dominance, not all complex roots need lie on the unit circle. -/
theorem erratum_thm2_2_refuted :
    (¬ ∀ (k : ℕ) (p : ℂ[X]), 1 ≤ k → p.IsSelfReciprocal → p ≠ 0 → p.natDegree = k →
      sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
        r = ∑ j ∈ Finset.range (k + 1), ‖c * p.coeff j - d ^ (k - j) * p.coeff k‖} ≤
        ‖p.coeff k‖ →
      ∀ z : ℂ, p.IsRoot z → ‖z‖ = 1) ∧
    (¬ ∀ (k : ℕ) (p : ℂ[X]), 1 ≤ k → p.IsSelfReciprocal → p ≠ 0 → p.natDegree = k →
      sInf {r : ℝ | ∃ c d : ℂ, ‖d‖ = 1 ∧
        r = ∑ j ∈ Finset.range (k + 1), ‖c * p.coeff j - d ^ (k - j) * p.coeff k‖} <
        ‖p.coeff k‖ →
      ∀ z : ℂ, p.IsRoot z → ‖z‖ = 1) := by
  obtain ⟨_, hp0, hpdeg, hp_rec, _, hdom, ⟨z₀, hz₀, hnorm⟩, _⟩ :=
    erratum_thm2_2_complex_reciprocal_counterexample
  exact ⟨fun h ↦ hnorm (h 2 Polynomial.complexReciprocalCounterexample (by decide) hp_rec hp0 hpdeg
    hdom.le z₀ hz₀),
    fun h ↦ hnorm (h 2 Polynomial.complexReciprocalCounterexample (by decide) hp_rec hp0 hpdeg
      hdom z₀ hz₀)⟩

/-- Two-sided Abramowitz–Stegun bounds for even-indexed Bernoulli numbers ($1 \le n$):
$\frac{2(2n)!}{(2\pi)^{2n}} < |B_{2n}| < \frac{2(2n)!}{(2\pi)^{2n}(1 - 2^{1-2n})}$. -/
theorem bernoulli_even_abs_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) < |(_root_.bernoulli (2 * n) : ℝ)| ∧
      |(_root_.bernoulli (2 * n) : ℝ)| <
        2 * ((2 * n)! : ℝ) / ((2 * Real.pi) ^ (2 * n) * (1 - (2 : ℝ) ^ (1 - (2 * (n : ℤ))))) :=
  ⟨Bernoulli.two_mul_factorial_div_two_pi_pow_lt_abs_bernoulli hn,
    Bernoulli.abs_bernoulli_lt_two_mul_factorial_div_two_pi_pow_mul hn⟩

/-- Repaired Dilcher binomial convolution identity for real Bernoulli polynomial functions
(`bernoulliFun`) for $1 \le m$ and $a, b \in \mathbb{R}$:
$\sum_{j=0}^m \binom{m}{j} B_j(a) B_{m-j}(b) =
m(a + b - 1) B_{m-1}(a + b) - (m - 1) B_m(a + b)$. -/
theorem dilcher_bernoulli_convolution_repaired {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) :
    ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * bernoulliFun j a * bernoulliFun (m - j) b =
      (m : ℝ) * (a + b - 1) * bernoulliFun (m - 1) (a + b) -
        ((m : ℝ) - 1) * bernoulliFun m (a + b) :=
  bernoulliFun_dilcher_convolution hm a b

/-- Repaired Dilcher binomial convolution identity for `Polynomial.bernoulli` over any commutative
$\mathbb{Q}$-algebra $R$ for $1 \le m$ and $a, b \in R$. -/
theorem aeval_dilcher_bernoulli_convolution_repaired {R : Type*} [CommRing R] [Algebra ℚ R]
    {m : ℕ} (hm : 1 ≤ m) (a b : R) :
    ∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * aeval a (Polynomial.bernoulli j) *
          aeval b (Polynomial.bernoulli (m - j)) =
      (m : R) * (a + b - 1) * aeval (a + b) (Polynomial.bernoulli (m - 1)) -
        ((m : R) - 1) * aeval (a + b) (Polynomial.bernoulli m) :=
  Polynomial.aeval_dilcher_bernoulli_convolution hm a b

/-- Counterexample witnessing that replacing $(a + b - 1)$ by $(a + b + 1)$ in Dilcher's Bernoulli
polynomial convolution fails both at $(m, a, b) = (1, 0, 0)$ and at $(m, a, b) = (2, 0, 0)$. -/
theorem erratum_lemma2_4_sign_counterexample :
    (∑ j ∈ Finset.range (1 + 1),
        ((1 : ℕ).choose j : ℝ) * bernoulliFun j 0 * bernoulliFun (1 - j) 0 ≠
      ((1 : ℕ) : ℝ) * ((0 : ℝ) + 0 + 1) * bernoulliFun (1 - 1) ((0 : ℝ) + 0) -
        (((1 : ℕ) : ℝ) - 1) * bernoulliFun 1 ((0 : ℝ) + 0)) ∧
    (∑ j ∈ Finset.range (2 + 1),
        ((2 : ℕ).choose j : ℝ) * bernoulliFun j 0 * bernoulliFun (2 - j) 0 ≠
      ((2 : ℕ) : ℝ) * ((0 : ℝ) + 0 + 1) * bernoulliFun (2 - 1) ((0 : ℝ) + 0) -
        (((2 : ℕ) : ℝ) - 1) * bernoulliFun 2 ((0 : ℝ) + 0)) := by
  refine ⟨?_, ?_⟩
  · rw [dilcher_bernoulli_convolution_repaired le_rfl 0 0]
    simp only [Nat.sub_self, add_zero, bernoulliFun_eval_zero, _root_.bernoulli_zero]
    norm_num
  · rw [dilcher_bernoulli_convolution_repaired (by decide : 1 ≤ 2) 0 0]
    simp only [show 2 - 1 = 1 by rfl, add_zero, bernoulliFun_eval_zero, _root_.bernoulli_one,
      bernoulli_two]
    norm_num

/-- Explicit refutation of the literal printed identity of Lemma 2.4 (`\label{lemma1.1}`,
`main.tex` lines 241–246, `arXiv:2306.10283v1`) with $(a + b + 1)$ in place of $(a + b - 1)$. -/
theorem erratum_lemma2_4_refuted :
    ¬ (∀ (m : ℕ) (a b : ℝ), 1 ≤ m →
      ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * bernoulliFun j a * bernoulliFun (m - j) b =
        (m : ℝ) * (a + b + 1) * bernoulliFun (m - 1) (a + b) -
          ((m : ℝ) - 1) * bernoulliFun m (a + b)) := by
  intro h
  exact erratum_lemma2_4_sign_counterexample.1 (h 1 0 0 le_rfl)

end PreliminaryCriteriaAndErrata

end Papers.arxiv_2306_10283
