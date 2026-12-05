module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anitha G, P Vanchinathan, "Involutary
   pemutations over finite fields given by trinomials and quadrinomials", arXiv:2311.14240v1,
   https://arxiv.org/abs/2311.14240v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14240.GeneralOrderInvolutions
public import Papers.arxiv_2311_14240.RestrictedCoeffQuadrinomials

import Mathlib.Data.ZMod.Basic

/-!
# Concrete Counterexamples for Source Discrepancies in `arXiv:2311.14240v1`

This module formalizes explicit finite-field counterexamples demonstrating the four errata
identified in `main.tex` (recorded in
`README.md#formalization-notes`):

1. **Theorems `\label{t5}` & `\label{t6}` at $m = 1, d = q - 1$ (lines 317–364)**:
   Over $\mathbf{F}_3$ ($q = 3, m = 1, d = 2$), $(d - i)m - 1 = 0$ when $i = d - 1 = 1$, so
   $h_1(0) = -1 = 2 \neq 0$ and $h_1(h_1(0)) = 2 \neq 0$, while $h_2(0) = 1 = h_2(1)$.
2. **Example 4.1 for $q = 23, m = 11$ (line 392)**:
   `main.tex` prints $12x^{21} + 11x^{22} + 12x^{10} + 12x$ (exponent $22$ instead of $m + 1 = 12$),
   which evaluates to $1$ at both $x = 1$ and $x = 2$ in $\mathbf{F}_{23}$ and is not an involution.
3. **Theorem `\label{t7}` at $m = 1, n = 2, k = 1, t = 1$ (lines 411–413)**:
   Over $\mathbf{F}_3$, $t m - 1 = 0$, giving $f_1(0) = 2$ and $f_1(f_1(0)) = 2 \neq 0$.
4. **Theorem `\label{t8}` Branch 2 ($m \equiv 1 \pmod k$) sign on $x^{2m - 1}$ (line 477)**:
   Over $\mathbf{F}_{11}$ ($m = 1, n = 10, k = 5$), the printed polynomial
   $\frac{1}{2}(-x^6 + x^6 - x + x)$ vanishes identically on $\mathbf{F}_{11}$, mapping both
   $0$ and $2$ to $0$.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2311_14240

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma two_inv_zmod3 : (2 : ZMod 3)⁻¹ = 2 :=
  inv_eq_of_mul_eq_one_right (by decide)

/-- **Erratum 1a (`\label{t5}`, lines 317–347)**: When $m = 1, d = 2$ over $\mathbf{F}_3$,
`dualInvolutionPoly1 (ZMod 3) 1 2` satisfies $h_1(0) = 2$ and $h_1(h_1(0)) = 2 \neq 0$, so it is
not an involution. -/
theorem not_isInvolutivePoly_dualInvolutionPoly1_zmod3 :
    ¬ IsInvolutivePoly (dualInvolutionPoly1 (ZMod 3) 1 2) := by
  intro hinv
  have h0 : (dualInvolutionPoly1 (ZMod 3) 1 2).eval 0 = 2 := by
    rw [dualInvolutionPoly1_def]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, eval_sub, eval_pow]
    decide
  have h2 : (dualInvolutionPoly1 (ZMod 3) 1 2).eval 2 = 2 := by
    rw [dualInvolutionPoly1_def]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, eval_sub, eval_pow]
    decide
  have hcontra := hinv 0
  dsimp only at hcontra
  rw [h0, h2] at hcontra
  exact absurd hcontra (by decide)

/-- **Erratum 1b (`\label{t6}`, lines 349–364)**: When $m = 1, d = 2$ over $\mathbf{F}_3$,
`dualInvolutionPoly2 (ZMod 3) 1 2` maps both $0$ and $1$ to $1$, so it is neither an involution
nor a permutation polynomial. -/
theorem not_isInvolutivePoly_dualInvolutionPoly2_zmod3 :
    ¬ IsInvolutivePoly (dualInvolutionPoly2 (ZMod 3) 1 2) := by
  intro hinv
  have h0 : (dualInvolutionPoly2 (ZMod 3) 1 2).eval 0 = 1 := by
    rw [dualInvolutionPoly2_def]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, eval_sub, eval_pow]
    decide
  have h1 : (dualInvolutionPoly2 (ZMod 3) 1 2).eval 1 = 1 := by
    rw [dualInvolutionPoly2_def]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, eval_sub, eval_pow]
    decide
  have hcontra := hinv 0
  dsimp only at hcontra
  rw [h0, h1] at hcontra
  exact absurd hcontra (by decide)

/-- **Erratum 2 (Example 4.1, line 392)**: The printed polynomial
$12X^{21} + 11X^{22} + 12X^{10} + 12X$ over $\mathbf{F}_{23}$ evaluates to $1$ at both $1$ and $2$,
so it is not an involution (whereas replacing $11X^{22}$ by $11X^{12}$ yields an involution by
`example4_1_dualInvolutionPoly1`). -/
theorem not_isInvolutivePoly_example4_1_printed_zmod23 :
    ¬ IsInvolutivePoly
      (12 * X ^ 21 + 11 * X ^ 22 + 12 * X ^ 10 + 12 * X : (ZMod 23)[X]) := by
  intro hinv
  have h1 :
      (12 * X ^ 21 + 11 * X ^ 22 + 12 * X ^ 10 + 12 * X : (ZMod 23)[X]).eval 1 = 1 := by
    simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
    decide
  have h2 :
      (12 * X ^ 21 + 11 * X ^ 22 + 12 * X ^ 10 + 12 * X : (ZMod 23)[X]).eval 2 = 1 := by
    simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
    decide
  have hcontra := hinv 2
  dsimp only at hcontra
  rw [h2, h1] at hcontra
  exact absurd hcontra (by decide)

/-- **Erratum 3 (`\label{t7}`, line 412)**: When $m = 1, n = 2, k = 1, t = 1$ over $\mathbf{F}_3$,
`restrictedQuadrinomial1 (ZMod 3) 1 1 1` satisfies $f_1(0) = 2$ and $f_1(f_1(0)) = 2 \neq 0$, so
it is not an involution without $k \ge 2$. -/
theorem not_isInvolutivePoly_restrictedQuadrinomial1_zmod3 :
    ¬ IsInvolutivePoly (restrictedQuadrinomial1 (ZMod 3) 1 1 1) := by
  intro hinv
  have h0 : (restrictedQuadrinomial1 (ZMod 3) 1 1 1).eval 0 = 2 := by
    rw [restrictedQuadrinomial1_def, two_inv_zmod3]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X]
    decide
  have h2 : (restrictedQuadrinomial1 (ZMod 3) 1 1 1).eval 2 = 2 := by
    rw [restrictedQuadrinomial1_def, two_inv_zmod3]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X]
    decide
  have hcontra := hinv 0
  dsimp only at hcontra
  rw [h0, h2] at hcontra
  exact absurd hcontra (by decide)

/-- **Erratum 4 (`\label{t8}`, Branch 2, line 477)**: With the printed minus sign on $X^{2m - 1}$,
the polynomial $\frac{1}{2}(-X^{(k + 2)m - 1} + X^{km + 1} - X^{2m - 1} + X)$ over
$\mathbf{F}_{11}$ ($m = 1, n = 10, k = 5$) maps both $0$ and $2$ to $0$, so it is not an
involution. -/
theorem not_isInvolutivePoly_restrictedQuadrinomial2PosOne_printed_zmod11 :
    ¬ IsInvolutivePoly
      (C (2 : ZMod 11)⁻¹ * (-X ^ ((5 + 2) * 1 - 1) + X ^ (5 * 1 + 1) - X ^ (2 * 1 - 1) + X)) := by
  intro hinv
  have h0 :
      (C (2 : ZMod 11)⁻¹ *
        (-X ^ ((5 + 2) * 1 - 1) + X ^ (5 * 1 + 1) - X ^ (2 * 1 - 1) + X)).eval 0 = 0 := by
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_neg, eval_pow, eval_X]
    decide
  have h2 :
      (C (2 : ZMod 11)⁻¹ *
        (-X ^ ((5 + 2) * 1 - 1) + X ^ (5 * 1 + 1) - X ^ (2 * 1 - 1) + X)).eval 2 = 0 := by
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_neg, eval_pow, eval_X]
    decide
  have hcontra := hinv 2
  dsimp only at hcontra
  rw [h2, h0] at hcontra
  exact absurd hcontra (by decide)

end Papers.arxiv_2311_14240
