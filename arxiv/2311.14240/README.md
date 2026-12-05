# Involutary Permutations over Finite Fields Given by Trinomials and Quadrinomials (`arXiv:2311.14240v1`)

## Formalization Notes

The notes below record four minor boundary conditions and typographical misprints in Anitha G and P Vanchinathan, *Involutary pemutations over finite fields given by trinomials and quadrinomials* (`arXiv:2311.14240v1`, `main.tex`).

### 1. Boundary Condition $m \ge 2$ in Theorems 4 and 5

- **Source location**: `arXiv:2311.14240v1`, Section 4, Theorems 4 and 5 (`main.tex`, lines 317–364).
- **Note**: The statements allow any positive divisor $d$ of $q - 1$ with $q - 1 = d m$, including $d = q - 1$ ($m = 1$). When $m = 1$ and $i = d - 1$, the exponent $(d - i)m - 1$ equals $0$, so $h_1(0) = -1$ and $h_2(0) = 1$ are nonzero in odd characteristic, and neither polynomial is an involution.
- **Counterexample**: Over $\mathbf{F}_3$ ($q = 3$, $d = 2$, $m = 1$), $h_1(X) = X^2 + X - 1$ satisfies $h_1(0) = 2$ and $h_1(h_1(0)) = h_1(2) = 2 \neq 0$, while $h_2(X) = -X^2 + X + 1$ satisfies $h_2(0) = 1 = h_2(1)$. Formalized in `not_isInvolutivePoly_dualInvolutionPoly1_zmod3` and `not_isInvolutivePoly_dualInvolutionPoly2_zmod3` in [Errata.lean](Papers/arxiv_2311_14240/Errata.lean).
- **Formalized statement**: Adding the hypothesis `2 ≤ m` (equivalently $d < q - 1$) ensures $(d - i)m - 1 \ge 1$ for all $0 \le i < d$, so $h_1(0) = h_2(0) = 0$ and both polynomials are involutions. Proved in `isInvolutivePoly_dualInvolutionPoly1` and `isInvolutivePoly_dualInvolutionPoly2` in [GeneralOrderInvolutions.lean](Papers/arxiv_2311_14240/GeneralOrderInvolutions.lean).

### 2. Exponent Misprint in Section 4, Example 4.1 ($11x^{22}$ instead of $11x^{12}$)

- **Source location**: `arXiv:2311.14240v1`, Section 4, Example 4.1 (`main.tex`, line 392).
- **Note**: For $q = 2m + 1$ ($d = 2$, $m = (q - 1)/2$), Theorem 4 yields $h_1(X) = (m + 1)X^{2m - 1} + m X^{m + 1} + (m + 1)X^{m - 1} + (m + 1)X$ (since $-m \equiv m + 1 \pmod q$). For $q = 23$ and $m = 11$, this gives $12x^{21} + 11x^{12} + 12x^{10} + 12x$ over $\mathbf{F}_{23}$. Line 392 prints $12x^{21} + 11x^{22} + 12x^{10} + 12x$, replacing $11x^{12}$ by $11x^{22}$.
- **Counterexample**: Over $\mathbf{F}_{23}$, the printed polynomial $12x^{21} + 11x^{22} + 12x^{10} + 12x$ evaluates to $1$ at both $x = 1$ and $x = 2$, so it is not injective. Formalized in `not_isInvolutivePoly_example4_1_printed_zmod23` in [Errata.lean](Papers/arxiv_2311_14240/Errata.lean).
- **Formalized statement**: With $11x^{12}$ (from $m x^{m + 1}$ at $m = 11$), `dualInvolutionPoly1 (ZMod 23) 11 2` equals $12x^{21} + 11x^{12} + 12x^{10} + 12x$ and is an involution over $\mathbf{F}_{23}$. Proved in `example4_1_dualInvolutionPoly1` in [GeneralOrderInvolutions.lean](Papers/arxiv_2311_14240/GeneralOrderInvolutions.lean).

### 3. Boundary Condition $k \ge 2$ in Theorem 6

- **Source location**: `arXiv:2311.14240v1`, Section 4, Theorem 6 (`main.tex`, lines 411–413).
- **Note**: Theorem 6 sets $n = 2k$ without requiring $k \ge 2$. When $k = 1$, $m = 1$, $n = 2$, and $t = 1$, the exponent $t m - 1$ equals $0$, so $f_1(0) = \frac{1}{2} \neq 0$.
- **Counterexample**: Over $\mathbf{F}_3$ ($q = 3$, $m = 1$, $n = 2$, $k = 1$, $t = 1$), $f_1(X) = 2(X - X^2 + 1 + X)$ satisfies $f_1(0) = 2$ and $f_1(f_1(0)) = f_1(2) = 2 \neq 0$. Formalized in `not_isInvolutivePoly_restrictedQuadrinomial1_zmod3` in [Errata.lean](Papers/arxiv_2311_14240/Errata.lean).
- **Formalized statement**: Adding `2 ≤ k` (alongside `1 ≤ t`) ensures $t m \ge 2$, hence $t m - 1 \ge 1$ and $f_1(0) = 0$. Proved in `isInvolutivePoly_restrictedQuadrinomial1` in [RestrictedCoeffQuadrinomials.lean](Papers/arxiv_2311_14240/RestrictedCoeffQuadrinomials.lean).

### 4. Boundary Condition $k \ge 3$ and Sign Misprint in Theorem 7

- **Source location**: `arXiv:2311.14240v1`, Section 4, Theorem 7 (`main.tex`, lines 470–483, specifically line 477).
- **Note**:
  1. For $k < 3$, the four congruence classes $m \equiv \pm 1, \pm 2 \pmod k$ degenerate and $(k - 2)m - 1$ is negative for $k = 1$.
  2. In the second branch $m \equiv 1 \pmod k$ (line 477), `main.tex` prints $\frac{1}{2}(-x^{(k+2)m - 1} + x^{km + 1} - x^{2m - 1} + x)$ with a minus sign on $x^{2m - 1}$. Because $x^{km} = (-1)^j$ for $x = g^{ni + mj}$, when $j$ is odd the four terms cancel pairwise to give $0$ rather than $g^{-ni + mj}$.
- **Counterexample**: Over $\mathbf{F}_{11}$ ($q = 11$, $m = 1$, $n = 10$, $k = 5$, where $m \equiv 1 \pmod 5$), the printed polynomial $\frac{1}{2}(-x^6 + x^6 - x + x)$ vanishes identically on $\mathbf{F}_{11}$, mapping both $0$ and $2$ to $0$. Formalized in `not_isInvolutivePoly_restrictedQuadrinomial2PosOne_printed_zmod11` in [Errata.lean](Papers/arxiv_2311_14240/Errata.lean).
- **Formalized statement**: Requiring `3 ≤ k` and replacing $-x^{2m - 1}$ with $+x^{2m - 1}$ in the $m \equiv 1 \pmod k$ branch yields an involution for all four congruence classes. Proved in `isInvolutivePoly_restrictedQuadrinomial2NegOne`, `isInvolutivePoly_restrictedQuadrinomial2PosOne`, `isInvolutivePoly_restrictedQuadrinomial2PosTwo`, and `isInvolutivePoly_restrictedQuadrinomial2NegTwo` in [RestrictedCoeffQuadrinomials.lean](Papers/arxiv_2311_14240/RestrictedCoeffQuadrinomials.lean).

## Source & Attribution

- **Title**: *Involutary pemutations over finite fields given by trinomials and quadrinomials*
- **Author(s)**: Anitha G, P Vanchinathan
- **Copyright**: Copyright © 2023 Anitha G, P Vanchinathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.14240v1 (`arXiv:2311.14240v1`, submitted 2023-11-24); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the complete compiled mathematical content of Anitha G and P Vanchinathan, *Involutary pemutations over finite fields given by trinomials and quadrinomials* (`arXiv:2311.14240v1`), including Sections 1–4 and the Appendix. All theorems, propositions, examples, cycle-type remarks, and counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2311_14240`.

Four minor edge-case omissions and typographical misprints in `arXiv:2311.14240v1` (boundary conditions $m \ge 2$ in Theorems 4 and 5, $k \ge 2$ in Theorem 6, and $k \ge 3$ in Theorem 7, an exponent typo in Section 4, Example 4.1, and a sign typo on $x^{2m - 1}$ in the second branch of Theorem 7) are documented with compiling Lean 4 counterexamples in [Errata.lean](Papers/arxiv_2311_14240/Errata.lean) and `## Formalization Notes`, and their sharp amended statements are proved in [GeneralOrderInvolutions.lean](Papers/arxiv_2311_14240/GeneralOrderInvolutions.lean) and [RestrictedCoeffQuadrinomials.lean](Papers/arxiv_2311_14240/RestrictedCoeffQuadrinomials.lean).

## Module Structure

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root Export | [Papers/arxiv_2311_14240.lean](Papers/arxiv_2311_14240/) | Re-exports all modules below |
| Section 1 (Introduction & Preliminaries) | [Basic.lean](Papers/arxiv_2311_14240/Basic.lean) | `IsInvolutivePoly`, `IsInvolutivePoly.isPermutation`, `IsInvolutivePoly.toPerm`, `cycleType_of_involutive`, `IsGenerator`, `IsGenerator.exists_four_mul_add_rem` |
| Sections 1–2, Theorem 1 | [FixedPointFreeInvolutions.lean](Papers/arxiv_2311_14240/FixedPointFreeInvolutions.lean) | `involutionTrinomial`, `isInvolutivePoly_involutionTrinomial`, `isPermutation_involutionTrinomial`, `fixedPoint_involutionTrinomial_iff`, `injOn_involutionTrinomial` |
| Sections 1–2, Theorem 2 | [FixedPointFreeInvolutions.lean](Papers/arxiv_2311_14240/FixedPointFreeInvolutions.lean) | `involutionQuadrinomial1`, `isInvolutivePoly_involutionQuadrinomial1`, `isPermutation_involutionQuadrinomial1`, `fixedPoint_involutionQuadrinomial1_iff`, `injOn_involutionQuadrinomial1` |
| Sections 1 & 3, Theorem 3 (Cases (a) & (b)) & Cycle-Type Remark | [MoreFixedPointInvolutions.lean](Papers/arxiv_2311_14240/MoreFixedPointInvolutions.lean) | `involutionQuadrinomial2A`, `isInvolutivePoly_involutionQuadrinomial2A`, `natCard_fixedPoints_involutionQuadrinomial2A`, `cycleType_involutionQuadrinomial2A`, `involutionQuadrinomial2B`, `isInvolutivePoly_involutionQuadrinomial2B`, `natCard_fixedPoints_involutionQuadrinomial2B`, `cycleType_involutionQuadrinomial2B` |
| Section 4, Theorems 4 & 5, Reciprocal Duality & Examples 4.1–4.2 | [GeneralOrderInvolutions.lean](Papers/arxiv_2311_14240/GeneralOrderInvolutions.lean) | `dualInvolutionPoly1`, `isInvolutivePoly_dualInvolutionPoly1`, `dualInvolutionPoly2`, `isInvolutivePoly_dualInvolutionPoly2`, `eval_dualInvolutionPoly2_eq_pow_mul_eval_dualInvolutionPoly1_inv`, `example4_1_dualInvolutionPoly1`, `example4_1_dualInvolutionPoly2`, `example4_2_dualInvolutionPoly1`, `example4_2_dualInvolutionPoly2` |
| Section 4, Theorems 6 & 7 & Cycle-Type Remark | [RestrictedCoeffQuadrinomials.lean](Papers/arxiv_2311_14240/RestrictedCoeffQuadrinomials.lean) | `restrictedQuadrinomial1`, `isInvolutivePoly_restrictedQuadrinomial1`, `cycleType_restrictedQuadrinomial1`, `restrictedQuadrinomial2NegOne`, `restrictedQuadrinomial2PosOne`, `restrictedQuadrinomial2PosTwo`, `restrictedQuadrinomial2NegTwo`, `isInvolutivePoly_restrictedQuadrinomial2*`, `cycleType_restrictedQuadrinomial2*` |
| Appendix (40 Examples over $\mathbf{F}_{41}$) | [Appendix.lean](Papers/arxiv_2311_14240/Appendix.lean) | `g41`, `isGenerator_g41`, `appendixTheorem1Coeffs`, `appendixTheorem2Coeffs`, `appendixTheorem3ACoeffs`, `appendixTheorem3BCoeffs`, `involutionTrinomial_g41_eq_appendix`, `involutionQuadrinomial1_g41_eq_appendix`, `involutionQuadrinomial2A_g41_eq_appendix`, `involutionQuadrinomial2B_g41_eq_appendix`, `forall_appendixTheorem*_involutive` |
| Formalization Notes Counterexamples | [Errata.lean](Papers/arxiv_2311_14240/Errata.lean) | `not_isInvolutivePoly_dualInvolutionPoly1_zmod3`, `not_isInvolutivePoly_dualInvolutionPoly2_zmod3`, `not_isInvolutivePoly_example4_1_printed_zmod23`, `not_isInvolutivePoly_restrictedQuadrinomial1_zmod3`, `not_isInvolutivePoly_restrictedQuadrinomial2PosOne_printed_zmod11` |
