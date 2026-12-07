# Polynomization of the Bessenrodt--Ono Type Inequalities for $A$-Partition Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below are to the compiled LaTeX source
`Polynomization_A_partiiton.tex` (`arXiv:2308.07698`, dated
2023-08-15).

### 1. Theorem 4.1: Typographical Threshold `a + b > 1` / `a + b = 1`

- **Source location**: Section 4, Theorem 4.1, lines 829--840 of
  `Polynomization_A_partiiton.tex`.
- **Note**: Under the paper's standing convention $\mathbb{N} = \{1, 2, 3, \dots\}$
  (positive integers, Section 2, line 354), the displayed statement of Theorem 4.1 reads:
  > "... the inequality $f_{A, a}(5) f_{A, b}(5) > f_{A, a+b}(5)$ holds for all $a, b \in \mathbb{N}$
  > with $a + b > 1$. For $a + b = 1$, we have that $f_{A, 1}(5) f_{A, 1}(5) \ge f_{A, 2}(5)$ with
  > the equality whenever $2$ occurs exactly two times in $A$."

  Since every pair $a, b \in \mathbb{N}$ satisfies $a + b \ge 2 > 1$, the strict-inequality
  condition $a + b > 1$ includes $(a, b) = (1, 1)$ while $a + b = 1$ has no solutions in
  positive integers. Yet for any multiset $A$ satisfying the hypotheses of Theorem 4.1 in which $2$
  occurs twice (so $f_{A, 1}(x) = x$ and $f_{A, 2}(x) = \frac{1}{2} x (x + 5)$), evaluating at
  $a = b = 1$ and $x = 5$ gives equality $f_{A, 1}(5)^2 = 25 = f_{A, 2}(5)$ rather than strict
  inequality. The intended thresholds—as stated in Theorem 1.4 (`\label{th:multiset}`, lines
  320--323) and Section 1 eq. `(1.2)` (line 173), and as used in the proof of Theorem 4.1 itself
  (lines 842 and 867)—are $a + b > 2$ (equivalently $(a, b) \ne (1, 1)$) for the strict inequality
  and $a + b = 2$ (i.e. $a = b = 1$) for the weak inequality.
- **Lean counterexample**: `Papers.arxiv_2308_07698.thm4_1_literal_counterexample` in
  `Papers/arxiv_2308_07698/MultisetInequality.lean` instantiates the canonical plane-partition
  multiplicity sequence $A_{IV}$ (`id : ℕ → ℕ`) and verifies `id 1 = 1`, `∀ j, 1 ≤ j → id j ≤ j`,
  `1 ≤ 1`, `1 < 1 + 1`, and
  `(weightedPartitionPoly id (1 + 1)).eval 5 = (weightedPartitionPoly id 1).eval 5 * (weightedPartitionPoly id 1).eval 5 = 25`.
- **Amended formalization**: `Papers.arxiv_2308_07698.thm4_1` formalizes the intended sharp
  statement, proving strict inequality for all $a, b \ge 1$ with $(a, b) \ne (1, 1)$ and the weak
  inequality (with equality when $\alpha(2) = 2$) at $(a, b) = (1, 1)$.

## Source & Attribution

- **Title**: *Polynomization of the Bessenrodt--Ono type inequalities for A-partition functions*
- **Author(s)**: Krystian Gajdzica, Bernhard Heim, Markus Neuhauser
- **Copyright**: Copyright © 2023 Krystian Gajdzica, Bernhard Heim, Markus Neuhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07698 (`arXiv:2308.07698v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Krystian Gajdzica, Bernhard Heim, and Markus Neuhauser, *"Polynomization
of the Bessenrodt--Ono type inequalities for $A$-partition functions"* (`arXiv:2308.07698`, dated
2023-08-15, source `Polynomization_A_partiiton.tex`). All proofs are
checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Covered content (all original results of Sections 1--4):**
- Generating series, formal logarithm, plethystic exponential Euler product, recurrence and
  derivative identities, combinatorial evaluations $f_{\alpha, n}(k) = p_{k\alpha}(n)$, scaling,
  nonnegativity, exact degrees, and monotonicity of $f_{\alpha, n}(x)$ and $f_{\alpha, n}'(x)$ for
  $x \ge 1$.
- Singleton and constant-one specializations ($A_I = \{1\}$, $A_{II}$), rising-factorial / Stirling
  / binomial formulas, lower-bound comparisons, and Table 1 exact polynomials.
- The $3$-colored and real $x \ge 3$ Bessenrodt--Ono inequalities for arbitrary sets
  $A \subseteq \mathbb{N}$ with $1 \in A$ (including the $1 \le a, b \le 14$ base range, $3$- and
  $m$-colored multiset corollaries, $A_{III} = \mathbb{N}$, and $k$-regular partitions).
- Table 2 exact polynomials, the $5$-colored and real $x \ge 5$ Bessenrodt--Ono inequalities for
  multisets $A$ with $\alpha(1) = 1$ and $\alpha(j) \le j$ (with the index condition of Theorem 4.1
  repaired as documented in `## Formalization Notes`), and the plane partition specialization $A_{IV}$.

**Boundary / omitted items:**
- Two external historical theorems cited for background motivation in Section 1 (`\label{thm0.1}` of
  Bessenrodt--Ono [BO] and `\label{thm0.2}` of Heim--Neuhauser--Tröger [HN6]) and the comparative
  threshold formula cited from Gajdzica [KG2] in Remark 3.6 are not formalized and are not used by
  any proof in this formalization.
- Uncompiled `\iffalse ... \fi` blocks in `Polynomization_A_partiiton.tex` (lines 330--338,
  396--431, 515--525, and 960--1081) are outside the compiled manuscript and are excluded.

## Module & Source Correspondence

| Source Reference | Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1, eq. `(1.1)` | Partition polynomials, formal log, plethystic exponential & Euler product | `Polynomization.lean` | `weightedPartitionPoly`, `weightedPartitionPolySeries_eq_plethysticExp`, `hasProd_weightedPartitionPolySeries` |
| Sec. 1, eq. `(1.3)` | Multiplicity scaling $f_{B, n}(x) = f_{A, n}(mx)$ | `Polynomization.lean` | `weightedPartitionPoly_scale` |
| Sec. 2, Prop. 2.1, eqs. `(2.1)`--`(2.2)` | Recurrence and derivative recurrence; evaluations $f_{\alpha, n}(k) = p_{k\alpha}(n)$ | `Polynomization.lean` | `weightedPartitionPoly_succ`, `natCast_mul_weightedPartitionPoly_eq_sum_Icc`, `derivative_weightedPartitionPoly`, `weightedPartitionPoly_eval_natCast` |
| Sec. 2, Thm. 2.2 | Monotonicity of $f_{A, n}(x)$ and $f'_{A, n}(x)$ for $x \ge 1$ | `Polynomization.lean` | `deltaPoly`, `thm1_1` |
| Sec. 3, Lem. 3.1 & Cor. 3.2 | Singleton $A_I = \{1\}$ (Pochhammer / Stirling / binomial), lower bound & $A_{II}$ | `Polynomization.lean` | `singletonOne`, `lemma0_eq_ascPochhammer`, `lemma0_eq_choose`, `lemma0_eq_sum_stirlingFirst`, `lemma0_le`, `constOneMult`, `cor_A_II` |
| Secs. 3--4 divisor bounds | $\sigma_1(n) \le n(1 + \log n)$ and $\sigma_2(n) \le n(2n - 1)$ | `Polynomization.lean` | `sigma_one_le_mul_one_add_log`, `sigma_two_le_mul_two_mul_sub_one` |
| Sec. 3, Table 1 | Exact polynomials for $A = \{1, 2, 3, 4, 5\}$, $1 \le n \le 7$ | `SetInequality.lean` | `table1Weight`, `table1_poly_eq` |
| Sec. 3, Thm. 3.3 & Lem. 3.4 | $3$-colored Bessenrodt--Ono inequality for sets ($1 \in A$) and small cases $a, b \le 14$ | `SetInequality.lean` | `thm2_1`, `lemma1_small_cases` |
| Sec. 3, Cor. 3.5 | $3$-colored multiset Bessenrodt--Ono inequality | `SetInequality.lean` | `cor3_5` |
| Sec. 1 / 3, Thm. 1.3 | Main set inequality $f_{A, a}(x) f_{A, b}(x) > f_{A, a+b}(x)$ for $x \ge 3$ | `SetInequality.lean` | `th_set` |
| Sec. 3, Cor. 3.7, Rem. 3.8, Cor. 3.9 | $A_{III} = \mathbb{N}$, $k$-regular partitions, and $m$-colored multisets ($m > 3$) | `SetInequality.lean` | `cor_A_III`, `cor_k_regular`, `cor3_9` |
| Sec. 4, Table 2 | Exact polynomials for $A = \{1, 2, 2, 3, 5, 5, 5\}$, $1 \le n \le 7$ | `MultisetInequality.lean` | `table2Weight`, `table2_poly_eq` |
| Sec. 4, Thm. 4.1 | $5$-colored inequality for multisets ($\mu(j) \le j$); index repair & $(1, 1)$ witness | `MultisetInequality.lean` | `thm4_1`, `thm4_1_literal_counterexample` |
| Sec. 1 / 4, Thm. 1.4 | Main multiset inequality for $x \ge 5$ and plane partitions $A_{IV}$ | `MultisetInequality.lean` | `th_multiset`, `cor_A_IV` |
