# Decomposition of Beatty and Complementary Sequences (`arXiv:2305.15361v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Geremias Polanco, *"Decomposition of Beatty and Complementary Sequences"* (`arXiv:2305.15361v1`).

## Source & Attribution

- **Title**: *Decomposition of Beatty and Complementary Sequences*
- **Author(s)**: Geremias Polanco
- **Copyright**: Copyright © 2023 Geremias Polanco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15361 (`arXiv:2305.15361v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, remarks, and worked examples from Sections 1–4 of `arXiv:2305.15361v1` are formalized and verified under standard Lean axioms, with zero `sorry`s and zero custom or megatheorem axioms.

- **Canonical Carriers**: Beatty sequences (`Beatty.natSeq`), complementary Beatty partitions (`Beatty.disjoint_natSeq_pos`, `Beatty.natSeq_pos_union`), Sturmian characteristic functions (`Beatty.charFun`, `Beatty.charFunInt`, `List.lowerSturmian`), fiber multiplicities (`Beatty.multiplicity`), iterated continued-fraction slopes (`Beatty.iterStepSlope`, `Beatty.iterCF`), and multiset sortjoins (`Beatty.sortJoin`, `Beatty.sortJoinNat`) are built directly on `PaperLib.NumberTheory.Beatty.{Basic,Characteristic,Repetition,SortJoin}` and `Mathlib`.
- **Statement Clarifications, Counterexamples & Repairs**: Minor boundary hypotheses and indexing/exponent typos in `arXiv:2305.15361v1` (such as $a_n < b_n$ for general complementary sequences, monotonicity for the half-open interval count $r_n$, sortjoin exponents in Lemma 4.1 and Corollary 4.8, $n > 0$ in equation `(4.5)`, continued-fraction count/bounds in Lemma 4.3, positive domain in Corollary 4.2, and $n \neq 0$ in equation `(4.10)` of Theorem 4.7) are documented with exact source locations and Lean counterexamples/repairs in [Formalization Notes](#formalization-notes).

## Module Structure

### Paper Formalization (`Papers.arxiv_2305_15361`)

- [`Papers/arxiv_2305_15361/Defs.lean`](Papers/arxiv_2305_15361/Defs.lean): Complementary sets (`IsComplementarySets`), interval counting functions (`countBetween`, `countHalfOpen`), minimum excluded (`mexPos`, `mexPosSet`), minimum excluded with skipping (`mexPosK`, `mexPosKSet`, and the infinite even-integers witness `mexPosKSet_three_evens_infinite_witness`), MEX and MES state machines (`mexPair`, `mesPair`, `mesSeqA`, `mesSeqB`, `mesSeqR`, `mesSeqROpen`), sortjoin with $\mathbb{N}$ (`seqSortJoinNat`), and defining sequences (`IsDefiningSeq`).
- [`Papers/arxiv_2305_15361/AlgebraicIdentities.lean`](Papers/arxiv_2305_15361/AlgebraicIdentities.lean): Wythoff's identity (`wythoff_diff_identity`), the $\sqrt{3}$ identity (`sqrt_three_diff_identity`), Section 2's direct floor-bracket proof of Corollary 1.1 (`corollary1_int`, `corollary1`), interval partition lemmas (`interval_index_iff_two_sub`, `existsUnique_interval_index`), Möbius/continued-fraction slope identities (`mesDelta`, `mesAlpha`, `mesDelta_eq_iterCF`), and the self-generating quadratic irrational family (`selfGenAlpha`).
- [`Papers/arxiv_2305_15361/MesProperties.lean`](Papers/arxiv_2305_15361/MesProperties.lean): Structural invariants of the MES algorithm, Parts (1) and (3) of the Partial Decomposition Theorem (`partial1_part1`, `partial1_part3_converse`, `partial1_part3`), the ordering counterexample (`partial1_part1_counterexample_ordering`), and the non-monotone counterexample (`mesSeqR_counterexample_nonmonotone`).
- [`Papers/arxiv_2305_15361/BeattyDecomposition.lean`](Papers/arxiv_2305_15361/BeattyDecomposition.lean): Multiplicity and sortjoin structure of Beatty sequences with slope in $(0, 1)$ (`meslem9`, `meslem9_counterexample_exponent`, `mesprop2`, `mesprop3`, `mesprop3_counterexample`, `mesprop3_cor`, `mesprop3_cor_zero_counterexample`, `corsortjoin`), Sturmian characteristic identities (`thbrass2_sum`, `thbrass4_indicator`, `thbrass4_counterexample`), interval-count recurrences (`mesprop5`, `mesprop5_sturmian`, `cisBeatty`, `mescor2`), and Part (2) of the Partial Decomposition Theorem (`mesprop6`, `slopeofC`, `partial1_part2`, `mesprop6a_nat`, `mesprop6a`, `mesprop6a_int`, `mesprop6a_counterexample_zero`).
- [`Papers/arxiv_2305_15361/MainTheorem.lean`](Papers/arxiv_2305_15361/MainTheorem.lean): Beatty MES characterization (`mesprop8`, `mesprop8_cor_counterexample`, `mesprop11`), uniqueness of $(\delta, k)$ (`mesprop11_unique_params`) and infinitude of $\alpha$ per $\delta$ (`mesprop11_delta_many_alphas`), self-generating quadratic irrational specialization and Wythoff's MEX algorithm (`corofinal_part2`, `corofinal_part1`, `corofinal`, `corofinal_fiber_iff`, `corofinal_golden_fiber_iff`, `corofinal_golden_fiber_counterexample_nonmonotone`, `golden_recursive_skipping`), and the complete Partial Decomposition Theorem (`partial2`, `partial1`).
- [`Papers/arxiv_2305_15361/Examples.lean`](Papers/arxiv_2305_15361/Examples.lean): Verification of the sortjoin example (`sortjoin_even_example_values`), the worked iteration tables for the golden ratio (`golden_mes_table_values`, `golden_mes_table_12_values`) and for $k = 3$, $\delta = \sqrt{13} / 2$ (`sqrt13_mes_alpha_eq`, `sqrt13_mes_table_values`, `sqrt13_mes_table_12_values`), and joint-hypothesis non-vacuity witnesses (`headline_nonvacuity_witness`).

### Supporting Library Modules (`PaperLib.NumberTheory.Beatty`)

- `PaperLib.NumberTheory.Beatty.Characteristic`: Forward difference characteristic sequences `Beatty.charFun` and `Beatty.charFunInt`, telescoping sums, and indicator characterizations for Beatty sequences.
- `PaperLib.NumberTheory.Beatty.Repetition`: Fiber multiplicities `Beatty.multiplicity` for Beatty sequences of slope $\alpha \in (0, 1)$, iterated Möbius maps `Beatty.stepSlope` / `Beatty.iterStepSlope`, and continued fractions `Beatty.iterCF`.
- `PaperLib.NumberTheory.Beatty.SortJoin`: Finite-prefix counting sequences and multiset sortjoin `Beatty.sortJoin` / `Beatty.sortJoinNat` for monotone sequences.

## Key Declarations

| Source Item (`arXiv:2305.15361v1`) | Lean Declaration (`Papers.arxiv_2305_15361`) |
| :--- | :--- |
| Equation `(1.1)` (Wythoff's identity) | `wythoff_diff_identity` |
| Section 1 $\sqrt{3}$ identity | `sqrt_three_diff_identity` |
| Corollary 1.1 (`corollary1`) | `corollary1_int`, `corollary1` |
| Theorem 1.2 (`partial2`) | `partial2`, `partial1_part1_counterexample_ordering` |
| Definition 3.1 (`definitionmex`) & Definition 3.2 (MEX algorithm) | `mexPos`, `mexPosSet`, `mexPair`, `mexSeqA`, `mexSeqB`, `wythoff_mex_table_values` |
| Definition 3.3 ($\operatorname{mex}_k$), Example 1, & Definition 3.4 (MES algorithm) | `mexPosK`, `mexPosKSet`, `mexPosK_three_evens_witness`, `mexPosKSet_three_evens_infinite_witness`, `mesPair`, `mesSeqA`, `mesSeqB` |
| Example 2 & Tables 2–5 (`goldenMESexample`) | `golden_mes_table_values`, `golden_mes_table_12_values` |
| Definition 3.5 (`sortjoin`), Definition 3.6, & Definition 3.7 (`mescountingsequence`) | `seqSortJoinNat`, `sortjoin_even_example_values`, `IsDefiningSeq`, `mesSeqR`, `mesSeqROpen` |
| Theorem 4.1 (`partial1`) | `partial1_part1`, `partial1_part2`, `partial1_part3`, `corofinal`, `partial1`, `headline_nonvacuity_witness` |
| Lemma 4.1 (`meslem9`) | `meslem9`, `meslem9_counterexample_exponent`, `meslem9_counterexample_sqrt5` |
| Equations `(4.3)` and `(4.5)` (`thbrass2`, `thbrass4`) | `thbrass2_sum`, `thbrass4_indicator`, `thbrass4_counterexample` |
| Lemma 4.2 (`mesprop2`) | `mesprop2` |
| Lemma 4.3 (`mesprop3`) | `mesprop3`, `mesprop3_counterexample` |
| Corollary 4.2 & Corollary 4.3 (`corsortjoin`) | `mesprop3_cor`, `mesprop3_cor_zero_counterexample`, `corsortjoin` |
| Lemma 4.4 (`mesprop5`) & Lemma 4.5 (`CisBeatty`) | `mesprop5`, `mesprop5_sturmian`, `cisBeatty` |
| Corollary 4.4 (`mescor2`) | `mescor2` |
| Theorem 4.5 (`mesprop6`) & Theorem 4.6 (`slopeofC`) | `mesprop6`, `slopeofC` |
| Theorem 4.7 (`mesprop6a`, Eq. `(4.10)`–`(4.11)`) | `mesprop6a_nat`, `mesprop6a`, `mesprop6a_int`, `mesprop6a_counterexample_zero` |
| Lemma 4.6 (`mesprop8`) & Corollary 4.8 | `mesprop8`, `mesprop8_cor_counterexample`, `mesprop8_cor_counterexample_golden` |
| Theorem 4.9 (`mesprop11`) & Remark 5 | `mesprop11_forward`, `mesprop11_converse`, `mesprop11`, `mesprop11_unique_params`, `mesprop11_delta_many_alphas` |
| Corollary 4.10 (`corofinal`) & Example 3 | `corofinal_part2`, `corofinal_part1`, `corofinal`, `corofinal_fiber_iff`, `corofinal_golden_fiber_iff`, `corofinal_golden_fiber_counterexample_nonmonotone`, `golden_recursive_skipping` |
| Section 4 worked example ($\delta = \sqrt{13}/2, k = 3$) & Table 6 (`tab:t5`) | `sqrt13_mes_alpha_eq`, `sqrt13_mes_table_values`, `sqrt13_mes_table_12_values` |

## Formalization Notes

This document records boundary conditions, indexing restrictions, and typographical discrepancies observed while formalizing Geremias Polanco, *"Decomposition of Beatty and Complementary Sequences"* (`arXiv:2305.15361v1`).

### 1. Ordering Condition $a_n < b_n$ for General Complementary Sequences

- **Source location**: `arXiv:2305.15361v1`, Section 1, Theorem 1.2 (Part (1), `main.tex` lines 135–144); Section 4, Theorem 4.1 (Parts (1) and (3), `main.tex` lines 397–410).
- **Discrepancy**: Theorem 1.2 (1) and Theorem 4.1 (1) state $b_n - a_n = c_n + r_n + 1$ for *any* pair of complementary sequences $A, B \subset \mathbb{N}$ enumerated in increasing order $a_1 < a_2 < \dots$ and $b_1 < b_2 < \dots$, and Theorem 4.1 (3) states that every complementary pair $(A, B)$ is generated by the MES algorithm from some nonnegative sequence $C$. However, the MES algorithm always initializes $a_1 = 1$ and produces $a_n < b_n$ for every $n \ge 1$ (`mesSeqA_lt_mesSeqB` in `MesProperties.lean`), which in turn forces $b_n - a_n = c_n + r_n + 1 \ge 1$.
- **Counterexample & repair**: Taking $A = \{1\} \cup \{2n : n \ge 2\} = \{1, 4, 6, \dots\}$ and $B = \{2\} \cup \{2n - 1 : n \ge 2\} = \{2, 3, 5, \dots\}$ satisfies $a_1 = 1 < 2 = b_1$ yet $a_2 = 4 > 3 = b_2$, so $(b_2 - a_2 : \mathbb{Z}) = -1 \neq 1 = c_2 + r_2 + 1$ and neither $(A, B)$ nor $(B, A)$ can be generated by MES (`partial1_part1_counterexample_ordering` in `MesProperties.lean`). We include the hypothesis `∀ n, 1 ≤ n → a n < b n` explicitly in `partial1_part1`, `partial1_part3_converse`, and `partial1_part3` (`MesProperties.lean`), as well as `partial2` and `partial1` (`MainTheorem.lean`).

### 2. Half-Open Interval Definition of $r_n$ for Non-Monotone Skipping Sequences

- **Source location**: `arXiv:2305.15361v1`, Section 3, Definition 3.7 (`main.tex` line 388); Section 4, Theorem 4.1 (Part (3), `main.tex` lines 407–408).
- **Discrepancy**: Definition 3.7 defines $r_n = \#\{k \in B_{n-1} : a_n < k \le b_{n-1}\}$ using the half-open interval $(a_n, b_{n-1}]$, whereas Theorem 4.1 (1) defines $r_n$ as the number of elements of $B$ strictly between $a_n$ and $b_n$. Whenever $b_n$ is strictly increasing (in particular, whenever the skipping sequence $c$ is nondecreasing, including all Beatty skipping sequences), every element of $B_{n-1}$ is strictly less than $b_n$, so $(a_n, b_{n-1}] \cap B_{n-1} = (a_n, b_n) \cap B$. For general non-monotone skipping sequences $c$, however, $b_n$ need not be increasing and the two counts can differ.
- **Counterexample & repair**: Taking $c_1 = 2$ and $c_n = 0$ for $n \ge 2$ gives $a_1 = 1, b_1 = 4, a_2 = 2, b_2 = 3$. Then $B_1 = \{4\}$ and $(a_2, b_1] = (2, 4]$ contains $b_1 = 4$, giving $r_2 = 1$, whereas $(a_2, b_2) = (2, 3)$ is empty ($r_2^{\mathrm{open}} = 0$) and $b_2 - a_2 = 1 \ne 3 = c_2 + r_2 + 1$. This counterexample is verified in `mesSeqR_counterexample_nonmonotone` (`MesProperties.lean`). The identity holds unconditionally with the open-interval count `mesSeqROpen` (`mesSeqB_sub_mesSeqA_eq_open`) and with `mesSeqR` whenever $c$ is nondecreasing on $[1, \infty)$ (`mesSeqB_sub_mesSeqA_of_monotone`).

### 3. Sortjoin Exponent and Positivity in Lemma 4.1

- **Source location**: `arXiv:2305.15361v1`, Section 4, Lemma 4.1 (`main.tex` line 430).
- **Discrepancy**: For $\frac{1}{k+1} < \alpha < \frac{1}{k}$ ($k \ge 1$), every nonnegative integer $m \ge 0$ occurs $k$ or $k+1$ times in the Beatty sequence $C = \{\lfloor n\alpha \rfloor\}_{n=1}^{\infty}$ (including $m = 0$, which occurs $k$ times since $\lfloor n\alpha \rfloor = 0$ for $1 \le n \le k$). Subtracting $k$ copies of each nonnegative integer leaves a strictly positive sequence $B$ consisting of those integers that occur $k+1$ times. Thus $C = B \star \mathbb{Z}_0^k$ (matching Corollary 4.3 at `main.tex` line 563), rather than $C = B \star \mathbb{Z}_0^{k-1}$.
- **Counterexample & repair**: No strictly increasing sequence $b$ satisfies $\lfloor n \alpha \rfloor_+ = (b \star \mathbb{Z}_0^{k-1})_n$ (`meslem9_counterexample_exponent` and `meslem9_counterexample_sqrt5` in `BeattyDecomposition.lean`). Formalized unconditionally (for both rational and irrational $\alpha \in (1/(k+1), 1/k)$) in `meslem9` (`BeattyDecomposition.lean`) with $k$ copies of $\mathbb{N}$ (`seqSortJoinNat b k`) and $b_n > 0$ for all $n \ge 1$.

### 4. Positivity Restriction $n > 0$ in Equation `(4.5)`

- **Source location**: `arXiv:2305.15361v1`, Section 4, Equation `(4.5)` (`main.tex` lines 480–484).
- **Discrepancy**: For irrational $\beta > 1$ and $f_{1/\beta}(n) = \lfloor (n+1)/\beta \rfloor - \lfloor n/\beta \rfloor$, the text states $g_\beta'(n) = f_{1/\beta}(n)$ for all integers $n \in \mathbb{Z}$, where $g_\beta'(n)$ is the indicator of $\{\lfloor k\beta \rfloor : k \in \mathbb{Z}\}$. At $n = 0$, $\lfloor 0 \cdot \beta \rfloor = 0$ gives $g_\beta'(0) = 1$, while $0 < 1/\beta < 1$ gives $f_{1/\beta}(0) = 0$; at $n = -1$, $-1 < -1/\beta < 0$ gives $f_{1/\beta}(-1) = 1$, whereas $-1$ is not of the form $\lfloor k\beta \rfloor$ for $\beta > 1$ (`thbrass4_counterexample` in `BeattyDecomposition.lean`).
- **Formalization & repair**: Formalized for all $n > 0$ in `thbrass4_indicator` (`BeattyDecomposition.lean`, backed by `Beatty.charFunInt_inv_eq_one_iff`).

### 5. Continued-Fraction Count, Upper Bound, and Positivity in Lemma 4.3 and Corollary 4.2

- **Source location**: `arXiv:2305.15361v1`, Section 4, Lemma 4.3 (`main.tex` lines 520–524) and Corollary 4.2 (`main.tex` lines 550–558).
- **Discrepancies**:
  1. Iterating the Möbius map $\alpha \mapsto -1 + \frac{1}{1-\alpha}$ a total of $k$ times starting from $\frac{1}{k+1} < \alpha < \frac{1}{k}$ ($k \ge 1$) produces the finite continued fraction `Beatty.iterCF (k - 1) α`, which contains $k - 1$ twos (not $k - 2$: for $k = 1$, $\beta = -1 + \frac{1}{1-\alpha}$ has $0$ twos; for $k = 2$, $\beta = -1 + \frac{1}{2 - \frac{1}{1-\alpha}}$ has $1$ two). Furthermore, since $\frac{1}{\beta} = \frac{1}{\alpha} - k \in (0, 1)$, we have $\beta > 1$, though $\beta$ need not satisfy $\beta < 2$: at $k = 2$ and $\alpha = 1/\sqrt{5} \in (1/3, 1/2)$, $\beta = \sqrt{5} + 2 > 4$, while the $0$-two fraction `Beatty.iterCF 0 (1/√5)` is $< 1$ (`mesprop3_counterexample` in `BeattyDecomposition.lean`).
  2. In Corollary 4.2, $t = 0$ occurs $k$ times in $\{\lfloor n\alpha \rfloor\}_{n=1}^{\infty}$ and lies outside the positive Beatty sequences $\{\lfloor n\beta \rfloor\}_{n=1}^{\infty}$ and $\{\lfloor n\gamma \rfloor\}_{n=1}^{\infty}$ (`mesprop3_cor_zero_counterexample`), so the complementary Beatty partition is of the positive integers $t > 0$.
- **Formalization & repair**: Formalized with `Beatty.iterCF (k - 1) α` and `1 < β` in `mesprop3`, and on positive integers `0 < t` in `mesprop3_cor` (`BeattyDecomposition.lean`).

### 6. Integer Domain in Theorem 4.7, Sortjoin Exponent in Corollary 4.8, and Table Caption Typo

- **Source location**: `arXiv:2305.15361v1`, Section 4, Theorem 4.7 (`main.tex` lines 655–664), Corollary 4.8 (`main.tex` line 755), and Table 6 caption (`main.tex` line 826).
- **Discrepancies**:
  1. Theorem 4.7 states `(4.10)` and `(4.11)` for all integers $n$. Identity `(4.11)` holds for all $n \in \mathbb{Z}$, whereas `(4.10)` fails at $n = 0$ for every complementary pair with $1 < \alpha < 2$: at $n = 0$, $b_{-1} = \lfloor -\beta \rfloor \in (-\beta - 1, -\beta)$ implies $\lfloor \beta^{-1}(b_{-1} + 1) \rfloor = -1$ and $\lfloor \beta^{-1} a_0 \rfloor = 0$, giving LHS $= -1 \neq 0 =$ RHS (`mesprop6a_counterexample_zero`). Identity `(4.10)` holds for all nonzero $n \in \mathbb{Z} \setminus \{0\}$ (`mesprop6a_int`), and both identities hold for all $n \ge 1$ (`mesprop6a_nat` and `mesprop6a` in `BeattyDecomposition.lean`).
  2. Corollary 4.8 writes $C = D \star \mathbb{Z}_0^k$, whereas Lemma 4.6 (1) (`main.tex` line 704), the definition of defining sequence (`main.tex` line 381), Theorem 4.1 (4) (`main.tex` line 410), and Corollary 4.10 (`main.tex` line 785) all use $C = D \star \mathbb{Z}_0^{k-1}$ (multiplicities $k$ on $D$ and $k - 1$ outside $D$). At $C = D \star \mathbb{Z}_0^k$, $0 \notin D$ would appear $k$ times rather than $k - 1$ (`mesprop8_cor_counterexample` and `mesprop8_cor_counterexample_golden` in `MainTheorem.lean`). Formalized with $C = D \star \mathbb{Z}_0^{k-1}$ in `mesprop8` (`MainTheorem.lean`).
  3. In the caption of Table 6 (`main.tex` line 826), for $k = 3$ and $\delta = \sqrt{13}/2$, the intermediate fraction $\frac{2 - \delta + 2l\delta}{1 + k\delta} = \frac{2 - \delta + 6\delta}{1 + 6\delta}$ prints $1 + 6\delta$ in the denominator instead of $1 + 3\delta$, while the final simplified value $\frac{187 + 2\sqrt{13}}{113}$ is exact (`sqrt13_mes_alpha_eq` in `Examples.lean`).

### 7. Nondecreasing Convention in Corollary 4.10 and Set-Theoretic $\mathrm{mex}$ / $\mathrm{mex}_k$

- **Source location**: `arXiv:2305.15361v1`, Section 1 (`main.tex` line 127), Section 3 (Definitions 3.1, 3.3, and Example 1, `main.tex` lines 205–253), and Section 4 (Theorem 4.1 (4) and Corollary 4.10, `main.tex` lines 410–416, 783–792).
- **Clarifications & counterexamples**:
  1. In `corofinal_fiber_iff` and `corofinal_golden_fiber_iff` (`MainTheorem.lean`), the hypothesis `MonotoneOn c (Set.Ici 1)` matches the paper's multiset convention (`main.tex` line 127: elements of any bounded-below multiset are ordered $x_1 \le x_2 \le \dots$) and is mathematically necessary in both directions. Without monotonicity, permuting $c_1, c_2$ preserves all fiber multiplicities while yielding $a_2 = 2 \ne 3 = d_2$, and taking $c_2 = 3, c_3 = 0$ (matching $d \star \mathbb{Z}_0$ for $n \ne 2, 3$) preserves $a_n = d_n$ for all $n \ge 1$ while omitting $1 = d_1$ from $c$ (`corofinal_golden_fiber_counterexample_nonmonotone` in `MainTheorem.lean`).
  2. Definitions 3.1 and 3.3 state $\mathrm{mex}$ and $\mathrm{mex}_k$ for sets of natural numbers $S \subseteq \mathbb{N}$ (including infinite sets such as $A = \{2, 4, 6, 8, \dots\}$ in Example 1). `Defs.lean` provides both the set-theoretic definitions `mexPosSet` and `mexPosKSet` on `Set ℕ` (with `mexPosKSet_three_evens_infinite_witness` proving $\mathrm{mex}_3(\{2, 4, 6, 8, \dots\}) = 7$) and the computable `Finset ℕ` definitions `mexPos` and `mexPosK` used in the MEX/MES recursions, proving their agreement on coerced finite sets (`mexPosSet_coe_finset`, `mexPosKSet_coe_finset`).
