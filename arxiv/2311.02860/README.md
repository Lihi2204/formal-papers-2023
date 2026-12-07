# Hilbert Coefficients of Quadratic Algebras (`arXiv:2311.02860v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ralf Fröberg, *"Hilbert coefficients of quadratic algebras"* (`arXiv:2311.02860v1`), verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero external axioms or megatheorems).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies observed in Ralf Fröberg, *"Hilbert coefficients of quadratic algebras"* (`arXiv:2311.02860v1`, `main.tex`). Every entry cites the compiled source location, describes the discrepancy, names the compiling Lean counterexample theorem refuting the literal printed claim, and names the amended theorem proved under standard Lean axioms.

### 1. Corollary 7 (`main.tex` line 134): unshifted leading binomial index

- **Printed statement**:
  $$\binom{n + 2s}{n} + \sum_{i = 2s}^{2s + n - 2} \sum_{j \le s - 1} \binom{n + j - 1}{n - 1} \binom{n}{i - 2j} = 2^n \binom{s + n - 1}{n}.$$
- **Note**: Summing the low-degree terms $\sum_{i=0}^{2s-1} \binom{i + n - 1}{n - 1}$ from Corollary 6 via the hockey-stick identity gives $\binom{n + 2s - 1}{n}$ (as used in Corollary 8, lines 152–159), whereas $\binom{n + 2s}{n}$ overshoots the module length of $S_n / Q^s$ by $\binom{n + 2s - 1}{n - 1} > 0$ for all $n \ge 1$ and $s \ge 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2311_02860.not_quadratic_ci_binomial_sum_paper_raw` (`1 ≤ n`, `1 ≤ s`)
  - `Papers.arxiv_2311_02860.quadratic_ci_binomial_sum_paper_raw_eq_length_add` (exact overshoot on $\mathbb{Q}[X_0, \dots, X_{n-1}] \mathbin{/} (X_0^2, \dots, X_{n-1}^2)^s$)
  - `Papers.arxiv_2311_02860.not_quadratic_ci_binomial_sum_paper_raw_two_two` (`n = 2, s = 2`: printed LHS evaluates to `17 ≠ 12`)
- **Formalization**: `Papers.arxiv_2311_02860.quadratic_ci_binomial_sum_eq`

### 2. Example 1, `n = 2` (`main.tex` line 140): constant low-degree coefficient

- **Printed statement**: The Hilbert series of $S_2 / Q^s$ is $\sum_{i=0}^{2s-1} (s + 1) t^i + s t^{2s}$.
- **Note**: From Corollary 6 with $n = 2$, the degree-$i$ coefficient for $0 \le i \le 2s - 1$ is $\binom{i + 1}{1} = i + 1$, not $s + 1$. Evaluating at $t = 0$ gives constant coefficient $1$ rather than $s + 1 \ge 2$ for every $s \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2311_02860.hilbertSeriesPoly_quadratic_ci_fin_two_ne_paper_raw` (for every $s \ge 1$ on $\mathbb{Q}[X_0, X_1] \mathbin{/} (X_0^2, X_1^2)^s$)
- **Formalization**: `Papers.arxiv_2311_02860.hilbertSeriesPoly_quadratic_ci_fin_two`

### 3. Corollary 10 (`main.tex` line 178): value of `e_3` for `R_{3, 4, s}`

- **Printed statement**: $(e_0, e_1, e_2, e_3) = (8, 4, 3, 4)$ for $R_{3, 4, s}$.
- **Note**: Theorem 9 gives $l(R_{3, 4, s}) = \binom{2s + 2}{3} + (3s - 1)$ for $s \ge 1$. Expanding $\binom{2s + 2}{3} = 8 \binom{s + 2}{3} - 4 \binom{s + 1}{2}$ and rewriting $3s - 1 = 3 \binom{s}{1} - 1 \binom{s - 1}{0}$ yields
  $$l(R_{3, 4, s}) = 8 \binom{s + 2}{3} - 4 \binom{s + 1}{2} + 3 \binom{s}{1} - 1,$$
  so $e_3 = 1$ rather than $4$.
- **Lean counterexample**: `Papers.arxiv_2311_02860.idealHilbertCoeff_genericQuadricIdeal_three_four_three_ne_four`
- **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_genericQuadricIdeal_three_four` (`(8, 4, 3, 1)`)

### 4. Theorem 11 (`main.tex` lines 185 and 190): binomial index and characteristic-`2` witness

- **Printed Hilbert series (`line 185`)**: $\sum_{i=0}^{2s-1} \binom{2i + 2}{2} t^i$ for $s \ge 2$.
  - **Note**: In degree $i < 2s$, $\dim_k (k[x, y, z] / (x, y, z)^{2s})_i = \binom{i + 2}{2}$, not $\binom{2i + 2}{2}$ (already at $i = 1$, $\binom{3}{2} = 3 \ne 6 = \binom{4}{2}$).
  - **Lean counterexample**: `Papers.arxiv_2311_02860.not_hilbertSeriesPoly_three_five_paper_raw`
  - **Formalization**: `Papers.arxiv_2311_02860.hilbertSeriesPoly_genericQuadricIdeal_three_five`
- **Proof witness in characteristic `2` (`line 190`)**: Uses $I = (x^2, y^2, z^2, xy + xz + yz, xz + 2yz)$ without assuming $\mathrm{char}(k) \ne 2$.
  - **Note**: When $2 = 0$ in $k$, substituting $z \mapsto x$ maps $I$ into $(x^2, y^2) \subseteq k[x, y]$, so $y^{2s-1} z \in (x, y, z)^{2s} \setminus I^s$ for every $s \ge 1$. Theorem 11 itself remains valid in all characteristics (proved using `fiveQuadricsBasis`).
  - **Lean counterexample**: `Papers.arxiv_2311_02860.not_frobergFiveQuadrics_pow_eq_of_two_eq_zero`
  - **Formalization**: `Papers.arxiv_2311_02860.frobergFiveQuadrics_pow_eq` (when `2 ≠ 0`) and `Papers.arxiv_2311_02860.fiveQuadricsBasis_pow_eq` / `genericQuadricIdeal_three_five_pow_eq` (for every field `k`)

### 5. Conjecture 2 (`main.tex` lines 203, 207, 209): omitted `t^{2s}` powers and sign of `e_3`

- **Omitted `t^{2s}` monomial factors (`lines 203 and 207`)**: Bullets 1 and 2 write the high-degree tails of $R_{4, 5, s}$ and $R_{4, 6, s}$ as `+ 10s^2 - 25s + 35` and `+ 10s` without multiplying by $t^{2s}$ (in degree $0$, the constant term of every Artinian quotient of $k[x_1, \dots, x_4]$ by a quadratic ideal is $1$).
  - **Lean counterexamples**: `Papers.arxiv_2311_02860.not_hilbertSeriesPoly_four_five_paper_raw`, `Papers.arxiv_2311_02860.not_hilbertSeriesPoly_four_six_paper_raw`
  - **Lean repairs**: `Papers.arxiv_2311_02860.ConjTwoPart1`, `Papers.arxiv_2311_02860.ConjTwoPart2`
- **Sign of `e_3` in `R_{4, 6, s}` (`line 209`)**: Prints $(e_0, e_1, e_2, e_3) = (16, 12, 1, 10)$.
  - **Note**: With the conjectured tail $10s t^{2s}$, the length $\binom{2s + 3}{4} + 10s = 16 \binom{s + 3}{4} - 12 \binom{s + 2}{3} + \binom{s + 1}{2} + 10s$ has alternating coefficient $(-1)^3 e_3 s = +10s$, so $e_3 = -10$ (and $e_4 = 0$). In particular, Part 2 of Conjecture 2 entails a negative Hilbert coefficient (`e_3 = -10 < 0`), contradicting Conjecture 1.
  - **Lean counterexamples**: `Papers.arxiv_2311_02860.not_hilbertBinomEval_four_six_paper_raw` (unconditional algebraic refutation for all `1 ≤ s`), `Papers.arxiv_2311_02860.not_idealHilbertCoeff_four_six_three_eq_ten_of_conjTwoPart2`, `Papers.arxiv_2311_02860.not_quadraticHilbertCoeffNonnegFor_of_conjTwoPart2`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_six_of_conjTwoPart2` (`(16, 12, 1, -10, 0)`)

### 6. Conjecture 3, third bullet (`main.tex` line 242): unshifted binomial basis index

- **Printed statement**: $\binom{2s - 1 + n}{n} = \sum_{j=0}^{\lfloor n/2 \rfloor} (-1)^j 2^{n - 2j} \binom{n - j}{j} \binom{s + n - j}{n - j}$.
- **Note**: The Hilbert–Samuel polynomial basis defined in Section 1 (line 53) and evaluated in Example 2 (line 247) is $\binom{s + n - j - 1}{n - j}$, not $\binom{s + n - j}{n - j}$. At $s = 5, n = 4$, the printed right-hand side evaluates to $16\binom{9}{4} - 12\binom{8}{3} + \binom{7}{2} = 1365 \ne 715 = \binom{13}{4}$.
- **Lean counterexample**: `Papers.arxiv_2311_02860.not_veronese_length_binomial_paper_raw`
- **Formalization**: `Papers.arxiv_2311_02860.veronese_length_binomial_identity` (proved unconditionally for all `n` and `s ≥ 1`)

### 7. Theorem 12 (`main.tex` lines 267 and 269): `e_1` for `M = {x_1 x_2}` and variable-count bound

- **Hilbert coefficient `e_1` for `M = {x_1 x_2}` (`line 267`)**: Prints $(e_0, e_1) = (8, 6)$.
  - **Note**: With $H_s(S_3 / I_{3, \{x_1 x_2\}}^s) = 2 \binom{s + 1}{2} t^{2s}$, the length is $\binom{2s + 2}{3} + 2 \binom{s + 1}{2} = 8 \binom{s + 2}{3} - 2 \binom{s + 1}{2}$, so $e_1 = 2$ (not $6$) and $(e_0, e_1, e_2, e_3) = (8, 2, 0, 0)$.
  - **Lean counterexample**: `Papers.arxiv_2311_02860.idealHilbertCoeff_three_single_edge_one_ne_six`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_three_single_edge`
- **Condition `if n ≥ 2` (`lines 267 and 269`)**: Under line 264 ("Now suppose we have three variables"), both formulas hold in $n = 3$ variables for all $s \ge 1$. If $n$ is read as the number of variables, at $n = 2, s = 1$ the ideal $I_{2, \{x_1 x_2\}} = (x_1, x_2)^2$ has tail $H_1 = 0 \ne 2 t^2$.
  - **Lean counterexample**: `Papers.arxiv_2311_02860.hilbertSeriesTail_two_single_edge_ne`
  - **Formalization**: `Papers.arxiv_2311_02860.hilbertSeriesTail_three_single_edge` and `Papers.arxiv_2311_02860.hilbertSeriesTail_three_two_edges`

### 8. Conjecture 4 (`main.tex` lines 288–310): Hilbert coefficients in four variables

Each of the nine cases in Conjecture 4 holds for its stated high-degree Hilbert series tail $H_s(S_4 / I_{4, M}^s)$ unconditionally over every field $k$. Note also that items 1–9 write $S_n / I_{n, M}^s$ for $S_4 / I_{4, M}^s$ (at $n = 3$, item 1 has tail $2\binom{s+1}{2} t^{2s}$ by `hilbertSeriesTail_three_single_edge`). Six items print incorrect Hilbert coefficients:

- **Item 2 (`M = {x_1 x_2, x_1 x_3}`, `line 289`)**: Prints $(16, 16, 2)$. Since $\binom{2s + 3}{4} + 4\binom{s + 2}{3} + \binom{s + 1}{2} = 16\binom{s + 3}{4} - 8\binom{s + 2}{3} + 2\binom{s + 1}{2}$, the exact coefficients are $(16, 8, 2, 0, 0)$ (`e_1 = 8 ≠ 16`).
  - **Counterexample**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_two_edges_adj_one_ne_sixteen`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_two_edges_adj`
- **Item 3 (`M = {x_1 x_2, x_3 x_4}`, `line 292`)**: Prints $(16, 16, 1)$. Since $\binom{2s + 3}{4} + 4\binom{s + 2}{3} = 16\binom{s + 3}{4} - 8\binom{s + 2}{3} + \binom{s + 1}{2}$, the exact coefficients are $(16, 8, 1, 0, 0)$ (`e_1 = 8 ≠ 16`).
  - **Counterexample**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_two_edges_disj_one_ne_sixteen`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_two_edges_disj`
- **Item 5 (`M = {x_1 x_2, x_1 x_3, x_1 x_4}`, `line 298`)**: Prints $(16, 12, 6)$, omitting $e_3 = 1$. Since $s(2s + 1) + \binom{s + 1}{2} = 5\binom{s + 1}{2} - s$, the exact coefficients are $(16, 12, 6, 1, 0)$.
  - **Counterexample**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_star_three_ne_zero`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_star`
- **Item 6 (`M = {x_1 x_2, x_2 x_3, x_3 x_4}`, `line 301`)**: Prints $(16, 12, 5)$, omitting $e_3 = 1$. Since $s(2s + 1) = 4\binom{s + 1}{2} - s$, the exact coefficients are $(16, 12, 5, 1, 0)$.
  - **Counterexample**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_path_three_ne_zero`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_path`
- **Item 7 (`M = {x_1 x_2, x_2 x_3, x_3 x_4, x_4 x_1}`, `line 304`)**: Prints $(16, 12, 1, 2)$, missing the alternating sign $(-1)^3$ on $+2s$: the exact Hilbert coefficients are $(16, 12, 1, -2, 0)$. Because $e_3 = -2 < 0$, this case also refutes Conjecture 1 (`main.tex` lines 66–68).
  - **Counterexamples**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_cycle_three_ne_two`, `Papers.arxiv_2311_02860.idealHilbertCoeff_four_cycle_three_lt_zero`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_cycle`
- **Item 9 (`M = {x_1 x_2, x_1 x_3, x_1 x_4, x_2 x_3, x_2 x_4}`, `line 310`)**: Prints $(16, 12, 1, 1)$, missing the alternating sign $(-1)^3$ on $+s$: the exact Hilbert coefficients are $(16, 12, 1, -1, 0)$. Because $e_3 = -1 < 0$, this case provides an unconditional counterexample to Conjecture 1 (`main.tex` lines 66–68) over every field $k$.
  - **Counterexamples**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_five_edges_three_ne_one`, `Papers.arxiv_2311_02860.idealHilbertCoeff_four_five_edges_three_lt_zero`, `Papers.arxiv_2311_02860.not_quadraticHilbertCoeffNonnegFor_four`, `Papers.arxiv_2311_02860.not_quadraticHilbertCoeffNonnegConjecture`
  - **Formalization**: `Papers.arxiv_2311_02860.idealHilbertCoeff_four_five_edges`

## Source & Attribution

- **Title**: *Hilbert coefficients of quadratic algebras*
- **Author(s)**: Ralf Fröberg (Ralf Froberg)
- **Copyright**: Copyright © 2023 Ralf Fröberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.02860 (`arXiv:2311.02860v1`); arXiv math.AC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every Lean theorem in this directory compiles under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Section 1 (Definitions & Conjecture 1)**: Formalizes the graded Hilbert function (`quotientHilbertFun`), integer-indexed Hilbert function (`quotientHilbertFunInt`), Hilbert series polynomial (`hilbertSeriesPoly`), high-degree tail `H_s` (`hilbertSeriesTail`), Hilbert–Samuel coefficients (`idealHilbertCoeff`), multiplicity (`idealMultiplicity`), Samuel's polynomial theorem (`samuel_length_pow_eq_hilbertCoeff_sum`), quadratic ideals (`IsQuadraticIdeal`), and `QuadraticHilbertCoeffNonnegConjecture` (Conjecture 1). **Conjecture 1 is disproved unconditionally** over every field `k` in `n = 4` variables (`not_quadraticHilbertCoeffNonnegFor_four`, `not_quadraticHilbertCoeffNonnegConjecture`) using the five-edge monomial ideal of Case 9 (which has `e_3 = -1`) as well as the four-cycle of Case 7 (`e_3 = -2`).
- **Section 2 (Complete Intersections & Generic Quadrics)**:
  - Unconditionally proves Theorems 1 and 3, Corollaries 2, 4, 6, 7, and 8, Lemma 5, and Example 1 (including exact repairs of the misprints in Corollary 7 and Example 1, `n = 2`).
  - Unconditionally constructs universal generic quadratic ideals `genericQuadricIdeal k n r` over the rational function field `GenericQuadricField k n r` (`k(c_{j, m})`), proving specialization minimality (`quotientHilbertFun_genericQuadricIdeal_pow_le`) and Artinianness for `n ≤ r`.
  - Unconditionally proves Theorem 9, Corollary 10 (correcting `e_3 = 4` to `e_3 = 1`), Theorem 11 in **every characteristic** via a characteristic-free basis `fiveQuadricsBasis` (and verifies Fröberg's witness `(x^2, y^2, z^2, xy+xz+yz, xz+2yz)` for `2 ≠ 0` along with its characteristic-`2` counterexample), and Question 2.1's `φ(3) = 5` (`minVeroneseQuadricCount_three_eq_five`) and base case `φ(1) = 1`.
  - Open conjectures **Question 2.1** (`MinVeroneseQuadricFormulaConjecture`: `φ(n) = 2n - 1` for all `n ≥ 1`) and **Conjecture 2** (`ConjTwoPart1`–`ConjTwoPart4`, `ConjTwoFull` for `R_{4,5,s}`, `R_{4,6,s}`, `R_{4,7,s}`, `R_{5,9,s}`) remain open and are formalized as explicit `Prop` predicates, from which their claimed Hilbert coefficients, stabilization bounds `φ(4) ≤ 7`, `φ(5) ≤ 9`, `φ(4) = 7` (from Parts 2–3), and the negative coefficient `e_3 = -10` in `R_{4,6,s}` (from Part 2) are deduced unconditionally under standard Lean axioms.
- **Section 3 (Monomial Ideals, Conjecture 3 & Conjecture 4)**:
  - Unconditionally proves **Conjecture 3** for **all `n : ℕ`** (`idealHilbertCoeff_idealOfVars_sq_eq_choose_mul_two_pow`, `idealHilbertCoeff_idealOfVars_sq_ne_zero_iff`, and the repaired binomial colength identity `veronese_length_binomial_identity`), extending the paper's `n ≤ 11` verification, together with Example 2 (`s = 5, n = 4`).
  - Unconditionally proves Theorem 12 (`n = 3` monomial ideals, correcting `e_1 = 6` to `e_1 = 2` for `M = {x_1 x_2}`).
  - Unconditionally proves **all 9 cases of Conjecture 4** (`n = 4` monomial ideals) over every field `k`, supplying exact combinatorial upper-set characterizations, Hilbert series tails `H_s`, and Hilbert–Samuel coefficients (including repairs for Cases 2, 3, 5, 6, 7, and 9).

## Module Map

Shared carriers and general graded-algebra/filtration background live in `PaperLib.RingTheory.Filtration.HilbertSamuel`, `PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionPowers`, and `PaperLib.RingTheory.MvPolynomial.MonomialIdeal`. All paper-specific modules live inside `namespace Papers.arxiv_2311_02860`:

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2311_02860.Defs`](Papers/arxiv_2311_02860/Defs.lean) | Section 1, Conjecture 1 | `quotientHilbertFun`, `hilbertSeriesPoly`, `hilbertSeriesTail`, `idealHilbertCoeff`, `samuel_length_pow_eq_hilbertCoeff_sum`, `IsQuadraticIdeal`, `QuadraticHilbertCoeffNonnegConjecture` |
| [`Papers.arxiv_2311_02860.CompleteIntersection`](Papers/arxiv_2311_02860/CompleteIntersection.lean) | Section 2: Thms 1, 3; Cor. 2, 4, 6, 7; Lem. 5 | `length_quotient_ofList_pow_of_isRegular`, `idealHilbertCoeff_zero_ofList_of_isRegular`, `quotientHilbertFun_ofList_pow_eq_sum`, `hilbertSeriesPoly_quadratic_ci`, `quadratic_ci_binomial_sum_eq` |
| [`Papers.arxiv_2311_02860.CompleteIntersectionExamples`](Papers/arxiv_2311_02860/CompleteIntersectionExamples.lean) | Section 2: Ex. 1, Cor. 8 | `hilbertSeriesPoly_quadratic_ci_fin_{two,three,four,five}`, `choose_two_mul_add_{one_two,two_three,three_four,four_five}` |
| [`Papers.arxiv_2311_02860.GenericQuadrics`](Papers/arxiv_2311_02860/GenericQuadrics.lean) | Section 2 generic setup & `φ(n)` | `GenericQuadricField`, `genericQuadricIdeal`, `quotientHilbertFun_genericQuadricIdeal_pow_le`, `VeroneseStabilizesAt`, `minVeroneseQuadricCount` |
| [`Papers.arxiv_2311_02860.GenericThreeFourKernel`](Papers/arxiv_2311_02860/GenericThreeFourKernel.lean) | Section 2: Thm 9 specialization | `gradedQuadAevalMap`, `specialThreeFourQuadrics`, `ker_specialThreeFourHom`, `quotientHilbertFun_specialThreeFour_two_mul` |
| [`Papers.arxiv_2311_02860.GenericThreeFour`](Papers/arxiv_2311_02860/GenericThreeFour.lean) | Section 2: Thm 9, Cor. 10, `φ(3)=5`, `φ(4)=7` | `hilbertSeriesPoly_genericQuadricIdeal_three_four`, `idealHilbertCoeff_genericQuadricIdeal_three_four`, `not_veroneseStabilizesAt_three_of_le_four`, `minVeroneseQuadricCount_three_eq_five` |
| [`Papers.arxiv_2311_02860.GenericThreeFive`](Papers/arxiv_2311_02860/GenericThreeFive.lean) | Section 2: Thm 11, Q2.1, Conj. 2 | `fiveQuadricsBasis_pow_eq`, `genericQuadricIdeal_three_five_pow_eq`, `frobergFiveQuadrics_pow_eq`, `MinVeroneseQuadricFormulaConjecture`, `ConjTwoPart1`–`ConjTwoPart4`, `idealHilbertCoeff_four_six_of_conjTwoPart2` |
| [`Papers.arxiv_2311_02860.MonomialIdeals`](Papers/arxiv_2311_02860/MonomialIdeals.lean) | Section 3 monomial infrastructure | `squarefreeQuadMonomialIdeal`, `quotientHilbertFun_eq_card_notMem_monomialUpperSet`, `mem_monomialUpperSet_pow_iff_of_step`, `hilbertSeriesTail_eq_C_mul_X_pow_two_mul` |
| [`Papers.arxiv_2311_02860.VeroneseSquare`](Papers/arxiv_2311_02860/VeroneseSquare.lean) | Section 3: Conj. 3, Ex. 2 | `idealHilbertCoeff_idealOfVars_sq_eq_choose_mul_two_pow`, `idealHilbertCoeff_idealOfVars_sq_ne_zero_iff`, `veronese_length_binomial_identity`, `example_two_binomial_eval` |
| [`Papers.arxiv_2311_02860.ThreeVarMonomial`](Papers/arxiv_2311_02860/ThreeVarMonomial.lean) | Section 3: Thm 12 (`n = 3`) | `hilbertSeriesTail_three_single_edge`, `idealHilbertCoeff_three_single_edge`, `hilbertSeriesTail_three_two_edges`, `idealHilbertCoeff_three_two_edges` |
| [`Papers.arxiv_2311_02860.FourVarMonomialLow`](Papers/arxiv_2311_02860/FourVarMonomialLow.lean) | Section 3: Conj. 4, Cases 1–4 | `hilbertSeriesTail_four_{single_edge,two_edges_adj,two_edges_disj,triangle}`, `idealHilbertCoeff_four_{single_edge,two_edges_adj,two_edges_disj,triangle}` |
| [`Papers.arxiv_2311_02860.FourVarMonomialHigh`](Papers/arxiv_2311_02860/FourVarMonomialHigh.lean) | Section 3: Conj. 4, Cases 5–9; Conj. 1 disproof | `hilbertSeriesTail_four_{star,path,cycle,four_edges,five_edges}`, `idealHilbertCoeff_four_{star,path,cycle,four_edges,five_edges}`, `not_quadraticHilbertCoeffNonnegConjecture` |

## Formalization and Notational Notes

Several minor typographical conventions in `arXiv:2311.02860v1` are disambiguated transparently in the Lean statements:

- **Corollary 2 (`main.tex` line 92)**: Writes `e_0(S_n / Q^s)` and `e_i(S_n / Q)` whereas Section 1 defines `e_i(Q)` on the ideal `Q`; formalized as `idealHilbertCoeff k n Q 0` and `idealHilbertCoeff k n Q i`.
- **Theorem 11 proof (`main.tex` line 192)**: Prints `m^{3a} m^{4b} m^{5c} = m^n` instead of `m^{2(3a)} m^{2(4b)} m^{2(5c)} = m^{2n}`; the proof in `frobergFiveQuadrics_pow_eq_of_ge_three` uses the exact even powers `2 * s`.
- **Question 2.1 (`main.tex` lines 196, 199)**: Writes "smallest `s` such that `I_{r,n}^s = (x_1, ..., x_n)^{2s}`" with `s` and `r` swapped, whereas the question `φ(n) = 2n - 1` and values `φ(3) = 5`, `φ(4) = 7`, `φ(5) = 9` refer to the minimal number of generic quadratic generators `r` (`minVeroneseQuadricCount k n`).
- **Conjecture 4 (`main.tex` lines 285–310)**: Under `"Now we turn to four variables"` (line 280), items 1–9 write `S_n / I_{n, M}^s` as a carry-over from `n = 4`; all nine cases are formalized in `Fin 4`.

For mathematical statement discrepancies corrected and accompanied by compiling counterexamples, see `## Formalization Notes`.
