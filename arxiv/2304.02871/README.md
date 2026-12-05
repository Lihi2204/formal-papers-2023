# On the Linear Space of the Two-Sided Generalized Fibonacci Sequences

Lean 4 formalization of Martin Bunder and Joseph Tonien, *On the linear space of the two-sided generalized Fibonacci sequences*, `arXiv:2304.02871v1` (`arXiv:2304.02871v1`, 2023-04-06).

## Formalization Notes

Source: Martin Bunder and Joseph Tonien, *On the linear space of the two-sided generalized Fibonacci sequences*, `arXiv:2304.02871v1` (`arXiv:2304.02871v1`, 2023-04-06).

All numbered theorems in Sections 2–4 hold as stated. Three minor Case-1 prose/remark discrepancies (one missing boundary condition in Section 3's uniqueness discussion and two notation/index-offset slips in the concluding remark of Section 5, ) were identified during formalization and are recorded below together with counterexamples and sharp amended statements.

### 1. Uniqueness boundary condition for generalized binomial coefficients in Section 3 (`main.tex`, lines 159–164 and 682–698, `arXiv:2304.02871v1`)

- **Compiled source text**: Section 1 (lines 159–164) and Section 3 (lines 682–698) state that $\left\langle \binom{n}{i} \right\rangle$ for all $n, i \in \mathbb{Z}$ is uniquely determined by two conditions: $\left\langle \binom{n}{n} \right\rangle = 1$ for all $n \in \mathbb{Z}$, and Pascal's recursion $\left\langle \binom{n-1}{i} \right\rangle + \left\langle \binom{n-1}{i-1} \right\rangle = \left\langle \binom{n}{i} \right\rangle$.
- **Note**: Those two conditions leave an infinite family of homogeneous perturbations undetermined. Specifically, $f(n, i) = \left\langle \binom{n}{i} \right\rangle + \left\langle \binom{n-1}{i} \right\rangle$ satisfies $f(n, n) = 1$ for all $n \in \mathbb{Z}$, Pascal's recursion for all $n, i \in \mathbb{Z}$, and even $f(n, i) = 0$ for all $n < i$, yet $f(1, 0) = 2 \neq 1 = \left\langle \binom{1}{0} \right\rangle$.
- **Counterexample**:
  - `Papers.arxiv_2304_02871.not_unique_genBinom_of_diag_and_pascal` (proved under standard Lean axioms in `Papers/arxiv_2304_02871/LoebCoefficients.lean`)
- **Formalized statement**: Enforcing additionally that $\left\langle \binom{n}{0} \right\rangle = 1$ for all $n \in \mathbb{N}$ (or that $\left\langle \binom{n}{i} \right\rangle$ agrees with $\binom{n}{i}$ for $n, i \in \mathbb{N}$) uniquely determines `genBinom`, proved as `Papers.arxiv_2304_02871.eq_genBinom_of_pascal` and `Papers.arxiv_2304_02871.eq_genBinom_of_extends_choose`.

### 2. Shift operator symbol in Section 5 (`main.tex`, lines 1259–1261, `arXiv:2304.02871v1`)

- **Compiled source text**: For $k \ge 2$, Section 5 defines the sequence $C$ by $C_0 = 0$, $C_1 = 1$, $C_n = C_0 + \dots + C_{n-1}$ for $2 \le n \le k - 1$, $C_{-1} = \dots = C_{-(k-2)} = 0$, and $C_n = C_{n-1} + \dots + C_{n-k}$, and writes:
  > This sequence $C$ is just a left shift of the basis sequence $B^{(k-1)}$. Indeed, $C = \mathtt{R}^{k-2}(B^{(k-1)})$.
- **Note**: In Section 2.1 (`main.tex`, lines 286–291), $\mathtt{L}(X)_n = X_{n+1}$ denotes the left-shift operator and $\mathtt{R}(X)_n = X_{n-1}$ denotes the right-shift operator (compare also `main.tex`, line 1191, where the $k = 3$ specialization is written $T = \mathtt{L}(B^{(2)})$). Writing $\mathtt{R}^{k-2}$ instead of $\mathtt{L}^{k-2}$ in line 1261 shifts in the opposite direction: for $k = 3$, $\mathtt{R}(B^{(2)}) = B^{(0)}$ has $(\mathtt{R} B^{(2)})_0 = 1 \neq 0 = C_0$ and $(\mathtt{R} B^{(2)})_1 = 0 \neq 1 = C_1$. More generally, $C \neq \mathtt{R}^{k-2}(B^{(k-1)})$ for every $k \ge 3$ over any characteristic-zero ring (including $\mathbb{R}$ and $\mathbb{C}$).
- **Counterexamples**:
  - `Papers.arxiv_2304_02871.combinatorialElem_ne_rightShiftEnd_pow` (all $k \ge 3$ over characteristic-zero rings)
  - `Papers.arxiv_2304_02871.combinatorialElem_real_three_ne_rightShiftEnd` ($k = 3$ over $\mathbb{R}$)
  - `Papers.arxiv_2304_02871.combinatorialElem_complex_three_ne_rightShiftEnd` ($k = 3$ over $\mathbb{C}$)
- **Formalized statement**: Matching the prose description in line 1259, $C = \mathtt{L}^{k-2}(B^{(k-1)})$ for all $k \ge 2$, proved as `Papers.arxiv_2304_02871.combinatorialElem_eq_leftShiftEnd_pow` (and pointwise as `Papers.arxiv_2304_02871.combinatorialSeq_eq_basisSeq_last_shift`).

### 3. Board-tiling index offset in Section 5 (`main.tex`, lines 1236–1255, `arXiv:2304.02871v1`)

- **Compiled source text**: Lines 1236–1238 state that for the classical Fibonacci sequence $F_0 = 0$, $F_1 = 1$, $F_n = F_{n-1} + F_{n-2}$, the value $F_n$ counts the tilings of a $1 \times n$ board with $1 \times 1$ squares and $1 \times 2$ dominoes, and lines 1249–1255 state that allowing tiles of length up to $k$ yields the sequence $\{C_n\}_{n \ge 0}$ with $C_0 = 0$, $C_1 = 1$, $C_2 = C_0 + C_1 = 1$, $C_3 = C_0 + C_1 + C_2 = 2$, and so forth.
- **Note**: Under the initial convention $F_0 = 0, F_1 = 1$ (and $C_0 = 0, C_1 = 1$), the tiling counts are shifted by one index relative to the board length $n$: a $1 \times 2$ board has $2$ tilings by tiles of length in $\{1, \dots, k\}$ for every $k \ge 2$ (two $1 \times 1$ squares, or a single $1 \times 2$ domino), whereas $F_2 = 1$ and $C_2 = 1$ (and the empty $1 \times 0$ board has $1$ tiling whereas $F_0 = C_0 = 0$).
- **Counterexamples**:
  - `Papers.arxiv_2304_02871.card_boardTilings_one_two_two_ne_fib_two` (`#(Finpartition.boardTilings {1, 2} 2) = 2 ≠ 1 = Nat.fib 2`)
  - `Papers.arxiv_2304_02871.card_boardTilings_Icc_two_ne_combinatorialSeq_two` (`(#(Finpartition.boardTilings (Set.Icc 1 k) 2) : ℤ) = 2 ≠ 1 = combinatorialSeq ℤ k 2` for all $k \ge 2$)
- **Formalized statement**: For every $k \ge 2$ and $n \in \mathbb{N}$, the number of tilings of a $1 \times n$ board by tiles of lengths in $\{1, \dots, k\}$ equals $C_{n+1}$ (equivalently, $C_n$ equals the extended tiling count at $n - 1$ for all $n \ge -(k - 2)$), proved as `Papers.arxiv_2304_02871.card_boardTilings_Icc_eq_combinatorialSeq_succ` and `Papers.arxiv_2304_02871.combinatorialSeq_eq_boardTilingCount_sub_one`.

## Source & Attribution

- **Title**: *On the linear space of the two-sided generalized Fibonacci sequences*
- **Author(s)**: Martin Bunder, Joseph Tonien
- **Copyright**: Copyright © 2023 Martin Bunder, Joseph Tonien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.02871 (`arXiv:2304.02871v1`, `arXiv:2304.02871v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, operator relations, explicit summation formulas, and combinatorial board-tiling remarks in Sections 1–5 of `arXiv:2304.02871v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_2304_02871` and are re-exported by `Papers/arxiv_2304_02871.lean`.

Canonical shared carriers from `Mathlib` and `PaperLib` are reused directly throughout: `Ring.choose` (`Mathlib.RingTheory.Binomial`), `LinearRecurrence.solSpace` (`Mathlib.Algebra.LinearRecurrence`), `SimpleGraph.intFallingFactorial` (`PaperLib.Combinatorics.SimpleGraph.LabeledCounting`), `Int.kGenSeq`, `Int.kGenFib`, and `LinearRecurrence.kGenFibRecurrence` (`PaperLib.NumberTheory.KGeneralizedFibonacci.Basic`), and `Finpartition.boardTilings` / `Finpartition.boardTilingCount` (`PaperLib.Combinatorics.BoardTiling.Counting`).

Three minor Case-1 prose/remark discrepancies (a missing zero-column boundary condition in Section 3's uniqueness discussion and two notation/index-offset slips in the concluding remark of Section 5) are documented with counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 1 & 2 | `Papers/arxiv_2304_02871/FibonacciSpace.lean` | Two-sided order-$k$ Fibonacci recurrence `IsFibonacciSeq`, submodule `fibonacciSpace R k` with `FiniteDimensional` and `Module.finrank` (`finrank_fibonacciSpace`, `nonempty_nontrivial_fibonacciSpace`), unique two-sided extension `extendInit` and isomorphism `initEquiv`, canonical bridges `fibonacciSpaceSolSpaceEquiv`, `extendInit_int_eq_kGenSeq`, `basisSeq_last_eq_kGenFib`, `basisSeq_zero_eq_kGenFib`, and `basisSeq_eq_sum_kGenFib`, rank-$k$ standard basis `fibonacciBasis` and basis sequences `basisElem` / `basisSeq` ($B^{(j)}$), basis expansion (`fibonacciSeq_eq_sum_basisSeq_mul`, Theorem 1), sum sequence `sumBasisElem` / `sumBasisSeq` ($S$), shift and difference operators ($\mathtt{I}, \mathtt{L}, \mathtt{R}, \Delta, \nabla$) with linear automorphisms and operator relations (i)–(x) (Theorem 2), basis-shift and sum relations (i)–(vii) (Theorem 3), and the Section 1 order-$5$ pentanacci example. |
| Sections 3 & 4 (coefficient foundations) | `Papers/arxiv_2304_02871/LoebCoefficients.lean` | Loeb generalized binomial coefficient `genBinom` ($\left\langle \binom{n}{i} \right\rangle$) via `Ring.choose`, falling-factorial formulas via `SimpleGraph.intFallingFactorial`, Pascal recursion (`genBinom_sub_one_add`), Case-1 uniqueness counterexample `not_unique_genBinom_of_diag_and_pascal` and adjusted formulations `eq_genBinom_of_pascal` and `eq_genBinom_of_extends_choose`, piecewise classical-binomial formula (`genBinom_eq_piecewise`), suffix-sum bijection `suffixSumEquiv`, generalized multinomial coefficient `genMultinom` ($\left\langle (a_1, \dots, a_t) \right\rangle$), generalized Pascal recursion (`genMultinom_eq_sum_sub_one`), and piecewise classical-multinomial representation (`genMultinom_eq_piecewise`, Theorem 8). |
| Section 3 | `Papers/arxiv_2304_02871/BinomialFormulas.lean` | Exact finite-support characterization for $\left\langle \binom{n - ik}{i - 1} \right\rangle$, auxiliary sequence `auxSeqA` ($A_n$) with integer integrality (`auxSeqA_eq_intCast`), initial values, and recurrences (`auxSeqA_spec`, Theorem 4), explicit two-sided generalized binomial formula for $S_n$ (`sumBasisSeq_eq_genBinom_finsum`, Theorem 5), finite-interval formulas on $n \ge 0$ and $n \le -1$ (`sumBasisSeq_natCast_eq_choose_sum`, `sumBasisSeq_of_nonneg_eq_choose_sum`, `sumBasisSeq_of_neg_eq_genBinom_sum`, Theorem 6), explicit two-sided generalized binomial formula for every basis sequence $B^{(j)}_n$ (`basisSeq_eq_genBinom_finsum`, Theorem 7) and general order-$k$ Fibonacci sequences (`fibonacciSeq_eq_sum_genBinom_finsum`), and concrete $\mathbb{R}/\mathbb{C}$ benchmarks. |
| Sections 4 & 5 | `Papers/arxiv_2304_02871/MultinomialFormulas.lean` | Finite-support theorems for generalized multinomial sums, auxiliary sequence `multinomSeq` ($X_n$), equivalence with the suffix-sum product formula and order-$k$ Fibonacci recurrence (`multinomSeq_eq_finsum_suffix`, `isFibonacciSeq_multinomSeq`, Theorem 9), two-sided generalized multinomial formulas for $B^{(0)}$ (`basisSeq_zero_eq_finsum_genMultinom`, Theorem 10), $B^{(k-1)}$ (`basisSeq_last_eq_finsum_genMultinom`, Theorem 11), Rabinowitz's tribonacci sequence (`tribonacciRabinowitz`, `tribonacciRabinowitz_apply_eq_kGenFib`), and all $B^{(j)}$ (`basisSeq_eq_finsum_genMultinom`, Theorem 12), combinatorial sequence `combinatorialSeq` ($C$) realized via `Int.kGenFib` (`combinatorialSeq_eq_kGenFib`) and its exact correspondence with `{1, …, k}`-board tilings (`Finpartition.boardTilings`), and order-$5$ pentanacci benchmarks over $\mathbb{R}$ and $\mathbb{C}$. |
