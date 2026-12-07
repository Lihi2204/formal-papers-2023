# Counting Unate and Balanced Monotone Boolean Functions (`arXiv:2304.14069v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies observed between compiled statements in Aniruddha Biswas and Palash
Sarkar, *"Counting unate and balanced monotone Boolean functions"* (`arXiv:2304.14069v3`,
`main.tex`), and the formal statements proved in Lean 4 under
standard Lean axioms.

### 1. Zero-Variable Balanced Count and Binomial Formula (Equation (4))

- **Compiled location**: Section 2, Equation (4) (`main.tex`, lines 291–297).
- **Note**: The text writes "For $n \ge 0$, let ... $\mathsf{B}_n = \binom{2^n}{2^{n-1}}$"
  and writes the inverse binomial transform
  $\mathsf{nd}\text{-}\mathsf{B}_n = \sum_{i=0}^n (-1)^{n-i} \binom{n}{i} \binom{2^i}{2^{i-1}}$
  starting at $i = 0$. However, Remark 1 (`main.tex`, lines 286–289) states that for
  $n = 0$ both $0$-variable Boolean functions are unbalanced ($\mathsf{B}_0 = 0$), whereas at
  $i = 0$ the exponent $2^{0-1} = 1/2$ is non-integral (so $\binom{2^0}{2^{-1}}$ is undefined
  as an integer binomial coefficient, cannot equal $\mathsf{B}_0 = 0$, and evaluates to
  $\binom{1}{1} = 1 \ne 0$ under truncated natural-number subtraction). Including any nonzero
  $i = 0$ term $c_0 \ne 0$ shifts $\mathsf{nd}\text{-}\mathsf{B}_n$ by $(-1)^n c_0$.
- **Compiling witness (`BinomialTransform.lean`)**: `Papers.arxiv_2304_14069.eqn_all_bal_zero_discrepancy`
  proves `countB 0 = 0`, `(0 : ℤ) - 1 < 0`, `countB 0 ≠ (2 ^ 0).choose (2 ^ (0 - 1))`
  ($0 \ne 1$), `∀ c0 : ℤ, c0 ≠ 0 → (ndCountB 1 : ℤ) ≠ ...`, and
  `(ndCountB 1 : ℤ) ≠ ∑ i ∈ Finset.range 2, ...` ($2 \ne 1$).
- **Formalization repair**: `countB_zero` proves `countB 0 = 0`, `countB_eq_choose` establishes
  `countB n = (2 ^ n).choose (2 ^ (n - 1))` for `1 ≤ n`, and `ndCountB_eq` starts the alternating
  sum over `Finset.Ico 1 (n + 1)` (`1 ≤ i ≤ n`).

### 2. Implicit Dummy-Variable Invariance (Proposition 1 and Proposition 9)

- **Compiled location**: Section 2, Proposition 1 and Equations (2)–(3) (`main.tex`, lines 275–284),
  and Subsection 2.1, Proposition 9 and Equations (9)–(10) (`main.tex`, lines 428–438).
- **Note**: Proposition 1 states Equations (2)–(3) "For any property $\mathcal{P}$ of Boolean
  functions", and Proposition 9 states Equations (9)–(10) for any property $\mathcal{P}$ "closed
  under permutation of variables", without explicitly stating invariance under adding or removing
  dummy (non-pivotal) coordinates (`IsDummyInvariant`). When $\mathcal{P}$ is modeled as an
  arity-indexed family `BoolProperty`, this condition is needed so that restricting an $n$-variable
  function in $\mathcal{P}_n$ to its $i$ pivotal coordinates preserves membership in $\mathcal{P}_i$.
- **Compiling witnesses (`BinomialTransform.lean`, `VariableEquivalence.lean`)**:
  `Papers.arxiv_2304_14069.prop_nd_requires_dummy_invariance` constructs `P n = if n = 0 then
  Set.univ else ∅`, for which `propCount P 1 = 0` while $\sum_{i=0}^1 \binom{1}{i}
  \mathsf{nd}\text{-}\mathsf{P}_i = 2$.
  `Papers.arxiv_2304_14069.exists_isPermClosed_not_equivPropCount_eq_sum` constructs the
  permutation-closed property `P n = if n = 1 then Set.univ else ∅`, for which
  `equivPropCount P 1 = 4` while $\sum_{i=0}^1 \mathsf{nd}\text{-}[P]_i \le 2$, and
  `ndEquivPropCount P 1 ≤ 2` while $[P]_1 - [P]_0 = 4$.
- **Formalization repair**: `propCount_eq_sum_binomial` and `ndPropCount_eq_alternating_sum`
  explicitly assume `IsDummyInvariant P`, `equivPropCount_eq_sum` and `ndEquivPropCount_succ`
  explicitly assume both `IsDummyInvariant P` and `IsPermClosed P`, and `Defs.lean` verifies both
  conditions for all six concrete classes (`A`, `B`, `M`, `BM`, `U`, `BU`).

### 3. Incompleteness of the Unate Signature Generator (Subsection 4.3, Equation (16))

- **Compiled location**: Subsection 4.3, Equation (16) (`main.tex`, lines 705–744).
- **Note**: The recursive unate generation procedure stores a single signature
  $\mathrm{sig}(f) \in \{\mathfrak{z}, \mathfrak{o}\} \cup \{0, 1\}^n$ for each non-constant unate
  function and requires $\mathrm{sig}(g) = \mathrm{sig}(h) = \alpha \in \{0, 1\}^n$ when combining
  two non-constant $n$-variable functions $g$ and $h$ into $f = g \parallel h$. However, a
  non-constant unate function that is degenerate on one or more coordinates is simultaneously
  monotone increasing and monotone decreasing on those coordinates, so it matches multiple distinct
  $n$-bit signatures (`exists_paperSig_matches_bits_ne`). Storing only one signature causes
  compatible pairs $(g, h)$ with distinct canonical signatures to fail Check (2) starting at
  $n = 3$ (direct enumeration of the Eq. (16) rules produces 88 of the 104 3-variable unate
  functions under single-branch handling on $g = h$, and 96 even under two-branch handling on $g = h$).
- **Compiling witness (`UnateSignature.lean`)**: `eq16MissingF` (`11001101`) is `concatFun
  eq16MissingG eq16MissingH` where `eq16MissingG` (`1100`) is $\overline{x_2}$ and `eq16MissingH`
  (`1101`) is $\overline{x_2} \lor x_3$. `isUnate_eq16MissingF` proves `IsUnate eq16MissingF`, while
  `paperGenUnate_two_eq16MissingG` and `paperGenUnate_two_eq16MissingH` prove `paperGenUnate 2`
  assigns `eq16MissingG` exclusively `.bits ![false, false]` and `eq16MissingH` exclusively
  `.bits ![false, true]`, yielding `eq16MissingF_not_mem_paperGenUnate`,
  `eq16MissingF_not_mem_paperGenUnateSingle`, and `exists_unate_not_mem_paperGenUnate`.
- **Formalization repair**: `UnateSignature.lean` introduces the coordinatewise polarity predicate
  `HasPolarity f α` (`IsUnate f ↔ ∃ α, HasPolarity f α`) and the complete recursive generator
  `genUnatePairs` / `genUnate`, proving soundness and completeness (`mem_genUnatePairs_iff_hasPolarity`,
  `isUnate_iff_mem_genUnate`) via Proposition 5 (`hasPolarity_concatFun_iff`) and confirming exact
  filtered equivalence counts in `filterEquivReps_genUnate_length`,
  `filterEquivReps_genBalancedUnate_length`, and `unate_equiv_small_counts`.

## Source & Attribution

- **Title**: *Counting unate and balanced monotone Boolean functions*
- **Author(s)**: Aniruddha Biswas, Palash Sarkar
- **Copyright**: Copyright © 2023 Aniruddha Biswas, Palash Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.14069 (`arXiv:2304.14069v3`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) all mathematical definitions, constructions, propositions, reductions, and boundary remarks in Aniruddha Biswas and Palash Sarkar, *"Counting unate and balanced monotone Boolean functions"* (`arXiv:2304.14069v3`, `main.tex`), represented on the canonical Boolean hypercube carrier `(Fin n → Bool) → Bool` and bridged to Mathlib's `Monotone` and `PaperLib.Combinatorics.BooleanFunction` (`boolSupport`, `boolCubeEquivFin`, `flipCoord`, `pivotalCoords`, `eq_of_eqOn_pivotalCoords`).

## Module Map

- [`Defs.lean`](Papers/arxiv_2304_14069/Defs.lean): Coordinate monotonicity (`IsMonoIncAt`, `IsMonoDecAt`), unateness (`IsUnate`), non-degeneracy (`IsNonDegenerateAt`, `IsNonDegenerate`), Hamming weight (`wt`), balancedness (`IsBalanced`), MSB-first bit-string representation (`bitString`), output negation (`negFun`), input reversal (`revInput`), concatenation (`concatFun`), XOR input shift (`xorShift`), variable permutation (`permVars`, `VarsEquiv`, `varsSetoid`), property invariance (`IsDummyInvariant`, `IsPermClosed`), counting functionals, and $n = 0$ boundary properties (Remarks 1 and 2).
- [`BinomialTransform.lean`](Papers/arxiv_2304_14069/BinomialTransform.lean): Pivotal-coordinate decomposition bijection and finite binomial inversion (Proposition 1), explicit formulas for $\mathsf{A}_n$, $\mathsf{nd}\text{-}\mathsf{A}_n$, $\mathsf{B}_n$, $\mathsf{nd}\text{-}\mathsf{B}_n$ (Equation (4)), monotone-to-unate XOR bijection (Proposition 2), Subsection 3.2 count reductions, and low-arity count verifications ($n \le 2$).
- [`Concatenation.lean`](Papers/arxiv_2304_14069/Concatenation.lean): Monotone and unate concatenation characterizations (Propositions 3 and 5), negation/reversal dualities (Propositions 4 and 6), weight-complement symmetries (Propositions 7 and 8), Subsection 3.1 recursive monotone generation (`genMonotone`, `mem_genMonotone_iff`, `genMonotone_length_eq_countM`, `countM_succ_le_countM_sq`), balanced-monotone concatenation and sum-of-squares pair bound, non-degeneracy counterexample (Remark 3), one-step generation separation (Remark 4), and low-arity balanced monotone counts ($n \le 2$).
- [`VariableEquivalence.lean`](Papers/arxiv_2304_14069/VariableEquivalence.lean): Equivalence-class partition by pivotal-coordinate count (Proposition 9, Equation (11)), monotone-to-unate equivalence upper bounds with explicit $n = 2$ strictness witness (Proposition 10), Subsection 4.1 bit-string permutation $\pi^\star$ (`permStar`) and sorted equivalence-class filtering (`filterEquivReps`), Subsection 4.2 difference formulas (`ndEquivCountM_succ`, `ndEquivCountBM_succ`), and low-arity monotone equivalence counts ($n \le 2$, `monotone_equiv_small_counts`).
- [`UnateSignature.lean`](Papers/arxiv_2304_14069/UnateSignature.lean): Formalization of the Subsection 4.3 `PaperSig` Eq. (16) generator, compiling $n = 3$ counterexample (`eq16MissingF`, `11001101`) showing Eq. (16) omits unate functions with degenerate coordinates, complete repaired coordinate-polarity generator (`HasPolarity`, `genUnatePairs`, `genUnate`, `genBalancedUnate`), and equivalence-class count recovery ($n \le 2$, `unate_equiv_small_counts`).
- [`Tables.lean`](Papers/arxiv_2304_14069/Tables.lean): Computable bitmask enumeration and permutation-orbit representative bridge (`evalMask`, `genMonotoneMask`, `genBalancedMonotoneMask`, `orbitRepsFold`), unconditional exact small-arity counts ($n = 3, 4$ for function counts and monotone/balanced-monotone equivalence classes; $n = 3$ for unate/balanced-unate equivalence classes), Proposition 10 strictness witness at $n = 3$ (`ndEquivCountBU_three_lt`), and verified arithmetic reductions covering all remaining entries of Tables 1–7 ($n \le 9$).
- `## Formalization Notes`: Documented discrepancies with compiling counterexamples and repairs.

## Formalization Scope

All mathematical definitions, constructions, propositions, reductions, and boundary remarks in `arXiv:2304.14069v3` (Propositions 1–10, Remarks 1–4, Subsections 3.1, 3.2, 4.1, 4.2, and 4.3 algorithms and reductions, unconditional exact small-arity counts up to $n = 4$ for function classes and monotone/balanced-monotone equivalence classes and up to $n = 3$ for unate/balanced-unate equivalence classes, plus exact reduction derivations for all remaining entries of Tables 1–7 up to $n = 9$) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. For entries of Tables 1–7 beyond $n = 4$ (and equivalence classes of unate/balanced-unate functions beyond $n = 3$)—such as the externally computed Dedekind numbers $\mathsf{M}_5, \dots, \mathsf{M}_9$ and large exhaustive `C`/Python search outputs—the corresponding reduction theorems (`table1_ndCountBM_of_countBM`, `table2_unate_of_dedekind`, `table3_balUnate_of_countBM`, `table4_ndEquivCountM_of_equivCountM`, `table5_ndEquivCountBM_of_equivCountBM`, `table6_ndEquivCountU_of_equivCountU`, `table7_ndEquivCountBU_of_equivCountBU`) take those upstream counts as explicit hypotheses and verify the exact table values in Lean without axiomatizing them.
