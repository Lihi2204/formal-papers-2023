# On the Distribution of Sensitivities of Symmetric Boolean Functions

Lean 4 (`v4.36.0`) formalization of **"On the distribution of sensitivities of symmetric Boolean functions"** by Jon T. Butler, Tsutomu Sasao, and Shinobu Nagayama (`arXiv:2306.14401`), verified end-to-end under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the distribution of sensitivities of symmetric Boolean functions*
- **Author(s)**: Jon T. Butler, Tsutomu Sasao, Shinobu Nagayama
- **Copyright**: Copyright © 2023 Jon T. Butler, Tsutomu Sasao, Shinobu Nagayama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.14401 (`arXiv:2306.14401`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For an $n$-variable Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, its pointwise sensitivity $s(f, \vec x)$ counts the single-bit flips of $\vec x$ that change $f(\vec x)$, and its sensitivity $s(f) = \max_{\vec x} s(f, \vec x)$ satisfies $\lceil (n + 1) / 2 \rceil \le s(f) \le n$ whenever $f$ is symmetric and nonconstant (Turán 1984). Butler, Sasao, and Nagayama determine the exact number $a_n$ and asymptotic proportion of $n$-variable symmetric Boolean functions attaining the maximum sensitivity $s(f) = n$:

1. **Run-length composition criterion (Theorem 3.1)**: Associating to a symmetric Boolean function $f$ its compact truth table $(f(0), f(1), \dots, f(n)) \in \{0, 1\}^{n + 1}$ and the integer composition of $n + 1$ formed by its maximal constant runs, $s(f) = n$ holds if and only if the smallest summand of that composition equals $1$.
2. **Exact Fibonacci count and ordinary generating functions (Section 4)**: Using Chinn and Heubach's Fibonacci recurrence $C(n, \hat{1}) = C(n - 1, \hat{1}) + C(n - 2, \hat{1})$ ($n \ge 2$) for compositions avoiding $1$, there are $2 F_n$ symmetric $n$-variable Boolean functions of sensitivity strictly less than $n$ and $a_n = 2^{n + 1} - 2 F_n$ of maximum sensitivity $n$, with ordinary generating function
   $$A(z) = \sum_{n = 1}^{\infty} a_n z^n = \frac{4z}{1 - 2z} - \frac{2z}{1 - z - z^2} \qquad (|z| < 1 / 2).$$
3. **Algebraic singularity asymptotics (Section 5)**: Proving Bender's algebraic singularity theorem (Theorem 5.1, Bender 1974 Theorem 2) from first principles via Euler's Gamma limit formula, difference-quotient Taylor expansions, and Cauchy derivative bounds, and applying it to $A(z)$ at its dominant pole $\alpha_1 = 1 / 2$ of weight $\omega_1 = 1$, yields $a_n \sim 2^{n + 1}$ ($\lim_{n \to \infty} a_n / 2^{n + 1} = 1$).

## Module & Declaration Map

| Module | Source Coverage | Key Declarations (`namespace Papers.arxiv_2306_14401`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2306_14401/Defs.lean` | Section 2 (Definitions 2.1–2.2, Examples 2.1–2.2) | `IsPermSymmetric`, `IsSymmetric`, `isSymmetric_iff_isPermSymmetric`, `and2`, `isSymmetric_and2`, `IsNeighbor`, `neighborSensitivityAt`, `neighborSensitivity`, `neighborSensitivity_eq_sensitivity`, `sensitivityAt_and2_ones2`, `sensitivity_and2`, `compactTruthTable`, `compositionOf`, `minSummand` |
| `Papers/arxiv_2306_14401/CompositionSensitivity.lean` | Sections 1 & 3 (Turán bound, Table 1, Theorem 3.1) | `sensitivity_le_vars`, `turan_sensitivity_lower_bound`, `card_symmetric_three`, `table1_rows_verified`, `card_max_sensitivity_three`, `theorem_3_1`, `theorem_3_1_neighbor`, `theorem_3_1_nonvacuous_four` |
| `Papers/arxiv_2306_14401/GeneratingFunction.lean` | Section 4 (Equations (1)–(5), Table 2) | `numSymmetric_eq`, `numCompositions_eq`, `eq_2_chinn_heubach`, `eq_3_chinn_heubach`, `numMaxSensitivitySymmetric_eq`, `numNoOneSymmetric_eq_two_fib`, `eq_1_T_fps`, `table2_NNoOne_fps`, `eq_4_NNoOne_fps`, `eq_1_T_gf_hasSum`, `table2_NNoOne_gf`, `eq_4_NNoOne_gf_hasSum`, `eq_5_A_gf_hasSum`, `hasFPowerSeriesOnBall_A_gf` |
| `Papers/arxiv_2306_14401/Asymptotics.lean` | Section 5 (Definition 5.1, Theorem 5.1, Equations (7)–(9)) | `AsymptoticallyApprox`, `asymptoticallyApprox_iff_isEquivalent`, `theorem_5_1_bender`, `singularTermA`, `hasAlgebraicCircleSingularities_A_gf`, `eq_8_bender_instantiation`, `eq_9_isEquivalent`, `eq_9_asymptoticallyApprox`, `ratio_maxSensitivity_tendsto_one` |

### Shared `PaperLib` Foundations Added

- `PaperLib/Combinatorics/Enumerative/CompositionWithoutOne.lean`: $1$-avoiding integer compositions, Fibonacci bijection and closed form, and run-length compositions of binary sequences.
- `PaperLib/Combinatorics/BooleanFunction/SymmetricSensitivity.lean`: compact truth tables, pointwise weight sensitivity formula, Turán's lower bound, and maximum-sensitivity characterization for symmetric Boolean functions on `Cslib` and `CslibFrontier` carriers.
- `PaperLib/Combinatorics/Analytic/BenderSingularity.lean`: Bender's algebraic singularity asymptotics theorem on the circle of convergence under standard Lean axioms.

## Formalization Notes

No source mathematical statements required modification; all compiled definitions, examples, tables, equations, and theorems in `arXiv:2306.14401` hold as stated under standard Lean axioms.
