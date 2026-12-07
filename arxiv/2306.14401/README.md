# On the Distribution of Sensitivities of Symmetric Boolean Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **"On the distribution of sensitivities of symmetric Boolean functions"** by Jon T. Butler, Tsutomu Sasao, and Shinobu Nagayama (`arXiv:2306.14401v1`), verified end-to-end under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the distribution of sensitivities of symmetric Boolean functions*
- **Author(s)**: Jon T. Butler, Tsutomu Sasao, Shinobu Nagayama
- **Copyright**: Copyright © 2023 Jon T. Butler, Tsutomu Sasao, Shinobu Nagayama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.14401 (`arXiv:2306.14401v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For an $n$-variable Boolean function $f : \{0, 1\}^n \to \{0, 1\}$, its pointwise sensitivity $s(f, \vec x)$ counts the single-bit flips of $\vec x$ that change $f(\vec x)$, and its sensitivity $s(f) = \max_{\vec x} s(f, \vec x)$ satisfies $\lceil (n + 1) / 2 \rceil \le s(f) \le n$ whenever $f$ is symmetric and nonconstant (Turán 1984). Butler, Sasao, and Nagayama determine the exact number $a_n$ and asymptotic proportion of $n$-variable symmetric Boolean functions attaining the maximum sensitivity $s(f) = n$:

1. **Run-length composition criterion (Theorem 3.1)**: Associating to a symmetric Boolean function $f$ its compact truth table $(f(0), f(1), \dots, f(n)) \in \{0, 1\}^{n + 1}$ and the integer composition of $n + 1$ formed by its maximal constant runs, $s(f) = n$ holds if and only if the smallest summand of that composition equals $1$.
2. **Exact Fibonacci count and ordinary generating functions (Section 4)**: Using Chinn and Heubach's Fibonacci recurrence $C(n, \hat{1}) = C(n - 1, \hat{1}) + C(n - 2, \hat{1})$ ($n \ge 2$) for compositions avoiding $1$, there are $2 F_n$ symmetric $n$-variable Boolean functions of sensitivity strictly less than $n$ and $a_n = 2^{n + 1} - 2 F_n$ of maximum sensitivity $n$, with $N_{\hat{1}}(z) = \sum_{n = 0}^{\infty} 2 F_n z^n = \frac{2z}{1 - z - z^2}$ on $|z| < (\sqrt{5} - 1) / 2$ and
   $$A(z) = \sum_{n = 1}^{\infty} a_n z^n = \frac{4z}{1 - 2z} - \frac{2z}{1 - z - z^2} \qquad (|z| < 1 / 2).$$
3. **Algebraic singularity asymptotics (Section 5)**: Proving Bender's algebraic singularity theorem (Theorem 5.1, Bender 1974 Theorem 2) from first principles for complex exponents $\omega_k \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ with weights $\mathrm{Re}(\omega_k)$ via Euler's Gamma limit formula, difference-quotient Taylor expansions, and Cauchy derivative bounds, and applying it to $A(z)$ at its dominant pole $\alpha_1 = 1 / 2$ of exponent $\omega_1 = 1$, yields $a_n \sim 2^{n + 1}$ ($\lim_{n \to \infty} a_n / 2^{n + 1} = 1$).

## Module & Declaration Map

| Module | Source Coverage | Key Declarations (`namespace Papers.arxiv_2306_14401`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2306_14401/Defs.lean` | Section 2 (Definitions 2.1–2.2, Examples 2.1–2.2) | `IsPermSymmetric`, `IsSymmetric`, `isSymmetric_iff_isPermSymmetric`, `and2`, `isSymmetric_and2`, `IsNeighbor`, `neighborSensitivityAt`, `neighborSensitivity`, `neighborSensitivity_eq_sensitivity`, `sensitivityAt_and2_ones2`, `sensitivity_and2`, `compactTruthTable`, `compositionOf`, `minSummand` |
| `Papers/arxiv_2306_14401/CompositionSensitivity.lean` | Sections 1 & 3 (Turán bound, Table 1, Theorem 3.1) | `sensitivity_le_vars`, `turan_sensitivity_lower_bound`, `card_symmetric_three`, `table1_rows_verified`, `card_max_sensitivity_three`, `theorem_3_1`, `theorem_3_1_neighbor`, `theorem_3_1_nonvacuous_four` |
| `Papers/arxiv_2306_14401/GeneratingFunction.lean` | Section 4 (Equations (1)–(5), Table 2) | `numSymmetric_eq`, `numCompositions_eq`, `eq_2_chinn_heubach`, `eq_3_chinn_heubach`, `numMaxSensitivitySymmetric_eq`, `numNoOneSymmetric_eq_two_fib`, `eq_1_T_fps`, `table2_NNoOne_fps`, `eq_4_NNoOne_fps`, `eq_1_T_gf_hasSum`, `eq_1_T_gf_hasSum_from_zero`, `table2_NNoOne_gf`, `eq_4_NNoOne_gf_hasSum`, `hasFPowerSeriesOnBall_NNoOne_gf`, `eq_5_A_gf_hasSum`, `eq_5_A_gf_hasSum_from_zero`, `hasFPowerSeriesOnBall_A_gf` |
| `Papers/arxiv_2306_14401/BenderTheorem.lean` | Section 5 (Theorem 5.1 / Bender 1974 Theorem 2) | `AlgebraicSingularTerm`, `AlgebraicSingularTerm.weight`, `HasAlgebraicCircleSingularities`, `choose_sub_mainTerm_isLittleO_complex`, `HasAlgebraicCircleSingularities.coeff_sub_sum_isLittleO`, `HasAlgebraicCircleSingularities.coeff_sub_dominant_sum_isLittleO` |
| `Papers/arxiv_2306_14401/Asymptotics.lean` | Section 5 (Definition 5.1, Theorem 5.1, Equations (6)–(10)) | `AsymptoticallyApprox`, `asymptoticallyApprox_iff_isEquivalent`, `theorem_5_1_bender`, `singularTermA`, `hasAlgebraicCircleSingularities_A_gf`, `eq_8_bender_instantiation`, `eq_9_isEquivalent`, `eq_9_asymptoticallyApprox`, `ratio_maxSensitivity_tendsto_one` |

### Shared `PaperLib` Foundations Used

- `PaperLib/Combinatorics/Enumerative/CompositionWithoutOne.lean`: $1$-avoiding integer compositions, Fibonacci bijection and closed form, and run-length compositions of binary sequences.
- `PaperLib/Combinatorics/BooleanFunction/SymmetricSensitivity.lean`: compact truth tables, pointwise weight sensitivity formula, Turán's lower bound, and maximum-sensitivity characterization for symmetric Boolean functions on `Cslib` and `CslibFrontier` carriers.

## Formalization Notes

- **Zero-variable generating-function convention (`TOC_Submitted.tex:186-188, 192-195, 295-298`)**: On $n = 0$ variables, `Cslib.BooleanFunction 0` has two constant functions, both symmetric of sensitivity $0 = n$, so `numSymmetric 0 = 2`, `numNoOneSymmetric 0 = 0`, and `numMaxSensitivitySymmetric 0 = 2`. By contrast, Equation (1) ($T(z) = \frac{4z}{1 - 2z} = 4z + 8z^2 + \cdots$, `TOC_Submitted.tex:194`) and Equation (5) ($A(z) = \frac{4z}{1 - 2z} - \frac{2z}{1 - z - z^2}$, `TOC_Submitted.tex:297`) have constant term $0$, following the paper's $n \ge 1$ enumeration convention despite writing $a_0 + a_1 z + \cdots$ at `TOC_Submitted.tex:187`. Accordingly, `T_fps`, `ogfCoeffT`, and `ogfCoeffA` set the $n = 0$ coefficient to $0$ (matching `numSymmetric n` and `numMaxSensitivitySymmetric n` for all $n \ge 1$), while `eq_1_T_gf_hasSum_from_zero` and `eq_5_A_gf_hasSum_from_zero` record the unshifted $n \ge 0$ series $2 + T(z)$ and $2 + A(z)$.
- **Section 5 parameter typography (`TOC_Submitted.tex:331`)**: At `TOC_Submitted.tex:331`, the text writes $\omega_1 = 4 \cdot (1 / 2) = 2$ (computing the analytic factor value $g_1(\alpha_1) = 2$ rather than the pole order $\omega_1 = 1$), whereas Equation (9) (`TOC_Submitted.tex:336`) substitutes the true values $g_1(1 / 2) = 2$ and $\omega_1 = 1$; the Lean formalization uses $\omega_1 = 1$ and $g_1(z) = 4z$ (`singularTermA`).
