# On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and the Stein Operators (`arXiv:2305.04932v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

In the course of formalizing *On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and the Stein Operators* by A. M. Encinas, Samir Mondal, and K. C. Sivakumar (`arXiv:2305.04932v1`, `main.tex`), five compiled statement discrepancies were identified and resolved with formal counterexamples and amended statements.

1. **Spectral-shift inequality in Theorem 1.2(h) (`main.tex:293–295`)**:
   - **Printed statement**: Under the assumption that $A$ is a $Z$-matrix represented as $A = sI - B$ with $B \ge 0$ and $s \ge \rho(B)$, item (h) states that $A$ is an invertible $M$-matrix if and only if $s < \rho(B)$.
   - **Note**: Under $s \ge \rho(B)$, the strict inequality $s < \rho(B)$ is unsatisfiable, whereas an invertible $M$-matrix is characterized by $s > \rho(B)$ (consistent with `main.tex:277` and Berman–Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Chapter 6, Theorem 2.3).
   - **Formalization & counterexample**: `Papers.arxiv_2305_04932.Matrix.isNonsingularMMatrix_iff_perronRoot_lt` proves the repaired equivalence $\rho(B) < s$, and `Papers.arxiv_2305_04932.Matrix.exists_nonsingularMMatrix_not_lt_perronRoot_fin_two` exhibits the $2 \times 2$ nonsingular $M$-matrix $A = I_2 = 1 \cdot I_2 - 0$ ($s = 1 \ge 0 = \rho(0)$) for which $s < \rho(B)$ fails.

2. **Reverse implication in Theorem 3.6 (`main.tex:493–506`)**:
   - **Printed statement**: Theorem 3.6 (`main.tex:493–496`) asserts that $A \in \mathbf{M}_n(\mathbb{R})$ is $L$-idempotent ($L_A^2 = L_A$) if and only if $A$ is diagonal and $\sigma(A) \subseteq \{0, \frac{1}{2}\}$.
   - **Note**: The proof (`main.tex:501–505`) checks $L_A^2(X) = L_A(X)$ only on the diagonal matrix units $X = E_{jj}$ and on $X = I$, without testing off-diagonal basis elements $E_{ij}$ ($i \ne j$). When $n \ge 2$ and $A = \mathrm{diag}(d_1, \dots, d_n)$ has mixed diagonal entries $d_1 = \frac{1}{2}$ and $d_2 = 0$, we have $(L_A^2(E_{12}))_{12} = (d_1 + d_2)^2 = \frac{1}{4} \ne \frac{1}{2} = (L_A(E_{12}))_{12}$, so $A$ is not $L$-idempotent. Rather, $A$ is $L$-idempotent if and only if $A = 0$ or $A = \frac{1}{2} I$.
   - **Formalization & counterexample**: `Papers.arxiv_2305_04932.Matrix.isDiag_and_diag_zero_or_half_of_isLyapunovIdempotent` proves the forward necessity, `Papers.arxiv_2305_04932.Matrix.isLyapunovIdempotent_iff_eq_zero_or_half_smul_one` proves the sharp characterization $L_A^2 = L_A \iff A = 0 \lor A = \frac{1}{2} I$, and `Papers.arxiv_2305_04932.Matrix.exists_diagonal_spectrum_not_isLyapunovIdempotent_fin_two` exhibits $A = \mathrm{diag}(\frac{1}{2}, 0)$ on $\mathbb{R}^{2 \times 2}$ as a counterexample to the converse.

3. **Omitted $\alpha \ne 0$ hypothesis for generalized $k$-potent operators in Proposition 3.14 (`main.tex:647–656`)**:
   - **Printed statement**: Definition 3.13 (`main.tex:647–649`) calls $T : \mathcal{S}^n \to \mathcal{S}^n$ generalized $k$-potent ($k \ge 2$) if $T^k = \alpha T$ for some scalar $\alpha$, and Proposition 3.14 (`main.tex:651–656`) asserts that every generalized $k$-potent operator admits a group inverse $T^{\#}$, deducing $T(x) = 0$ from $0 = T^k(x) = \alpha T(x)$.
   - **Note**: When $\alpha = 0$, $T^k = 0 \cdot T = 0$, so $T$ is nilpotent; any nonzero nilpotent operator ($T \ne 0$, $T^2 = 0$) is generalized $2$-potent with $\alpha = 0$ yet fails to have a group inverse. Group invertibility holds if and only if $\alpha \ne 0$ or $T = 0$.
   - **Formalization & counterexample**: `Papers.arxiv_2305_04932.Module.End.isGroupInvertible_iff_of_pow_eq_smul` proves the sharp equivalence $\mathrm{IsGroupInvertible}(T) \iff \alpha \ne 0 \lor T = 0$, `Papers.arxiv_2305_04932.Module.End.drazinInverse_of_pow_eq_smul_of_ne_zero` establishes $T^{\#} = \alpha^{-2} T^{2k-3}$ when $\alpha \ne 0$, and `Papers.arxiv_2305_04932.Matrix.SymmFrobenius.exists_isGeneralizedPotent_not_isGroupInvertible_fin_two` constructs the concrete operator $T(X) = X_{01} E_{00}$ on $\mathcal{S}^2(\mathbb{R})$ satisfying $T^2 = 0 \cdot T$, $T \ne 0$, and $\neg \mathrm{IsGroupInvertible}(T)$.

4. **Group inverse scalar factor for $S_A^{\#}$ when $A^2 = -I$ in the proof of Theorem 3.15(a) (`main.tex:689`)**:
   - **Printed statement**: After deriving $S_A^2 = 2 S_A$, `main.tex:689` writes: *"In fact, in this case, $S_A^{\#} = 2 S_A$."*
   - **Note**: Because $S_A^2 = 2 S_A$, we have $S_A^3 = 4 S_A$, so $S_A (2 S_A) S_A = 8 S_A \ne S_A$ whenever $S_A \ne 0$. The unique group inverse of $S_A$ is $S_A^{\#} = \frac{1}{4} S_A$, satisfying $S_A (\frac{1}{4} S_A) S_A = \frac{1}{4} S_A^3 = S_A$ and $(\frac{1}{4} S_A) S_A (\frac{1}{4} S_A) = \frac{1}{16} S_A^3 = \frac{1}{4} S_A$.
   - **Formalization & counterexample**: `Papers.arxiv_2305_04932.Matrix.drazinInverse_steinSymmMap_of_sq_eq_neg_one` proves $S_A^{\#} = \frac{1}{4} S_A$ whenever $A^2 = -I$, and `Papers.arxiv_2305_04932.Matrix.exists_sq_eq_neg_one_drazinInverse_steinSymmMap_ne_two_smul_fin_two` verifies for $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ ($A^2 = -I$) that $S_A^{\#} \ne 2 S_A$.

5. **Off-diagonal coefficient in the displayed formula for $S_A(X)$ in Example 4.3 (`main.tex:1158–1159`)**:
   - **Printed statement**: For $A = \frac{1}{\sqrt{2}} \begin{pmatrix} 0 & 1 & 0 \\ -1 & 0 & 1 \\ 0 & -1 & 0 \end{pmatrix}$ and symmetric $X = \begin{pmatrix} a & b & c \\ b & d & e \\ c & e & f \end{pmatrix}$, `main.tex:1158–1159` writes the $(2,3)$ and $(3,2)$ entries of $S_A(X)$ as $\frac{1}{2}(3e - 2b)$.
   - **Note**: Direct expansion of $(X - A X A^\top)_{23}$ yields $e - \frac{1}{2}(b - e) = \frac{1}{2}(3e - b)$ rather than $\frac{1}{2}(3e - 2b)$ (all subsequent choices of $X$, $U$, and $Y$ in Example 4.3 have $b = e = 0$, so the remainder of the example is unaffected).
   - **Formalization & counterexample**: `Papers.arxiv_2305_04932.Matrix.toMatrix_steinSymmMap_skewSteinFinThree` formalizes the corrected matrix formula with $\frac{1}{2}(3e - b)$, and `Papers.arxiv_2305_04932.Matrix.exists_skewSteinFinThree_entry_one_two_ne_printed` exhibits $X = E_{01} + E_{10}$ ($b = 1, e = 0$), where $(S_A(X))_{1,2} = -\frac{1}{2} \ne -1$.

## Source & Attribution

- **Title**: *On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and the Stein Operators*
- **Author(s)**: A. M. Encinas, Samir Mondal, K. C. Sivakumar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2305.04932 (`arXiv:2305.04932v1`); arXiv math.FA (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of `main.tex` (`arXiv:2305.04932v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. All declarations are isolated inside `namespace Papers.arxiv_2305_04932`.

The formalization covers every definition, lemma, proposition, theorem, corollary, example, remark, and summary classification entry from Sections 1–4 of the preprint:

- **Section 1 (Introduction)**: matrix group inverses, nonsingular $M$-matrix equivalences (Theorem 1.2), singular irreducible $M$-matrix properties (Theorem 1.3), range monotonicity (Definition 1.4), trivial range monotonicity (Definition 1.5), and trivial range monotonicity of singular irreducible $M$-matrices (Theorem 1.6).
- **Section 2 (Preliminaries)**: proper cones and self-duality of $\mathbb{R}^n_+$ and $\mathcal{S}^n_+$, cone-orthogonality characterizations of $Z$-matrices and $Z$-operators, the symmetric Lyapunov operator $L_A(X) = AX + XA^\top$ and Stein operator $S_A(X) = X - AXA^\top$, positive stable $Z$-operators, and the Lyapunov and Stein positive-definiteness characterizations (Theorems 2.1 and 2.2).
- **Section 3 (Main Results)**: range monotonicity and trivial range monotonicity on $\mathcal{S}^n$, Examples 3.1–3.2, idempotency of $L_A$ and $S_A$ (Lemmas 3.4, 3.7 and Theorems 3.6, 3.9, 3.10), Robert's group-inverse equivalence (Theorem 3.11), generalized $k$-potent operators (Definition 3.13, Proposition 3.14), existence of $L_A^{\#}$ and $S_A^{\#}$ under $A^2 = -I$, $A^2 = I$, $A^\top = -A$, or $A^\top = A$ (Theorem 3.15), nonnegative stability and Schur semi-stability (Remark 3.16), trivial range monotonicity for $A^2 = -I$, $A^2 = I$, and $A^\top = -A$ (Theorem 3.17), inverse and group-inverse corollaries (Corollary 3.18), and illustrative $2 \times 2$ examples (Examples 3.19–3.21).
- **Section 4 (Counterexamples)**: involutory Lyapunov counterexamples for $n = 2$ and all $n \ge 2$ (Example 4.1), skew-symmetric Stein behavior for $n = 1$ and $n = 2$ (Example 4.2), skew-symmetric Stein counterexamples for $n = 3$, $n = 4$, $n = 5$, and all $n \ge 3$ (Examples 4.3–4.5), symmetric Stein counterexample for $n = 2$ (Example 4.6), and the consolidating summary table theorem (`Matrix.summary_table_trivialRangeMonotonicity`).

Five compiled statement discrepancies in `arXiv:2305.04932v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2305.04932.lean`](Papers/arxiv_2305_04932/Umbrella.lean): Umbrella module re-exporting all six submodules and proving `Matrix.summary_table_trivialRangeMonotonicity`.
- [`MMatrixPreliminaries.lean`](Papers/arxiv_2305_04932/MMatrixPreliminaries.lean): Section 1 group inverses, nonsingular and singular irreducible $M$-matrices, and matrix range monotonicity.
- [`ZOperatorsAndStability.lean`](Papers/arxiv_2305_04932/ZOperatorsAndStability.lean): Section 2 proper cones, $Z$-operators, $L_A$ and $S_A$, and Gowda–Song / Gowda–Parthasarathy stability theorems.
- [`OperatorPreliminaries.lean`](Papers/arxiv_2305_04932/OperatorPreliminaries.lean): Section 3 symmetric operator range monotonicity, upper-triangular symmetric basis, algebraic action identities, Robert's theorem, normal operators, and generalized $k$-potent operators.
- [`LyapunovSteinIdempotency.lean`](Papers/arxiv_2305_04932/LyapunovSteinIdempotency.lean): Section 3 Part 1 idempotency characterizations for $L_A$ and $S_A$ and $2 \times 2$ range-monotonicity examples.
- [`GroupInvertibilityAndTrivialRange.lean`](Papers/arxiv_2305_04932/GroupInvertibilityAndTrivialRange.lean): Section 3 Part 2 group invertibility and trivial range monotonicity of $L_A$ and $S_A$, stability remarks, corollaries, and $2 \times 2$ illustrations.
- [`Counterexamples.lean`](Papers/arxiv_2305_04932/Counterexamples.lean): Section 4 counterexamples and inductive block extensions across all orders $n \ge 2$ and $n \ge 3$.
- `## Formalization Notes`: Formal counterexamples and amended statements for compiled statement discrepancies.
