# Closed-form formulas, determinantal expressions, recursive relations, power series, and special values of several functions used in Clark--Ismail's two conjectures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yan-Fang Li, Dongkyu Lim, and Feng Qi, *Closed-form formulas, determinantal expressions, recursive relations, power series, and special values of several functions used in Clark--Ismail's two conjectures*, `arXiv:2310.12697v1` (*Applied and Computational Mathematics*, vol. 22 (2023), No. 4, 443--465).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2310.12697v1`).

### 1. Section 4 (Theorem 2): Specialization of $G_j^{(k)}(0)$ for $k \ge j$

- **Source location**: Section 4, Theorem 2, second displayed equation (lines 381--385 of `main.tex`, `arXiv:2310.12697v1`), and its proof (lines 407--418).
- **Note**: For $k \ge j - 1$, the source states
  $$G_j^{(k)}(0) = \sum_{q=0}^{j-1} (-1)^q q! \binom{k}{q + k - j + 1} \langle j \rangle_{j - q - 1} S(q + k - j + 2, q + 1).$$
  At the boundary $k = j - 1$, this evaluates to $(j - 1)!$ and holds (`Papers.arxiv_2310_12697.iteratedDeriv_G_pred_zero_eq_sum_stirling`). For $k \ge j$, however, the singular prefactor $v^{j - k - 1 + q}$ in the general formula for $G_j^{(k)}(v)$ extracts $(k + 1 - j - q)$-th Taylor derivatives of $(v / (1 - e^{-v}))^{\ell - q + 1}$ at $v = 0$ rather than only its value $1$ at $v = 0$, and the intermediate sum claimed to vanish for $0 \le q < k - j + 1$ in the proof is non-zero in general.
- **Lean counterexamples**:
  - `Papers.arxiv_2310_12697.erratum_thm2_G_deriv_zero_counterexample` (`Papers/arxiv_2310_12697/PowerSeries.lean`): at $j = 1, k = 1$, $G_1'(0) = f_1(0) = 1/2$, whereas the stated formula evaluates to $1 \ne 1/2$.
  - `Papers.arxiv_2310_12697.erratum_thm2_intermediate_sum_counterexample` (`Papers/arxiv_2310_12697/PowerSeries.lean`): at $j = 1, k = 2, q = 1$ (satisfying $0 \le q < k - j + 1 = 2$), the intermediate sum in the proof evaluates to $-1 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2310_12697.iteratedDeriv_G_zero_eq_sum_stirling_repaired` (`Papers/arxiv_2310_12697/PowerSeries.lean`) establishes the exact Taylor-extracted formula at $v = 0$ for all $k \ge j - 1$, while `iteratedDeriv_G_zero_eq_stirling` and `iteratedDeriv_G_zero_bernoulli` give the exact closed forms for all $j \ge 1$ and $k \ge 0$.

### 2. Section 7 (Theorem 5, Equation (28)): Extraneous $k!$ Factor in $\gamma(j, k)$

- **Source location**: Section 7, Theorem 5, Equation (28) (lines 515--519 of `main.tex`, `arXiv:2310.12697v1`).
- **Note**: The proof in Section 7 (lines 525--540) begins with $k!\, \gamma(j, k) = \lim_{t \to 0} g_j^{(k)}(t)$ and correctly computes $k!\, \gamma(j, k)$ as $k!$ times the double Stirling sum, but the leading $k!$ is retained on the right-hand side of the final displayed formula (Equation (28)) for $\gamma(j, k)$ itself.
- **Lean counterexample**: `Papers.arxiv_2310_12697.erratum_thm5_gammaCoeff_counterexample` (`Papers/arxiv_2310_12697/Coefficients.lean`) proves that at $j = 1, k = 2$, $\gamma(1, 2) = 1/24$ (matching Table 2), whereas the printed right-hand side of Equation (28) evaluates to $2!\, \gamma(1, 2) = 1/12 \ne 1/24$.
- **Amended formalization**: `Papers.arxiv_2310_12697.iteratedDeriv_g_zero_eq_stirling` proves the formula with the leading $k!$ for $g_j^{(k)}(0) = k!\, \gamma(j, k)$, and `Papers.arxiv_2310_12697.gammaCoeff_eq_stirling` proves the repaired closed form for $\gamma(j, k)$ without the extraneous $k!$.

### 3. Section 10 (Theorem 9, Equation (39)): Extraneous $k!$ Factor in $\gamma(j, k) / (j!\, k!)$

- **Source location**: Section 10, Theorem 9, Equation (39) (lines 841--844 of `main.tex`, `arXiv:2310.12697v1`).
- **Note**: Obtained by substituting the Bernoulli--Stirling identity into Equation (28), the displayed Equation (39) inherits the same factor of $k!$: its right-hand side equals $\gamma(j, k) / j!$ rather than $\gamma(j, k) / (j!\, k!)$.
- **Lean counterexample**: `Papers.arxiv_2310_12697.erratum_thm9_gammaCoeff_counterexample` (`Papers/arxiv_2310_12697/Coefficients.lean`) proves that at $j = 1, k = 2$, $\gamma(1, 2) / (1!\, 2!) = 1/48$, whereas the printed right-hand side of Equation (39) evaluates to $1/24 \ne 1/48$.
- **Amended formalization**: `Papers.arxiv_2310_12697.gammaCoeff_div_factorial_eq_bernoulli` (`Papers/arxiv_2310_12697/Coefficients.lean`) proves the repaired Bernoulli--Stirling identity for $\gamma(j, k) / j!$.

## Source & Attribution

- **Title**: *Closed-form formulas, determinantal expressions, recursive relations, power series, and special values of several functions used in Clark--Ismail's two conjectures*
- **Author(s)**: Yan-Fang Li, Dongkyu Lim, Feng Qi
- **Copyright**: Copyright © 2023 Yan-Fang Li, Dongkyu Lim, Feng Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12697 (`arXiv:2310.12697v1`); DOI: https://doi.org/10.30546/1683-6154.22.4.2023.443; Applied and Computational Mathematics, vol. 22 (2023), No. 4, 443--465
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, lemma, and corollary in `Papers/arxiv_2310_12697/` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- The open conjectures discussed in Section 1 of the paper (`ClarkIsmailConjecture1`, `ClarkIsmailConjecture2`, and the Musallam--Bustoz reformulation `ClarkIsmailConjecture2FrakG`) are formalized as explicit `Prop` predicates, and their logical implications (`clarkIsmailConjecture2_implies_clarkIsmailConjecture2FrakG`, `clarkIsmailConjecture2_implies_g_pos_on_Ioo`, and `clarkIsmailConjecture2_implies_pos_on_Ioo` on $(0, 2\pi)$) are proved conditionally under `(h2 : ClarkIsmailConjecture2)` under standard Lean axioms.
- Three minor printed boundary/scaling discrepancies in `arXiv:2310.12697v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Source Section (`main.tex`) | Lean Module (`Papers.arxiv_2310_12697.*`) | Contents |
|:--- |:--- |:--- |
| Section 1 (Equations (2), (3), (5)–(7)) | `Defs` | Definitions of $F_1(v)$, $F_j(v)$, $G_j(v)$, $f_j(v)$, $g_j(v)$, $\gamma(j, k)$, and $\mathfrak{g}_j(v)$; complete monotonicity of $F_1$; smoothness and real-analyticity on $\lvert v \rvert < 2\pi$; Bernoulli generating-series expansions; low-order derivatives at $v = 0$. |
| Sections 2, 3, 4 & 10 (Equation (12); Theorems 1, 2, 8; Theorem 9, Equation (38)) | `PowerSeries` | Closed-form Stirling derivative formula for $(1 - e^{-v})^{-1}$; Stirling-number evaluation of $G_j^{(k)}(0)$ and Maclaurin series of $f_j(v)$; closed-form Stirling expansions of $G_j^{(k)}(v)$ and $f_j(v)$ for $v \ne 0$; repaired $v = 0$ Taylor extraction for Section 4; Bernoulli-number series for $f_j(v) / j!$. |
| Sections 5, 6, 9 & 12 (Theorems 3, 4, 7; Remarks 2, 5, 6) | `Determinants` | Lower-Hessenberg determinantal expressions for $G_j^{(k)}(v)$ and $f_j(v)$; Cahill--Leibniz recursive relations; inverse-factorial Toeplitz--Hessenberg determinant $(-1)^{j+1} B_{j+1} / (j + 1)!$ via both Wronski's power-series reciprocal formula and block determinant reduction; bordered Bernoulli determinant; Qi--Kouba--Kaddoura binomial Hessenberg determinant $(\theta)_j / j!$. |
| Sections 7, 8, 10 & 12 (Theorems 5, 6, 9; Tables 2 & 3) | `Coefficients` | Closed-form Stirling and Bernoulli formulas for $\gamma(j, k)$ and $C(j, k)$; convergent Maclaurin expansion of $\mathfrak{g}_j(v)$ on $\lvert v \rvert < 2\pi$; concrete table entries for $\gamma(j, k)$ and $C(j, k)$. |
| Sections 1, 11 & 12 (Conjectures 1 & 2; Theorem 10; Remark 8, Equation (44)) | `LogConvexity` | Odd and even derivative values of $f_j$ at $0$; logarithmic convexity of $\lvert f_j^{(2k-1)}(0)\rvert$ ($j \ge 1$) and of the extended sequence $\lvert f_j(0)\rvert, \lvert f_j'(0)\rvert, \lvert f_j^{(3)}(0)\rvert, \dots$ ($j \ge 6$, with sharpness at $1 \le j \le 5$); Clark--Ismail's conjectures and implications on $(0, 2\pi)$; Alzer's lower bound for $(-1)^{j+1} B_{2j}$. |
