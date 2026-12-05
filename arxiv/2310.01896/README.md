# Computing the Mittag-Leffler Function of a Matrix Argument (`arXiv:2310.01896v1`)

Lean 4 formalization of João R. Cardoso, *Computing the Mittag-Leffler Function of a Matrix Argument*, [`arXiv:2310.01896v1`](https://arxiv.org/abs/2310.01896) (`Cardoso_ML_function.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Content |
|:--- |:--- |
| [`Papers.arxiv_2310_01896`](Papers/arxiv_2310_01896/) | Root export importing all six paper modules |
| [`Papers.arxiv_2310_01896.Defs`](Papers/arxiv_2310_01896/Defs.lean) | Matrix Mittag-Leffler power series $E_{\alpha,\beta}(A)$ (eqs. `(1.1)`, `(2.1)`), Taylor partial sums and remainder $R_m(A)$ (eq. `(3.1)`), subordinate matrix norms, unitary similarity $E_{\alpha,\beta}(U T U^\ast) = U E_{\alpha,\beta}(T) U^\ast$, block-diagonal compatibility, commutativity $E_{\alpha,\beta}(T) T = T E_{\alpha,\beta}(T)$, and $1\times 1$ / $2\times 2$ triangular evaluations |
| [`Papers.arxiv_2310_01896.TaylorBounds`](Papers/arxiv_2310_01896/TaylorBounds.lean) | Propositions 3.1, 3.2 (repaired), and 3.3, overflow-guarded degree selection (Algorithm 3.1, eqs. `(3.4)`–`(3.5)`), and baby-step/giant-step (Paterson–Stockmeyer) polynomial evaluation |
| [`Papers.arxiv_2310_01896.ContourBounds`](Papers/arxiv_2310_01896/ContourBounds.lean) | Contour center $z_0 = \mathrm{tr}(T)/n$ (eq. `(4.3)`), spectral spread $d$ (eq. `(4.4)`), Cauchy circle integral formula for $E_{\alpha,\beta}(T)$ (eqs. `(1.2)`, `(4.1)`, `(4.2)`), integrand factorization $g(t) = g_1(t) g_2(t) g_3(t)$ (eqs. `(4.10)`–`(4.12)`), and derivatives $g'(t), g''(t)$ (repaired eq. `(4.13)`) |
| [`Papers.arxiv_2310_01896.ResolventBounds`](Papers/arxiv_2310_01896/ResolventBounds.lean) | Proposition 4.1 Frobenius-norm bound on $((z_0 + r e^{it})I - T)^{-k}$ (eq. `(4.15)`) and the second-derivative Frobenius bound (repaired eq. `(4.17)`) |
| [`Papers.arxiv_2310_01896.SchurParlettTrapezoid`](Papers/arxiv_2310_01896/SchurParlettTrapezoid.lean) | Ordered Schur decomposition with well-separated blocks (eqs. `(5.1)`–`(5.2)`, `(5.6)`), block Parlett recurrence (eq. `(5.4)`), Sylvester solvability criterion (eq. `(5.5)`), composite trapezoidal rule doubling (repaired eq. `(5.7)`), real-matrix conjugate symmetry (Sec. 5.2), $O(m^{-2})$ quadrature error bound (eq. `(4.8)`), exact Schur reconstruction, relative error comparison (`err-GP` vs. `rel-err`), and Table 1 eigenvalue lists |
| [`Papers.arxiv_2310_01896.Errata`](Papers/arxiv_2310_01896/Errata.lean) | Compiling counterexamples and adjusted formulations for the four formalization notes in `arXiv:2310.01896v1` |

## Fidelity Table

| Paper Ref | Paper Statement | Lean 4 Declaration | Binder / Hypothesis Check | Carrier Fidelity | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Eqs. `(1.1)`, `(2.1)` | $E_{\alpha,\beta}(A) = \sum_{k=0}^\infty \Gamma(\alpha k + \beta)^{-1} A^k$ | `matrixMittagLeffler`, `hasSum_matrixMittagLeffler` | $\alpha > 0$, $\beta \in \mathbb{R}$, $A \in \mathbb{C}^{n\times n}$ | `Matrix n n ℂ`, `Complex.Gamma` | Proved | Converges for every $A \in \mathbb{C}^{n\times n}$ |
| Sec. 1, Sec. 5.1 | $E_{\alpha,\beta}(U T U^\ast) = U E_{\alpha,\beta}(T) U^\ast$, block-diagonal & commutation | `matrixMittagLeffler_conj_unitary`, `matrixMittagLeffler_blockDiagonal`, `commute_matrixMittagLeffler_self` | $\alpha > 0$, $U \in U(n)$ | `Matrix.unitaryGroup n ℂ`, `Matrix.fromBlocks` | Proved | Exact unitary & block invariance |
| Alg. 5.2 Steps 3(a)–(b) | $1\times 1$ and $2\times 2$ upper-triangular closed forms | `matrixMittagLeffler_finOne_apply`, `matrixMittagLeffler_finTwo_of_ne` | $\alpha > 0$, $t_{11} \neq t_{22}$ | `Matrix (Fin 1) (Fin 1) ℂ`, `Matrix (Fin 2) (Fin 2) ℂ` | Proved | Divided-difference off-diagonal entry |
| Eq. `(3.1)` | $R_m(A) = \|E_{\alpha,\beta}(A) - \sum_{k=0}^m \Gamma(\alpha k+\beta)^{-1} A^k\|$ | `taylorPartialSum`, `taylorRemainder`, `norm_taylorRemainder_le_tsum` | Subordinate norm $\|\cdot\|$, $\alpha > 0, \beta > 0$ | `IsSubordinateMatrixNorm normFn` | Proved | Instantiated on $\ell^2$ and $\ell^\infty$ operator norms |
| Prop. 3.1 | If $\|A\| < 1$ and $m \ge \max\{\lceil\frac{2-\beta}{\alpha}+1\rceil, \lceil\frac{\ln(\epsilon(1-\|A\|))}{\ln\|A\|}\rceil+1\}$, then $R_m(A) \le \epsilon$ | `norm_taylorRemainder_le_of_ceil_bound` | $\alpha > 0, \beta > 0, \epsilon > 0, 0 < \|A\| < 1$ | `IsSubordinateMatrixNorm normFn` | Proved | Exact ceiling threshold |
| Prop. 3.2, Eq. `(3.2)` | Termwise remainder bound from $\|A^{m+1}\|/\Gamma(\alpha(m+1)+\beta) \le \mu$ | `norm_taylorRemainder_le_of_term_bound_of_two_le`, `prop32_printed_bound_false` | $\alpha > 0, \beta > 0, \|A\| < 1, \mu > 0$, $2 \le \alpha(m+1)+\beta$ | `IsSubordinateMatrixNorm normFn` | Proved (Repaired) | Sharp bound $\mu / (1 - \|A\|)$ and $\Gamma$ monotonicity threshold; see `## Formalization Notes` |
| Prop. 3.3, Eq. `(3.3)` | If $\Gamma(\alpha k + \beta) \ge a^k$ ($k \ge m$) and $b = \|A\|/a < 1$, $R_m(A) \le b^{m+1}/(1-b)$ | `norm_taylorRemainder_le_of_gamma_ge_pow` | $\alpha > 0, \beta > 0, a > 0, \|A\|/a < 1$ | `IsSubordinateMatrixNorm normFn` | Proved | Valid even when $\|A\| \ge 1$ |
| Alg. 3.1, Eqs. `(3.4)`–`(3.5)` | Overflow-guarded Taylor degree selection ($m_{\max} = \lfloor(171.624-\beta)/\alpha\rfloor$, $a = 2\|A\|$) | `taylorAlg31Select`, `taylorAlg31_error_bound` | $\alpha > 0, \beta > 0, 0 < \epsilon < 1$ | `IsSubordinateMatrixNorm normFn` | Proved | Guarantees truncation error $\le \epsilon$ upon acceptance |
| Sec. 3, p. 8 | Paterson–Stockmeyer baby-step/giant-step polynomial evaluation | `patersonStockmeyerEval`, `patersonStockmeyerEval_eq_taylorPartialSum` | $s \ge 1$, $m \in \mathbb{N}$ | `Matrix n n ℂ` | Proved | Exact algebraic equality with `taylorPartialSum` |
| Eqs. `(1.2)`, `(4.1)`–`(4.4)` | Cauchy circle integral $E_{\alpha,\beta}(T) = \frac{1}{2\pi}\int_0^{2\pi} r e^{it} E_{\alpha,\beta}(z_0+r e^{it})((z_0+r e^{it})I - T)^{-1}\,dt$ | `contourCenter`, `spectralSpread`, `matrixMittagLeffler_eq_circleIntegral`, `matrixMittagLeffler_eq_intervalIntegral_cauchy` | $T$ upper triangular, $\alpha > 0$, $d < r$ | `circleIntegral`, `intervalIntegral` | Proved | Proved via residue integral over disk enclosing $\sigma(T)$ |
| Eqs. `(4.10)`–`(4.13)` | Integrand factorization $g(t) = g_1(t)g_2(t)g_3(t)$ and derivatives $g'(t), g''(t)$ | `cauchyFactor1`–`cauchyFactor3`, `hasDerivAt_cauchyIntegrand`, `hasDerivAt_cauchyIntegrandDeriv` | $T$ upper triangular, $\alpha > 0, r > 0$ | `HasDerivAt`, `deriv` | Proved (Repaired) | Uses true Leibniz term $g''_1 g_2$; see `## Formalization Notes` |
| Prop. 4.1, Eq. `(4.15)` | $\|(z(t)I - T)^{-k}\|_F \le c \|(I - |N|)^{-1}\|_F$ for $r > \delta > d$ | `frobenius_norm_resolvent_pow_le` | $T$ upper triangular, $d < \delta < r, k \ge 1$ | `Matrix.Norms.Frobenius` | Proved | Proved via nilpotent resolvent expansion and composition counting |
| Eq. `(4.17)` | Scalar-factorizable second-derivative bound $\|g''(r,t)\|_F \le (\dots)\gamma$ | `frobenius_norm_cauchyIntegrandDeriv2_le` | $T$ upper triangular, $\alpha > 0, d < \delta < r$ | `Matrix.Norms.Frobenius` | Proved (Repaired) | Uses true $g''_1 g_2$ coefficient; see `## Formalization Notes` |
| Eqs. `(5.1)`–`(5.2)`, `(5.6)` | Ordered blocked Schur decomposition with $\delta$-separated diagonal blocks | `IsBlockUpperTriangular`, `IsWellSeparatedBlockSpectrum`, `exists_ordered_schur_triangular` | $A \in \mathbb{C}^{n\times n}$ | `Matrix.unitaryGroup n ℂ`, `OrderedSchur` | Proved | Built on `OrderedSchur` |
| Eqs. `(5.4)`–`(5.5)` | Block Parlett recurrence and Sylvester unique solvability | `block_parlett_recurrence`, `existsUnique_sylvester_iff_disjoint_spectrum` | $F T = T F$, block-upper-triangular $T$ | `Matrix.sylvesterMap`, `CoupledSylvester` | Proved | Equivalent to disjoint block spectra |
| Eq. `(4.8)` | Composite trapezoidal rule error $\epsilon_T \le \frac{8\pi^3}{12 m^2} M_1$ | `frobenius_norm_integral_sub_trapezoidalSum_le` | $m \ge 1$, $C^2$ integrand on $[0, 2\pi]$ | `Matrix.Norms.Frobenius`, `intervalIntegral` | Proved | $O(m^{-2})$ quadrature error bound |
| Eqs. `(4.6)`, `(5.7)`, Sec. 5.2 | Trapezoidal rule doubling $\mathcal{T}_{2m}(g)$ and real-matrix conjugate symmetry $\mathcal{T}_{2p}(g) = \widetilde{\mathcal{T}}_p(g) + \overline{\widetilde{\mathcal{T}}_p(g)}$ | `trapezoidalSum_two_mul`, `trapezoidalSum_two_mul_eq_add_conj` | $T \in \mathbb{R}^{n\times n}$ for conjugate symmetry | `Matrix n n ℂ`, `Matrix n n ℝ` | Proved (Repaired) | Includes $\frac{1}{2}$ and $\frac{\pi}{m}$ factors in eq. `(5.7)`; see `## Formalization Notes` |
| Alg. 5.2 | Unitary Schur-Parlett reconstruction $U F U^\ast = E_{\alpha,\beta}(A)$ | `schurReconstruct_exact`, `alg53_sharp_repair` | $A = U T U^\ast$, $\alpha > 0$ | `Matrix.unitaryGroup n ℂ` | Proved (Repaired) | Consistent $2\pi$ block scaling across all block sizes; see `## Formalization Notes` |
| Sec. 6, Table 1 | Error metrics `rel-err` vs. `err-GP` ($\mathrm{err\text{-}GP} \le \mathrm{rel\text{-}err}$) and Table 1 test-matrix eigenvalue lists $A_1,\dots,A_4$ | `standardRelErr`, `gpRelErr`, `gpRelErr_le_standardRelErr`, `table1EigA₁`–`table1EigA₄` | $E_{\alpha,\beta}(A) \neq 0$ | `Matrix.Norms.Frobenius` | Proved | Empirical CPU timing measurements in Sec. 6 are benchmark observations |

## Scope

- All mathematical definitions, propositions, equations, algorithms, and error-metric inequalities in `arXiv:2310.01896v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Four typographical/mathematical discrepancies in the source preprint are amended in the main theorems and accompanied by compiling counterexamples in [`Papers.arxiv_2310_01896.Errata`](Papers/arxiv_2310_01896/Errata.lean) and `## Formalization Notes`.
- Empirical MATLAB runtime timings and randomized floating-point experiment plots in Section 6 (`Figures 6–9a`) are benchmark observations rather than mathematical theorems; the mathematical definitions (`rel-err`, `err-GP`) and Table 1 prescribed eigenvalue multisets are formalized.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in João R. Cardoso, *Computing the Mittag-Leffler Function of a Matrix Argument*, `arXiv:2310.01896v1` (`Cardoso_ML_function.tex`), together with Lean 4 counterexamples and amended statements in [`Papers.arxiv_2310_01896.Errata`](Papers/arxiv_2310_01896/Errata.lean).

### 1. Proposition 3.2 (Section 3, eq. `(3.2)`)

- **Source location**: `Cardoso_ML_function.tex`, Section 3, Proposition 3.2 and eq. `(3.2)`.
- **Printed statement**: Assuming $\|A\| < 1$, $\mu > 0$, and $\|A^{m+1}\| / \Gamma(\alpha(m+1)+\beta) \le \mu$, the proposition concludes $R_m(A) \le \mu \frac{\|A\|}{1 - \|A\|}$, with proof step $\Gamma(\alpha(m+1)+\beta) < \Gamma(\alpha(m+2)+\beta)$.
- **Note**:
  1. **Omitted factor $1 / \|A\|$**: In $R_m(A) = \|\sum_{k=m+1}^\infty \Gamma(\alpha k+\beta)^{-1} A^k\|$, the leading $k = m+1$ term is bounded by $\mu$ (not $\mu\|A\|$), and the $k = m+j$ term ($j \ge 1$) is bounded by $\mu\|A\|^{j-1}$, so the geometric series sums to $\sum_{j=1}^\infty \mu \|A\|^{j-1} = \frac{\mu}{1 - \|A\|}$. For $A = [[1/2]] \in \mathbb{C}^{1\times 1}$, $\alpha = 1$, $\beta = 2$, $m = 0$, and $\mu = 1/4$, all hypotheses hold ($\|A\| = 1/2 < 1$ and $\|A^1\|/\Gamma(3) = 1/4 = \mu$), yet $R_0(A) = 2 e^{1/2} - 3 \ge 7/24 > 1/4 = \mu \frac{\|A\|}{1 - \|A\|}$.
  2. **Non-monotonicity of $\Gamma$ on $(0, 2)$**: Euler's Gamma function decreases on $(0, x_{\min})$ ($x_{\min} \approx 1.4616$), so $\Gamma(\alpha(m+1)+\beta) < \Gamma(\alpha(m+2)+\beta)$ can fail when $\alpha(m+1)+\beta < 2$ (e.g. $\alpha = 1/2$, $\beta = 1/2$, $m = 0$, where $\Gamma(1) = 1 > \Gamma(3/2)$).
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2310_01896.prop32_printed_bound_false` and `Papers.arxiv_2310_01896.prop32_gamma_monotonicity_false` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2310_01896.norm_taylorRemainder_le_of_term_bound_of_two_le` in [`TaylorBounds.lean`](Papers/arxiv_2310_01896/TaylorBounds.lean) (and `prop32_sharp_repair` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean)), proving $R_m(A) \le \frac{\mu}{1 - \|A\|}$ whenever $2 \le \alpha(m+1)+\beta$.

### 2. Second Derivative of the Cauchy Integrand (Section 4, eqs. `(4.13)` and `(4.17)`)

- **Source location**: `Cardoso_ML_function.tex`, Section 4, equations `(4.13)` and `(4.17)`.
- **Printed statement**: Equation `(4.13)` prints
  $$g''(t) = \left[g_1(t)g''_2(t) + 2g'_1(t)g'_2(t) + g_1(t)g''_2(t)\right]g_3(t) + 2\left[g'_1(t)g_2(t) + g_1(t)g'_2(t)\right]g'_3(t) + g_1(t)g_2(t)g''_3(t),$$
  and equation `(4.17)` repeats the same bracket inside the first absolute-value factor.
- **Note**: In the Leibniz expansion of $(g_1 g_2)''$, the term $g_1(t)g''_2(t)$ is printed twice in place of $g''_1(t)g_2(t) + 2g'_1(t)g'_2(t) + g_1(t)g''_2(t)$. At $T = 0 \in \mathbb{C}^{1\times 1}$, $\alpha = \beta = 1$, $r = 1$, $t = 0$, $g_1(0)g''_2(0) = (-1 + i)e \neq -e = g''_1(0)g_2(0)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2310_01896.eq49_printed_second_deriv_false` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2310_01896.hasDerivAt_cauchyIntegrandDeriv` in [`ContourBounds.lean`](Papers/arxiv_2310_01896/ContourBounds.lean) and `Papers.arxiv_2310_01896.frobenius_norm_cauchyIntegrandDeriv2_le` in [`ResolventBounds.lean`](Papers/arxiv_2310_01896/ResolventBounds.lean) (and `eq49_sharp_repair` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean)).

### 3. Composite Trapezoidal Rule Node-Doubling Identity (Algorithm 5.1, eq. `(5.7)`)

- **Source location**: `Cardoso_ML_function.tex`, Section 5.2, Algorithm 5.1 Step 3, equation `(5.7)`.
- **Printed statement**: $\mathcal{T}_{2m}(g) = \mathcal{T}_m(g) + \sum_{k=0}^{m-1} g(t_{2k+1})$, where $\mathcal{T}_m(g) := \frac{2\pi}{m}\sum_{k=1}^m g(t_k)$ (eq. `(4.6)`).
- **Note**: Doubling the subdivision count $m \mapsto 2m$ halves the quadrature step size from $\frac{2\pi}{m}$ to $\frac{2\pi}{2m} = \frac{\pi}{m}$, so $\mathcal{T}_m(g)$ must be multiplied by $\frac{1}{2}$ and the new odd-node sum $\sum_{k=0}^{m-1} g(t_{2k+1})$ must be multiplied by $\frac{\pi}{m}$. For $T = 0 \in \mathbb{C}^{1\times 1}$, $\alpha = \beta = 1$, $r = 1$, $m = 1$, $\mathcal{T}_2(g) = [[\pi(e^{-1} + e)]] \neq [[(2\pi + 1)e + e^{-1}]]$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2310_01896.eq57_printed_trapezoid_false` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2310_01896.trapezoidalSum_two_mul` in [`SchurParlettTrapezoid.lean`](Papers/arxiv_2310_01896/SchurParlettTrapezoid.lean) (and `eq57_sharp_repair` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean)), proving $\mathcal{T}_{2m}(g) = \frac{1}{2}\mathcal{T}_m(g) + \frac{\pi}{m}\sum_{k=0}^{m-1} g(t_{2k+1})$.

### 4. $2\pi$ Scaling Consistency in Algorithm 5.2 (Section 5.3)

- **Source location**: `Cardoso_ML_function.tex`, Section 5.3, Algorithm 5.2 Steps 3(a)–(c), Step 4, and Step 5.
- **Printed statement**: Steps 3(a) ($n_k = 1$) and 3(b) ($n_k = 2$) compute $F_{kk} = E_{\alpha,\beta}(T_{kk})$, whereas Step 3(c) ($n_k \ge 3$) approximates $F_{kk} \approx \int_0^{2\pi} G_k(t)\,dt = 2\pi E_{\alpha,\beta}(T_{kk})$, Step 4 fills the off-diagonal blocks of $F = 2\pi E_{\alpha,\beta}(T)$, and Step 5 outputs $E_{\alpha,\beta}(A) \approx \frac{1}{2\pi} U F U^\ast$.
- **Note**: Steps 3(a) and 3(b) omit the $2\pi$ factor present in Step 3(c) and assumed by Steps 4–5. For $A = 0 \in \mathbb{C}^{1\times 1}$ and $\alpha = \beta = 1$, Steps 3(a) and 5 produce $\frac{1}{2\pi}[[1]] \neq [[1]] = E_{1,1}(0)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2310_01896.alg53_printed_scaling_false` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean).
  - Adjusted formulation: `Papers.arxiv_2310_01896.schurReconstruct_exact` in [`SchurParlettTrapezoid.lean`](Papers/arxiv_2310_01896/SchurParlettTrapezoid.lean) and `Papers.arxiv_2310_01896.alg53_sharp_repair` in [`Errata.lean`](Papers/arxiv_2310_01896/Errata.lean), scaling all diagonal blocks consistently by $2\pi$ before dividing by $2\pi$ in Step 5.

## Source & Attribution

- **Title**: *Computing the Mittag-Leffler Function of a Matrix Argument*
- **Author / Creator**: João R. Cardoso
- **Source**: [`arXiv:2310.01896v1`](https://arxiv.org/abs/2310.01896) (`Cardoso_ML_function.tex`, 2023-10-03)
- **Copyright**: Copyright © 2023 João R. Cardoso (retained under CC BY 4.0)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided as-is without warranties of any kind, per Section 5 of the CC BY 4.0 Public License.
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source preprint into Lean 4 (with repairs documented in `## Formalization Notes`). No endorsement by the original author is implied.
