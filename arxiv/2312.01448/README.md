# Driven Transparent Quantum Graphs (`arXiv:2312.01448v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical constructions, derivations, boundary conditions, and spectral results in `main.tex` (`arXiv:2312.01448v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers and labels below refer to the compiled body of `main.tex` (`arXiv:2312.01448v1`, lines 1–643 up to `\end{document}`).

### 1. Potential Sign in Eq. (2) and Intermediate Gauge Step (`eq::2`, line 112; line 143)

- **Source text**: Eq. (`eq::1`, line 99) writes the stationary Schrödinger equation $(-\mathrm{d}^2/\mathrm{d}x^2 + V)\varphi = E\varphi$, whereas Eq. (`eq::2`, line 112) writes the time-dependent equation $\mathrm{i}\partial_t u + \partial_x^2 u + V u = 0$. Substituting $u(x,t) = \varphi(x)e^{-\mathrm{i}Et}$ into the printed `+ V u` sign yields $(-\partial_x^2 - V)\varphi = E\varphi$ rather than `eq::1`. In addition, line 143 omits the factor $\mathrm{i}$ on the right-hand side of $\mathrm{i}\sqrt{\mathrm{i}\partial_t + V}\, u = \sqrt{E - V}(\varphi e^{-\mathrm{i}Et})$, while Eq. (`tbc1d1`, line 147) restores $\mathrm{i}$.
- **Formalization**: `timeHarmonicWave_solves_tdse_iff` (`TBC1D.lean`) establishes the exact equivalence with the corrected sign $\mathrm{i}\partial_t u + \partial_x^2 u - V u = 0$, and `eq2_printed_sign_erratum` gives an explicit constant-potential counterexample (`V ≡ 1, E = 1, φ ≡ 1`) satisfying `SolvesSchrodinger1D V E φ` while violating the printed `+ V u` form of `eq::2`. Furthermore, `tbc1d1_not_exact_harmonicOscillator` confirms that `tbc1d1` is an asymptotic approximation rather than an exact boundary identity for the confined harmonic oscillator ground state (`ω = 1, E = 1/2, x_r = 5`).

### 2. Missing Scale Factors in the Harmonic-Oscillator TBC Matrix (`eq::syst`, lines 192–210)

- **Source text**: For $H = -\frac{1}{2}\frac{\mathrm{d}^2}{\mathrm{d}x^2} + \frac{1}{2}\omega^2 x^2$, differentiating the Kummer basis functions (`eq:SE_stat`, lines 174–179) yields factors of $2\omega x$ in the derivative of $M(a; 1/2; \omega x^2)$ and $2\omega$ (with $\omega^{1/2}$) in the derivative of $\omega^{1/2} x M(a; 3/2; \omega x^2)$, and rewriting $H\phi = E\phi$ in the form of `eq::1` gives $-\phi'' + \omega^2 x^2 \phi = 2 E \phi$ (scaling the TBC square root to $\sqrt{2(E - \frac{1}{2}\omega^2 x^2)}$). The printed matrix entries $h_{11}, h_{12}, h_{21}, h_{22}$ in lines 192–210 omit the $2\omega x_l$ / $2\omega x_r$ factors in the second terms of $h_{11}, h_{21}$, omit $2\omega$ (and $\omega^{1/2}$) in $h_{12}, h_{22}$, and omit the factor of $2$ inside the square root.
- **Formalization**: `hoTBCMatrix` (`TBC1D.lean`) defines the exact $2 \times 2$ TBC matrix derived from `deriv_hoEvenMode` and `deriv_hoOddMode`, proved equivalent to the boundary system in `hoTBCMatrix_mulVec_eq_zero_iff` and `det_hoTBCMatrix_eq_zero_iff`. The discrepancy with the printed $h_{11}$ formula (`paperPrintedH11`) is witnessed in closed form by `paper_h11_typo_witness` at `ω = 1, E = 5/2, x_l = -1` (using polynomial termination of $M(-1; 1/2; 1)$).

### 3. Variable-Potential Scattering Ansatz (`seV`, `wfV`, lines 324–334) and Pairwise Derivative Symmetry (line 400)

- **Source text**: Eq. (`wfV`, line 332) writes $\Psi_{i,j}(x) = \delta_{j,i} e^{-\mathrm{i}\sqrt{k^2 - V_j(x)}x} + \sigma_{i,j} e^{\mathrm{i}\sqrt{k^2 - V_j(x)}x}$ as a solution to Eq. (`seV`, line 325), $-\Psi_j''(x) + V_j(x)\Psi_j(x) = k^2 \Psi_j(x)$. When $V_j'(0) \neq 0$, the $x$-dependence of $\sqrt{k^2 - V_j(x)}$ contributes nonzero derivative terms to $\Psi_{i,j}''$, so `wfV` fails `seV` even at $x = 0$.
- **Formalization**: `drivenWaveAnsatz_secondDeriv_zero`, `drivenWaveAnsatz_fails_seV_of_deriv_ne_zero`, and `drivenWaveAnsatz_linear_potential_counterexample` (`Scattering.lean`, with `V _ x = x, k = 2, N = 2`) prove that `wfV` fails `seV` whenever `deriv (V j) 0 ≠ 0`, while `drivenWaveAnsatz_deriv_zero` explains why its first derivative at $x = 0$ still yields `sigmaV` and `sumruleV`. For piecewise-constant bond potentials $V_j(x) \equiv V_{0,j} < k^2$, `constPotWave_solvesSchrodinger1D`, `constPotWave_bc_iff_eq_constPotScatteringMatrix`, and `constPotReflectionCoeff_eq_zero_iff` establish `sigmaV` and `sumruleV` rigorously. In Section 3.2 (`VertexTBC.lean`), we also formalize `potential_deriv_eq_zero_of_all_bonds_fourthOrder`: when $N \ge 3$, assuming `deriv (V j) 0 = -deriv (V i) 0` for a single fixed incoming bond `i` is consistent, whereas imposing it symmetrically across all pairs $i \neq j$ forces `deriv (V j) 0 = 0`.

### 4. Section 4 Scope (`se`, line 451) and Normalization Constant (Eq. 459)

- **Source text**: Although Section 4 is titled *The spectrum of the driven quantum star graph with transparent vertex*, line 451 considers the undriven ($V = 0$) equation (`se`), $-\Psi_j'' = k^2 \Psi_j$. In addition, Eq. (459) prints $L_j + \sin(2 k_n L_j)$ instead of $L_j - \sin(2 k_n L_j) / (2 k_n)$ in the $L^2$-normalization integral $\int_0^{L_j} \sin^2(k(L_j - x))\,\mathrm{d}x = \frac{1}{2}(L_j - \sin(2kL_j)/(2k))$.
- **Formalization**: `starEigenfun_l2_norm_eq_one` (`StarSpectrum.lean`) proves unit $L^2$-normalization for the corrected formula `starNormFactor`. Remarkably, `starNormFactor_eq_paperStarNormFactor_of_secular_zero` shows that both formulas coincide on-shell whenever `secularFunction α L k = 0` (since $\sum_j \sin(2 k L_j) / (\alpha_j^2 \sin^2(k L_j)) = 2\,\mathrm{secularFunction}(\alpha, L, k) = 0$), whereas `paper_normalization_eq459_erratum` exhibits explicit off-shell counterexamples (`N = 1, L = ![1], α = ![1]` at `k₁ = 3π/4` and `k₂ = π/4`).

### 5. Spurious Second Entry in Table 2 (`tab::eig`, line 489; `fig::wf`)

- **Source text**: Table 2 lists `k_2 = 0.61599855952741` as the second eigenvalue of the 3-bond star graph with $(L_1, L_2, L_3) = (5.1, 4.3, 3.5)$ and $(\alpha_1, \alpha_2, \alpha_3) = (2.4, 3, 4)$. To 14 decimal places, `0.61599855952741` equals the first Dirichlet pole $\pi / 5.1$ of bond $B_1$ (a sign-changing vertical asymptote of the secular function in `fig::sf`), rather than a zero of `eq::sf`; the corresponding panel for $k_2$ in `fig::wf` vanishes identically on $B_2, B_3$ and fails current conservation `bc2` at the vertex.
- **Formalization**: `not_isStarEigenvalue_of_unique_sin_eq_zero` (`StarSpectrum.lean`) proves that no simple Dirichlet pole can be an eigenvalue; `paper_table2_k2_not_eigenvalue` and `paper_table2_k2_decimal_not_eigenvalue` (`StarExamples.lean`) prove that neither `π / 5.1` nor the literal decimal `61599855952741 / 10 ^ 14` is an eigenvalue, while `paperStar_eigenvalue_2` proves that the true second eigenvalue lies in `(0.67, 0.68) ⊂ (π / 5.1, π / 4.3)` (numerically $\approx 0.67711774$).

## Source & Attribution

- **Title**: *Driven transparent quantum graphs*
- **Author(s)**: J. R. Yusupov, M. Ehrhardt, Kh. Sh. Matyokubov, D. U. Matrasulov
- **Copyright**: Copyright © 2023 J. R. Yusupov, M. Ehrhardt, Kh. Sh. Matyokubov, D. U. Matrasulov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01448 (`arXiv:2312.01448v1`); arXiv quant-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

- **Axioms**: Every declaration across all modules compiles with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.
- **Canonical carriers**: Metric star graphs are built on `MetricGraph.starRayGraph` and `MetricGraph.ofEdgeLen` (`PaperLib.Analysis.MetricGraph`), harmonic-oscillator modes use `Complex.kummerM` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric`) and `Real.harmonicOscillatorEigenfun` (`PaperLib.Analysis.SpecialFunctions.HarmonicOscillator`), and finite-bond ODE uniqueness uses `ODE.contDiff_and_realPolyDiffOp_X_sq_add_one_eq_zero_iff` (`PaperLib.Analysis.ConstantCoeffODE.Basic`).
- **Numerical tables and figures**:
  - In Section 2.1 (`tab::ener`), the exact Kummer-function ODE solution, Hermite-eigenfunction decay at $E_n = \omega(n + 1/2)$, and exact $2 \times 2$ TBC determinant equation $\det \mathbf{h}(E) = 0$ are formalized analytically; the numerical root-finding approximations in Table 1 (`0.50000000005979`, etc.) are floating-point approximations to the asymptotic TBC determinant and are not asserted as exact roots.
  - In Section 4 (`fig::star`, `fig::sf`, `tab::eig`, `fig::wf`), the 3-bond star graph $(L_1, L_2, L_3) = (5.1, 4.3, 3.5)$ with $(\alpha_1, \alpha_2, \alpha_3) = (2.4, 3, 4)$ is formalized with verified intervals isolating the first five genuine eigenvalues (`paperStar_eigenvalue_1`–`paperStar_eigenvalue_5`), together with a disproof showing that Table 2's second entry `0.61599855952741 ≈ π / 5.1` is a spurious Dirichlet pole rather than an eigenvalue (see `## Formalization Notes`).

## Module Map

| Module | Source section | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2312_01448.Defs`](Papers/arxiv_2312_01448/Defs.lean) | Sec. 2–4 (`bc1`, `bc2`, `sumrule`) | `starGraphRays`, `finiteStarGraph`, vertex matching conditions, sum rules, `tbcSqrt`, 1D ODE predicates, and `MetricGraph.Point` bridges |
| [`Papers.arxiv_2312_01448.TBC1D`](Papers/arxiv_2312_01448/TBC1D.lean) | Sec. 2 & 2.1 (`eq::1`–`eq::syst2`) | Gauge transform equivalence, constant-potential TBC exactness, Kummer ODE solution for the harmonic oscillator, Hermite decay, and exact $2 \times 2$ TBC determinant |
| [`Papers.arxiv_2312_01448.Scattering`](Papers/arxiv_2312_01448/Scattering.lean) | Sec. 3.1 (`se`–`sumruleV`) | Free star-graph scattering matrix, unitarity, reflectionless sum rule, 3-bond witness, and piecewise-constant potential repair |
| [`Papers.arxiv_2312_01448.VertexTBC`](Papers/arxiv_2312_01448/VertexTBC.lean) | Sec. 3.2 (`tbcG1`–`443`) | Second-/fourth-order TBC derivation of `SumRule`, multi-lead generalization `MultiLeadSumRule`, and all-pairs symmetry note |
| [`Papers.arxiv_2312_01448.StarSpectrum`](Papers/arxiv_2312_01448/StarSpectrum.lean) | Sec. 4 (`454`–`eq::sf`) | Eigenfunction ansatz, secular equation equivalence, repaired $L^2$-normalization, complete spectral classification, and pole-to-pole root uniqueness |
| [`Papers.arxiv_2312_01448.StarExamples`](Papers/arxiv_2312_01448/StarExamples.lean) | Sec. 4 (`fig::star`, `tab::eig`) | 3-bond benchmark `(5.1, 4.3, 3.5)`, Table 2 `k_2` refutation, and verified existence/uniqueness brackets for the first five eigenvalues |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2312_01448'
lake exe axioms --module 'Papers.arxiv_2312_01448'
```
