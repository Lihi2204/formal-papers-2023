# Diagonalization-Based Preconditioners and Generalized Convergence Bounds for ParaOpt

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arne Bouillon, Giovanni Samaey, and Karl Meerbergen,
*Diagonalization-Based Preconditioners and Generalized Convergence Bounds for ParaOpt*
(`arXiv:2304.09235v2`, submitted 2023-04-18, updated 2023-05-08; published in *SIAM Journal on
Scientific Computing*, 2024, DOI `10.1137/23m1571423`).

## Formalization Notes

The notes below record five mathematical statement discrepancies encountered while formalizing the
compiled LaTeX source of Arne Bouillon, Giovanni Samaey, and Karl Meerbergen,
*Diagonalization-Based Preconditioners and Generalized Convergence Bounds for ParaOpt*
(`arXiv:2304.09235v2`, DOI `10.1137/23m1571423`). Each item below is accompanied in
`Papers/arxiv_2304_09235/` by a compiling counterexample on genuine positive-definite carriers
satisfying the paper's standing assumptions alongside the amended statement proved under standard
Lean axioms.

---

### 1. Equation (2.2) (`src/paraopt/paraopt.tex:30-33`) — Swapped Boundary Branches for $\widehat Q$

- **Compiled source (`arXiv:2304.09235v2`, `src/paraopt/paraopt.tex:30-33`)**:
  Equation (2.2) prints
  $$\widehat Q = \begin{cases}
    \text{Tracking:} & \bm{y}_{\widehat L} - \bm{y}_{\mathrm{target}}, \\
    \text{Terminal cost:} & \mathcal{Q}(\bm{y}_{\widehat L}, \bm{0}).
  \end{cases}$$
- **Note**:
  The two branches are printed in transposed order relative to the continuous optimality boundary
  conditions in Equation (1.3b) (`src/intro/intro.tex:19-20`), the modal iteration matrices in
  Equations (3.9a)–(3.9b) (`src/conv/setting.tex:80-124`), and the preconditioner perturbation
  analysis in Section 4.3 (`src/diag/prec.tex:10`). Specifically:
  - For **tracking** ($\widehat L = L - 1$, terminal condition $\bm{\lambda}(T) = \bm{0}$ in
    Equation (1.3b)), the final unknown interface adjoint $\widehat{\bm{\lambda}}_{L-1}$ satisfies
    $\widehat{\bm{\lambda}}_{L-1} = \mathcal{Q}(\bm{y}_{L-1}, \bm{0})$, so
    $\partial \widehat Q / \partial \bm{y}_{\widehat L} = \Psi_{\mathcal Q}$ and the corner term
    $E \otimes (\widetilde\Psi_{\mathcal Q} - \partial \widehat Q / \partial \bm{y}_{\widehat L})$
    vanishes as used in Equation (3.9a) and `src/diag/prec.tex:10` (moreover, tracking problems are
    parametrized by a trajectory $\bm{y}_{\mathrm d}(t)$ rather than a terminal vector
    $\bm{y}_{\mathrm{target}}$).
  - For **terminal cost** ($\widehat L = L$, terminal condition
    $\bm{\lambda}(T) = \bm{y}(T) - \bm{y}_{\mathrm{target}}$ in Equation (1.3b)), the terminal
    matching equation is $\widehat{\bm{\lambda}}_L - (\bm{y}_L - \bm{y}_{\mathrm{target}}) = \bm{0}$,
    giving $\partial \widehat Q / \partial \bm{y}_{\widehat L} = I$ and the bottom-left block $-E$ in
    Equation (3.9b).
- **Counterexample & repaired declarations (`Papers/arxiv_2304_09235/{Defs,Propagators}.lean`)**:
  - Both the consistent boundary maps (`trackingQHat`, `terminalQHat`) and the literally printed
    maps (`printedTrackingQHat`, `printedTerminalQHat`) are defined in `Defs.lean`.
  - `erratum1_eq2_2_swapped_QHat` (`Propagators.lean`) exhibits a concrete $1 \times 1$
    positive-definite linear diffusive system ($K = I_1 \succ 0$) on which
    `printedTrackingQHat yTarget ≠ trackingQHat QTr` and
    `printedTerminalQHat QTc ≠ terminalQHat yTarget`.

---

### 2. Lemma 3.4, Equation (3.15) (`src/conv/setting.tex:183-186`) — Single-Step $\varphi_\tau^2$ vs. $J$-Step $\varphi^2$

- **Compiled source (`arXiv:2304.09235v2`, `src/conv/setting.tex:183-186`)**:
  For terminal-cost first-optimize-then-discretize (FOTD) implicit Euler with $J$ steps of length
  $\tau$ ($\Delta T = J\tau$), Equation (3.15) states
  $$\varphi = (1 + \sigma\tau)^{-J} \quad\text{and}\quad
    \psi = \frac{(1 - \varphi_\tau^2)(1 + \widehat\sigma_\tau)}{\gamma\sigma(2 + \sigma\tau)}.$$
- **Note**:
  Writing $\varphi_\tau = (1 + \sigma\tau)^{-1}$ in the numerator makes the printed formula for
  $\psi$ independent of the step count $J$. Eliminating the $J$ implicit-Euler substeps of the
  coupled state–adjoint recurrence $y_{j+1} = (1 + \sigma\tau)^{-1}(y_j - (\tau/\gamma)\lambda_{j+1})$,
  $\lambda_j = (1 + \sigma\tau)^{-1}\lambda_{j+1}$ telescope-sums $\sum_{j=0}^{J-1} \varphi_\tau^{2j}
  = (1 - \varphi_\tau^{2J}) / (1 - \varphi_\tau^2)$, yielding $(1 - \varphi^2)$ with
  $\varphi = (1 + \sigma\tau)^{-J}$ in the numerator (matching the $J$-step FDTO formula in
  Lemma 3.3 multiplied by $(1 + \widehat\sigma_\tau)$). For $J = 1$ the two expressions coincide,
  while for $J \ge 2$ they differ.
- **Counterexample & repaired declarations (`Papers/arxiv_2304_09235/Propagators.lean`)**:
  - `erratum2_lemma3_4_counterexample` proves on $J = 2$, $\tau = \sigma = \gamma = 1$ that solving
    `IsTerminalFOTDIESubsystem 2 1 1 1` yields $y_2 = \frac{1}{4} y_0 - \frac{5}{8} \lambda_2$, so
    $\psi = \frac{5}{8}$ (`terminalFOTDIEPsi 2 1 1 1 = 5 / 8`), whereas the printed single-step
    expression gives `printedTerminalFOTDIEPsi 1 1 1 = 1 / 2 ≠ 5 / 8`.
  - `terminalFOTDIE_subsystem_elimination`, `isAdmissibleModalPropagator_terminalFOTDIE`, and
    `lemma3_4_terminal_fotd_ie_assumptions` prove Lemma 3.4 with `terminalFOTDIEPsi`.

---

### 3. Theorem 3.6, Equation (3.17) (`src/conv/conv.tex:3-8`) — Equal Fine and Coarse Propagators Yield $\rho = \rho^* = 0$

- **Compiled source (`arXiv:2304.09235v2`, `src/conv/conv.tex:3-8`)**:
  Under Assumptions 3.1, 3.2, and 3.3, Theorem 3.6 states the strict inequality
  $$\rho < \rho^* \coloneqq \max_{\sigma \in \mathrm{eig}(K)}
    \sqrt{\frac{(\tilde\varphi - \varphi)^2 + (\tilde\psi - \psi)^2}{(1 - \tilde\varphi)^2 + \tilde\psi^2}}.$$
- **Note**:
  Assumptions 3.1–3.3 permit the coarse propagator to equal the fine propagator on every spatial
  eigenmode ($(\tilde\varphi, \tilde\psi) = (\varphi, \psi)$). In that degenerate case, $\tilde A = A$,
  so the ParaOpt iteration matrix is $S = I - \tilde A^{-1} A = 0$, giving $\rho = 0$ and $\rho^* = 0$,
  where strict inequality $0 < 0$ does not hold. In Equation (5.9) (`src/proof-tr/proof-tr.tex:132-133`),
  strictness of dividing by a smaller positive denominator requires a strictly positive numerator
  $(\tilde\varphi - \varphi)^2 + (\tilde\psi - \psi)^2 > 0$ on at least one mode.
- **Counterexample & repaired declarations (`Papers/arxiv_2304_09235/TrackingConvergence.lean`)**:
  - `erratum3_thm3_6_equal_propagators_counterexample` constructs an explicit $M = 1$,
    $\widehat L = 1$ linear diffusive tracking system ($K = I_1 \succ 0$, $\varphi = \tilde\varphi = 1/2$,
    $\psi = \tilde\psi = 1$) satisfying Assumptions 3.1–3.3 with $\rho = \rho^* = 0$.
  - `realSpectralRadius_trackingIterMatrix_le_trackingRhoStar` proves the unconditional bound
    $\rho \le \rho^*$, `realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar` proves the strict
    bound $\rho < \rho^*$ whenever $\exists m,\, (\tilde\varphi_m, \tilde\psi_m) \ne (\varphi_m, \psi_m)$,
    and `realSpectralRadius_trackingIterMatrix_lt_trackingRhoStar_iff` proves that this non-coincidence
    condition is both necessary and sufficient for strict inequality.

---

### 4. Lemma 6.1, Equation (6.3) (`src/proof-tc/proof-tc.tex:16-31`) — Transpose Order $(B - \tilde B)^\top (B - \tilde B)$ and $\tilde B^\top \tilde B$

- **Compiled source (`arXiv:2304.09235v2`, `src/proof-tc/proof-tc.tex:28-30` vs. `50-52`)**:
  In the statement of Lemma 6.1 (Equation (6.3), line 29), the Rayleigh quotient is printed with
  outer-inner transpose order
  $$\lvert 1 - \theta \rvert^2 =
    \frac{\bm{v}^*((B - \tilde B)(B - \tilde B)^\top)\bm{v}}{\bm{v}^*(\tilde B \tilde B^\top + \tilde\psi E)\bm{v}},$$
  whereas the proof's own conclusion in Equation (6.6) (`src/proof-tc/proof-tc.tex:51`) derives and
  uses the Gram order
  $$\lvert 1 - \theta \rvert^2 =
    \frac{\bm{v}^*((B - \tilde B)^\top(B - \tilde B))\bm{v}}{\bm{v}^*(\tilde B^\top \tilde B + \tilde\psi E)\bm{v}},$$
  which is also the order producing $M_1$ and $M_2$ in Equation (6.7) (`src/proof-tc/proof-tc.tex:57-59`).
- **Note**:
  Because the bidiagonal matrix $\tilde B = I + \tilde\varphi B_{\mathrm{sub}}$ is non-normal for
  $\widehat L \ge 2$ and $\tilde\varphi \ne 0$, $\tilde B \tilde B^\top \ne \tilde B^\top \tilde B$
  and $(B - \tilde B)(B - \tilde B)^\top \ne (B - \tilde B)^\top(B - \tilde B)$ (their zero diagonal
  entries sit at opposite corners). As a result, Equation (6.3) as printed does not hold even if
  $\bm{v}$ is allowed to vary freely over $\mathbb{C}^{\widehat L}$.
- **Counterexample & repaired declarations (`Papers/arxiv_2304_09235/TerminalConvergence.lean`)**:
  - `erratum4_lemma6_1_transpose_counterexample` exhibits $\widehat L = 2$, $\varphi = 1/4$,
    $\tilde\varphi = 1/2$, $\psi = \tilde\psi = 10$ satisfying Assumption 3.3, together with an
    explicit non-real eigenvalue $\theta = \frac{49 + \mathrm{i}\sqrt{110}}{54}$ having
    $\lvert 1 - \theta \rvert^2 = \frac{5}{108}$, while the printed Equation (6.3) quotient never
    exceeds $\frac{1}{176} < \frac{5}{108}$ for any $\bm{v} \in \mathbb{C}^2$.
  - `lemma6_1_nonreal_eigenvalue_norm_sub_one_sq` proves the Equation (6.6) Gram-matrix identity in
    full generality, from which `norm_nonreal_eigenvalue_terminalModalIterMatrix_le` establishes
    Equation (6.7).

---

### 5. Theorem 3.7, Equation (3.19) (`src/conv/conv.tex:24-30`) — Signed Root $x^*$ vs. Magnitude $\lvert x^* \rvert$

- **Compiled source (`arXiv:2304.09235v2`, `src/conv/conv.tex:26-29`)**:
  Equation (3.19) prints
  $$\rho \le \rho^* \coloneqq \max_{\sigma \in \mathrm{eig}(K)}
    \max\!\left(\frac{\lvert \varphi - \tilde\varphi \rvert}{1 - \tilde\varphi},\, x^*\right),$$
  where $x^*$ is described as the root of $f_\infty(x)$ with the largest magnitude.
- **Note**:
  In Section 6 (`src/proof-tc/proof-tc.tex:79-87`), every nonzero root $x^*$ of $f_\infty$ shares
  the sign of $\tilde\psi - \psi$, and the proof concludes on line 86 that $\lvert 1 - \theta \rvert$
  is bounded above by the *absolute value* $\lvert x^* \rvert$ of a root of $f_\infty$. Whenever the
  coarse propagator underestimates $\psi$ ($\tilde\psi < \psi$, which occurs for instance with an
  exact fine propagator and a 1-step FDTO implicit-Euler coarse propagator), the unique real root of
  $f_\infty$ satisfies $x^* < 0$, whereas the spectral radius $\rho \ge 0$ bounds the modulus of
  negative real eigenvalues $1 - \theta < 0$. Using signed $x^*$ instead of $\lvert x^* \rvert$ in
  $\max(\lvert \varphi - \tilde\varphi \rvert / (1 - \tilde\varphi),\, x^*)$ drops the real-eigenvalue
  branch whenever $x^* < 0$ and can strictly underestimate $\rho$.
- **Counterexample & repaired declarations (`Papers/arxiv_2304_09235/TerminalConvergence.lean`)**:
  - `erratum5_thm3_8_signed_xstar_counterexample` instantiates $M = 1$, $\widehat L = 1$,
    $K = I_1 \succ 0$, $\Delta T = 1$, $\gamma = 1/10$ with the exact fine propagator of Lemma 3.5
    ($\varphi = e^{-1}$, $\psi = 5(1 - e^{-2})$) and the 1-step FDTO implicit-Euler coarse propagator
    of Lemma 3.3 ($\tilde\varphi = 1/2$, $\tilde\psi = 5/2$), proving that Assumptions 3.2–3.3 hold,
    $f_\infty$ has a unique real root $x^* < 0$, and
    $\max(\lvert \varphi - \tilde\varphi \rvert / (1 - \tilde\varphi),\, x^*) < \rho(S)$.
  - `terminalModalBound` and `terminalRhoStar` use `terminalLargestRootMag` ($\lvert x^* \rvert$),
    and `realSpectralRadius_terminalIterMatrix_le_terminalRhoStar` and
    `spectralRadius_terminalIterMatrix_le_terminalRhoStar` prove the amended Theorem 3.7 bound.

## Source & Attribution

- **Title**: *Diagonalization-Based Preconditioners and Generalized Convergence Bounds for ParaOpt*
- **Author(s)**: Arne Bouillon, Giovanni Samaey, Karl Meerbergen
- **Copyright**: Copyright © 2023 Arne Bouillon, Giovanni Samaey, Karl Meerbergen (arXiv preprint 2023, journal publication 2024; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.09235 (`arXiv:2304.09235v2`, submitted 2023-04-18, updated 2023-05-08); DOI: https://doi.org/10.1137/23m1571423 (*SIAM Journal on Scientific Computing*, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in `Papers.arxiv_2304_09235` and its supporting library module
  `PaperLib.LinearAlgebra.Matrix.AlphaCirculant` is proved **under standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or assumed
  open conjectures.
- **Included mathematical content**: All compiled analytical definitions, assumptions
  (Assumptions 3.1–3.3), remarks and Table 1 rescalings, propagator derivations (Lemmas 3.1–3.5
  and Appendices A.1–A.3), generalized tracking and terminal-cost convergence theorems
  (Theorems 3.6 and 3.7 and Sections 5–6), special cases (Example 3.1, Appendix A.4, and the
  Sections 3.3/7.2 one-step FOTD convergence vs. FDTO divergence contrast), weak-scaling limits and
  bounds, coarse-grid Newton correction, complex $\alpha$-circulant preconditioners $P(\alpha)$,
  Algorithms 4.1–4.2, black-box and implicit-Euler mode systems (Example 4.1), and preconditioned
  spectrum clustering (Theorem 4.1, including unconditional invertibility on linear diffusive
  problems).
- **Statement discrepancies**: Five discrepancies between printed source equations/statements and
  their mathematical derivations are recorded with compiling positive-definite counterexamples and
  proved in amended form in `## Formalization Notes` (Equations (2.2), (3.15), (3.17), (6.3), and
  (3.19)).
- **Excluded empirical material**: Section 7 (`src/num/*.tex`) presents numerical PDE simulations,
  empirical iteration tables, and convergence plots (`figures/*.png`) illustrating GMRES
  tolerances and numerical spectral radii; those empirical plots and benchmark runs are outside the
  scope of the theorem statements (beyond Remark 7.1's formulation context and the proved FDTO
  divergence counterexample referenced in Section 7.2).

## Module Overview

All paper declarations live inside `namespace Papers.arxiv_2304_09235`, built over canonical
Mathlib inner-product/matrix/spectral types and the reusable complex $\alpha$-circulant module
[`PaperLib/LinearAlgebra/Matrix/AlphaCirculant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/AlphaCirculant.lean).

| Paper section | Module | Main formalizations |
|:--- |:--- |:--- |
| Sections 1 & 2 (`src/intro/`, `src/paraopt/`) | [`Defs.lean`](Papers/arxiv_2304_09235/Defs.lean) | `trackingObjective`, `terminalCostObjective`, `IsTrackingOptimalitySystem`, `IsTerminalCostOptimalitySystem`, first-variation theorems, Remark 2.1/Table 1 rescalings, `trackingQHat`/`terminalQHat`, `paraOptMatchingResidual`, `paraOptJacobianMatrix`, `IsParaOptInexactNewtonStep` |
| Section 3.1 (Assumption 3.1, matching system) | [`AffineSetting.lean`](Papers/arxiv_2304_09235/AffineSetting.lean) | `IsAffineForwardPropagator`, `IsAffineAdjointPropagator`, `affineSystemMatrix`, `trackingSystemMatrix`, `terminalSystemMatrix`, Jacobian agreement, `paraOpt_error_step`, `paraOpt_error_pow` |
| Section 3.1 (Assumptions 3.2–3.3, modal decoupling) | [`ModalDecomposition.lean`](Papers/arxiv_2304_09235/ModalDecomposition.lean) | `bidiagSub`, `trackingModalMatrix`, `terminalModalMatrix`, unconditional nonsingularity (`isUnit_trackingSystemMatrix`, `isUnit_terminalSystemMatrix`), `IsSimultaneousEigenbasis`, `IsAdmissibleModalPropagator`, `realSpectralRadius`, spectrum & spectral radius decomposition |
| Section 3.1 (Lemmas 3.1–3.5) & Appendices A.1–A.3 | [`Propagators.lean`](Papers/arxiv_2304_09235/Propagators.lean) | `eigenbasisMatrix`, `spectralMapMatrix`, `trackingIE*`, `trackingExact*`, `terminalFDTOIE*`, `terminalFOTDIE*`, `terminalExact*`, `lemma3_1`–`lemma3_5`, `erratum1_eq2_2_swapped_QHat`, `erratum2_lemma3_4_counterexample` |
| Section 3.2 (Theorem 3.6) & Section 5 | [`TrackingConvergence.lean`](Papers/arxiv_2304_09235/TrackingConvergence.lean) | Quadratic pencil lemmas (Lemmas 5.1–5.3), `trackingM1`, `trackingM2`, `trackingModalBound`, `trackingRhoStar`, unconditional $\rho \le \rho^*$, strict $\rho < \rho^*$ iff non-coincident propagators, `erratum3_thm3_6_equal_propagators_counterexample` |
| Section 3.2 (Theorem 3.7) & Section 6 | [`TerminalConvergence.lean`](Papers/arxiv_2304_09235/TerminalConvergence.lean) | Repaired `lemma6_1_nonreal_eigenvalue_norm_sub_one_sq`, Bolzano sandwich & unique root of `terminalInfF`, `terminalModalBound`, `terminalRhoStar`, amended Theorem 3.7 bounds, `erratum4_lemma6_1_transpose_counterexample`, `erratum5_thm3_8_signed_xstar_counterexample` |
| Example 3.1, Sections 3.3/7.2, Appendix A.4 | [`SpecialCases.lean`](Papers/arxiv_2304_09235/SpecialCases.lean) | `hasSum_cosh_maclaurin`, `hasSum_sinh_div_maclaurin`, `trackingSpecial_ineq1`, `trackingSpecial_ineq2`, `example3_7_tracking_exact_ie1_convergence`, `terminal_exact_fotd_ie1_convergence`, `terminal_exact_fdto_ie1_divergent_example` |
| Section 4 (`src/diag/`) | [`Preconditioner.lean`](Papers/arxiv_2304_09235/Preconditioner.lean) | Weak-scaling bounds and $L \to \infty$ limits, `inexactNewton_affine_coarse_eq`, `alphaShiftNeg`, `paraOptPreconditioner`, `paraOptPrecondSolveGeneral` (Algorithm 4.1), `paraOptPrecondSolveTriangular` (Algorithm 4.2), black-box & IE1 mode solves (Example 4.1), Theorem 4.1 spectrum clustering & unconditional invertibility |
| General matrix foundation | [`AlphaCirculant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/AlphaCirculant.lean) | Principal-root scaling $\Gamma_\alpha$, complex Bini–Latouche–Meini diagonalization, unit-modulus simultaneous unitary diagonalization, coupled/triangular $2\times 2$ Kronecker FFT inversion, low-rank perturbation clustering |
| Source discrepancies | `## Formalization Notes` | Detailed documentation of the five statement discrepancies and their counterexamples |

## Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2304_09235.Defs \
  Papers.arxiv_2304_09235.AffineSetting Papers.arxiv_2304_09235.ModalDecomposition \
  Papers.arxiv_2304_09235.Propagators Papers.arxiv_2304_09235.TrackingConvergence \
  Papers.arxiv_2304_09235.TerminalConvergence Papers.arxiv_2304_09235.SpecialCases \
  Papers.arxiv_2304_09235.Preconditioner
lake exe axioms --module Papers.arxiv_2304_09235.Preconditioner
lake exe axioms --module Papers.arxiv_2304_09235.SpecialCases
```
