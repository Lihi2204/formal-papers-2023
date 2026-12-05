# Dynamics of a Discrete-Time Mixed Oligopoly Cournot-Type Model with Three Time Delays

Lean 4 formalization of Loredana Camelia Culda, Eva Kaslik, and Mihaela Neamțu, *Dynamics of a discrete-time mixed oligopoly Cournot-type model with three time delays* (`arXiv:2307.02895`).

## Formalization Notes

Source: Loredana Camelia Culda, Eva Kaslik, and Mihaela Neamțu, *Dynamics of a discrete-time mixed oligopoly Cournot-type model with three time delays*, `arXiv:2307.02895` (v1, submitted 2023-07-06), compiled `main.tex`.

1. **Entries and sign of the delay matrix $B_2$ in the linearized system (`main.tex`, Section 3, eq. `(9)`, lines 190–195)**
   - **Note**: In the linearized recurrence $y(t+1) = A^e y(t) - B_0 y(t-\tau_0) - B_1^e y(t-\tau_1) - B_2 y(t-\tau_2)$, the displayed matrix $B_2$ has entries $-\delta/2$ in row $0$, column $0$, and every off-diagonal position $(i, j)$ ($i \ne j$). With the minus sign in $-B_2 y(t-\tau_2)$, those entries would couple $q_0(t+1)$ to $q_j(t-\tau_2)$, couple $q_i(t+1)$ to $q_0(t-\tau_2)$, and yield $+\frac{\delta}{2}\sum_{j \ne i} y_j(t-\tau_2)$ in the private equations—changing the factor $(\lambda - \frac{\delta}{2}\lambda^{-\tau_2})^{n-1}$ in the characteristic equation `(10)` (line 203) to $(\lambda + \frac{\delta}{2}\lambda^{-\tau_2})^{n-1}$.
   - **Counterexample**: `Papers.arxiv_2307_02895.erratum_B2_sign_mismatch` (`Papers/arxiv_2307_02895/Examples.lean`), verified at the Section 4 benchmark parameters $n = 4$, $\delta = 0.4$, and $\lambda = 1$.
   - **Formalized statement**: $B_2$ has zero row $0$, zero column $0$, and $+\delta/2$ in every off-diagonal private entry $(i, j)$ ($1 \le i \ne j \le n$) (`Papers.arxiv_2307_02895.matB2`), which yields the exact characteristic determinant `(10)` in `Papers.arxiv_2307_02895.zTransformPencil_cournotDelayMatrices_det`.

2. **Omitted adjustment parameter $\alpha$ in $\lambda_1$ in the proof of Theorem 1 (`main.tex`, Section 3.1, line 220)**
   - **Note**: In the proof of Theorem 1, the unstable real root of the boundary characteristic equation `(11)` is written $\lambda_1 = 1 + \frac{(2+(n-1)\delta)a_0 - n\delta a_1}{2+(n-1)\delta}$, omitting the factor $\alpha > 0$ that appears in `(11)` on line 217 ($\lambda - 1 - \alpha \frac{(2+(n-1)\delta)a_0 - n\delta a_1}{2+(n-1)\delta}$).
   - **Counterexample**: `Papers.arxiv_2307_02895.erratum_lambda1_missing_alpha` (`Papers/arxiv_2307_02895/Examples.lean`), verified at $n = 4$, $a_0 = 2$, $a_1 = 2.5$, $b = 1$, $\delta = 0.4$, and $\alpha = 1/2$, where the true root is $11/8$ whereas the formula omitting $\alpha$ gives $7/4 \ne 11/8$.
   - **Formalized statement**: $\lambda_1 = 1 + \alpha \frac{(2+(n-1)\delta)a_0 - n\delta a_1}{2+(n-1)\delta} > 1$ under `(A.1)` and $\alpha > 0$ (`Papers.arxiv_2307_02895.boundaryUnstableEig`, `one_lt_boundaryUnstableEig`).

3. **Non-vanishing denominator condition for flip bifurcation in Case (iv) (`main.tex`, Section 3.2, Proposition 1 eq. `(17)` and Remark 3(iv), lines 378 & 388)**
   - **Note**: Proposition 1 and Remark 3(iv) state without a denominator guard that a flip root $\lambda = -1$ occurs if and only if $\varepsilon_1 = \frac{1 - \varepsilon_2(-1)^{\tau_2} - \varepsilon_0(-1)^{\tau_0+\tau_1}}{1 - \varepsilon_2(-1)^{\tau_2} + \varepsilon_0(-1)^{\tau_0+\tau_1}}$. When $\tau_0 + \tau_1$ is odd, $\tau_2$ is even, and $1 - \varepsilon_2 - \varepsilon_0 = 0$, the denominator vanishes and $\lambda = -1$ is never a root of `(14)` for any $\varepsilon_1 \in \mathbb{R}$ (substituting $\lambda = -1$ yields $-2\varepsilon_0 = 0$, contradicting $\varepsilon_0 > 0$).
   - **Counterexample**: `Papers.arxiv_2307_02895.erratum_flip_case_iv_vanishing_denom` (`Papers/arxiv_2307_02895/Examples.lean`), verified at $n = 2$, $\delta = (\sqrt{17} - 1)/4 \in (0, 1)$, $\tau_0 = 1$, $\tau_1 = 0$, and $\tau_2 = 0$, where $1 - \varepsilon_2 - \varepsilon_0 = 0$ and the reduced characteristic function at $\lambda = -1$ equals $-(9 - \sqrt{17})/4 \ne 0$ for all $\varepsilon_1 \in \mathbb{R}$.
   - **Formalized statement**: $\lambda = -1$ is a root of `(14)` if and only if $1 - \varepsilon_2(-1)^{\tau_2} + \varepsilon_0(-1)^{\tau_0+\tau_1} \ne 0$ and $\varepsilon_1 = \frac{1 - \varepsilon_2(-1)^{\tau_2} - \varepsilon_0(-1)^{\tau_0+\tau_1}}{1 - \varepsilon_2(-1)^{\tau_2} + \varepsilon_0(-1)^{\tau_0+\tau_1}}$ (`Papers.arxiv_2307_02895.reducedCharVal_neg_one_eq_zero_iff`, `reducedCharVal_neg_one_odd_even_iff`).

4. **Cross-reference typo at the end of the proof of Theorem 4 (`main.tex`, Section 3.2, line 360)**
   - **Note**: The concluding sentence of the proof of Theorem 4 cites Fig. 3 (line 429) instead of the delay-free stability region Eq. (15) (line 251).
   - **Formalized statement**: Both Theorem 3 (`Papers.arxiv_2307_02895.thm_stab_delays_tau2_zero`) and Theorem 4 (`Papers.arxiv_2307_02895.thm_stab_equal_delays`) establish local asymptotic stability on the delay-free stability domain `DelayFreeDomain` (Eq. (15)).

## Source & Attribution

- **Title**: *Dynamics of a discrete-time mixed oligopoly Cournot-type model with three time delays*
- **Author(s)**: Loredana Camelia Culda, Eva Kaslik, Mihaela Neamțu
- **Copyright**: Copyright © 2023 Loredana Camelia Culda, Eva Kaslik, Mihaela Neamțu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.02895 (`arXiv:2307.02895`, v1, submitted 2023-07-06); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes all analytical definitions, equilibria, linearization identities, characteristic determinants, local and global stability theorems, flip and Neimark–Sacker bifurcation conditions, and analytical Section 4 parameter thresholds of `arXiv:2307.02895` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Microeconomic foundations & three-delay dynamical system (Section 2)**: consumer utility, inverse demand, firm profits, social surplus, first-order and global best-response characterizations, the three-delay Cournot recurrence on $\mathbb{R}^{n+1}$, boundary equilibrium $E_0$, positive equilibrium $E_+$, positivity conditions `(A.1)`–`(A.2)`, and complete fixed-point classification.
- **Linearization & $\mathcal{Z}$-transform characteristic equations (Section 3)**: linearized delay matrices $A^e, B_0, B_1^e, B_2$, Fréchet differentiability in the $(\max(\tau_0,\tau_1,\tau_2)+1)$-step history phase space, exact block-shear determinants at general symmetric states, $E_0$, and $E_+$, and Schur stability equivalences.
- **Boundary equilibrium instability (Section 3.1, Theorem 1)**: spectral saddle property (both $|\lambda_u| > 1$ and $|\lambda_s| < 1$), exact hyperbolicity characterization ($\varepsilon_2 \ne 1$), and nonlinear Lyapunov instability of $E_0$.
- **Positive equilibrium stability (Section 3.2, Theorems 2–4)**: Schur–Cohn stability equivalence without delays (Theorem 2), delay-independent stability when $\tau_2 = 0$ (Theorem 3), delay-independent stability when $\tau_0 + \tau_1 = \tau_2$ (Theorem 4), and unconditional all-delay stability when $\varepsilon_2 + \varepsilon_0 \le 1$.
- **Bifurcation curves & private-only model (Sections 3.2–3.3, Proposition 1, Remarks 3–4)**: repaired $\lambda = -1$ flip equivalence across all four delay-parity cases, trigonometric Neimark–Sacker curves and specializations ($\tau_2 = \tau$, $\tau_2 = 0$), and global/local asymptotic stability equivalence ($\varepsilon_2 < 1$) for the private-only model without the public firm.
- **Analytical Section 4 benchmark (Section 4)**: exact equilibrium coordinates, stability threshold $\alpha^\star = 32/27 \approx 1.185$, and joint intended-domain non-vacuity for $n = 4, a_0 = 2, a_1 = 2.5, b = 1, \delta = 0.4$ (numerical trajectory simulations and largest Lyapunov exponent plots in Figures 2–11 are outside analytical theorem scope).

## Module Overview

- [`Papers/arxiv_2307_02895.lean`](Papers/arxiv_2307_02895/): Root umbrella re-exporting all formalization modules.
- [`Papers/arxiv_2307_02895/CharPoly.lean`](Papers/arxiv_2307_02895/CharPoly.lean): Block-shear determinants, dimensionless parameters $(\varepsilon_0, \varepsilon_1, \varepsilon_2)$, Schur–Cohn criterion, unit-disk-and-exterior root exclusion, flip condition, and Neimark–Sacker trigonometric identities.
- [`Papers/arxiv_2307_02895/Model.lean`](Papers/arxiv_2307_02895/Model.lean): Consumer utility, inverse demand, profits, social surplus FOCs, three-delay Cournot dynamical system, equilibria $E_0$ and $E_+$, positivity `(A.1)`–`(A.2)`, and private-only system.
- [`Papers/arxiv_2307_02895/Linearization.lean`](Papers/arxiv_2307_02895/Linearization.lean): Linearized delay matrices, Fréchet derivatives, $\mathcal{Z}$-transform characteristic determinants, and Schur stability equivalences.
- [`Papers/arxiv_2307_02895/Stability.lean`](Papers/arxiv_2307_02895/Stability.lean): Theorem 1 (saddle spectrum and Lyapunov instability of $E_0$), Theorems 2–4 and $\varepsilon_2 + \varepsilon_0 \le 1$ (local asymptotic stability of $E_+$), and global/local stability of the private-only model.
- [`Papers/arxiv_2307_02895/Examples.lean`](Papers/arxiv_2307_02895/Examples.lean): Remark 3 parity cases, Remark 4 specializations ($\tau_2 = \tau$ and $\tau_2 = 0$), Section 4 analytical benchmark (`n = 4, a₀ = 2, a₁ = 2.5, b = 1, δ = 0.4`), and compiling formalization notes counterexamples.
- `## Formalization Notes`: Formalization notes and compiling counterexamples for minor formula/sign discrepancies in the source preprint.
