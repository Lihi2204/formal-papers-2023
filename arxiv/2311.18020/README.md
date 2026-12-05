# Online Regulation of Dynamical Systems to Solutions of Constrained Optimization Problems (`arXiv:2311.18020v2`)

Lean 4 formalization of the feedback-optimization controller design and interconnected stability analysis of Yiting Chen, Liliaokeawawa Cothren, Jorge Cortés, and Emiliano Dall'Anese (`arXiv:2311.18020v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Yiting Chen, Liliaokeawawa Cothren, Jorge Cortés, and Emiliano Dall'Anese, *Online Regulation of Dynamical Systems to Solutions of Constrained Optimization Problems* (`arXiv:2311.18020v2`, `main_final.tex`), the following alignments, implicit hypothesis clarifications, and statement repairs were recorded. Compiling examples and counterexamples on canonical carriers are provided in `Papers/arxiv_2311_18020/ExamplesAndCounterexamples.lean`.

### 1. Alignment of Assumption 5 (`as:feasibility`, `main_final.tex:267-270`)

- In `main_final.tex` (`v2`), Assumption 5 combines feasibility of the safe-gradient QP (`cbfConstraintSet`) with the Mangasarian–Fromovitz constraint qualification (MFCQ) and the constant-rank condition (CRCQ, citing Liu 1995).
- In this formalization, feasibility is factored into `HasControllerFeasibility` (`Defs.lean`), the QP MFCQ + CRCQ condition is factored into `HasControllerCQ` (`ControllerProperties.lean`), and input-constraint MFCQ on $\mathcal{U}_c$ is passed explicitly as `hmfcq` in `forwardInvariant_Uc`.
- The compiling counterexamples `counterexample_prop31_without_mfcq` and `counterexample_prop32_without_cq` (`ExamplesAndCounterexamples.lean`) illustrate why the MFCQ and CRCQ clauses in `v2` Assumption 5 are essential: without MFCQ, tangential active input constraints can fail Nagumo viability, and without a QP constraint qualification, $x \mapsto F_\beta(x, u)$ can be discontinuous.

### 2. Implicit Regularity and Domain Clarifications

- **Lemma 2.1 (`exists_converseLyapunov` in `ConverseLyapunov.lean`, `lem:converse_plant`)**: Explicitly assumes `h_complete` (existence of global forward open-loop trajectories starting in $\mathcal{X}_0$) and restricts the quadratic, Lie-derivative, and gradient bounds to $u \in \mathcal{U}_c$ (where Assumption 2 holds) rather than all $u \in \mathcal{U}$.
- **Proposition 3.1 (`forwardInvariant_Uc` in `ControllerProperties.lean`, `forward-invariant-Uc-proposition`)**: Explicitly assumes $0 < \eta$, input MFCQ (`hmfcq`), and local Lipschitz continuity of $F_\beta$ (`hFlip`).
- **Proposition 3.2 (`ControllerProperties.lean`, `LipschitzofF`)**: Explicitly assumes `LocallyLipschitzOn plant.U (fderiv ℝ prob.γ)` (clarifying the `C^2` constraint regularity used in the paper's proof at `main_final.tex:419`, whereas `main_final.tex:209` states `C^1` for $\gamma$), and establishes joint local Lipschitzness on $\mathcal{X} \times \mathcal{U}_c$ (`safeGradientController_locallyLipschitzOn_prod`) as well as uniform Lipschitzness in $x$ over compact $\tilde{\mathcal{X}} \subseteq \mathcal{X}$ (`safeGradientController_uniform_lipschitz_x`).
- **Lemma 3.3 (`forwardInvariant_X1` in `Stability.lean`, `forward-invariant-X`)**: Explicitly assumes $0 < \eta$, $\forall t \ge t_0,\, u(t) \in \mathcal{U}_c$ (supplied by Proposition 3.1 in Theorem 3.5), and the non-degeneracy hypothesis `hnondeg : 0 < Metric.diam (xeq plant ss) ∨ data.d₁ < data.d₂` (ensuring $\mathcal{X}_2 \subsetneqq \mathcal{X}_1$).
- **Theorem 3.5 (`exists_controllerLyapunovData` in `ControllerJacobian.lean`, `thm:stability`)**: Requires local $C^3$ regularity (`ContDiffAt ℝ 3`) at $u^*$ for $\phi$, $\psi \circ h$, $\ell_j \circ h$, and $\gamma_i$ (strengthening the $C^2$ hypothesis of Assumption 4) so that the quadratic Taylor remainder bound $\|\hat{g}(u)\| \le L \|u - u^*\|^2$ holds rigorously.

### 3. Lemma 3.3 (`forward-invariant-X`, `main_final.tex:330-338`)

- **Source statement**: Requires
  $$\alpha_0 \le \frac{d_3}{2(\ell_{F_x} \ell_{h_u} + d_5)\ell_{F_u} M_u}\left(\sqrt{d_1/d_2}\,r_0 - \operatorname{diam}(\mathcal{X}_{\mathrm{eq}})\right)$$
  to deduce $\mathcal{X}_1 \subseteq \mathcal{X}_0$ and forward invariance of $\mathcal{X}_1$ for $0 < \eta \le \min\{\frac{d_3}{2(d_4 \ell_{h_u} + d_5)\ell_{F_x}}, \alpha_0\}$.
- **Note**: The definition of $d_0$ (`main_final.tex:323`) and inequality (31) (`main_final.tex:461`) use the factor $(d_4 \ell_{h_u} + d_5)$ rather than $(\ell_{F_x} \ell_{h_u} + d_5)$. When $d_4 > \ell_{F_x}$, the printed $\alpha_0$ upper bound permits $d_0 > \sqrt{d_1/d_2}\,r_0 - \operatorname{diam}(\mathcal{X}_{\mathrm{eq}})$ and hence $\mathcal{X}_1 \not\subseteq \mathcal{X}_0$.
- **Counterexample (`counterexample_lem33_alpha0_denominator`)**: Setting $d_1 = d_2 = d_3 = d_5 = \ell_{F_x} = \ell_{h_u} = \ell_{F_u} = M_u = r_0 = 1$ and $d_4 = 3$ with $\alpha_0 = 1/4$ satisfies the printed bound $\alpha_0 \le 1/4$, yet yields $d_0 = 2 > 1 = \sqrt{d_1/d_2}\,r_0$.
- **Repair (`d0Const`, `xeqThickening_X1_subset_X0`, `forwardInvariant_X1` in `Stability.lean`)**: Replace $(\ell_{F_x} \ell_{h_u} + d_5)$ by $(d_4 \ell_{h_u} + d_5)$ in the $\alpha_0$ upper bound (and assume $0 < \eta$, `hnondeg`, and $u(t) \in \mathcal{U}_c$ for $t \ge t_0$).

### 4. Theorem 3.5 (`thm:stability`, `main_final.tex:357-385`)

- **Source statement**: Defines $e_1 := -\lambda_{\max}(E)$ and $e_2 := -\lambda_{\min}(E)$ from the eigenvalues of $E = \left.\frac{\partial F_\beta(h(u, w), u)}{\partial u}\right|_{u = u^*}$, claims $\frac{\kappa}{2 e_2} \|v\|^2 \le v^\top P v \le \frac{\kappa}{2 e_1} \|v\|^2$ for $P = \kappa \int_0^\infty \exp(E \zeta)^\top \exp(E \zeta)\,d\zeta$, and bounds the initial region of attraction by $\|u(t_0) - u^*\| \le \frac{e_1}{L}(1 - s)$ together with $\operatorname{dist}(x(t_0), \mathcal{X}_{\mathrm{eq}}) \le \sqrt{d_1/d_2}\,r_0 - \operatorname{diam}(\mathcal{X}_{\mathrm{eq}})$.
- **Note**: When active constraints are present and $E$ is non-symmetric Hurwitz, the eigenvalues of $P$ need not coincide with $\frac{\kappa}{2(-\lambda_i(E))}$; additionally, $\|u(t_0) - u^*\| \le \frac{e_1}{L}(1 - s)$ alone does not prevent transient excursion of $\|u(t) - u^*\|$ outside $\frac{e_1}{L}(1 - s)$ if $\|\tilde{x}(t_0)\|$ is relatively large.
- **Counterexample (`counterexample_thm35_lyapunov_spectral_bound`)**: For $E = \begin{pmatrix} -1 & 0 \\ -2 & -3 \end{pmatrix}$ (eigenvalues $-1, -3$) and $\kappa = 2$, the unique solution to $P E + E^\top P = -2 I_2$ is $P = \begin{pmatrix} 4/3 & -1/6 \\ -1/6 & 1/3 \end{pmatrix}$, which satisfies $v^\top P v = 4/3 > 1 = \frac{2}{2 \cdot 1} \|v\|^2$ at $v = (1, 0)^\top$.
- **Repair (`ControllerLyapunovData` in `ControllerJacobian.lean` and `local_exponential_stability` in `Stability.lean`)**: Define $e_1, e_2 > 0$ via the quadratic coercivity and upper bounds of $P$ (which agree with $-\lambda_{\max}(E), -\lambda_{\min}(E)$ whenever $E$ is symmetric), and tighten the initial condition to the Lyapunov sublevel bound $\bar{r} \|\tilde{z}(t_0)\| < \frac{e_1}{L}(1 - s)$, which guarantees $\|u(t) - u^*\| \le \frac{e_1}{L}(1 - s)$ for all $t \ge t_0$.

## Source & Attribution

- **Title**: *Online Regulation of Dynamical Systems to Solutions of Constrained Optimization Problems*
- **Author(s)**: Yiting Chen, Liliaokeawawa Cothren, Jorge Cortes, Emiliano Dall'Anese
- **Copyright**: Copyright © 2023 Yiting Chen, Liliaokeawawa Cothren, Jorge Cortes, Emiliano Dall'Anese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.18020 (`arXiv:2311.18020v2`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All numbered mathematical assumptions, lemmas, propositions, and theorems in Sections II and III of `arXiv:2311.18020v2` are formalized inside `namespace Papers.arxiv_2311_18020` under standard Lean axioms:

1. **Plant Model, Steady-State Map, and Target Optimization Problem (`Defs.lean`)**:
   - Continuous-time nonlinear plant $\dot{x} = f(x, u, w)$ on open connected domains $\mathcal{X} \subseteq \mathbb{R}^n$, $\mathcal{U} \subseteq \mathbb{R}^{n_u}$, $\mathcal{W} \subseteq \mathbb{R}^{n_w}$ (`PlantModel`, `IsPlantTrajectoryOn`).
   - Additive steady-state map $h(u, w) = h_u(u) + h_w(w)$ (`HasSteadyStateMap`, Assumption 1) and uniform exponential stability on $\mathcal{X}_0 = \mathcal{X}_{\mathrm{eq}} + \mathcal{B}_n(0, r_0)$ (`IsPlantExpStable`, Assumption 2).
   - Target constrained optimization problem (`ControlProblem`, Eq. 2) bridged to `Optimization.NonlinearProgram`, input-set regularity (`HasInputSetRegularity`, Assumption 3), and isolated local minimizer KKT/LICQ/strict-complementarity/Hessian regularity (`HasOptimizerRegularity`, Assumption 4).
   - Approximate projected gradient controller $F_\beta(x, u)$ via Euclidean orthogonal projection (`safeGradientController`, Eq. 3–4), feasibility (`HasControllerFeasibility`, Assumption 5), and closed-loop interconnection (`interconnectedField`, `IsInterconnectedSolOn`, Eq. 5).
2. **Converse Lyapunov Function (`ConverseLyapunov.lean`)**:
   - **Lemma 2.1** (`exists_converseLyapunov`, `ConverseLyapunovData`): existence of a continuously differentiable converse Lyapunov function $W(x, u)$ on $\mathcal{X}_0 \times \mathcal{U}_c$ with quadratic bounds, Lie-derivative decay $\partial_x W(x, u) f(x, u, w) \le -d_3 \|x - h(u, w)\|^2$, and partial gradient norm estimates, together with the closed-loop trajectory derivative bound (`deriv_converseLyapunov_le`).
3. **Controller Lipschitzness, Input Invariance, and Equilibrium–KKT Equivalence (`ControllerProperties.lean`)**:
   - **Proposition 3.2** (`safeGradientController_steadyState_lipschitzOn_Uc`, `safeGradientController_locallyLipschitzOn_left`, `safeGradientController_locallyLipschitzOn_right`, `safeGradientController_uniform_lipschitz_x`): Lipschitz continuity of $u \mapsto F_\beta(h(u, w), u)$ on $\mathcal{U}_c$ and local/uniform Lipschitz continuity of $F_\beta(x, u)$ under polyhedral QP constraint qualification (`HasControllerCQ`).
   - **Proposition 3.1** (`forwardInvariant_Uc`): forward invariance of $\mathcal{U}_c$ along interconnected closed-loop trajectories under input MFCQ and local Lipschitz regularity of $F_\beta$.
   - **Proposition 3.4** (`exists_kkt_iff_isEquilibrium`): equivalence between KKT points $(u^*, \lambda^*)$ of the target optimization problem and equilibria $(h(u^*, w), u^*)$ of the interconnected system.
4. **Controller Jacobian & Local Exponential Stability (`ControllerJacobian.lean`, `Stability.lean`)**:
   - Differentiability and Hurwitz stability of $E = \partial_u F_\beta(h(u, w), u)|_{u = u^*}$ (`exists_steadyStateController_fderiv_isHurwitzStable`) and Lyapunov quadratic form $V_\kappa(u)$ (`exists_controllerLyapunovData`, `deriv_controllerLyapunov_le`).
   - **Lemma 3.3** (`xeqThickening_X1_subset_X0`, `forwardInvariant_X1`): containment $\mathcal{X}_1 \subseteq \mathcal{X}_0$ and forward invariance of $\mathcal{X}_1$ for sufficiently small controller gain $\eta > 0$.
   - **Theorem 3.5** (`matrixM_posDef`, `local_exponential_stability`): positive definiteness of the coupling matrix $M \in \mathbb{R}^{2 \times 2}$ and local exponential convergence of $(x(t), u(t))$ to $(h(u^*, w), u^*)$.
5. **Non-Vacuity Witness and Statement Refinements (`ExamplesAndCounterexamples.lean`, `## Formalization Notes`)**:
   - `exists_joint_intended_domain_witness` verifies that all standing hypotheses (Assumptions 1–5) are jointly inhabited on a concrete non-degenerate $2$-state, $1$-input, $1$-disturbance linear-quadratic regulation instance.
   - Section IV of `arXiv:2311.18020v2` consists of numerical unicycle simulation plots (`fig:unicycle`) rather than formal theorem statements; hypothesis alignments, clarifications, and repairs for Lemma 2.1, Propositions 3.1–3.2, Lemma 3.3, and Theorem 3.5 are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2311.18020.lean` — Root module re-exporting all formalization components.
- `Papers/arxiv-2311.18020/Defs.lean` — Plant model, Assumptions 1–5, safe-gradient controller, and interconnected ODE.
- `Papers/arxiv-2311.18020/ConverseLyapunov.lean` — Lemma 2.1 converse Lyapunov construction and trajectory derivative bound.
- `Papers/arxiv-2311.18020/ControllerProperties.lean` — Propositions 3.1, 3.2, and 3.4.
- `Papers/arxiv-2311.18020/ControllerJacobian.lean` — Differentiability and Hurwitz stability of the steady-state controller Jacobian $E$ and Lyapunov form $V(u)$.
- `Papers/arxiv-2311.18020/Stability.lean` — Lemma 3.3, coupling matrix $M \succ 0$, and Theorem 3.5.
- `Papers/arxiv-2311.18020/ExamplesAndCounterexamples.lean` — Intended-domain joint witness and compiling counterexamples for `## Formalization Notes`.
- `## Formalization Notes` — Statement discrepancies and compiling counterexamples.
