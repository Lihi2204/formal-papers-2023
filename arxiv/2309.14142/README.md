# Formalization of `arXiv:2309.14142v3`

## Formalization Notes

This document records mathematical discrepancies and specification refinements identified in the
compiled LaTeX source of Guido Carnevale, Nicola Bastianello, Giuseppe Notarstefano, and Ruggero
Carli, *ADMM-Tracking Gradient for Distributed Optimization over Asynchronous and Unreliable
Networks*, `arXiv:2309.14142v3` (`final_sbm_arxiv_gradient_admm.tex`,
DOI `10.1109/TAC.2025.3539454`).

Every discrepancy below is backed by a verified counterexample and an adjusted formulation proved under
standard Lean axioms in `namespace Papers.arxiv_2309_14142`.

---

### 1. Frozen time index and $\gamma$-uniform constants in Theorem 2.3 (Equation (6b))

- **Location**: Theorem 2.3, Equation (6b), `final_sbm_arxiv_gradient_admm.tex:890`
  (`arXiv:2309.14142v3`).
- **Issue**:
  - Equation (6b) evaluates the reduced-system Lyapunov function at the same time index $t$ after
    one step:
    $$W(x + \gamma f(x, z^{\mathrm{eq}}(x), t), t) - W(x, t) \le -c_3 \gamma \|x\|^2,$$
    rather than at the next time index $t + 1$. With the frozen time index $t$, a time-varying
    Lyapunov function $W(\cdot, t)$ can decrease at each frozen instant while the actual switched
    trajectory diverges exponentially for every sufficiently small $\gamma > 0$. (The paper's own
    Appendix B proof evaluates $W$ at $t + 1$, matching the boundary-layer condition Equation (5b)
    at line 867.)
  - Additionally, the prose statement of Theorem 2.3 places the existential constants
    $c_1, c_2, c_3, c_4 > 0$ inside $\forall \gamma \in (0, \bar{\gamma}_1)$, whereas the
    Appendix B proof treats $c_1, c_2, c_3, c_4$ as independent of $\gamma$ to construct a uniform
    threshold $\bar{\gamma} \in (0, \bar{\gamma}_1)$.
- **Formal Counterexample**:
  `Papers.arxiv_2309_14142.counterexample_theorem1_frozen_time_index`
  (`Papers/arxiv_2309_14142/Counterexamples.lean`), constructing a 2-periodic linear system on
  $\mathbb{R}^2$ satisfying all literal hypotheses of Theorem 2.3 (including the frozen-index
  inequality for all $\gamma \in (0, 1/60)$) whose trajectory diverges exponentially for every
  $\gamma \in (0, 1/60)$.
- **Formalization**: Replace $W(x + \gamma f(x, z^{\mathrm{eq}}(x), t), t)$ by
  $W(x + \gamma f(x, z^{\mathrm{eq}}(x), t), t + 1)$, quantify $c_1, c_2, c_3, c_4 > 0$ outside
  $\forall \gamma \in (0, \bar{\gamma}_1)$ (matching the Appendix B proof and the downstream
  reduced-system Lyapunov constructions in Lemmas 4.4 and 6.2), and allow the $\gamma$-indexed
  family $W_\gamma(x, t)$ produced by discrete-time averaging in the R-ATG proof. Formalized in
  `Papers.arxiv_2309_14142.theorem_generic` and
  `Papers.arxiv_2309_14142.theorem_generic_family`
  (`Papers/arxiv_2309_14142/SingularPerturbation.lean`).

---

### 2. Parameter and initial-state quantifier order in Theorems 2.3, 3.1, 5.3, and 7.1

- **Location**:
  - Theorem 2.3, `final_sbm_arxiv_gradient_admm.tex:901-914`;
  - Theorem 3.1, `final_sbm_arxiv_gradient_admm.tex:1173-1177`;
  - Theorem 5.3, `final_sbm_arxiv_gradient_admm.tex:2340-2344`;
  - Theorem 7.1, `final_sbm_arxiv_gradient_admm.tex:3077-3081`
  (`arXiv:2309.14142v3`).
- **Issue**:
  - In Theorem 2.3, the existential constants $\kappa_1, \kappa_2 > 0$ are placed outside the
    universal quantifier $\forall \gamma \in (0, \bar{\gamma})$. Since the slow-system contraction
    rate scales like $1 - O(\gamma)$, no single $\kappa_2 > 0$ can bound $(1 - \gamma)^t$
    uniformly as $\gamma \to 0^+$.
  - In Theorems 3.1, 5.3, and 7.1, the thresholds $\bar{\gamma}$ / $\bar{\gamma}_{\mathrm{R}}$ /
    $\bar{\alpha}_{\mathrm{R}}$, decay constants $(c_1, c_2)$ / $(a_3, a_4)$, and ISS
    comparison data $(\beta, \nu, c^0)$ are quantified before $(\rho, \alpha, \gamma, \delta)$
    and the initial state $(x^0, z^0)$. In fact, $\bar{\gamma}$ depends on $(\rho, \alpha, \delta)$,
    the decay rates and ISS functions $(\beta, \nu)$ depend on $(\rho, \alpha, \gamma, \delta)$,
    and the initial-error factor (denoted $c_1$, $a_3$, or $c^0 = \|\xi^0\|$ in the proofs) scales
    proportionally with the initial distance
    $\sqrt{\|x^0 - \mathbf{1} x^\star\|^2 + \|M^\top z^0 - z_\perp^{\mathrm{eq}}(x^0 - \mathbf{1} x^\star)\|^2}$.
- **Formal Counterexamples**:
  - `Papers.arxiv_2309_14142.counterexample_theorem1_quantifier_order`
    (`Papers/arxiv_2309_14142/Counterexamples.lean`);
  - `Papers.arxiv_2309_14142.counterexample_theorem2_quantifier_order`
    (`Papers/arxiv_2309_14142/Counterexamples.lean`), providing a counterexample to the literal
    Theorem 3.1 quantifier order on $K_2$ with $f_i(x) = \frac{1}{2}\|x\|^2$ both for arbitrary
    initial states and even for fixed $(\rho, \alpha, \delta, x^0, z^0)$.
- **Adjusted formulations**: Place each threshold and decay/ISS constant after the parameters on
  which it depends, and express the initial-state prefactor explicitly in terms of
  $\sqrt{\|x^0 - \mathbf{1} x^\star\|^2 + \|M^\top z^0 - z_\perp^{\mathrm{eq}}(x^0 - \mathbf{1} x^\star)\|^2}$.
  In addition, `theorem_ratg_robustness` (Theorem 7.1) uses the explicit step-size bound
  $0 < \delta < 4\mu / (N L^2)$ (matching Lemma 6.2 and Theorem 5.3) and accounts for the exact
  $z_\perp^{\mathrm{eq}}(x_{\mathrm{nom}} + e_x)$ shift under primal perturbations $e_x^t$.
  Formalized in `theorem_generic`, `theorem_atg_convergence`, `theorem_ratg_convergence`,
  `theorem_ratg_robustness`, and `remark_atg_robustness`.

---

### 3. Unrestricted $\alpha \in (0, 1)$ in Lemma 6.1 and Theorem 5.3

- **Location**:
  - Lemma 6.1, `final_sbm_arxiv_gradient_admm.tex:2574-2578`;
  - Theorem 5.3, `final_sbm_arxiv_gradient_admm.tex:2337-2345`
  (`arXiv:2309.14142v3`).
- **Issue**: Lemma 6.1 asserts that the time-varying R-ATG boundary-layer system
  $\tilde{z}_\perp^{t+1} = (I - \alpha M^\top \Psi(t) K M)\tilde{z}_\perp^t$ is globally
  exponentially stable for *every* $\alpha \in (0, 1)$ under Assumption 5.2, and Theorem 5.3
  asserts convergence of Algorithm 2 (R-ATG) for every $\rho > 0$ and $\alpha \in (0, 1)$ with
  $\gamma \in (0, \bar{\gamma}_{\mathrm{R}})$. (By contrast, Theorem 7.1 at line 3077 restricts
  $\alpha \in (0, \bar{\alpha}_{\mathrm{R}})$.) Because the partial-update matrices
  $I - \alpha \Psi(t) K$ are non-normal and do not commute across time steps, a $T_{\max}$-step
  product $\prod_{\tau=t+1}^{t+T_{\max}} (I - \alpha \hat{F}(\tau))$ can have spectral radius
  strictly greater than $1$ when $\alpha \in (0, 1)$ is close to $1$.
- **Formal Counterexamples**:
  On the 4-vertex star graph $S_4$ (`starGraph4`) with penalty $\rho = 10$, $\alpha = 19/20 \in (0, 1)$,
  a 3-periodic link-activation schedule (`lamStar`, `betaStar`) satisfying both Assumption 5.2
  (`starGraph4_hasNetworkImperfections`) and uniform link averages
  (`starGraph4_hasUniformLinkAverages`), and $\ker(K) = \{0\}$ (`starGraph4_admmKerSub_eq_bot`):
  - `Papers.arxiv_2309_14142.counterexample_lemma5_star4`
    (`Papers/arxiv_2309_14142/StarCounterexample.lean`): the 3-step boundary-layer monodromy
    matrix has a real eigenvalue $l < -1$, producing an exponentially diverging trajectory of
    the R-ATG boundary-layer system.
  - `Papers.arxiv_2309_14142.counterexample_theorem3_star4`
    (`Papers/arxiv_2309_14142/StarCounterexample.lean`): for $f_i(x) = \frac{1}{2}\|x\|^2$
    ($\mu = 4$, $L = 1$), $\delta = 1/2 \in (0, 4\mu/(NL^2))$, $\rho = 10$, and
    $\alpha = 19/20 \in (0, 1)$, there exists $\gamma_0 > 0$ such that for *every*
    $\gamma \in (0, \gamma_0)$, Algorithm 2 (R-ATG) has an exponentially diverging primal
    trajectory.
- **Adjusted formulations**: Restrict $\alpha \in (0, \bar{\alpha}_{\mathrm{R}})$ (for a
  problem-dependent threshold $\bar{\alpha}_{\mathrm{R}} \in (0, 1)$, matching Theorem 7.1) and
  assume uniform Cesàro link-activation averages (`HasUniformLinkAverages`, complementing the
  uniform agent-activation averages already in Assumption 5.2). Using the
  $\Psi_{\mathrm{av}}^{-1}$-weighted quotient quadratic Lyapunov operator and discrete-time
  averaging (`discrete_averaging_quadratic`), we prove global exponential stability of the R-ATG
  boundary layer and full R-ATG dynamics in `Papers.arxiv_2309_14142.lemma_bl_ralgo`,
  `Papers.arxiv_2309_14142.lemma_bl_ralgo_ges`,
  `Papers.arxiv_2309_14142.theorem_ratg_convergence`, and
  `Papers.arxiv_2309_14142.theorem_ratg_robustness`.

## Source & Attribution

- **Title**: *ADMM-Tracking Gradient for Distributed Optimization over Asynchronous and Unreliable Networks*
- **Author(s)**: Guido Carnevale, Nicola Bastianello, Giuseppe Notarstefano, Ruggero Carli
- **Copyright**: Copyright © 2023 Guido Carnevale, Nicola Bastianello, Giuseppe Notarstefano, Ruggero Carli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14142 (`arXiv:2309.14142v3`); DOI: https://doi.org/10.1109/TAC.2025.3539454; arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Verification Scope

This Lean 4 formalization covers the mathematical theory in `arXiv:2309.14142v3` (Sections II–VII
and Appendices A–B), proving every assumption, algorithm reformulation, lemma, theorem, and
analytical remark under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero external megatheorems and zero `sorry`s.

During formalization, three concrete mathematical discrepancies were identified in the compiled
statements of Theorem 2.3, Theorem 3.1, Theorem 5.3, Lemma 6.1, and Theorem 7.1. For each
discrepancy, we committed both a verified counterexample on genuine canonical carriers and a sharp
repaired theorem that carries through all downstream proofs; see
[Formalization Notes](#formalization-notes).

Section VIII (numerical simulations and plots) and Section IX (concluding discussion) consist of
experimental evaluations and prose commentary rather than formal mathematical claims, and are
therefore outside the theorem inventory.

---

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2309_14142` and are re-exported by
`Papers/arxiv_2309_14142.lean`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2309_14142/Defs.lean` | Network state/dual spaces (`StateSpace`, `Arc`, `DualVec`, `DualSpace`, `TotalVec`), Assumptions 2.1, 2.2, and 5.2 (`SimpleGraph.Connected`, `IsProblemSetup`, `HasNetworkImperfections`, `HasUniformLinkAverages`), unique minimizer `IsProblemSetup.existsUnique_minimizer`, consensus/disagreement decomposition, ADMM operators (`swapOp`, `incOp`, `scaleOp`, `dualScaleOp`, `admmOp`), Algorithm 1 (`atgLocalStep`, `atgAggStep`, `atgTraj`) + quadratic ADMM optimality (`atgLocalYS_isMinOn_quadratic`), Algorithm 2 (`ratgLocalStep`, `ratgAggStep`, `ratgTraj`), local/aggregate equivalences, and disturbed trajectories (`ratgErrTraj`, `atgErrTraj`, `seqSupNorm`). |
| `Papers/arxiv_2309_14142/SingularPerturbation.lean` | Amended Theorem 2.3 (`theorem_generic`, `theorem_generic_family`) following the Appendix B composite Lyapunov proof, Converse Quadratic Lyapunov Theorem (`converse_lyapunov_ges`), Quadratic ISS-Lyapunov Theorem (`iss_of_quadratic_lyapunov`), and Discrete-Time Averaging for quadratic Lyapunov functions (`discrete_averaging_quadratic`). |
| `Papers/arxiv_2309_14142/AdmmSpectrum.lean` | Direct spectral proof for the ADMM consensus operator `admmOp`, orthonormal `ker(K)` / `ker(K)ᗮ` decomposition (`basisB`, `basisM`, `projB`, `projM`), Lemma 4.1 (`lemma_results_B_K`, `lemma_results_B_P_A`, `lemma_results_incX`, `lemma_results_incG`), Lemma 4.2 (`lemma_F`, `exists_contraction_id_sub_smul_opF`), and the dual equilibrium manifold `zPerpEq` with equilibrium identities (`eq_equilibrium_ralgo`, `eq_results_equilibrium`) and Lipschitz bound (`exists_lipschitz_zPerpEq`). |
| `Papers/arxiv_2309_14142/AtgAnalysis.lean` | Singularly perturbed reformulation of Algorithm 1 (`atgSlowField`, `atgFastMap`, `atg_projB_invariant`, `atgTraj_eq_spTraj`), Lemma 4.3 (`lemma_bl_algo`), Lemma 4.4 (`lemma_rs_algo`), uniform-in-initial-time GES (`atg_sp_ges`), and Theorem 3.1 (`theorem_atg_convergence`, adjusted formulation). |
| `Papers/arxiv_2309_14142/RatgAnalysis.lean` | Singularly perturbed reformulation of Algorithm 2 (`ratgSlowField`, `ratgFastMap`, `ratgBlOp`, `ratgTraj_eq_spTraj`), Lemma 6.1 (`lemma_bl_ralgo`, `lemma_bl_ralgo_ges`, adjusted formulation via the `Ψ_av⁻¹`-weighted quotient Lyapunov operator and discrete averaging), Lemma 6.2 (`lemma_rs_ralgo`), uniform-in-initial-time GES (`ratg_sp_ges`), and Theorem 5.3 (`theorem_ratg_convergence`, adjusted formulation). |
| `Papers/arxiv_2309_14142/Robustness.lean` | Section VII coordinate map `spXiNomMap`, general converse-Lyapunov ISS theorem (`sp_perturbed_iss`, accounting for the exact `zPerpEq` shift under `e_x^t`), disturbed coordinate transformations (`ratgErrTraj_transformed`, `atgErrTraj_transformed`), Theorem 7.1 (`theorem_ratg_robustness`, adjusted formulation), and Remark 7.2 (`remark_atg_robustness`). |
| `Papers/arxiv_2309_14142/Counterexamples.lean` | Formal counterexamples to the frozen time index in Theorem 2.3 (`counterexample_theorem1_frozen_time_index`) and literal quantifier orders in Theorems 2.3 and 3.1 (`counterexample_theorem1_quantifier_order`, `counterexample_theorem2_quantifier_order`), plus a heterogeneous joint non-vacuity witness on `K_2` (`joint_nonvacuity_witness`). |
| `Papers/arxiv_2309_14142/StarCounterexample.lean` | Formal counterexamples on the 4-vertex star graph `S_4` to the literal `α ∈ (0, 1)` claims in Lemma 6.1 (`counterexample_lemma5_star4`) and Theorem 5.3 (`counterexample_theorem3_star4`). |

---

## Correspondence with Paper Statements

| Paper Statement (`arXiv:2309.14142v3`) | Lean Declaration (`Papers.arxiv_2309_14142.*`) | Notes |
|---|---|---|
| Assumption 2.1 | `SimpleGraph.Connected G` | Connected undirected graph on `Fin N` |
| Assumption 2.2 | `IsProblemSetup f g μ L` | `μ`-strongly convex aggregate `aggObj f` + `L`-Lipschitz gradients `g i` |
| Theorem 2.3 | `theorem_generic`, `theorem_generic_family` | Repaired next-step index `t + 1`, quantifier order, and `γ`-independent `c₁..c₄` matching Appendix B (see `## Formalization Notes`) |
| Algorithm 1 | `atgLocalStep`, `atgAggStep`, `atgLocalStep_eq_atgAggStep`, `atgLocalYS_isMinOn_quadratic` | Local/aggregate equivalence and quadratic ADMM optimality |
| Theorem 3.1 | `theorem_atg_convergence` | Repaired quantifier order; `0 < δ < 2 μ / (N L²)` |
| Lemma 4.1 | `lemma_results_B_K`, `lemma_results_B_P_A`, `lemma_results_incX`, `lemma_results_incG` | Kernel-projection identities |
| Lemma 4.2 | `lemma_F`, `exists_contraction_id_sub_smul_opF` | Schur stability of `I - α F` for `α ∈ (0, 1)` |
| Lemma 4.3 | `lemma_bl_algo` | Quadratic Lyapunov function for the ATG boundary layer |
| Lemma 4.4 | `lemma_rs_algo` | Quadratic consensus/disagreement Lyapunov function for the ATG reduced system |
| Assumption 5.2 | `HasNetworkImperfections G lam beta` | Essentially cyclic activations + uniform agent averages; paired with `HasUniformLinkAverages` for R-ATG averaging |
| Algorithm 2 | `ratgLocalStep`, `ratgAggStep`, `ratgLocalStep_eq_ratgAggStep` | Asynchronous and lossy local/aggregate equivalence |
| Theorem 5.3 | `theorem_ratg_convergence` | Repaired `α ∈ (0, αbar)` + `HasUniformLinkAverages` + quantifier order (see `## Formalization Notes`) |
| Lemma 6.1 | `lemma_bl_ralgo`, `lemma_bl_ralgo_ges` | Repaired `α ∈ (0, αbar)` + `HasUniformLinkAverages` (see `## Formalization Notes`) |
| Lemma 6.2 | `lemma_rs_ralgo` | Weighted quadratic Lyapunov function for the averaged R-ATG reduced system |
| Theorem 7.1 | `theorem_ratg_robustness` | Repaired quantifier order + `HasUniformLinkAverages` + explicit `0 < δ < 4 μ / (N L²)`; accounts for exact `zPerpEq` shift under `e_x^t` |
| Remark 7.2 | `remark_atg_robustness` | Global ISS of disturbed ATG over perfect networks |
| Joint non-vacuity witness | `joint_nonvacuity_witness` | Heterogeneous quadratic problem on `K_2` with nontrivial asynchronous/lossy schedules |
