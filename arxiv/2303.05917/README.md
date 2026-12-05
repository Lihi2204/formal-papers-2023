# International Vaccine Allocation: An Optimization Framework (`arXiv:2303.05917v3`)

Lean 4 formalization of the mathematical models, analytical derivations, simulation recurrences,
and optimization properties in *International Vaccine Allocation: An Optimization Framework* by
Abraham Holleran, Susan E. Martonosi, and Michael Veatch (`arXiv:2303.05917v3`). All declarations
live in `namespace Papers.arxiv_2303_05917` and are verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conditional
conjecture hypotheses.

## Source & Attribution

- **Title**: *International Vaccine Allocation: An Optimization Framework*
- **Author(s)**: Abraham Holleran, Susan E. Martonosi, Michael Veatch
- **Copyright**: Copyright © 2023 Abraham Holleran, Susan E. Martonosi, Michael Veatch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05917 (`arXiv:2303.05917v3`); arXiv q-bio.PE (2023, revised 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Formalized mathematical content** (Sections 3–5 of `sn-article-ARXIV-2024_08_20_SIM.tex` up to
  `\end{document}`):
  - **Section 3.1 (`CompartmentalODE.lean`)**: Eight-compartment `SEIR-V` state space and transition
    topology (`SimpleGraph.Connected` and DAG ranking into absorbing `D`/`R`, Figure 1
    ), baseline donor and nondonor area and global epidemic parameters (Tables
    1–3, –), behavioral and non-behavioral equivalent
    infectious population $I^E(t)$ with root characterization and peak ceiling $N I_{\max}/4$
    (Equations , ), piecewise administered vaccinations $V^*(t)$, and discrete-time `SEIR-V` difference dynamics with
    population conservation, monotone cumulative deaths and recoveries, and active-trajectory
    non-vacuity witnesses.
  - **Section 3.2 (`VariantEmergence.lean`)**: Cumulative nondonor unvaccinated infectious
    person-days $I_{\mathbf{cum}}(t)$, Gamma mutation law
    $X \sim \mathrm{Gamma}(\kappa, r)$ parameterized by mean $\mu$ and coefficient of variation
    $CV = 1/\sqrt{\kappa}$ via `ProbabilityTheory.gammaMeasure` (including exact realization as the
    sum of $\kappa$ independent $\mathrm{Exp}(1/c)$ variables, exact mean $\mu$, variance
    $(\mu CV)^2$, and $CV$), emergence day probability $P(Y = t) = F(I_{\mathbf{cum}}(t)) -
    F(I_{\mathbf{cum}}(t-1))$, first threshold day $t^*$,
    emergence area selection $m$, conditional logistic dominance sigmoid $\phi(t \mid Y = s)$, expected variant proportion $\phi(t)$, deterministic
    special case $CV = 0$, nominal rate $\alpha(t) = \alpha_0 + \Delta\alpha\,\phi(t)$, and spatially lagged area rates $\beta_a(t)$ (, Figure
    4 ).
  - **Section 3.3 (`PriorityReallocation.lean`, `Simulation.lean`, `SimulationInvariants.lean`)**:
    Steady-state initial compartment and willingness formulas, unclamped
    post-infection willingness and pre-reallocation cap $V^-(t)$, unused pool $Q$, greedy priority vaccine reallocation $V_a^*(t)$ with exact min-cap dose
    utilization, causal multi-area `simulateSeirV` trajectory construction,
    equivalence between online causal and whole-trajectory transmission rates $\beta_a(t)$, temporal
    coherence of variant emergence once $I_{\mathbf{cum}}(t) \ge \mu$, exact population and budget
    conservation, $V^*(t)$ fixed-point idempotence, and finite- and infinite-horizon nonnegativity,
    willingness, and behavioral-ceiling invariants.
  - **Section 3.4 & Table 6 (`HerdImmunity.lean`)**: Continuous-time linearized infectious ODEs,
    unvaccinated and vaccinated basic reproduction numbers $R_0$ and $R_0^V$, stability equivalences
    and exponential decay bounds, mixed-population Jacobian
    eigenvalue analysis and exact necessary-and-sufficient threshold $(S + p^e p^r S^V)/N <
    \gamma/\beta$, equilibrium vaccinated-to-unvaccinated infectious ratio
    $\psi = I^V / I \to p^r S^V / S$ (`Filter.Tendsto`), equilibrium relative risk $p^r$,
    vaccinated case proportion $p^r S^V / (p^r S^V + S)$, and numerical verification of all twelve
    critical proportions in Table 6 within $0.005$.
  - **Section 4 & Section 5 (`OptimizationModel.lean`, `LinearApproximation.lean`,
    `LambdaOptimalityWitness.lean`)**: Complete `SEIR-OPT` nonlinear optimization model
    (–), exact unconditional equivalence with zero-waste fixed
    points of `simulateSeirV`, time-weighted Lagrangian surrogate objective,
    $\lambda$-optimality monotonicity and unconditional three-area strict $\lambda$-tradeoff witness
    (Section 5.1 ), linearized LP trust-region subproblem convexity and
    quadratic linearization error bounds, Algorithm 1 inner-loop
    iterates ($\epsilon_j = \epsilon_0 \phi^j \to 0$, antitone and consistent incumbents,
    `SEIR-OPT` feasibility of $V^{\mathrm{opt}}$, Table 4  with $\epsilon_0 =
    500, \phi = 0.8$), and three-area Scenario 3.1 intended-domain feasibility witnesses (Table 5
     with $\mu = 55{,}000, CV = 1/3$).
  - **Empirical Gurobi experiments (Section 5, Tables 5, 7–8, Figures 2–6)**: Empirical solver run
    tables and trajectory plots generated externally in Gurobi 11.0 are non-theorem numerical
    experiments; the mathematical properties referenced in Section 5 ($\lambda$-optimality
    monotonicity and strict tradeoff witness in Section 5.1, Table 6 herd-immunity critical
    proportions in Section 5.2, and Scenario 3.1 multi-area feasibility) are formalized directly.

## Formalization Notes

- **Scaling factor $\gamma$ in the displayed Jacobian eigenvalues of Section 3.4 (, `sn-article-ARXIV-2024_08_20_SIM.tex:750–756`, `arXiv:2303.05917v3`)**:
  - For the continuous-time linearized infectious ODE system $\dot{I} = \beta (S/N)(I + p^e I^V) -
    \gamma I$ and $\dot{I}^V = p^r \beta (S^V/N)(I + p^e I^V) - \gamma I^V$, lines 750–756 display
    the Jacobian matrix
    $$J = \begin{bmatrix} \beta S/N - \gamma & p^r \beta S^V/N \\ p^e \beta S/N & p^r p^e \beta S^V/N - \gamma \end{bmatrix}$$
    (with off-diagonal entries transposed relative to standard row/column ordering, preserving the
    characteristic polynomial) and state its eigenvalues as $-1$ and
    $\frac{p^r p^e \beta S^V}{\gamma N} + \frac{\beta S}{\gamma N} - 1$.
  - Those two numbers are the exact eigenvalues of the dimensionless rescaled matrix
    $\gamma^{-1} J$ (`Papers.arxiv_2303_05917.rescaled_herdJacobianPrinted_eigenvalues`), whereas
    $J$ itself has eigenvalues $-\gamma$ and $\frac{\beta S + p^r p^e \beta S^V}{N} - \gamma$
    (`Papers.arxiv_2303_05917.herdJacobian_det_sub_smul`,
    `Papers.arxiv_2303_05917.herdJacobianPrinted_det_sub_smul`). For any positive exit rate
    $\gamma \neq 1$, neither $-1$ nor the $\gamma$-divided formula is an eigenvalue of $J$,
    verified on baseline donor parameters under all standing hypotheses in
    `Papers.arxiv_2303_05917.jacobian_printed_eigenvalue_counterexample` (standard Lean axioms
    only).
  - Because $\gamma > 0$, multiplying eigenvalues by $\gamma$ preserves strict negativity, so the
    paper's mixed-population stability condition Equation ,
    $\frac{S + p^e p^r S^V}{N} < \frac{\gamma}{\beta}$, holds verbatim and is proved necessary and
    sufficient in `Papers.arxiv_2303_05917.mixed_eigenvalues_neg_iff` and
    `Papers.arxiv_2303_05917.mixed_charRoots_neg_iff`, with all downstream decay and equilibrium
    ratio proofs intact.

## Module Map

| File | Content |
| :--- | :--- |
| `Papers/arxiv_2303_05917.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2303_05917/CompartmentalODE.lean` | Section 3.1: `SEIR-V` graph, Tables 1–3, equivalent infectiousness $I^E(t)$, $V^*(t)$, discrete dynamics |
| `Papers/arxiv_2303_05917/HerdImmunity.lean` | Section 3.4 & Table 6: $R_0$, $R_0^V$, Jacobian eigenvalues, mixed threshold, stationary ratio $\psi$ |
| `Papers/arxiv_2303_05917/VariantEmergence.lean` | Section 3.2 & Fig. 4: Gamma mutation law, $P(Y = t)$, sigmoid $\phi(t \mid Y = s)$, $\phi(t)$, $CV=0$ case, $\alpha(t)$, $\beta_a(t)$ |
| `Papers/arxiv_2303_05917/PriorityReallocation.lean` | Section 3.3: initial conditions, unclamped $V^-(t)$, unused pool $Q$, greedy priority reallocation $V_a^*(t)$ |
| `Papers/arxiv_2303_05917/Simulation.lean` | Section 3.3: causal `simulateSeirV`, whole-trajectory $\beta_a(t)$ equivalence, emergence coherence, conservation, $V^*$ idempotence |
| `Papers/arxiv_2303_05917/SimulationInvariants.lean` | Section 3.3: finite- and infinite-horizon nonnegativity, willingness, and behavioral-ceiling invariants |
| `Papers/arxiv_2303_05917/OptimizationModel.lean` | Section 4 & Section 5.1: `SEIR-OPT` (–), simulation equivalence, Lagrangian $\lambda$-optimality |
| `Papers/arxiv_2303_05917/LinearApproximation.lean` | Section 4 & Section 5: linearized LP subproblem, Algorithm 1, Table 4, Scenario 3.1 witnesses |
| `Papers/arxiv_2303_05917/LambdaOptimalityWitness.lean` | Section 5.1: unconditional 3-area non-vacuity and strict objective tradeoff for exact $\lambda$-optimality |
