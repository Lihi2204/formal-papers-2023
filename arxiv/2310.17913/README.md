# An Advanced Fuel Efficiency Optimization Model with Fractional Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Md Isfakul Anam and Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional Programming* (`arXiv:2310.17913v1`). All formalized theorems are proved under standard Lean axioms.

## Formalization Notes

The notes below record mathematical discrepancies and modeling clarifications identified while formalizing Md Isfakul Anam and Tuyen Vu, *An Advanced Fuel Efficiency Optimization Model with Fractional Programming* (`arXiv:2310.17913v1`, compiled source `main.tex`).

### 1. Multiplicative vs. Sum-of-Ratios Auxiliary Objective and Zero-Numerator Attainment (Section 2.2, Equations (18)–(19), lines 234–261)

- **Source location**: `main.tex`, Section 2.2, Equations (18) and (19), lines 234–261 (`arXiv:2310.17913v1`).
- **Note**:
  1. Equation (18) writes the auxiliary objective for the sum-of-ratios problem $H(x) = \sum_{i=1}^m A_i(x)/B_i(x)$ (Equation (17)) as
     $$F(x, \zeta, \beta) = \frac{1}{2} \sum_{i=1}^m \left[\zeta_i (A_i(x))^2 + \beta_i (B_i(x))^2\right]$$
     subject to $\zeta_i \beta_i \ge 1$ and $(\zeta, \beta) > 0$, and states on line 242 that optimal solutions $(x^*, \zeta^*, \beta^*)$ satisfy $H(x^*) = F(x^*, \zeta^*, \beta^*)$. In Konno–Kuno–Yajima (1994), this formula corresponds to the *product* problem $\sum_{i=1}^m A_i(x) B_i(x)$ (Equation (16) with $f_i = A_i, g_i = B_i$); for positive $A_i(x), B_i(x)$, minimizing over $\zeta_i, \beta_i > 0$ with $\zeta_i \beta_i \ge 1$ yields $\sum_{i=1}^m A_i(x) B_i(x)$ rather than $\sum_{i=1}^m A_i(x)/B_i(x)$.
  2. Analogously, Equation (19) writes $f(P, \zeta, \beta) = \frac{1}{2}[\sum_{i=1}^m (\zeta_i (P_{i,g}^t)^2 + \beta_i \eta_{i,g}^2)]\Delta t$, multiplying by $\eta_{i,g}^2$ instead of dividing by $\eta_{i,g}^2$, and omitting the factor $1/\alpha$ and time summation $\sum_{t=0}^T$ from Equation (1).
  3. When $A_i(x^*) = 0$ and $B_i(x^*) > 0$ (as occurs when a generator has zero dispatch $P_{i,g}^t = 0$), $\inf_{\zeta_i, \beta_i > 0,\, \zeta_i \beta_i \ge 1} \frac{1}{2}[\zeta_i \cdot 0^2 + \beta_i (1/B_i(x^*))^2] = 0$, so the infimum is not attained at any finite strictly positive pair $(\zeta_i^*, \beta_i^*) \in (0, \infty)^2$.
- **Lean counterexample**: `Papers.arxiv_2310_17913.erratum_eq18_product_vs_ratio` and `Papers.arxiv_2310_17913.erratum_eq18_zero_numerator_unattained` in `Papers/arxiv_2310_17913/CaseStudiesAndErrata.lean`.
- **Formalized statement**: Replace $B_i(x)$ by $1/B_i(x)$ in Equation (18) (`ratioAuxObjective` in `FractionalReformulation.lean`), restore $\frac{1}{\alpha}\sum_{t=0}^T$ and $1/\eta_{i,g}^2$ in Equation (19) (`fuelAuxObjective`), prove infimal equivalence on $\{A_i(x) \ge 0,\, B_i(x) > 0\}$ (`sInf_ratioAuxObjective_eq_sumOfRatiosObj`), prove auxiliary-to-original global optimality transfer over the full $\{A_i(x) \ge 0,\, B_i(x) > 0\}$ (resp. $\{P_{i,g}^t \ge 0,\, \eta_{i,g} > 0\}$) domain (`isMinOn_sumOfRatiosObj_of_isMinOn_ratioAuxObjective`, `isMinOn_fuelConsumption_of_isMinOn_fuelAuxObjective`, `isMinOn_fuelConsumption_acFeasible_of_isMinOn_fuelAuxObjective`), and prove original-to-auxiliary transfer requiring strict positivity only at the minimizer $x^*$ or $d^*$ (`isMinOn_ratioAuxObjective_of_isMinOn_sumOfRatiosObj`, `isMinOn_fuelAuxObjective_of_isMinOn_fuelConsumption`).

### 2. Reactive Power Injection Sign (Section 2.1, Equation (5), line 141)

- **Source location**: `main.tex`, Section 2.1, Equation (5), line 141 (`arXiv:2310.17913v1`).
- **Note**: Equation (5) writes
  $$Q_{i,\mathrm{inj}} = \sum_{k \in B} V_i V_k (G_{ik} \sin\theta_{ik} + B_{ik} \cos\theta_{ik})$$
  with a $+$ sign before $B_{ik}\cos\theta_{ik}$, whereas standard AC power flow $\mathrm{Im}(V_i e^{j\theta_i} \sum_k Y_{ik}^* V_k e^{-j\theta_k})$ and Equation (23) (line 273) use $-B_{ik}\cos\theta_{ik}$ (and exclude the diagonal index $k = i$ from the off-diagonal sum when separating $-\sqrt{2}u_i B_{ii}$).
- **Lean counterexample**: `Papers.arxiv_2310_17913.erratum_eq5_reactive_sign_mismatch` in `Papers/arxiv_2310_17913/CaseStudiesAndErrata.lean`.
- **Formalized statement**: `acReactiveInjection` in `NetworkModel.lean` uses $G_{ik}\sin(\theta_i - \theta_k) - B_{ik}\cos(\theta_i - \theta_k)$, matching Equation (23) identically under the lifted substitution (`liftedReactiveInjection_liftAcDispatch` in `ConvexRelaxation.lean`).

### 3. Nodal ESS Active-Power Injection and Horizon Summation (Section 2.1, Equations (2) and (14))

- **Source location**: `main.tex`, Section 2.1, Equation (2) (line 129) and Equation (14) (line 197).
- **Note**: Equation (2) writes the nodal active power balance as $P_{i,\mathrm{inj}} = P_{i,g} - P_{i,l}$ without explicitly displaying the energy storage system (ESS) active-power injection $P_{i,b}^{r,t}$ coupled to the network via Equations (12)–(15). In `IsAcFeasible` (`Papers/arxiv_2310_17913/NetworkModel.lean`), the nodal active power balance includes the bus-indexed ESS active-power injection term. In Equation (14), the upper summation limit printed as $\sum_{t=0}^{t} P_{i,b}^{r,t} = 0$ is formalized as $\sum_{t=0}^{T} P_{i,b}^{r,t} = 0$ over the full planning horizon $T$, matching the accompanying prose.

### 4. Jabr SOCP Off-Diagonal Summation, Lifted Voltage Bounds, and Taylor Linearization Notation (Section 2.3, Equations (8), (22)–(23), and (28))

- **Source location**: `main.tex`, Section 2.1 Equation (8) (line 158) and Section 2.3 Equations (22)–(23) and (28) (lines 268–306).
- **Note**:
  1. In Equations (22)–(23), the diagonal terms $\sqrt{2}u_i G_{ii}$ and $-\sqrt{2}u_i B_{ii}$ are separated out while the summation is written over $k \in B$; `liftedActiveInjection` and `liftedReactiveInjection` (`Papers/arxiv_2310_17913/ConvexRelaxation.lean`) restrict the off-diagonal sum to $k \ne i$ (`Finset.univ.erase i`) to avoid double-counting the diagonal entry.
  2. In `IsSocpRelaxedFeasible`, the voltage magnitude bounds of Equation (8) ($V_i^{\min} \le V_i^t \le V_i^{\max}$) are represented in terms of the lifted squared-voltage variable $u_i = V_i^2/\sqrt{2}$ as $(V_i^{\min})^2/\sqrt{2} \le u_i^t \le (V_i^{\max})^2/\sqrt{2}$, with explicit domain hypotheses ($V > 0$, $\theta_{ik} \in (-\pi/2, \pi/2)$, $W_{R_{ik}}^{(q)} \ne 0$) for Equations (27)–(28).
  3. In Equation (28), the trailing symbol $W_{i_{ik}}$ is a typographical variant of $W_{I_{ik}}$ and is formalized as $W_{I_{ik}}$ in `IsTaylorAngleLinearized` and `taylorAngleLinearized_iff_firstOrderTaylor`.

### 5. Alternating Subproblem Denominators and Algorithm 1 Step/Loop Clarifications (Section 3, Equations (29)–(30) and Algorithm 1)

- **Source location**: `main.tex`, Section 3, Equations (29)–(30) (lines 321–335) and Algorithm 1 (lines 344–354).
- **Note**:
  1. Equations (29)–(30) inherit the uninverted $(B_i(x))^2$ term from Equation (18); `primalSubproblemObj` and `multiplierSubproblemObj` (`Papers/arxiv_2310_17913/AlgorithmAndCones.lean`) replace $(B_i(x))^2$ with $(1/B_i(x))^2$ for consistency with the sum-of-ratios objective.
  2. In Algorithm 1, Step 3 is omitted from the step numbering, Step 4 reuses $(\zeta_i, \beta_i)$ for both the cutting-plane decision variables and the reference iterate, and Step 5 writes "return to step 0" (meaning Step 1 after initializing $i = 0$ once). `IsAlgorithm1Trajectory` models the exact alternating loop solving Equation (29) and Equation (30) over $\{\zeta_i > 0, \beta_i > 0, \zeta_i \beta_i \ge 1\}$ (deriving the closed-form multipliers via `algorithm1_multiplier_eq_optRatio`), while `IsCuttingPlaneTrajectory` models the active outer-approximation cutting-plane reading in which Step 2 solves Equation (30) over `IsHyperbolicCutFeasible (cuts k i)` and Step 4 strictly separates violated iterates with $\zeta_i^{(k)} \beta_i^{(k)} < 1$ (`cuttingPlane_active_separation`, `cuttingPlane_nonvacuity_witness`).

## Source & Attribution

- **Title**: *An Advanced Fuel Efficiency Optimization Model with Fractional Programming*
- **Author(s)**: Md Isfakul Anam, Tuyen Vu
- **Copyright**: Copyright © 2023 Md Isfakul Anam, Tuyen Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17913 (`arXiv:2310.17913v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers the mathematical optimization formulation, fractional programming reformulation, second-order cone relaxation, iterative hyperbolic cutting-plane algorithm, and test-system parameter models of `arXiv:2310.17913v1` (Sections 2–4):

- **Section 2.1 (`NetworkModel.lean`)**: Multi-period AC optimal power flow (AC-OPF) with energy storage systems (ESS) and sum-of-ratios fuel consumption objective (Equations (1)–(15)), concavity of quadratic generator efficiency curves (`concaveOn_generatorEfficiency`), cyclic ESS energy conservation (`ess_energy_telescope`), and explicit AC-feasible dispatch witnesses (`acFeasible_nonempty_witness`).
- **Section 2.2 (`FractionalReformulation.lean`)**: Konno–Kuno–Yajima hyperbolic auxiliary reformulation of sum-of-ratios objectives (Equations (16)–(21)), global majorization (`sumOfRatiosObj_le_ratioAuxObjective`), exact attainment at closed-form multipliers (`ratioAuxObjective_optRatio_eq`), infimal equivalence for nonnegative numerators (`sInf_ratioAuxObjective_eq_sumOfRatiosObj`), global optimality equivalence (`isMinOn_sumOfRatiosObj_of_isMinOn_ratioAuxObjective`, `isMinOn_ratioAuxObjective_of_isMinOn_sumOfRatiosObj`, `isMinOn_fuelConsumption_of_isMinOn_fuelAuxObjective`, `isMinOn_fuelAuxObjective_of_isMinOn_fuelConsumption`), and convexity of the reformulated fuel objective in generator active power outputs (`convexOn_fuelAuxObjective_genActive`).
- **Section 2.3 (`ConvexRelaxation.lean`)**: Lifted second-order cone (SOCP) relaxation of AC power flow (Equations (22)–(28)), exact polar-to-lifted soundness (`acFeasible_implies_socpRelaxed`), rotated second-order cone equivalence (`isRotatedSocConeBound_iff_polarLiftVec_mem`), and multivariable Fréchet derivative proof of the first-order Taylor arctangent angle linearization (`hasFDerivAt_arctan_div`, `taylorAngleLinearized_iff_firstOrderTaylor`).
- **Section 3 (`AlgorithmAndCones.lean`)**: Iterative alternating subproblems (Equations (29)–(30)) and linear hyperbolic cutting-plane algorithm (Algorithm 1), derived Equation (30) closed-form multipliers (`algorithm1_multiplier_eq_optRatio`), monotone objective descent (`algorithm1_monotone_descent`), cut validity and separation (`algorithm1_cut_valid_and_separating`), fixed-point stationarity (`algorithm1_fixedPoint_stationarity`), active outer-approximation cutting-plane trajectories (`IsCuttingPlaneTrajectory`, `cuttingPlane_active_separation`, `cuttingPlane_multiplierObj_le_sumOfRatios`, `cuttingPlane_nonvacuity_witness`), and general/rotated quadratic cone embeddings (`mem_generalQuadraticCone_iff_secondOrderCone`, `mem_rotatedQuadraticCone_iff_rotatedSecondOrderCone`, `hyperbolicConstraint_mem_rotatedCone_iff`, `epigraphSq_mem_rotatedCone_iff`, `branchCone_mem_rotatedCone_iff`).
- **Section 4 & Formalization notes (`CaseStudiesAndErrata.lean`)**: Parameter instantiations for the notional 12-bus MVAC ship system generators and ESS units (Tables I–II), efficiency crossover between auxiliary and main gas turbine generators (`atg_higher_efficiency_at_atg_rated_power`), four-generator MVAC feasibility witness (`mvac_four_gen_dispatch_feasible`), and compiling counterexamples for source equation discrepancies (`## Formalization Notes`).

Empirical solver runtimes, iteration counts, and figure plots from Section 4 (Tables III–V) are numerical simulation benchmarks rather than mathematical theorems and are out of scope.
