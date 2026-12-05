# System-level Safety Guard: Safe Tracking Control through Uncertain Neural Network Dynamics Models

Lean 4 formalization of *System-level Safety Guard: Safe Tracking Control through Uncertain Neural Network Dynamics Models* (`arXiv:2312.06810v1`).

## Formalization Notes

### 1. Closed vs. Open Unsafe Hypercube Boundary Contact in Propositions 3 and 4

- **Compiled locations (`arXiv:2312.06810v1`)**:
  - Section 3 (`tex/method.tex`, Eq. (8c)): defines the unsafe region as a union of closed hypercubes $\mathcal{X}_u = \bigcup_i \mathcal{X}_u^{(i)}$ with $\mathcal{X}_u^{(i)} = [\underline{x}_u^{(i)}, \overline{x}_u^{(i)}]$.
  - Section 3.3 (`tex/method.tex`, Proposition 3 and Eq. (15)): imposes non-strict separating inequalities $\overline{x}_{k+1, j} \le \underline{x}_{u, j}$ (when $\delta^u_{1, j} = 1$) and $\underline{x}_{k+1, j} \ge \overline{x}_{u, j}$ (when $\delta^u_{2, j} = 1$), and concludes $[\underline{x}_{k+1}, \overline{x}_{k+1}] \subset \mathcal{X}_s = \mathcal{X} \setminus \mathcal{X}_u$.
  - Section 3.4 (`tex/method.tex`, Proposition 4) and Appendix A.3 (`tex/proof.tex`): infers $[\underline{x}_{k+1}, \overline{x}_{k+1}] \cap \mathcal{X}_u = \varnothing$ and $x_{k+1} \in \mathcal{X}_s$ from $\overline{x}_{k+1, j} \le \underline{x}_{u, j}$.
- **Note**: Because both $[\underline{x}_{k+1}, \overline{x}_{k+1}]$ and $\mathcal{X}_u^{(i)} = [\underline{x}_u^{(i)}, \overline{x}_u^{(i)}]$ are closed hypercubes while Eq. (15) uses non-strict inequalities ($\le$ and $\ge$), a feasible MILP solution can touch the boundary of an unsafe hypercube ($\overline{x}_{k+1, j} = \underline{x}_{u, j}$ or $\underline{x}_{k+1, j} = \overline{x}_{u, j}$). In that boundary case, $[\underline{x}_{k+1}, \overline{x}_{k+1}] \cap \mathcal{X}_u \neq \varnothing$, so $[\underline{x}_{k+1}, \overline{x}_{k+1}] \subset \mathcal{X}_s$ (and $x_{k+1} \in \mathcal{X}_s$ when $x_{k+1}$ attains the boundary point) does not hold without strict separation or a positive safety margin.
- **Counterexample and formalization**:
  - **Counterexamples**: [`Papers/arxiv_2312_06810/ErrataCounterexamples.lean`](Papers/arxiv_2312_06810/ErrataCounterexamples.lean) (`prop3_boundary_contact_counterexample` and `prop4_boundary_contact_counterexample`) constructs a 1D system satisfying all standing and local assumptions of `arXiv:2312.06810v1` ($\mathcal{X} = [0, 10]$, $\mathcal{U} = [-2, 2]$, $\mathcal{X}_u = [4, 6]$, zero disturbances, $x_k = y_k = 2 \in \mathcal{X}_s$, $\tilde{f}(x, u) = x + u$) where all MILP constraints hold with $\delta^u_1 = 1$, yet $[\underline{x}_{k+1}, \overline{x}_{k+1}] \cap \mathcal{X}_u = \{4\} \neq \varnothing$ (for $\tilde{u}_k = 1$) and $x_{k+1} = 4 \in \mathcal{X}_u$ (for $\tilde{u}_k = 2$).
  - **Repairs**: In [`Papers/arxiv_2312_06810/OutputAndSafety.lean`](Papers/arxiv_2312_06810/OutputAndSafety.lean), `prop_constraint_output` and `prop_safety` formalize the exact conclusion valid under the paper's unmodified non-strict MILP inequalities—namely avoidance of the open interior $(\underline{x}_u^{(i)}, \overline{x}_u^{(i)})$ of every unsafe hypercube—while `prop_constraint_output_strict` and `prop_safety_strict` prove full closed-box safety $x_{k+1} \in [\underline{x}_{k+1}, \overline{x}_{k+1}] \subseteq \mathcal{X}_s$ under strict separation on the active coordinate (`StrictOutputMultiSafetyConstraints`, equivalent to inflating each closed unsafe box by a positive safety margin $\eta > 0$).

## Source & Attribution

- **Title**: *System-level Safety Guard: Safe Tracking Control through Uncertain Neural Network Dynamics Models*
- **Author(s)**: Xiao Li, Yutong Li, Anouck Girard, Ilya Kolmanovsky
- **Copyright**: Copyright © 2023 Xiao Li, Yutong Li, Anouck Girard, Ilya Kolmanovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.06810 (`arXiv:2312.06810v1`); arXiv cs.RO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper formulates one-step robust trajectory tracking for a discrete-time nonlinear dynamical system $x_{k+1} = f(x_k, u_k)$ approximated by a pre-trained $\ell$-layer feedforward ReLU neural network $\tilde{f}(x_k, u_k)$ subject to three bounded hypercube uncertainties:

1. Intrinsic neural-network prediction error $w^x_k \in \mathcal{W}_x = \{w \mid |w| \le \epsilon^x\}$ (Eqs. (2), (6a));
2. Extrinsic state measurement noise $w^y_k \in \mathcal{W}_y = \{w \mid |w| \le \epsilon^y\}$ (Eqs. (3), (6b));
3. Extrinsic actuator disturbance $w^u_k \in \mathcal{W}_u = \{w \mid |w| \le \epsilon^u\}$ (Eqs. (4), (6c)).

Using binary variables to encode input box clipping, neuron-wise ReLU activation regimes, and coordinatewise obstacle avoidance, the constrained $\ell_1$-tracking control problem is transcribed into a Mixed-Integer Linear Program (MILP) (Eq. (17)). All definitions and propositions in Sections 2–3 and Appendix A of `arXiv:2312.06810v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a concrete two-layer ReLU instantiation in $\mathbb{R}^2$ from Section 4 (`tex/resultRobot.tex`). Empirical simulation rollouts and numerical solver timings in Sections 4–5 are outside the scope of formal proof.

## Module Map

- [`Papers/arxiv_2312_06810.lean`](Papers/arxiv_2312_06810/): root module exporting all declarations in `Papers.arxiv_2312_06810`.
- [`Papers/arxiv_2312_06810/Defs.lean`](Papers/arxiv_2312_06810/Defs.lean): coordinate hypercubes (`box`, `openBox`, `errorBox`), Minkowski sums, state/control uncertainty sets, ReLU neural-network prediction and reachable sets (`nnPredict`, `nnReachableSet`, `totalReachableSet`), and MILP constraint structures (`InputFeasibilityConstraints`, `NNLayerStepConstraints`, `NNChainConstraints`, `OutputBoxSafetyConstraints`, `OutputMultiSafetyConstraints`, `StrictOutputMultiSafetyConstraints`, `ObjectiveEpigraphConstraints`, `TrackingMILPConstraints`).
- [`Papers/arxiv_2312_06810/InputConstraints.lean`](Papers/arxiv_2312_06810/InputConstraints.lean): big-M equivalence and input hypercube containment (`prop_constraint_input_set`, `prop_constraint_input`, corresponding to Proposition 1).
- [`Papers/arxiv_2312_06810/NNConstraints.lean`](Papers/arxiv_2312_06810/NNConstraints.lean): sign-switching interval propagation through affine layers and three-regime binary ReLU constraints across arbitrary `NeuralNetwork.ANNChain` depths (`prop_constraint_nn_point`, `prop_constraint_nn`, corresponding to Proposition 2).
- [`Papers/arxiv_2312_06810/OutputAndSafety.lean`](Papers/arxiv_2312_06810/OutputAndSafety.lean): reachable-set inflation and obstacle disjointness (`prop_constraint_output`, `prop_constraint_output_strict`, corresponding to Proposition 3), worst-case $\ell_1$ objective epigraph equivalence (`l1_box_max_bound`, `objectiveEpigraph_exists_tight`), end-to-end system-level safety (`prop_safety`, `prop_safety_strict`, corresponding to Proposition 4), and the 2D two-layer ReLU non-vacuity witness (`robotTwoLayerSafety_witness`).
- [`Papers/arxiv_2312_06810/ErrataCounterexamples.lean`](Papers/arxiv_2312_06810/ErrataCounterexamples.lean): boundary-contact counterexamples for Propositions 3 and 4 when closed unsafe hypercubes touch the output reachable hypercube (see `## Formalization Notes`).
