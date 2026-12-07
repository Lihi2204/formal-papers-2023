# A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of David Boetius, Stefan Leue, and Tobias Sutter, *"A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks"* (`arXiv:2301.11342v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Four minor sign, index-range, or proof-step discrepancies in `arXiv:2301.11342v2` and one implicit subproblem-solvability assumption in Theorems 4.3–4.4 were identified during formalization and are documented below together with compiling Lean 4 counterexamples and amended statements in [`SpecificationsAndErrata.lean`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean).

---

### 1. Sign of $\varepsilon$ in the Second-Stage RMI Lower Satisfaction Function

- **Source location**: Appendix C.3 (*Integer Dataset RMI Error Bounds*), `main.tex:2789–2791` (`arXiv:2301.11342v2`).
- **Printed statement**: For the second-stage RMI lower-bound property
  $$\varphi_i = \bigl([\min(k_{i-1}+1, k_i),\, \max(k_{i+1}-1, k_i)],\; \{y \in \mathbb{R} \mid y \ge p_i - \varepsilon\}\bigr),$$
  the paper states the affine satisfaction function $f_{\mathrm{Sat}}(y) = y - p_i - \varepsilon$.
- **Discrepancy & counterexample**: By Definition 3.3 (`main.tex:716–720`), a satisfaction function must satisfy $y \in \mathcal{Y}_{\varphi_i} \iff f_{\mathrm{Sat}}(y) \ge 0$. However, $y - p_i - \varepsilon \ge 0 \iff y \ge p_i + \varepsilon$ rather than $y \ge p_i - \varepsilon$. For any $p_i \in \mathbb{R}$ and any $\varepsilon > 0$ (in particular $\varepsilon \in \{100, 150\}$ as used in Section 5.3), the output $y = p_i$ belongs to $\mathcal{Y}_{\varphi_i}$ since $p_i \ge p_i - \varepsilon$, yet the printed formula evaluates to $p_i - p_i - \varepsilon = -\varepsilon < 0$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum1_rmi_printed_fsat_counterexample`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) proves `¬ IsSatisfactionFunction (rmiSecondStageLowerProperty k_prev k_curr k_next p_i ε) (rmiSecondStageLowerFSatPrinted p_i ε)` for every `0 < ε`.
  - Amended statement: Replacing $-\varepsilon$ by $+\varepsilon$ yields $f_{\mathrm{Sat}}(y) = y - p_i + \varepsilon$ (`rmiSecondStageLowerFSat`), which is proved to be an exact linear satisfaction function in [`isSatisfactionFunction_rmiSecondStageLowerFSat`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) and [`isLinearProperty_rmiSecondStageLower`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean).

---

### 2. Non-Vertex Global Minimisers in the Proof of Theorem 4.3

- **Source location**: Appendix A.3 (*Proof of Theorem 4.3*), `main.tex:2089–2093` (`arXiv:2301.11342v2`).
- **Printed argument**: In proving Theorem 4.3, the proof states that because every verification subproblem $V_N$ is a linear program over the closed convex polytope $\mathcal{X}_\varphi$, *"its minimiser coincides with one of the vertices of the feasible set $\mathcal{X}_\varphi$. It follows that $\forall N \in \mathbb{N} : \vec{x}^{(N)} \in \mathrm{vert}(\mathcal{X}_\varphi)$."*
- **Discrepancy & counterexample**: Unlike Theorem 4.4 (`main.tex:1161–1163`), Theorem 4.3 does not assume that Algorithm 1 breaks ties among global minimisers of $V_N$ in favour of vertices of $\mathcal{X}_\varphi$. When the linear objective of $V_N$ is constant along a positive-dimensional face of $\mathcal{X}_\varphi$, non-vertex points on that face are also valid global minimisers of $V_N$. Concretely, on $\mathcal{X}_\varphi = [0, 1]^2 \subseteq \mathbb{R}^2$ with $\mathrm{net}_\theta(x) = (\theta + x_0 - 1)$, $f_{\mathrm{Sat}}(y) = y_0$, and $J(\theta) = \theta^2$, at $\theta^{(0)} = 0$ the objective $g(0, x) = x_0 - 1$ attains its global minimum $-1 < 0$ along the entire edge $\{0\} \times [0, 1]$; in particular, the edge midpoint $x^{(1)} = (0, 1/2)$ is a global minimiser of $V_1$ that is not an extreme point of $[0, 1]^2$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum2_lin_term_nonvertex_minimizer_counterexample`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) exhibits `xMid = ![0, 1 / 2]` satisfying `IsGlobalMinV (net 0) φ fSat xMid` and `xMid ∉ Set.extremePoints ℝ X`.
  - Repaired proof & theorem: Theorem 4.3 itself holds unconditionally *without* vertex tie-breaking. At any non-terminating step $k$, $x^{(k)}$ lies in the convex hull of its active minimising vertex face $F_k = \{v \in \mathrm{vert}(\mathcal{X}_\varphi) \mid g(\theta^{(k-1)}, v) = g(\theta^{(k-1)}, x^{(k)})\} \neq \emptyset$. Feasibility of $\theta^{(N-1)}$ for $CR_{N-1}$ implies $g(\theta^{(N-1)}, x^{(k)}) \ge 0$, so at least one $v \in F_k$ satisfies $g(\theta^{(N-1)}, v) \ge 0$, forcing $F_k \neq F_N$ for all $k < N$. Since $\mathrm{vert}(\mathcal{X}_\varphi)$ is finite, pigeonhole on nonempty subsets $F_k \subseteq \mathrm{vert}(\mathcal{X}_\varphi)$ yields termination in at most $2^{|\mathrm{vert}(\mathcal{X}_\varphi)|}$ steps without tie-breaking ([`lin_term_step_bound`](Papers/arxiv_2301_11342/LinearTermination.lean), [`lin_term_no_infinite_run`](Papers/arxiv_2301_11342/LinearTermination.lean)), and in at most $|\mathrm{vert}(\mathcal{X}_\varphi)| + 1$ steps when vertex tie-breaking is assumed ([`lin_term_vertex_tiebreak_step_bound`](Papers/arxiv_2301_11342/LinearTermination.lean)).

---

### 3. Local vs. Global Minimisers of $CR_N$ in Lemma A.1 and Example 1

- **Source location**: Algorithm 1 (`main.tex:906`), Example 1 (`main.tex:1042–1073`), and Appendix A.2 (`main.tex:1916–1917, 2068–2079`) (`arXiv:2301.11342v2`).
- **Printed argument**: Algorithm 1 specifies $\theta^{(N)} \leftarrow \text{local minimiser of } CR_N$ (`main.tex:906`), and Table 1 (`main.tex:946`) lists $\theta^{(N)}$ as a *(Local) minimiser of $CR_N$*. In Lemma A.1 (`main.tex:1916–1917, 1933`), the text asserts that *"due to $J$, any minimiser $\theta^{(N)}$ of $CR_N$ is positive"* and concludes unconditionally that *"Algorithm 1 does not terminate"*; for Example 1 (`main.tex:2068–2079`), it states that the proof is analogous to Lemma A.1 and that *"As $J$ also prefers non-negative $\theta$ in this example, Algorithm 1 diverges here as well."*
- **Discrepancy & counterexample**: For *global* minimisers of $CR_N$, every iterate indeed diverges ($\theta^{(N)} \ge \max_{1 \le i \le N} x^{(i)} + 1$ for $N \ge 1$ with $\theta^{(0)} \ge 0$ in Lemma A.1, and $\theta^{(0)} \ge 2$ with $\theta^{(N)} \ge \max_{1 \le i \le N} x^{(i)} + 3$ for $N \ge 1$ in Example 1) and no terminating execution exists. Under Algorithm 1's literal specification allowing *local* minimisers of $CR_N$, however:
  - In Lemma A.1, after $x^{(1)} = 0$, the feasible set of $CR_1$ is $(-\infty, -1] \cup [1, \infty)$ and $J(\theta) = \max(0, -\theta)$ attains a strict local minimum on $(-\infty, -1]$ at $\theta^{(1)} = -1 < 0$ (the unique global minimiser $\theta^\dagger = -1$ of $R$, Remark A.2, `main.tex:1950`), yielding a valid 2-step terminating run ($\overline{N} = 2$).
  - In Example 1, after $x^{(1)} = 0$, the feasible set of $CR_1$ is $(-\infty, 1] \cup [3, \infty)$ and $J(\theta) = \max(0, 2 - \max(0, \theta))$ attains a strict local minimum on $(-\infty, 1]$ at $\theta^{(1)} = 1$ (the unique global minimiser $\theta^\dagger = 1$ of $R$), likewise yielding a valid 2-step terminating run ($\overline{N} = 2$).
- **Counterexamples and formalization**:
  - Counterexamples: [`erratum3_lemmaA1_local_min_terminating_counterexample`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) (via [`lemmaA1_local_terminating_run`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean)) constructs a valid 2-step `IsCgrTerminatingRun lemmaA1RepairProblem θ x 2` with `θ 1 = -1 < 0`; [`example1_local_min_terminating_counterexample`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) (via [`example1_local_terminating_run`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean)) constructs a valid 2-step `IsCgrTerminatingRun example1RepairProblem θ x 2` with `θ 1 = 1`.
  - Amended statements: For global minimisers of $CR_N$, every execution diverges and no terminating run exists ([`lemmaA1_global_step_divergence`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean), [`lemmaA1_no_global_terminating_run`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean), [`example1_no_global_terminating_run`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean)); for local minimisers of $CR_N$, there exist non-terminating executions ([`lemmaA1_non_termination`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean), [`example1_non_termination_local`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean)), so Algorithm 1 is not guaranteed to terminate.

---

### 4. Index Range $i = 1$ in ACAS Xu $\phi_2$ Output Set and Satisfaction Function

- **Source location**: Appendix C.2 (*ACAS Xu $\phi_2$*), `main.tex:2725, 2737` (`arXiv:2301.11342v2`).
- **Printed statement**: To express that Clear-of-Conflict ($\vec{y}_1$) is not the maximal output score, Equations (33)–(34) print the output set $\{\vec{y} \in \mathbb{R}^5 \mid \bigvee_{i=1}^5 \vec{y}_1 \le \vec{y}_i\}$ and SpecRepair satisfaction function $f_{\mathrm{Sat}}(\vec{y}) = \max_{i=1}^m (\vec{y}_i - \vec{y}_1)$ (with $m = 5$).
- **Discrepancy & counterexample**: Including the index $i = 1$ makes the disjunct $\vec{y}_1 \le \vec{y}_1$ (and term $\vec{y}_1 - \vec{y}_1 = 0$) identically satisfied for every $\vec{y} \in \mathbb{R}^5$, so the printed output set collapses to all of $\mathbb{R}^5$ and the printed satisfaction function is everywhere non-negative. In particular, for $\vec{y} = (1, 0, 0, 0, 0)$, Clear-of-Conflict is strictly maximal ($\vec{y}_1 = 1 > 0 = \vec{y}_i$ for $i \in \{2, 3, 4, 5\}$), yet $\vec{y}$ vacuously satisfies the printed output formula and gives $f_{\mathrm{Sat}}(\vec{y}) = 0 \ge 0$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum4_acasXu_printed_vacuous_counterexample`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) proves `acasXuPhi2OutputSetPrinted = Set.univ`, `∀ y, 0 ≤ specRepairAcasXuPhi2FSatPrinted y`, `![1, 0, 0, 0, 0] ∉ acasXuPhi2OutputSet`, and `¬ IsSatisfactionFunction acasXuPhi2Property specRepairAcasXuPhi2FSatPrinted`.
  - Amended statement: Restricting the index to $i \in \{2, \ldots, 5\}$ (0-indexed `i ≠ 0` in `Fin 5`) yields `acasXuPhi2OutputSet` and `specRepairAcasXuPhi2FSat`, proved to satisfy `IsSatisfactionFunction` in [`isSatisfactionFunction_specRepairAcasXuPhi2FSat`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) and [`isSatisfactionFunction_specRepairAcasXuPhi2Bounded`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean).

---

### 5. Implicit Feasibility and Subproblem-Solvability Hypotheses in Theorems 4.3–4.4

- **Source location**: Algorithm 1 (`main.tex:906`), Theorem 4.3 (`main.tex:1092–1107`), and Theorem 4.4 (`main.tex:1148–1164`) (`arXiv:2301.11342v2`).
- **Printed statement**: Theorems 4.3 and 4.4 state that Algorithm 1 computes a minimiser of $R$ in finitely many steps when $\mathcal{X}_\varphi$ is a compact convex polytope with linear constraints (respectively a hyper-rectangle with continuous element-wise monotone constraints and vertex-preferring verifier).
- **Clarification & necessity witnesses**: Algorithm 1 implicitly presumes that the input set $\mathcal{X}_\varphi$ is non-empty, the repair problem $R$ is feasible ($\{\theta \mid \forall x \in \mathcal{X}_\varphi,\, f_{\mathrm{Sat}}(\mathrm{net}_\theta(x)) \ge 0\} \neq \emptyset$), and every feasible counterexample-removal subproblem $CR_k$ admits a local minimiser. Our non-infinite-run and bound/optimality theorems ([`lin_term_no_infinite_run`](Papers/arxiv_2301_11342/LinearTermination.lean), [`lin_term_terminating_run_bound_and_optimality`](Papers/arxiv_2301_11342/LinearTermination.lean), [`elem_monot_hyperrect_no_infinite_run_of_prefersVertex`](Papers/arxiv_2301_11342/ElementwiseMonotoneTermination.lean), [`elem_monot_hyperrect_terminating_run_of_prefersVertex`](Papers/arxiv_2301_11342/ElementwiseMonotoneTermination.lean)) hold without any existence assumption. The existential run-construction theorems [`lin_term_exists_terminating_run`](Papers/arxiv_2301_11342/LinearTermination.lean) and [`elem_monot_hyperrect_exists_terminating_run`](Papers/arxiv_2301_11342/ElementwiseMonotoneTermination.lean) explicitly assume domain non-emptiness (`hne` / `hlu`), feasibility of $R$ (`hfeas`), and `CR_k`-minimiser existence (`hmin_cr`).
- **Necessity witnesses**: [`lin_term_infeasible_no_terminating_run`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) and [`lin_term_no_cr_min_no_terminating_run`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) prove that dropping either `hfeas` or `hmin_cr` falsifies terminating-run existence even for constant linear, continuous, element-wise monotone problems on $[0, 1]$.

## Source & Attribution

- **Title**: *A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks*
- **Author(s)**: David Boetius, Stefan Leue, Tobias Sutter
- **Copyright**: Copyright © 2023 David Boetius, Stefan Leue, Tobias Sutter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11342 (`arXiv:2301.11342v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper studies **counterexample-guided repair (CGR)** (Algorithm 1) for neural networks and related machine learning models from the perspective of semi-infinite robust optimisation. This Lean 4 development formalizes all mathematical definitions, propositions, theorems, lemmas, worked examples, and formal specifications in **Sections 3, 4, 5.3, and Appendices A and C** of `arXiv:2301.11342v2` (while Sections 5.1–5.2 and Appendix D report empirical runtime and accuracy experiments rather than formal mathematical theorems):

1. **Robust & Scenario Optimisation Framework (Section 3)**:
   - Semi-infinite robust optimisation problems $P$ and finite-constraint scenario relaxations $SP$.
   - Fully-connected neural networks (FCNNs) built on `TauCeti.Neuromanifold.MLPSpec`, formal properties $\varphi = (\mathcal{X}_\varphi, \mathcal{Y}_\varphi)$, specifications $\Phi$, counterexamples, and satisfaction functions $f_{\mathrm{Sat}}$.
   - The verification optimisation problem $V$ ($f_{\mathrm{Sat}}^* = \inf_{x \in \mathcal{X}_\varphi} f_{\mathrm{Sat}}(\mathrm{net}_\theta(x))$), its equivalence with property satisfaction $\mathrm{net}_\theta \vDash \varphi \iff f_{\mathrm{Sat}}^* \ge 0$, and the taxonomy of counterexample searchers (sound/complete searchers, verifiers, falsifiers, optimal verifiers, and early-exit verifiers).
   - The neural network repair problem $R$ (and its reformulation $R'$), counterexample-removal scenario subproblems $CR_N$, verification subproblems $V_N$, and Algorithm 1 execution predicates (for both local and global minimisers of $CR_N$, as well as early-exit verifiers).

2. **Optimality on Termination & Non-Termination Counterexamples (Sections 4.1–4.2, 4.6, Appendices A.1–A.2, A.5)**:
   - **Proposition 4.1**: Whenever Algorithm 1 terminates after $\overline{N}$ steps, $\theta^{(\overline{N}-1)}$ satisfies the property and is a local (respectively global) minimiser of $R$ whenever each $CR_N$ step computes a local (respectively global) minimiser.
   - **Lemma A.1 & Proposition 4.2**: Non-termination and parameter/counterexample divergence on unbounded input domains $\mathcal{X}_\varphi = \mathbb{R}$, together with the unique global repair minimiser $\theta^\dagger = -1$ for Lemma A.1 in Remark A.2 and the terminating execution branch ($\theta_1 = 0$) in Remark A.3.
   - **Example 1**: Non-termination under global $CR_N$ minimisers (and existential non-termination under local $CR_N$ minimisers, alongside a 2-step local-minimiser terminating run at $\theta^{(1)} = 1$) when repairing a single parameter of a two-hidden-layer ReLU FCNN (`TauCeti.Neuromanifold.MLPSpec ℝ 3` with widths `[1, 2, 2, 2]`).
   - **Proposition 4.5**: Non-termination of Algorithm 1 on a 1D linear regression problem over $[0, 1]$ when using an early-exit verifier generating $x^{(N)} = \frac{1}{2} - \frac{1}{N+2}$, where $\theta^{(N)} \to \frac{1}{2} \neq \theta^\dagger = 1$.

3. **Termination Guarantees & Quadratic Programming Reduction (Sections 4.3–4.4, 5.3, Appendices A.3–A.4)**:
   - **Theorem 4.3**: Finite termination of Algorithm 1 when $g(\theta, \vec{x}) = f_{\mathrm{Sat}}(\mathrm{net}_\theta(\vec{x}))$ is affine in $\vec{x}$ and $\mathcal{X}_\varphi$ is a compact convex polytope—proved both *without* vertex tie-breaking (in at most $2^{|\mathrm{vert}(\mathcal{X}_\varphi)|}$ repair steps via active minimising vertex faces) and *with* vertex tie-breaking (in at most $|\mathrm{vert}(\mathcal{X}_\varphi)| + 1$ repair steps, with at most $|\mathrm{vert}(\mathcal{X}_\varphi)|$ non-terminating steps)—and specialized to linear regression models, linear SVMs, and deep linear networks (`TauCeti.Neuromanifold.MLPSpec.linear`).
   - **Section 5.3**: Exact reduction of verification and repair for affine models on compact convex polytopes (and 1D closed intervals) to finitely many extreme-point constraints, yielding a convex quadratic program under mean squared error (MSE).
   - **Definition A.4, Lemma A.6 & Theorem 4.4**: Element-wise monotone continuous constraints on hyper-rectangles $\mathcal{X}_\varphi = \prod_{i=1}^n [l_i, u_i]$ always attain their global minimum at a vertex of $\mathcal{X}_\varphi$, guaranteeing termination in at most $2^n + 1$ repair steps (at most $2^n$ non-terminating steps) under vertex preference (including terminating-run existence) and specializing to single ReLU neurons, single sigmoid neurons, and linear classifiers.

4. **Formal Benchmark Specifications & Source Discrepancies (Appendix C)**:
   - Formal definitions and satisfaction-function equivalences for $L_\infty$ adversarial robustness, repaired ACAS Xu safety property $\phi_2$, and Recursive Model Index (RMI) first- and second-stage specifications (including the linear split specification).
   - Concrete intended-domain instantiations (linear regression, 2-layer deep linear network, and single ReLU neuron) and compiling Lean counterexamples for the source discrepancies and necessity witnesses documented in [Formalization Notes](#formalization-notes).

## Module Structure

All declarations live in `namespace Papers.arxiv_2301_11342` across the five concrete leaf modules in [`Papers/arxiv_2301_11342/`](Papers/arxiv_2301_11342/):

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`ProblemFormulation.lean`](Papers/arxiv_2301_11342/ProblemFormulation.lean) | Section 3 (Eqs. (1)–(8), Defs. 3.1–3.4, Prop. 3.5, Defs. 3.6–3.9, Alg. 1) | `RobustProblem`, `fcnnRealize`, `Property`, `Specification`, `ModelsProperty`, `IsSatisfactionFunction`, `IsGlobalMinV`, `modelsProperty_iff_isGlobalMinV_nonneg`, `CounterexampleSearcher`, `exists_isOptimalVerifier`, `RepairProblem`, `IsCgrTerminatingRun`, `IsCgrInfiniteRun`, `IsEarlyExitCgrGlobalInfiniteRun` |
| [`OptimalityAndNonTermination.lean`](Papers/arxiv_2301_11342/OptimalityAndNonTermination.lean) | Sections 4.1–4.2, 4.6; Appendices A.1–A.2, A.5 | `cgr_local_optimal_on_termination`, `cgr_global_optimal_on_termination`, `lemmaA1_global_non_termination`, `lemmaA1_unique_local_min`, `lemmaA1_local_terminating_run_exists`, `prop32_non_termination`, `prop32_converging_non_terminating_run`, `example1MLPSpec`, `example1_non_termination`, `example1_no_global_terminating_run`, `example1_local_terminating_run_exists`, `prop35_early_exit_global_non_termination`, `prop35_cr_unique_local_min` |
| [`LinearTermination.lean`](Papers/arxiv_2301_11342/LinearTermination.lean) | Sections 4.3, 5.3; Appendix A.3 | `finite_extremePoints_of_isConvexPolyhedron`, `lin_term_step_bound`, `lin_term_no_infinite_run`, `lin_term_exists_terminating_run`, `linearRegression_no_infinite_run`, `deepLinearNet_no_infinite_run`, `linear_repair_feasibleSet_eq_finite_vertices` |
| [`ElementwiseMonotoneTermination.lean`](Papers/arxiv_2301_11342/ElementwiseMonotoneTermination.lean) | Section 4.4; Appendix A.4 | `IsElementwiseMonotoneOn`, `singleReluNeuronSpec`, `singleSigmoidNeuronSpec`, `hyperRectangle`, `elem_monot_exists_vertex_global_min`, `elem_monot_hyperrect_no_infinite_run`, `elem_monot_hyperrect_exists_terminating_run`, `singleReluRepairProblem_terminating_run`, `directSingleReluRepairProblem_terminating_run` |
| [`SpecificationsAndErrata.lean`](Papers/arxiv_2301_11342/SpecificationsAndErrata.lean) | Appendix C & `## Formalization Notes` | `linfRobustnessProperty`, `specRepairLinfFSat`, `acasXuPhi2Property`, `rmiFirstStageProperty`, `rmiSecondStageLowerFSat`, `rmiSecondStageSplitSpec`, `nonVacuity_linearRegression_witness`, `nonVacuity_deepLinearNet_witness`, `nonVacuity_singleReluNeuron_witness`, `erratum1_rmi_printed_fsat_counterexample`, `erratum2_lin_term_nonvertex_minimizer_counterexample`, `erratum3_lemmaA1_local_min_terminating_counterexample`, `example1_local_min_terminating_counterexample`, `erratum4_acasXu_printed_vacuous_counterexample`, `lin_term_infeasible_no_terminating_run`, `lin_term_no_cr_min_no_terminating_run` |
