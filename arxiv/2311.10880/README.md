# Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems (`arXiv:2311.10880v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Josh A. Taylor and Alejandro D. Domínguez-García, *Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems* (`arXiv:2311.10880v1`). All declarations live inside `namespace Papers.arxiv_2311_10880` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.

## Formalization Notes

The notes below record three typographical discrepancies identified while formalizing Josh A. Taylor and Alejandro D. Domínguez-García, *Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems* (`arXiv:2311.10880v1`, `AuxiliarySignalsECC.tex`), together with the amended formulations and Lean 4 counterexamples proving why each repair is required.

---

### 1. Nonnegativity Bound $\delta_k \geq 0$ in Problem $\mathcal{P}_2$

- **Source location**: Section 3, equation , constraint  (lines 138–146 of `AuxiliarySignalsECC.tex`).
- **Note**: Constraint  specifies $\alpha_k \geq 0, \epsilon_k \geq 0$ for $k = 0, 1$, omitting $\delta_k \geq 0$. In the Lagrangian dual of $\mathcal{P}_0(\theta)$, the dual variables $\delta_k$ arise as epigraph variables bounding $\frac{1}{4\alpha_k}\|H_k^\top \beta_k\|^2 \leq \delta_k$ when $\alpha_k > 0$ and $0 \leq \delta_k$ when $\alpha_k = 0$. Without $\delta_k \geq 0$, setting $\alpha_0 = 0$, $\alpha_1 = 1$, $\beta = 0$, $\epsilon = 0$, $\delta_0 = -1$, and $\delta_1 = 0$ satisfies every printed constraint of  at $\theta = 0$ on **every** static system (`exists_isP2FeasiblePrinted_zero`), making $\theta = 0$ globally optimal whenever $Q \succeq 0$ (`exists_isP2OptimalPrinted_zero`), even when $\theta = 0$ cannot distinguish the two modes ($\sigma(0) = 0 < 1$) and $\mathcal{P}_0(\theta)$ satisfies strict Slater strong duality everywhere.
- **Formalization repair & counterexample**:
  - Restoring `0 ≤ δ k` in `IsP0DualFeasible` and `IsP2Feasible` (`Papers/arxiv_2311_10880/Formulation.lean`) yields unconditional `EReal` strong duality for $\mathcal{P}_0(\theta)$ (`p0DualOptVal_eq_p0OptVal` in `Papers/arxiv_2311_10880/Duality.lean`) and restores Lemma 1 (`isP1Feasible_iff_exists_isP2Feasible`, `isP1Optimal_iff_exists_isP2Optimal`).
  - `printed_lemma1_counterexample` (`Papers/arxiv_2311_10880/Duality.lean`) constructs a one-dimensional instance ($D = N = M_k = P_k = \mathrm{Fin}\ 1$, $R_k = \emptyset$, $\Theta_0 = I$, $\Theta_1 = 0$, $X_k = 0$, $H_k = I$, $Q = I$) where $\mathcal{P}_0(\theta)$ satisfies strict Slater strong duality for all $\theta$, $\sigma(0) = 0 < 1$ so $\theta = 0$ is $\mathcal{P}_1$-infeasible (the true $\mathcal{P}_1$ optimum is $\theta = [1]$ with cost $1$), yet $\theta = 0$ is globally optimal for printed $\mathcal{P}_2$ with cost $0 < 1$.

---

### 2. Concave Quadratic Term in CCP Step 1 (, line 207)

- **Source location**: Section 4, Step 1 of the convex–concave procedure (lines 204–209 of `AuxiliarySignalsECC.tex`).
- **Note**: After decomposing each bilinear term $\beta_k^\top \Theta_k \theta$ into its concave part $\frac{1}{4}[\beta_k; \theta]^\top (\Psi_k - \psi_k I)[\beta_k; \theta]$ and convex part $\frac{1}{4}[\beta_k; \theta]^\top (\Psi_k + \psi_k I)[\beta_k; \theta]$ and linearizing the convex part by $J_k^z(\beta_k, \theta)$, Step 1 writes
  $$1 - \xi \leq \sum_{k=0}^1 J_k^z(\beta_k, \theta) - \epsilon_k^\top b_k - \delta_k,$$
  omitting the concave quadratic term $\frac{1}{4}[\beta_k; \theta]^\top (\Psi_k - \psi_k I)[\beta_k; \theta]$. Without this negative-semidefinite term, the right-hand side no longer minorizes the dual objective $\sum_{k=0}^1 (\beta_k^\top \Theta_k \theta - \epsilon_k^\top b_k - \delta_k)$, so zero-slack Step 1 solutions ($\xi = 0$) need not be feasible for $\mathcal{P}_2$ or $\mathcal{P}_1$ even when $\delta_k \geq 0$ is enforced.
- **Formalization repair & counterexample**:
  - Including `ccpConcavePart (prob.Θ k) (β k) θ` alongside `ccpLinearization` in `ccpSurrogateObj` and `IsCcpStepFeasible` (`Papers/arxiv_2311_10880/CcpAlgorithm.lean`) restores global minorization (`ccpSurrogateObj_le_p0DualObj`), zero-slack $\mathcal{P}_2$ soundness (`isP2Feasible_of_isCcpStepFeasible_zero`), and monotone feasible descent (`ccp_feasible_descent`).
  - `printed_ccp_step_counterexample` (`Papers/arxiv_2311_10880/CcpAlgorithm.lean`) constructs an instance ($\Theta_0 = [2]$, $\Theta_1 = 0$, $X_k = 0$, $H_k = I$, $Q = I$, $\gamma = 1$, basepoint $\beta_0^0 = [2], \beta_1^0 = 0, \theta^0 = 0$) with $\delta_k \geq 0$ enforced where $\theta = 0$ is $\mathcal{P}_1$-infeasible (minimum $\mathcal{P}_1$ cost is $1/4$ at $\theta = [1/2]$), yet $(\theta = 0, \xi = 0)$ is zero-slack globally optimal for printed Step 1 with cost $0 < 1/4$.

---

### 3. Second Row of the Real Impedance Matrix $M_-$ (, line 355)

- **Source location**: Appendix, equation on line 355 of `AuxiliarySignalsECC.tex`.
- **Note**: For a complex impedance $\bar{z}_- = r_- + j x_-$ and current phasor $\bar{\theta} = \mu + j \nu$, line 355 writes
  $$M_- = \begin{bmatrix} r_- & -x_- \\ r_- & x_- \end{bmatrix},$$
  transposing $x_-$ and $r_-$ in the second row. Since $\bar{z}_- \bar{\theta} = (r_- \mu - x_- \nu) + j (x_- \mu + r_- \nu)$, the real matrix representation of multiplication by $\bar{z}_-$ has second row $[x_-, r_-]$. Whenever $r_- \neq x_-$ and $\bar{\theta} \neq 0$, the printed matrix disagrees with complex multiplication in its imaginary entry by $(r_- - x_-)(\mu - \nu)$.
- **Formalization repair & counterexample**:
  - `complexToRealMatrix` (`Papers/arxiv_2311_10880/DistanceProtection.lean`) defines $\begin{bmatrix} \mathrm{Re}(\bar{z}) & -\mathrm{Im}(\bar{z}) \\ \mathrm{Im}(\bar{z}) & \mathrm{Re}(\bar{z}) \end{bmatrix}$, establishing `complexToRealMatrix_mulVec` and exact equivalence between the complex phasor model (–) and the real `AuxSignalProblem` parameterization (`isModeFeasible_sislProblem_iff`, `isJointlyModeFeasible_sislProblem_iff`).
  - `printed_appendix_matrix_counterexample` (`Papers/arxiv_2311_10880/DistanceProtection.lean`) proves the general discrepancy formula $(M_-^{\mathrm{printed}} [\mu, \nu]^\top)_2 - \mathrm{Im}(\bar{z}_- \bar{\theta}) = (r_- - x_-)(\mu - \nu)$ and evaluates it on the paper's benchmark impedance $\bar{z}_- = 30 + j 35$ and $\bar{\theta} = 1$, where printed $M_-$ yields $[30, 30]^\top$ instead of $[30, 35]^\top$.

## Source & Attribution

- **Title**: *Auxiliary Signal-Based Distance Protection in Inverter-Dominated Power Systems*
- **Author(s)**: Josh A. Taylor, Alejandro D. Domínguez-García
- **Copyright**: Copyright © 2023 Josh A. Taylor, Alejandro D. Domínguez-García (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10880 (`arXiv:2311.10880v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the complete mathematical content of `AuxiliarySignalsECC.tex` (`arXiv:2311.10880v1`):

1. **Static Two-Mode Auxiliary Signal Formulation (`Papers.arxiv_2311_10880.Formulation`)**:
   - Models the normal (`k = 0`) and faulty (`k = 1`) static linear constraints $\Theta_k \theta + X_k x = H_k \lambda_k$, $A_k x \leq b_k$, $\|\lambda_k\| < 1$ (`AuxSignalProblem`, `IsModeFeasible`, `IsJointlyModeFeasible`).
   - Formalizes the minimum-noise distinguishability program $\mathcal{P}_0(\theta)$ (`IsP0Feasible`, `p0OptVal` in `EReal`, `IsP0Optimal`), attainment of the infimum whenever $\mathcal{P}_0(\theta)$ is feasible (`exists_isP0Optimal_of_feasible`), binding of the quadratic uncertainty constraint at optimality (`binding_of_isP0Optimal`), and the exact distinguishability characterization $1 \leq \sigma(\theta) \iff \neg \mathrm{IsJointlyModeFeasible}(\theta)$ (`one_le_p0OptVal_iff`).
   - Formalizes the minimum-cost auxiliary signal problem $\mathcal{P}_1$, the dual bilinear program $\mathcal{P}_2$, and rotated/Lorentz second-order cone representations (`isP0DualFeasible_hyperbolic_iff_rotatedSecondOrderCone`, `isP0DualFeasible_hyperbolic_iff_secondOrderCone`).

2. **Strong Duality and Bilinear Reformulation Lemma 1 (`Papers.arxiv_2311_10880.Duality`)**:
   - Proves pointwise and `EReal` weak duality (`p0DualObj_le_of_isP0Feasible`, `p0DualOptVal_le_p0OptVal`) and unconditional `EReal` strong duality for $\mathcal{P}_0(\theta)$ (`p0DualOptVal_eq_p0OptVal`, `isP0StrongDuality_always`) via geometric Hahn–Banach separation and affine Farkas duality.
   - Proves both the conditional form (`isP1Feasible_iff_exists_isP2Feasible_of_strongDuality`) and unconditional feasibility and global optimality equivalences between $\mathcal{P}_1$ and repaired $\mathcal{P}_2$ (`isP1Feasible_iff_exists_isP2Feasible`, `isP1Optimal_iff_exists_isP2Optimal`).

3. **Convex–Concave Quadratic Splitting and Minorization (`Papers.arxiv_2311_10880.ConvexConcave`)**:
   - Defines the symmetric block matrix $\Psi_k = \begin{bmatrix} 0 & \Theta_k \\ \Theta_k^\top & 0 \end{bmatrix}$ (`ccpMatrix`) and its largest eigenvalue $\psi_k$ (`ccpMaxEigenvalue`, `isGreatest_spectrum_ccpMaxEigenvalue`, `ccpMaxEigenvalue_nonneg`).
   - Proves positive semidefiniteness of $\psi_k I - \Psi_k$ and $\Psi_k + \psi_k I$ (`posSemidef_sub_ccpMatrix`, `posSemidef_ccpMatrix_add`), global concavity/convexity of the split quadratic terms (`concaveOn_ccpConcavePart`, `convexOn_ccpConvexPart`), and global affine minorization by $J_k^z(\beta_k, \theta)$ (`ccpLinearization_le_ccpConvexPart`).

4. **Convex–Concave Procedure Iteration and Feasible Descent (`Papers.arxiv_2311_10880.CcpAlgorithm`)**:
   - Formalizes the repaired CCP Step 1 second-order cone subproblem (`ccpSurrogateObj`, `IsCcpStepFeasible`, `IsCcpStepOptimal`) and penalty update schedule $\gamma^{z+1} = \min\{\zeta \gamma^z, \gamma_{\max}\}$ (`ccpPenalty`, `ccpPenalty_pos`, `ccpPenalty_le_max`, `ccpPenalty_monotone`).
   - Proves slack feasibility from arbitrary initial iterates (`isCcpStepFeasible_always_inhabited`), zero-slack $\mathcal{P}_2$-feasibility soundness (`isP2Feasible_of_isCcpStepFeasible_zero`), and monotone feasible descent (`ccp_feasible_descent`).

5. **Distance Protection in Single-IBR Single-Load Systems (`Papers.arxiv_2311_10880.DistanceProtection`)**:
   - Proves exact equivalence between the complex phasor formulation (–) and the real-valued `AuxSignalProblem` parameterization via `complexToRealMatrix` (`isModeFeasible_sislProblem_iff`, `isJointlyModeFeasible_sislProblem_iff`).
   - Derives closed-form formulas for $\sigma(\bar{\theta}) = \frac{1}{4}|\bar{z}_{\mathrm{f}} - \bar{z}_-|^2 |\bar{\theta}|^2$ (`p0OptVal_sislProblem`), distinguishability ($4 \leq |\bar{z}_{\mathrm{f}} - \bar{z}_-|^2 |\bar{\theta}|^2$, `isP1Feasible_sislProblem_iff`), and minimum-norm auxiliary signals (`isP1Optimal_sislProblem_iff`), and proves the Section 5.2 benchmark comparisons between $x_{\mathrm{f}} = 25$ and $x_{\mathrm{f}} = 35$ (`sislBenchmark_feasible_subset`, `sislBenchmark_cost_lt`). (Software solver execution times and Matplotlib plot rendering in Section 5.2 are outside the scope of mathematical formalization.)
