# A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point Dynamics

Lean 4 formalization of `arXiv:2307.07318` (`Saddle_point_TAC_7r.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX body of Yi Huang, Ziyang Meng, Jian Sun, and Wei Ren, *A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point Dynamics*, `arXiv:2307.07318` (`Saddle_point_TAC_7r.tex`, submitted 2023-07-14).

### 1. Finite-$T$ Ergodic Objective Bound in Theorems 1–2 and Corollaries 1–2 (`arXiv:2307.07318`, lines 432, 442, 475, 536, 748, 788)

- **Source location**: Section III.C, Theorem 1 (Eq. (12), line 432) and Theorem 2 (Eq. (13), line 442); Appendix A, Proof of Theorem 1 (line 748) and Proof of Theorem 2 (line 788); inherited by Section IV, Corollary 1 (line 475) and Corollary 2 (line 536).
- **Note**: Theorems 1 and 2 state that for every $T \ge 1$,
  $$\lvert f(\hat{x}_T, \hat{y}_T) - f(x^*, y^*) \rvert \le \frac{1}{2\alpha T}\lVert z_0 - z^* \rVert^2.$$
  On line 748, the proof infers $f(\hat{x}_T, \hat{y}_T) \le f(\hat{x}_T, y^*)$ and $f(\hat{x}_T, \hat{y}_T) \ge f(x^*, \hat{y}_T)$ for an arbitrary feasible pair $(\hat{x}_T, \hat{y}_T) \in \mathcal{X} \times \mathcal{Y}$. Those inequalities hold only at a saddle point $(x^*, y^*)$, not at general ergodic averages $(\hat{x}_T, \hat{y}_T)$: while both one-sided gaps $0 \le f(\hat{x}_T, y^*) - f(x^*, y^*) \le \frac{1}{2\alpha T}\lVert z_0 - z^* \rVert^2$ and $0 \le f(x^*, y^*) - f(x^*, \hat{y}_T) \le \frac{1}{2\alpha T}\lVert z_0 - z^* \rVert^2$ hold for every $T \ge 1$, the joint evaluation $f(\hat{x}_T, \hat{y}_T)$ can deviate from $f(x^*, y^*)$ by more than $\frac{1}{2\alpha T}\lVert z_0 - z^* \rVert^2$ at finite $T$ (and converges to $f(x^*, y^*)$ asymptotically as $T \to \infty$).
- **Counterexample (`Papers/arxiv_2307_07318/Examples.lean`)**: On $\mathcal{X} = \mathcal{Y} = [-10, 10] \subset \mathbb{R}$ with $f(x, y) = x y$, saddle point $(x^*, y^*) = (0, 0)$, and initial condition $(x_0, y_0) = (-5, 0)$ (so $\lVert z_0 - z^* \rVert^2 = 25$ and $l_{xx} = l_{yy} = 0$, $l_{xy} = l_{yx} = 1$, $\kappa_m = 2$):
  - `erratum1_bilinear_box_assumptions` verifies every standing and local hypothesis of Theorems 1 and 2;
  - `erratum1_eg_ergodic_abs_counterexample` proves that for EG (Eq. (11)) at $\alpha = \frac{3}{8} < \frac{1}{2} = \frac{1}{\kappa_m}$ and $T = 3$, $\lvert f(\hat{x}_3, \hat{y}_3) - f(0, 0) \rvert = \frac{1501560825}{134217728} > \frac{100}{9} = \frac{25}{2 \cdot (3/8) \cdot 3}$;
  - `erratum1_ogda_ergodic_abs_counterexample` proves that for OGDA (Eq. (8)) at $\alpha = \frac{17}{80} < \frac{1}{4} = \frac{1}{2\kappa_m}$ and $T = 6$, $\lvert f(\hat{x}_6, \hat{y}_6) - f(0, 0) \rvert > \frac{25}{2 \cdot (17/80) \cdot 6}$.
- **Amended statements**: `ogda_saddle_convergence` and `eg_saddle_convergence` in `Papers/arxiv_2307_07318/SaddleConvergence.lean` (and their distributed counterparts `dist_consensus_ogda_convergence`, `dist_consensus_eg_convergence`, `dist_resource_ogda_convergence`, `dist_resource_eg_convergence`) establish for every $T \ge 1$ the exact $O(1/T)$ bounds on the primal-dual gap $f(\hat{x}_T, y^*) - f(x^*, \hat{y}_T)$ and both one-sided gaps $f(\hat{x}_T, y^*) - f(x^*, y^*)$ and $f(x^*, y^*) - f(x^*, \hat{y}_T)$, together with $\lim_{T \to \infty} f(\hat{x}_T, \hat{y}_T) = f(x^*, y^*)$.

### 2. Slater Constraint Qualification for Saddle-Point Existence of $L_1$ and $L_2$ (`arXiv:2307.07318`, lines 309–330, 474–476, 535–537)

- **Source location**: Section II.A, Assumption 1 and the reformulations Eq. (3) and Eq. (4) (lines 309–330); inherited by Section IV, Corollary 1 (lines 474–476) and Corollary 2 (lines 535–537).
- **Note**: Section II.A assumes only that $\Omega_i$ are closed and convex, $f_i, h_i$ are differentiable convex with Lipschitz gradients, $\mathcal{G}$ is undirected and connected, and the primal problems Eq. (1) and Eq. (2) admit an optimal solution (Assumption 1), and then passes to saddle points of $L_1$ in Eq. (3) and $L_2$ in Eq. (4). Without a Slater-type interior qualification, optimal primal solutions can fail to admit any finite Lagrange multiplier / saddle point of $L_1$ or $L_2$.
- **Counterexample (`Papers/arxiv_2307_07318/Examples.lean`)**: For $N = 2$ agents on the complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`) with tangent closed unit disks $\Omega_0 = \overline{B}((1, 0), 1)$ and $\Omega_1 = \overline{B}((-1, 0), 1)$ in $\mathbb{R}^2$ and linear local objectives $f_i(u) = h_i(u) = u_2$ (which have $0$-Lipschitz gradients):
  - `erratum2_consensus_no_saddle_without_slater` proves that $x^* = (0, 0)$ is the unique feasible and optimal solution of Eq. (1), yet $L_1$ admits no saddle point on $(\Omega_0 \times \Omega_1) \times \mathbb{R}^4$;
  - `erratum2_resource_no_saddle_without_slater` proves that with $W_0 = I_2$, $W_1 = -I_2$, and $d_i = 0$, $y^* = (0, 0)$ is the unique feasible and optimal solution of Eq. (2), yet $L_2$ admits no saddle point on $(\Omega_0 \times \Omega_1 \times \mathbb{R}^4) \times \mathbb{R}^4$.
- **Amended statements**: `exists_isSaddlePointOn_consensusAugLag_of_slater` and `exists_isSaddlePointOn_resourceModLag_of_slater` in `Papers/arxiv_2307_07318/LagrangianDuality.lean` prove existence of a saddle point of $L_1$ and $L_2$ from primal solvability together with a Slater interior feasible point (and surjectivity of $\sum_i W_i y_i$ for $L_2$), yielding the Slater-qualified convergence theorems `dist_consensus_ogda_convergence_of_slater`, `dist_consensus_eg_convergence_of_slater`, `dist_resource_ogda_convergence_of_slater`, and `dist_resource_eg_convergence_of_slater`.

### 3. Variable Notation Typo in Corollary 2 (`arXiv:2307.07318`, line 536)

- **Source location**: Section IV.B, Corollary 2 (line 536).
- **Note**: Line 536 writes $L_2(x^*, z^*, \lambda^*)$ instead of $L_2(y^*, z^*, \lambda^*)$, even though the decision variable of Eqs. (2) and (4) is $y$ (as written in $\lVert y_0 - y^* \rVert^2$ immediately following on the same line).
- **Amended statements**: `dist_resource_ogda_convergence` and `dist_resource_ogda_convergence_of_slater` in `Papers/arxiv_2307_07318/DistributedResource.lean` state the bound with the primal variable `yzStar.fst` ($y^*$).

### 4. Projection Base Point in Remark 6 Extragradient Step 2 (`arXiv:2307.07318`, line 554)

- **Source location**: Section IV.B, Remark 6, Step 2 (Eq. (21a), line 554).
- **Note**: Line 554 prints
  $$y^{k+1}_i = \mathcal{P}_{\Omega_i}\!\left(y^{k+\frac{1}{2}}_i - \alpha\bigl(\nabla h_i(y^{k+\frac{1}{2}}_i) + W_i^{\top}\lambda^{k+\frac{1}{2}}_i\bigr)\right)$$
  with base point $y^{k+\frac{1}{2}}_i$ inside the projection, whereas Korpelevich's extragradient update Eq. (10) (line 403), the consensus EG update Eq. (17) (line 495), the dual updates on lines 555–556 ($z^k_i$ and $\lambda^k_i$), and the reduction to Theorem 2 noted on line 560 all project from $y^k_i$.
- **Amended statements**: `distResourceEgTriple` and `distResourceEg_eq_primalDualEg` in `Papers/arxiv_2307_07318/DistributedResourceEg.lean` use $y^k_i$ as the projection base point and prove exact equality with the stacked extragradient sequence `primalDualEgPair`.

### 5. Global Differentiability Assumption in Distributed Convergence Theorems (`arXiv:2307.07318`, Section II.A & Section IV)

- **Source location**: Section II.A, Assumption 1 (ii) and Section IV, Corollaries 1–2 and Remarks 4 and 6.
- **Note**: Assumption 1 (ii) in the paper states that $f_i$ and $h_i$ are differentiable on $\Omega_i$. In the Lean formalization, the distributed convergence theorems (`dist_consensus_ogda_convergence`, `dist_consensus_eg_convergence`, `dist_resource_ogda_convergence`, `dist_resource_eg_convergence`, and their `_of_slater` variants) assume global differentiability (`∀ i, Differentiable ℝ (f i)` and `∀ i, Differentiable ℝ (h i)`) on the ambient Euclidean space so that Mathlib's unconstrained `gradient` agrees with the Fréchet derivative everywhere, whereas the general saddle-point convergence results in `SaddleConvergence.lean` require `DifferentiableAt` only on the feasible sets.

## Source & Attribution

- **Title**: *A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point Dynamics*
- **Author(s)**: Yi Huang, Ziyang Meng, Jian Sun, Wei Ren
- **Copyright**: Copyright © 2023 Yi Huang, Ziyang Meng, Jian Sun, Wei Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.07318 (`arXiv:2307.07318`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, assumptions, lemmas, propositions, theorems, corollaries, algorithmic equivalences, and analytical simulation models from `arXiv:2307.07318` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Constrained primal-dual saddle-point dynamics (Section III, Appendix A)**: Componentwise and stacked $\ell^2$-product formulations of projection-based Optimistic Gradient Descent Ascent (OGDA) and Extragradient (EG), operator monotonicity and block-Lipschitz constants, the perturbed proximal-point three-point identity, Jensen ergodic gap bounds, exact last-iterate convergence to a saddle point, and $O(1/T)$ ergodic convergence rates.
- **Networked Lagrangian duality & distributed algorithms (Sections II.A, IV)**: Augmented Lagrangian $L_1$ for constrained optimal consensus and modified Lagrangian $L_2$ for distributed resource allocation, equivalence between primal optimality and saddle points under Slater interior qualifications, explicit step-size Lipschitz bounds $\kappa_c$ and $\kappa_s$, and exact convergence of distributed OGDA and EG algorithms.
- **Numerical simulations (Section V)**: Deterministic analytical verification of Simulation Example 1 (box-constrained bilinear game on $[-5, 5]^{10} \times [-2, 2]^{10}$, OGDA/EG convergence for every matrix $B$ vs. projected GDA non-convergence) and Simulation Example 2 (smoothness, convexity, Slater feasibility, and saddle-point existence for the $N = 20$ logistic resource allocation model on $[-1, 1]^{20}$), replacing the paper's empirical Monte Carlo plots with universal deterministic proofs.
- **Compiled-source notes (`## Formalization Notes`)**: Statement discrepancies and formalization choices in `arXiv:2307.07318` (finite-$T$ ergodic $|f(\hat{x}_T, \hat{y}_T) - f(x^*, y^*)|$ bound in Theorems 1–2, Slater constraint qualification for $L_1$ and $L_2$ in Section II.A and Corollaries 1–2, the $L_2(x^*, z^*, \lambda^*)$ variable typo in Corollary 2, the $y^{k+1/2}_i$ projection base-point typo in Remark 6 Eq. `(21a)`, and global differentiability in the distributed convergence theorems) are documented in `## Formalization Notes` with compiling counterexamples and sharp amended theorems.

## Module Map

| Source section (`arXiv:2307.07318`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| General minimax & projection background | `PaperLib/Optimization/Minimax/{SaddleOperator,Extragradient,OptimisticGradient}.lean` | `Optimization.hilbertProjection_prodSetLp`, `Optimization.hilbertProjection_piSetLp`, `Optimization.saddleGradOp`, `Optimization.exists_tendsto_extragradientSeq`, `Optimization.exists_tendsto_optimisticGradSeq` |
| Section II.A & IV (spaces, `L ⊗ I_m`, `W`, objectives) | `Papers/arxiv_2307_07318/Defs.lean` | `ConsensusSpace`, `ResourceSpace`, `kronIdMap_lapMatrix_eq_zero_iff`, `consensusObj`, `blockDiagVec`, `resourceObj` |
| Section II.A (`(1)`–`(4)`, Lagrangians $L_1, L_2$, Slater existence) | `Papers/arxiv_2307_07318/LagrangianDuality.lean` | `IsOptimalConsensusSol`, `consensusAugLag`, `exists_isSaddlePointOn_consensusAugLag_of_slater`, `IsResourceAllocSol`, `resourceModLag`, `exists_isSaddlePointOn_resourceModLag_of_slater` |
| Section II.B & III.A–B (`(5)`–`(13)`, OGDA & EG updates) | `Papers/arxiv_2307_07318/SaddleDynamics.lean` | `saddleOperator`, `isSaddlePointOn_iff_inner_gradient_nonneg`, `bilinearSaddleObj`, `primalDualOgdaPair_eq_optimisticGradPairSeq`, `toLp_primalDualEgPair_eq_extragradientSeq` |
| Section III.C & Appendix A (Lemmas 1–3, Theorems 1–2) | `Papers/arxiv_2307_07318/SaddleConvergence.lean` | `isMonotoneOperatorOn_saddleOperator`, `norm_saddleOperator_sub_le`, `ergodic_saddleOperator_gap_le`, `ogda_saddle_convergence`, `eg_saddle_convergence` |
| Section IV.A (Corollary 1, Remark 4) | `Papers/arxiv_2307_07318/DistributedConsensus.lean` | `distConsensusOgdaPair`, `consensusLipConst`, `dist_consensus_ogda_convergence`, `dist_consensus_ogda_convergence_of_slater`, `distConsensusEgPair`, `dist_consensus_eg_convergence_of_slater` |
| Section IV.B (Corollary 2) | `Papers/arxiv_2307_07318/DistributedResource.lean` | `distResourceOgdaTriple`, `resourceLipConst`, `dist_resource_ogda_convergence`, `dist_resource_ogda_convergence_of_slater` |
| Section IV.B (Remark 6) | `Papers/arxiv_2307_07318/DistributedResourceEg.lean` | `distResourceEgTriple`, `distResourceEg_eq_primalDualEg`, `dist_resource_eg_convergence`, `dist_resource_eg_convergence_of_slater` |
| Section III.C & II.A counterexamples | `Papers/arxiv_2307_07318/Examples.lean` | `erratum1_eg_ergodic_abs_counterexample`, `erratum1_ogda_ergodic_abs_counterexample`, `erratum2_consensus_no_saddle_without_slater`, `erratum2_resource_no_saddle_without_slater` |
| Section V (Simulation Examples 1 & 2) | `Papers/arxiv_2307_07318/Simulations.lean` | `simEx1_ogda_convergence`, `simEx1_eg_convergence`, `simEx1_gda_nonconvergence`, `simEx2_slater_feasible`, `simEx2_exists_saddlePoint` |
| Umbrella export | `Papers/arxiv_2307_07318.lean` | Re-exports all modules in `Papers.arxiv_2307_07318` |
