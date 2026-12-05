# Analysis Accelerated Mirror Descent via High-resolution ODEs (`arXiv:2308.03242v1`)

Lean 4 formalization of Ya-xiang Yuan and Yi Zhang, *Analysis Accelerated Mirror Descent via High-resolution ODEs* (`arXiv:2308.03242v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `mirror.tex` of Ya-xiang Yuan and Yi Zhang, *Analysis Accelerated Mirror Descent via High-resolution ODEs* (`arXiv:2308.03242v1`).

### 1. Step-size condition for the $O(1/(k\sigma s))$ bound in Theorem 2

- **Location**: `mirror.tex`, Section 2 (Theorem 2) and Appendix A.1.
- **Note**: Theorem 2 states that if $f \in \mathscr{F}^{1,1}_L$, $\varphi$ is $\sigma$-strongly convex, and $s \in [0, 2/L)$, then both
  $$f(x_k) - f(x^*) \le \frac{D_\varphi(x^*, x_0)}{k\sigma s} \qquad\text{and}\qquad \min_{0 \le i \le k} \|x_{i+1} - x_i\|^2 = o\!\left(\frac{1}{k^2}\right)$$
  hold. In Appendix A.1, the one-step Lyapunov bound is
  $$\mathcal{E}(k+1) - \mathcal{E}(k) \le \left(-k - \frac{1}{2} + \frac{(k+1)Ls}{2}\right)\sigma \|x_{k+1} - x_k\|^2.$$
  For $s \in (1/L, 2/L)$, the coefficient at $k = 0$ is $\frac{Ls - 1}{2} > 0$, so $\mathcal{E}(k)$ is only eventually non-increasing (for $k \ge \frac{Ls - 1}{2 - Ls}$), not monotone from $k = 0$. Step 2 of the proof in Appendix A.1 accordingly restricts to $s \in (0, 1/L]$ to deduce $\mathcal{E}(k) \le \mathcal{E}(0)$.
- **Counterexample**: `mirrorSeq_sub_le_counterexample_of_gt_inv_L` in [MirrorDescent.lean](Papers/arxiv_2308_03242/MirrorDescent.lean) constructs an instance on $\mathbb{R}$ with $f(x) = \frac{1}{2}x^2$ ($L = 1$), $\varphi(x) = \frac{1}{2}x^2$ ($\sigma = 1$), $x^* = z^* = 0$, $x_0 = z_0 = 1$, and $s = \frac{19}{10} \in (1/L, 2/L)$, where $f(x_1) - f(x^*) = \frac{81}{200} > \frac{5}{19} = \frac{D_\varphi(x^*, x_0)}{1 \cdot \sigma \cdot s}$.
- **Formalization**: `mirrorSeq_sub_le` proves $f(x_k) - f(x^*) \le \frac{D_\varphi(x^*, x_0)}{k\sigma s}$ for all $k \ge 1$ under the sharp condition $0 < s \le 1/L$, while `mirrorSeq_min_step_norm_sq_isLittleO` proves $\min_{0 \le i \le k} \|x_{i+1} - x_i\|^2 = o(1/k^2)$ across the full range $0 < s < 2/L$.

### 2. Gradient-correction factor $\sqrt{s}$ in Theorem 3 and Corollary 3

- **Location**: `mirror.tex`, Section 3.1 (Theorem 3 and Corollary 3).
- **Note**: Substituting $\nabla\varphi^*(Z) = \frac{t}{2}\dot{X} + \frac{t}{2}\sqrt{s}\nabla f(X) + X$ (Eq. (13)) and $\dot{Z} = -\frac{t\sigma}{2}\nabla f(X)$ into $4\langle \dot{Z}, \nabla\varphi^*(Z) - x^* \rangle$ yields
  $$4\langle \dot{Z}, \nabla\varphi^*(Z) - x^* \rangle = -t^2\sigma\langle\nabla f(X), \dot{X}\rangle - 2t\sigma\langle\nabla f(X), X - x^*\rangle - t^2\sigma\sqrt{s}\|\nabla f(X)\|^2,$$
  so $\dot{\mathcal{E}}(t) \le -t^2\sigma\sqrt{s}\|\nabla f(X(t))\|^2$. The statement of Theorem 3 and the final display of its proof omit the factor $\sqrt{s}$ and write $-t^2\sigma\|\nabla f(X(t))\|_2^2$. Consequently, Corollary 3 requires $s > 0$ (rather than $s \ge 0$) for the $o(1/t^3)$ running-infimum gradient-norm decay.
- **Counterexample**: `highResMirrorLyapunov_deriv_counterexample_of_missing_sqrt_s` in [Examples.lean](Papers/arxiv_2308_03242/Examples.lean) exhibits an exact solution $X(t) = e^{-3t}e_0$, $Z(t) = (3t + 1)e^{-3t}e_0$ on $\mathbb{R}^2$ for $f(x) = 9\|x\|^2$, $\varphi(x) = \frac{1}{2}\|x\|^2$ ($\sigma = 1$), and $s = 1/4$, where $\dot{\mathcal{E}}(1) = -180 e^{-6} > -324 e^{-6} = -t^2\sigma\|\nabla f(X(1))\|^2$.
- **Formalization**: `highResMirrorLyapunov_deriv_le` proves $\dot{\mathcal{E}}(t) \le -t^2\sigma\sqrt{s}\|\nabla f(X(t))\|^2$ for all $s \ge 0$, `highResMirrorODE_sub_le` proves $f(X(t)) - f(x^*) \le \frac{4 D_\varphi(x^*, x_0)}{t^2\sigma}$ for $s \ge 0$, and `highResMirrorODE_sInf_grad_norm_sq_isLittleO` proves $\inf_{0 \le u \le t} \|\nabla f(X(u))\|^2 = o(1/t^3)$ for $s > 0$.

### 3. Strong-convexity factor $\sigma$ in Theorem 5

- **Location**: `mirror.tex`, Section 3.3 (Theorem 5) vs. Appendix B.2.
- **Note**: The statement of Theorem 5 writes
  $$\mathcal{E}(k+1) - \mathcal{E}(k) \le -\frac{(k+1)(k+2)(1 - Ls)}{2}\|y_{k+1} - x_k\|^2,$$
  omitting the strong-convexity modulus $\sigma$ present in the Lyapunov potential $\mathcal{E}(k) = k(k+1)\sigma s[f(y_k) - f(x^*)] + 4 D_{\varphi^*}(z_k, z^*)$ (Eq. (17)) and derived in Appendix B.2:
  $$\mathcal{E}(k+1) - \mathcal{E}(k) \le -\frac{(k+1)(k+2)(1 - Ls)\sigma}{2}\|y_{k+1} - x_k\|^2.$$
- **Counterexample**: `constrainedAccelLyapunov_sub_counterexample_of_missing_sigma` in [Examples.lean](Papers/arxiv_2308_03242/Examples.lean) instantiates $C = \mathbb{R}$, $f(x) = \frac{1}{2}x^2$ ($L = 1$), $\varphi(x) = \frac{1}{20}x^2$ ($\sigma = 1/10$), $s = 1/2$, $x_0 = y_0 = 1$, and $z_0 = 1/10$, where $\mathcal{E}(1) - \mathcal{E}(0) = -\frac{3}{40} > -\frac{1}{8} = -\frac{(0+1)(0+2)(1 - Ls)}{2}\|y_1 - x_0\|^2$.
- **Formalization**: `constrainedAccelLyapunov_sub_le` in [ConstrainedAccel.lean](Papers/arxiv_2308_03242/ConstrainedAccel.lean) proves the exact Appendix B.2 inequality with the factor $\sigma$.

### 4. Minor typographical slips in display formulas

- **Dual ODE modulus in Eq. (6) (Section 1.1) and Eq. (15) (Section 3.1)**: Printed as $\dot{Z} = -\frac{t}{2}\nabla f(X)$ without $\sigma$, whereas Eq. (13) (Section 3.1) and the proof of Theorem 3 use $\dot{Z} = -\frac{t\sigma}{2}\nabla f(X)$. `IsHighResMirrorODESol` uses $-\frac{t\sigma}{2}\nabla f(X)$.
- **Dummy variable in Eq. (4) (Section 1) and the unnumbered display at the start of Section 3.1**: The quadratic proximal penalty in the $y_{k+1}$ minimization over $y \in C$ is printed as $\|x - x_k\|^2$ instead of $\|y - x_k\|^2$ (corrected in Theorem 5, Section 3.3).
- **Index variable in Corollary 5 (Section 3.3) and Theorem 6 (Section 3.4)**: Printed as $\inf_{0 \le u \le k} \|y_{k+1} - x_k\|^2$ (corrected to $\min_{0 \le i \le k} \|y_{i+1} - x_i\|^2$ in the proof of Corollary 5) and $\min_{0 \le i \le k} \|\nabla f(y_k)\|_*^{p/(p-1)}$ (corrected to $\min_{0 \le i \le k} \|\nabla f(y_{i+1})\|_*^{p/(p-1)}$ in Appendix B.3). Both the $i + 1$ and $i$ indexed running minima are proved in [HigherOrder.lean](Papers/arxiv_2308_03242/HigherOrder.lean).
- **Dual mirror map in Eqs. (18) and (21) (Section 3.4)**: Printed as $x_{k+1} = \frac{p}{k+p}z_k + \frac{k}{k+p}y_k$, whereas Appendix B.3 uses the mirror-mapped point $\nabla\varphi^*(z_k) \in E$ (`IsHigherOrderMirrorSeq`).

## Source & Attribution

- **Title**: *Analysis Accelerated Mirror Descent via High-resolution ODEs*
- **Author(s)**: Ya-xiang Yuan, Yi Zhang
- **Copyright**: Copyright © 2023 Ya-xiang Yuan, Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.03242 (`arXiv:2308.03242v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every numbered result and proof in `mirror.tex` (`arXiv:2308.03242v1`) — Theorem 1, Corollary 1, Lemma 1, Corollary 2, Theorem 2, Theorem 3, Corollary 3, Theorem 4, Corollary 4, Theorem 5, Corollary 5, Lemma 2, and Theorem 6, together with Appendices A.1 and B.1–B.3 and the primal–dual equivalence for Nesterov's accelerated mirror-descent recursion — is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Where the compiled preprint contains minor typographical or parameter-range discrepancies between theorem statements and their proofs (see `## Formalization Notes`), the formalization proves the exact statement supported by the proof and records compiling counterexamples showing why the amended conditions are sharp.

## Module Map

- [Papers/arxiv_2308_03242.lean](Papers/arxiv_2308_03242/): Root umbrella module re-exporting all formalization leaves.
- [Defs.lean](Papers/arxiv_2308_03242/Defs.lean): Real and constrained Legendre–Fenchel conjugate bridges (`conjugateReal`, `constrainedConjugateReal`), continuous-time and discrete-time mirror-descent / accelerated mirror-descent trajectory predicates, Lyapunov energy functionals, higher-order rising-factorial and Banach-space conjugate definitions, and dyadic `=o[atTop]` convergence lemmas.
- [MirrorDescent.lean](Papers/arxiv_2308_03242/MirrorDescent.lean): Section 2 and Appendix A.1 — conjugate Bregman divergence symmetry (`bregmanDivergence_conjugateReal_eq`, Lemma 1), continuous-time mirror-flow Lyapunov dissipation (`mirrorFlowLyapunov_deriv_le`, Theorem 1) and $O(1/(t\sigma))$ / $o(1/t^2)$ rates (`mirrorFlow_sub_le_dual`, `mirrorFlow_tendsto_deriv_norm_sq`, Corollary 1; `mirrorFlow_sub_le`, Corollary 2), discrete-time mirror descent (`mirrorSeqLyapunov_sub_le`, `mirrorSeq_sub_le`, `mirrorSeq_min_step_norm_sq_isLittleO`, Theorem 2), and the step-size counterexample `mirrorSeq_sub_le_counterexample_of_gt_inv_L`.
- [HighResAccelODE.lean](Papers/arxiv_2308_03242/HighResAccelODE.lean): Sections 3.1–3.2 and Appendix B.1 — high-resolution ODE Lyapunov dissipation (`highResMirrorLyapunov_deriv_le`, Theorem 3) and $O(1/(t^2\sigma))$ / $o(1/t^3)$ rates (`highResMirrorODE_sub_le`, `highResMirrorODE_sInf_grad_norm_sq_isLittleO`, Corollary 3), and unconstrained discrete accelerated mirror descent (`unconstrainedAccelLyapunov_sub_le`, Theorem 4; `unconstrainedAccel_sub_le`, `unconstrainedAccel_min_grad_norm_sq_isLittleO`, Corollary 4).
- [ConstrainedAccel.lean](Papers/arxiv_2308_03242/ConstrainedAccel.lean): Section 3.3 and Appendix B.2 — primal–dual equivalence between Nesterov's constrained accelerated mirror-descent recursion and the mirror-map recursion (`isConstrainedAccelMirrorSeq_of_isNesterovAccelMirrorSeq`), constrained Lyapunov decrease (`constrainedAccelLyapunov_sub_le`, Theorem 5), and $O(1/(k(k+1)\sigma s))$ / $o(1/k^3)$ rates (`constrainedAccel_sub_le_dual`, `constrainedAccel_sub_le`, `constrainedAccel_min_step_norm_sq_isLittleO`, Corollary 5).
- [HigherOrder.lean](Papers/arxiv_2308_03242/HigherOrder.lean): Section 3.4 and Appendix B.3 — differentiability and $p/(p-1)$-smoothness of the Banach-space Legendre conjugate of a $p$-th order $\sigma$-strongly convex potential (`differentiable_banachConjugate_of_isPthStronglyConvex`, `banachConjugate_smoothness_of_isPthStronglyConvex`, Lemma 2), higher-order Lyapunov decrease (`higherOrderLyapunov_sub_le`), $O(1/(C s k^{(p)}))$ value convergence (`higherOrderMirror_sub_le`, Theorem 6 Part 1), and $o(1/k^{p+1})$ dual-gradient norm rates (`higherOrderMirror_min_grad_norm_succ_isLittleO`, `higherOrderMirror_min_grad_norm_isLittleO`, Theorem 6 Part 2).
- [Examples.lean](Papers/arxiv_2308_03242/Examples.lean): Constructive joint-satisfiability witnesses on `EuclideanSpace ℝ (Fin 2)` and compiling counterexamples for the statement discrepancies documented in `## Formalization Notes`.
