# Escaping Limit Cycles: Global Convergence for Constrained Nonconvex-Nonconcave Minimax Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, convergence theorems, lower bounds, and closed-form polynomial dynamical examples from **arXiv:2302.09831**. All declarations are isolated inside `namespace Papers.arxiv_2302_09831` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical discrepancies identified in the compiled LaTeX source (`WMVI_ICLR2022.tex` and included files) of Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, *Escaping limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems* (`arXiv:2302.09831`), together with compiling counterexamples and amended statements in `Papers.arxiv_2302_09831`.

---

### 1. Finite-Horizon Rate Constant in Theorem 3.1

- **Source location**: `TeX/ICLRText/Sections/Analysis.tex`, lines 20–27.
- **Note**: Theorem 3.1 states that for all $m \ge 0$,
  $$\min_{k=0,1,\ldots,m} \frac{1}{\gamma_k^2} \|H\bar{z}^k - H z^k\|^2 \le \frac{1}{\kappa (m+1)} \|z^0 - z^\star\|^2,$$
  with $\kappa = \liminf_{k \to \infty} \varepsilon_k$ where $\varepsilon_k = \lambda_k(2-\lambda_k)(\delta_k + \gamma_k / 2)^2$. Because $\liminf_{k \to \infty} \varepsilon_k$ ignores finitely many initial indices, $\varepsilon_0$ can be chosen arbitrarily small while $\varepsilon_k \to 1$ as $k \to \infty$, violating the inequality at $m = 0$.
- **Counterexample**: `Papers.arxiv_2302_09831.theorem3_1_liminf_counterexample` (`Papers/arxiv_2302_09831/AdaptiveEG.lean`) takes $A \equiv 0$, $F = \mathrm{id}$ on $\mathbb{R}^2$, $L = 1$, $\rho = 1$, $\mathcal{S}^\star = \{0\}$, $z^\star = 0$, $z^0 = (1, 0)$, $\lambda_k = 1$, $\delta_k = 1$, $\gamma_0 = 1/10$, and $\gamma_k = 1$ for $k \ge 1$. Here $\kappa = \liminf_{k \to \infty} \varepsilon_k = 9/4$, so the right-hand side at $m = 0$ is $\|z^0 - z^\star\|^2 / \kappa = 4/9$, whereas the left-hand side at $m = 0$ is $\|H\bar{z}^0 - H z^0\|^2 / \gamma_0^2 = 81/100 > 4/9$.
- **Amended statements**: `Papers.arxiv_2302_09831.adaptiveEG_min_residual_le_iInf` establishes the all-$m$ bound with $\kappa = \inf_{k \in \mathbb{N}} \varepsilon_k > 0$, and `Papers.arxiv_2302_09831.adaptiveEG_asymptotic_sublinear_liminf` establishes the asymptotic rate with $\liminf_{k \to \infty} \varepsilon_k$.

---

### 2. Uniform Sub-$\nu$ Margin in Lemma 4.1(2)

- **Source location**: `TeX/Text/BackCurv.tex`, line 9, and `TeX/ICLRText/Supp/Proofs/LSProof.tex`, lines 20–30.
- **Note**: Lemma 4.1(2) assumes only $\gamma^{\mathrm{init}}_k \in (0, \nu \|JF(z^k)\|^{-1})$ with $\nu \in (0, 1)$ at each iteration $k$. Because $z^k \to z^\star$ allows $\gamma^{\mathrm{init}}_k$ to approach $\nu \|JF(z^\star)\|^{-1}$ from below while the secant ratio $\|F(\bar{z}^k) - F(z^k)\| / \|\bar{z}^k - z^k\|$ can exceed $\|JF(z^k)\|$, choosing $\gamma^{\mathrm{init}}_k$ sufficiently close to $\nu \|JF(z^k)\|^{-1}$ can cause the backtracking condition $\gamma^{\mathrm{init}}_k \|F(\bar{z}^k) - F(z^k)\| > \nu \|\bar{z}^k - z^k\|$ to hold at every step $k$.
- **Counterexample**: `Papers.arxiv_2302_09831.lem_LS_acc_strict_lt_counterexample` (`Papers/arxiv_2302_09831/CurvatureEG.lean`) exhibits a smooth $1$-Lipschitz operator $F(z) = (\arctan(z_0), 0)$ on $\mathbb{R}^2$ ($A \equiv 0$, $z^\star = 0$) and a convergent sequence $z^k \to 0$ with $\gamma^{\mathrm{init}}_k \in (0, \nu \|JF(z^k)\|^{-1})$ for which backtracking is triggered at every $k \in \mathbb{N}$.
- **Amended statements**: `Papers.arxiv_2302_09831.lem_LS_acc` and `Papers.arxiv_2302_09831.lem_LS_acc_sub_nu` require a uniform margin $\limsup_{k \to \infty} \gamma^{\mathrm{init}}_k \|JF(z^\star)\| < \nu$ (in particular $\gamma^{\mathrm{init}}_k = \nu' \|JF(z^k)\|^{-1}$ with $0 < \nu' < \nu$).

---

### 3. Initial Stepsize Factor in `CurvatureEG+` and Corollary B.1

- **Source location**: `TeX/ICLRText/Sections/Curvature.tex`, line 22, and `TeX/Text/BackCurvCor.tex`, lines 15–16.
- **Note**: `CurvatureEG+` sets $\gamma^{\mathrm{init}}_k = \nu \|JF(z^k)\|^{-1}$ with the same parameter $\nu \in (0, 1)$ used in the backtracking test (Algorithm 2), and Corollary B.1 concludes that backtracking eventually never occurs whenever $z^k, \bar{z}^k \to z^\star \in \mathrm{zer}\,T$. When $\|JF(z^k)\|$ approaches $\|JF(z^\star)\|$ from below while the secant quotient approaches $\|JF(z^\star)\|$ more slowly, $\nu \|JF(z^k)\|^{-1} \|F(\bar{z}^k) - F(z^k)\| > \nu \|\bar{z}^k - z^k\|$ can hold for all $k$.
- **Counterexample**: `Papers.arxiv_2302_09831.curvatureEG_arctan_backtracks_always` (`Papers/arxiv_2302_09831/CurvatureEG.lean`) shows that for $F(z) = (\arctan(z_0), 0)$ on $\mathbb{R}^2$ with $A \equiv 0$, $z^0 = (1/2, 0)$, $\nu = 1/2$, $\tau = 1/2$, $\delta_k = 0$, and $\lambda_k = 1$, the iterates converge to $0 \in \mathrm{zer}\,T$ while `backtrackCount > 0` at every iteration $k \in \mathbb{N}$.
- **Formalized statement**: `Papers.arxiv_2302_09831.cor_curvatureEG_asymptotic_acceptance` proves eventual zero-backtrack acceptance when $\gamma^{\mathrm{init}}_k = \nu' \|JF(z^k)\|^{-1}$ with $0 < \nu' < \nu$.

---

### 4. Descent Factor in the Proof of Corollary B.1

- **Source location**: `TeX/Text/BackCurvCor.tex`, line 25 (proof of `\label{cor:curvatureEG}`).
- **Note**: Substituting $\|H\bar{z}^k - H z^k\| \ge (1 - \nu)\|\bar{z}^k - z^k\|$ into the Fejér inequality $\|z^{k+1} - z^\star\|^2 \le \|z^k - z^\star\|^2 - \frac{\varepsilon_k}{\gamma_k^2} \|H\bar{z}^k - H z^k\|^2$ squares the factor $(1 - \nu)$, yielding $(1 - \nu)^2$ rather than $(1 - \nu)$.
- **Amended statements**: `Papers.arxiv_2302_09831.curvatureEGStep_norm_sub_sq_le` and `Papers.arxiv_2302_09831.cor_curvatureEG` prove the sharp descent inequality with $(1 - \nu)^2$.

---

### 5. Angular Equation for Example 3 in Appendix C.2

- **Source location**: `TeX/ICLRText/Supp/SuppToyExamples.tex`, line 96.
- **Note**: For the Cartesian operator $F(x, y) = (\psi(x, y) - y, \psi(y, x) + x)$ in Example 3 (`TeX/ICLRText/Sections/Experiments.tex`, line 17), the rotational component is $(-y, x)$, which corresponds in polar coordinates to $\partial \theta / \partial t = -1$ (for $-F$) rather than $\partial \theta / \partial t = -r(t)$ (which would correspond to $(-r y, r x)$). Both vector fields coincide on the unit circle $\|z\| = 1$ and share the identical radial evolution $\mathrm{d}(\|z\|^2)/\mathrm{d}t$, while differing in angular velocity for $\|z\| \ne 1$.
- **Formalization**: `Papers.arxiv_2302_09831.polarGameOp` and `Papers.arxiv_2302_09831.hasDerivAt_norm_sq_neg_polarGameOp` (`Papers/arxiv_2302_09831/ToyExamples/PolarGame.lean`) formalize the exact Cartesian operator $F$ from Example 3 and establish all stated limit cycles and closed-form values of $\rho$ and $L$.

## Source & Attribution

- **Title**: *Escaping limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems*
- **Author(s)**: Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, Volkan Cevher
- **Copyright**: Copyright © 2023 Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, Volkan Cevher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09831 (`arXiv:2302.09831v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical results in the compiled LaTeX source (`WMVI_ICLR2022.tex` and included sections/appendices A–C) of `arXiv:2302.09831` under standard Lean axioms:

- **Problem Formulation & Operator Preliminaries (Section 2, Appendix A)**: Structured monotone-plus-Lipschitz inclusions $0 \in A(z) + F(z)$, $\rho$-comonotonicity and maximal (co)monotonicity, the resolvent characterization of maximal monotonicity, the weak Minty variational inequality (W-MVI) with $\rho > -1/(2L)$, cocoercivity and strong monotonicity of $H = \mathrm{id} - \gamma F$ (Lemma A.1), and first-order optimality reductions for constrained minimax problems (Example 1) and $N$-player normal-form games (Example 2).
- **AdaptiveEG+ and Constant-Stepsize CEG+ (Section 3, Section 3.1, Appendix B.1)**: Algorithm 1 (`AdaptiveEG+`), its equivalence with relaxed nearest-point projection onto the separating halfspace $\mathcal{D}_k$, Fejér monotonicity toward $\mathcal{S}^\star$, sublinear $O(1/(m+1))$ residual decay, boundedness and cluster-point membership in $\mathrm{zer}\,T$, global convergence when $\mathcal{S}^\star = \mathrm{zer}\,T$ (Theorem 3.1), the constant-stepsize scheme `CEG+` (Corollary 3.2), and the forward-backward-forward (FBF) limit at $\rho = 0$, $\bar{\alpha} = 1$ (Remark 1).
- **Stepsize-Dependent Lower Bound (Section 3.2, Appendix B.3)**: Planar bilinear saddle-point operator (Example 6) embedded into $\mathbb{R}^n$ ($n > 1$), exact spectral-radius formula for unconstrained `EG+`, and Theorem 3.3 establishing non-convergence whenever $-\rho L \ge (1 - \bar{\alpha})/2$ (in particular $\rho \le -1/(4L)$ for $\bar{\alpha} = 1/2$).
- **Lipschitz Backtracking and CurvatureEG+ (Section 4, Appendix B.2)**: Backtracking line search (Algorithm 2), finite termination with $\gamma_k \ge \min\{\gamma^{\mathrm{init}}, \nu\tau/L\}$ and asymptotic acceptance (Lemma 4.1), and convergence of `CurvatureEG+` under $\gamma_k + 2\rho > 0$ (Corollary B.1).
- **Polynomial Limit-Cycle Examples (Section 5.1, Appendix C)**:
  - `PolarGame` (Definition 1, Proposition 1, Example 3): existence of limit cycles at radii $\|z\| = c_i$ in polar coordinates and exact closed-form verification of $\rho$ and $L$ on $[-11/10, 11/10]^2$ for $a \in \{1, 3/4, 1/3\}$.
  - `GlobalForsaken` (Example 4): global Nash equilibrium at $(0, 0)$, weak MVI satisfaction with $\rho > -1/(2L)$ on $[-4/3, 4/3]^2$, local exponential stability of $(0, 0)$, and Poincaré return map proof of both an attracting limit cycle in $\sqrt{3/2} < \|z\| < 2$ and a repelling limit cycle in $0 < \|z\| < \sqrt{3/2}$.
  - `Forsaken` (Example 5): unique critical point $z^\star$ on $[-3/2, 3/2]^2$, exact Lipschitz constant $L$, and proof that weak MVI fails for every $\rho > -1/(2L)$.

Numerical simulation plots in Section 5.2 (deterministic and stochastic trajectory experiments) are empirical illustrations rather than mathematical theorems and are out of scope.

## Module Structure

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2302_09831.Defs` | Section 2, Appendix A (`Setup.tex`, `Lemmas.tex`) | `IsSetComonotone`, `SatisfiesWeakMVI`, `structuredOp`, `fbOp`, `lipschitzWith_one_iff_isCocoercive_half`, `isStronglyMonotoneOperator_id_sub_smul`, `IsMinimaxSaddle`, `IsNashEquilibrium` |
| `Papers.arxiv_2302_09831.AdaptiveEG` | Section 3, Section 3.1, Appendix B.1 (`Analysis.tex`, `ConstStep.tex`, `StructProof.tex`) | `adaptiveEGStep`, `adaptiveEGSeq`, `nearestPointProj_adaptiveEGHalfspace`, `adaptiveEG_min_residual_le_iInf`, `thm_main_struct_part1`, `thm_main_struct_part2`, `cegPlusSeq`, `cor_constant_struct`, `cegPlus_fbf_boundary_conv` |
| `Papers.arxiv_2302_09831.LowerBound` | Section 3.2, Appendix B.3 (`Lowerbounds.tex`, `SuppLowerbounds.tex`) | `egPlusSeq`, `lowerBoundObj`, `lowerBoundOp`, `norm_egPlusSeq_lowerBoundOp2_sq`, `exists_not_tendsto_egPlusSeq`, `lowerBound_egPlus_half` |
| `Papers.arxiv_2302_09831.CurvatureEG` | Section 4, Appendix B.2 (`Curvature.tex`, `BackCurv.tex`, `BackCurvCor.tex`, `LSProof.tex`) | `backtrackGamma`, `lem_LS_lb`, `lem_LS_acc`, `curvatureEGSeq`, `cor_curvatureEG`, `cor_curvatureEG_asymptotic_acceptance` |
| `Papers.arxiv_2302_09831.ToyExamples.Forsaken` | Section 5.1, Appendix C.3–C.4 (`Experiments.tex`, `SuppToyExamples.tex`) | `globalForsakenOp`, `isNashEquilibrium_globalForsakenPhi_zero`, `weakMVI_globalForsakenOp_in_box`, `forsakenOp`, `existsUnique_forsakenOp_zero_in_box`, `forsaken_not_weakMVI_gt_neg_inv_two_mul_L` |
| `Papers.arxiv_2302_09831.ToyExamples.GlobalForsakenFlow` | Appendix C.3 (`SuppToyExamples.tex`) | `gfPolarVec`, `gfPolarSol`, `gfPolarReturn`, `gfPolarBackReturn`, `rAtt`, `gfPolarReturn_rAtt`, `rRep`, `gfPolarReturn_rRep` |
| `Papers.arxiv_2302_09831.ToyExamples.GlobalForsakenCycles` | Section 5.1, Appendix C.3 (`Experiments.tex`, `SuppToyExamples.tex`) | `timeOfAngle`, `cartesianOrbit`, `IsAttractingLimitCycle`, `IsRepellingLimitCycle`, `prop_globalForsaken_limit_cycles` |
| `Papers.arxiv_2302_09831.ToyExamples.PolarGame` | Section 5.1, Appendix C.1–C.2 (`Experiments.tex`, `SuppToyExamples.tex`) | `polarFlowField`, `HasLimitCycleAtRadius`, `prop_polargame_limitcycles`, `polarGameOp`, `polarGameRho`, `polarGameL`, `polarGame_case_one`, `polarGame_case_two`, `polarGame_case_three` |
