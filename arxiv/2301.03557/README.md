# Chaos Synchronization: Using Prey Abundance to Synchronize Two Chaotic GLV Models

Lean 4 formalization of the analytical dynamical-systems and control-theoretic results of Dwivedi, Kumari, and Upadhyay (`arXiv:2301.03557v1`).

## Formalization Notes

The following notes record mathematical discrepancies encountered while formalizing the compiled LaTeX source `Manuscript_JDSGT.tex` of `arXiv:2301.03557v1` (lines 1–932, stopping at `\end{document}`), together with the compiling Lean 4 counterexamples and amended theorems in this formalization. All counterexamples are constructed on the actual GLV vector fields, Jacobians, and differential equations of the paper under its standing assumptions.

### 1. Slow Manifold Left Eigenvector and Implicit Equation (Section 3.2, Eqs. (6)–(8))

- **Source location**: `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section 3.2, lines 248–265.
- **Note**: In the left eigenvector $Z_{\lambda_1}^T$ of the Jacobian $J$ (line 250), the second component is printed as $x_1(-3 + 2.9851 x_1)^2$ rather than $x_1(-3 + 2.9851 x_1^2 - \lambda_1)$. In the resulting polynomial expansion Eq. (8) (lines 260–263), the coefficient of $\lambda_1$ prints $-4 x_1$ instead of $+4 x_1$, and the constant-in-$\lambda_1$ term prints $+x_1^2$ (instead of $+3 x_1^2$) together with spurious $x_3$-dependent terms; in fact, in the exact inner product $H(x) \cdot Z_{\lambda_1}^T$, all $x_2$- and $x_3$-dependent terms in the $\lambda_1^0$ coefficient cancel identically.
- **Formal counterexample**: `Papers.arxiv_2301_03557.erratum_printed_slowManifold_eq_mismatch` (`InvarianceAndDissipation.lean`) evaluates both expressions at $x = (1, 0, 1) \in \mathbb{R}_+^3$ with actual Jacobian eigenvalue $\lambda_1 = 0$ (and nonzero left eigenvector $Z_0$), where the exact inner product vanishes ($0$) while the printed left-hand side of Eq. (8) evaluates to $-1044477/500000 \neq 0$.
- **Amended statements**: `glvJacobian_transpose_mulVec_slowManifoldLeftEigenvector`, `dotProduct_glvField_slowManifoldLeftEigenvector`, and `dotProduct_glvField_slowManifoldLeftEigenvector_bench` (`InvarianceAndDissipation.lean`).

### 2. Invariance Theorem Statement (Section 3.3, Theorem 3.1)

- **Source location**: `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section 3.3 (Theorem 3.1), lines 269–288.
- **Note**: The theorem statement writes $L : D \subset \mathbb{R}^3 \to \mathbb{R}^3$ (for scalar-valued $L : D \to \mathbb{R}$) and states that if $\dot{L}(\mathbf{x}) \le 0$ in $D$, then the largest invariant subset $\Sigma \subset D$ is the set where $\nabla L \cdot H(\mathbf{x}) = 0$ for all $\mathbf{x} \in \Sigma$. In general, an invariant domain $D$ on which $\dot{L} \le 0$ can contain trajectories with $\nabla L \cdot H < 0$ (only the $\omega$-limit sets of bounded trajectories in compact positively invariant sets are forced into the largest invariant subset of $\{\nabla L \cdot H = 0\}$ via LaSalle's invariance principle). Meanwhile, the proof (lines 289–311) establishes invariance of the coordinate planes and the positive octant $\mathbb{R}_+^3$ directly via normal-vector orthogonality.
- **Formal counterexample**: `Papers.arxiv_2301_03557.erratum_invariance_largest_set_not_zero_set` (`InvarianceAndDissipation.lean`) restricts the GLV system (1) (for any $q > 0$) to its invariant coordinate plane $D = \{x \in \mathbb{R}^3 \mid x_1 = 0\}$, where the exact global flow is $\phi_t(0, x_2, x_3) = (0, x_2 e^{-t}, x_3 e^{-qt})$. For the quadratic function $L(x) = \frac{1}{2}(x_1^2 + x_2^2 + x_3^2)$ used in the proof (line 293), $\nabla L(x) \cdot H(x) = -x_2^2 - q x_3^2 \le 0$ everywhere on the invariant set $D$, yet $(0, 1, 0) \in D$ satisfies $\nabla L(0, 1, 0) \cdot H(0, 1, 0) = -1 \neq 0$.
- **Amended statements**: `glv_coordPlane_invariant`, `glv_posOctant_invariant`, `glv_nonnegOctant_invariant` (coordinate-plane and octant invariance for all GLV solutions), and `glv_lasalle_omegaLimit_subset` (LaSalle invariance principle for $\omega$-limit sets in compact sublevel sets), all in `InvarianceAndDissipation.lean`.

### 3. Instability of the Planar Equilibrium $X_2^*$ at Benchmark Parameters (Section 3.6, Case (III))

- **Source location**: `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section 3.6, Case (III), lines 525–552.
- **Note**: For $(p, q, r) = (2.9851, 3, 2)$, the printed coordinates of $X_2^*$ list $x_3^* \approx 1.4159$ instead of $(1 + 2\sqrt{3/2.9851})/\sqrt{3 \cdot 2.9851} \approx 1.00416$, the printed Jacobian Eq. (36) lists $(J_{X_2^*})_{11} \approx 3.004986$ and $(J_{X_2^*})_{13} \approx +3.000002$ instead of exact $-1$ and $-3$, and the real eigenvalue in Eq. (38) is listed as $\lambda_1 = -0.002493 < 0$ (leading to the conclusion that $X_2^*$ is locally stable). In fact, for any $p, q, r > 0$, the exact Jacobian at $X_2^*$ has real eigenvalue $\lambda_1 = \sqrt{q/p} - 1$ (consistent with the negative constant term $-0.044949$ in the paper's own characteristic polynomial Eq. (37)). At $(p, q, r) = (2.9851, 3, 2)$, $p < q$ implies $\lambda_1 = \sqrt{3/2.9851} - 1 \approx +0.0024926 > 0$, so $X_2^*$ is an unstable hyperbolic saddle-focus rather than locally stable.
- **Formal counterexample**: `Papers.arxiv_2301_03557.erratum_eqX2_bench_unstable` (`EquilibriaStability.lean`) proves that at $(p, q, r) = (2.9851, 3, 2)$, $\lambda_1 = \sqrt{q/p} - 1 \in (0.00249, 0.00250)$ is a strictly positive real eigenvalue of $J_{X_2^*}$, $J_{X_2^*}$ is not Hurwitz stable, and $X_2^*$ is nonlinearly Lyapunov unstable.
- **Amended statements**: `glvJacobian_eqX2`, `charpoly_glvJacobian_eqX2`, `isHurwitzStable_glvJacobian_eqX2_iff` (showing $J_{X_2^*}$ is Hurwitz stable if and only if $q < p$), and `exists_ball_localExpDecay_eqX2_of_lt` (proving nonlinear local exponential stability of $X_2^*$ whenever $0 < q < p$), in `EquilibriaStability.lean`.

### 4. Lyapunov Matrix Negative-Definiteness Threshold in the Proof of Axial Stabilization (Section 3.7, Theorem 3.6, Eqs. (42), (47)–(49))

- **Source location**: `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section 3.7 (Theorem 3.6), lines 584 and 622–641.
- **Note**: The statement of Theorem 3.6 (lines 578–587)—that $X_1^* = (1, 3, 0)$ is locally asymptotically stable for positive gains satisfying Eq. (42)—is **true as stated** (proved directly via Hurwitz stability of the controlled Jacobian in `theorem_axial_control_asymptotic_stability`). However, the intermediate Lyapunov matrix step in the proof (lines 622–641) prints $-(0.0149 + \mu_2) e_3^2$ instead of $-(0.0149 + \mu_3) e_3^2$ in Eq. (47), truncates $-p/2 = -1.49255$ to $-1.49250$ in $M$, and prints the constant $2.2528$ in the third Sylvester inequality Eq. (49) instead of the exact value $2(q - p) + (p/2)^2 = 903002201/400000000 = 2.2575055025$. Consequently, there exist positive gains satisfying Eq. (42) for which the specific quadratic form $\dot{L} = \mathbf{e}^T M \mathbf{e}$ is not negative definite.
- **Formal counterexample**: `Papers.arxiv_2301_03557.erratum_axialLyapMatrix_not_negDef_under_paper_bound` (`AxialControl.lean`) exhibits $(\mu_1, \mu_2, \mu_3) = (5193/1000, 1, 1)$ and $\mathbf{e} = (2, 2, -3) \neq 0$, which satisfy all positivity and Eq. (42) inequalities while yielding $\mathbf{e}^T M \mathbf{e} = 9/2000 > 0$.
- **Amended statements**: `theorem_axial_control_asymptotic_stability` (confirming Theorem 3.6 literally as stated via Hurwitz stability and nonlinear local exponential decay), `isHurwitzStable_controlledGlvJacobian_eqX1`, and `neg_axialLyapMatrix_posDef_iff` (exact Sylvester characterization with $903002201/400000000$), in `AxialControl.lean`.

### 5. Adaptive Parameter Update Law and Convergence Rate (Section 4.2, Theorem 4.2, Eqs. (72), (74), and Barbalat Step)

- **Source location**: `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section 4.2 (Theorem 4.2), lines 859, 869, and 891.
- **Discrepancies**:
  1. **Missing square in $\dot{P}(t)$ (lines 859, 869)**: Differentiating $L = \frac{1}{2}(e_2^2 + e_3^2 + e_p^2 + e_q^2)$ along $\dot{e}_3 = (-e_q + e_p x_{1d}^2 - \mu_2) e_3$ produces $+e_p(-\dot{P} + x_{1d}^2 e_3^2) + e_q(-\dot{Q} - e_3^2)$, requiring the parameter update law $\dot{P}(t) = x_{1d}^2 e_3^2$ rather than the printed $\dot{P}(t) = x_{1d}^2 e_3$ (line 869). Under the printed update law without the square, synchronization fails globally for all positive gains.
  2. **Asymptotic vs. exponential convergence (line 891)**: Barbalat's lemma applied to the repaired adaptive error system yields global **asymptotic** convergence $\mathbf{e}(t) \to 0$ as $t \to \infty$ (assuming bounded prey density $x_{1d}$), with exponential decay for $e_2(t) = e_2(0) e^{-\mu_1 t}$, but does not in general imply exponential decay of $e_3(t)$ for arbitrary bounded driving signals $x_{1d}(t)$.
- **Formal counterexamples**:
  1. `Papers.arxiv_2301_03557.erratum_printed_adaptive_update_diverges` (`Synchronization.lean`) shows that for every $(p, q, r)$ and $\mu_1, \mu_2 > 0$, taking the drive system at its equilibrium $X_1^* = (1, 1 + r, 0)$ together with $x_{2r} \equiv 1 + r$, $x_{3r} \equiv -1$, $P(t) = p - \mu_2 - t$, and $Q(t) = q - t$ satisfies every printed equation of the drive, response, control, and update laws (including $\dot{P} = x_{1d}^2 e_3$ and $\dot{Q} = -e_3^2$) for all $t \in \mathbb{R}$, yet the synchronization error remains constant at $e_3(t) \equiv -1 \not\to 0$.
  2. `Papers.arxiv_2301_03557.erratum_repaired_adaptive_not_always_exponential` (`Synchronization.lean`) exhibits an explicit closed-form solution of the repaired error–parameter ODEs with $\mu_2 = 1$ and bounded positive $x_{1d}(t) = \sqrt{2 / ((t + 1)\sqrt{4 - 2/(t + 1)^2})}$ for which $e_3(t) = (t + 1)^{-1} \to 0$ algebraically and does not satisfy any exponential decay bound $C e^{-\alpha t}$.
- **Formalized statement**: `adaptive_sync_global_asymptotic_stability` (`Synchronization.lean`) proves global Lyapunov boundedness, the exact $L^2$ integral bound, uniform continuity via Barbalat's lemma, global asymptotic synchronization $e_2(t), e_3(t) \to 0$ (with exact exponential decay of $e_2$), and monotone convergence of the parameter estimates $P(t), Q(t)$ for all $\mu_1, \mu_2 > 0$ under the repaired update law $\dot{P} = x_{1d}^2 e_3^2$, $\dot{Q} = -e_3^2$ and bounded $x_{1d}$.

### Minor Typographical Notes

Routine transcription typos in `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`) were normalized directly to the equations used in the paper's proofs: in Eq. (50) (line 655), the first response equation prints `x_{2d}` instead of `x_{2r}` (in contrast to Eq. (53), line 687, and Eq. (62), line 787); in Eq. (54) (lines 694–695), `+\mu_1, +\mu_2` appear instead of `-\mu_1, -\mu_2`; and in Eq. (59) (line 747), the $(4,1)$ and $(4,4)$ entries of the $5 \times 5$ Jacobian print `x_{2d}` and `-1 + x_{1d} - \mu_1 x_{2d}` instead of `x_{2r}` and `-1 + x_{1d} - \mu_1`.

## Source & Attribution

- **Title**: *Chaos synchronization: Using prey abundance to synchronize two chaotic GLV models*
- **Author(s)**: Shubhangi Dwivedi, Nitu Kumari, Ranjit Kumar Upadhyay
- **Copyright**: Copyright © 2023 Shubhangi Dwivedi, Nitu Kumari, Ranjit Kumar Upadhyay (journal version: © Taru Publications, *Journal of Dynamical Systems & Geometric Theories*)
- **Source**: https://arxiv.org/abs/2301.03557 (`arXiv:2301.03557v1`); arXiv `math.DS` / `nlin.CD` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every analytical theorem, equilibrium analysis, invariance property, dissipation criterion, existence and uniqueness proof, local feedback stabilization theorem, and complete replacement synchronization result in `arXiv:2301.03557v1` is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms and no `sorry` placeholders.

The empirical numerical simulations in the preprint—fourth-order Runge–Kutta time series, three-dimensional attractor projections, and numerical Lyapunov spectrum calculations (Sections 2.1–2.3, Section 3.1, and the numerical simulation subsections of Sections 4.1 and 4.2)—are not formalized. Five mathematical discrepancies found in the compiled text of `arXiv:2301.03557v1` are documented with compiling counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2301_03557` and are re-exported by [`Papers/arxiv_2301_03557.lean`](Papers/arxiv_2301_03557/).

| Source section (`Manuscript_JDSGT.tex`) | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 (Models (1)–(3)) | [`Defs.lean`](Papers/arxiv_2301_03557/Defs.lean) | `generalGlvField`, `glvField`, `glvHT2Field`, `glvHT3Field`, `glvJacobian`, `eqX0`–`eqX4`, `controlledGlvField`, `activeCoupledField`, `contDiff_glvField`, `hasFDerivAt_glvField`, `divergence_glvField` |
| Section 3.2 (Slow manifold) | [`InvarianceAndDissipation.lean`](Papers/arxiv_2301_03557/InvarianceAndDissipation.lean) | `slowManifoldLeftEigenvector`, `glvJacobian_transpose_mulVec_slowManifoldLeftEigenvector`, `dotProduct_glvField_slowManifoldLeftEigenvector_bench`, `erratum_printed_slowManifold_eq_mismatch` |
| Section 3.3 (Invariance, Theorem 3.1) | [`InvarianceAndDissipation.lean`](Papers/arxiv_2301_03557/InvarianceAndDissipation.lean) | `dotProduct_stdBasis_glvField_eq_zero`, `glv_coordPlane_invariant`, `glv_posOctant_invariant`, `glv_nonnegOctant_invariant`, `glv_lasalle_omegaLimit_subset`, `erratum_invariance_largest_set_not_zero_set` |
| Section 3.4 (Dissipation, Theorem 3.2) | `PaperLib.Analysis.ODE.LiouvilleVolumeExt`, [`InvarianceAndDissipation.lean`](Papers/arxiv_2301_03557/InvarianceAndDissipation.lean) | General Liouville volume-evolution theorem (`ODE.hasDerivAt_volume_real_image_flowOfLipschitz`, `ODE.exists_localFlow_hasDerivAt_volume_real_zero`), `divergence_glvField_neg_iff`, `glv_localFlow_volume_deriv_zero`, `glv_bench_dissipative_ball_witness` |
| Section 3.5 (Existence & uniqueness, Theorems 3.3–3.4) | [`ExistenceUniqueness.lean`](Papers/arxiv_2301_03557/ExistenceUniqueness.lean) | `glvLipConst`, `lipschitzOnWith_glvField_glvBox`, `exists_solution_generalGlvField`, `exists_solution_glvField`, `contractingWith_picardOp`, `existsUnique_fixedPoint_picardOp`, `eqOn_of_isSolution_glvBox` |
| Section 3.6 (Equilibria & stability, Theorem 3.5, Cases I–III) | [`EquilibriaStability.lean`](Papers/arxiv_2301_03557/EquilibriaStability.lean) | `glvField_eq_zero_iff`, `exists_localStable_unstable_manifolds_of_hyperbolic`, `glvOrigin_saddle_manifolds`, `charpoly_glvJacobian_eqX1_bench`, `eigenvalues_glvJacobian_eqX1_bench`, `lyapunov_unstable_eqX1`, `isHurwitzStable_glvJacobian_eqX2_iff`, `exists_ball_localExpDecay_eqX2_of_lt`, `erratum_eqX2_bench_unstable` |
| Section 3.7 (Axial feedback control, Theorem 3.6) | [`AxialControl.lean`](Papers/arxiv_2301_03557/AxialControl.lean) | `isHurwitzStable_controlledGlvJacobian_eqX1`, `exists_ball_localExpDecay_controlledGlvField`, `theorem_axial_control_asymptotic_stability`, `neg_axialLyapMatrix_posDef_iff`, `erratum_axialLyapMatrix_not_negDef_under_paper_bound` |
| Section 4.1 (Active synchronization, Theorem 4.1) | [`Synchronization.lean`](Papers/arxiv_2301_03557/Synchronization.lean) | `active_error_derivs`, `hasDerivAt_activeLyap`, `active_sync_global_exp_stable`, `active_sync_of_bounded_prey`, `active_sync_witness` |
| Section 4.2 (Adaptive synchronization, Theorem 4.2) | [`Synchronization.lean`](Papers/arxiv_2301_03557/Synchronization.lean) | `adaptive_error_derivs`, `hasDerivAt_adaptiveLyap`, `adaptive_sync_global_asymptotic_stability`, `adaptive_sync_witness`, `erratum_printed_adaptive_update_diverges`, `erratum_repaired_adaptive_not_always_exponential` |

## Building

```bash
lake build
```
