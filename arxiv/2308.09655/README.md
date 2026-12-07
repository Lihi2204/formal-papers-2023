# Formalization of *Oscillatory Networks: Insights from Piecewise-Linear Modeling*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following statement discrepancies were identified while formalizing the compiled source
`SIAMRevMaintex-arxiv.tex` (`arXiv:2308.09655`, SIAM Review,
2024). Each item is accompanied by a compiling Lean counterexample inside
`Papers.arxiv_2308_09655` together with the amended statement.

### 1. Sign of the nonzero global-coupling Laplacian eigenvalue (Section 4, line 821)

- **Compiled source**: Using $[\mathcal{L}]_{ij} = -w_{ij} + \delta_{ij}\sum_{k=1}^N w_{ik}$
  (Section 4, graph Laplacian definition, line 815) with $w_{ij} = 1/N$, line 821 states that $\mathcal{L}$ has one
  $0$ eigenvalue and $(N - 1)$ degenerate eigenvalues at $-1$.
- **Discrepancy and repair**: Since $\mathcal{L} = I_N - \frac{1}{N}\mathbf{1}\mathbf{1}^\top$,
  every zero-sum vector ($\sum_j u_j = 0$) satisfies $\mathcal{L} u = +u$, so for every $N \ge 2$
  the eigenvalues of $\mathcal{L}$ are $0$ and $+1$, never $-1$
  (`global_laplacian_transverse_eigval_pos_one` and `global_laplacian_eigenvalue_iff` in
  `PhaseNetworks.lean`). Because the synchronous Jacobian is
  $\widehat{H}(\varphi_0) = -\sigma H'(0)\mathcal{L}$
  (`phaseLockJacobian_sync_eq_neg_smul_outLaplacian`), the linear stability criterion
  $\sigma H'(0) > 0$ on line 822 remains valid.
- **Counterexamples**: `erratum_global_laplacian_not_neg_one` ($N \ge 2$) and
  `erratum_global_laplacian_two_not_neg_one` ($N = 2$) in `PhaseNetworks.lean`.

### 2. Factor of $2\pi$ in the biharmonic stability boundary $r_c$ (Section 4.1, lines 884 & 915)

- **Compiled source**: For $H(\theta) = -\sin(\theta - 2\pi a) + r\sin(2\theta)$
  (Section 4.1, biharmonic interaction equation, line 880), lines 884 and 915 write that $H'(0) = 0$ yields
  $r_c = \cos(a) / 2$.
- **Discrepancy and repair**: Since $H'(0) = -\cos(2\pi a) + 2r$, the boundary $H'(0) = 0$
  occurs at $r_c = \cos(2\pi a) / 2$ (`biharmonicH_deriv_zero_iff` and
  `biharmonicH_sync_stable_iff` in `PhaseNetworks.lean`).
- **Counterexamples**: `erratum_biharmonic_critical_r_ne_zero` ($a = 1/2$, $r = \cos(1/2)/2$, giving
  $H'(0) = 1 + \cos(1/2) > 1$) and `erratum_biharmonic_fig6_deriv_pos` ($a = 1/10$,
  $r = \cos(1/10)/2$, giving $H'(0) = \cos(1/10) - \cos(\pi/5) > 0$) in `PhaseNetworks.lean`.

### 3. Implicit $\sigma > 0$ sign hypothesis in synchronous phase–amplitude stability (Section 5, lines 1075 & 1128–1129)

- **Compiled source**: Section 5 assumes $|\sigma| \ll 1$ (line 1075) and states on lines
  1128–1129 that the synchronous solution is linearly stable when $\kappa < 0$,
  $\kappa < 2\sigma(H_1'(0) + H_6(0))$, and
  $H_1'(0)(\kappa - 2\sigma H_6(0)) + 2\sigma H_3(0) H_4'(0) < 0$.
- **Discrepancy and repair**: The third inequality arises by dividing $2\sigma$ out of the
  quadratic constant term
  $-2\sigma\bigl(H_1'(0)(\kappa - 2\sigma H_6(0)) + 2\sigma H_3(0) H_4'(0)\bigr) > 0$. For
  $\sigma > 0$ the stated inequalities are equivalent to Hurwitz stability
  (`isHurwitzStable_phaseAmpSyncJacobian_iff_of_pos`), whereas for general $\sigma \in \mathbb{R}$
  the sharp criterion retains $\sigma$ (`isHurwitzStable_phaseAmpSyncJacobian_iff` in
  `PhaseAmplitudeNetworks.lean`).
- **Counterexample**: `erratum_phaseAmp_stability_neg_sigma` in `PhaseAmplitudeNetworks.lean`
  constructs smooth $2\pi$-periodic waveforms realizing $H_1(\chi) = \sin\chi$ and
  $H_2 = \dots = H_6 = 0$ with $\kappa = -3 < 0$ and $\sigma = -1/10$ ($|\sigma| = 1/10$), where
  all three stated inequalities hold yet `phaseAmpSyncJacobian (-3) (-1/10) 1 0 0 0` has positive
  real eigenvalue $1/5 > 0$.

### 4. Transverse dimension count after merging two clusters (Section 6.4, line 1502)

- **Compiled source**: Merging two clusters in an $M$-cluster state of $N$ $m$-dimensional
  oscillators ($2 \le M \le N$) gives $m(M - 1)$ longitudinal Floquet exponents, and line 1502
  writes that there are $m(M + 1)$ transverse Floquet exponents.
- **Discrepancy and repair**: Because the longitudinal and transverse subspaces partition
  $\mathbb{R}^{mN}$, the transverse dimension is $m(N - M + 1)$
  (`finrank_equitableClusterSubspace` and `merged_cluster_transverse_dim` in
  `MsfAndClusters.lean`).
- **Counterexample**: `erratum_merged_cluster_transverse_dim_fiveNode` in `MsfAndClusters.lean`
  verifies for the 5-node planar oscillator example ($N = 5, M = 3, m = 2$, merged into the
  2-cluster equitable partition `fiveNodeCluster`) that the transverse subspace has dimension
  $2(5 - 3 + 1) = 6 \neq 8 = 2(3 + 1)$.

### 5. Single-cluster 4D saltation operator in synchronization-manifold monodromy (Section 6.4, line 1553)

- **Compiled source**: In the 4D two-cluster synchronization-manifold monodromy $\Psi_s$ on
  line 1549, line 1553 writes the saltation matrices as $S_{ij} = P_i \otimes S_i(T_{i,j})$ where
  $P_1 = \mathrm{diag}(1,0)$ and $P_2 = \mathrm{diag}(0,1)$.
- **Discrepancy and repair**: Multiplying by $P_i \otimes S_i$ annihilates the non-switching
  cluster block, making $S_{ij}$ singular even when $S_i = I_2$ (as in the continuous absolute
  model). The non-switching cluster must carry the identity matrix, giving
  $S_{1j} = P_1 \otimes S_1(T_{1,j}) + P_2 \otimes I_2$ and
  $S_{2j} = P_1 \otimes I_2 + P_2 \otimes S_2(T_{2,j})$ (`fiveNodeSyncSaltation1`,
  `fiveNodeSyncSaltation2`, and their identity/determinant lemmas in `MsfAndClusters.lean`).
- **Counterexample**: `erratum_fiveNode_saltation_singular` in `MsfAndClusters.lean` shows for
  the 5-node absolute PWL network (`absoluteA1`, `absoluteA2`, `absoluteField1`, `absoluteField2`,
  `DH = Matrix.single 0 0 1`) that continuity at $v = a$ gives $S_1 = S_2 = I_2$, yet
  $(P_1 \otimes S_1).\det = 0$, $P_1 \otimes S_1 \neq I_4$, and the literal 4-event
  synchronization monodromy has determinant $0$, whereas `fiveNodeSyncSaltation1` and
  `fiveNodeSyncSaltation2` produce a nonsingular monodromy.

### 6. Coupling sign between second-order and first-order Franklin-bell equations (Section 6.8, lines 2013 vs. 2024)

- **Compiled source**: Line 2013 (Section 6.8, second-order Franklin-bell network ODE) writes
  $\ddot{u}_n + \gamma_1 \dot{u}_n + \gamma_2 u_n + \sigma \sum_{m=1}^N w_{nm}(u_m - u_n) =
  \mathrm{sgn}(\dot{u}_n) f$, whereas line 2024 (Section 6.8, first-order state-space network ODE) writes
  $\dot{x}_n = F(x_n) + \sigma \sum_{m=1}^N w_{nm}[\mathcal{H}(x_m) - \mathcal{H}(x_n)]$ with
  $\mathcal{H}(u, v) = [0, u]^\top$ (matching the graph-Laplacian form on line 2044).
- **Discrepancy and repair**: Expanding the first-order system yields
  $\ddot{u}_n + \gamma_1 \dot{u}_n + \gamma_2 u_n - \sigma \sum_{m=1}^N w_{nm}(u_m - u_n) =
  \mathrm{sgn}(\dot{u}_n) f$, which is proved equivalent to `franklinBellNetworkRHS` in
  `franklinBell_firstOrder_iff` (`ImpactingAndHerdApps.lean`).
- **Counterexample**: `erratum_franklinBell_secondOrder_sign` in `ImpactingAndHerdApps.lean`
  exhibits the $C^2$ trajectory $u(t) = [t + t^2/2, 1 + t - t^2]^\top$,
  $v(t) = [1 + t, 1 - 2t]^\top$ ($\dot{u} = v$ everywhere) with positive velocity
  $\dot{u}_n(0) = v_n(0) = 1 > 0$ (active forcing $f = 1$, coupling $\sigma = 1$) solving
  `franklinBellNetworkRHS` for both nodes at $t = 0$ while violating the literal sign of line
  2013 ($3 \neq 1$ at $n = 0$).

### 7. Wrap-around Kronecker-delta subscripts in the Franklin-bell ring adjacency matrix (Section 6.8, line 2066)

- **Compiled source**: Line 2066 (Section 6.8, ring-connectivity adjacency formula) writes
  $w_{nm} = c_n(\delta_{n, m-1} + \delta_{N-n+1, 1}) + c_{n-1}\delta_{n, m+1} +
  c_N\delta_{1, N-m+1}$ for $n, m \in \{1, \dots, N\}$.
- **Discrepancy and repair**: Omitting $m$ and $n$ in the two wrap-around Kronecker deltas gives
  $\delta_{N-n+1, 1} = \delta_{n, N}$ and $\delta_{1, N-m+1} = \delta_{m, N}$ instead of
  $\delta_{N-n+m, 1}$ and $\delta_{1, N-m+n}$, adding $c_n$ across the entire $N$-th row, $c_N$
  down the entire $N$-th column, and a diagonal self-loop $2c_N$ at $(N, N)$. The intended
  nearest-neighbor ring matrix `franklinBellRingAdj` (`franklinBellRingAdj_apply_finAdd`, symmetric
  for $N \ge 3$ by `isSymm_franklinBellRingAdj`) couples only $m \equiv n \pm 1 \pmod N$.
- **Counterexample**: `erratum_franklinBell_ringconnectivity` in `ImpactingAndHerdApps.lean`
  verifies for $N = 4$ and $c \equiv 1$ that `franklinBellRingAdjLiteral c` is symmetric yet has
  off-ring entry $w^{\mathrm{lit}}_{4,2} = 1 \neq 0$ and diagonal entry $w^{\mathrm{lit}}_{4,4} =
  2 \neq 0$.

### 8. Fourier-coefficient index signs in the period-averaged phase interaction (Section 4, line 797)

- **Compiled source**: Under $H(\theta) = \frac{1}{T}\int_0^T \mathcal{Z}(t) \cdot
  G\bigl(x^\gamma(t), x^\gamma(t + \theta/\omega)\bigr)\,\mathrm{d}t$ (Section 4, averaged phase-dynamics equation,
  line 793) and $H(\theta) = \sum_{n \in \mathbb{Z}} H_n \mathrm{e}^{\mathrm{i} n \theta}$, line
  797 writes $H_n = \mathcal{Z}_n \cdot G_{-n}$.
- **Discrepancy and repair**: Cross-correlation with argument shift $+ \theta / \omega$ yields
  $H_n = \mathcal{Z}_{-n} \cdot G_n$ (matching Section 4.2 line 1021, where
  $H_n = T^{-1}\mathcal{Z}^v_{-n}\hat{\eta}(n/T)$), formalized for separable Hadamard coupling in
  `fourierCoeff_phaseInteractionFn_separable` and for diffusive voltage coupling ($n \neq 0$) in
  `fourierCoeff_phaseInteractionFn_voltageDiff` (`PhaseFourierAndSynapses.lean`).
- **Counterexample**: `erratum_fourierCoeff_phaseInteractionFn_index_sign` in
  `PhaseFourierAndSynapses.lean` takes $m = 1$, $T = 2\pi$, $\mathcal{Z}(t) = [\cos t]$, and
  $x^\gamma(t) = [\sin t]$ at mode $n = 1$, showing $H_1 = -\mathrm{i}/4 = \mathcal{Z}^v_{-1} v_1
  \neq +\mathrm{i}/4 = \mathcal{Z}^v_1 v_{-1}$ for both separable coupling and `voltageDiffG 0`.

### 9. Factor of $2\pi$ in the continuum splay-state eigenvalue limit (Section 4, line 825)

- **Compiled source**: Under standing $\theta_i \in [0, 2\pi)$ (line 782),
  $H(\theta) = \sum_{n \in \mathbb{Z}} H_n \mathrm{e}^{\mathrm{i} n \theta}$ (line 797), and the
  splay state $\phi_i = 2\pi i / N$ (line 823), line 825 states that as $N \to \infty$ the splay
  Jacobian eigenvalues satisfy $\lambda_n = -2\pi \mathrm{i} n \sigma H_{-n}$.
- **Discrepancy and repair**: Mixing unit-period $[0, 1)$ normalization into the $[0, 2\pi)$ phase
  convention introduces an extra factor of $2\pi$; the exact $N \to \infty$ limit on $[0, 2\pi)$ is
  $\lambda_n = -\mathrm{i} n \sigma H_{-n}$ (`splayContinuumEigval_integral_eq` and
  `tendsto_splay_jacobian_eigval_atTop` in `PhaseNetworks.lean`).
- **Counterexample**: `erratum_splay_continuum_eigval_two_pi` in `PhaseNetworks.lean` shows for
  $H(\theta) = \sin\theta$, $\sigma = 1$, and $n = 1$ ($H_{-1} = \mathrm{i}/2$) that the finite-$N$
  splay Jacobian eigenvalues converge as $N \to \infty$ to $1/2 = -\mathrm{i} \cdot 1 \cdot 1
  \cdot H_{-1}$, whereas $-2\pi \mathrm{i} \cdot 1 \cdot 1 \cdot H_{-1} = \pi \neq 1/2$.

### 10. Factor of $2\pi$ in the diffusive voltage-coupling Fourier exponent (Section 4, line 827)

- **Compiled source**: For $G(x_i, x_j) = v_j - v_i$ on $\theta \in [0, 2\pi)$, line 827 writes
  $H(\theta) = \sum_{n \in \mathbb{Z}} \mathcal{Z}^v_n v_{-n} [\mathrm{e}^{-2\pi \mathrm{i} n
  \theta} - 1]$.
- **Discrepancy and repair**: The factor $\mathrm{e}^{-2\pi \mathrm{i} n \theta} - 1$ is
  $1$-periodic rather than $2\pi$-periodic and vanishes at every integer $\theta$; the exact
  $2\pi$-periodic series is $H(\theta) = \sum_{n \in \mathbb{Z}} \mathcal{Z}^v_n v_{-n}
  (\mathrm{e}^{-\mathrm{i} n \theta} - 1)$ (`hasSum_phaseInteractionFn_voltageDiff` in
  `PhaseFourierAndSynapses.lean`).
- **Counterexample**: `erratum_phaseInteractionFn_voltageDiff_two_pi_exp` in
  `PhaseFourierAndSynapses.lean` evaluates $m = 1$, $T = 2\pi$, $\mathcal{Z}(t) = [\cos t]$,
  $x^\gamma(t) = [\sin t]$ at $\theta = 1 \in [0, 2\pi)$, where every literal
  $\mathrm{e}^{-2\pi \mathrm{i} n \cdot 1} - 1$ summand is $0$ (summing to $0$) while
  $H(1) = \frac{1}{2}\sin 1 \neq 0$.

### 11. Diffusive coupling sign between network and modal cardiac CRU equations (Section 6.7, lines 1922 vs. 1939)

- **Compiled source**: Line 1922 (Section 6.7, general coupled CRU network equation) writes the coupled CRU network as
  $\dot{x} = A x + F(t) + (\mathcal{L} \otimes H) x$, whereas line 1939
  (Section 6.7, modal variational components) and line 1952 (Section 6.7, cardiac monodromy formula) write the decoupled
  modal variational equation and monodromy with $A_i - \lambda_l H$ for eigenvalues $\lambda_l$ of
  $\mathcal{L}$.
- **Discrepancy and repair**: Linearizing $+\mathcal{L} \otimes H$ around $\mathbf{1}_N \otimes
  s(t)$ produces modal blocks $A_i + \lambda_l H$; matching the modal variational components (line 1939) and
  Section 6.1's $-\sigma \mathcal{L}$ convention requires $-\mathcal{L} \otimes H$
  (`cardiacNetworkGeneralRHS`, `cardiacSyncPieceRHS`, `cardiac_variational_modal_decoupling`, and
  `cardiacNetworkGeneralRHS_neg_H` in `NeuralCardiacApps.lean`).
- **Counterexample**: `erratum_cardiac_general_network_sign` in `NeuralCardiacApps.lean` shows for
  two reciprocally coupled 5D CRUs ($\lambda_1 = 2$, $A_i = -I_5$, $H = E_{0,0}$) that literal
  `cardiacSyncPieceRHSLiteral` ($+\mathcal{L} \otimes H$) decouples on the transverse mode $l = 1$
  to $A_i + 2H$ with unstable $(0,0)$ entry $+1 > 0$, whereas $A_i - 2H$ has $(0,0)$ entry $-3$.

### 12. Strict versus non-strict box-containment boundary in the single-cow cycle (Section 6.9, lines 2148–2149)

- **Compiled source**: To ensure strict interior box bounds $\delta < w(0; \mathcal{E}) < 1$,
  $\delta < v(T_1; \mathcal{E}) < 1$, and $\delta < v(T_2; \mathcal{R}) < 1$, lines 2148–2149
  write $(\alpha_2/\alpha_1)\cdot(\beta_2/\beta_1) > 1$ together with the non-strict inequality
  $\alpha_1^{-1} + \alpha_2^{-1} \ge \beta_1^{-1} + \beta_2^{-1}$ when $\beta_1 < \alpha_2$.
- **Discrepancy and repair**: At equality $\alpha_1^{-1} + \alpha_2^{-1} = \beta_1^{-1} +
  \beta_2^{-1}$, $v(T_1; \mathcal{E}) = \delta$ hits the box corner $(\delta, 1)$ (where line 2126
  excludes corner intersections); strict interior containment requires strict inequality
  $\beta_1^{-1} + \beta_2^{-1} < \alpha_1^{-1} + \alpha_2^{-1}$ when $\beta_1 < \alpha_2$
  (`cow_ers_box_bounds_iff`, alongside `cow_ers_weak_box_bounds_iff` for $\delta \le
  v(T_1; \mathcal{E})$ in `ImpactingAndHerdApps.lean`).
- **Counterexample**: `erratum_cow_ers_box_bounds_eq_corner` in `ImpactingAndHerdApps.lean`
  verifies at $\delta = 1/2$, $\alpha_1 = 1$, $\alpha_2 = 2$, $\beta_1 = 4/5$, and $\beta_2 = 4$
  that $(\alpha_2/\alpha_1)(\beta_2/\beta_1) = 10 > 1$, $\beta_1 < \alpha_2$, and
  $\beta_1^{-1} + \beta_2^{-1} = 3/2 \le \alpha_1^{-1} + \alpha_2^{-1}$ all hold, yet
  $v(T_1; \mathcal{E}) = 1/2 = \delta$.

## Source & Attribution

- **Title**: *Oscillatory Networks: Insights from Piecewise-Linear Modeling*
- **Author(s)**: Stephen Coombes, Mustafa Sayli, Rüdiger Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai
- **Copyright**: Copyright © 2024 Stephen Coombes, Mustafa Sayli, Rüdiger Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.09655v1 (`arXiv:2308.09655v1`); DOI: https://doi.org/10.1137/22m1534365; SIAM Review
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2308_09655` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no
assumed open conjectures.

The formalization covers all analytical mathematical models, reductions, differential identities,
saltation operators, Floquet exponent formulas, phase and phase–amplitude expansions, Hurwitz
stability criteria, nonsmooth master stability function (MSF) block-diagonalizations, graph
spectra, cluster synchronization reductions, and network application derivations across Sections
2–6 and Appendices A–E of the compiled LaTeX source
(`SIAMRevMaintex-arxiv.tex`). Numerical ODE/root-finding
simulations and empirical human-connectome data plots in the figures are outside the analytical
scope. Twelve minor formula, sign, and boundary discrepancies identified in the compiled source are
documented with counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2308_09655`](Papers/arxiv_2308_09655/) | Root export | Re-exports all eight paper modules |
| [`PwlModels`](Papers/arxiv_2308_09655/PwlModels.lean) | Section 2, Appendices A–C | Two-zone PWL orbits, Filippov convexification, five planar PWL models (including 4-piece PWL Morris–Lecar), Fréchet saltation proof, planar Floquet exponents |
| [`IsochronsIsostables`](Papers/arxiv_2308_09655/IsochronsIsostables.lean) | Section 3, Appendix D | Adjoint iPRC/iIRC equations, saltation jump conservation, second-order $\mathcal{B}(t)/\mathcal{C}(t)$ normalizations and jump laws |
| [`PhaseNetworks`](Papers/arxiv_2308_09655/PhaseNetworks.lean) | Section 4 | Weakly coupled phase networks, splay relative equilibrium and continuum limit, biharmonic structure–function coherence, dead zones, continuous 3-piece McKean model |
| [`PhaseFourierAndSynapses`](Papers/arxiv_2308_09655/PhaseFourierAndSynapses.lean) | Section 4 | Fourier expansions of period-averaged phase interactions via `fourierCoeffOn` and causal $\alpha$-synapse filtering |
| [`PhaseAmplitudeNetworks`](Papers/arxiv_2308_09655/PhaseAmplitudeNetworks.lean) | Section 5, Appendix E | Six bivariate/averaged phase–amplitude interaction functions, 3D $(\chi, \psi_1, \psi_2)$ system, Hurwitz criteria, restabilization |
| [`MsfAndClusters`](Papers/arxiv_2308_09655/MsfAndClusters.lean) | Sections 6.1–6.4 | Nonsmooth MSF decoupling, 2-node reciprocal benchmark, global/star/circulant spectra, symmetries, equitable partitions, 5-node cluster stability |
| [`NeuralCardiacApps`](Papers/arxiv_2308_09655/NeuralCardiacApps.lean) | Sections 6.5–6.7 | Spiking planar IF neural networks, Wilson–Cowan neural-mass rings, subcellular cardiac calcium alternans |
| [`ImpactingAndHerdApps`](Papers/arxiv_2308_09655/ImpactingAndHerdApps.lean) | Sections 6.8–6.9 | Franklin-bell impacting networks and coordination in cow herds |

## Shared Upstream Foundations

General mathematical infrastructure is imported from `Mathlib`, `TauCeti`, and `PaperLib`
(`PaperLib.Dynamics.PiecewiseLinear.{Saltation,MasterStability}`,
`PaperLib.Dynamics.PhaseReduction.{Isochrons,PeriodicAverage,PhaseLocking}`,
`PaperLib.Analysis.ODE.{Filippov,PlanarStability,RouthHurwitz}`,
`PaperLib.LinearAlgebra.Matrix.EquitablePartition`,
`PaperLib.Combinatorics.VertexSpan.Metric`,
`TauCeti.Analysis.Normed.Algebra.MatrixExponential`,
`TauCeti.Analysis.Fourier.FourierCoeffOn`, and
`TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn`).
