# Insights into Oscillator Network Dynamics Using a Phase-Isostable Framework

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results of Rachel Nicks, Robert Allen, and Stephen Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical formula discrepancies identified in the compiled LaTeX source
`PINetworks.tex` of Rachel Nicks, Robert Allen, and Stephen Coombes,
*Insights into oscillator network dynamics using a phase-isostable framework*
(`arXiv:2310.02725v1`), together with compiling Lean 4 counterexamples on genuine oscillator and
network configurations satisfying the standing assumptions of each section and the corresponding
amended statements.

---

### 1. Intercluster Jacobian Coefficient $b_i^{(3)}$ for Balanced Cluster States

- **Source location**: Section 3.1.3 (*Balanced cluster states in globally coupled networks*),
  `PINetworks.tex` line 465 (`arXiv:2310.02725v1`).
- **Note**: In the inline definition of the intercluster block-circulant coefficients for a
  balanced $M$-cluster state ($N = Mm$), $b_i^{(3)}$ is written as
  $\frac{1}{N}[H_4'(2\pi i/M) + \Psi(H_5'(2\pi i/M) + H_5'(2\pi i/M))]$, repeating $H_5'$ in place
  of $H_6'$. Differentiating the isostable equation with respect to $\theta_j$ in a distinct
  cluster evaluates $\xi_{ij}^\psi(\Phi, \Psi) = H_4'(\Phi_j - \Phi_i) + \Psi(H_5'(\Phi_j - \Phi_i)
  + H_6'(\Phi_j - \Phi_i))$, so the coefficient multiplying $\Psi$ is $H_5'(2\pi i/M) +
  H_6'(2\pi i/M)$ (analogous to $H_2' + H_3'$ in $b_i^{(1)}$ on line 463).
- **Lean counterexample**: `Papers.arxiv_2310_02725.counterexample_balanced_b3_typo` in
  `Papers/arxiv-2310.02725/BalancedClusters.lean` instantiates a $4$-cluster balanced state of
  $N = 8$ ($M = 4, m = 2$) Stuart–Landau / MF-CGLE oscillators with $\omega = 1 > 0$,
  $\kappa = -2 < 0$, $\varepsilon = 1/2 > 0$, and smooth $2\pi$-periodic interaction functions
  $H_1(\chi) = \sin\chi$, $H_2(\chi) = 0$, $H_3(\chi) = \sin\chi$, $H_4(\chi) = \cos\chi - 1$,
  $H_5(\chi) = -1$, $H_6(\chi) = \cos\chi$, for which $H_5'(\pi/2) = 0$ while $H_6'(\pi/2) = -1$,
  so the $H_5' + H_5'$ expression disagrees with the true Jacobian block entry at cluster lag
  $i = 1$.
- **Formalized statement**: `Papers.arxiv_2310_02725.balancedB3` and
  `Papers.arxiv_2310_02725.jacBlock3_balanced` in
  `Papers/arxiv-2310.02725/BalancedClusters.lean`.

---

### 2. Swapped Entries $s_3^A$ and $s_1^B$ in Two-Cluster Matrices $\mathcal{S}^A$ and $\mathcal{S}^B$

- **Source location**: Appendix B.2 (*Two-cluster states*),
  `PINetworks.tex` lines 979–980 (`arXiv:2310.02725v1`).
- **Note**: The component formulas for the $2 \times 2$ intracluster stability matrices
  $\mathcal{S}^A$ and $\mathcal{S}^B$ list $s_3^A = -N_A c_1 - N_B d_1$ (line 979) and
  $s_1^B = -N_A a_3 - N_B b_3$ (line 980). In the Jacobian blocks $\mathcal{H}^{(3)}$ ($p = 3$,
  cluster $A$ diagonal) and $\mathcal{H}^{(1)}$ ($p = 1$, cluster $B$ diagonal), the row-sum
  diagonal terms are $s_3^A = -N_A a_3 - N_B b_3$ (from $a_3, b_3$, which are entries $(2, 1)$ of
  $\mathcal{A}, \mathcal{B}$) and $s_1^B = -N_A c_1 - N_B d_1$ (from $c_1, d_1$, which are entries
  $(1, 1)$ of $\mathcal{C}, \mathcal{D}$).
- **Lean counterexample**: `Papers.arxiv_2310_02725.counterexample_twoCluster_SA_SB_swap` in
  `Papers/arxiv-2310.02725/TwoClusterStability.lean` constructs an unbalanced two-cluster
  phase-locked equilibrium with $N_A = 2, N_B = 4$ ($N = 6$), $\omega = 1 > 0$, $\kappa = -1 < 0$,
  $\varepsilon = 1 > 0$, $\Omega = 8/3$, $\chi = \pi/2$, $\Psi_A = 1/3$, $\Psi_B = 2/3$, and smooth
  $2\pi$-periodic interaction functions, showing that swapping $s_3^A$ and $s_1^B$ alters both
  entries and reverses the sign of $\det(\mathcal{S}^A)$ ($11/3 > 0$ vs. $-7/3 < 0$).
- **Formalized statement**: `Papers.arxiv_2310_02725.twoClusterSA`,
  `Papers.arxiv_2310_02725.twoClusterSB`,
  `Papers.arxiv_2310_02725.twoClusterJacBlock1_eq`, and
  `Papers.arxiv_2310_02725.twoClusterJacBlock3_eq` in
  `Papers/arxiv-2310.02725/TwoClusterJacobian.lean`.

---

### 3. Off-Diagonal Cluster-Size Weights in the $4 \times 4$ Intercluster Matrix $\mathcal{J}_M$

- **Source location**: Section 3.2 (*Two-cluster states in globally coupled networks*,
  $\mathcal{J}_M$ definition), `PINetworks.tex` line 541 vs. Appendix B.2 (intercluster Woodbury
  reduction for $\mathcal{J}_M$), `PINetworks.tex` line 1003 (`arXiv:2310.02725v1`).
- **Note**: The Section 3.2 equation for $\mathcal{J}_M$ writes
  $\mathcal{J}_M = \begin{bmatrix} \mathcal{S}^A + N_A \mathcal{A} & N_A \mathcal{B} \\
  N_B \mathcal{C} & \mathcal{S}^B + N_B \mathcal{D} \end{bmatrix}$, whereas the Woodbury reduction
  in Appendix B.2 gives off-diagonal blocks $N_B \mathcal{B}$ and
  $N_A \mathcal{C}$ because cluster $A$ receives $N_B$ identical inputs from cluster $B$ and
  cluster $B$ receives $N_A$ identical inputs from cluster $A$. For $N_A \ne N_B$, using
  $N_A \mathcal{B}$ and $N_B \mathcal{C}$ breaks the rotational zero mode $(1, 0, 1, 0)^T \in
  \ker(\mathcal{J}_M)$.
- **Lean counterexample**: `Papers.arxiv_2310_02725.counterexample_twoCluster_JM_eq34_swap` in
  `Papers/arxiv-2310.02725/TwoClusterStability.lean` verifies on the $N_A = 2, N_B = 4$
  two-cluster equilibrium ($\omega = 1, \kappa = -1, \varepsilon = 1, \chi = \pi/2$) that the
  matrix with off-diagonal blocks $N_A \mathcal{B}, N_B \mathcal{C}$ differs from $\mathcal{J}_M$,
  does not annihilate $(1, 0, 1, 0)^T$, and (when paired with lines 979–980) has nonzero
  determinant.
- **Formalized statement**: `Papers.arxiv_2310_02725.twoClusterJM` and
  `Papers.arxiv_2310_02725.det_twoClusterJacobian_sub_smul_one` in
  `Papers/arxiv-2310.02725/TwoClusterJacobian.lean`.

---

### 4. Relative Sign of the First and Third Columns of $\mathcal{J}_M$

- **Source location**: Appendix B.2 (*Two-cluster states*), `PINetworks.tex` line 1007
  (`arXiv:2310.02725v1`).
- **Note**: Explaining the zero eigenvalue of $\mathcal{J}_M$, line 1007 states that the
  first and third columns of $\mathcal{J}_M$ are identical. From the Appendix B.2 Woodbury
  reduction for $\mathcal{J}_M$ (with the
  repaired $\mathcal{S}^A, \mathcal{S}^B$), the first column is $(-N_B b_1,\, -N_B b_3,\, N_A c_1,\,
  N_A c_3)^T$ and the third column is $(N_B b_1,\, N_B b_3,\, -N_A c_1,\, -N_A c_3)^T$: their sum
  is zero, so column $1$ is the negative of column $3$, corresponding to the uniform phase-shift
  eigenvector $(1, 0, 1, 0)^T$.
- **Lean counterexample**: `Papers.arxiv_2310_02725.counterexample_twoCluster_JM_cols_neg` in
  `Papers/arxiv-2310.02725/TwoClusterStability.lean` exhibits nonzero opposite entries in columns
  $1$ and $3$ of $\mathcal{J}_M$ on the $N_A = 2, N_B = 4$ unbalanced two-cluster equilibrium.
- **Formalized statement**: `Papers.arxiv_2310_02725.twoClusterJM_col_sum_eq_zero`,
  `Papers.arxiv_2310_02725.twoClusterJM_mulVec_rotational`, and
  `Papers.arxiv_2310_02725.det_twoClusterJM_eq_zero` in
  `Papers/arxiv-2310.02725/TwoClusterStability.lean`.

---

### 5. Subscript in the Third-Order MF-CGLE Antisynchrony Boundary ($N = 2$)

- **Source location**: Subsection 4.1.2 (*The higher-order phase reduction*), `PINetworks.tex`
  line 666 (`arXiv:2310.02725v1`).
- **Note**: The quadratic equation characterizing the marginal linear stability value
  $\epsilon_{a,3}$ for the $N = 2$ antisynchronous state in the third-order phase reduction is
  printed as $\epsilon_{a,3}^2 (1 + c_2^2) c_1^2 (c_1 c_2 - 3) - 2 \epsilon_{0,3} (1 + c_2^2) c_1^2
  + 4(1 + c_1 c_2) = 0$, with the $N \ge 3$ splay subscript $\epsilon_{0,3}$ in the middle linear
  term instead of $\epsilon_{a,3}$. Evaluating $\operatorname{Re}(\lambda_1) = 0$ at $N = 2$ yields
  the quadratic equation in $\epsilon_{a,3}$ with middle term $-2 \epsilon_{a,3} (1 + c_2^2) c_1^2$.
- **Lean counterexample**:
  `Papers.arxiv_2310_02725.HigherOrder.counterexample_mfcgl_eps_a3_subscript_typo` in
  `Papers/arxiv-2310.02725/HigherOrderMFCGL.lean` evaluates the MF-CGLE at $c_1 = 2, c_2 = 1 > 0$,
  where the positive $N = 3$ splay boundary $\epsilon_{0,3} = (-2 + 2\sqrt{15})/7 > 0$ and the
  positive $N = 2$ antisynchrony boundary $\epsilon_{a,3} = (-2 + \sqrt{10})/2 > 0$ satisfy
  $\operatorname{Re}(\lambda_1) = 0$ for $N = 3$ and $N = 2$ respectively, while substituting
  $\epsilon_{0,3}$ into the linear term leaves the left-hand side of line 666 nonzero.
- **Formalized statement**: `Papers.arxiv_2310_02725.HigherOrder.mfcgl_eps_a3_iff` in
  `Papers/arxiv-2310.02725/HigherOrderMFCGL.lean`.

---

### 6. Conjugate Fourier Mode $q = -1$ ($q = N - 1$) in Appendix D Splay Formulas

- **Source location**: Appendix D (*Splay state stability in the MF-CGLE*, formulas for
  $\lambda_q^{(1)}$–$\lambda_q^{(4)}$), `PINetworks.tex` lines 1073–1077 (`arXiv:2310.02725v1`).
- **Note**: Because the MF-CGLE interaction functions $H_1, \ldots, H_6$ are first-harmonic
  trigonometric polynomials containing both $e^{i\chi}$ and $e^{-i\chi}$, their non-constant
  Fourier coefficients $(H_k)_{-q}$ are nonzero for both $q = 1$ and $q = -1$ (corresponding to
  $q = 1$ and $q = N - 1$ for finite $N \ge 3$). The piecewise formulas for
  $\lambda_q^{(1)}$–$\lambda_q^{(4)}$ list only the $q = 1$ branch and assign $0$
  (for $p = 1, 2, 3$) or $2(\epsilon - 1)$ (for $p = 4$) to all $q \ne 1$, omitting the conjugate
  mode $\Lambda_{-1} = \overline{\Lambda_1}$.
- **Lean counterexample**:
  `Papers.arxiv_2310_02725.MFCGL.counterexample_mfcglLambda1_neg_one_ne_zero` in
  `Papers/arxiv-2310.02725/MFCGLSplay.lean` evaluates the oscillatory MF-CGLE at $c_1 = 0$,
  $c_2 = 1 > 0$ ($\omega = 1 > 0, \kappa = -2 < 0$), and $\varepsilon = 1/2 \in (0, 1)$, proving
  $\lambda_{-1}^{(1)} \ne 0$.
- **Formalized statement**: `Papers.arxiv_2310_02725.MFCGL.mfcglPISplayMatrix_neg_one_eq_conj`,
  `Papers.arxiv_2310_02725.MFCGL.mfcglPISplayMatrix_trivial_mode`, and
  `Papers.arxiv_2310_02725.MFCGL.mfcglPISplayMatrixFinite_classification` in
  `Papers/arxiv-2310.02725/MFCGLSplay.lean`.

---

### 7. Distribution of the Purely Imaginary Hopf Pair $\pm i\sigma$ Across $\Lambda_1$ and $\Lambda_{-1}$

- **Source location**: Appendix D (*Splay state stability in the MF-CGLE*), `PINetworks.tex`
  lines 1078–1079 (`arXiv:2310.02725v1`).
- **Note**: Appendix D states that the single complex $2 \times 2$ matrix $\Lambda_1$ has a
  conjugate pair of purely imaginary eigenvalues $\mu = \pm i\sigma$ at the splay Hopf boundary.
  Because $\Lambda_1$ has complex entries with $\operatorname{tr}(\Lambda_1) = (3\epsilon - 2) +
  i \epsilon c_1$, whenever $3\epsilon - 2 \ne 0$ and $\sigma \ne 0$ the block $\Lambda_1$ cannot
  have both $+i\sigma$ and $-i\sigma$ as eigenvalues (their sum would have real part $0 \ne
  3\epsilon - 2$). Instead, $+i\sigma$ is an eigenvalue of $\Lambda_1$ and $-i\sigma$ is an
  eigenvalue of the conjugate block $\Lambda_{-1} = \overline{\Lambda_1}$, which together form the
  complex-conjugate Hopf pair of the real $2N \times 2N$ Jacobian $\mathcal{J}$ (yielded by the
  same quintic splay stability boundary in Section 4.1.1).
- **Lean counterexample**:
  `Papers.arxiv_2310_02725.MFCGL.mfcglPISplayMatrix_one_not_both_purely_imaginary` and
  `Papers.arxiv_2310_02725.MFCGL.counterexample_mfcglPISplayMatrix_one_hopf_locus` in
  `Papers/arxiv-2310.02725/MFCGLSplay.lean` (exhibiting an explicit point on the quintic Hopf
  locus with $c_2 = 3 > 0$, $\varepsilon = 1/3 \in (0, 1)$, and $\sigma \ne 0$ where $+i\sigma \in
  \operatorname{spec}(\Lambda_1)$, $-i\sigma \in \operatorname{spec}(\Lambda_{-1})$, and
  $-i\sigma \notin \operatorname{spec}(\Lambda_1)$).
- **Formalized statement**: `Papers.arxiv_2310_02725.MFCGL.mfcglPISplayMatrix_one_hopf_iff` and
  `Papers.arxiv_2310_02725.MFCGL.mfcglPISplayMatrix_neg_one_hopf_iff` in
  `Papers/arxiv-2310.02725/MFCGLSplay.lean`.

## Source & Attribution

- **Title**: *Insights into oscillator network dynamics using a phase-isostable framework*
- **Author(s)**: Rachel Nicks, Robert Allen, Stephen Coombes
- **Copyright**: Copyright © 2023 Rachel Nicks, Robert Allen, Stephen Coombes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.02725 (`arXiv:2310.02725v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical coverage**: Formalizes all analytical coordinate reductions, asymptotic Floquet/PRC/IRC
  hierarchies and normalizations, unaveraged and first-order averaged phase-isostable network
  equations, `1:1` phase-locked existence and linear-stability determinant factorizations (full
  synchrony, finite-$N$ and thermodynamic $N \to \infty$ splay states, balanced $M$-clusters, and
  unbalanced two-cluster states), slaved-isostable third-order phase reductions, exact and reduced
  linear stability boundaries for the globally diffusively coupled mean-field complex
  Ginzburg–Landau equation (MF-CGLE) including comparison with León and Pazó (2019) and tangency at
  $c_2 = \sqrt{3}$, and planar Morris–Lecar diffusive voltage coupling and self-intersection
  coordinate obstructions across Sections 2–5 and Appendices A–E of `arXiv:2310.02725v1`.
- **Empirical figures outside analytical scope**: Numerical bifurcation continuation diagrams
  computed via AUTO/XPPAUT and direct numerical ODE simulations in Subsections 4.1.3, 5.0.1, and
  5.0.2 (`Figures 1–11`) are empirical illustrations rather than analytical theorems; every
  analytical formula, stability boundary, and geometric obstruction referenced alongside those
  sections is formalized.

## Section-to-Module Mapping

| Paper Section (`arXiv:2310.02725v1`) | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Shared structures & operators (Secs. 2, 3, 5; App. E) | `Papers/arxiv-2310.02725/Defs.lean` | `coupledNetworkRHS`, `InteractionFunctions`, `averagedKernel`, `interactionH1`–`interactionH6`, `averagedInteractions`, `diffusive_averagedInteractions_zero`, `unaveragedPhaseRHS`, `unaveragedIsoRHS`, `averagedPhaseRHS`, `averagedIsoRHS`, `averagedNetworkRHS`, `IsPhaseLockedState`, `rowSum`, `graphLaplacian`, `globalCoupling`, `splayPhase`, `phaseFourierCoeff` (via `fourierCoeffOn`), `MorrisLecar.MorrisLecarNeuron`, `MorrisLecar.defaultNeuron` |
| Sec. 2: Phase & isostable network reductions | `Papers/arxiv-2310.02725/Foundations.lean` | `phaseIsoNetworkExact`, constructive Wilson `isostableLimit` & flow equivariance, bilinear conservation laws, off-cycle PRC/IRC adjoints `hasDerivAt_offCyclePRC` / `hasDerivAt_offCycleIRC`, rotating-frame period averaging, $O(\varepsilon^m)$ interaction count $m(m + 1)$, planar witness on `EuclideanSpace ℝ (Fin 2)` |
| App. A: Higher-order Floquet, PRC & IRC expansions | `Papers/arxiv-2310.02725/AdjointHierarchy.lean` | `ircNormalization_iff`, `prcNormalization_coeff`, `ircNormalization_coeff`, `prcHierarchy_balance_coeff`, `ircHierarchy_balance_coeff`, `compositionTuples`, multilinear power expansion, `alphaHierarchy` & `bHierarchyVec` via `iteratedFDeriv ℝ` |
| Sec. 2 & App. C: Quadratic coupling & $h_7, h_8, h_9$ | `Papers/arxiv-2310.02725/CouplingExpansion.lean` | `couplingQuadK1`, `couplingQuadK2`, `couplingQuadL`, `couplingQuad_expansion_eq`, `interactionH7`–`interactionH9`, `inner_couplingQuad_expansion` |
| Sec. 3 & App. B.1: General `1:1` phase-locked states | `Papers/arxiv-2310.02725/PhaseLockedExistence.lean` | `pVec`, `qVec`, `pMatrix`, `qMatrix`, `isPhaseLockedState_iff_matrix_eq`, `isPhaseLockedState_of_isUnit_qMatrix`, `const_iso_of_phaseLocked_of_isUnit_pMatrix`, `jacBlock1`–`jacBlock4`, `plJacobian`, `hasFDerivAt_averagedNetworkRHS`, `plJacobian_mulVec_rotational` |
| Sec. 3.1.1: Full synchrony | `Papers/arxiv-2310.02725/SynchronyStability.lean` | `syncReducedMatrix`, Kronecker Jacobians for constant and arbitrary row sums, `det_plJacobian_sync_global_sub_smul_one`, `sync_global_stability_iff`, phase-only & diffusive global stability criteria |
| Sec. 3.1.2: Finite-$N$ splay state | `Papers/arxiv-2310.02725/SplayFinite.lean` | `splayBeta`, `splayPsi`, `splayOmega`, `isPhaseLockedState_splay`, row-circulant Jacobian blocks, `splayModeMatrix`, `det_plJacobian_splay_sub_smul_one`, rotational $q = 0$ mode |
| Sec. 3.1.2: Large-$N$ splay limit | `Papers/arxiv-2310.02725/SplayThermodynamic.lean` | `phaseFourierCoeff_deriv_neg`, `tendsto_riemannSum_periodic`, `largeNSplayPsi`, `largeNSplayOmega`, `largeNSplayLambda1`–`largeNSplayLambda4`, `tendsto_splayPsi`, `tendsto_splayOmega`, `tendsto_splayLambda1`–`tendsto_splayLambda4`, `re_largeNSplayLambda1_zero` |
| Sec. 3.1.3: Balanced $M$-cluster states | `Papers/arxiv-2310.02725/BalancedClusters.lean` | `balancedPhase`, `balancedPsi`, `balancedOmega`, `isBalancedClusterPhaseLocked`, `IsPhaseLockedState` & `plJacobian` bridges, block-circulant Kronecker determinant factorization `det_balancedJacobian_sub_smul_one`, $m = 1$ splay & $M = 1$ synchrony specializations |
| Sec. 3.2 & App. B.2: Two-cluster Jacobian & determinant | `Papers/arxiv-2310.02725/TwoClusterJacobian.lean` | `IsTwoClusterExistence`, `IsPhaseLockedState` bridge, $2 \times 2$ solve for $(\Psi_A(\chi), \Psi_B(\chi))$ & $2\pi$-periodic scalar reduction `twoClusterChiResidual`, `twoClusterSA`, `twoClusterSB`, `twoClusterJM`, `plJacobian` bridge, `det_twoClusterJacobian_sub_smul_one` |
| Sec. 3.2 & App. B.2: Two-cluster stability & cubic | `Papers/arxiv-2310.02725/TwoClusterStability.lean` | `twoClusterJM_col_sum_eq_zero`, `twoClusterJM_mulVec_rotational`, `det_twoClusterJM_eq_zero`, `charpoly_twoClusterJM_eq_X_mul_cubic`, `twoCluster_stability_iff`, phase-only reduction |
| Sec. 4 & App. C: Slaved third-order phase reduction | `Papers/arxiv-2310.02725/HigherOrderPhase.lean` | `q1`–`q3`, `p1`, `p2`, general/periodic/shift-invariant integrating-factor ODEs `hasDerivAt_p1`, `hasDerivAt_p2`, `hasDerivAt_p1_of_periodic`, `hasDerivAt_p2_of_periodic`, `hbar1`–`hbar8`, `Hbar1`–`Hbar8`, `higherOrderPhaseRHS`, rotating-frame period averaging, global-coupling synchrony & splay Fréchet Jacobians and circulant eigenmodes |
| Sec. 4.1 & App. C: MF-CGLE higher-order kernels | `Papers/arxiv-2310.02725/HigherOrderMFCGLKernels.lean` | `mfcglZ0Vec`–`mfcglG2Vec`, `mfcglKernel1`–`mfcglKernel9`, inner-product bridges to `interactionH1`–`interactionH9`, closed-form `mfcglHbar1`–`mfcglHbar8` & bridges to `Hbar1`–`Hbar8` |
| Sec. 4.1.2: MF-CGLE higher-order stability boundaries | `Papers/arxiv-2310.02725/HigherOrderMFCGL.lean` | `mfcgl_syncStabilityCoeff_eq`, `mfcgl_eps_s2_iff`, `mfcgl_eps_s3_iff`, `leonPazoSyncQuad`, `mfcgl_splayCoeff_eq`, `mfcgl_splayEigenvalue_one_re`, `mfcgl_splayEigenvalue_mid_eq_zero`, `mfcgl_eps_02_iff`, `mfcgl_eps_03_iff`, `leonPazoSplayQuad`, `mfcgl_splay_c2_eq_one_factor`, `mfcgl_eps_a2_iff`, `mfcgl_eps_a3_iff` |
| Sec. 4.1: Full MF-CGLE & exact boundaries | `Papers/arxiv-2310.02725/MFCGLFull.lean` | `mfcglF`, `mfcglG`, complex equivalence, `coupledNetworkRHS` bridge, exact limit cycle / synchrony / splay solutions, `mfcglCorotatingRHS`, `hasFDerivAt_mfcglCorotatingRHS_sync`, `hasFDerivAt_mfcglCorotatingRHS_antisync`, `hasFDerivAt_mfcglCorotatingRHS_splay`, `mfcglFullSyncMatrix`, `mfcglFullAntisyncMatrix`, `mfcglFullSplayMatrix_hopf_iff` |
| Secs. 4.1 & 4.1.1: MF-CGLE response & PI synchrony | `Papers/arxiv-2310.02725/MFCGLResponse.lean` | `mfcglG1`, `mfcglG2`, `mfcglZ0`–`mfcglZ2`, `mfcglI0`–`mfcglI2`, `hasDerivAt_mfcglG1`/`G2`/`Z0`–`Z2`/`I0`–`I2` & normalizations, polar `mfcglIso`, `mfcglH1`–`mfcglH6`, `averagedInteractions` bridge, `mfcglPISyncMatrix_det_eq_full` ($\varepsilon_{s,PI} = \varepsilon_s$) |
| Secs. 4.1.1, 4.1.3 & App. D: MF-CGLE PI splay & tangency | `Papers/arxiv-2310.02725/MFCGLSplay.lean` | `mfcglSplayPsi`, `mfcglSplayOmega`, $r(\Psi) = \sqrt{1 - \varepsilon}$, $N = 2$ antisynchrony `mfcglPIAntisyncPoly`, `phaseFourierCoeff` modes, `splayModeMatrix` & `largeNSplayLambda` bridges, quintic Hopf boundary `mfcglPISplayMatrix_one_hopf_iff`, tangency at $c_2 = \sqrt{3}$ |
| App. E: Planar Morris–Lecar neuron model | `Papers/arxiv-2310.02725/MorrisLecarModel.lean` | `mInf`, `wInf`, `rateLambda`, bounds/derivatives/monotonicity, `morrisLecarF`, nullcline & equilibrium characterizations, `morrisLecarJacobian`, `hasFDerivAt_morrisLecarF`, `defaultNeuron` properties |
| Sec. 5 & Sec. 5.1: Morris–Lecar network & planar obstruction | `Papers/arxiv-2310.02725/MorrisLecarNetwork.lean` | `voltageCoupling`, vanishing Hessians, `mlInteractionH1`–`mlInteractionH6`, `EuclideanSpace ℝ (Fin 2)` bridges to `Defs`, planar self-intersection obstruction `not_exists_constantIsostableOrbit_of_selfIntersection` & `figureEightOrbit_not_constantIsostable` |
