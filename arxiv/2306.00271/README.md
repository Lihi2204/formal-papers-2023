# A Fast and Accurate Computation Method for Reflective Diffraction Simulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Section 3.4: Variable-Index Swap in the Explicit Runge–Kutta and Splitting Equations

- **Source location (`arXiv:2306.00271`)**:
  - Section 3.4, explicit $s$-stage Runge–Kutta stage equations (`trhepd3.tex:655-665`) and $s$-stage BAB splitting equations (`trhepd3.tex:672-681`).
- **Statement in source**:
  In Section 3.1 (`trhepd3.tex:435-446` and `trhepd3.tex:508-513`), the $2n \times n$ matrix state is partitioned as $\hat{Z} = \begin{pmatrix} \hat{Q} \\ \hat{P} \end{pmatrix}$ solving
  $$\frac{\mathrm{d}}{\mathrm{d}z}\begin{pmatrix} \hat{Q} \\ \hat{P} \end{pmatrix} = \begin{pmatrix} O_n & I_n \\ -(U(z) + \Gamma^2) & O_n \end{pmatrix} \begin{pmatrix} \hat{Q} \\ \hat{P} \end{pmatrix},$$
  so $\frac{\mathrm{d}}{\mathrm{d}z}\hat{Q} = \hat{P}$ and $\frac{\mathrm{d}}{\mathrm{d}z}\hat{P} = -(U(z) + \Gamma^2)\hat{Q}$. In Section 3.4 (`trhepd3.tex:655-665`), setting $p_0 = \hat{P}_i^{(i)}$ and $q_0 = \hat{Q}_i^{(i)}$, the Runge–Kutta stage derivatives $p_r, q_r$ ($1 \le r \le s$) and step updates are written as
  $$\begin{aligned}
  p_r &= q_0 + h \sum_{j=1}^{r-1} a_{r,j} q_j, &
  q_r &= -\left(U(z_i + h c_r) + \Gamma^2\right)\left(p_0 + h \sum_{j=1}^{r-1} a_{r,j} p_j\right), \\
  \hat{P}_{i+1}^{(i)} &= p_0 + h \sum_{j=1}^s b_j p_j, &
  \hat{Q}_{i+1}^{(i)} &= q_0 + h \sum_{j=1}^s b_j q_j,
  \end{aligned}$$
  and immediately following (`trhepd3.tex:672-681`), the $s$-step BAB splitting update is written as
  $$\begin{aligned}
  q_r &= q_{r-1} - h b_r \left(U(\tau_r) + \Gamma^2\right) p_{r-1}, &
  p_r &= p_{r-1} + h a_r q_r, \\
  \hat{Q}_{i+1}^{(i)} &= q_s - h b_s \left(U(\tau_s) + \Gamma^2\right) p_s, &
  \hat{P}_{i+1}^{(i)} &= p_s.
  \end{aligned}$$
- **Explanation of discrepancy**:
  In Section 3.4, setting $p_0 = \hat{P}_i^{(i)}$ and $q_0 = \hat{Q}_i^{(i)}$ (`trhepd3.tex:655`), **both** the printed Runge–Kutta stage equations (`trhepd3.tex:658-665`) **and** the printed BAB splitting equations (`trhepd3.tex:672-681`) integrate $\frac{\mathrm{d}p}{\mathrm{d}z} = q$ and $\frac{\mathrm{d}q}{\mathrm{d}z} = -(U(z) + \Gamma^2)p$ while assigning $p$-updates to $\hat{P}_{i+1}^{(i)}$ and $q$-updates to $\hat{Q}_{i+1}^{(i)}$. Thus both printed Section 3.4 schemes share the same $\hat{P} \leftrightarrow \hat{Q}$ swap relative to Section 3.1 (where $\frac{\mathrm{d}\hat{Q}}{\mathrm{d}z} = \hat{P}$ and $\frac{\mathrm{d}\hat{P}}{\mathrm{d}z} = -(U + \Gamma^2)\hat{Q}$). In `ODESolvers.lean`, `rkCompanionStep` formalizes the consistent Runge–Kutta discretization in $(\hat{Q}, \hat{P})$ matching Section 3.1, `printedRKStep` transcribes the printed RK equations as written, and `babSplittingStep` / `abaSplittingStep` formalize the splitting recurrences in the $(p, q)$ coordinates satisfying $\frac{\mathrm{d}p}{\mathrm{d}z} = q$, $\frac{\mathrm{d}q}{\mathrm{d}z} = -(U+\Gamma^2)p$ (matching `SeparableSplitting`, so identifying $(p, q) = (\hat{Q}, \hat{P})$ aligns with Section 3.1; `babSplittingStep` also indexes the final kick weight cleanly as `b (Fin.last s)` where `trhepd3.tex:679` prints $b_s$, and parameterizes pseudo-time nodes by `τ : Fin s → ℝ`).
- **Lean counterexample**:
  In `Papers/arxiv_2306_00271/ODESolvers.lean` (`Papers.arxiv_2306_00271.erratum_printedRKStep_ne_companionEuler`), we instantiate $n = 1$ (`Unit`), $s = 1$ (explicit forward Euler with $c_1 = 0$, $b_1 = 1$, $a_{1,1} = 0$), $U(z) \equiv 0$, $\Gamma = I_1$, $z_i = 0$, $h = 1$, and initial blocks $(Q_0, P_0) = (1, 0)$. For the companion ODE $\frac{\mathrm{d}}{\mathrm{d}z}(Q, P) = (P, -Q)$, one forward Euler step produces $(Q_1, P_1) = (1, -1)$ (`rkCompanionStep`), whereas the printed stage equations (`printedRKStep`) produce $(Q_1, P_1) = (1, 1)$.
- **Formalized statement**:
  For $\hat{Z} = \begin{pmatrix} Q \\ P \end{pmatrix}$ solving $\frac{\mathrm{d}}{\mathrm{d}z}\begin{pmatrix} Q \\ P \end{pmatrix} = \begin{pmatrix} P \\ -(U(z) + \Gamma^2)Q \end{pmatrix}$, the explicit $s$-stage Runge–Kutta stage derivatives $(k_{Q,r}, k_{P,r})$ and step update are
  $$\begin{aligned}
  k_{Q,r} &= P_0 + h \sum_{j=1}^{r-1} a_{r,j} k_{P,j}, &
  k_{P,r} &= -\left(U(z_i + h c_r) + \Gamma^2\right)\left(Q_0 + h \sum_{j=1}^{r-1} a_{r,j} k_{Q,j}\right), \\
  Q_1 &= Q_0 + h \sum_{j=1}^s b_j k_{Q,j}, &
  P_1 &= P_0 + h \sum_{j=1}^s b_j k_{P,j},
  \end{aligned}$$
  formalized in `Papers.arxiv_2306_00271.rkCompanionStages` and `Papers.arxiv_2306_00271.rkCompanionStep`, with left-linearity proved in `Papers.arxiv_2306_00271.rkCompanionStep_linear`.

## Source & Attribution

- **Title**: *A fast and accurate computation method for reflective diffraction simulations*
- **Author(s)**: Shuhei Kudo, Yusaku Yamamoto, Takeo Hoshi
- **Copyright**: Copyright © 2023 Shuhei Kudo, Yusaku Yamamoto, Takeo Hoshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.00271 (`arXiv:2306.00271v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical model, boundary-value reductions, matrix ODE reformulation, right-hand side transformation (RHST) invariance and spectral bounds, equivalence with Ichimiya's recursive reflection method, explicit Runge–Kutta and BAB/ABA splitting step linearity theorems, and rocking-curve accuracy metrics of `arXiv:2306.00271` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2.1 (`Basic.lean`)**: Truncated frequency-domain coupled second-order Schrödinger system $\frac{\mathrm{d}^2}{\mathrm{d}z^2}\mathbf{c}(z) + (U(z) + \Gamma^2)\mathbf{c}(z) = \mathbf{0}$ (`trhepd3.tex:241-250`), decomposition into incident waves $\boldsymbol{\tau}(z) = (-\mathrm{i}\frac{\mathrm{d}}{\mathrm{d}z} + \Gamma)\mathbf{c}(z)$ (`trhepd3.tex:255`) and reflected waves $\boldsymbol{\rho}(z) = (\mathrm{i}\frac{\mathrm{d}}{\mathrm{d}z} + \Gamma)\mathbf{c}(z)$ (`trhepd3.tex:256`), coefficient and derivative recovery identities, Robin boundary conditions at the crystal surface $z = 0$ (`trhepd3.tex:261`) and bottom boundary $z = z_e$ (`trhepd3.tex:262`), and the RHEED/TRHEPD diffraction intensity formula $(\boldsymbol{\eta})_i$.
- **Section 2.2 (`Basic.lean`, `RecursiveReflection.lean`)**:
  - Equivalence between the coupled second-order Schrödinger equation and the first-order $2n \times 2n$ block scattering ODE $\frac{\mathrm{d}}{\mathrm{d}z}(\boldsymbol{\tau}, \boldsymbol{\rho})^\top = A(z)(\boldsymbol{\tau}, \boldsymbol{\rho})^\top$ (`trhepd3.tex:298-315`).
  - Piecewise-constant midpoint slice discretization $A_i = A((z_i + z_{i+1})/2)$ (`trhepd3.tex:321`), invertible matrix-exponential slice transfer matrices $\hat{A}_i = \exp((z_{i+1} - z_i)A_i)$ (`trhepd3.tex:325-338`), cumulative transfer matrix product $\hat{A}_{L-1}\cdots\hat{A}_0$ (`trhepd3.tex:339-350`), block elimination $\hat{\boldsymbol{\rho}}(0) = \hat{Z}\hat{X}^{-1}\hat{\boldsymbol{\tau}}(0)$ (`trhepd3.tex:361-363`), and inductive equivalence with Ichimiya's recursive reflection recurrence $\hat{R}_i$ (`trhepd3.tex:390-394`).
- **Section 3.1 (`MatrixODE.lean`)**: Reformulation as a companion-form first-order linear ODE $\frac{\mathrm{d}}{\mathrm{d}z}\mathbf{y}(z) = B(z)\mathbf{y}(z)$ (`trhepd3.tex:440-446`), explicit similarity transformation $S = \begin{pmatrix} \Gamma & -\mathrm{i}I_n \\ \Gamma & \mathrm{i}I_n \end{pmatrix}$ with explicit inverse $S^{-1}$ and conjugacy $A(z) = S B(z) S^{-1}$, reduction from the $2n \times 2n$ fundamental matrix IVP (`trhepd3.tex:471-487`) to the economical $2n \times n$ matrix IVP (`trhepd3.tex:498-505`), and derivation of the Cayley-type reflection formula $\hat{\boldsymbol{\rho}}(0) = (\Gamma + \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})(\Gamma - \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})^{-1}\boldsymbol{\tau}(0)$ (`trhepd3.tex:511-513`).
- **Sections 3.2–3.3 (`RHST.lean`)**:
  - Right-hand side transformation (RHST) process (steps 1–4, `trhepd3.tex:532-538`), cumulative right-multiplier factorization $\hat{Z}_L^{(L)} = \hat{Z}_L (T_1 \cdots T_L)$, invariance of the block ratio $\hat{P}_L\hat{Q}_L^{-1}$ and recovered surface reflection vector $\hat{\boldsymbol{\rho}}(0)$ whenever $T_1 \cdots T_L$ is invertible, upper-block normalization $T_{i+1} = (\hat{Q}_{i+1}^{(i)})^{-1}$, and final assembly equivalence in Algorithm 1.
  - Gershgorin circle theorem spectral bounds and guaranteed overestimation of the eigenvalue condition number $\|\mu_1\|/\|\mu_2\| \le \xi(Q)$ under strict row diagonal dominance.
  - Exact single-step and multi-step equivalence between RHST (with $T_i = (\hat{X}_i + \hat{Y}_i\hat{R}_i)^{-1}$ on transformed slice transfer matrices) and Ichimiya's recursive reflection recurrence $\hat{R}_i$.
- **Section 3.4 (`ODESolvers.lean`)**: Left-linearity of explicit $s$-stage Runge–Kutta steps (`ButcherTableau`) and unit-determinant left-linearity of $s$-stage BAB and ABA splitting steps (`SeparableSplitting.sbabStages` / `sabaStages` generalizations), an intended-domain $2$-channel non-vacuity witness, and the variable-index repair for Section 3.4 (see `## Formalization Notes`).
- **Section 3.5 & Section 4 (`Basic.lean`)**: Formalization of the relative maximum-norm rocking-curve error metrics `eorig` and `eacc` (`rockingCurveRelError`), their nonnegativity, and vanishing at exact recovery. Section 3.5 (BLAS/LAPACK and OpenMP implementation details) and Section 4's timing tables (`Table 2`, `Table 3`) and log-log plots (`Fig. 2`) report numerical benchmarks.

## Section-to-Module Mapping

| Paper Section | File | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Numerical problem) | `Papers/arxiv_2306_00271/Basic.lean` | `coupledSchrodingerResidual`, `coupledSchrodingerResidual_apply`, `coupledSchrodingerResidual_diagonal_apply`, `incidentWave`, `reflectedWave`, `incidentWave_add_reflectedWave`, `reflectedWave_sub_incidentWave`, `recoverCoeff_of_waves`, `recoverDeriv_of_waves`, `HasTopIncidentBC`, `HasBottomReflectedBC`, `diffractionIntensity`, `diffractionIntensity_eq_zero_of_evanescent`, `diffractionIntensity_nonneg` |
| Section 2.2 (First-order scattering ODE) | `Papers/arxiv_2306_00271/Basic.lean` | `scatteringGen`, `waveState`, `deriv_incidentWave_of_secondOrderODE`, `deriv_reflectedWave_of_secondOrderODE`, `deriv_waveState_eq_scatteringGen_mulVec` |
| Section 2.2 (Slice discretization & recursive reflection) | `Papers/arxiv_2306_00271/RecursiveReflection.lean` | `sliceMidpoint`, `sliceTransferMatrix`, `isUnit_sliceTransferMatrix`, `totalTransferMatrix`, `blockTransferSolve`, `totalTransferMatrix_mulVec_eq`, `totalTransferMatrix_wave_rel`, `recursiveReflectionMatrix`, `recursiveReflection_wave_rel`, `totalTransferMatrix_toBlocks₂₁_eq`, `recursiveReflectionMatrix_eq_totalTransfer_mul_inv` |
| Section 3.1 & Section 3.3 (Companion matrix ODE & economical $2n \times n$ form) | `Papers/arxiv_2306_00271/MatrixODE.lean` | `companionGen`, `companionState`, `deriv_companionState_eq_companionGen_mulVec`, `waveToCompanionTransform`, `waveToCompanionTransformInv`, `waveToCompanionTransform_mul_inv`, `inv_mul_waveToCompanionTransform`, `isUnit_waveToCompanionTransform`, `waveState_eq_transform_mulVec_companionState`, `scatteringGen_eq_conj_companionGen`, `exp_smul_scatteringGen_eq_conj`, `topIdentityBlock`, `economicalInitBasis`, `economicalInitBasis_eq`, `economical_reduce_from_fundamental`, `economicalUpperBlock`, `economicalLowerBlock`, `economical_reflection_formula` |
| Section 3.2 (Right-hand side transformation & Gershgorin bound) | `Papers/arxiv_2306_00271/RHST.lean` | `cumulRightTransform`, `isUnit_cumulRightTransform`, `untransformedIterate`, `rhstIterate`, `rhstIterate_eq_untransformedIterate_mul`, `rhst_ratio_invariant`, `rhst_reflection_invariant`, `rhst_inv_upper_step`, `algorithm1_reflection_matrix_eq`, `gershgorinRowRadius`, `gershgorinUpperBound`, `gershgorinLowerBound`, `gershgorinCondEst`, `eigenvalue_norm_le_gershgorinUpperBound`, `gershgorinLowerBound_le_eigenvalue_norm`, `eigenvalue_ratio_le_gershgorinCondEst` |
| Section 3.3 (Relationship with the conventional method) | `Papers/arxiv_2306_00271/RHST.lean` | `stackBlocks`, `fromBlocks_mul_stackBlocks`, `stackBlocks_mul`, `rhst_step_reproduces_recursiveReflection`, `rhst_reproduces_recursiveReflection` |
| Section 3.4 (Choice of ODE solver & non-vacuity) | `Papers/arxiv_2306_00271/ODESolvers.lean` | `rkCompanionStages`, `rkCompanionStep`, `rkCompanionStep_linear`, `printedRKStages`, `printedRKStep`, `printedRKStep_linear`, `erratum_printedRKStep_ne_companionEuler`, `babKickMatrix`, `babDriftMatrix`, `det_babKickMatrix`, `det_babDriftMatrix`, `babSplittingStep`, `babSubstep_eq_mul`, `babSplittingStep_linear`, `abaSplittingStep`, `abaSubstep_eq_mul`, `abaSplittingStep_linear`, `nonvacuity_two_channel_witness` |
| Section 4 (Performance evaluation error metrics) | `Papers/arxiv_2306_00271/Basic.lean` | `rockingCurveRelError`, `rockingCurveRelError_nonneg`, `rockingCurveRelError_self_eq_zero` |
