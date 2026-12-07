# Formalization of `arXiv:2301.03187v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Oussama Sifour, Soulaimane Berkane, and Abdelhamid
Tayebi, *Modeling of Four-Winged Micro Ornithopters Inspired by Dragonflies* (`arXiv:2301.03187v2`).

## Source & Attribution

- **Title**: *Modeling of Four-Winged Micro Ornithopters Inspired by Dragonflies*
- **Author(s)**: Oussama Sifour, Soulaimane Berkane, Abdelhamid Tayebi
- **Copyright**: Copyright © 2023 Oussama Sifour, Soulaimane Berkane, Abdelhamid Tayebi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.03187 (`arXiv:2301.03187v2`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, lemmas, propositions, morphological and aerodynamic
laws, dynamical models, specializations, and counterexamples in `Papers.arxiv_2301_03187` are
formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and verified
**strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, no extra axioms, and no open-conjecture hypotheses.

In Section 7 (`main.tex`, lines 651–654), the empirical Dickinson et al. lift and drag laws
$C_L(\alpha_{i,r}) = 0.225 + 1.58\sin(2.13\overline{\alpha}_{i,r}^\circ - 7.20)$ and
$C_D(\alpha_{i,r}) = 1.92 - 1.55\cos(2.04\overline{\alpha}_{i,r}^\circ - 9.82)$ pass degree-valued
arguments via $\overline{\alpha}_{i,r}^\circ$; in Lean (`dragonflyCL` and `dragonflyCD` in
[`MorphologyAndHover.lean`](Papers/arxiv_2301_03187/MorphologyAndHover.lean)), these degree arguments are converted to
radians via `* Real.pi / 180` for Lean's radian-argument `Real.sin` and `Real.cos`.

In Section 7, the paper also displays numerical genetic-algorithm optimization plots and MATLAB
simulation trajectories comparing the 18-DOF and 6-DOF models; those empirical numerical plots are
simulation artifacts rather than mathematical theorems, whereas the underlying optimization cost
functional (`hoverCost`), harmonic body-pitch kinematics (`bodyPitchAttitude`), optimized hover
parameter values (Table 2), degree-7 wing-contour polynomials (Fig. 6), constitutive aerodynamic
laws, dragonfly morphological parameters (Table 3 / Appendix E), and the prescribed pitch
trajectory identity (`bodyPitchTrajectory_controlModel`) are all formalized.

During formal verification, several algebraic, sign, and indexing discrepancies in `arXiv:2301.03187v2`
were identified and refuted on genuine dragonfly parameters and non-identity $\mathrm{SO}(3)$
attitudes; see [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2301_03187/Errata.lean).

## Module Overview

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| [`Kinematics.lean`](Papers/arxiv_2301_03187/Kinematics.lean) | Sec. 2, Sec. 3, Sec. 6.1 (Eqs. (22)–(26)) | `orthogonalProjectionMatrix`, `rodriguesMatrix`, `exp_crossProductMatrix_eq_rodrigues`, `blockMat3_posDef_of_quadForm`, `MultibodyConfig`, `MultibodyVelocity`, `wingAttitude`, `bodyAngularVel_wingAttitude` |
| [`Aerodynamics.lean`](Papers/arxiv_2301_03187/Aerodynamics.lean) | Sec. 4, App. A, Lemma 1, Fig. 2 | `WingPolynomialContour`, `chordPoint`, `hasDerivAt_inertialChordPoint`, `lemma1_chordVelocity`, `effectiveVelocity`, `angleOfAttack`, `WingAeroLaw`, `infinitesimalLift`, `infinitesimalDrag`, `wingAeroForce`, `wingAeroTorque` |
| [`Energies.lean`](Papers/arxiv_2301_03187/Energies.lean) | Sec. 5.1, App. B, Prop. 1, $\mathbf{C}(\mathfrak{g})$ | `BodyInertiaParams`, `prop2_kineticEnergy`, `prop2_potentialEnergy`, `massMatrix`, `massMatrix_posDef`, `rowCrossGrad`, `fderiv_mul_crossProductMatrix` |
| [`VariationalCalculus.lean`](Papers/arxiv_2301_03187/VariationalCalculus.lean) | App. C | `lagrangianMat`, `elTransLHS`, `elBodyRotLHS`, `elWingRotLHS`, `variedConfig`, `variedVelocity` |
| [`LagrangeDAlembert.lean`](Papers/arxiv_2301_03187/LagrangeDAlembert.lean) | Sec. 5.2, Prop. 2, App. C | `firstVariation_action`, `prop3_lagrangeDAlembert_iff`, `jointTorqueVirtualWork_eq`, `totalVirtualWork_eq`, `prop3_physical_equations` |
| [`FullModelMatrices.lean`](Papers/arxiv_2301_03187/FullModelMatrices.lean) | Sec. 5.3, Eq. (19) matrices & forces | `coriolisSkewMat`, `coriolisNBlock`, `dampingMat`, `aeroForceVec`, `aeroForceVecPhys`, `torqueInputMatrix`, `torqueInputMatrixPhys`, `gravityForceVec`, `massMatrixDeriv`, `hasDerivAt_massMatrix_mulVec` |
| [`FullModel.lean`](Papers/arxiv_2301_03187/FullModel.lean) | Sec. 5.3, Eq. (19) Euler–Lagrange equivalence | `bodyAttLagrangian`, `wingAttLagrangian`, `eulerLagrange_eq_fullModel`, `elLHS_eq_fullModel`, `fullModel_iff_eulerLagrange`, `prop3_paper_iff_fullModel`, `prop3_physical_iff_fullModel` |
| [`FullModelPassivity.lean`](Papers/arxiv_2301_03187/FullModelPassivity.lean) | Sec. 5.3 passivity & energy balance | `passivity_quadForm`, `hasDerivAt_totalMechanicalEnergy_paper`, `hasDerivAt_totalMechanicalEnergy_phys` |
| [`MorphologyAndHover.lean`](Papers/arxiv_2301_03187/MorphologyAndHover.lean) | Sec. 7, Fig. 6, Table 2, App. E, Table 3 | `dragonflyGeometry`, `dragonflyInertiaParams`, `dragonfly_massMatrix_posDef`, `dragonflyWingContour`, `dragonflyAeroLaw`, `hoverCost`, `bodyPitchAttitude`, `dragonflyOptimizedHoverParams` |
| [`BlockPartition.lean`](Papers/arxiv_2301_03187/BlockPartition.lean) | App. D block split & $K$ | `massSub11`–`torqueForceSub2`, `fullModel_block_eq`, `torqueElimMat`, `torqueElim_annihilates_torqueInput` |
| [`ReducedModel.lean`](Papers/arxiv_2301_03187/ReducedModel.lean) | Sec. 6.2, Eq. (29), App. D | `reducedMassMat`, `reducedDampingMat`, `reducedWingBiasVec`, `reducedAeroVec`, `reducedModel_eq_elim`, `fullModel_implies_reducedModel`, `reducedMassMat_not_symm` |
| [`ReducedModelPhys.lean`](Papers/arxiv_2301_03187/ReducedModelPhys.lean) | Physical SPD reduced 6-DOF model | `physReducedMassMat`, `physReducedMassMat_posDef`, `physReducedModel_eq_top`, `physFullModel_implies_physReducedModel` |
| [`ControlForces.lean`](Papers/arxiv_2301_03187/ControlForces.lean) | Sec. 6.2, Eq. (30), App. F | `controlAeroForce`, `controlBodyInertialForce`, `controlWingInertialForce`, `controlAeroTorque`, `controlBodyInertialTorque`, `controlWingInertialTorque`, `physControlBodyInertialTorque`, `physControlWingInertialTorque` |
| [`ControlModel.lean`](Papers/arxiv_2301_03187/ControlModel.lean) | Sec. 6.2, Eq. (30), App. F | `reducedModel_iff_controlModel`, `physReducedModel_iff_physControlModel`, `fullModel_implies_controlModel`, `fullModel_trajectory_implies_controlModel` |
| [`ControlSpecializations.lean`](Papers/arxiv_2301_03187/ControlSpecializations.lean) | Sec. 6.2 rigid limit, Sec. 7 pitch law | `rigidBodyReduction_of_zero_wingInertia`, `bodyPitchTrajectory_controlModel`, `exists_accel_solving_fullModel_phys`, `controlModel_nonidentity_witness` |
| [`Errata.lean`](Papers/arxiv_2301_03187/Errata.lean) | `arXiv:2301.03187v2` errata refutations | `erratum_prop3_*`, `erratum_eq28_*`, `erratum_apen4_*`, `erratum_eq32_gyro_sign`, `erratum_apen5_*` |

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of
*Modeling of Four-Winged Micro Ornithopters Inspired by Dragonflies* by Oussama Sifour,
Soulaimane Berkane, and Abdelhamid Tayebi (`arXiv:2301.03187v2`,
`main.tex`). Every discrepancy listed below is mathematically
refuted under the paper's standing assumptions via compiling, genuine-carrier counterexamples on
the dragonfly morphology/inertia parameters (`dragonflyGeometry`, `dragonflyInertiaParams`) and
non-identity $\mathrm{SO}(3)$ configurations (`A_B ≠ 1`, `A_i ≠ 1`) in
[`Errata.lean`](Papers/arxiv_2301_03187/Errata.lean).

---

### 1. Proposition 2, Eq. (17), and Appendix C (`main.tex`, lines 339, 344–345, 863, 876, 885)

1. **Column vs. row convention for $a_{bj}, a_{ij}$ (Sec. 5.2, lines 339, 344–345).**
   Lines 339 and 344–345 state that $a_{bj}$ and $a_{ij}$ are the *columns* of $A_B$ and $A_i$.
   Under the column convention (`colCrossGrad`), the variational derivative formula
   $D_A F(A \hat{\eta}) = -\left(\sum_j \hat{a}_j \frac{\partial F}{\partial a_j}\right)^\top \eta$
   fails on the gravitational-lever potential $F(A) = (A^\top e_3) \cdot \mu_0$ at
   $A = \mathrm{rotMatY}(\pi/2)$. Defining $a_{bj} = A_B^\top e_j$ and $a_{ij} = A_i^\top e_j$ as
   the *rows* (`rowCrossGrad`) restores the identity unconditionally.
   - **Counterexample**: `erratum_prop3_colCrossGrad_ne_rowCrossGrad`.
   - **Repair**: `fderiv_mul_crossProductMatrix` in [`Energies.lean`](Papers/arxiv_2301_03187/Energies.lean).

2. **Spurious joint-torque reaction term $-\sum_i \tau_i$ in virtual work and Eq. (17) (lines 344, 876, 885).**
   In Appendix C (lines 876 and 885) and Eq. (17) (line 344), the virtual work
   expression prints an extra $-\sum_{i=0}^3 \tau_i \cdot \eta$ contribution on the body rotation.
   Because the internal actuator torque $\tau_i$ acts on wing $i$ with virtual work
   $(A_i^\top \tau_i) \cdot \eta_i$ and reacts on the body with $-\tau_i$ via the kinematic coupling
   $\Omega_i^{\mathrm{inertial}} = \Omega_i + A_i^\top \Omega_B$, the rigid body-rotation variation
   $\eta_i = 0$ already produces zero net internal joint virtual work in the exact mechanical
   identity (`jointTorqueVirtualWork_eq`), and including $-\sum_i \tau_i$ breaks $T + U$ energy
   conservation unless extra body-torque inputs exist. Using the genuine dragonfly aerodynamic model
   `dragonflyAeroLaw` ($\rho = 1.2\,\mathrm{kg/m^3} > 0$) and `dragonflyWingContour` at rest
   (`errataZeroVel`, where aerodynamic forces vanish identically), with $\delta p = 0$,
   $\eta_i = 0$, $\eta = [1, 0, 0]^\top$, and $\tau_i = [1, 0, 0]^\top$, `paperTotalVirtualWork`
   evaluates to `-4` whereas exact `totalVirtualWork` is `0`.
   - **Counterexample**: `erratum_prop3_spurious_tau_virtualWork`.
   - **Repair**: `jointTorqueVirtualWork_eq` and `prop3_physical_equations` in
     [`LagrangeDAlembert.lean`](Papers/arxiv_2301_03187/LagrangeDAlembert.lean).

3. **Omitted body-frame aerodynamic moment transmission $+\sum_i A_i M_i$ (lines 344, 863, 885).**
   In the body rotational virtual work (lines 863, 885) and generalized torque (line 344), the
   moment lever $\sum_i \hat{\mu}_i A_i F_i$ is retained, but the transmitted aerodynamic moments
   $+\sum_i A_i M_i$ from each wing frame to the body frame are omitted. The counterexample uses
   positive atmospheric density ($\rho = 1.225\,\mathrm{kg/m^3} > 0$) on a uniform rectangular wing
   (`rectWing`) with nonzero chord and zero joint torques ($\tau = 0$).
   - **Counterexample**: `erratum_prop3_omitted_aeroMoment_virtualWork`.
   - **Repair**: `totalVirtualWork_eq` and `prop3_physical_equations` in
     [`LagrangeDAlembert.lean`](Papers/arxiv_2301_03187/LagrangeDAlembert.lean).

---

### 2. Full 18-DOF Model Eq. (19) Coriolis Matrix $\mathbf{N}(\mathfrak{g}, \xi)$ (`main.tex`, lines 396–407)

1. **Block $\mathbf{N}_{31}$ (lines 396–397).**
   Printed with a spurious outer sum $\sum_{i=1}^4$ and an untransposed matrix $A_i$ in the middle
   term (`κh * Ai * ΩBh * ABᵀ`), whereas Euler–Lagrange expansion yields only the single wing term
   with $A_i^\top$ (simplifying to $-m_0 \hat{\Omega}_0 \hat{\kappa}_0 A_0^\top A_B^\top$).
   - **Counterexample**: `erratum_eq28_N31`.
   - **Repair**: `coriolisNBlock`, `coriolisNBlock_wing_zero_eq` in [`FullModelMatrices.lean`](Papers/arxiv_2301_03187/FullModelMatrices.lean).

2. **Block $\mathbf{N}_{32}$ (lines 404–405).**
   Printed with a spurious outer sum $\sum_{i=1}^4$ and an extra $+\widehat{\hat{\mu}_i \Omega_B}$
   term in the last summand, whereas the exact Euler–Lagrange variation has only
   $-m_0 \hat{\kappa}_0 A_0^\top \hat{\Omega}_B \hat{\mu}_0$.
   - **Counterexample**: `erratum_eq28_N32`.
   - **Repair**: `coriolisNBlock` in [`FullModelMatrices.lean`](Papers/arxiv_2301_03187/FullModelMatrices.lean).

3. **Wing–wing blocks $\mathbf{N}_{j(k+2)}$ (line 406).**
   Omit the Kronecker delta $\delta_{jk}$ (causing nonzero off-diagonal entries for $j \ne k$ where
   the true block is `0`) and place spurious transposes on the skew-symmetric matrices on the
   diagonal $j = k$, flipping signs.
   - **Counterexamples**: `erratum_eq28_Njk2_offdiag`, `erratum_eq28_Njk2_diag`.
   - **Repair**: `coriolisNBlock` in [`FullModelMatrices.lean`](Papers/arxiv_2301_03187/FullModelMatrices.lean) and
     `fullModel_iff_eulerLagrange` in [`FullModel.lean`](Papers/arxiv_2301_03187/FullModel.lean).

---

### 3. Appendix D and Reduced Mass Matrix Asymmetry (`main.tex`, lines 911–956)

1. **Block $(1, 3)$ sign error $+A_4$ in $K$ and duplicated subscripts (lines 911, 913, 920).**
   Lines 911 and 913 print duplicated `1`-subscripts ($\tilde{F}_{u1}, \tilde{F}_{g1}$ instead of
   $\tilde{F}_{u2}, \tilde{F}_{g2}$). Line 920 prints $+A_4$ instead of $-A_4$ in block $(1, 3)$ of
   $K$, so $K$ fails to annihilate joint reaction torques on wing 4 (`Fin 4` index `3`).
   - **Counterexample**: `erratum_apen4_K_plusA4_fails_annihilation`.
   - **Repair**: `torqueElimMat` and `torqueElim_annihilates_torqueInput` in
     [`BlockPartition.lean`](Papers/arxiv_2301_03187/BlockPartition.lean).

2. **Double sum $\sum_j A_j \sum_i (\dots)$ and sign flips in $\mathcal{D}^t_\Theta$ (lines 926–946).**
   Line 940 prints a double sum $\sum_j A_j \sum_i (\widehat{J_i \Omega_i} A_i^\top -
   m_i \widehat{\hat{\kappa}_i \Omega_i} A_i^\top \hat{\mu}_i)$ (a fourfold overcount) instead of
   the single sum $\sum_i A_i (\dots)$, alongside opposite signs on the eliminated sub-blocks in
   lines 926–946 and non-square `[0; ...]` block notation.
   - **Counterexample**: `erratum_apen4_doubleSum_ne`.
   - **Repair**: `reducedDampingMat` and `reducedModel_eq_elim` in
     [`ReducedModel.lean`](Papers/arxiv_2301_03187/ReducedModel.lean).

3. **Gravity sign error in $\mathcal{V}^t_\Theta$ and repeated index in $\tilde{N}_w$ (lines 928–931, 948–949, 955).**
   When moving RHS terms of lines 928–931 to the LHS of Eq. (29), lines 948–949 reverse signs,
   printing $+\tilde{F}_{g1} - K\tilde{F}_{g2}$ in $\mathcal{V}^t_\Theta$ instead of
   $-(\tilde{F}_{g1} - K\tilde{F}_{g2})$. Line 955 also repeats the index $i$ in $\tilde{N}_w$.
   - **Counterexample**: `erratum_apen4_V_gravity_sign`.
   - **Repair**: `reducedWingBiasVec` in [`ReducedModel.lean`](Papers/arxiv_2301_03187/ReducedModel.lean).

4. **Asymmetry of $K$-eliminated $\mathcal{C}^t_\Theta$ vs. SPD physical inertia $\tilde{\mathbf{C}}_{11}$.**
   Eliminating the spurious $-\sum_i \tau_i$ reaction term via left multiplication by $[I_6, -K]$
   produces an asymmetric $6\times 6$ reduced mass matrix $\mathcal{C}^t_\Theta =
   \tilde{\mathbf{C}}_{11} - K\tilde{\mathbf{C}}_{21}$ (`reducedMassMat`). Using the physically
   exact virtual work (`totalVirtualWork_eq`), joint reaction torques already cancel on the top
   6 rows without multiplying by $K$, yielding the symmetric positive-definite reduced inertia
   `physReducedMassMat` $= \tilde{\mathbf{C}}_{11}$.
   - **Counterexample**: `erratum_apen4_reducedMassMat_not_symm`.
   - **Repair**: `physReducedMassMat_posDef` and `physFullModel_implies_physReducedModel` in
     [`ReducedModelPhys.lean`](Papers/arxiv_2301_03187/ReducedModelPhys.lean).

---

### 4. Control Model Eq. (30) and Appendix F (`main.tex`, lines 597, 1059–1085)

1. **Gyroscopic sign in Eq. (30) (line 597).**
   Eq. (30) prints $+\hat{\Omega}_B J_B \Omega_B$ on the RHS instead of $-\hat{\Omega}_B J_B
   \Omega_B$.
   - **Counterexample**: `erratum_eq32_gyro_sign`.
   - **Repair**: `reducedModel_iff_controlModel` and `physReducedModel_iff_physControlModel` in
     [`ControlModel.lean`](Papers/arxiv_2301_03187/ControlModel.lean).

2. **Omitted $A_B$ in $F_w$ (Appendix F, lines 1059–1060).**
   The printed expression for $F_w$ omits $A_B$ in the second and third summands. (The expression for
   $F_B$ at lines 1061–1062 matches the exact algebraic reduction.)
   - **Counterexample**: `erratum_apen5_Fw_missing_AB`.
   - **Repair**: `controlWingInertialForce` in [`ControlForces.lean`](Papers/arxiv_2301_03187/ControlForces.lean).

3. **Misprints in $\Gamma_w$ (Appendix F, lines 1073–1075).**
   Printed with missing factors of `2`, an inverted overall sign on the $\Omega_i$ velocity sum, a
   sign error on $m_i A_i \hat{\kappa}_i \hat{\Omega}_i A_i^\top \hat{\mu}_i$, and omitted terms.
   - **Counterexample**: `erratum_apen5_GammaW_mismatch`.
   - **Repair**: `controlWingInertialTorque` and `physControlWingInertialTorque` in
     [`ControlForces.lean`](Papers/arxiv_2301_03187/ControlForces.lean).

4. **Misprints in $\Gamma_B$ (Appendix F, lines 1081–1084).**
   The gravitational torque term (line 1084) omits $+2\widehat{A_i\kappa_i}$, and the dynamic part
   (lines 1081–1083) omits $\hat{\Omega}_B (\dots) \Omega_B$ terms while introducing spurious
   $A_B^\top \Omega_B$ and $A_i \widehat{\hat{\mu}_i \Omega_B}$ terms.
   - **Counterexamples**: `erratum_apen5_GammaB_gravity_mismatch`,
     `erratum_apen5_GammaB_mismatch`.
   - **Repair**: `controlBodyInertialTorque` and `physControlBodyInertialTorque` in
     [`ControlForces.lean`](Papers/arxiv_2301_03187/ControlForces.lean).
