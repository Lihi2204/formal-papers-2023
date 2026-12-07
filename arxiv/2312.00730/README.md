# Asymptotic-Preserving Gyrokinetic Implicit Particle-Orbit Integrator (`arXiv:2312.00730v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the analytical, geometric, conservation, and time-step theory in Lee Ricketson and Luis Chacón, *Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary electromagnetic fields*, compiled from `paperdraftFLR.tex` (`arXiv:2312.00730v1`), inside `namespace Papers.arxiv_2312_00730`.

## Formalization Notes

All items below concern the compiled LaTeX source `paperdraftFLR.tex` (`arXiv:2312.00730v1`) up to `\end{document}` (line 1002). Discrepancies between printed formulas and the accompanying mathematical claims are documented below together with compiling counterexamples in `Papers/arxiv_2312_00730/Errata.lean` and amended definitions used in the formalization.

### 1. CBFV Source Vector Factor in Eq. (3) vs. Eq. (6) (`paperdraftFLR.tex:124`)

- **Compiled location**: Section 2.1, Eq. (3) (`paperdraftFLR.tex:118-127`, line 124) and Eq. (6) (`paperdraftFLR.tex:149-154`, lines 151–152).
- **Note**: Printed Eq. (3) defines the indicator contribution to $\mathbf{G}^{n+1/2}$ as $\mathbbm{1}_{v_E > u} F_{B,\parallel} (v_\parallel / v_\perp)$ (`cbfvGSource`). Because $v_\perp = \|\mathbf{v}_E + \mathbf{u}_\perp\|$ varies with gyrophase $\varphi$ whenever $u > 0$ and $v_E > 0$, this coefficient makes $\mathbf{G}^{n+1/2}$ gyrophase-dependent ($\langle \mathbf{G} \rangle \neq \mathbf{G}$) and prevents $\langle \mathbf{F}_{\mathrm{eff}} \rangle = \mathbf{F}_B$ when $u < v_E$ and $F_{B,\parallel} \neq 0$.
- **Counterexamples (`Papers/arxiv_2312_00730/Errata.lean`)**:
  - `exists_cbfvGSource_not_gyroInvariant`: exhibits concrete orthonormal-frame vectors and $u = 1 < 2 = \|\mathbf{v}_E\|$ where `cbfvGSource` differs at $\varphi = 0$ and $\varphi = \pi$ and differs from its gyrophase average.
  - `exists_cbfvGSource_printed_gyroAverage_ne_FB`: shows that evaluating `cbfvGSource` at $\varphi = 0$ fails $\langle \mathbf{F}_{\mathrm{eff}} \rangle = \mathbf{F}_B$.
- **Formalization**: Replacing $v_\parallel / v_\perp$ with $v_\parallel / v_E$ (`cbfvGSourceRepaired`, matching Ricketson & Chacón, *J. Comput. Phys.* 2020) restores both $\langle \mathbf{G} \rangle = \mathbf{G}$ (`cbfvGSourceRepaired_gyroAverage`) and $\langle \mathbf{F}_{\mathrm{eff}} \rangle = \mathbf{F}_B$ (`cbfvEffectiveForce_gyroAverage_eq` in `Papers/arxiv_2312_00730/CbfvTheory.lean`).

### 2. Implicit-PIC Scaling and Gyro-Averaged Current Deposition (`paperdraftFLR.tex:182-187, 226, 383, 390-393`)

- **Compiled locations**: Section 2.2, Eq. (8) (`paperdraftFLR.tex:180-189`) and Eq. (13) (`paperdraftFLR.tex:226`); Section 3.2, Eq. (29) (`paperdraftFLR.tex:381-384`) and Eq. (30) (`paperdraftFLR.tex:390-393`).
- **Discrepancies**:
  1. Printed Eq. (8) omits the time-step factor $\Delta t$ in the particle position and velocity updates (lines 182–183), although $\Delta t$ appears in Ampère's update (line 186) and in the kinetic-energy derivation (Eq. (10), line 200), and printed Eq. (8), Eq. (13), Eq. (29), and Eq. (30) omit the particle charge $q_p$ from $\mathbf{j}_i^{n+1/2}$ and $\rho_{i+1/2}^n$. (Line 184 also writes $S(\mathbf{x}_p^{n+1/2} - \mathbf{x}_i)$ where Eq. (17) writes $S(\mathbf{x}_i - \mathbf{x}_p^{n+1/2})$, which agree for symmetric shape functions.)
  2. In Section 3.2, lines 390–393 apply substep detailed balance (Eq. (12)) between the gyrosample endpoints $\mathbf{y}_{p,k}^n = \mathbf{x}_{c,p}^n + \rho_p^n \mathbf{n}_{p,k}$ and $\mathbf{y}_{p,k}^{n+1} = \mathbf{x}_{c,p}^{n+1} + \rho_p^{n+1} \mathbf{n}_{p,k}$ to deduce discrete continuity for Eq. (30) and Eq. (29). However, Eq. (29) (`picFlrCurrentDensity`) weights each gyrosample by $\mathbf{v}_p^{n+1/2} = (\mathbf{x}_p^{n+1} - \mathbf{x}_p^n)/\Delta t$ rather than the gyrosample velocity $(\mathbf{y}_{p,k}^{n+1} - \mathbf{y}_{p,k}^n)/\Delta t$. Whenever the gyroradius changes across a step ($\rho_p^{n+1} \neq \rho_p^n$), or when $\mathbf{x}_c^{n+1} - \mathbf{x}_c^n \neq \mathbf{x}^{n+1} - \mathbf{x}^n$, Eq. (29) does not satisfy the discrete continuity identity even if every gyrosample obeys substep detailed balance.
- **Counterexamples (`Papers/arxiv_2312_00730/Errata.lean`)**:
  - `exists_unscaled_picCbfv_energy_nonconservation`: a 1-particle, 2-cell periodic finite-difference (`periodicFinDiffOps 2 1`) step with symmetric $S$ satisfying printed Eq. (8) (omitting $\Delta t$ and $q_p$) that fails `picTotalEnergy` conservation.
  - `exists_picFlrCurrentDensity_charge_nonconservation`: a 1-particle, 2-cell periodic staggered-grid step with $n_g = 4$, positive evolving gyroradii ($\rho_0 = 1/4$, $\rho_1 = 1/2$), and `IsSubstepChargeBalanced` satisfied for every gyrosample, where `picFlrCurrentDensity` fails discrete continuity.
- **Repairs**: `IsPicCbfvStep`, `IsPicFlrStep`, `picCbfvCurrentDensity`, `picFlrCurrentDensity`, `picChargeDensity`, and `picFlrChargeDensity` restore explicit $\Delta t$ and $q_p$ (`picFlrStep_total_energy_eq`, `picCbfvStep_total_energy_eq` in `ImplicitPicEnergy.lean`; `pic_local_charge_conservation` in `ImplicitPicCharge.lean`). For gyro-averaged continuity, `picFlrGyrosampleCurrentDensity` deposits each gyrosample $k$ using $(\mathbf{y}_{p,k}^{n+1} - \mathbf{y}_{p,k}^n)/\Delta t$ (`picFlr_local_charge_conservation`, with witness `exists_picFlr_local_charge_conservation_witness`), while `picFlrCurrentDensity_local_charge_conservation` proves Eq. (29) holds under the additional condition that every gyrosample point advances with velocity $\mathbf{v}_p^{n+1/2}$.

### 3. Appendix C Anomalous $\nabla B$-Drift Formulas (`paperdraftFLR.tex:931, 935, 940`)

- **Compiled locations**: Appendix C, Eq. (72) (`paperdraftFLR.tex:931`), Eq. (73) (`paperdraftFLR.tex:935`), and Eq. (74) (`paperdraftFLR.tex:940`).
- **Discrepancies**:
  1. Line 931 prints `+` instead of `-` before $(\mathbf{I} - 2 \widehat{\mathbf{v}}_\perp \widehat{\mathbf{v}}_\perp) \cdot (\nabla B)_\perp$ in the formula for $\Delta \mathbf{v}_{\nabla B}$ when $u^{n+1/2} > v_E$, and Eq. (74) (line 940) inherits that `+` sign for $\Delta \mathbf{v}_{\nabla B}^2$. Substituting `cbfvGSourceRepaired` ($u \ge v_E$) into $\Delta \mathbf{v}_{\nabla B} = \mathbf{v}_{\nabla B} - \mathbf{v}_{\nabla B}^{\mathrm{AP}}$ yields `-` (`anomalousGradBDrift_eq`, `anomDriftVel2`, and `anomalousGradBDrift_eq_anomDriftVel1_add_anomDriftVel2` in `Papers/arxiv_2312_00730/TimeStepBounds.lean`). Since the sign reversal leaves vector norms and rotation angles invariant, the subsequent Appendix C circle-radius and time-step bounds remain valid.
  2. Line 935 prints $\Omega_c^2 \Delta t^4 / 4$ in the denominator of $\tilde{\mu}$ instead of $\Omega_c^2 \Delta t^2 / 4$ (as printed consistently in Section 3.4, line 558, and applied in line 954).
- **Counterexamples (`Papers/arxiv_2312_00730/Errata.lean`)**:
  - `exists_printed_anomDrift_sign_mismatch`: concrete `E3` vectors satisfying all $u \ge \|\mathbf{v}_E\| > 0$ hypotheses where `anomalousGradBDrift` differs in sign from printed Eq. (72) (`paperdraftFLR.tex:931`).
  - `exists_printed_tildeMu_exponent_mismatch`: witnesses $\Omega_c = 1, \Delta t = 2, \mu = 1$ giving $1/5$ under the printed $\Delta t^4$ denominator versus $1/2 = \tilde{\mu}^{\mathrm{CN}}(1, 2, 1)$.

### 4. Step-Constant vs. Step-Varying Gyrocenter/Gyroradius & Signed-Charge Conventions (`paperdraftFLR.tex:312-344, 475`)

- Printed Eq. (19)–(20) (`paperdraftFLR.tex:312, 316`) allows time-varying $\mathbf{b}^n, \Omega_c^n$; `halfGyrocenterGeneral` and `halfGyroradiusGeneral` (`Defs.lean`) formalize the unspecialized Eq. (19)–(20) formulas, while `halfGyrocenter` and `halfGyroradius` specialize to shared step-constant $\mathbf{b}, \Omega_c$ matching the paper's derivation of Eq. (25) (`halfGyrocenter_add_halfGyroradius_initialGyroDir` and `halfGyrocenter_add_halfGyroradius_sub_halfStepVec_norm_le` in `CbfvTheory.lean`).
- In `initialGyroDir_eq_unitDir_sub` (Eq. (24)), `0 < Ωc` is assumed explicitly (positively charged particles, consistent with the paper's positive-radius convention $\rho = u / \Omega_c$), while `lemma1_pureGyration_mem_circle` and `corollary1_exact_gyrocenter` (`PureGyrationOrbit.lean`) use the signed-charge radius $\rho = \|\mathbf{u}_0\| / |\Omega_c|$ with `q ≠ 0`, `m ≠ 0`, `B ≠ 0`.

### 5. Sonic Singularity Guard in CBFV Gyro-Averaging (Eq. (6), `paperdraftFLR.tex:151`)

- `cbfvEffectiveForce_gyroAverage_eq` (`CbfvTheory.lean`) explicitly assumes $0 < u$, $\mathbf{v}_E \ne \mathbf{0}$, and $u \ne \|\mathbf{v}_E\|$, excluding the degenerate $u = 0$ case and the sonic point $u = \|\mathbf{v}_E\|$ where $\mathbf{v}_\perp(\pi) = \mathbf{0}$ causes $1 / \|\mathbf{v}_\perp\|^2$ in $\mathbf{F}_{\mathrm{eff}}$ to vanish by totalization.

### 6. Alternating-Step Denominator and Sector Guards (Eqs. (35)–(36), (44), `paperdraftFLR.tex:514-520, 563`)

- `cos_cnRotAngle_altSmallDtParam` (`PureGyrationOrbit.lean`) requires $0 < 1 + \cos(\theta + 2\pi / m)$ so the denominator in Eq. (36) is positive; `altSmallDtParam_large_limit` requires $0 < 1 - \cos(2\pi / m)$; and `spatial_step_restriction_iff` / `appendixC_anomalousDisp_circles_lt` (`TimeStepBounds.lean`) require $2 < m$ so $\sin(2\pi / m) > 0$ and $\sin(\pi / m) > 0$.

### 7. Explicit Small-Step Bound in Large-Step Sufficiency (Eqs. (40), (45), `paperdraftFLR.tex:545, 568`)

- Eqs. (40) and (45) substitute the large-$m$ asymptotic approximation $\Omega_c \delta t \approx \frac{2}{\pi} m$ (Eq. (38)) into Eqs. (39) and (44). `averagingTimeBound_largeDt_imp` and `spatial_step_restriction_largeDt_imp` (`TimeStepBounds.lean`) formalize this deduction with the explicit hypothesis $\Omega_c \delta t \le \frac{2}{\pi} m$.

## Source & Attribution

- **Title**: *Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary electromagnetic fields*
- **Author(s)**: Lee Ricketson, Luis Chacón
- **Copyright**: Copyright © 2023 Lee Ricketson, Luis Chacón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00730 (`arXiv:2312.00730v1`); arXiv physics.comp-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**: All definitions, equations, discrete conservation proofs, integral gyro-averaging identities, Bessel $J_0$ finite-Larmor-radius (FLR) expansions, pure-gyration orbit geometry (Lemma 1, Corollary 1, Figure 1, Figure 8, Appendices A–B), alternating-step formulas, anomalous $\nabla B$-drift circle bounds (Appendix C), adaptive gyrosampling/step-size inequalities, initial gyrocenter placement, and Solov'ev Grad–Shafranov tokamak equilibrium identities from Sections 2–4 and Appendices A–C.
- **Empirical / algorithmic components**: Section 4 Picard-iteration single-particle simulation plots, qualitative runtime speedup remarks, Table 1 prior-paper asymptotic regime values, and heuristic tuning constants ($m = 5$, $a = 16$, $b = 2$, $c = 1/2$, $\Gamma = 0.1$, $\alpha = 0.9$, $\Omega_c \Delta t \le 70$) are empirical/algorithmic engineering choices rather than mathematical theorems; the structural identities underlying those configurations (`cos_gyroAverage_eq_besselJ`, `sinusoidE_gyroAverage_exbDrift`, `abs_besselJ_zero_sub_quadratic_le`, `adaptiveLargeDt_le_bounds`, `initState_gyrocenter_eq_zero`, `solovev_gradShafranovOp_eq`, `solovevGradStar_eq`, `tokamakField_orthogonal_grad_flux`, `solovevTokamak_properties`) are proved under standard Lean axioms.
- **Discrepancies documented in `## Formalization Notes`**: Three families of printed-formula discrepancies in `arXiv:2312.00730v1` (in Eq. (3), Eq. (8)/(13)/(29)–(30), and Appendix C Eq. (72)–(74)) are amended in the formalization and accompanied by compiling genuine-carrier counterexamples in `Papers/arxiv_2312_00730/Errata.lean`.

## Module Map & Canonical Carriers

Reuses shared Mathlib, TauCeti, and PaperLib carriers (`EuclideanSpace ℝ (Fin 3)`, `InnerProductGeometry.cross3`, `IsRightHandedFrame3`, `NumericalAnalysis.thetaWeight`, `EuclideanGeometry.Sphere`, `Affine.Simplex.circumsphere`, `Real.besselJ`, `DiffContOnCl.circleAverage_poissonKernel_smul'`, and `PaperLib.Analysis.PDE.AxisymmetricEuler` / `TauCeti.PDE`: `cylCoords`, `cylRadius`, `cylBasisPhi`, `axisymmetricScalarField`, `gradient_axisymmetricScalarField`, `axisymmetricPoloidalSwirlVelocity`, `gradShafranovOp`):

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2312_00730/Geometry.lean` | Parallel/perpendicular splitting, half-step vectors, Rodrigues rotation, planar Householder reflection, and alternating-step circle theorem |
| `Papers/arxiv_2312_00730/Defs.lean` | Particle state, CBFV force and repaired source `G`, explicit `ng`-point gyro-averaging, Crank–Nicolson angle laws, adaptive parameters, `DiscreteDiffOps`, and `periodicFinDiffOps` |
| `Papers/arxiv_2312_00730/CbfvTheory.lean` | Exact gyro-averaging (`cbfvGSourceRepaired_gyroAverage`, `cbfvEffectiveForce_gyroAverage_eq`), $O(\Delta t^2)$ half-step gyrocenter error, affine field exactness, and Bessel $J_0$ FLR asymptotics |
| `Papers/arxiv_2312_00730/ImplicitPicEnergy.lean` | Electrostatic implicit PIC coupling (`IsPicFlrStep`, `IsPicCbfvStep`), exact total energy conservation, Simo–González conservation, and 2-particle 4-cell witness |
| `Papers/arxiv_2312_00730/ImplicitPicCharge.lean` | Substep detailed balance (`IsSubstepChargeBalanced`), midpoint and FLR discrete continuity, and evolving-gyroradius 4-cell witness |
| `Papers/arxiv_2312_00730/PureGyrationOrbit.lean` | Lemma 1 (`lemma1_pureGyration_mem_circle`, `lemma1_circumsphere_eq`), Figure 1 inscribed angle, Figure 8 two-circles dichotomy, Corollary 1, and alternating-step parameter laws |
| `Papers/arxiv_2312_00730/TimeStepBounds.lean` | Crank–Nicolson $\tilde{\mu}$ bridge and Eq. (5) limits, averaging and spatial time-step bounds, Eq. (74) anomalous $\nabla B$ drift decomposition, Appendix C circle theorems (`appendixC_anomalousDisp_circles_lt`), and adaptive $n_g$/$\Delta t$ bounds |
| `Papers/arxiv_2312_00730/TokamakEquilibrium.lean` | Section 4 initial gyrocenter placement (`initState`) and Section 4.4 Solov'ev Grad–Shafranov tokamak equilibrium on `TauCeti.PDE` (`solovev_gradShafranovOp_eq`, `tokamakField_orthogonal_grad_flux`, `solovevTokamak_properties`, `exists_tokamak_offAxis_orthogonality_witness`) |
| `Papers/arxiv_2312_00730/Errata.lean` | Six compiling counterexamples on concrete `E3` and `periodicFinDiffOps` instances for the printed discrepancies in `## Formalization Notes` |

## Source Correspondence

- **Section 2.1**: `IsCbfvStep`, `cbfvStep_kinetic_energy_change`, `effectiveMu_eq_tildeMuCN`, `effectiveMu_exb_gyration_eq_tildeMuCN`, `effectiveMu_pureGyration_eq_tildeMuCN`, `tildeMuCN_tendsto_atTop`, `cbfvForceFB_large_dt_limit`, `tildeMuCN_nonneg_and_le`, `cbfvForceFB_small_dt_bound`, `cbfvEffectiveForce_decomp`, `cbfvGSourceRepaired_gyroAverage`, `cbfvEffectiveForce_gyroAverage_eq` (both $u < \|\mathbf{v}_E\|$ and $u > \|\mathbf{v}_E\|$), `deltaPerp`, `deltaPar`, `deltaE`.
- **Section 2.2**: `DiscreteDiffOps`, `periodicFinDiffOps`, `IsPicCbfvStep`, `picCbfvStep_total_energy_eq`, `IsSubstepChargeBalanced`, `pic_local_charge_conservation`.
- **Section 3.1**: `gyrocenter`, `gyroradius`, `halfGyrocenterGeneral`, `halfGyroradiusGeneral`, `halfGyrocenter`, `halfGyroradius`, `gyroAvgE`, `initialGyroDir_eq_unitDir_sub`, `halfGyrocenter_add_halfGyroradius_initialGyroDir`, `one_sub_halfGyroradius_ratio_eq`, `sqrt_one_add_sq_div_four_bounds`, `halfGyrocenter_add_halfGyroradius_sub_halfStepVec_norm_le`, `gyroAvgE_affine_eq`, `adaptiveGyroSamplesClamped_eq_one_of_le`.
- **Section 3.2**: `IsPicFlrStep`, `picFlrStep_total_energy_eq`, `exists_picFlrStep_conservation_witness`, `picFlr_local_charge_conservation`, `picFlrCurrentDensity_local_charge_conservation`, `exists_picFlr_local_charge_conservation_witness`.
- **Section 3.3 & Appendices A–B (Lemma 1, Corollary 1, Figures 1 & 8)**: `pureGyrationStep_inner_u_B`, `pureGyrationStep_halfStep_eq_rodriguesRotate`, `pureGyrationStep_u_succ_eq_rodriguesRotate`, `pureGyration_u_succ_eq_rodriguesRotate`, `pureGyration_halfStep_eq`, `pureGyration_norm_halfStep_eq`, `pureGyration_disp_norm_eq`, `pureGyration_twoStep_chord_eq`, `lemma1_pureGyration_mem_circle`, `pureGyration_three_affineIndependent`, `lemma1_circumsphere_eq`, `pureGyration_inscribed_angle`, `twoCircles_dichotomy`, `corollary1_exact_gyrocenter`, `corollary1_small_dt_limit`, `corollary1_large_dt_limit`, `corollary1_large_dt_diameter`, `altSmallStepAngle_half_sum`, `altSmallDtParam_altSmallStepAngle_eq`, `cos_cnRotAngle_altSmallDtParam`, `altSmallDtParam_large_limit`.
- **Section 3.4–3.5 & Appendix C**: `averagingTimeBound_iff`, `averagingTimeBound_largeDt_imp`, `anomalousGradBDrift_eq`, `anomDriftVel1`, `anomDriftVel2`, `anomalousGradBDrift_eq_anomDriftVel1_add_anomDriftVel2`, `anomalousGradBDrift_cn_eq_add`, `cross3_axis_rodriguesRotate`, `anomDisp2_mem_circle`, `anomDisp2_step_len_eq`, `anomDisp2_radius_le`, `anomDisp2_diameter_lt_of_bound`, `anomDisp1_mem_circle`, `anomDisp1_step_len_eq`, `anomDisp1_step_le`, `anomDisp1_radius_le`, `anomDisp1_diameter_lt_of_bound`, `pureGyration_alt_unitDir_halfStepVec`, `spatial_step_restriction_iff`, `spatial_step_restriction_diameters_lt`, `appendixC_anomalousDisp_circles_lt`, `spatial_step_restriction_largeDt_imp`, `adaptiveLargeDt_le_bounds`, `adaptiveLargeDt_lt_restrictions`.
- **Section 4 & 4.4**: `simoGonzalezField`, `cbfvStep_simoGonzalez_energy_eq`, `cos_gyroAverage_eq_besselJ`, `sinusoidE_gyroAverage_exbDrift`, `abs_besselJ_zero_sub_quadratic_le`, `initState_gyrocenter_eq_zero`, `gradStar_eq_gradShafranovOp`, `solovev_gradShafranovOp_eq`, `solovevGradStar_eq`, `tokamakBField_eq_cross3_grad_add_toroidal`, `tokamakEField_eq_smul_grad`, `tokamakField_orthogonal_grad_flux`, `solovevTokamak_properties`, `exists_tokamak_offAxis_orthogonality_witness`.

## Building

```bash
lake build
```
