# Design of the Impulsive Goodwin's Oscillator: A Case Study

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Reversed Inequality Direction for $p_F$ in Section IV, Equation (18) and Line 660

- **Location in compiled source (`arXiv:2305.11136v1`)**:
  `acc23_extended.tex`, Section IV, Equation (18) (lines 651–653) and the unnumbered display on
  lines 659–661.
- **Printed statement**:
  With $\eta_F = (z_0 / h_F)^{p_F}$ and $\theta_F = \frac{k_4 p_F}{2 z_0 F'(z_0)}$ (line 640), the
  quadratic equation $\eta_F^2 + 2(1 + \theta_F)\eta_F + 1 = 0$ (line 644) has roots
  $\eta_{F, 1, 2} = -(\theta_F + 1) \pm \sqrt{\theta_F(\theta_F + 2)}$ (line 648). To ensure that
  both roots are real and positive ($\theta_F < -2$), Equation (18) (line 652) writes:
  $$0 < p_F < -\frac{4 z_0 F'(z_0)}{k_4},$$
  and lines 654–661 note that the condition $\theta_F + 1 < 0$ yields the weaker inequality:
  $$0 < p_F < -\frac{2 z_0 F'(z_0)}{k_4}.$$
- **Note**:
  Under the paper's standing assumptions for the Hill amplitude-modulation function $F$
  ($k_4 > 0$, $z_0 > 0$, $p_F > 0$, and $F'(z_0) < 0$), the quantity $2 z_0 F'(z_0)$ is strictly
  negative. Multiplying the inequalities $\theta_F = \frac{k_4 p_F}{2 z_0 F'(z_0)} < -2$ and
  $\theta_F < -1$ by $\frac{2 z_0 F'(z_0)}{k_4} < 0$ reverses the inequality direction:
  $$\theta_F < -2 \iff p_F > -\frac{4 z_0 F'(z_0)}{k_4} > 0, \qquad
    \theta_F + 1 < 0 \iff p_F > -\frac{2 z_0 F'(z_0)}{k_4} > 0.$$
  Conversely, whenever $0 < p_F < -\frac{4 z_0 F'(z_0)}{k_4}$, one has $-2 < \theta_F < 0$, so the
  discriminant $\theta_F(\theta_F + 2) < 0$ is strictly negative, the quadratic
  $\eta_F^2 + 2(1 + \theta_F)\eta_F + 1 = (\eta_F + 1 + \theta_F)^2 - \theta_F(\theta_F + 2) > 0$
  has no real roots, and no positive threshold $h_F > 0$ can achieve the target derivative
  $F'(z_0)$. In particular, for the paper's own Section IV numerical parameters
  ($k_4 = 2.0$, $z_0 = 6.8330$, $F'(z_0) = -0.1143$), the threshold is
  $-\frac{4 z_0 F'(z_0)}{k_4} = 1.5620238$: the paper's chosen exponent $p_F = 2$ (line 662)
  satisfies the amended inequality $p_F > 1.5620238$ (giving $\theta_F \approx -2.5608 < -2$ and
  $h_F \approx 4.112$), whereas any $p_F \in (0, 1.5620238)$ (such as $p_F = 1$) satisfies the
  printed inequality (18) and admits no real solution $h_F > 0$.
- **Lean counterexample & disproof**:
  - `Papers.arxiv_2305_11136.no_real_etaF_of_printed_eq_p_F`
    (`Papers/arxiv_2305_11136/DesignAndBifurcation.lean`): proves for all $k_4 > 0, z_0 > 0,
    F'_0 < 0$ and $0 < p_F < -\frac{4 z_0 F'_0}{k_4}$ that $-2 < \theta_F < 0$,
    $\theta_F(\theta_F + 2) < 0$, $\eta^2 + 2(1 + \theta_F)\eta + 1 > 0$ for all $\eta \in \mathbb{R}$,
    and $\operatorname{hillFDeriv}(k_4, h_F, p_F, z_0) \neq F'_0$ for all $h_F > 0$.
  - `Papers.arxiv_2305_11136.counterexample_printed_eq_p_F_paper_parameters`
    (`Papers/arxiv_2305_11136/DesignAndBifurcation.lean`): instantiates the disproof on the paper's
    own Section IV parameters ($k_4 = 2$, $z_0 = 6.8330$, $F'_0 = -0.1143$) at $p_F = 1 \in
    (0, 1.5620238)$ and verifies that the paper's choice $p_F = 2 > 1.5620238$ satisfies the
    amended condition.
- **Sharp amended statement in Lean**:
  - `Papers.arxiv_2305_11136.thetaF_lt_neg_two_iff_p_gt` and
    `Papers.arxiv_2305_11136.etaFRoot_pos_and_hillFDeriv_eq_of_p_gt`
    (`Papers/arxiv_2305_11136/DesignAndBifurcation.lean`).

## Source & Attribution

- **Title**: *Design of the Impulsive Goodwin's Oscillator: A Case Study*
- **Author(s)**: Alexander Medvedev, Anton V. Proskurnikov, Zhanybai T. Zhusubaliyev
- **Copyright**: Copyright © 2023 Alexander Medvedev, Anton V. Proskurnikov, Zhanybai T. Zhusubaliyev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.11136 (`arXiv:2305.11136v1`); DOI: https://doi.org/10.1016/j.ifacol.2023.10.368; IFAC-PapersOnLine, Volume 56, Issue 2, 2023, Pages 6660-6665
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of `arXiv:2305.11136v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or megatheorems. All
declarations are isolated inside `namespace Papers.arxiv_2305_11136` and stated on canonical
shared carriers (`Matrix (Fin 3) (Fin 3) ℝ`, `Fin 3 → ℝ`, `NormedSpace.exp`, `Matrix.IsMetzler`,
`Matrix.IsHurwitzStable`, `Matrix.IsSchurStable`, `Matrix.IsObservable`,
`Dynamics.IsDiscreteLocallyAsymptoticallyStable`, `HasDerivAt`, `HasFDerivAt`).

In Section IV, Equation (18) (line 652 of `acc23_extended.tex`) and the weaker condition on
line 660 print $0 < p_F < -\frac{4 z_0 F'(z_0)}{k_4}$ and
$0 < p_F < -\frac{2 z_0 F'(z_0)}{k_4}$, omitting the inequality-direction reversal required when
multiplying $\theta_F < -2$ and $\theta_F + 1 < 0$ by $F'(z_0) < 0$. Both the repaired positive-root
inversion theorem (`etaFRoot_pos_and_hillFDeriv_eq_of_p_gt` under
$p_F > -\frac{4 z_0 F'(z_0)}{k_4} > 0$) and the disproof / paper-parameter counterexample to the
printed inequality direction (`no_real_etaF_of_printed_eq_p_F`,
`counterexample_printed_eq_p_F_paper_parameters`) are formalized in
`Papers/arxiv_2305_11136/DesignAndBifurcation.lean` and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Topic | Lean Module |
|:--- |:--- |:--- |
| Section II-A (eqs. (1), (3)) | 3D LTI Goodwin plant $(A, B, C)$, relative degree $3$, Metzler & Hurwitz stability | `Papers/arxiv_2305_11136/DividedDifferences.lean` |
| Section III-A | Divided differences, Mean Value Theorems, 3D Opitz matrix representation, $\mathrm{e}^{t A}$ | `Papers/arxiv_2305_11136/DividedDifferences.lean` |
| Section II-B & Section III-B (Proposition 2, eqs. (5)–(7), (11)–(12)) | Impulse-to-impulse map $Q$, $\mu(z)$, resolvent $(\mathrm{e}^{-T A} - I_3)^{-1}$, closed-form positive fixed point $X$ | `Papers/arxiv_2305_11136/FixedPoint.lean` |
| Section II-B & Section III-C (Proposition 1 Part 1, eqs. (6)–(9)) | Auxiliary function $\nu(z) = z \mu(z)$, strict decrease of $g(T) = C(\mathrm{e}^{-T A} - I_3)^{-1} B$, unique positive 1-cycle | `Papers/arxiv_2305_11136/OneCycleExistence.lean` |
| Section II-B & Section III-C (Proposition 1 Part 2, Proposition 3, Remark 1, Lemma 1, Proposition 4, eqs. (10), (13)–(14)) | Fréchet derivative $Q'(X)$, local asymptotic stability, static output feedback $Q'(X) = \mathrm{e}^{T A} + K C$, observability, [FGL98] Schur criterion, $\operatorname{tr} Q'(X)$, $\det Q'(X)$, $M(Q'(X))$ | `Papers/arxiv_2305_11136/Stability.lean` |
| Section III-D, Section IV, Section V (eqs. (15)–(18)) | 7-step IGO design procedure, Hill functions $\Phi, F$, quadratic parameter inversion for $h_\Phi, h_F$, repaired eq. (18) & counterexample, coupled bifurcation $h(a_3)$ & convergence time $\tau = 1 / |\ln r_0|$ | `Papers/arxiv_2305_11136/DesignAndBifurcation.lean` |

## Statement-by-Statement Fidelity Table

| Paper Item | Source Location (`acc23_extended.tex`) | Informal Statement Summary | Lean Declaration (`namespace Papers.arxiv_2305_11136`) | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Equation (1) & Plant Properties | Section II-A, lines 105–132 | Continuous 3D Goodwin plant matrix $A$, input vector $B$, output row $C$; $A$ is Metzler and Hurwitz stable for $a_1, a_2, a_3 > 0$ | `plantMatrix`, `inputVec`, `outputRow`, `plantMatrix_isMetzler`, `plantMatrix_isHurwitzStable` | `DividedDifferences.lean` | Exact | Stated on `Matrix (Fin 3) (Fin 3) ℝ`, `Matrix.IsMetzler`, `Matrix.IsHurwitzStable` |
| Equation (3) | Section II-A, line 153 | Relative degree $3$ of $(A, B, C)$: $C B = C A B = 0$ and $C A^2 B = g_1 g_2 \neq 0$ | `outputCoord_inputVec`, `outputCoord_plantMatrix_inputVec`, `outputCoord_plantMatrix_sq_inputVec`, `outputCoord_plantMatrix_sq_inputVec_ne_zero` | `DividedDifferences.lean` | Exact | Direct evaluation on `Fin 3 → ℝ` |
| Section III-A (Divided Differences & Opitz Formula) | Section III-A, lines 281–372 | First and second divided differences $f[z_1, z_2]$, $f[z_1, z_2, z_3]$, Lagrange expansion, Leibniz rule, Mean Value Theorem, Opitz matrix representation $f(A)$, and explicit $\mathrm{e}^{t A}$ | `divDiff1`, `divDiff2`, `divDiff2_eq_sum_lagrange`, `divDiff2_mul`, `exists_iteratedDeriv_two_eq_divDiff2`, `opitzMatrix`, `exp_smul_plantMatrix_eq_opitzMatrix`, `exp_smul_plantMatrix_apply`, `exp_smul_plantMatrix_lower_pos` | `DividedDifferences.lean` | Exact | Proved via power-series convergence `Matrix.exp_series_hasSum_exp_apply` |
| Equations (5)–(6) & Fixed-Point Equivalence | Section II-B, lines 183–191 | Impulse-to-impulse map $Q(\xi) = \mathrm{e}^{\Phi(C\xi) A}(\xi + F(C\xi) B)$ and 1-cycle fixed-point equation $Q(X) = X$ | `impulseMap`, `impulseMap_fixedPoint_iff` | `FixedPoint.lean` | Exact | Stated on `Fin 3 → ℝ` and `NormedSpace.exp` |
| Proposition 2 (eqs. (11)–(12)) | Section III-B, lines 387–424 | For fixed $T = \Phi(z_0) > 0$ and $\lambda = F(z_0) > 0$, $X = \lambda(\mathrm{e}^{-T A} - I_3)^{-1} B$ has closed-form divided-difference coordinates in $\mu(z) = 1/(\mathrm{e}^{-z}-1)$ and is entrywise strictly positive ($X > 0$) | `muAux`, `inv_exp_neg_smul_plantMatrix_sub_one`, `fixedPointVec`, `fixedPointVec_eq_iff`, `fixedPointVec_apply_zero`, `fixedPointVec_apply_one`, `fixedPointVec_apply_two`, `fixedPointVec_pos` | `FixedPoint.lean` | Exact | Proves both resolvent inversion and divided-difference coordinate formulas |
| Proposition 1, Part 1 (eqs. (7)–(9)) | Section II-B & Section III-C, lines 191–227, 450–459 | Partial-fraction expansion $z_0 = \lambda \sum_{i=1}^3 \frac{\alpha_i}{\mathrm{e}^{a_i T} - 1}$, strict decrease of $g(T) = C(\mathrm{e}^{-T A} - I_3)^{-1} B$, and existence and uniqueness of the positive 1-cycle fixed point $X$ for continuous increasing $\Phi > 0$ and decreasing $F > 0$ | `alphaCoeff`, `fixedPointOutput_eq_sum_alphaCoeff`, `nuAux`, `unitOutputGain`, `hasDerivAt_unitOutputGain_and_neg`, `unitOutputGain_strictAntiOn`, `existsUnique_positive_oneCycle_fixedPoint` | `FixedPoint.lean`, `OneCycleExistence.lean` | Exact | Proved via strict concavity of $\nu(z) = z/(\mathrm{e}^{-z}-1)$ on $(-\infty, 0)$ and IVT |
| Proposition 1, Part 2 (eq. (10)) | Section II-B, lines 197–213 | Jacobian $Q'(X) = \mathrm{e}^{T A} + (A X \Phi'(z_0) + \mathrm{e}^{T A} B F'(z_0)) C$ at a fixed point $X$, and local asymptotic stability of $X$ when $Q'(X)$ is Schur stable | `impulseMapJacobian`, `hasFDerivAt_impulseMap_of_fixedPoint`, `isDiscreteLocallyAsymptoticallyStable_impulseMap_of_isSchurStable` | `Stability.lean` | Exact | Connected to `HasFDerivAt` and `Dynamics.IsDiscreteLocallyAsymptoticallyStable` |
| Proposition 3 (eqs. (13)–(14)) | Section III-C, lines 428–468 | Feedback decomposition $Q'(X) = \mathrm{e}^{T A} + (F'(z_0) J + \Phi'(z_0) D) C$ with $J = \mathrm{e}^{T A} B > 0$ and $D = A X = \lambda T^{-1} \nu(T A) B < 0$ | `feedbackVecJ`, `feedbackVecD`, `feedbackGainVec`, `impulseMapJacobian_eq_exp_add_feedback`, `feedbackVecJ_eq_first_col`, `feedbackVecJ_pos`, `feedbackVecD_eq_smul_opitzMatrix_nuAux`, `feedbackVecD_neg` | `Stability.lean` | Exact | All coordinates and signs proved via divided differences of $\mathrm{e}^z$ and $\nu(z)$ |
| Observability of $(\mathrm{e}^{T A}, C)$ & Remark 1 | Section III-C, lines 469–479 | Kalman observability of $(\mathrm{e}^{T A}, C)$, entrywise non-positivity $K = F'(z_0) J + \Phi'(z_0) D \le 0$ for $F'(z_0) \le 0, \Phi'(z_0) \ge 0$, and Schur stability at $F'(z_0) = \Phi'(z_0) = 0$ | `isObservable_exp_smul_plantMatrix_outputRow`, `feedbackGainVec_nonpos`, `feedbackGainVec_neg`, `isSchurStable_exp_smul_plantMatrix`, `isSchurStable_impulseMapJacobian_zero_slopes` | `Stability.lean` | Exact | Stated on `Matrix.IsObservable` and `Matrix.IsSchurStable` |
| Lemma 1 | Section III-C, lines 482–496 | $3 \times 3$ Schur stability criterion of [FGL98] in terms of $\det A$, $\operatorname{tr} A$, and $M(A) = m_{11}(A) + m_{22}(A) + m_{33}(A)$ | `principalMinor11`, `principalMinor22`, `principalMinor33`, `principalMinorSumM`, `principalMinorSumM_eq_principalMinorSum_two`, `isSchurStable_iff_fgl` | `Stability.lean` | Exact | Bridged to `Matrix.isSchurStable_fin_three_iff_jury` and `Matrix.principalMinorSum` |
| Proposition 4 | Section III-C, lines 503–538 | Explicit affine formulas in $(F'(z_0), \Phi'(z_0))$ for $\operatorname{tr} Q'(X)$, $\det Q'(X)$, and $M(Q'(X))$ (with $C \mathrm{e}^{-T A} J = C B = 0$) | `trace_impulseMapJacobian`, `outputCoord_exp_neg_mulVec_feedbackVecJ`, `det_impulseMapJacobian`, `psiLinearForm`, `psi1Coeff`, `psi2Coeff`, `principalMinorSumM_impulseMapJacobian` | `Stability.lean` | Exact | Proved via rank-1 perturbation determinant $\det(I_3 + w C) = 1 + C w$ |
| Section III-D (Steps 1–7) | Section III-D, lines 540–550 | Soundness of the 7-step IGO design procedure yielding an entrywise positive, locally asymptotically stable 1-cycle fixed point $X$ | `designAlgorithm_soundness` | `DesignAndBifurcation.lean` | Exact | Synthesizes Propositions 1–4 and Lemma 1 |
| Section IV (Hill Functions & Parameter Inversion, eqs. (15)–(18)) | Section IV, lines 567–665 | Hill functions $\Phi(z), F(z)$, bounds $k_1 < \Phi(z) < k_1 + k_2$ and $k_3 < F(z) < k_3 + k_4$, derivatives, trace bound $|\operatorname{tr} Q'(X)| < 1$, quadratic inversion for $h_\Phi$ and $h_F$, and offset calibration | `hillPhi`, `hillF`, `hillPhi_mem_Ioo`, `hillF_mem_Ioo`, `hasDerivAt_hillPhi`, `hasDerivAt_hillF`, `isSchurStable_of_abs_trace_lt_one_of_det_eq_zero`, `hillPhiDeriv_eq_iff_quadratic`, `etaPhiRoot_pos_and_hillPhiDeriv_eq`, `hillFDeriv_eq_iff_quadratic`, `thetaF_lt_neg_two_iff_p_gt`, `etaFRoot_pos_and_hillFDeriv_eq_of_p_gt`, `no_real_etaF_of_printed_eq_p_F`, `counterexample_printed_eq_p_F_paper_parameters`, `hillPhi_and_hillF_offset_calibration` | `DesignAndBifurcation.lean` | Repaired (eq. (18)) | See `## Formalization Notes` for the reversed inequality sign in eq. (18) and line 660 |
| Section V | Section V, lines 773–865 | Coupled Hill bifurcation relations $h_\Phi = h_F = h$, $\Phi'(z) = -(k_2/k_4) F'(z)$, closed-form $h(a_3)$, multiplier radius $r_0$, Lyapunov exponent $\Lambda = \ln r_0$, and convergence time $\tau = 1/|\Lambda|$ | `hillPhiDeriv_eq_neg_div_mul_hillFDeriv`, `coupledHill_normalized_sum_eq_one`, `coupledHill_interpolation_iff`, `multiplierRadius`, `lyapunovExponent`, `convergenceTime`, `rpow_convergenceTime_eq_exp_neg_one`, `strictMonoOn_convergenceTime` | `DesignAndBifurcation.lean` | Exact | Includes $r_0^{\tau} = \mathrm{e}^{-1}$ decay-time identity and strict monotonicity on $(0, 1)$ |
