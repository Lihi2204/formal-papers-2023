# Formalization of `arXiv:2310.01203v1`: *Escape from an Orbiting Pursuer with a Nonzero Capture Radius*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records statement discrepancies and formalization notes encountered while formalizing Braulio Mora, Alexander Von Moll, Isaac Weintraub, David W. Casbeer, and Animesh Chakravarthy, *Escape from an Orbiting Pursuer with a Nonzero Capture Radius*, `arXiv:2310.01203v1` (2023-10-02, `ContainmentRingMoraACC24.tex`).

All counterexamples below are constructed on genuine planar trajectories in `EuclideanSpace ℝ (Fin 2)` satisfying every standing and local assumption of `arXiv:2310.01203v1` ($R > 0$, $\rho \ge 0$ or $\rho > 0$, $0 < v_P < v_E$, speed ratio $\gamma = v_P / v_E \in (0, 1)$, initial evader position inside the containment disk, and $a \in \{-1, 1\}$).

---

### 1. Section III-A, Equations (19), (23), (24), (34), and (35) (`ContainmentRingMoraACC24.tex`, lines 220, 246–261, 271–289, and 355–363): Clockwise vs. Counter-Clockwise Sign in Pursuer Angle Formulas

#### Compiled source statements (`arXiv:2310.01203v1`)

In Section II, Equation (2) (`ContainmentRingMoraACC24.tex`, line 151) and Equation (11) (line 188) define the pursuer's circular motion with direction parameter $a \in \{-1, 1\}$ ($a = -1$ for clockwise motion and $a = 1$ for counter-clockwise motion) by

$$\psi_P = \theta_P + a \frac{\pi}{2}, \qquad \dot{\theta}_P = a \frac{v_P}{R}.$$

Section III-A (`ContainmentRingMoraACC24.tex`, line 220) fixes clockwise motion ($a = -1$, so $\theta_P(t) = \theta_{P0} - (v_P / R) t$ decreases with time and worst-case capture maximizes $\theta_{P0} - \theta_F$, line 216). Consistently with $a = -1$, Equations (17), (18), and (21) write

$$d = R(\theta_{P0} - \theta_{Pf}), \qquad \frac{\overline{EF}}{v_E} = \frac{R(\theta_{P0} - \theta_{Pf})}{v_P}.$$

However, solving for $\theta_{P0}$ and $\theta_{Pf}$ in Equations (19), (23), (24), (34), and (35) writes minus signs:

$$\theta_{P0} = \theta_{Pf} - \frac{\gamma \overline{EF}}{R}, \qquad \theta_{Pf} = \theta_F - 2 \arcsin \frac{\rho}{2 R}, \qquad \theta_{P0} = \theta_F - \frac{\gamma \overline{EF}}{R} - 2 \arcsin \frac{\rho}{2 R},$$

and similarly $\theta_{Pf} = \theta_F - 2 \arcsin \frac{c}{2 R}$ and $\theta_{P0} = \theta_F - \frac{\gamma \overline{EI}}{R} - 2 \arcsin \frac{c}{2 R}$ for tangent capture.

#### Note

Solving $\overline{EF} / v_E = R(\theta_{P0} - \theta_{Pf}) / v_P$ with $\gamma = v_P / v_E$ yields $\theta_{P0} - \theta_{Pf} = +\gamma \overline{EF} / R$, i.e., $\theta_{P0} = \theta_{Pf} + \gamma \overline{EF} / R$ for clockwise motion ($a = -1$). Likewise, a clockwise pursuer ($\dot{\theta}_P = -v_P / R < 0$) approaching the exit point $\theta_F$ from larger angles reaches Euclidean distance $\rho$ from the exit point on the approach side at $\theta_{Pf} = \theta_F + 2 \arcsin(\rho / (2 R))$, giving $\theta_{P0} = \theta_F + \gamma \overline{EF} / R + 2 \arcsin(\rho / (2 R))$ for $a = -1$. The minus signs written in Equations (19), (23), (24), (34), and (35) correspond instead to counter-clockwise motion ($a = 1$, where $\dot{\theta}_P = +v_P / R > 0$). Under clockwise dynamics ($a = -1$), starting at $\theta_F - \gamma \overline{EF} / R$ or $\theta_F - \gamma \overline{EF} / R - 2 \arcsin(\rho / (2 R))$ places the pursuer clockwise past the exit point at $t = 0$ and moves it further away as $t$ increases, so capture never occurs.

Introducing the factor $-a$ unifies both directions ($a \in \{-1, 1\}$, $a^2 = 1$):

$$\theta_{P0}^{\mathrm{PC}} = \theta_F - a \frac{\gamma \overline{EF}}{R}, \qquad \theta_{Pf}^{\mathrm{EXC}} = \theta_F - a \cdot 2 \arcsin \frac{\rho}{2 R}, \qquad \theta_{P0}^{\mathrm{EXC}} = \theta_F - a \frac{\gamma \overline{EF}}{R} - a \cdot 2 \arcsin \frac{\rho}{2 R},$$

$$\theta_{Pf}^{\mathrm{TAC}} = \theta_F - a \cdot 2 \arcsin \frac{c}{2 R}, \qquad \theta_{P0}^{\mathrm{TAC}} = \theta_F - a \frac{\gamma \overline{EI}}{R} - a \cdot 2 \arcsin \frac{c}{2 R}.$$

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv_2310_01203/CaptureTypes.lean`)**:
  - `Papers.arxiv_2310_01203.erratum_pointCapture_literal_cw_fails`: on $R = 1$, $r = 2/5$, $\rho = 0$, $v_P = 1/2$, $v_E = 1$ ($\gamma = 1/2$), $a = -1$, and $\psi_E = 0$ ($\theta_F = 0$, $\overline{EF} = 3/5$), the literal value $\theta_{P0} = 0 - \frac{1}{2} \cdot \frac{3}{5} = -3/10$ satisfies `¬ CapturesBeforeEscape`.
  - `Papers.arxiv_2310_01203.erratum_excInitialAngle_literal_cw_fails`: on $R = 1$, $r = 2/5$, $\rho = 1/2$, $v_P = 1/2$, $v_E = 1$, $a = -1$, and $\psi_E = 0$, the literal value $\theta_{P0} = 0 - \frac{1}{2} \cdot \frac{3}{5} - 2 \arcsin(1/4)$ satisfies `¬ CapturesBeforeEscape`.
- **Amended statements (`Papers/arxiv_2310_01203/CaptureTypes.lean`)**:
  - `Papers.arxiv_2310_01203.pcInitialAngle`, `Papers.arxiv_2310_01203.pursuerPos_pcInitialAngle_exitTime`, and `Papers.arxiv_2310_01203.capturesBeforeEscape_zero_iff` prove exact point capture for $a^2 = 1$.
  - `Papers.arxiv_2310_01203.excFinalAngle`, `Papers.arxiv_2310_01203.excInitialAngle`, `Papers.arxiv_2310_01203.losDist_excInitialAngle_exitTime`, and `Papers.arxiv_2310_01203.capturesBeforeEscape_excInitialAngle` prove exact exit-point capture at distance $\rho$ for $a^2 = 1$.
  - `Papers.arxiv_2310_01203.tacFinalAngle`, `Papers.arxiv_2310_01203.tacInitialAngle`, `Papers.arxiv_2310_01203.tacPursuerPoint_eq_smul_unitDir_tacFinalAngle`, and `Papers.arxiv_2310_01203.capturesBeforeEscape_tacInitialAngle` prove exact tangent capture for $a^2 = 1$.

---

### 2. Section III-A3, Equation (32) (`ContainmentRingMoraACC24.tex`, lines 331–339): Omitted Square on $\sin \psi_E$ in Tangent-Capture Radicand

#### Compiled source statement (`arXiv:2310.01203v1`)

In Section III-A3, squaring and summing the vector-loop-closure equations yields the quadratic equation Equation (31) (`ContainmentRingMoraACC24.tex`, lines 331–333):

$$\overline{EI}^2 + (2 x_E \cos \psi_E)\overline{EI} + (x_E^2 + \rho^2 - 2 x_E \rho \sin \psi_E - R^2) = 0.$$

Applying the quadratic formula, Equation (32) (`ContainmentRingMoraACC24.tex`, lines 336–339) states:

$$\overline{EI} = -x_E \cos \psi_E \pm \sqrt{-x_E^2 \sin \psi_E + 2 x_E \rho \sin \psi_E - \rho^2 + R^2}.$$

#### Note

With $b = 2 x_E \cos \psi_E$ and $c = x_E^2 + \rho^2 - 2 x_E \rho \sin \psi_E - R^2$, the reduced discriminant is

$$\left(\frac{b}{2}\right)^2 - c = x_E^2 \cos^2 \psi_E - x_E^2 - \rho^2 + 2 x_E \rho \sin \psi_E + R^2 = -x_E^2 \sin^2 \psi_E + 2 x_E \rho \sin \psi_E - \rho^2 + R^2 = R^2 - (x_E \sin \psi_E - \rho)^2.$$

In Equation (32), the first term under the square root is printed as $-x_E^2 \sin \psi_E$ rather than $-x_E^2 \sin^2 \psi_E$. Whenever $x_E \neq 0$ and $\sin \psi_E \notin \{0, 1\}$ (for instance at the benchmark parameters $R = 1$, $x_E = 2/5$, $\rho = 1/2$, $\psi_E = 8\pi/5$ of `ContainmentRingMoraACC24.tex`, Figure 6, line 373), the unsquared expression fails the vector-loop quadratic equation and places the candidate pursuer point off the containment ring of radius $R$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2310_01203/CaptureTypes.lean`)**:
  - `Papers.arxiv_2310_01203.erratum_tacDist_literal_unsquared_sin_fails`: on $R = 1$, $r = 2/5$, $\rho = 1/2$, and $\psi_E = 8\pi/5$, proves that `tacDistLiteral` does not satisfy the vector-loop quadratic equation and that `evaderAxisInit (2/5) + tacDistLiteral ... • unitDir (8π/5) + tacPerpVec (1/2) (-1) (8π/5) ∉ containmentRing 1`.
- **Amended statements (`Papers/arxiv_2310_01203/CaptureTypes.lean`)**:
  - `Papers.arxiv_2310_01203.tacDiscriminant` and `Papers.arxiv_2310_01203.tacDist` use the exact reduced discriminant $-r^2 \sin^2 \psi_E - 2 a r \rho \sin \psi_E - \rho^2 + R^2 = R^2 - (r \sin \psi_E + a \rho)^2$, and `Papers.arxiv_2310_01203.tacDist_quadratic_eq`, `Papers.arxiv_2310_01203.tacPursuerPoint_mem_containmentRing`, and `Papers.arxiv_2310_01203.losDist_tacPursuerPoint_foot` verify the quadratic root identity, ring membership, and perpendicular distance $\rho$.

---

### 3. Section III-A3 (`ContainmentRingMoraACC24.tex`, lines 304–375): Tangent Capture Ray-Segment Guard and Range Ordering

- **Pre-exit tangent-foot condition (`tacDist ≤ exitDist`)**: In Section III-A3 (`ContainmentRingMoraACC24.tex`, line 347), the chord calculation $\overline{IF} = \overline{EF} - \overline{EI}$ implicitly assumes $\overline{EI} \le \overline{EF}$ so that the tangent foot $I$ lies on the evader's interior segment $[0, t_{\mathrm{exit}}]$. When $a = -1$ and $\sin \psi_E > 0$ (for example at $\psi_E = \pi/2$, $r = 2/5$, $\rho = 1/2$, $R = 1$), $(r \sin \psi_E - \rho)^2 < r^2 \sin^2 \psi_E$ yields $\overline{EI} > \overline{EF}$, so tangent capture occurs only past the exit boundary. Consequently `Papers.arxiv_2310_01203.capturesBeforeEscape_tacInitialAngle` and `Papers.arxiv_2310_01203.tacRange_le_worstCaseRange` explicitly include the sharp guard `tacDist r R ρ a ψE ≤ exitDist (evaderAxisInit r) R ψE`.
- **TAC vs. EXC range comparison (`ContainmentRingMoraACC24.tex`, line 365)**: The prose observation that tangent capture yields a shorter initial-angle range than exit-point capture holds at the paper's benchmark speed ratio $\gamma = 1/2$, proved in `Papers.arxiv_2310_01203.benchmark_tac_vs_exc_comparison`, whereas as $\gamma \to 0^+$ tangent capture exceeds exit-point capture whenever $\overline{EI} < \overline{EF}$ because $c = \sqrt{(\overline{EF} - \overline{EI})^2 + \rho^2} > \rho$, proved at $\gamma = 1/10$ in `Papers.arxiv_2310_01203.exists_gamma_tacRange_gt_excRange`. Both regimes are bounded by `worstCaseRange`, proved in `Papers.arxiv_2310_01203.excRange_le_worstCaseRange` and `Papers.arxiv_2310_01203.tacRange_le_worstCaseRange`.

---

### 4. Section III-A4 & Section III-B (`ContainmentRingMoraACC24.tex`, lines 376–406): Exact Variational Maximization Replacing Numerical Bisection

- In Section III-A4 (`ContainmentRingMoraACC24.tex`, line 376), the paper computes the touch-and-go capture angle numerically via bisection search between the TAC and EXC final angles. In `Papers/arxiv_2310_01203/WorstCaseCapture.lean`, this numerical procedure is replaced by an exact compact variational maximization over `captureConfigSet` under the non-triviality geometric guard $\|p_{E0}\| + \rho < R$ (which guarantees that the evader does not begin within $\rho$ of the containment ring and forces every capturing ring point into the open half-circle `0 < ⟪exitPoint pE0 R ψE, P⟫_ℝ`, via `inner_exitPoint_pos_of_capture`). Compactness and attainment (`isCompact_captureConfigSet`, `exists_maximizer_captureConfigSet`) yield the exact non-wrapping optimality bound (`not_capturesBeforeEscape_of_range_gt_worstCaseRange`), the EXC-vs-TGC dichotomy (`worstCase_exc_or_touchAndGo`), and the analytic exit-rate criterion (`touchAndGo_of_pos_exit_losRate`).

---

### 5. Section IV & Section V (`ContainmentRingMoraACC24.tex`, lines 407–459): Exact Parameter Regimes for Qualitative Observations

- **Center and small-radius pure-EXC regime (`ContainmentRingMoraACC24.tex`, line 424)**: In Section IV, the observation that moving $E$ toward the center reduces all captures to EXC holds precisely under $\rho^2 (v_E^2 + v_P^2) \le 4 R^2 v_P^2$ at the origin (`worstCaseRange_zero_eq_excRange_iff`) and $\rho^2 (v_E^2 + v_P^2) < 4 R^2 v_P^2$ on a uniform ball $\|p_{E0}\| < r_0$ (`exists_pos_radius_pure_exc_all_headings`) and open heading neighborhoods around $\psi_E \in \{0, \pi\}$ (`exists_nhds_zero_and_pi_pure_exc`, all in `ParametricStudy.lean`).
- **Small-$\rho$ pure-EXC regime (`ContainmentRingMoraACC24.tex`, line 417)**: Uniform pure-EXC for small capture radii $\rho \in (0, \rho_0)$ is proved under the sharp sub-speed-ratio condition $\|p_{E0}\| < (v_P / v_E) R$ (`exists_pos_rho_pure_exc_of_norm_lt`), while `worstCaseRange → pcRange` as $\rho \to 0^+$ holds for all $\|p_{E0}\| < R$ (`worstCaseRange_tendsto_pcRange_as_rho_zero`, `ParametricStudy.lean`).
- **Favorable-direction equivalence (`ContainmentRingMoraACC24.tex`, line 451)**: Shortest-arc `favorableDir` selection is proved equivalent to optimal direction choice outside the near-aim half-circle under `4 * vP ≤ Real.pi * vE` (covering the paper's benchmark $\gamma = 1/2$) and `Real.pi / 2 ≤ |signedAngularDiff θP0 (aimAngle pE0 R ψE)|` (`capturesBeforeEscape_favorableDir_iff_exists_dir_of_pi_div_two_le`, `Reachability.lean`).

## Source & Attribution

- **Title**: *Escape from an Orbiting Pursuer with a Nonzero Capture Radius*
- **Author(s)**: Braulio Mora, Alexander Von Moll, Isaac Weintraub, David W. Casbeer, and Animesh Chakravarthy
- **Copyright**: Copyright © 2023 Braulio Mora, Alexander Von Moll, Isaac Weintraub, David W. Casbeer, Animesh Chakravarthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.01203 (`arXiv:2310.01203v1`, submitted 2023-10-02); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2310_01203/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (including repaired sign and exponent conventions documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This directory formalizes the mathematical content of `arXiv:2310.01203v1` in Lean 4 (`v4.36.0`, `module` system) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. All paper-specific definitions, lemmas, and theorems are placed in `namespace Papers.arxiv_2310_01203` on the Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

- **Planar Containment Kinematics and Relative Polar ODEs (Section II)**:
  - Models the containment disk `containmentRegion R` (`Metric.closedBall 0 R`), open interior `containmentInterior R`, boundary ring `containmentRing R` (`Metric.sphere 0 R`), closed pursuer capture disk `captureZone pP ρ`, speed ratio $\gamma = v_P / v_E < 1$ (`speedRatio`), circular-orbit pursuer trajectories `pursuerPos`, constant-heading straight-line evader trajectories `evaderPos`, exact boundary exit distance/time/point (`exitDist`, `exitTime`, `exitPoint`), capture predicates `CapturesAt` and `CapturesBeforeEscape`, and invariance under normalizing $(v_P, v_E)$ to $(\gamma, 1)$ (`capturesBeforeEscape_iff_normalized`).
  - Derives the relative polar line-of-sight distance `losDist`, four-quadrant angle `losAngle` (`Real.arctan2` with open right-half-plane `Real.arctan` reduction), relative velocity angles `evaderRelAngle` and `pursuerRelAngle`, branch-cut-free distance rate $\dot{R}_{PE} = v_E \cos\phi_E - v_P \cos\sigma_P$ (`hasDerivAt_losDist`), and the four-state relative polar differential system (`hasDerivAt_relativePolarState_losAngle`, `hasDerivAt_relativePolarState`, and state redundancy `relativePolarState_redundancy`).
- **Point, Exit-Point, and Tangent Capture Configurations (Section III-A1–A3)**:
  - Formalizes aim-point chord lengths via the Law of Cosines (`aimChordDist`, `exitDist_evaderAxisInit_eq_aimChordDist`) and upper/lower half-ring inverse heading formulas (`aimHeading_eq_pi_sub_arccos`, `unitDir_aimHeading_eq_pi_add_arccos`).
  - Proves the exact modulo-$2\pi$ point-capture characterization (`capturesBeforeEscape_zero_iff`), exit-point capture (`losDist_excInitialAngle_exitTime`, `capturesBeforeEscape_excInitialAngle`), closed-form terminal exit-point distance rate (`excTerminalDistRate`, `hasDerivAt_losDist_excInitialAngle_exitTime`), analytical interior two-crossing capture when `0 < excTerminalDistRate` (`exists_earlier_strict_capture_of_excTerminalDistRate_pos` and benchmark `benchmark_exc_earlier_capture`), vector-loop-closure tangent capture (`tacDist_quadratic_eq`, `tacPursuerPoint_eq_smul_unitDir_tacFinalAngle`, `capturesBeforeEscape_tacInitialAngle`), and the benchmark comparison `tacRange < excRange` at $\gamma = 1/2$ (`benchmark_tac_vs_exc_comparison`) alongside its low-speed reversal at $\gamma = 1/10$ (`exists_gamma_tacRange_gt_excRange`). See [Formalization Notes](#formalization-notes) for the clockwise/counter-clockwise sign unification and the reduced tangent-capture discriminant.
- **Touch-and-Go Capture and Worst-Case Capture Variational Dichotomy (Section III-A4 & III-B)**:
  - Defines `IsTouchAndGoCapture` ($t \in (0, t_{\mathrm{exit}})$, $R_{PE}(t) = \rho$, $\dot{R}_{PE}(t) = 0$, and $R_{PE}(s) \ge \rho$ on $[0, t_{\mathrm{exit}}]$) and proves Fermat's grazing derivative theorem `hasDerivAt_zero_of_local_grazing`.
  - Proves the half-circle inner-product bound $R(R - \rho) \le \langle F, P \rangle$ (`inner_exitPoint_ge_of_capture`) whenever $\|p_{E0}\| + \rho < R$, constructs the compact non-wrapping configuration space `captureConfigSet` and supremum `worstCaseRange`, proves exact non-wrapping optimality (`not_capturesBeforeEscape_of_range_gt_worstCaseRange`), and establishes the Section III-B dichotomy `worstCase_exc_or_touchAndGo`: every worst-case capture maximizer is either an exit-point capture ($t^* = t_{\mathrm{exit}}$, $\phi^* = 2\arcsin(\rho/(2R))$) or an interior touch-and-go capture (`IsTouchAndGoCapture`).
- **Unified Range Ordering and Parametric Sensitivity Study (Section III-B & Section IV)**:
  - Establishes `excRange ≤ worstCaseRange`, `tacRange ≤ worstCaseRange`, the three-way strict benchmark ordering `tacRange < excRange < worstCaseRange` at $(R, r, \rho, \gamma, \psi_E) = (1, 2/5, 1/2, 1/2, 8\pi/5)$ (`benchmark_tac_lt_exc_lt_worstCase`), exact exit-point capture optimality at the origin (`worstCaseRange_zero_eq_excRange_iff` iff $\rho^2(v_E^2 + v_P^2) \le 4 R^2 v_P^2$) and along radial horizontal escapes $\psi_E \in \{0, \pi\}$ with open-neighborhood stability (`exists_nhds_zero_and_pi_pure_exc`, `benchmark_heading_regime_exc_and_tgc`).
  - Proves all three parametric sensitivity laws of Section IV: Topkis supermodularity of optimal capture times $t_1^* \le t_2^*$ and evader radial norms $\|p_E(t_1^*)\| \le \|p_E(t_2^*)\|$ as pursuer speed $v_P$ increases (`optimal_captureTime_and_norm_mono_vP`), boundary-annulus confinement $R - \rho \le \|p_E(t^*)\| \le R$ with $\rho \to 0^+$ convergence to `pcRange` (`worstCaseRange_tendsto_pcRange_as_rho_zero`) and a uniform positive pure-EXC threshold $\rho_0 > 0$ when $\|p_{E0}\| < (v_P / v_E) R$ (`exists_pos_rho_pure_exc_of_norm_lt`), and a uniform small-radius neighborhood $\|p_{E0}\| < r_0$ around the center where all headings realize pure exit-point capture when $\rho^2(v_E^2 + v_P^2) < 4 R^2 v_P^2$ (`exists_pos_radius_pure_exc_all_headings`).
- **Escape Reachability and Multi-Pursuer Team Analysis (Section V & Section VI)**:
  - Defines `captureHeadingSet`, `escapeHeadingSet`, `teamCaptureHeadingSet`, and `teamEscapeHeadingSet`; proves openness of `escapeHeadingSet` and closedness of `captureHeadingSet`; and proves that against any single slower pursuer with $\|p_{E0}\| + \rho < R$ and $0 \le v_P < v_E$, there exists an explicit nonempty open interval of viable escape headings (`guaranteedEscapeHeading_mem_escapeHeadingSet`, `exists_open_interval_subset_escapeHeadingSet`).
  - Formalizes consecutive and evenly located clockwise two-pursuer teams (`twoPursuerCWAngles`, `evenSymmetricAngles`, `exists_strict_superset_twoPursuer_cw`, `exists_open_interval_teamEscape_consecutive`), horizontal-axis reflection symmetry for opposite-direction teams (`capturesBeforeEscape_neg_evaderAxisInit_iff`, `neg_mem_teamCaptureHeadingSet_evenOpposite_iff`), and shortest-arc favorable-direction selection (`signedAngularDiff`, `favorableDir`, `favorableCaptureHeadingSet`, `capturesBeforeEscape_favorableDir_iff_exists_dir_of_pi_div_two_le`, `exists_heading_favorable_strict_gain`).

## Module Mapping

| Source Section (`ContainmentRingMoraACC24.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section II (lines 136–212, Eqs. (1)–(13)) | Planar containment region, circular pursuer & straight-line evader ODEs, speed normalization, exit time/point, circle-chord angles, relative polar coordinates & state-space ODEs | [`Kinematics.lean`](Papers/arxiv_2310_01203/Kinematics.lean) |
| Section III-A1–A3 (lines 213–375, Eqs. (14)–(35)) | Aim-point Law of Cosines & inverse heading, point capture, exit-point capture & terminal distance rate, interior two-crossing capture, vector-loop tangent capture, formalization notes counterexamples & range comparisons | [`CaptureTypes.lean`](Papers/arxiv_2310_01203/CaptureTypes.lean) |
| Section III-A4 & III-B (lines 376–406) | Touch-and-go capture, Fermat grazing theorem, half-circle inner-product bound, compact `captureConfigSet`, `worstCaseRange`, non-wrapping optimality, EXC-vs-TGC dichotomy | [`WorstCaseCapture.lean`](Papers/arxiv_2310_01203/WorstCaseCapture.lean) |
| Section III-B & Section IV (lines 398–431) | Three-way `tacRange < excRange < worstCaseRange` benchmark, radial/center pure-EXC characterizations, open-neighborhood stability at $0$ and $\pi$, Topkis speed-ratio supermodularity, small-$\rho$ & small-$r$ pure-EXC thresholds | [`ParametricStudy.lean`](Papers/arxiv_2310_01203/ParametricStudy.lean) |
| Section I, Section V, Section VI (lines 88–134, 432–465) | Open escape & closed capture heading sets, guaranteed viable escape arc against one slower pursuer, consecutive & evenly located two-pursuer teams, CW/CCW reflection symmetry, shortest-arc `favorableDir` selection | [`Reachability.lean`](Papers/arxiv_2310_01203/Reachability.lean) |
