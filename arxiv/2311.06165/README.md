# Basic Engagement Zones

Lean 4 formalization of *Basic Engagement Zones* (`arXiv:2311.06165v1`) by Alexander Von Moll and Isaac E. Weintraub.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Alexander Von Moll and Isaac E. Weintraub, *Basic Engagement Zones* (`main.tex`, `arXiv:2311.06165v1`, CC0 1.0), together with their formal repairs and machine-checked counterexample theorems in `namespace Papers.arxiv_2311_06165`.

### 1. Domain of Aspect Angle $\xi$ in Fast-Pursuer Range Formula

- **Source location**: `main.tex`, line 265 (Eq. (5)).
- **Note**: Eq. (5) prints the domain of the aspect angle $\xi$ as the two-point set $\xi \in \{ -\pi, \pi \}$ rather than the closed interval $\xi \in [-\pi, \pi]$ (cf. Eq. (10) at line 351, which writes $\xi \in [-\pi, \pi]$).
- **Formal repair**: `pursuitFastRho` (`Defs.lean`) and `mem_pursuitEZSet_iff_le_pursuitFastRho` (`PursuitEvasion.lean`) are stated and proved for all $\xi \in \mathbb{R}$, with `aspectAngle P₀ A₀ ψ_A ∈ Set.Ioc (-Real.pi) Real.pi ⊆ Set.Icc (-Real.pi) Real.pi`.

### 2. Terminal Heading Inequality for Slow-Pursuer Usable Part

- **Source location**: `main.tex`, line 316 (Section 2.2.2, *Slow Pursuer*).
- **Note**: The text writes that for a slow pursuer ($\mu > 1$), non-increasing terminal separation requires $\cos \psi_P^* \le \cos^{-1} \frac{1}{\mu}$, comparing $\cos \psi_P^*$ to the angle $\cos^{-1}(1/\mu)$ with reversed inequality direction (whereas line 319 uses the intended boundary value $\psi_P^* = \cos^{-1} \frac{1}{\mu}$). In the agent-aligned frame ($\psi_A = 0$), non-increasing terminal separation requires $\cos \psi_P^* \ge \frac{1}{\mu}$, i.e., $|\psi_P^*| \le \cos^{-1} \frac{1}{\mu}$ (and more generally $\cos(\psi_P^* - \psi_A) \ge \frac{1}{\mu}$, i.e., $\mathrm{angleDist}(\psi_A, \psi_P^*) \le \cos^{-1} \frac{1}{\mu}$).
- **Counterexample and formalization**: `counterexample_usablePart_paper_ineq` (`SlowPursuer.lean`) verifies that at $\mu = 2$ and $\psi_P^* = 0$ (with $\psi_A = 0$, pursuer heading aligned with the agent's heading), $\cos(0) = 1 \le \pi / 3 = \cos^{-1}(1/2)$. `pursuit_usable_part_cos_ge_inv_mu`, `pursuit_usable_part_cos_le_inv_mu` (the non-overshooting branch), and `pursuit_usable_part_touchAndGo_iff` (`SlowPursuer.lean`) formalize the exact directional cosine and angle-distance characterizations.

### 3. Trigonometric Function in Slow-Pursuer Crossover Aspect Angle $\xi_c$

- **Source location**: `main.tex`, line 338 (Eq. (9)).
- **Note**: Eq. (9) prints
  $$\xi_c = \pm \sin\!\left( \frac{(R + r)\sqrt{\mu^2 - 1}}{\mu R \sqrt{\mu^2 - 1 + r^2/R^2}} \right),$$
  applying $\sin$ to the ratio that is actually $\sin \xi_c$ (and furthermore $|\xi_c|$ can exceed $\pi / 2$ when $R(\mu^2 - 1) < r$, so $\arcsin$ alone does not recover $|\xi_c| \in (0, \pi - \cos^{-1}(1/\mu))$). Equating Eqs. (5) and (8) yields
  $$\cos |\xi_c| = \frac{R(\mu^2 - 1) - r}{\mu R \sqrt{\mu^2 - 1 + r^2/R^2}}, \qquad |\xi_c| = \cos^{-1}\!\left(\frac{R(\mu^2 - 1) - r}{\mu R \sqrt{\mu^2 - 1 + r^2/R^2}}\right).$$
- **Counterexample and formalization**: `pursuitPaperCrossoverAngle` (`Defs.lean`) preserves the printed expression and `pursuitCrossoverAngle` (`Defs.lean`) defines the repaired $\arccos$ formula. `counterexample_pursuitPaperCrossoverAngle` (`SlowPursuer.lean`) proves that at $\mu = 2, R = 1, r = 0$ the true crossover angle is $\pi / 6$ whereas `pursuitPaperCrossoverAngle 2 1 0 = Real.sin (1 / 2) ≠ Real.pi / 6`, and at $\mu = 2, R = 1, r = 5$ the true crossover angle exceeds $\pi / 2$. `pursuitFastRho_eq_pursuitTouchGoRho_at_crossover` (`SlowPursuer.lean`) proves that Eqs. (5) and (8) agree at $|\xi| = \text{pursuitCrossoverAngle}\,\mu\,R\,r$.

### 4. Unsquared Range Bound in Turret Reachability Disk $\mathcal{R}_T$

- **Source location**: `main.tex`, line 405 (Eq. (12)).
- **Note**: Eq. (12) prints $\mathcal{R}_T = \{ (x, y) \mid (x - x_T)^2 + (y - y_T)^2 \le R \}$ with unsquared $R$ on the right-hand side, whereas line 401 defines $\mathcal{R}_T$ as all points within Euclidean distance $R$ of $T$ (and line 434 uses $(x_{A_f}/R)^2 + (y_{A_f}/R)^2 = 1$).
- **Counterexample and formalization**: `turretPaperReachSet` (`Defs.lean`) preserves the printed inequality and `turretReachSet` (`Defs.lean`) uses $\le R^2$. `counterexample_turretPaperReachSet` (`TurretEvasion.lean`) shows that for $T_0 = (0, 0)$ and $R = 2$, the point $x = (2, 0)$ lies at distance $2 = R$ in `turretReachSet T₀ 2` but fails `turretPaperReachSet T₀ 2`.

### 5. Non-Necessity of Exit Neutralization in Proposition 1

- **Source location**: `main.tex`, lines 433–435 (`Proposition 1` in Section 3.2, *Turret EZ*).
- **Note**: `Proposition 1` asserts unconditionally that under the turret model (Section 3.1, Eq. (11)), the most limiting scenario for initial Agent positions $A_0$ occurs when $T$ turns at its maximum angular speed and neutralizes $A$ exactly when $A$ exits $\mathcal{R}_T$ on the right half-circle ($\cos \theta_f = x_{A_f}/R$, $\sin \theta_f = y_{A_f}/R$). While turning at maximum angular speed (or bang-off maximum-rate control) is indeed time-optimal for reaching any given look angle, neutralization can occur strictly in the interior or at entry of $\mathcal{R}_T$ even when $A$ cannot be neutralized at the exit of $\mathcal{R}_T$.
- **Counterexample and formalization**:
  - `counterexample_proposition1_fig4b` (`TurretEvasion.lean`): under the exact Fig. 4b parameters ($T_0 = (0, 0)$, $\theta_0 = 5\pi/6$, $\bar{\omega} = 1$, $v_A = 1/2$, $R = 1$, $\psi_A = 0$), the interior point $A_0 = (-1/5, 1/10)$ lies in `turretEZSet` (captured on the initial turret ray at $x_f = -\sqrt{3}/10$), whereas at exit time $t_{\mathrm{exit}}$ no admissible turret process can reach the exit look angle.
  - `counterexample_proposition1_axis` (`TurretEvasion.lean`): with $\theta_0 = \pi$, $A_0 = (-1/2, 0)$ is captured immediately at $t = 0$ (passing through the origin), whereas the turret cannot turn by $\pi$ before exit at $t_{\mathrm{exit}} = 3$.
  - `counterexample_proposition1_exterior` (`TurretEvasion.lean`): with $\theta_0 = 5\pi/6$, $v_A = 3/2$, $R = 1$, the exterior point $A_0 = (-19/20, 1/2)$ ($R < \mathrm{dist}(A_0, T_0)$) enters $\mathcal{R}_T$ and is captured on the initial ray at $(-\sqrt{3}/2, 1/2)$, yet cannot be neutralized at exit.
  - **Amended Proposition 1** (`TurretEvasion.lean`): `turret_max_turn_rate_optimal` and `turret_full_speed_minimal_time` formalize maximum-rate / bang-off time-optimality; `turretEZSet_iff_axis_or_exit_of_exit_maximizes` and `turretEZSet_eq_exit_iff_of_exit_maximizes` give the exact necessary and sufficient exit-limiting criterion whenever the chord objective $x \mapsto x - (v_A / \bar{\omega})\,\mathrm{angleDist}(\theta_0 - \psi_A, \arg(x, y_0))$ attains its maximum on $[-x_{\mathrm{exit}}, x_{\mathrm{exit}}]$ at $x_{\mathrm{exit}}$; and `turretEZSet_aligned_exit_limiting` and `turretEZSet_oppositeSide_exit_limiting` prove unconditionally that exit neutralization is necessary and sufficient whenever the turret is initially aligned with the Agent ($\theta_0 \equiv \psi_A \pmod{2\pi}$) or points to the opposite side of the Agent's line of motion ($y_0(\theta_0 - \psi_A) \le 0$ with $|\theta_0 - \psi_A| \le \pi/2$).

### 6. Unsquared Distances in Circumnavigation Time and *Reach* Radius in Table 1

- **Source location**: `main.tex`, line 481 (Eq. (15)) and line 510 (Table 1).
- **Note**:
  1. Eq. (15) prints $t_f^\bigcirc = \frac{1}{\mu}\bigl(\sqrt{\overline{PA_0} - \hat{R}^2} + \sqrt{\overline{PA_f} - \hat{R}^2} + \hat{R}|\theta_2 - \theta_1|\bigr)$ without squaring the distances $\overline{PA_0}$ and $\overline{PA_f}$ inside the square roots (whereas the tangent-segment lengths to a circle of radius $\hat{R}$ are $\sqrt{\overline{PA_0}^2 - \hat{R}^2}$ and $\sqrt{\overline{PA_f}^2 - \hat{R}^2}$).
  2. Table 1 (line 510) prints $\hat{R} = R$ in the *Reach* row, whereas line 528 explicitly defines the capturability-disk radius as $\hat{R} = R + r$.
- **Counterexample and formalization**: `circumnavPaperTime` (`Defs.lean`) preserves the printed unsquared formula and `circumnavTime` (`Defs.lean`) uses $\overline{PA_0}^2 - \hat{R}^2$ and $\overline{PA_f}^2 - \hat{R}^2$. `counterexample_circumnavPaperTime` (`PathPlanning.lean`) verifies the discrepancy on $P_0 = (0, 0), A_0 = (-2, 0), A_f = (2, 0), \hat{R} = 1$ (and shows $\overline{PA_0} - \hat{R}^2 < 0$ when $\hat{R} = 2, \overline{PA_0} = 3$), while `circumnavPath_isPiecewiseAdmissible` (`PathPlanning.lean`) proves that `circumnavTime` equals the exact travel time of the tangent-circle circumnavigation trajectory. `reachRadius` (`Defs.lean`) defines the *Reach* radius as $R + r$.

### 7. Fast-Pursuer Restriction and Point-Capture Degeneracy in Corollary 1

- **Source location**: `main.tex`, lines 238–240 (`Corollary 1` in Section 2.2, *Pursuit-Evasion EZ*).
- **Note**: `Corollary 1` states that the boundary of the EZ is the locus of initial Agent positions neutralized by a collision-course trajectory of length $R$. This holds in the fast-pursuer regime ($v_A \le v_P$, i.e., $\mu \le 1$); in the slow-pursuer regime ($v_P < v_A$, i.e., $\mu > 1$), the touch-and-go and capture-disk boundary arcs of the EZ correspond to Pursuer travel distances strictly less than $R$. Furthermore, in the fast-pursuer regime with point capture ($r = 0$) and equal speeds ($v_A = v_P$), $A_0 = P_0$ is a degenerate point where `aspectAngle P₀ P₀ ψ_A = Complex.arg 0 = 0`, so `pursuitFastRho 0 1 R 0 = 2 * R ≠ 0`.
- **Formalization**: `exists_collisionCourse_length_R_iff_eq_pursuitFastRho` and `frontier_pursuitEZSet_fast` (`PursuitEvasion.lean`) explicitly include the fast-pursuer hypothesis `v_A ≤ v_P` (while `mem_pursuitEZSet_iff_le_pursuitSlowRho` and `pursuitSlowRho_continuousOn` in `SlowPursuer.lean` handle the slow-pursuer EZ). `frontier_pursuitEZSet_fast` additionally assumes `0 < r ∨ v_A < v_P` to exclude the degenerate point-capture equal-speed case at $A_0 = P_0$, whereas `frontier_pursuitEZSet_fast_sdiff_singleton` holds away from `{P₀}` without that hypothesis.

## Source & Attribution

- **Title**: *Basic Engagement Zones*
- **Author(s)**: Alexander Von Moll, Isaac E. Weintraub
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2311.06165 (`arXiv:2311.06165v1`); arXiv math.OC (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, equations, and analytical table comparisons in the compiled TeX source (`main.tex`, `arXiv:2311.06165v1`) are formalized in `namespace Papers.arxiv_2311_06165` with zero `sorry`s and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Definition 1 — Engagement Zone)**: General engagement zone operator `engagementZone` for arbitrary normed inner-product state spaces, admissible piecewise-`C¹` control processes (`Dynamics.IsPiecewiseAdmissibleProcess`), horizon predicates, and neutralization sets, together with monotonicity in the neutralization set.
- **Section 2 (Pursuit-Evasion Engagement Zone)**:
  - Simple-motion planar kinematics, reachability disk (`pursuitReachSet`), and conservativeness under restricted pursuer control sets (`Remark 1`).
  - Straight-line collision-course optimality (`Lemma 1`, proved via triangle inequality and the Intermediate Value Theorem) and fast-pursuer boundary characterization (`Corollary 1`).
  - Fast-pursuer (`0 < μ ≤ 1`) Law-of-Cosines critical range `pursuitFastRho`, exact equivalence `mem_pursuitEZSet_iff_le_pursuitFastRho`, comparison with the cardioid approximation `pursuitOldRho`, and fixed-aspect circular slice duality.
  - Slow-pursuer (`μ > 1`) Usable Part terminal separation-rate condition (`pursuit_usable_part_cos_ge_inv_mu`, `pursuit_usable_part_cos_le_inv_mu`), Law-of-Sines travel distance `pursuitTravelDist`, touch-and-go boundary radius `pursuitTouchGoRho`, crossover aspect angle `pursuitCrossoverAngle`, and complete 3-regime piecewise slow-pursuer EZ characterization `mem_pursuitEZSet_iff_le_pursuitSlowRho`.
- **Section 3 (Turret-Evasion Engagement Zone)**:
  - Stationary range-limited turret kinematics, angular excursion bounds, and exact geodesic reachability via constant-rate and bang-off controls.
  - Exit turn-angle range `turretExitAngleRange` equivalence (`mem_turretExitAngleRange_iff_mod_rightHalf`), complete chord-intercept characterization (`mem_turretEZSet_iff_exists_chord_intercept`), and unbounded head-on capture corridor.
  - Counterexamples demonstrating that exit neutralization is not unconditionally necessary in `Proposition 1`, paired with repaired optimality and exit-limiting equivalences (`turret_max_turn_rate_optimal`, `turret_full_speed_minimal_time`, `turretEZSet_eq_exit_iff_of_exit_maximizes`, `turretEZSet_aligned_exit_limiting`, `turretEZSet_oppositeSide_exit_limiting`).
- **Section 4 (Application to Path Planning)**:
  - Continuous-time EZ-avoiding path planning feasibility (`IsEZFeasiblePath`), circumnavigation travel time (`circumnavTime`), and tangent entry/exit angles (`circumnavEntryAngle`, `circumnavExitAngle`).
  - Radius ordering and safety/heading-dependence theorems for the *Worst* (`(1 + μ) R + r`), *Reach* (`R + r`), and *Apol* (`(1 - μ) R + r`) circles, plus benchmark parameter verification from Table 1 / Fig. 5.
  - Explicit 3-phase tangent-circle circumnavigation trajectory (`circumnavPath`, `circumnavHeading`) certified admissible with exact travel time `circumnavTime` and EZ-feasible (`circumnavPath_isEZFeasiblePath`).
  - *Scope note on numerical NLP experiments*: Section 4 mentions solving a discrete collocation nonlinear program numerically via Ipopt/JuMP to generate the illustrative solver curve and solver percentages in Table 1 / Fig. 5; the formalization captures the continuous-time optimal control problem (`IsEZFeasiblePath`), analytical circumnavigation formulas, benchmark parameter identities, and constructive feasible paths, without binding an external numerical NLP solver.

## Module Structure

- [`Papers/arxiv_2311_06165.lean`](Papers/arxiv_2311_06165/): Top-level module importing all submodules.
- [`Papers/arxiv_2311_06165/Defs.lean`](Papers/arxiv_2311_06165/Defs.lean): Core definitions, `@[simp]`/`_def` unfolding APIs, and non-trivial concrete witnesses.
- [`Papers/arxiv_2311_06165/PursuitEvasion.lean`](Papers/arxiv_2311_06165/PursuitEvasion.lean): Section 2.1–2.2.1 pursuit-evasion model, `Remark 1`, `Lemma 1`, `Corollary 1`, fast-pursuer EZ, and cardioid comparison.
- [`Papers/arxiv_2311_06165/SlowPursuer.lean`](Papers/arxiv_2311_06165/SlowPursuer.lean): Section 2.2.2 slow-pursuer Usable Part, Law of Sines, crossover angle, and complete piecewise EZ characterization.
- [`Papers/arxiv_2311_06165/TurretEvasion.lean`](Papers/arxiv_2311_06165/TurretEvasion.lean): Section 3 turret kinematics, exit turn-angle range, chord characterization, `Proposition 1` counterexamples, and repaired optimality theorems.
- [`Papers/arxiv_2311_06165/PathPlanning.lean`](Papers/arxiv_2311_06165/PathPlanning.lean): Section 4 circumnavigation formulas, radius safety theorems, Table 1 benchmark verification, and feasible circumnavigation path construction.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`, `arXiv:2311.06165v1`) | Lean Declaration(s) in `Papers.arxiv_2311_06165` |
|:--- |:--- |
| Definition 1 (L132–135) | `engagementZone`, `mem_engagementZone_iff`, `engagementZone_mono_neutralization` |
| Eqs. (1)–(3) (L168–212) | `simpleMotionRHS`, `pursuitNeutralization`, `pursuitReachSet`, `simpleMotion_eq_of_const_heading`, `mem_pursuitReachSet_of_admissible` |
| Remark 1 (L221–223) | `pursuitEZ_mono_controlSet`, `pursuitEZ_subset_of_restricted_pursuer`, `pursuitEZSet_subset_of_restricted_pursuer` |
| Lemma 1 (L228–236) | `exists_collisionCourseTraj_of_mem_pursuitEZ`, `lemma1_notMem_pursuitEZSet_of_no_collisionCourse` |
| Corollary 1 (L238–240) | `exists_collisionCourse_length_R_iff_eq_pursuitFastRho`, `frontier_pursuitEZSet_fast`, `frontier_pursuitEZSet_fast_sdiff_singleton` |
| Eqs. (4), (5) (L246–266) | `pursuitEZ`, `pursuitEZSet`, `aspectAngle`, `pursuitFastRho`, `dist_agent_pursuer_sq_eq_lawOfCosines`, `mem_pursuitEZSet_iff_le_pursuitFastRho` |
| Eq. (6) & duality (L284–310) | `pursuitOldRho`, `pursuitFastRho_le_pursuitOldRho`, `pursuitFastRho_bounds`, `pursuitEZSet_fixed_aspect_is_closedBall` |
| Slow Pursuer Usable Part (L314–319) | `pursuit_usable_part_cos_ge_inv_mu`, `pursuit_usable_part_cos_le_inv_mu`, `pursuit_usable_part_touchAndGo_iff`, `counterexample_usablePart_paper_ineq` |
| Eqs. (7), (8) (L322–332) | `pursuitTravelDist`, `pursuitTravelDist_eq_of_lawOfSines`, `pursuitTouchGoRho`, `pursuitTouchGoRho_eq_of_arccos`, `pursuitTouchGoRho_at_pi_sub_arccos` |
| Eqs. (9), (10) (L336–352) | `pursuitCrossoverAngle`, `pursuitFastRho_eq_pursuitTouchGoRho_at_crossover`, `counterexample_pursuitPaperCrossoverAngle`, `pursuitSlowRho`, `mem_pursuitEZSet_iff_le_pursuitSlowRho`, `pursuitSlowRho_continuousOn` |
| Eqs. (11), (12) (L380–406) | `turretDynamics`, `turretReachSet`, `turret_angle_dist_le_of_admissible`, `exists_turret_admissible_reach`, `counterexample_turretPaperReachSet` |
| Head-on corridor & Eq. (13) (L414–430) | `mem_turretEZSet_of_headOn_corridor`, `mem_turretEZSet_of_headOn_axis`, `mem_turretExitAngleRange_iff_mod_rightHalf` |
| Proposition 1 (Section 3.2, L433–435) | `counterexample_proposition1_fig4b`, `counterexample_proposition1_axis`, `counterexample_proposition1_exterior`, `turret_max_turn_rate_optimal`, `turret_full_speed_minimal_time`, `turretEZSet_eq_exit_iff_of_exit_maximizes`, `turretEZSet_aligned_exit_limiting`, `turretEZSet_oppositeSide_exit_limiting` |
| Eqs. (14)–(16) (L459–490) | `IsEZFeasiblePath`, `circumnavTime`, `circumnavEntryAngle`, `circumnavExitAngle`, `counterexample_circumnavPaperTime`, `circumnavPath`, `circumnavHeading`, `circumnavPath_isPiecewiseAdmissible`, `circumnavPath_isEZFeasiblePath` |
| Eq. (17) & Table 1 (L496–546) | `ezPercentDiff`, `reachRadius`, `worstRadius`, `apolRadius`, `apolRadius_lt_reachRadius`, `reachRadius_lt_worstRadius`, `table1_benchmark_radii`, `notMem_pursuitEZSet_of_gt_worstRadius`, `notMem_pursuitEZSet_of_ge_reachRadius_of_outward`, `notMem_pursuitEZSet_on_apolCircle_iff_radialOutward` |

See `## Formalization Notes` for detailed formalization notes on statement discrepancies in `arXiv:2311.06165v1`.
