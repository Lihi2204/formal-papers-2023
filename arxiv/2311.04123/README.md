# Characterization of Singular Arcs in Spacecraft Trajectory Optimization (`arXiv:2311.04123v1`)

Lean 4 (`v4.36.0`) formalization of the analytical theory of singular arcs in fuel-optimal
low-thrust two-body spacecraft trajectory optimization from Andrea Carlo Morelli, Carmine
Giordano, Riccardo Bonalli, and Francesco Topputo, *Characterization of Singular Arcs in
Spacecraft Trajectory Optimization* (`arXiv:2311.04123v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below refer to the compiled LaTeX source of Andrea Carlo Morelli, Carmine Giordano,
Riccardo Bonalli, and Francesco Topputo, *Characterization of Singular Arcs in Spacecraft
Trajectory Optimization*, `arXiv:2311.04123v1` (2023-11-07).

---

### 1. Drift Vector Position Block in Vectorial Form (Section 2, Eq. (3))

- **Source location**: Section 2 (`02_problem.tex`), Eq. (3), immediately following Eq. (2).
- **Note**: The drift vector field $\mathbf{f}(\mathbf{x})$ for $\mathbf{x} = [\mathbf{r}, \mathbf{v}, m]$ is written with $\mathbf{0}$ in its first block:
  $$\mathbf{f}(\mathbf{x}) = \begin{bmatrix} \mathbf{0} \\ -\mu \frac{\mathbf{r}}{\|\mathbf{r}\|^3} \\ 0 \end{bmatrix},$$
  whereas the coordinate system in Eq. (1) specifies $\dot{x} = v_x$, $\dot{y} = v_y$, $\dot{z} = v_z$ (so $\dot{\mathbf{r}} = \mathbf{v}$).
- **Formalization**: `twoBodyDrift3D` and `isTwoBodyStateSol3D_iff_vectorial` in
  `Papers/arxiv_2311_04123/Problem.lean` use $\mathbf{v}$ in the position block of $\mathbf{f}(\mathbf{x})$, matching Eq. (1).

---

### 2. Singular Throttle Interval (Section 2, Eq. (13))

- **Source location**: Section 2 (`02_problem.tex`), Eq. (13).
- **Note**: When $S = 0$, the piecewise formula writes $c^* \in (0, 1)$, whereas the
  admissible control bound in Eq. (7) is $0 \le c \le 1$. When $S = 0$, every
  $c \in [0, 1]$ maximizes $S c = 0$, so the endpoints $c = 0$ and $c = 1$ remain admissible
  controls satisfying Pontryagin's maximization condition (note that the source paper's proof of
  Theorem 2.2(a) treats $c = 0$ as a non-singular coasting arc, whereas the formalization allows
  $c \in [0, 1]$ whenever $S = 0$).
- **Formalization & Witness**: `bang_bang_optimal_c` (`Papers/arxiv_2311_04123/Problem.lean`)
  characterizes optimality on $[0, 1]$; `singularExtremal2D_circular_witness`
  (`Papers/arxiv_2311_04123/SingularCostate.lean`) and `theorem2_part2a_circular_subinterval`
  (`Papers/arxiv_2311_04123/SingularControl.lean`) realize singular extremals with $c(t) = 0$.

---

### 3. Shift Domain in Remark 2 and Implicit Elliptic Bound in Corollary 2 (Section 3.2, Remark 2 & Corollary 2)

- **Source location**: Section 3.2 (`03_strategy.tex`), Remark 2 (Eqs. (31)–(32)) and Corollary 2.
- **Note**:
  1. Remark 2 states $\beta \in I_\beta^1 \cup I_\beta^2 + 2k\pi$ with $k \in \mathbb{N}$ rather
     than $k \in \mathbb{Z}$, omitting negative $2\pi$-shifts.
  2. Corollary 2 states unconditionally that $\Psi(e, \theta, \beta) = 0$
     has between $6$ and $10$ solutions $\beta \in I_\beta^1 \cup I_\beta^2$, implicitly assuming
     $0 < 1 + e\cos\theta < 4$ (which holds for all elliptic orbits $0 \le e < 1$, since
     $1 + e\cos\theta \le 1 + e < 2 < 4$). On hyperbolic orbits with $1 + e\cos\theta \ge 4$, the
     $6$-root lower bound fails.
- **Formalization & Counterexample**:
  - `one_sub_three_cos_sq_nonneg_iff_exists_int` (`Papers/arxiv_2311_04123/AlgebraicSurface.lean`)
    states the equivalence over $k \in \mathbb{Z}$.
  - `hyperbolic_two_distinct_roots_witness` (`Papers/arxiv_2311_04123/RootCounting.lean`) proves
    that at $e = 4$, $\theta = 0$ (where $1 + e\cos\theta = 5 \ge 4$), the solution set on
    $I_\beta^1 \cup I_\beta^2$ is $\{\pi/2, 3\pi/2\}$ of cardinality $2$.
  - `corollary2_branch_count` and `corollary2_distinct_angle_count`
    (`Papers/arxiv_2311_04123/RootCounting.lean`) prove the $6$-to-$10$ bounds under the sharp
    hypothesis $0 < 1 + e\cos\theta < 4$, with elliptic corollaries
    `corollary2_branch_count_elliptic` and `corollary2_distinct_angle_count_elliptic` for
    $0 \le e < 1$.

---

### 4. Upper-Endpoint Evaluation of $\Psi$ at $\pi - \beta_0$ (Section 3.3, Remark 3, item 3)

- **Source location**: Section 3.3 (`03_strategy.tex`), Remark 3, item 3.
- **Note**: Remark 3, item 3 asserts that at $\beta = \pi - \beta_0$ ($\cos\beta = -\sqrt{1/3}$,
  $\sin\beta = \sqrt{2/3}$), $\Psi(e, \theta, \pi - \beta_0) = 2[\cos^2(\pi - \beta_0) - \sin^2(\pi - \beta_0)] > 0$.
  While the positivity conclusion $\Psi(e, \theta, \pi - \beta_0) > 0$ is correct, the intermediate
  expression $2[\cos^2(\pi - \beta_0) - \sin^2(\pi - \beta_0)]$ evaluates to $-2/3 < 0$. Because
  $1 - 3\cos^2(\pi - \beta_0) = 0$ annihilates the square-root and $\Gamma$ terms in $\Psi$, the
  actual value is $-2\cos(\pi - \beta_0)\sin(\pi - \beta_0) = 2\sqrt{2}/3 > 0$.
- **Formalization & Counterexample**: `psiGeneral_pi_sub_betaZero` and
  `psiGeneral_pi_sub_betaZero_pos` (`Papers/arxiv_2311_04123/AlgebraicSurface.lean`) prove
  $\Psi(s_{\text{red}}, s_{\text{blue}}, e, \theta, \pi - \beta_0) = 2\sqrt{2}/3 > 0$, while
  `remark3_formula_pi_sub_betaZero` and `remark3_formula_pi_sub_betaZero_neg` prove
  $2(\cos^2(\pi - \beta_0) - \sin^2(\pi - \beta_0)) = -2/3 < 0$.

---

### 5. Intermediate Display Typos in the Derivation of $\dot{D}_3 = 0$ (Section 3.4, Eqs. (57) and (60))

- **Source location**: Section 3.4 (`03_strategy.tex`, Proof of Theorem 2.1), Eqs. (57) and (60),
  leading to Eqs. (72), (73), and (76).
- **Note**: Differentiating $\|\mathbf{r}\|(\dot{\alpha} + \dot{\beta})^2(\mathbf{r}\cdot\mathbf{v})$
  in $D_3 = 0$ (Eq. (54)) uses $\frac{d}{dt}\|\mathbf{r}\| = (\mathbf{r}\cdot\mathbf{v})/\|\mathbf{r}\|$,
  producing $-\frac{(\mathbf{r}\cdot\mathbf{v})^2}{\|\mathbf{r}\|}\|\mathbf{p}_r\|^2$ in Eq. (55).
  In the intermediate display Eq. (57), a factor of $(\mathbf{r}\cdot\mathbf{v})^2 / \|\mathbf{r}\|^2$
  is omitted from that term, and in Eq. (60) an intermediate power drift writes $1/\|\mathbf{r}\|^2$
  in place of $1/\|\mathbf{r}\|^3$ across the gravitational terms. Both intermediate typos are
  already restored in Eq. (73) and in the final closed-form numerator $B$ in Eq. (76). Moreover,
  the expression for $D$ in Eq. (72) negates both the leading sign and the numerator simultaneously,
  so both $D$ (Eq. (72)) and $B$ (Eq. (76)) are algebraically equivalent to the exact expressions
  derived from $\dot{D}_3 = 0$ on the coupled singular surface.
- **Formalization**: `singularAuxD` and `singularNumB` (`Papers/arxiv_2311_04123/SingularControl.lean`)
  implement the exact expressions derived from $\dot{D}_3 = 0$, matching Eqs. (72) and (76) on the
  coupled singular surface, as verified in `singular_arc_beta_second_deriv` and
  `theorem2_part1_singular_control`.

---

### 6. Apsidal True-Anomaly Set $\theta = k\pi$ vs $\theta = 2k\pi$ (Section 3.1, Theorem 2.2, and Section 3.5)

- **Source location**: Section 3.1 (`03_strategy.tex`), Theorem 2, part 2, and Section 3.5
  (Proof of Theorem 2.2, following Eq. (78)).
- **Note**: When $A(\beta) = 0$ and $1 - 3\cos^2\beta \ge 0$, $\cos\beta = 0$ reduces
  $\Psi(e, \theta, \beta) = 0$ (Eq. (49)) to $\frac{e\sin\theta}{1 + e\cos\theta} = 0$, i.e.,
  $e = 0$ or $\sin\theta = 0$. Over $\mathbb{R}$, $\sin\theta = 0$ corresponds to $\theta = k\pi$
  ($k \in \mathbb{Z}$, including both periapsis $\theta = 2k\pi$ and apoapsis $\theta = (2k+1)\pi$),
  rather than only $\theta = 2k\pi$.
- **Formalization**: `theorem2_part2_ecc_or_sin_trueAnomaly_eq_zero`
  (`Papers/arxiv_2311_04123/SingularControl.lean`) states the conclusion as
  `e = 0 ∨ (Real.sin θ = 0 ∧ ∃ k : ℤ, θ = k * Real.pi)`.

---

### 7. Coupled Sign Orientation in Theorem 1 and Theorem 2.1 (Section 3.1, Remark 1, Theorem 1, and Theorem 2.1)

- **Source location**: Section 3.1 (`03_strategy.tex`), Theorem 1 (Eq. (16)), Remark 1, and
  Sections 3.2–3.4 (Eqs. (26)–(28), (36), (40), and Theorem 2.1).
- **Note**: Remark 1 treats the two signs ${\color{red}\pm}$ (from solving $(\dot{\alpha} + \dot{\beta})^2$)
  and ${\color{blue}\mp}$ (from the orientation of $\mathbf{p}_r \perp \mathbf{p}_v$) in Eq. (16)
  as independent, yielding three reduced branches (`psiPos`, `psiNeg`, `psiOpp`) and $6$ to $10$
  roots on $I_\beta^1 \cup I_\beta^2$ in Corollary 2. Along any planar singular extremal, however,
  the identity $\dot{\mathbf{p}}_v = -\mathbf{p}_r = \|\mathbf{p}_v\|(\dot{\alpha} + \dot{\beta})\mathbf{s}$
  (Eqs. (26)–(28)) fixes the orientation of $\mathbf{p}_r$ relative to $\mathbf{p}_v$ directly in
  terms of the sign of $\dot{\alpha} + \dot{\beta}$, which forces the coupled sign relation
  $s_{\text{blue}} = s_{\text{red}}$ and eliminates the opposite-sign branch `psiOpp` along genuine
  singular extremals.
- **Formalization**: `theorem1_singular_arc_algebraic_surface`
  (`Papers/arxiv_2311_04123/SingularSurface.lean`) establishes the stronger coupled identity
  `psiGeneral sRed sRed e (θ t) (β t) = 0` and existentially weakens to `∃ sRed sBlue` to match
  Theorem 1; `theorem2_part1_singular_control` (`Papers/arxiv_2311_04123/SingularControl.lean`)
  uses this coupled surface; and `coupled_distinct_angle_count` /
  `coupled_distinct_angle_count_elliptic` (`Papers/arxiv_2311_04123/RootCounting.lean`) prove that
  the coupled branches (`psiPos` and `psiNeg`) have between $4$ and $8$ distinct roots on
  $I_\beta^1 \cup I_\beta^2$.

---

### 8. Circular Subinterval Degeneracy in Theorem 2.2(a) (Section 3.1, Theorem 2.2(a), and Section 3.5, Eq. (80))

- **Source location**: Section 3.1 (`03_strategy.tex`), Theorem 2, part 2(a), and Section 3.5
  (Proof of Theorem 2.2, Eq. (80)).
- **Note**: Theorem 2, part 2(a) states that when $e = 0$, an interval $\tilde{I}_s \subseteq I_s$
  with $A(\beta) = 0$ may exist if $\cos\theta = 0$ (based on Eq. (80),
  $\dot{e} = \pm 2\sqrt{\|\mathbf{r}\|/\mu}\cos\theta\,\frac{c T_{\max}}{m} = 0$, while dismissing
  $c = 0$ as non-singular). Because the polar/true anomaly advances with positive angular rate along
  a circular orbit, $\cos\theta = 0$ cannot hold on a nondegenerate subinterval; instead, $e \equiv 0$
  and $\cos\beta \equiv 0$ on a nondegenerate subinterval force $c \equiv 0$ identically (a coasting
  circular arc).
- **Formalization**: `theorem2_part2a_circular_gauss_edot`
  (`Papers/arxiv_2311_04123/SingularControl.lean`) formalizes the instantaneous $\dot{e}$ relation
  at $e = 0$, and `theorem2_part2a_circular_subinterval` drops the $\cos\theta = 0$ condition and
  proves that $e \equiv 0$ and $\cos\beta \equiv 0$ on a nondegenerate subinterval force $c \equiv 0$
  identically (witnessed by `theorem2_part2a_circular_witness`).

## Source & Attribution

- **Title**: *Characterization of Singular Arcs in Spacecraft Trajectory Optimization*
- **Author(s)**: Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo
- **Copyright**: Copyright © 2023 Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.04123 (`arXiv:2311.04123v1`); arXiv math.OC (2023-11-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All analytical definitions, lemmas, propositions, theorems, and corollaries in
  Sections 2–3 (`02_problem.tex` and `03_strategy.tex`), including the three-dimensional and planar
  two-body optimal control formulations, Pontryagin switching function, singular costate geometry
  (Lemmas 1 and 2), Gauss variational coupling and singular-arc differential invariants (Lemma 3
  and Corollary 1), the algebraic singular-arc surface $\Psi(e, \theta, \beta) = 0$ (Theorem 1),
  root-count bounds on $I_\beta^1 \cup I_\beta^2$ (Corollary 2), closed-form singular throttle
  feedback $c_s = B / A$ (Theorem 2, part 1), and degeneracy classification at $A(\beta) = 0$
  (Theorem 2, part 2(a)–(b)), together with explicit non-vacuity and sharpness witnesses.
- **Outside formal scope**: Section 4 (`04_results.tex`) presents numerical MATLAB simulations of
  Earth–Mars and Earth–Venus transfers and is not formalized.
- **Axioms**: Every theorem and witness in `Papers.arxiv_2311_04123` and the supporting
  `PaperLib.Dynamics.Kepler` modules is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## Module Structure

### Top-Level Export
- `Papers/arxiv_2311_04123.lean`: Re-exports all six paper modules below.

### Paper Modules (`namespace Papers.arxiv_2311_04123`)
1. `Papers/arxiv_2311_04123/Problem.lean` (Section 2, `02_problem.tex`):
   - `SpacecraftParams`, `thrustDir3D`, `embed2Dto3D`, `thrustDir2D`, `meyerCost`,
     `IsAdmissibleControl3D`, `IsAdmissibleControl2D`.
   - Two-body state and costate ODEs (`IsTwoBodyStateSol3D`, `IsTwoBodyCostateSol3D`,
     `IsTwoBodyStateSol2D`, `IsTwoBodyCostateSol2D`), Pontryagin Hamiltonian
     (`spacecraftHamiltonian3D`, `spacecraftHamiltonian2D`), switching function (`switchingFun`,
     `reducedSwitchingFun`), and bang-bang optimality (`bang_bang_optimal_c`,
     `bang_bang_optimal_c_2D`).
2. `Papers/arxiv_2311_04123/SingularCostate.lean` (Sections 2 and 3.2, `02_problem.tex` & `03_strategy.tex`):
   - `IsFeasibleTwoBodyTrajectory3D`, `IsPontryaginExtremal3DOn`, `IsOptimalTwoBodyTrajectory3D`,
     `IsSingularExtremal3DOn`, and planar counterparts (`*2D*`).
   - Lemma 1: `IsSingularExtremal3DOn.pv_ne_zero`,
     `IsSingularExtremal3DOn.thrustDir_eq_normalize_pv` (and planar variants).
   - Lemma 2: `IsSingularExtremal3DOn.inner_pv_pr_eq_zero`,
     `IsSingularExtremal3DOn.hasDerivAt_norm_pv` (and planar variants).
   - Circular non-vacuity witnesses: `singularExtremal2D_circular_witness`,
     `singularExtremal3D_circular_witness`, `optimalTwoBodyTrajectory2D_circular_witness`,
     `optimalTwoBodyTrajectory3D_circular_witness`.
3. `Papers/arxiv_2311_04123/AlgebraicSurface.lean` (Sections 3.2–3.3, `03_strategy.tex`):
   - Threshold angle `betaZero` ($\beta_0 = \arccos\sqrt{1/3}$), domains `betaIntervalOne`
     ($I_\beta^1 = [\beta_0, \pi - \beta_0]$) and `betaIntervalTwo`
     ($I_\beta^2 = [\pi + \beta_0, 2\pi - \beta_0]$), and integer-shift equivalences.
   - Algebraic singular surface `psiGeneral` ($\Psi(e, \theta, \beta)$) and reduced branches
     `psiPos`, `psiNeg`, `psiOpp`, $\pi$-shift invariance, and endpoint evaluations at $\beta_0$
     and $\pi - \beta_0$.
4. `Papers/arxiv_2311_04123/RootCounting.lean` (Section 3.3, `03_strategy.tex`, Corollary 2):
   - Corollary 2 (`corollary2_branch_count`, `corollary2_distinct_angle_count`, and elliptic
     specializations `corollary2_branch_count_elliptic`, `corollary2_distinct_angle_count_elliptic`):
     proves $6 \le \text{ncard} \le 10$ on $I_\beta^1 \cup I_\beta^2$ whenever $0 < 1 + e\cos\theta < 4$,
     together with coupled-branch bounds `coupled_distinct_angle_count` and
     `coupled_distinct_angle_count_elliptic` ($4 \le \text{ncard} \le 8$).
   - Sharpness and boundary witnesses: `circular_branch_and_distinct_count_witness` ($e = 0$,
     $6$ roots), `elliptic_ten_distinct_roots_witness` ($e = 1/5, \theta = \pi/2$, $10$ roots), and
     `hyperbolic_two_distinct_roots_witness` ($e = 4, \theta = 0$, $2$ roots).
5. `Papers/arxiv_2311_04123/SingularSurface.lean` (Sections 3.1–3.3, `03_strategy.tex`):
   - Planar polar angle `IsPolarAngleOn`, thrust angle `IsThrustAngleOn`, true anomaly
     `IsTrueAnomalyOn`, and Gauss variational coupling `IsTwoBodyStateSol2D.toPerturbedKeplerSol`.
   - Lemma 3: `lemma3_costate_pr_eq` and `lemma3_singular_arc_rate_sq`
     ($(\dot{\alpha} + \dot{\beta})^2 = \frac{\mu}{\|r\|^3}(1 - 3\cos^2\beta)$).
   - Corollary 1: `corollary1_one_sub_three_cos_sq_nonneg`
     ($1 - 3\cos^2\beta \ge 0$, i.e., $\beta \in I_\beta^1 \cup I_\beta^2 + 2k\pi$).
   - Theorem 1: `theorem1_singular_arc_algebraic_surface`,
     `theorem1_singular_arc_reduced_branches`, and `theorem1_circular_singular_witness`.
6. `Papers/arxiv_2311_04123/SingularControl.lean` (Sections 3.1, 3.4–3.5, `03_strategy.tex`, Theorem 2):
   - Closed-form expressions `singularDenomA` ($A(\beta)$), `singularAuxD` ($D$), `singularNumB`
     ($B$), and `singularControlAction` ($c_s = B / A$).
   - Gauss variational second derivatives `singular_arc_alpha_second_deriv` and
     `singular_arc_beta_second_deriv`, and Theorem 2 part 1 (`theorem2_part1_singular_control`).
   - Theorem 2 part 2(a)–(b): `theorem2_part2_denom_zero_iff`,
     `theorem2_part2_cos_eq_zero_of_one_sub_three_cos_sq_nonneg`,
     `theorem2_part2_ecc_or_sin_trueAnomaly_eq_zero`, `theorem2_part2a_circular_gauss_edot`,
     `theorem2_part2a_circular_subinterval`, `theorem2_part2b_apsis_isolated`, and
     `theorem2_part2a_circular_witness`.

### Supporting Keplerian Mechanics Modules (`namespace Dynamics`)
- `PaperLib/Dynamics/Kepler/Basic.lean`: Planar two-body angular momentum, Laplace–Runge–Lenz
  eccentricity vector, orbital parameter, and conic identities.
- `PaperLib/Dynamics/Kepler/GaussVariational.lean`: Gauss variational equations for perturbed
  planar Kepler motion and circular/apsidal persistence obstructions.
- `PaperLib/Dynamics/Kepler/Conservation.lean`: Specific orbital energy, vis-viva relation, and
  unperturbed Keplerian conservation laws.
