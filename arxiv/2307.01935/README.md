# Relative Equilibria of Dumbbells Orbiting in a Planar Newtonian Gravitational System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Relative Equilibria of Dumbbells Orbiting in a Planar Newtonian Gravitational System*
- **Author(s)**: Jodin Morey
- **Copyright**: Copyright © 2023 Jodin Morey (retained under CC BY 4.0; original Ph.D. thesis copyright © April 2022 Jodin Morey, `Dumbbell_RE_Thesis.tex`, line 182).
- **Source**: https://arxiv.org/abs/2307.01935 (`arXiv:2307.01935v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Source text**: `Dumbbell_RE_Thesis.tex` (`arXiv:2307.01935v1`, compiled lines 1–2155).
- **Axioms**: Every definition, theorem, lemma, stability witness, and discrepancy counterexample in `Papers/arxiv_2307_01935/` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorems.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2307_01935`.
- **Formalized coverage and scope boundary**:
  - **Proved in full mathematical generality**: cyclic Lagrangian reduction, Smale's amended potential and Dirichlet–Lagrange stability, Hessian Sylvester tests, planar central-force reduction, Kepler and unrestricted two-body reductions (Chapters 2–3); Conley's Perpendicular Bisector Theorem and its extension to a dumbbell with continuous-measure or discrete rigid bodies (Section 5.4 and Chapter 4/5 corollaries); 1-dumbbell/point-mass kinematics, EOMs, biquadratic spectral stability, collinear non-overlap/overlap bifurcations and energetic/linear stability (including local-maximum and energy-saddle regimes), and isosceles bifurcation/instability/sub-bifurcation maximum/threshold results (Chapter 4); 2-dumbbell kinematics, EOMs, linearized characteristic sextic and Routh–Hurwitz/discriminant spectral stability criterion, collinear non-overlap bifurcation and energetic stability, perpendicular isosceles/rhombus theorem, and pairwise equal-mass symmetry classification (including the odd/even collision analysis at $r = 0, \ell_1 = 1/2$), general pitchfork IFT + involutive $P$ transformation + quadratic jet approximation, asymmetric $\mathcal{B}_{TP}(r_2)$ relative-equilibrium branch construction for all $M_1 \in (0, 1)$ at $\ell_1 = 3/4$, trapezoid curvature dichotomy, trapezoid bifurcation radius existence, energetic instability, and $\ell_1 = 1/2$ linear instability (Chapter 5).
  - **Numerical figures and remaining slice branches**: The preprint's Mathematica contour plots, $(\theta_1, \theta_2)$ torus slices, parameter-region plots, and floating-point sweeps for the remaining numerical curves $\mathcal{B}_{TP}(r_7)$, $\mathcal{B}_{CP}$, and $\mathcal{B}_{LP/RP}$ (Figures 4.19, 5.8, 5.14–5.30, and Section 5.3.3 tables) are represented through the proved general analytical theorems (e.g., `exists_pitchfork_bifurcation_branch`, `pitchforkQuadApprox_coeff_and_jet`, `angularGrad_symmetric_odd`, `exists_equalMass_trapezoid_pitchfork_branch`, `trapezoidCurvaturePoly_deriv_two_and_sign`) together with exact rational stability and saddle witnesses (`exists_overlapped_collinear_stable_re`, `isosceles_linearlyStable_witness`, `collinear_equalMass_r4_stability_and_erratum5`, `exists_linearlyStable_nonOverlap_perp_re`, and `equalMass_trapezoid_linearly_stable_witness`), rather than separate interval instantiations of $\mathcal{B}_{TP}(r_7)$, $\mathcal{B}_{CP}$, or $\mathcal{B}_{LP/RP}$.
  - **Compiled-text statement discrepancies**: Nine mathematical statement discrepancies in `arXiv:2307.01935v1` are documented with compiling counterexamples and proved repaired statements in [Formalization Notes](#formalization-notes).
  - **Routine variable/notation normalizations**: In Section 4.3.1 (line 721), `(2y + 1) B` uses an unbound variable `y` in place of `R` (standardized to `(2 * R + 1) * P.moi` in `overlapAngMomSq1DB_eq_repaired`); in Section 5.3.3 (line 1287), the index condition `n ≠ i` stands for `j ≠ i`; and in Section 5.3.3 (line 1748), `\partial_r^2 L|_{r=0}` stands for `\partial_r^2 (L^2)|_{r=0}` (proved as `trapezoidCurvaturePoly_deriv_two_and_sign`).

## Module Map

| Source section(s) | Lean module | Main results |
| :--- | :--- | :--- |
| Ch. 2, Ch. 3 (`§3.1–3.3`) | `Papers/arxiv_2307_01935/AmendedPotential.lean` | `CyclicLagrangian`, `dirichlet_lagrange_stability`, `CyclicLagrangian.smale_energetic_stability`, `central_force_planar`, `kepler_energetic_stability`, `twoBody_reducedMass_accel`, `kepler_paper_formula_counterexample` |
| Ch. 5 `§5.4` (+ Ch. 4/5 corollaries) | `Papers/arxiv_2307_01935/PerpendicularBisector.lean` | `conley_perpBisector`, `Dumbbell`, `PlanarRigidBody`, `dumbbell_rigidBodies_perpBisector_measure`, `dumbbell_rigidBodies_perpBisector`, `dumbbell_pointMass_perpBisector`, `twoDumbbells_perpBisector`, `dumbbell_gravAccel_paper_exponent_counterexample` |
| Ch. 4 `§4.1–4.3` | `Papers/arxiv_2307_01935/PointMassDumbbell.lean` | `PointMassDumbbell`, `unreducedKinetic_eq`, `isRelativeEquilibrium_1DB_iff`, `reduced_eom_radial_iff`, `reduced_eom_angular_iff`, `charpoly_linearizedMatrix1DB`, `biquadratic_purelyImaginary_roots_iff`, `coriolis_paper_typo_counterexample` |
| Ch. 4 `§4.3.1` | `Papers/arxiv_2307_01935/PointMassColinear.lean` | `nonOverlap_collinear_bifurcation`, `overlap_collinear_empty_of_x₂_le_x₁`, `overlap_collinear_unique_of_coeff_three_nonpos`, `overlap_collinear_one_or_three_of_x₁_small`, `collinear_energetic_stability_of_slope_pos`, `collinear_isLocalMaxOn_of_lt_half_sub_of_slope_neg`, `collinear_amendedPotential_saddle_of_lt_half_sub_of_slope_pos`, `collinear_reducedEnergy_saddle_of_lt_half_sub`, `collinear_energetic_iff_linear_stability`, `exists_overlapped_collinear_stable_re` |
| Ch. 4 `§4.3.2` | `Papers/arxiv_2307_01935/PointMassIsosceles.lean` | `NoncollinearRE`, `bijOn_isoscelesAngle`, `dist₁_lt_dist₂_of_x₂_lt_x₁`, `isosceles_bifurcation_classification`, `not_isLocalMinOn_amendedPotential_of_isosceles`, `isosceles_amendedPotential_saddle_of_bifRadius_lt`, `isosceles_isLocalMaxOn_of_lt_bifRadius`, `isosceles_linearlyUnstable_of_massThreshold_le`, `isosceles_amendedPotential_saddle_counterexample`, `isosceles_angle_interval_paper_counterexample`, `isosceles_linearlyStable_witness` |
| Ch. 5 `§5.1–5.3` | `Papers/arxiv_2307_01935/TwoDumbbells.lean` | `TwoDumbbells`, `unreducedKinetic_eq`, `reducedEOMs_equiv`, `linearizedMatrix2DB_charpoly`, `sextic_purelyImaginary_roots_iff`, `sextic_distinct_purelyImaginary_roots_iff`, `paper_charpoly_and_discr_counterexample`, `paper_cubicDiscr_counterexample` |
| Ch. 5 `§5.3.1–5.3.2` | `Papers/arxiv_2307_01935/TwoDumbbellsSymmetric.lean` | `collinear_nonOverlap_bifurcation_2DB`, `collinear_subHessian_posDef`, `collinear_nonOverlap_energetic_stability_2DB`, `perp_angular_re_iff_isosceles`, `perp_rhombus_distances_iff`, `perp_re_not_isLocalMinOn`, `collinear_equalMass_r4_stability_and_erratum5`, `exists_linearlyStable_nonOverlap_perp_re`, `perp_angMomSq_paper_factor_counterexample` |
| Ch. 5 `§5.3.3` | `Papers/arxiv_2307_01935/EqualMassBifurcation.lean` | `TwoDumbbells.IsPairwiseEqualMass`, `zeroRadius_family_angular_eq_zero`, `zeroRadius_family_even_collision`, `zeroRadius_family_even_collision_counterexample`, `exists_pitchfork_bifurcation_branch`, `involutiveOrthMatrix_deriv_three_eq`, `pitchforkQuadApprox_coeff_and_jet`, `TwoDumbbells.IsPairwiseEqualMass.angularGrad_symmetric_odd` |
| Ch. 5 `§5.3.3` | `Papers/arxiv_2307_01935/EqualMassTrapezoid.lean` | `trapezoid_angMomSq_properties`, `trapezoidCurvaturePoly_deriv_two_and_sign`, `TwoDumbbells.IsPairwiseEqualMass.coordHessian_trapezoid_entries`, `exists_equalMass_trapezoid_bifurcation_radius`, `TwoDumbbells.IsPairwiseEqualMass.trapezoid_energetic_instability`, `TwoDumbbells.IsPairwiseEqualMass.trapezoid_half_linear_instability`, `equalMass_trapezoid_linearly_stable_witness` |
| Ch. 5 `§5.3.3` | `Papers/arxiv_2307_01935/EqualMassPitchforkJets.lean` | `hasDerivAt_trapH`, `trap_l_jet` |
| Ch. 5 `§5.3.3` | `Papers/arxiv_2307_01935/EqualMassPitchforkBounds.lean` | `trap_eigen_bounds`, `trap_k_bounds`, `trap_F3_bounds` |
| Ch. 5 `§5.3.3` | `Papers/arxiv_2307_01935/EqualMassPitchforkBranch.lean` | `exists_equalMass_trapezoid_pitchfork_branch`, `trapezoid_pitchfork_paper_signs_counterexample` |

## Shared Mathematical Carriers

Definitions and theorem statements operate directly on standard shared Lean carriers:
- Planar and spatial vectors in `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`, `crossProduct`, and `AffineSubspace.perpBisector`.
- N-body central configurations (`Dynamics.IsCollisionFree`, `Dynamics.newtonianPotential`, `Dynamics.newtonianGrad`, `Dynamics.IsCentralConfiguration`).
- Second-order optimization and spectral criteria (`Optimization.IsStrictLocalMinOn`, `Optimization.hessianMatrix`, `Matrix.PosDef`).
- Real polynomial root counting and cubic discriminants (`Polynomial.signVariations`, `Polynomial.roots_countP_pos_le_signVariations`, `Polynomial.exists_real_root_of_cubic`, `Cubic`, `Cubic.discr`).
- Implicit function regularity (`ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`) and measure-theoretic Bochner set integrals (`MeasureTheory.Measure`).

## Verification

```sh
lake build
lake exe axioms --module Papers.arxiv_2307_01935
```

## Formalization Notes

Statement discrepancies identified while formalizing Jodin Morey, *Relative Equilibria of Dumbbells Orbiting in a Planar Newtonian Gravitational System* (`arXiv:2307.01935v1`, compiled text of `Dumbbell_RE_Thesis.tex`). Each entry below includes a compiling Lean counterexample on intended-domain objects and the corresponding proved repaired statements under standard Lean axioms.

### 1. Section 3.2 (Kepler Radial EOM Signs and $M_1, M_2$ Exponents)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 3.2, lines 349 (Eq. (3.2.1a)), 362 (Eq. (3.2.3)), 376, 378, and 383 (`arXiv:2307.01935v1`).
- **Discrepancy**: From the Lagrangian $\mathcal{L} = \frac{1}{2} M_1 (\dot r^2 + r^2 \dot\phi^2) + \frac{G M_1 M_2}{r}$ and amended potential $V(r) = \frac{L^2}{2 M_1 r^2} - \frac{G M_1 M_2}{r}$, the Euler–Lagrange equation for $r$ is
  $$M_1 \ddot r - M_1 r \dot\phi^2 + \frac{G M_1 M_2}{r^2} = 0, \qquad \ddot r = -\frac{\partial_r V}{M_1} = \frac{L^2}{M_1^2 r^3} - \frac{G M_2}{r^2}.$$
  Equations (3.2.1a) and (3.2.3) print opposite signs on the centrifugal and gravitational terms. In addition, lines 376, 378, and 383 print $r_{\mathrm{RE}} = \frac{L^2}{G M_1 M_2^2}$, $\dot\phi = \frac{G M_1 M_2}{L}$ (via $\sqrt{G M_1 / r}$), and $\partial_r^2 V = \frac{M_1^4 M_2^7 G^4}{L^6}$, interchanging powers of $M_1$ and $M_2$ when $M_1 \neq M_2$; the actual critical point, angular speed, and curvature are
  $$r_{\mathrm{RE}} = \frac{L^2}{G M_1^2 M_2}, \qquad \dot\phi = \frac{G^2 M_1^3 M_2^2}{L^3}, \qquad \partial_r^2 V(r_{\mathrm{RE}}) = \frac{G^4 M_1^7 M_2^4}{L^6}.$$
- **Lean counterexample**: `Papers.arxiv_2307_01935.kepler_paper_formula_counterexample` (`AmendedPotential.lean`) exhibits $(G, M_1, M_2, L) = (1, 1, 2, 1)$, where the printed radius $1/4$ satisfies $V'(1/4) = -32 \neq 0$, and the printed radius, speed, and second derivative differ from the true equilibrium values.
- **Repaired statements**: `kepler_eulerLagrange_radial`, `kepler_reduced_radial_accel`, `keplerEquilibriumRadius`, `keplerEquilibriumSpeed`, `bijOn_keplerEquilibriumRadius`, `deriv_deriv_keplerAmendedPotential_at_equilibrium`, and `kepler_energetic_stability` (`AmendedPotential.lean`).

### 2. Section 4.3 (Coriolis Denominator in Linearized Angular EOM)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 4.3, lines 520 (Eq. (4.3.8b)), 538 ($A_3, A_4$, and dimension note), and 540 ($A_{4_{\mathrm{RE}}}$) (`arXiv:2307.01935v1`).
- **Discrepancy**: Differentiating $\mathcal{L}_{\mathrm{red}}$ with respect to $\theta$ gives a Coriolis coupling coefficient $\frac{2(L - B\dot\theta)}{r(r^2 + B)} \dot r$ in $\ddot\theta$ (with denominator $r(r^2 + B)$). Lines 520, 538, and 540 instead print $r(r + B^2)$ in $\ddot\theta$, $A_3$, $A_4$, and $A_{4_{\mathrm{RE}}}$ (line 538 also notes $I, 0$ as $3 \times 3$ blocks for $2 \times 2$ blocks and line 540 leaves $-B\dot\theta$ unzeroed in $A_{4_{\mathrm{RE}}}$), whereas the characteristic-polynomial coefficients $c_1, c_0$ on line 541 use the correct $r(r^2 + B)$ denominator.
- **Lean counterexample**: `Papers.arxiv_2307_01935.coriolis_paper_typo_counterexample` (`PointMassDumbbell.lean`) constructs a genuine collinear relative equilibrium for $M_1 = x_1 = 1/2$, $r = 2$, $\theta = 0$, $L = \sqrt{153/50}$ and shows that substituting $r(r + B^2)$ alters the `X^2` coefficient of the characteristic polynomial away from `charPolyC1_1DB`.
- **Repaired statements**: `PointMassDumbbell.reduced_eom_angular_iff`, `linearizedMatrix1DB`, and `charpoly_linearizedMatrix1DB` (`PointMassDumbbell.lean`).

### 3. Section 4.3.2 (Isosceles Angle Interval when $x_2 < x_1$)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 4.3.2, lines 778 and 782 (`arXiv:2307.01935v1`).
- **Discrepancy**: From Eq. (4.3.12), $\cos\theta = \frac{x_2 - x_1}{2r}$. Line 778 writes $\theta \in (-\frac{\pi}{2}, \frac{\pi}{2}]$, and line 782 states that for $x_2 < x_1$ and $r \in [\frac{x_1 - x_2}{2}, \infty)$ there is a one-to-one correspondence with $\theta \in (-\frac{\pi}{2}, 0]$. However, for $\theta \in (-\frac{\pi}{2}, 0]$ we have $\cos\theta > 0 > \frac{x_2 - x_1}{2r}$, so $d_1 < d_2$ and no isosceles configuration lies in $(-\frac{\pi}{2}, 0]$ when $x_2 < x_1$. On the principal domain $\theta \in [0, \pi]$, the actual one-to-one image for $x_2 < x_1$ is $\theta \in (\frac{\pi}{2}, \pi]$ (consistent with $\theta \approx 0.7646\pi$ on line 822).
- **Lean counterexample**: `Papers.arxiv_2307_01935.isosceles_angle_interval_paper_counterexample` (`PointMassIsosceles.lean`) exhibits the nontrivial system $(M_1, x_1) = (9/20, 3/4)$ ($x_2 < x_1$) at $r = 1/2$, proving $d_1(r, \theta') < d_2(r, \theta')$ for every $\theta' \in (-\pi/2, 0]$, while $\theta = 2\pi/3 \in (\pi/2, \pi]$ gives an exact relative equilibrium.
- **Repaired statements**: `PointMassDumbbell.bijOn_isoscelesAngle`, `PointMassDumbbell.dist₁_lt_dist₂_of_x₂_lt_x₁`, and `PointMassDumbbell.isoscelesAngle` (`PointMassIsosceles.lean`).

### 4. Section 4.3.2 (Isosceles Amended-Potential Maxima vs. Saddles)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 4.3.2, line 842 ("Energetic Stability of Isosceles") (`arXiv:2307.01935v1`).
- **Discrepancy**: Line 840 shows $\partial_\theta^2 V < 0$ for non-collinear isosceles relative equilibria, and line 842 concludes: *"Evaluating the eigenvalues, one finds that these are maxima of $V$."* In fact, while these equilibria are never minima of $V$ (since $\partial_\theta^2 V < 0$), the Hessian determinant $\det H = \partial_\theta^2 V \cdot \frac{r}{(r^2 + B)^2} (L^2)'(r)$ has the opposite sign from $(L^2)'(r)$. Whenever $r > r_b = \sqrt{B(3 - 4 M_1)}$ (which holds for all $r > r_{\min}$ when $M_1 \ge \frac{12 x_1 x_2}{(x_1 - x_2)^2 + 16 x_1 x_2}$, and for sufficiently large $r$ for any parameters), $(L^2)'(r) > 0$ and $\det H < 0$, so the critical point is a **saddle** of $V$ rather than a local maximum; it is a local maximum of $V$ only in the sub-bifurcation range $r_{\min} < r < r_b$ (where $M_1 < \frac{12 x_1 x_2}{(x_1 - x_2)^2 + 16 x_1 x_2}$, $(L^2)'(r) < 0$, and $\det H > 0$).
- **Lean counterexample**: `Papers.arxiv_2307_01935.isosceles_amendedPotential_saddle_counterexample` (`PointMassIsosceles.lean`) exhibits the equal-mass isosceles relative equilibrium $M_1 = x_1 = 1/2$, $r = 2 > r_b = \sqrt{1/2}$, $\theta = \pi/2$, proving $H_{00} > 0$, $H_{11} < 0$, $\det H < 0$, `¬ IsLocalMinOn V ...`, and `¬ IsLocalMaxOn V ...`.
- **Repaired statements**: `PointMassDumbbell.isosceles_amendedPotential_saddle_of_bifRadius_lt`, `PointMassDumbbell.isosceles_isLocalMaxOn_of_lt_bifRadius`, `PointMassDumbbell.det_coordHessian_isosceles`, and `PointMassDumbbell.not_isLocalMinOn_amendedPotential_of_isosceles` (`PointMassIsosceles.lean`).

### 5. Section 5.3 (Two-Dumbbell Characteristic Polynomial $c_1, c_0$ and Discriminant)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 5.3, lines 1025–1027 (`arXiv:2307.01935v1`).
- **Discrepancy**: In the printed formulas for the characteristic polynomial $z^6 + c_2 z^4 + c_1 z^2 + c_0$ of the linearized two-dumbbell matrix $A_{\mathrm{RE}}$, lines 1025–1026 replace the mixed Hessian partials $\partial_{r,\theta_1}^2 V$ and $\partial_{r,\theta_2}^2 V$ by the diagonal partials $\partial_{\theta_1}^2 V$ and $\partial_{\theta_2}^2 V$ (and alter the signs on $\partial_r^2 V$ in $c_0$, which is $\frac{r^2 + B_1 + B_2}{B_1 B_2 r^2} \det H$). On line 1027, the cubic discriminant writes $-4 c_1^2$ in place of $-4 c_1^3$ ($\Delta = -27 c_0^2 - 4 c_1^3 + 18 c_0 c_1 c_2 + c_1^2 c_2^2 - 4 c_0 c_2^3$).
- **Lean counterexamples**:
  - `Papers.arxiv_2307_01935.collinear_equalMass_r4_stability_and_erratum5` (`TwoDumbbellsSymmetric.lean`) exhibits an actual non-overlapped collinear two-dumbbell relative equilibrium ($M_1 = M_2 = x_{ij} = \ell_1 = \ell_2 = 1/2$, $r = 4$) whose true `coordHessian` gives positive definite $H$, six purely imaginary eigenvalues, positive `charPolyC1_2DB`, positive `charPolyC0_2DB`, and positive true cubic discriminant, whereas all three printed formulas ($c_1$, $c_0$, and $-4 c_1^2$ discriminant) disagree or become negative.
  - `Papers.arxiv_2307_01935.paper_charpoly_and_discr_counterexample` and `Papers.arxiv_2307_01935.paper_cubicDiscr_counterexample` (`TwoDumbbells.lean`) isolate the $c_1, c_0$ mismatch and the $-4 c_1^2$ triple-root discriminant mismatch directly.
- **Repaired statements**: `charPolyC2_2DB`, `charPolyC1_2DB`, `charPolyC0_2DB`, `linearizedMatrix2DB_charpoly`, `cubicDiscr_monic_eq`, and `sextic_purelyImaginary_roots_iff` (`TwoDumbbells.lean`).

### 6. Section 5.3.2 (Perpendicular-Isosceles $L^2$ Factor of $2$)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 5.3.2, lines 1210–1220 (`arXiv:2307.01935v1`).
- **Discrepancy**: Substituting $d_{11} = d_{21}$, $d_{12} = d_{22}$, and $x_{11} = x_{12} = 1/2$ into the radial requirement (Section 5.3) yields
  $$L^2 = \frac{(r^2 + B_1 + B_2)^2}{r} \left(\frac{x_{21}(r - x_{22}\ell_2)}{d_{11}^3} + \frac{x_{22}(r + x_{21}\ell_2)}{d_{12}^3}\right).$$
  Lines 1210–1220 omit the $x_{11} = x_{12} = 1/2$ weights while summing the two symmetric terms, multiplying the printed $L^2(r)$, $L^2(R)$, and $\lim_{R \to 0^+} L^2$ expressions by $2$.
- **Lean counterexample**: `Papers.arxiv_2307_01935.perp_angMomSq_paper_factor_counterexample` (`TwoDumbbellsSymmetric.lean`) proves at a genuine perpendicular-isosceles relative equilibrium ($M_1 = \ell_1 = x_{ij} = 1/2$, $r = 2$) that the printed $2 \times (\cdots)$ formula strictly disagrees with $L^2$.
- **Repaired statements**: `TwoDumbbells.angMomSq2DB_perp_isosceles`, `TwoDumbbells.angMomSq2DB_perp_nonOverlap_pos`, and `TwoDumbbells.tendsto_angMomSq2DB_perp_nonOverlap_zero` (`TwoDumbbellsSymmetric.lean`).

### 7. Section 5.3.3 (Zero-Radius Family $\mathcal{R}_0$ Collisions for Even $n$)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 5.3.3, line 1496 (`arXiv:2307.01935v1`).
- **Discrepancy**: Line 1496 states that for equal-length pairwise equal-mass dumbbells ($\ell_1 = 1/2$), $r = 0$ and $\theta_1 = \theta_2 \pm \frac{1}{2} n \pi$ with $n \in \mathbb{Z}$ satisfy the angular requirements $V_{\theta_i} = 0$ and therefore form a family $\mathcal{R}_0$ of relative equilibria at $r = 0$. In fact, when $r = 0$ and $\ell_1 = \ell_2 = 1/2$, any **even** integer $n = 2k$ gives $\cos(\theta_1 - \theta_2) = (-1)^k = \pm 1$, placing a pair of endpoints in exact collision ($d_{11} = d_{22} = 0$ for even $k$, and $d_{12} = d_{21} = 0$ for odd $k$), so the potential is undefined/singular there and only **odd** $n \in \mathbb{Z}$ give collision-free configurations ($d_{uv} = \sqrt{1/8} > 0$) where $V_{\theta_i} = 0$ holds.
- **Lean counterexample**: `Papers.arxiv_2307_01935.zeroRadius_family_even_collision_counterexample` (`EqualMassBifurcation.lean`) exhibits `S = TwoDumbbells.equalMass (1 / 2) (1 / 2)` at $r = 0$, proving exact zero distances at $n = 0$ ($d_{00} = 0$) and $n = 2$ ($d_{01} = 0$), and proving that a collision occurs for every `Even n` and every $\theta_2 \in \mathbb{R}$.
- **Repaired statements**: `TwoDumbbells.IsPairwiseEqualMass.zeroRadius_family_angular_eq_zero` (restricted to `Odd n`, where all pairwise distances equal $\sqrt{1/8} > 0$) and `TwoDumbbells.IsPairwiseEqualMass.zeroRadius_family_even_collision` (`EqualMassBifurcation.lean`).

### 8. Section 5.4.2 (Rigid-Body Gravitational Force Exponent and Prefactor)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 5.4.2, lines 2018–2026 (`arXiv:2307.01935v1`).
- **Discrepancy**: In the proof of the Perpendicular Bisector Theorem for a dumbbell and planar rigid bodies, lines 2018–2020 print the gravitational potential integrand as $|\vec{p} - \vec{r}_i|^{-2}$ instead of Newtonian $-|\vec{p} - \vec{r}_i|^{-1}$, yielding an inverse-fourth force law with prefactor $2/M_1$ (`\frac{2}{M_1} |\vec{p} - \vec{r}_i|^{-4}`) on lines 2021–2026 in place of the Newtonian inverse-cubic force with prefactor $1/M_1$ (`\frac{1}{M_1} |\vec{p} - \vec{r}_i|^{-3}`). Because $d \mapsto d^{-\alpha}$ is strictly decreasing on $(0, \infty)$ for every $\alpha > 0$, the strict quadrant sign structure and resulting geometric theorem hold for all $\alpha > 0$, including physical Newtonian gravity ($\alpha = 3$).
- **Lean counterexample**: `Papers.arxiv_2307_01935.dumbbell_gravAccel_paper_exponent_counterexample` (`PerpendicularBisector.lean`) exhibits a unit-mass horizontal dumbbell with endpoints $(0, 0), (3, 0)$ and a separated unit point mass at $(0, 4)$, proving that the Newtonian gravitational acceleration and rotational torque integral (`torqueKernel 3`, value $-183/2000$) differ from the printed inverse-fourth `2 / M₁` expressions (`torqueKernel 4`, value $-1107/20000$).
- **Repaired statements**: `rotational_accel_torqueKernel_sum_eq_zero`, `torqueKernel_measure_cone_balance`, `dumbbell_rigidBodies_perpBisector_measure`, and `dumbbell_rigidBodies_perpBisector` (`PerpendicularBisector.lean`).

### 9. Section 5.3.3 ($\mathcal{B}_{TP}(r_2)$ Pitchfork Quadratic Graph Signs at $\ell_1 = 3/4$)

- **Source location**: `Dumbbell_RE_Thesis.tex`, Section 5.3.3, line 1677 (`arXiv:2307.01935v1`).
- **Discrepancy**: At the trapezoid-to-perpendicular bifurcation point $(r_2, \theta_1^\ast, \theta_2^\ast) \approx (0.360032, \frac{\pi}{2}, \frac{\pi}{2})$ for $\ell_1 = 3/4$, line 1677 prints the parameterized quadratic jet graph as
  $$G(\theta_1) = \left(\theta_1,\; \frac{\pi}{2} - 6.44012\left(\theta_1 - \frac{\pi}{2}\right),\; 0.360032 - 0.0253042(42.4752)\left(\theta_1 - \frac{\pi}{2}\right)^2\right).$$
  Both printed signs are negated relative to the true system: the null eigenvector of the angular Hessian has entries $(P_{11}, P_{12})$ of the same sign ($\approx \pm(0.153438, 0.988158)$), giving positive slope $P_{12}/P_{11} \approx +6.440126$, while $k \approx -0.750339 < 0$ and $l \approx +0.0379733 > 0$ give $-\frac{l}{2k} \approx +0.0253042 > 0$ and upward radial curvature $+\frac{-l}{2k}(P_{11} + P_{12}^2/P_{11})^2 \approx +1.07480 > 0$, so along the actual asymmetric branch $\mathcal{B}_{TP}(r_2)$ the radius increases above $r_2$ (matching $r = 0.362 > 0.360032$ on line 1436 of the same section).
- **Lean counterexample**: `Papers.arxiv_2307_01935.trapezoid_pitchfork_paper_signs_counterexample` (`EqualMassPitchforkBranch.lean`) proves on the actual system `TwoDumbbells.equalMass (1 / 2) (3 / 4)` that `rStar ∈ Ioo (36 / 100) (3601 / 10000)`, `P₁₂ / P₁₁ ∈ Ioo (63 / 10) (66 / 10)` (positive, vs. `-6.44012`), `0 < -(l / (2 * k))` and `0 < -(l / (2 * k)) * (P₁₁ + P₁₂ ^ 2 / P₁₁) ^ 2` (upward curvature, vs. `-0.0253042 * 42.4752`), and exhibits genuine asymmetric relative equilibria on the branch with `rStar < r u₀` and `0 < (θ₁ u₀ - π / 2) * (θ₂ u₀ - π / 2)` for all nonzero $u_0 \in (-\delta, \delta)$.
- **Repaired statements**: `exists_equalMass_trapezoid_pitchfork_branch` (`EqualMassPitchforkBranch.lean`), `trap_eigen_bounds`, `trap_k_bounds`, and `trap_F3_bounds` (`EqualMassPitchforkBounds.lean`).
