# A class of nonlinear elasticity problems with no local but many global minimizers

Lean 4 formalization of **Yury Grabovsky and Lev Truskinovsky**, *A class of nonlinear elasticity
problems with no local but many global minimizers*, [`arXiv:2301.01870v1`](https://arxiv.org/abs/2301.01870)
(compiled LaTeX source: `GT_JElas2023b.tex`).

## Formalization Notes

### 1. Sign of the Remainder Term $R(z)$ in the Appendix B Perturbation Equation

- **Source location**: `GT_JElas2023b.tex`, Appendix B, perturbation equation (lines 1705–1711,
  `arXiv:2301.01870v1`).
- **Note**: Substituting the corner perturbation $u(s) = u_0(s) + w(s)$ around the linear corner
  ansatz $u_0(s) = 1 + m(s - 1)$ (with corner slope $m = \sqrt{(1 - \omega)/(1 + \omega)}$) into
  the generating integral equation
  $$\int_0^1 \left[\cos(zs)\sinh(z u(s)) + \sin(z u(s))\cosh(zs)\right] ds
  = \frac{\omega + 1}{z}\sinh z \sin z$$
  and subtracting the integrated linear-ansatz identity
  $$\int_0^1 \left[\cos(zs)\sinh(z u_0(s)) + \sin(z u_0(s))\cosh(zs)\right] ds
  = \frac{\omega + 1}{z}\sinh z \sin z + R(z),$$
  where $R(z) = \frac{m(\cos(z(1-m)) - \cosh(z(1-m)))}{z(m^2 + 1)}$, yields $-R(z)$ on the
  right-hand side of the perturbation equation, whereas the compiled text prints $+R(z)$:
  $$\int_0^1 \Bigl[\cos(zs)\bigl(\sinh(z u_0(s))(\cosh(z w(s)) - 1) + \cosh(z u_0(s))\sinh(z w(s))\bigr)
  + \cosh(zs)\bigl(\sin(z u_0(s))(\cos(z w(s)) - 1) + \cos(z u_0(s))\sin(z w(s))\bigr)\Bigr] ds
  = -R(z)$$
  (equivalently, $\int_0^1 [\cos(zs)(\sinh(z(u_0(s)+w(s))) - \sinh(z u_0(s))) + \cosh(zs)(\sin(z(u_0(s)+w(s))) - \sin(z u_0(s)))]\,ds = -R(z)$, printed as $= R(z)$ in Appendix B).
- **Impact**: In the asymptotic analysis immediately following the perturbation equation
  (`GT_JElas2023b.tex`, lines 1715–1725), only the exponential growth rate $e^{(1-m)z}$ of $|R(z)|$
  as $z \to +\infty$ is used to reach a contradiction; hence the non-existence conclusion of
  Appendix B is unaffected.
- **Formalized counterexample & repair**: See
  [`SquareInclusionNonExistence.lean`](Papers/arxiv_2301_01870/SquareInclusionNonExistence.lean):
  - `exists_counterexample_printed_upert`: explicit counterexample (`ω = 3/5`, giving corner slope
    `m = 1/2`, `z = 1`, and constant function `u(s) = a` with `a ∈ (0, 1)` solving the generating
    integral equation via the Intermediate Value Theorem) showing that the printed `+R(z)`
    identity fails while the generating integral equation holds.
  - `squareGeneratingEq_iff_upert_repaired`: proof that the generating integral equation is
    equivalent to the amended perturbation identity (`upertLHS`) with `-R(z)`.

## Source & Attribution

- **Title**: *A class of nonlinear elasticity problems with no local but many global minimizers*
- **Author(s)**: Yury Grabovsky, Lev Truskinovsky
- **Copyright**: Copyright © 2023 Yury Grabovsky, Lev Truskinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.01870 (`arXiv:2301.01870v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in this formalization are proved completely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and no additional axioms.

The formalization covers all analytical sections and appendices of `arXiv:2301.01870v1`:

1. **Section 1 & Section 2**:
   - Nonlinear and geometrically linearized Hadamard energy densities ((1.1)–(1.4)), strain
     invariants, and the null-Lagrangian decomposition via $J_2(\mathbf{H})$ ((2.6), (2.8)).
   - Null-Lagrangian invariance of $J_2(D\varphi)$ on periodic cells via Friedrichs mollification.
   - Explicit periodic quasiconvexification $QW_0(\mathbf{H})$ (Theorem 2.1, (2.4)), bi-quadratic
     binodal thresholds $\theta_1 < \theta_2$ ((2.13)), convex envelope $\Phi^{**}$,
     characterization of the admissible gradient set $\mathcal{A}$ (Corollary 2.2, (2.3), (2.16)),
     and acoustic-threshold remarks (Remark 2.4).
   - Jump set equations ((2.17)), rank-one line instability (Lemma 2.3), absence of metastable
     strong local minimizers in hard devices (Theorem 2.5 & Remark 2.6), and the $C^1$-convex
     decomposition $QW_0(\mathbf{H}) = -2\mu J_2(\mathbf{H}) + C(\mathbf{H})$.
2. **Section 3**:
   - First Piola–Kirchhoff stress $\mathbf{P}$ and Eshelby energy-momentum tensor $\mathbf{P}^*$,
     stationary equilibrium definition (Definition 3.1), global minimizer sufficiency on
     star-shaped domains (Theorem 3.2, (3.4)), nonlinear Clapeyron boundary-integral formula
     (Lemma 3.3, (3.5)), and rank-one convexity support inequality (Lemma 3.4, (3.6)).
3. **Section 4**:
   - Hadamard equilibrium reduction ((4.4)), $J_2$ skew-gradient identity ((4.5)),
     Jensen/supporting-hyperplane inequality ((4.6)), symmetry of $\nabla\varphi$ ((4.9)), volume
     fraction formula ((4.12)), uniqueness of the affine minimizer outside $(\theta_1, \theta_2)$,
     and free-boundary Poisson equation ((4.13)).
   - Explicit concentric sphere potential $h_\omega(|x|)$ ((4.14)) for $d \ge 3$ (boundary
     vanishing, $C^1$ interface matching at $r_0 = \omega^{1/d}$, and piecewise radial Laplacian),
     complementary spherical shell $-h_{1-\omega}(|x|)$ (morphological hysteresis), and Hashin
     multi-ball scaling $R_i^2 h_\omega(|x - x_i|/R_i)$.
4. **Appendix A**:
   - Acoustic tensor degeneracy $\det \mathbf{A}_0(\mathbf{n}) = 0$ on the strict
     rank-one convexification locus $RW(\mathbf{F}_0) < W(\mathbf{F}_0)$ (Theorem A.1) and
     explicit acoustic tensor formula (A.1) for $W_0$.
5. **Appendix B**:
   - Complex-variable reformulation ((B.1)), four-fold rotational symmetry ((B.2)), holomorphic
     moment equations ((B.3)–(B.5)), corner slope formula, generating integral equation,
     asymptotic integration by parts for the perturbation equation, non-existence of $C^3$ or
     localized corner-perturbed square-symmetric simple-topology inclusions, and the sign repair
     in the perturbation equation (see `## Formalization Notes`).

## Module Structure

| Module | Paper Section | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2301_01870`](Papers/arxiv_2301_01870/) | Umbrella | Re-exports all 10 formalization modules |
| [`HadamardEnergy.lean`](Papers/arxiv_2301_01870/HadamardEnergy.lean) | Sec. 1–2 ((1.1)–(1.4)) | `jacobianMatrix`, `nonlinearHadamardEnergy`, `modifiedHadamardEnergy`, `hadamardLinearizedEnergy`, `biQuadraticPotential`, `j2Invariant`, `frobInner_devStrain_self` |
| [`NullLagrangianJ2.lean`](Papers/arxiv_2301_01870/NullLagrangianJ2.lean) | Sec. 2 ((2.6)) | `IsUnitCubePeriodic`, `integral_jacobianMatrix_eq_zero_of_isUnitCubePeriodic`, `integral_j2Invariant_add_jacobianMatrix_of_isUnitCubePeriodic` |
| [`HadamardQuasiconvexification.lean`](Papers/arxiv_2301_01870/HadamardQuasiconvexification.lean) | Sec. 2 (Thm 2.1, Cor 2.2) | `periodicQuasiconvexEnv`, `periodicQuasiconvexEnv_hadamardLinearizedEnergy`, `binodalLeft`, `binodalRight`, `biQuadraticPhiEnv`, `admissibleGradientSet_hadamardLinearizedEnergy_biQuadratic` |
| [`NoMetastability.lean`](Papers/arxiv_2301_01870/NoMetastability.lean) | Sec. 2 (Lem 2.3, Thm 2.5, Rem 2.6) | `SatisfiesJumpSetEquations`, `phase_interchange_stability_of_rankOneSupport`, `not_rankOneSupportAt_openSegment_of_jumpSet`, `globalMinimizer_of_nullLagrangian_plus_supported`, `globalMinimizer_of_nullLagrangian_plus_convex`, `hadamardLinearizedEnergy_quasiconvex_decomp` |
| [`ClapeyronGlobalMinimizers.lean`](Papers/arxiv_2301_01870/ClapeyronGlobalMinimizers.lean) | Sec. 3 (Def 3.1, Thm 3.2, Lem 3.3–3.4) | `piolaKirchhoff`, `eshelbyTensor`, `IsStationary`, `nonlinear_clapeyron`, `rankOneConvex_ge_add_vecMulVec_of_eq`, `globalMinimizer_of_stationary_starShaped` |
| [`AttainmentMultiplicity.lean`](Papers/arxiv_2301_01870/AttainmentMultiplicity.lean) | Sec. 4 ((4.4)–(4.13)) | `gradMatrix_hadamardLinearizedEnergy`, `div_piolaKirchhoff_hadamardLinearizedEnergy_eq_zequil`, `integral_skew_add_phiDeriv_div_eq_zero`, `integral_phiDeriv_mul_div_nonneg`, `volumeFraction_eq_of_two_phase_div`, `scalarLaplacian_eq_freeBoundary_poisson` |
| [`ConcentricSpheres.lean`](Papers/arxiv_2301_01870/ConcentricSpheres.lean) | Sec. 4 ((4.14)) | `concentricSphereRadialPotential`, `concentricSpherePotential`, `scalarLaplacian_concentricSpherePotential_inner`, `scalarLaplacian_concentricSpherePotential_outer`, `complementaryShellPotential`, `hashinBallPotential` |
| [`AcousticTensorDegeneracy.lean`](Papers/arxiv_2301_01870/AcousticTensorDegeneracy.lean) | App. A (Thm A.1, (A.1)) | `acousticTensor`, `rankOneConvexEnvelope`, `exists_unit_det_acousticTensor_eq_zero_of_lt`, `det_acousticTensor_hadamardLinearizedEnergy` |
| [`SquareComplexPotentials.lean`](Papers/arxiv_2301_01870/SquareComplexPotentials.lean) | App. B ((B.1)–(B.5), corner slope) | `complexPotentialPlus`, `complexPotentialMinus`, `complexPotentialPlus_sub_complexPotentialMinus`, `complexPotentialMinus_mul_I_of_rot_invariant`, `gammaMoment_eq_iff`, `cornerSlope` |
| [`SquareInclusionNonExistence.lean`](Papers/arxiv_2301_01870/SquareInclusionNonExistence.lean) | App. B (generating & perturbation eqs.) | `squareGeneratingLHS`, `squareGeneratingRHS`, `upertLHS`, `squareGeneratingEq_iff_upert_repaired`, `exists_counterexample_printed_upert`, `not_exists_c3_squareGeneratingEq_outside_Ioc`, `not_exists_localizedCornerPerturbation_squareGeneratingEq` |
