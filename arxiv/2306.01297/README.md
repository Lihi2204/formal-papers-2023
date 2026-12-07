# Formalization of `arXiv:2306.01297v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite the pinned `arXiv:2306.01297v2` manuscript
`BC_CFD_NEW_VISC_V10.tex`. Every discrepancy is confirmed by a compiling Lean 4 counterexample on
a genuine smooth bounded domain or physical fluid state in `Papers/arxiv_2306_01297/Errata.lean`,
paired with the corresponding sharp amended result in the formalization. (`Errata.lean` also
retains three v1-to-v2 regression checks — `iee_literal_inflow_R_counterexample`,
`cee_literal_dirichlet_R2_counterexample`, and `inse_literal_lower_block_sign_counterexample` —
confirming earlier v1 expressions that were already corrected by the author in `arXiv:2306.01297v2`.)

### 1. Missing factor `2` in Definition 3.1 (Subsection 3.1)

- **Source location**: Definition 3.1, Subsection 3.1, `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`).
- **Note**: Definition 3.1 defines strong energy boundedness by
  $\|U\|_P^2 \le \|F\|_P^2 + \int_0^t (\oint G^T G\,ds)\,dt$.
  From the energy rate identity in Proposition 3.2,
  $\frac{1}{2}\frac{d}{dt}\|U\|_P^2 + \oint_{\partial\Omega} U^T (n_i A_i) U\,ds = 0$,
  together with the Proposition 3.2 boundary bound,
  $\oint_{\partial\Omega} U^T (n_i A_i) U\,ds \ge -\oint_{\partial\Omega} G^T G\,ds$,
  multiplying by $2$ gives $\frac{d}{dt}\|U\|_P^2 \le 2 \oint_{\partial\Omega} G^T G\,ds$, which
  integrates to
  $$\|U\|_P^2 \le \|F\|_P^2 + 2 \int_0^t \left(\oint_{\partial\Omega} G^T G\,ds\right) dt.$$
  (Note that the semi-discrete Eq. (5.11) in Proposition 5.1 includes this factor of $2$.)
- **Counterexample and formalization**: `def21_strong_energy_bound_factor_counterexample` (`Errata.lean`)
  constructs a $C^1$ skew-symmetric advection solution on the 2D unit disk
  $\Omega = B_1(0) \subset \mathbb{R}^2$ satisfying all standing smoothness, skew-symmetry, and
  boundary-flux assumptions of Proposition 3.2, for which
  $\|U(1/10)\|_P^2 = \|F\|_P^2 + 2 \int_0^{1/10} (\oint G^T G\,ds)\,d\tau$ with strictly positive
  boundary integral, giving a counterexample to `IsStronglyEnergyBoundedLiteral`. The sharp factor-$2$ bound is
  `IsStronglyEnergyBounded`, proved in `inviscid_stronglyEnergyBounded`,
  `viscous_stronglyEnergyBounded`, `inviscid_stronglyEnergyBounded_1D`, and
  `viscous_stronglyEnergyBounded_1D`.

### 2. Entry $(1, 1)$ of the symmetrized 2D shallow water boundary matrix (Subsection 6.2, Eq. (6.15))

- **Source location**: Subsection 6.2, Eq. (6.15), `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`).
- **Note**: Computing $\frac{1}{2}((n_1 A + n_2 B) + (n_1 A + n_2 B)^T)$ directly from the
  skew-symmetric matrices in Subsection 6.2, where $A_{11} = \alpha u$ and $B_{11} = \beta v$, gives
  $(1, 1)$ entry $\alpha n_1 u + \beta n_2 v$ rather than
  $\frac{\alpha + \beta}{2} u_n = \frac{\alpha + \beta}{2}(n_1 u + n_2 v)$ printed in Eq. (6.15).
  The two agree only when $\alpha = \beta$ or $n_1 u = n_2 v$; the exact $(1, 1)$ entry
  $\alpha n_1 u + \beta n_2 v$ is needed to cancel $\alpha, \beta$ against the off-diagonal terms
  $\frac{1-\alpha}{2} n_1 \sqrt{U_1}$ and $\frac{1-\beta}{2} n_2 \sqrt{U_1}$ in
  `Uᵀ (n₁ A + n₂ B) U`.
- **Counterexample and formalization**: `swe_literal_symm_boundary_matrix_counterexample` (`Errata.lean`)
  tests $\alpha = 1$, $\beta = 0$, $n_1 = 1$, $n_2 = 0$, $U = (1, 1, 0)^T$, yielding $(1, 1)$ entry
  $1/2 \ne 1$ and quadratic form $1 \ne 3/2$. The exact matrix identity and parameter independence
  are proved in `swe_symmetric_boundary_matrix_eq` and `swe_boundary_param_independent`
  (`ShallowAndCompressibleFlows.lean`).

### 3. 2D compressible Euler scaling and Mach sign-switch threshold (Subsection 6.3, Eq. (6.21) and Eq. (6.26))

- **Source location**: Subsection 6.3, Eq. (6.21) and Eq. (6.26), `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`).
- **Discrepancies**:
  1. **Factor of $1/2$ in Eq. (6.21) and Eq. (6.26)**: With $A, B$ defined earlier in Subsection 6.3
     carrying the leading factor $1/2$, the form $\Phi^T (n_1 A + n_2 B) \Phi$ equals $1/2$ of the
     displayed right-hand sides in Eq. (6.21) and Eq. (6.26); equivalently,
     $2\,\Phi^T (n_1 A + n_2 B) \Phi$ equals those right-hand sides.
  2. **Inverted Mach threshold expression and numerical value $0.95$**: Subsection 6.3 states
     correctly in the definition of $\Psi(M_n)$ that
     $\Psi(M_n) = 1 - \frac{2(\gamma-1)}{\gamma(2-\gamma) M_n^2}$ switches sign at
     $M_n^2 = \frac{2(\gamma - 1)}{\gamma(2 - \gamma)}$, whereas the subsequent display prints the
     inverted ratio $M_n^2 = \frac{\gamma(2 - \gamma)}{2(\gamma - 1)}$. For $\gamma = 1.4 = 7/5$,
     the true threshold is $M_n^2 = 20/21$, giving $|M_n| = \sqrt{20/21} \approx 0.9759 > 0.97$
     rather than $|M_n| \approx 0.95$.
- **Counterexample and formalization**: `cee_literal_rotated_contraction_factor_counterexample` and
  `cee_literal_mach_threshold_counterexample` (`Errata.lean`) verify both discrepancies on physical
  states. Amended statements are proved in `cee_boundary_double_eq_rotated`,
  `cee_boundary_double_eq_contracted`, `ceeMachPsi_zero_iff`, and `ceeMachPsi_critical_values`
  (`ShallowAndCompressibleFlows.lean`).

## Source & Attribution

- **Title**: *Nonlinear Boundary Conditions for Initial Boundary Value Problems with Applications in Computational Fluid Dynamics*
- **Author(s)**: Jan Nordström
- **Copyright**: Copyright © 2023 Jan Nordström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.01297 (`arXiv:2306.01297v2`); DOI: https://doi.org/10.1016/j.jcp.2023.112685; Journal of Computational Physics 498 (2024) 112685
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable compiled definitions, propositions, lemmas, worked CFD examples, and mathematical remarks in `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`). Section 7 discusses open questions for nonlinear boundary conditions: Subsection 7.2 consists of heuristic discussion and speculative remarks on nonlinear uniqueness and four boundary-condition scenarios, while the algebraic variable transformation Remark in Subsection 7.1 is formalized in `IncompressibleFlows.lean` (`iee_alt_variables_identity`).

All declarations live strictly inside `namespace Papers.arxiv_2306_01297`, and every theorem across all eight modules is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Verified mathematical discrepancies in `arXiv:2306.01297v2` are documented with compiling Lean counterexamples on genuine domains and physical states in `## Formalization Notes` and `Papers/arxiv_2306_01297/Errata.lean`.

## Canonical Shared Carriers Reused

- Smooth bounded Euclidean domains `Ω ⊆ ℝᵏ` (`2 ≤ k`), global smooth defining functions, inward unit normals, surface measures, and the Gauss–Green theorem: `TauCeti.PDE.IsSmoothBoundedDomain`, `TauCeti.PDE.exists_globalSmoothDefiningFunction`, `TauCeti.PDE.surfaceMeasure`, `TauCeti.PDE.divVec`, and `TauCeti.PDE.gaussGreen_smoothDomain` (`PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts`, `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen`).
- Compressible Euler physical states and sound speed: `TauCeti.PDE.CompressibleEuler.IsPhysical`, `primToCons`, `soundSpeed`, `pressure` (`PaperLib.Analysis.PDE.CompressibleEuler`).
- Summation-by-parts operators and trapezoidal FSBP quadrature: `NumericalAnalysis.SummationByParts.IsFSBPOperator`, `stiffnessMatrix`, `boundaryRestriction`, `trapezoidalGrid`, `trapezoidalWeights`, `trapezoidalDiff` (`PaperLib.NumericalAnalysis.SummationByParts.Operator`).
- Block Schur complement positive semidefiniteness and Kronecker commutation permutation: `Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁` (`PaperLib.LinearAlgebra.Matrix.AlbertSchur`) and `Matrix.kroneckerComm` (`PaperLib.LinearAlgebra.Matrix.Kronecker`).

## Section-to-Module Mapping

| Compiled Source Section (`arXiv:2306.01297v2`, `BC_CFD_NEW_VISC_V10.tex`) | Lean Module (`Papers/arxiv_2306.01297/`) | Key Declarations |
|:--- |:--- |:--- |
| Section 3 / Subsection 3.1: Definition 3.1, Proposition 3.2 | `EnergyMethod.lean` | `energyNormSq`, `boundaryEnergyFlux`, `SolvesSkewFormIBVP`, `IsSkewSymmetricSystem`, `IsEnergyConserving`, `IsEnergyBounded`, `IsStronglyEnergyBounded`, `inviscid_energy_rate_identity`, `inviscid_energyConserving`, `inviscid_energyBounded`, `inviscid_stronglyEnergyBounded` |
| Subsection 3.1 entropy (Proposition 3.3) & Subsection 3.2 (Proposition 3.4) | `ViscousEnergyMethod.lean` | `viscousBoundaryFlux`, `mathEntropy`, `entropyFlux`, `entropy_conservation_law`, `entropy_compatibility`, `viscous_green_identity`, `viscous_energy_rate_identity`, `viscous_energyBounded`, `viscous_stronglyEnergyBounded` |
| Section 3 1D bounded-interval `(a, b)` specialization & 2D unit-disk non-vacuity witnesses | `EnergyMethod1D.lean` | `energyNormSq1D`, `inviscid_energyConserving_1D`, `inviscid_energyBounded_1D`, `inviscid_stronglyEnergyBounded_1D`, `entropy_conservation_law_1D`, `viscous_energyBounded_1D`, `viscous_stronglyEnergyBounded_1D`, `unitDiskTransportSkewWitness`, `unitDiskRotationSkewWitness` |
| Section 4: Remark 4.1, Subsection 4.1, Subsection 4.2 Lemma 4.2, Eq. (4.16), Subsection 4.3 | `NonlinearBoundaryTheory.lean` | `sylvester_neg_count_eq`, `linear_dirichlet_strong_bound`, `WeakRCondition`, `StrongRCondition`, `SCondition`, `neumannSeries_eq_inv_one_sub`, `genBC_strong_homogeneous`, `genBC_strong_inhomogeneous`, `genBC_weak_homogeneous`, `genBC_weak_inhomogeneous`, `genBC_form_expanded_eq`, `continuous_genBC_strong_stronglyEnergyBounded`, `continuous_genBC_weak_stronglyEnergyBounded`, `viscous_characteristic_block_form`, `viscous_rank_deficiency_reduction` |
| Subsections 6.1 (2D IEE, including Example 6.1 strongly-bounded `R = (R₁, 0)ᵀ, S = diag(α, β)` inflow), 6.4 (2D INSE), and Subsection 7.1 Remark: alternative variables, shear-flow witness | `IncompressibleFlows.lean` | `ieeFlux_isSkewSymmetricSystem`, `iee_boundary_rotation_identity`, `iee_congruence_diagonalization`, `iee_inflow_dirichlet_repaired`, `iee_inflow_example_operator_eq`, `iee_inflow_sCompute_mat_eq`, `iee_inflow_modified_strongly_bounded_iff`, `iee_inflow_modified_strong_weak`, `iee_inflow_modified_witness`, `iee_outflow_characteristic`, `iee_alt_variables_identity`, `inse_six_by_six_block_form`, `inse_lower_block_rank_reduction`, `inse_four_by_four_reduced`, `inse_inflow_dirichlet`, `inse_outflow_characteristic`, `iee_unitDiskShearWitness` |
| Subsections 6.2 (2D SWE) and 6.3 (2D CEE) applications | `ShallowAndCompressibleFlows.lean` | `swe_isSkewSymmetricSystem`, `swe_symmetric_boundary_matrix_eq`, `swe_boundary_param_independent`, `swe_inflow_dirichlet`, `swe_inflow_characteristic`, `swe_outflow_unconstrained`, `cee_soundSpeed_eq`, `cee_isSkewSymmetricSystem`, `cee_boundary_double_eq_rotated`, `cee_boundary_double_eq_contracted`, `cee_outflow_unconstrained`, `ceeMachPsi_zero_iff`, `ceeMachPsi_critical_values`, `cee_characteristic_diagonal_identity`, `cee_inflow_dirichlet_repaired`, `cee_inflow_characteristic`, `swe_cee_physical_inflow_inhabited` |
| Subsection 2.3 (1D scalar SBP-SAT eigenvalue localization, Eqs. (2.14)–(2.17)) and Section 5 (Multi-SBP identities, Kronecker discrete lifting, Proposition 5.1, Eq. (5.11), trapezoidal FSBP witnesses) | `SemiDiscreteSBP.lean` | `IsNodalRestriction`, `IsDiscreteSBPOperator`, `multi_sbp_identity`, `discreteDCMat`, `discreteLiftingOp`, `discrete_lifting_pairing_identity`, `SolvesSemiDiscreteScheme`, `semiDiscrete_energy_rate_identity`, `semiDiscrete_nonlinear_stable`, `semiDiscrete_strongly_nonlinear_stable`, `trapezoidalAdvectionSemiDiscreteWitness`, `scalar1D_sbp_sat_operator_eq`, `scalar1D_sbp_sat_eigenvalue_re_identity`, `scalar1D_sbp_sat_eigenvalue_re_nonneg`, `scalar1D_sbp_sat_hasEigenvalue_re_nonneg`, `trapezoidalScalar1DEigenvalueWitness` |
| Compiled-source discrepancy counterexamples & v1-to-v2 regression checks | `Errata.lean` | `def21_strong_energy_bound_factor_counterexample`, `swe_literal_symm_boundary_matrix_counterexample`, `cee_literal_rotated_contraction_factor_counterexample`, `cee_literal_mach_threshold_counterexample`, `iee_literal_inflow_R_counterexample`, `cee_literal_dirichlet_R2_counterexample`, `inse_literal_lower_block_sign_counterexample` |
