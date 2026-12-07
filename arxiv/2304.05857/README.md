# Smooth Multi-Patch Scaled Boundary Isogeometric Analysis for Kirchhoff-Love Shells

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, definitions, assumptions, constructions,
lemma, remarks, and trimming algorithm in Sections 2–4 of `arXiv:2304.05857v1`, proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `Manuscript.tex` of
`arXiv:2304.05857v1` (*Smooth multi-patch scaled boundary isogeometric analysis for Kirchhoff-Love
shells*, M. Reichle, J. Arf, B. Simeon, S. Klinkel). Each discrepancy is accompanied by a compiling
Lean 4 counterexample on genuine carriers satisfying all standing assumptions of the paper, together
with the repaired formalization.

### 1. Surface Area Jacobian $\bar{J}$ in Section 2 (`Manuscript.tex`, line 152)

- **Source statement (`arXiv:2304.05857v1`, Section 2, line 152)**: After defining the unit normal
  $\mathbf{a}_3 = (\mathbf{a}_1 \times \mathbf{a}_2) / |\mathbf{a}_1 \times \mathbf{a}_2|$ on
  line 150, the prose on line 152 states: *"Further, we define the $L_2$-norm of the normal vector
  $\mathbf{a}_3$ as $\bar{J}$."*
- **Note**: Because $\mathbf{a}_3$ is already normalized to unit length, its Euclidean norm
  is identically $\|\mathbf{a}_3\|_2 = 1$. Substituting $\bar{J} = \|\mathbf{a}_3\|_2 = 1$ into the
  linearized bending strain formula on line 191 disagrees with the first variation $-\delta
  b_{\alpha\beta}$ of the negative second fundamental form whenever $\|\mathbf{a}_1 \times
  \mathbf{a}_2\|_2 \ne 1$, and breaks infinitesimal rigid-body strain-freeness. The intended
  quantity in line 191 (as in the cited formulation of Kaufmann et al.) is the unnormalized surface
  area Jacobian $\bar{J} = \|\mathbf{a}_1 \times \mathbf{a}_2\|_2$.
- **Lean counterexample**: `Papers.arxiv_2304_05857.erratum_line152_unitNormal_norm_counterexample`
  in `Papers/arxiv-2304.05857/KirchhoffShell.lean` constructs a smooth, everywhere-regular
  paraboloid mid-surface $\mathbf{a}(\theta^1, \theta^2) = (3\theta^1, \theta^2, 4\theta^1 +
  (\theta^1)^2)$ with surface Jacobian $\bar{J}(0) = 5$ and an infinitesimal rigid-body rotation
  $\mathbf{v}(\theta) = \omega \times \mathbf{a}(\theta)$, showing that the true bending strain
  vanishes (`bendingStrain a v 0 0 0 = 0`) whereas setting $\bar{J} = \|\mathbf{a}_3\|_2 = 1$ yields
  `bendingStrainLiteralJ a v 0 0 0 = -32 / 5 ≠ 0`.
- **Amended formalization**: `surfaceJacobian a θ := ‖cross3 (partialCoord 0 a θ) (partialCoord 1 a θ)‖`
  is used in `bendingStrain`, which satisfies the exact first-variation identity
  `hasDerivAt_neg_secondFundamentalForm_surface` and infinitesimal rigid-body strain-freeness
  `rigidBody_bendingStrain_eq_zero`.

### 2. Univariate B-Spline Derivative Formula in Section 3 (`Manuscript.tex`, Eq. (11), line 242)

- **Source statement (`arXiv:2304.05857v1`, Section 3, line 242)**:
  $$\partial_\zeta \widehat{B}_{i,p}^r(\zeta) = \frac{p}{\xi_{i+p} - \xi_i}\widehat{B}_{i,p-1}^{r-1}(\zeta) + \frac{p}{\xi_{i+p+1} - \xi_i}\widehat{B}_{i+1,p-1}^{r-1}(\zeta).$$
- **Note**: In the second term, the printed formula has a `+` sign instead of `-` and
  denominator $\xi_{i+p+1} - \xi_i$ instead of $\xi_{i+p+1} - \xi_{i+1}$. The standard Cox–de Boor
  derivative identity is
  $$\partial_\zeta \widehat{B}_{i,p}^r(\zeta) = \frac{p}{\xi_{i+p} - \xi_i}\widehat{B}_{i,p-1}^{r-1}(\zeta) - \frac{p}{\xi_{i+p+1} - \xi_{i+1}}\widehat{B}_{i+1,p-1}^{r-1}(\zeta).$$
- **Lean counterexample**: `Papers.arxiv_2304_05857.erratum_eq_soline_der_counterexample` in
  `Papers/arxiv-2304.05857/ScaledBoundary.lean` evaluates the degree-$1$ B-spline $\widehat{B}_{2,1}$
  (zero-based index `i = 1`) on the $1$-open clamped knot vector $(0, 0, \tfrac{1}{2}, 1, 1)$ at
  $\zeta = \tfrac{3}{4} \in (\tfrac{1}{2}, 1)$: the true derivative is `-2` (matching
  `BSpline.zBasisDeriv`), whereas `printedBSplineDeriv` evaluates to `1`.
- **Amended formalization**: All derivative calculations use the standard Cox–de Boor derivative
  `BSpline.zBasisDeriv` and `BSpline.deriv_zBasis_succ` from
  `PaperLib.NumericalAnalysis.Approximation.BSplineCalculus`.

### 3. Scaling-Center Basis Values at Nonzero Scaling Centers in Section 4.1 (`Manuscript.tex`, lines 637–639 vs. Eqs. (18)–(20), lines 645–650)

- **Source statement (`arXiv:2304.05857v1`, Section 4.1, lines 637–639 and 645–650)**: Lines
  637–639 specify that the three scaling-center basis functions satisfy
  $$\phi_{1,sc}(\mathbf{z}_0) = 1,\qquad \phi_{2,sc}(\mathbf{z}_0) = 0,\qquad \phi_{3,sc}(\mathbf{z}_0) = 0$$
  together with unit coordinate gradients for $\phi_{2,sc}$ and $\phi_{3,sc}$ at $\mathbf{z}_0$.
  Lines 645–647 then define $\hat{\phi}_{2,sc}^{(m)}$ and $\hat{\phi}_{3,sc}^{(m)}$ using unshifted
  control point coordinates $(\mathbf{C}_{i,j}^{(m)})_1$ and $(\mathbf{C}_{i,j}^{(m)})_2$, and line
  650 observes that $\phi_{1,sc}^{(m)} = 1$, $\phi_{2,sc}^{(m)} = \theta^1$, and
  $\phi_{3,sc}^{(m)} = \theta^2$ in a neighborhood of $\mathbf{z}_0$.
- **Note**: Because $\phi_{2,sc}(\theta) = \theta^1$ and $\phi_{3,sc}(\theta) = \theta^2$
  near $\mathbf{z}_0$, evaluating at $\theta = \mathbf{z}_0$ yields $\phi_{2,sc}(\mathbf{z}_0) =
  (\mathbf{z}_0)_1$ and $\phi_{3,sc}(\mathbf{z}_0) = (\mathbf{z}_0)_2$, which matches the vanishing
  requirements $\phi_{2,sc}(\mathbf{z}_0) = \phi_{3,sc}(\mathbf{z}_0) = 0$ of lines 638–639 only
  when $\mathbf{z}_0 = \mathbf{0}$ (indeed, in Fig. 6 where $\mathbf{z}_0 \approx (1.07, 0.63)$, the
  plotted values of $\phi_{2,sc}$ and $\phi_{3,sc}$ at $\mathbf{z}_0$ are approximately $1.07$ and
  $0.63$). Note that the three-dimensional linear span is unaffected.
- **Lean counterexample**: `Papers.arxiv_2304_05857.erratum_scBasis_nonzero_at_center` in
  `Papers/arxiv-2304.05857/ScalingCenterC1.lean` constructs a non-degenerate quadratic SB patch
  ($p = 2$, $N = 3$) with scaling center $\mathbf{z}_0 = (1, 1)$, proving that `scBasisParam2` and
  `scBasisParam3` evaluate to `1 ≠ 0` at $\xi = 0$, whereas the shifted coefficients
  $(\mathbf{C}_{i,j}^{(m)})_k - (\mathbf{z}_0)_k$ (`scBasisParam2Shifted`, `scBasisParam3Shifted`)
  vanish at $\xi = 0$.
- **Amended formalization**: `ScalingCenterC1.lean` formalizes both the paper's unshifted
  functions (`scBasisParam1`–`scBasisParam3`, proving exact reproduction of $1, \theta^1, \theta^2$
  on the first radial span) and the shifted Hermite-normalized functions (`scBasisParam2Shifted`,
  `scBasisParam3Shifted`), proving that both triples span the exact same subspace
  (`span_scBasisParam_eq_shifted`) and that the shifted triple satisfies all nine Hermite conditions
  of lines 637–639 for arbitrary $\mathbf{z}_0 \in \mathbb{R}^2$ (`scBasis_hermite_conditions`,
  `hermite_jet_of_scBasis_comb`).

## Source & Attribution

- **Title**: *Smooth multi-patch scaled boundary isogeometric analysis for Kirchhoff-Love shells*
- **Author(s)**: Mathias Reichle, Jeremias Arf, Bernd Simeon, Sven Klinkel
- **Copyright**: Copyright © 2023 Mathias Reichle, Jeremias Arf, Bernd Simeon, Sven Klinkel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.05857 (`arXiv:2304.05857v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, assumptions, constructions, proofs, remarks,
  and the trimming partition specification in Sections 2, 3, and 4 of `arXiv:2304.05857v1`
  (`Manuscript.tex`, lines 143–902).
- **Out of scope**: Section 5 (`Manuscript.tex`, lines 904–1985) consists of MATLAB/GeoPDEs
  numerical benchmarks, mesh visualizations, and empirical convergence plots (flat square shell,
  Scordelis-Lo roof, hyperbolic paraboloid, perforated flat plate, and violin shell) and is not
  formalized.

## Section-to-Module Mapping

| Paper Section (`arXiv:2304.05857v1`) | Lean Module | Key Results |
|:--- |:--- |:--- |
| Section 2: Kirchhoff-Love shell formulation (L143–213) | `Papers/arxiv-2304.05857/KirchhoffShell.lean` | Mid-surface metric and normal frame, `covariantMetric_posDef`, `contravariantMetric_posDef`, `inner_contravariantBasis_covariant`, `hasDerivAt_neg_secondFundamentalForm_surface`, `rigidBody_membraneStrain_eq_zero`, `rigidBody_bendingStrain_eq_zero`, `hookeTensor_posDef`, `shellBilinearForm_symm`, `shellBilinearForm_nonneg`, `IsDiscreteKLSolution`, `isDiscreteKLSolution_rigidBody_compat` |
| Section 3: B-splines and SB-IGA (L214–374) & radial vanishing bounds (Sec. 4.1, L625–626) | `Papers/arxiv-2304.05857/ScaledBoundary.lean` | Tensor NURBS × B-spline basis (`sbTensorBasis`, `sum_sbTensorBasis_eq_one`), Greville linear precision (`sum_grevilleAbscissa_mul_zBasis_clamped`), planar and affine-radial SB parametrizations (`sbParam`, `sbParamAffine`, `sbParam_eq_sum_controlPoints`, `sbParam_eq_sum_inner_layers_on_first_span`), radial vanishing (`zBasis_O_sq_of_ge_three`, `zBasisDeriv_O_linear_of_ge_three`), multi-patch IGA spaces (`IsMultiPatchPartition`, `multiPatchIGASpace`, `multiPatchC1IGASpace`, `IsRegularPatchCoupling`, `shellMidSurfacePatch`), and two-patch witness (`exists_two_patch_regular_coupling_witness`) |
| Section 4 intro (Assumption 2, L523–527) & Section 4.1 Steps 1–3, Remark 2 (L586–688) | `Papers/arxiv-2304.05857/ScalingCenterC1.lean` | Removed-basis chain rule and inverse Jacobian (`physicalGrad_of_sbParam_derivs`), vanishing scaling-center gradient and Fréchet derivative (`tendsto_physicalGrad_quad_model`, `tendsto_physicalGrad_of_O_sq`, `hasFDerivAt_zero_of_removed_basis`, `hasFDerivAt_zero_of_multiPatch_removed_basis`), scaling center basis and Hermite 1-jet determination (`scBasisParam1`–`scBasisParam3`, `scBasisParam2Shifted`, `scBasisParam3Shifted`, `span_scBasisParam_eq_shifted`, `scBasis_hermite_conditions`, `hermite_jet_of_scBasis_comb`), derivative jump Gram matrix and null-space characterization (`jumpMatrix`, `mem_ker_jumpMatrix_iff_jump_eq_zero`, `multiInterfaceJumpMatrix`, `mem_ker_multiInterfaceJumpMatrix_iff`), transformation matrix (`transformedBasis`, `transformedBasis_comp`), and vector $C^1$ lifting (`contDiffOn_vector_of_coords_mem_multiPatchC1IGASpace`) |
| Section 4.1 Definition 1 (L689–699), Lemma 1 (L755–764), Remark 1 (L331–333) & Section 4.2 (L766–893, Fig. 8, Alg. 1) | `Papers/arxiv-2304.05857/QuasiASG1.lean` | Two-patch and multi-patch AS-$G^1$ gluing (`lemma_quasi_ASG1_sbParam`, `lemma_quasi_ASG1_sbParamAffine`, `lemma_quasi_ASG1_sbParamAffine_via_bilinear`, `isAnalysisSuitableG1_sbParamAffine`, `c1_gluing_of_sbParam`), osculating bilinear 1-jet approximation (`sbParamAffine_jet_eq_osculatingBilinear`, `sbParam_sub_osculatingBilinear_isLittleO`), curved two-patch witness (`exists_curved_sb_quasi_ASG1_witness`), star-convexity (`starConvex_sbParam_image`), two-center inter-block straight-interface coupling (`satisfiesASG1Gluing_sbBlock_straight_interface`, `isAnalysisSuitableG1_sbBlock_straight_interface`), exact NURBS boundary refinement (`clampedNurbsCurve_insertKnot_eq`), trimming partition soundness (`IsValidSBTrimmingPartition`, `isValidSBTrimmingPartition_interBlock_asg1`), and the Fig. 8 perforated square witness (`not_starConvex_puncturedSquare`, `puncturedSquare_interBlock_asg1`) |
| Reusable textbook background: Planar AS-$G^1$ two-patch parametrizations (Collin–Sangalli–Takacs 2016) | `PaperLib/NumericalAnalysis/Approximation/AnalysisSuitableG1.lean` | `Isoparametric.det2`, `Isoparametric.SatisfiesASG1Gluing`, `Isoparametric.IsAnalysisSuitableG1`, `Isoparametric.bilinearPatch`, `Isoparametric.satisfiesASG1Gluing_bilinear`, `Isoparametric.isAnalysisSuitableG1_bilinear`, `Isoparametric.c1_gluing_of_asg1`, `Isoparametric.eq_of_c1_gluing`, and positive/negative sharpness witnesses |
