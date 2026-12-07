# Hooke and Coulomb Energy of Tripod Spiders (`arXiv:2301.09314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giorgi Khimshiashvili and Dirk Siersma, *"Hooke and Coulomb energy of tripod spiders"* (`Spider3Leg_Jan12.tex`, `arXiv:2301.09314v1`; arXiv metadata title *"Hooke and Coulomn Energy of Tripod Spiders"*).

All declarations live in `namespace Papers.arxiv_2301_09314`, built on canonical Euclidean, calculus, smooth manifold, Morse-theoretic, and singular homology carriers from `Mathlib`, `TauCeti`, and `PaperLib`, and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Formalization Notes

This section records four minor typographical and algebraic discrepancies observed while formalizing Giorgi Khimshiashvili and Dirk Siersma, *"Hooke and Coulomb energy of tripod spiders"* (`Spider3Leg_Jan12.tex`, `arXiv:2301.09314v1`). Each item below is backed by an explicit standard-Lean-axiom counterexample theorem in [`ErrataCounterexamples.lean`](Papers/arxiv_2301_09314/ErrataCounterexamples.lean) and an amended statement proved in [`Basic.lean`](Papers/arxiv_2301_09314/Basic.lean), [`WorkspaceTopology.lean`](Papers/arxiv_2301_09314/WorkspaceTopology.lean), or [`CoulombControl.lean`](Papers/arxiv_2301_09314/CoulombControl.lean).

### 1. Missing Factor of `3` in the Hooke Energy Completion of Squares (`Spider3Leg_Jan12.tex:141`)

- **Printed source (`Spider3Leg_Jan12.tex:141`, `arXiv:2301.09314v1`)**:
  > Note that $H(X) = ||x-z||^2 + K$, where $z = \frac{1}{3}(a+b+c)$, the center of gravity $Z$ and $K = ||a||^2 + ||b^||^2 + ||c||^2 - ||z||^2$.
- **Discrepancy and repair**: Completing the square across all three equal-weight Hooke summands $\|x - a\|^2 + \|x - b\|^2 + \|x - c\|^2$ yields a coefficient of `3` on both $\|x - z\|^2$ and $\|z\|^2$:
  $$H(x) = 3\|x - z\|^2 + \bigl(\|a\|^2 + \|b\|^2 + \|c\|^2 - 3\|z\|^2\bigr) = 3\|x - z\|^2 + H(z).$$
  This is proved as `Papers.arxiv_2301_09314.hookeEnergy_eq_three_norm_sq_add` and `Papers.arxiv_2301_09314.hookeEnergy_centroid_eq` in [`Basic.lean`](Papers/arxiv_2301_09314/Basic.lean).
- **Counterexample theorem**: `Papers.arxiv_2301_09314.erratum_hookeExpansion_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2301_09314/ErrataCounterexamples.lean) evaluates both formulas on the non-collinear triangle $A = (-4, 0)$, $B = (4, 0)$, $C = (0, 3)$ (centroid $z = (0, 1)$), showing $H(z) = 38 \ne 40$ and $H(2, 1) = 50 \ne 44$.

### 2. Betti and Morse Index Typos in Remark 2 (`Spider3Leg_Jan12.tex:208–210`)

- **Printed source (`Spider3Leg_Jan12.tex:208–210`, `arXiv:2301.09314v1`)**:
  > In 2.1: $b_0 = 1, b_i = 0 \; (i \ge 1)$ and $\mu_1 = 1, \mu_i = 0 \; (i \ge 1)$,
  > In 2.2: $b_0 = 1, b_i = 0 \; (i \ge 1)$ and $\mu_1 = 1, \mu_i = 0 \; (i \ge 1)$,
  > In 2.3: $b_0 = 1, b_2 = 3, b_i = 0 \; (i \ge 2)$ and $\mu_1 = 1, \mu_1 = 3, \mu_i = 0 \; (i \ge 2)$.
- **Discrepancy and repair**:
  - In Cases 2.1 and 2.2 ($\mathbb{R}^2$ and the maximal-disc workspace $W$), the unique nondegenerate critical point at the centroid $Z$ is a minimum of Morse index `0` ($\mu_0 = 1$, $\mu_i = 0$ for $i \ge 1$), rather than index `1` ($\mu_1 = 1$).
  - In Case 2.3 (the 3-hole workspace $W_2$), the second Betti number is $b_2 = 0$ while the first Betti number is $b_1 = 3$, matching the critical-point counts $\mu_0 = 1$ (interior minimum at $Z$), $\mu_1 = 3$ (the three outer boundary saddles from Proposition 2), and $\mu_i = 0$ for $i \ge 2$.
  These identities and Morse perfection are proved in `Papers.arxiv_2301_09314.remark2_plane`, `Papers.arxiv_2301_09314.remark2_maxDiscWorkspace`, and `Papers.arxiv_2301_09314.remark2_threeHoleWorkspace` in [`WorkspaceTopology.lean`](Papers/arxiv_2301_09314/WorkspaceTopology.lean).
- **Counterexample theorems**: `Papers.arxiv_2301_09314.erratum_remark2_maxDisc_morseIndex_counterexample` (showing $\mu_1 = 0 \ne 1$ and $\mu_0 = 1$ in Cases 2.1 and 2.2 on `witnessA, witnessB, witnessC, R = 10`) and `Papers.arxiv_2301_09314.erratum_remark2_threeHole_betti_counterexample` (showing $b_0 = 1$, $b_1 = 3$, $b_2 = 0 \ne 3$, $\mu_0 = 1$, $\mu_1 = 3$, $\mu_2 = 0$ on `threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2301_09314/ErrataCounterexamples.lean).

### 3. Exponent Typo on $d_3$ in the Stationary Charge Ratio (`Spider3Leg_Jan12.tex:285`)

- **Printed source (`Spider3Leg_Jan12.tex:285`, `arXiv:2301.09314v1`)**:
  > $$q_1 : q_2 : q_3 = d_1^3 \mathcal{A}_1 : d_2^3 \mathcal{A}_2 : d_3^2 \mathcal{A}_3$$
- **Discrepancy and repair**: Since $\nabla(1/d_i)(X) = -(X - A_i)/d_i^3$ and the barycentric area identity for $\triangle ABC$ satisfies $\mathcal{A}_1 (X - A) + \mathcal{A}_2 (X - B) + \mathcal{A}_3 (X - C) = 0$, the stationary condition $\nabla E(X, Q) = 0$ holds precisely when all three charges scale symmetrically with exponent `3`:
  $$q_1 : q_2 : q_3 = d_1^3 \mathcal{A}_1 : d_2^3 \mathcal{A}_2 : d_3^3 \mathcal{A}_3.$$
  This is proved as `Papers.arxiv_2301_09314.coulomb_stationary_charges_iff` in [`CoulombControl.lean`](Papers/arxiv_2301_09314/CoulombControl.lean).
- **Counterexample theorem**: `Papers.arxiv_2301_09314.erratum_stationaryCharge3_exponent_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2301_09314/ErrataCounterexamples.lean) shows that at the incenter/centroid $X$ of the unit regular triangle ($d_i = 1/\sqrt{3} \ne 1$), replacing $q_3^0 = d_3^3 \mathcal{A}_3$ by `printedStationaryCharge3` $= d_3^2 \mathcal{A}_3$ yields $\nabla E(X) \ne 0$ and $\mathrm{fderiv}\,\mathbb{R}\,E\,X \ne 0$, whereas $(q_1^0, q_2^0, q_3^0)$ has zero gradient.

### 4. Leading Term Typo in the Trapping Hessian Formula (`Spider3Leg_Jan12.tex:293`)

- **Printed source (`Spider3Leg_Jan12.tex:293`, `arXiv:2301.09314v1`)**:
  > $$h(X) = -2 \mathcal{A} + 9 \Bigl(\prod_{i=1}^3 \sin \alpha_i\Bigr)\Bigl(\sum_{i=1}^3 d_i^2 \mathcal{A}_i\Bigr).$$
- **Discrepancy and repair**: Evaluating twice the determinant of the Hessian of $E(X, Q^0(X))$ at a stationary interior point $X \in \mathrm{int}(\triangle ABC)$ gives $-4\mathcal{A}^2$ (quadratic in the total triangle area $\mathcal{A}$, hence degree `4` in side length matching the second term) rather than $-2\mathcal{A}$:
  $$2 \det D^2 E(X, Q^0(X)) = -4 \mathcal{A}^2 + 9 \Bigl(\prod_{i=1}^3 \sin \alpha_i\Bigr)\Bigl(\sum_{i=1}^3 d_i^2 \mathcal{A}_i\Bigr).$$
  This exact identity and its equivalence with positive definiteness of $D^2 E(X, Q^0(X))$ and Morse index `0` are proved as `Papers.arxiv_2301_09314.two_mul_det_hessianOperator_stationary` and `Papers.arxiv_2301_09314.trappingHessian_pos_iff_posDef` in [`CoulombControl.lean`](Papers/arxiv_2301_09314/CoulombControl.lean).
- **Counterexample theorem**: `Papers.arxiv_2301_09314.erratum_trappingHessian_counterexample` in [`ErrataCounterexamples.lean`](Papers/arxiv_2301_09314/ErrataCounterexamples.lean) proves that at the incenter/centroid $X$ of the unit regular triangle ($s = 1$), the printed formula gives `printedTrappingHessian` $= \frac{27}{32} - \frac{\sqrt{3}}{2} < 0$, whereas `trappingHessian` equals $\frac{3}{32} > 0$, $X \in T(\triangle)$, $D^2 E(X, Q^0(X))$ is positive definite with Morse index `0`, and $2 \det D^2 E(X, Q^0(X)) = \frac{3}{32} \ne \text{printedTrappingHessian}(A,B,C,X)$.

## Source & Attribution

- **Title**: *Hooke and Coulomn Energy of Tripod Spiders*
- **Author(s)**: Giorgi Khimshiashvili, Dirk Siersma
- **Copyright**: Copyright © 2023 Giorgi Khimshiashvili, Dirk Siersma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.09314 (`arXiv:2301.09314v1`); Proceedings of Ilia Vekua Institute ofApplied Mathematics, Vol 72   (2022) 39-46
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization proves every compiled result in Sections 2 and 3 of `Spider3Leg_Jan12.tex` (alongside the geometric configuration depicted in `vrijdag2a.png`), including a direct smooth-atlas construction and critical-point Morse classification for the 3-leg spider configuration space $\mathcal{C}$ without axiomatizing Mounod's theorem or external trapping-domain results. Four minor printed formula/index typos in the source TeX are documented in [Formalization Notes](#formalization-notes), accompanied by explicit counterexample theorems in `ErrataCounterexamples.lean` and the repaired sharp formulas used downstream. Section 4 (*Concluding remarks*) states open research directions rather than formal theorems.

## Module & Result Map

| Module | Source Section / Result | Main Lean Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2301_09314/Basic.lean) | Sec. 2.1 & 2.4 (unconstrained & weighted Hooke energy, robust Hooke control) | `Plane`, `closedDisc`, `openDisc`, `boundaryCircle`, `annulus`, `maxDiscWorkspace`, `threeHoleWorkspace`, `circleRayPoint`, `circleOppRayPoint`, `centroid`, `weightedBarycenter`, `hookeEnergy`, `weightedHookeEnergy`, `hookeEnergy_eq_three_norm_sq_add`, `hookeEnergy_morseIndex_centroid`, `mem_triangle_interior_iff_barycentric`, `weightedHookeControl_triangle_interior`. |
| [`HookeWorkspace.lean`](Papers/arxiv_2301_09314/HookeWorkspace.lean) | Sec. 2.2 Lemma 1, Prop. 1; Sec. 2.3 Prop. 2, Remark 1; Sec. 2.4 weighted workspaces | `hookeEnergy_circle_critical_iff`, `hookeEnergy_circleRayPoint_strict_min`, `hookeEnergy_circleOppRayPoint_strict_max`, `prop1_maxDiscWorkspace`, `contractibleSpace_weightedHookeEnergy_sublevel_maxDiscWorkspace`, `ThreeHoleHypothesis`, `prop2_threeHoleWorkspace`, `prop2_weighted_threeHoleWorkspace`, `negHookeGrad`, `hookeFlow`, `conflictRay_flow_characterization`, `boundaryCircle_visibility_properties`, `witness_threeHoleHypothesis`. |
| [`WorkspaceTopology.lean`](Papers/arxiv_2301_09314/WorkspaceTopology.lean) | Sec. 2.3 Remark 2 (homology & Morse perfection across Cases 2.1–2.3) | `bettiNumber_plane`, `remark2_plane`, `contractibleSpace_maxDiscWorkspace`, `bettiNumber_maxDiscWorkspace`, `remark2_maxDiscWorkspace`, `threeHoleWorkspaceHomotopyEquiv`, `bettiNumber_threeHoleWorkspace`, `remark2_threeHoleWorkspace`, `witness_remark2_threeHoleWorkspace`. |
| [`SpiderManifold.lean`](Papers/arxiv_2301_09314/SpiderManifold.lean) | Sec. 2.5 3-leg spider configuration space $\mathcal{C}$, workspace projection, fiber sizes `(8, 4, 2)` | `SpiderConfiguration`, `spiderProj`, `instT2SpaceSpiderConfiguration`, `instSecondCountableTopologySpiderConfiguration`, `instCompactSpaceSpiderConfiguration`, `rotateHomeomorph`, `range_spiderProj_eq_threeHoleWorkspace`, `LegFiber`, `spiderFiberEquiv`, `natCard_spiderFiber_{interior,boundary,corner}`, `IsGenericSpider`, `IsThreeHoleSpider`, `example_isThreeHoleSpider`. |
| [`SpiderChartCalculus.lean`](Papers/arxiv_2301_09314/SpiderChartCalculus.lean) | Sec. 2.5 planar frame & fold/corner derivative calculus | `det_plane_eq_planarCross`, `hasDerivAt_circleArcPoint`, `foldProj`, `fderiv_foldProj_zero`, `fderiv_fderiv_foldProj_zero`, `det_fderiv_foldProj`, `cornerProj`, `det_fderiv_cornerProj`, `fderiv_cornerProj_zero`, `fderiv_fderiv_cornerProj_zero`. |
| [`SpiderCharts.lean`](Papers/arxiv_2301_09314/SpiderCharts.lean) | Sec. 2.5 interior & 1-leg fold charts and $C_3$ rotations | `IsInteriorConfig`, `rotateChart`, `interiorChart`, `foldLeg1Chart`, `interiorChart_det_pos`, `foldLeg1Chart_det_pos`, `interiorChart_dense_interior`, `foldLeg1Chart_dense_interior`. |
| [`SpiderCornerCharts.lean`](Papers/arxiv_2301_09314/SpiderCornerCharts.lean) | Sec. 2.5 transverse 2-leg corner chart | `cornerAmb`, `cornerLeg12Chart`, `cornerLeg12Chart_contDiffOn_amb`, `cornerLeg12Chart_det_pos`, `cornerLeg12Chart_dense_interior`. |
| [`SpiderOrientation.lean`](Papers/arxiv_2301_09314/SpiderOrientation.lean) | Sec. 2.5 smooth oriented 2-manifold structure on $\mathcal{C}$ (direct proof of Mounod's theorem in 2D) | `spiderAtlas`, `instChartedSpaceSpiderConfiguration`, `instIsManifoldSpiderConfiguration`, `instHasGroupoidOrientationPreservingSpiderConfiguration`, `isOrientedAtlas_spider`, `spiderOrientation`, `spiderHomologicalOrientation`, `contMDiff_spiderProj`. |
| [`SpiderAtlas.lean`](Papers/arxiv_2301_09314/SpiderAtlas.lean) | Sec. 2.5 connectedness of $\mathcal{C}$ & maximal-atlas pullback identities | `nonempty_of_isThreeHoleSpider`, `instPathConnectedSpaceSpiderConfiguration`, `instConnectedSpaceSpiderConfiguration`, `interiorChart_mem_maximalAtlas`, `foldLeg1Chart_mem_maximalAtlas`, `cornerLeg12Chart_mem_maximalAtlas`, `spiderProj_comp_extend_symm_eqOn_interiorChart`. |
| [`SpiderMorseGeometry.lean`](Papers/arxiv_2301_09314/SpiderMorseGeometry.lean) | Sec. 2.5 Prop. 3 geometric workspace strata (`9` boundary points, `3` corners) & rational witness | `spiderHookeEnergy`, `IsProposition3Spider`, `cornerAB`, `cornerBC`, `cornerCA`, `cornerAB_centroid_barycentric`, `smoothBoundaryPoint`, `cornerPoint`, `example_isProposition3Spider`. |
| [`SpiderMorse.lean`](Papers/arxiv_2301_09314/SpiderMorse.lean) | Sec. 2.5 Prop. 3 interior minima & smooth-boundary saddles | `fderiv_fderiv_hookeEnergy`, `chart_morse_transfer`, `interior_morse`, `spiderHookeEnergy_centroid_morse`, `foldLeg1_morse`, `foldLeg2_morse`, `foldLeg3_morse`, `spiderHookeEnergy_smoothBoundary_morse`. |
| [`SpiderMorseTopology.lean`](Papers/arxiv_2301_09314/SpiderMorseTopology.lean) | Sec. 2.5 Prop. 3 corner maxima, critical counts `(8, 36, 6)`, Euler characteristic `-22`, Betti numbers `(1, 24, 1, 0, ...)`, genus `12` | `spiderHookeEnergy_corner_morse`, `isMorse_spiderHookeEnergy`, `criticalCount_spiderHookeEnergy_{zero,one,two,of_three_le}`, `totalCriticalCount_spiderHookeEnergy`, `finiteCWType_spiderConfiguration`, `eulerChar_spiderConfiguration`, `bettiNumber_spiderConfiguration_{zero,one,two,of_three_le}`, `surfaceGenus_spiderConfiguration`, `prop3_witness`. |
| [`CoulombControl.lean`](Papers/arxiv_2301_09314/CoulombControl.lean) | Sec. 3 Coulomb potential, stationary charges, trapping Hessian/domain, Prop. 4 & Cor. 1 | `coulombPotential`, `coulombGradient`, `stationaryCharge{1,2,3}`, `coulomb_stationary_charges_iff`, `mem_triangle_interior_of_coulombGradient_eq_zero`, `trappingHessian`, `trappingDomain`, `two_mul_det_hessianOperator_stationary`, `trappingHessian_pos_iff_posDef`, `trappingDomain_isOpen`, `robustCoulombControlDomain_eq`, `IsRegularTriangle.trappingHessian_centroid`, `regularTriangle_incenter_mem_trappingDomain`, `regularTriangle_robustCoulombControlDomain_nonempty`, `regularTriangle_spider_witness`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2301_09314/ErrataCounterexamples.lean) | Counterexamples for all four compiled discrepancies in `## Formalization Notes` | `erratum_hookeExpansion_counterexample`, `erratum_remark2_maxDisc_morseIndex_counterexample`, `erratum_remark2_threeHole_betti_counterexample`, `erratum_stationaryCharge3_exponent_counterexample`, `erratum_trappingHessian_counterexample`. |
