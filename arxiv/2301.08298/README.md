# On the Centred Hausdorff Measure of the Sierpinski Gasket (`arXiv:2301.08298v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marta Llorente, María Eugenia Mera, and Manuel Morán,
*"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298v1`).

## Scope

All core theoretical definitions, lemmas, theorems, and remarks of `arXiv:2301.08298v1`,
together with certified kernel-verified numerical bounds, are formalized under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Preliminaries & Sierpinski Gasket Geometry)**: Euclidean planar Sierpinski gasket
  $S \subset \mathbb{R}^2$ as the attractor of the three similarity contractions $f_0, f_1, f_2$ of
  ratio $1/2$, similarity dimension $s = \log 3 / \log 2$, open set condition via the open rhombus
  feasible set $\mathcal{R}$, symmetry reflections $\pi_0, \pi_1, \pi_2, \pi_4$, internal
  homotheties, and invariant self-similar probability measure $\mu^*$.
- **Section 2.1 ($C$-Computability of $C^s(S)$)**: Similarity scaling of restricted outer
  measures for arbitrary subsets $E \subseteq \mathbb{R}^n$ (Lemma 4), natural-measure scaling
  for $S$ and general OSC self-similar sets (Remark 5), density equivalence of balls
  (Definition 6), null $\mu^*$-measure of Euclidean circles, continuity of
  $(x, d) \mapsto \mu^*(B(x, d))$, and the compactness reduction theorem (Theorem 7, Eq. (9))
  showing that $C^s(S)$ is attained as the minimum of $(\theta_{\mu^*}^s(x, d))^{-1}$ on the
  compact domain $S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$.
- **Section 2.2 ($A$-Computability of $C^s(S)$)**: Discrete vertex sets $A_k$ (Eq. (17)),
  approximating probability measures $\mu_k$ (Eq. (18)), unique tip-vertex characterization,
  two-code formula (Eq. (19)), exact cylinder-union measure (Eq. (20)), cylinder and ball comparison
  bounds (Lemmas 8 and 9), explicit two-sided error bounds $C_k^{\inf} \le C^s(S) \le C_k^{\sup}$
  for every $k \ge 4$ (Theorem 10, Eq. (24)), and algorithmic convergence $C_k \to C^s(S)$ as
  $k \to \infty$ (Remark 11).
- **Section 3 (Spherical Hausdorff Measure, Restricted Ball Measures & Certified Bounds)**:
  Continuous and discrete barycentric spherical maximum densities $C_{\mathrm{sph}}(x_b)$ and
  $C_{\mathrm{sph}}^k(x_b)$ (Eqs. (32)–(33)), symmetry reduction to $x = (x_1, x_2) \in A_k \cap S_2$
  with $x_1 \le 1/2$, two-sided discrete bounds
  $\underline{C}_{\mathrm{sph}}^k(x_b) \le C_{\mathrm{sph}}(x_b) \le \overline{C}_{\mathrm{sph}}^k(x_b)$
  for $k \ge 3$ (Lemma 14), upper bound $\mathcal{H}_{\mathrm{sph}}^s(S) \le (C_{\mathrm{sph}}(x_b))^{-1}$
  (Eq. (34)), exact scaling and discrete bounds for $C^s\lfloor_S(B(x, d))$ (Remark 15, Eqs.
  (35)–(36)), and certified kernel-verified numerical bounds:
  - Continuous and Eq. (34) bounds: $1.160235 \le C_{\mathrm{sph}}(x_b) \le 1.161408$,
    $0.8610 \le (C_{\mathrm{sph}}(x_b))^{-1} \le 0.8619$, and
    $\mathcal{H}_{\mathrm{sph}}^s(S) \le 0.8619$ (Eq. (34) and Abstract).
  - Exact $k = 14$ barycentric spherical values at $D_{14} = \sqrt{58343673} / 24576 \in
    [0.310803, 0.310804]$: exact attainment $C_{\mathrm{sph}}^{14}(x_b) =
    \theta_{\mu_{14}}^s(x_b, D_{14})$, $1.160630 \le C_{\mathrm{sph}}^{14}(x_b) \le 1.16063002$,
    $1.160235 \le \underline{C}_{\mathrm{sph}}^{14}(x_b) \le 1.160236$, and
    $1.161407 \le \overline{C}_{\mathrm{sph}}^{14}(x_b) \le 1.161408$.
  - Table 1 ($k = 5, 6, 7, 8$ exhaustive, $k = 9 \dots 14$ candidate evaluations & unconditional
    upper bounds, plus unconditional $C^s(S)$ enclosure):
    - $k = 5$: $C_5 = 27/32 = 0.843750$, $0.409736 \le C_5^{\inf} \le 0.409737$,
      $C_5^{\sup} = 27/10 = 2.700000$ (at $x_5 = f_{012}(z_0), d_5 = 1/8$).
    - $k = 6$: $C_6 = (27/4)(\sqrt{21}/16)^s \in [0.9303636, 0.9303637]$,
      $0.622414 \le C_6^{\inf} \le 0.622415$,
      $C_6^{\sup} = (729/80)(\sqrt{21}/16)^s \in [1.255990, 1.255991]$
      (at $x^* = f_{010}(z_2), d_6 = \sqrt{21}/32 \in [0.143205, 0.143206]$).
    - $k = 7$: $C_7 = (2187/308)(\sqrt{21}/16)^s \in [0.978694, 0.978695]$,
      $0.790389 \le C_7^{\inf} \le 0.790390$,
      $C_7^{\sup} = (729/88)(\sqrt{21}/16)^s \in [1.141809, 1.141810]$
      (at $x^* = f_{010}(z_2), d_7 = \sqrt{21}/32 \in [0.143205, 0.143206]$).
    - $k = 8$: $C_8 = (6561/920)(\sqrt{343}/64)^s \in [0.999143, 0.999144]$,
      $0.894667 \le C_8^{\inf} \le 0.894668$,
      $C_8^{\sup} = (6561/860)(\sqrt{343}/64)^s \in [1.068850, 1.068851]$
      (at $x^* = f_{010}(z_2), d_8 = \sqrt{343}/128 \in [0.144689, 0.144690]$).
    - $k = 9 \dots 14$ at $x^* = f_{010}(z_2)$ (`table1Point6`): candidate membership
      $(x^*, d_k) \in \mathrm{discreteCenteredCandidates}\,k$, exact $\mu_k$ ball measures,
      exact inverse densities $\theta_{\mu_k}^s(x^*, d_k)^{-1}$ (bounding $C_k$ from above),
      unconditional upper bounds $C^s(S) \le C_k^{\sup}$, and $K_k$-scaled values matching
      Table 1:
      - $k = 9$ ($d_9 = \sqrt{1372}/256$): $\theta_{\mu_9}^s(x^*, d_9)^{-1} \in [1.000593, 1.000594]$,
        $C^s(S) \le C_9^{\sup} \in [1.035148, 1.035149]$, scaled $\in [0.945925, 0.945926]$.
      - $k = 10$ ($d_{10} = \sqrt{5692}/512$):
        $\theta_{\mu_{10}}^s(x^*, d_{10})^{-1} \in [1.003734, 1.003735]$,
        $C^s(S) \le C_{10}^{\sup} \in [1.016676, 1.016677]$, scaled $\in [0.975686, 0.975687]$.
      - $k = 11$ ($d_{11} = \sqrt{22228}/1024$):
        $\theta_{\mu_{11}}^s(x^*, d_{11})^{-1} \in [1.004556, 1.004557]$,
        $C^s(S) \le C_{11}^{\sup} \in [1.011855, 1.011856]$, scaled $\in [0.990358, 0.990359]$.
      - $k = 12$ ($d_{12} = \sqrt{89203}/2048$):
        $\theta_{\mu_{12}}^s(x^*, d_{12})^{-1} \in [1.004691, 1.004692]$,
        $C^s(S) \le C_{12}^{\sup} \in [1.007753, 1.007754]$, scaled $\in [0.997550, 0.997551]$.
      - $k = 13$ ($d_{13} = \sqrt{357411}/4096$):
        $\theta_{\mu_{13}}^s(x^*, d_{13})^{-1} \in [1.004867, 1.004868]$,
        $C^s(S) \le C_{13}^{\sup} \in [1.006331, 1.006332]$, scaled $\in [1.001285, 1.001286]$.
      - $k = 14$ ($d_{14} = \sqrt{1429644}/8192$):
        $\theta_{\mu_{14}}^s(x^*, d_{14})^{-1} \in [1.004902, 1.004903]$,
        $C^s(S) \le C_{14}^{\sup} \in [1.005610, 1.005611]$, scaled $\in [1.003109, 1.003110]$.
    - Unconditional enclosure: $0.98 \le C^s(S) \le 1.005611$.
  - Example 16 at both exact $D_{14}$ and rounded $0.3108$:
    $\mu_{14}(B(x_b, D_{14})) = 2612892 / 3^{14} \in [0.546290, 0.546291]$,
    $\mu_{14}(B(x_b, D_{14} - 2^{-14})) = 2612004 / 3^{14} \in [0.546105, 0.546106]$,
    $\mu_{14}(B(x_b, D_{14} + 2^{-14})) = 2613636 / 3^{14} \in [0.546446, 0.546447]$,
    $\mu^*(B(x_b, r)) \in [0.546184, 0.546436]$, exact candidate product
    $\theta_{\mu_{14}}^s(x^*, d_{14})^{-1} \mu_{14}(B(x_b, D_{14})) \in [0.548969, 0.548970]$,
    and $0.535260 \le C^s\lfloor_S(B(x_b, r)) \le 0.549513$ for $r \in \{D_{14}, 0.3108\}$ (plus the
    derived conditional lower bound $1.003109 \le C^s(S) \implies 0.547803 \le C^s\lfloor_S(B(x_b, r))$
    and conditional product $C_{14}\mu_{14}(B(x_b, D_{14})) \in [0.548969, 0.548970]$).

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Sec. 1.1–1.2 (Gasket IFS, OSC, symmetries, homotheties, barycenter) | [`Geometry.lean`](Papers/arxiv_2301_08298/Geometry.lean) | `sierpinskiSim`, `sierpinskiDim`, `sierpinskiGasket`, `sierpinskiCylinder`, `sierpinskiRhombus`, `satisfiesOSC_sierpinskiSim`, `sierpinskiReflect`, `sierpinskiReflectH4`, `sierpinskiHomothety`, `sierpinskiBarycenter` |
| Sec. 1.2, Lemma 4, Remark 5, Definition 6 (Invariant measure $\mu^*$, scaling, density equivalence) | [`InvariantMeasure.lean`](Papers/arxiv_2301_08298/InvariantMeasure.lean) | `sierpinskiMeasure`, `sierpinskiMeasure_sierpinskiCylinder`, `restrict_centeredHausdorffMeasure_sierpinskiGasket`, `similarity_scaling_restricted_measure_part1`, `similarity_scaling_restricted_measure_part2`, `sierpinskiMeasure_image_of_inter_eq`, `ifsNaturalMeasure_image_of_inter_eq`, `ifsNaturalMeasure_closedBall_inter_image`, `AreDensityEquivalent` |
| Sec. 2.1, Theorem 7 (Eq. (9)) | [`Reduction.lean`](Papers/arxiv_2301_08298/Reduction.lean) | `sierpinskiMeasure_sphere_eq_zero`, `continuous_sierpinskiMeasure_closedBall`, `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_Icc`, `exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket` |
| Sec. 2.2 (Eqs. (17)–(20): discrete sets $A_k$, measures $\mu_k$, cylinder unions) | [`DiscreteApprox.lean`](Papers/arxiv_2301_08298/DiscreteApprox.lean) | `sierpinskiApproxFinset`, `sierpinskiApproxSet`, `cylinderTip`, `sierpinskiCylinder_inter_sierpinskiApproxSet_eq_singleton`, `sierpinskiApproxMeasure`, `sierpinskiApproxMeasure_eq_two_code`, `sierpinskiMeasure_iUnion_cylinders_eq` |
| Sec. 2.2, Lemmas 8–9, Theorem 10, Remark 11 | [`DiscreteBounds.lean`](Papers/arxiv_2301_08298/DiscreteBounds.lean) | `sierpinskiMeasure_iUnion_cylinders_le`, `sierpinskiApproxMeasure_le_iUnion_cylinders`, `sierpinskiMeasure_closedBall_ge_approx`, `exists_approxRadius_sierpinskiMeasure_closedBall_le`, `discreteCenteredApprox`, `discreteCenteredLowerBound`, `discreteCenteredUpperBound`, `discreteCentered_bounds`, `tendsto_discreteCenteredApprox` |
| Sec. 3, Lemma 14, Eq. (34), Remark 15 (Eqs. (35)–(36)) | [`BarycentricSpherical.lean`](Papers/arxiv_2301_08298/BarycentricSpherical.lean) | `barycentricSphericalMaxDensity`, `discreteBarycentricSphericalMaxDensity`, `discreteBarycentricSphericalMaxDensity_eq_symm`, `barycentricSphericalDensity_bounds`, `sphericalHausdorffMeasure_sierpinskiGasket_le_inv_barycentric`, `centeredHausdorffMeasure_restrict_closedBall_eq`, `centeredHausdorffMeasure_restrict_closedBall_bounds` |
| Abstract, Sec. 3, Eq. (34), Table 1 ($k=14$ upper), Example 16 ($r = 0.3108$) | [`NumericalBounds.lean`](Papers/arxiv_2301_08298/NumericalBounds.lean) | `triPt`, `dist_sq_triPt`, `sierpinskiMeasure_closedBall_barycenter_eq_six_mul`, `sierpinskiDim_rational_bounds`, `sierpinskiMeasure_closedBall_barycenter_03108_bounds`, `barycentricSphericalMaxDensity_ge`, `barycentricSphericalMaxDensity_le`, `inv_barycentricSphericalMaxDensity_ge`, `inv_barycentricSphericalMaxDensity_le`, `sphericalHausdorffMeasure_sierpinskiGasket_le_08619`, `centeredHausdorffMeasure_sierpinskiGasket_le_1005611`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_le`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge_of_lower` |
| Sec. 2.2 & Sec. 3 ($\mu_k$ tip counting and six-fold symmetry) | [`DiscreteCounter.lean`](Papers/arxiv_2301_08298/DiscreteCounter.lean) | `approxTipCountSq`, `approxTipCountSq_eq_wordTipSum`, `sierpinskiApproxMeasure_closedBall_barycenter_eq_six_mul`, `wordTipSum_le_cylUpper`, `rpow_le_rat_of_nat`, `sierpinskiDim_lt_485_306`, `sierpinskiDim_lt_1539_971` |
| Sec. 3 ($k=14$ barycentric values) & Example 16 ($D_{14}$) | [`DiscreteNumericalBounds.lean`](Papers/arxiv_2301_08298/DiscreteNumericalBounds.lean) | `barySphericalPoint14`, `barySphericalRadius14`, `sierpinskiApproxMeasure_14_closedBall_D14`, `sierpinskiApproxMeasure_14_closedBall_D14_sub`, `sierpinskiApproxMeasure_14_closedBall_D14_add`, `discreteBarycentricSphericalMaxDensity_14_eq`, `discreteBarycentricSphericalMaxDensity_14_ge`, `discreteBarycentricSphericalMaxDensity_14_le_tight`, `barycentricSphericalDensity_bounds_14`, `discreteBarycentricSphericalLowerBound_14_bounds`, `discreteBarycentricSphericalUpperBound_14_bounds`, `sierpinskiMeasure_closedBall_barycenter_D14_bounds`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_le`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge_of_lower` |
| Table 1 ($k=5$) & unconditional lower bounds ($0.90 \le C^s(S)$) | [`Table1AndLowerBounds.lean`](Papers/arxiv_2301_08298/Table1AndLowerBounds.lean) | `table1Point5`, `discreteCenteredApprox_5_eq`, `discreteCenteredLowerBound_5_bounds`, `discreteCenteredUpperBound_5_eq`, `table1_k5_theorem10`, `centeredHausdorffMeasure_sierpinskiGasket_ge_090`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge` |
| Table 1 ($k=6$) & discrete grid certificate infrastructure | [`Table1Extended.lean`](Papers/arxiv_2301_08298/Table1Extended.lean) | `isWordCoord`, `isApproxGrid`, `QCert`, `checkQCert_sound`, `table1Point6`, `table1Radius6`, `discreteCenteredApprox_6_eq`, `discreteCenteredApprox_6_bounds`, `discreteCenteredUpperBound_6_eq`, `discreteCenteredUpperBound_6_bounds`, `discreteCenteredLowerBound_6_bounds`, `table1_k6_theorem10` |
| Table 1 ($k=7$) exact outputs | [`Table1K7.lean`](Papers/arxiv_2301_08298/Table1K7.lean) | `table1Point7`, `table1Radius7`, `discreteCenteredApprox_7_eq`, `discreteCenteredApprox_7_bounds`, `discreteCenteredUpperBound_7_eq`, `discreteCenteredUpperBound_7_bounds`, `discreteCenteredLowerBound_7_bounds`, `table1_k7_theorem10` |
| Table 1 ($k=8 \dots 14$) candidates, upper bounds, and Ex. 16 product | [`Table1K8To14.lean`](Papers/arxiv_2301_08298/Table1K8To14.lean) | `table1Radius8`..`table1Radius14`, `table1_k8_invDensity_bounds`..`table1_k14_invDensity_bounds`, `discreteCenteredApprox_8_le`..`discreteCenteredApprox_14_le`, `discreteCenteredUpperBound_8_bounds`..`discreteCenteredUpperBound_14_bounds`, `centeredHausdorffMeasure_sierpinskiGasket_le_table1_k8`..`centeredHausdorffMeasure_sierpinskiGasket_le_table1_k14`, `table1_k8_scaled_invDensity_bounds`..`table1_k14_scaled_invDensity_bounds`, `example16_k14_candidate_product_bounds`, `example16_k14_product_bounds_of_min`, `example16_rounded_six_digit_product_bounds` |
| Table 1 ($k=8$) certified grid partitions & exact global optimality | [`Table1K8Part1.lean`](Papers/arxiv_2301_08298/Table1K8Part1.lean)–[`Table1K8Part3.lean`](Papers/arxiv_2301_08298/Table1K8Part3.lean), [`Table1K8.lean`](Papers/arxiv_2301_08298/Table1K8.lean) | `k8Part1_checkQCert`..`k8Part3_checkQCert`, `discreteCenteredApprox_8_eq`, `discreteCenteredApprox_8_bounds`, `discreteCenteredLowerBound_8_bounds`, `table1_k8_theorem10` |
| Barycentric branch-and-bound lower-bound infrastructure | [`LowerBoundInfra.lean`](Papers/arxiv_2301_08298/LowerBoundInfra.lean) | `disjointTestBary`, `cylUpperBary`, `sierpinskiMeasure_le_cylUpperBary`, `CsCertBary`, `CsBoundBary`, `csBary_leaf`, `csBary_rad`, `csBary_spc` |
| Tightened unconditional lower bounds ($0.98 \le C^s(S)$ and Ex. 16) | [`LowerBound098Part1.lean`](Papers/arxiv_2301_08298/LowerBound098Part1.lean)–[`LowerBound098Part5.lean`](Papers/arxiv_2301_08298/LowerBound098Part5.lean), [`LowerBound098.lean`](Papers/arxiv_2301_08298/LowerBound098.lean) | `centeredHausdorffMeasure_sierpinskiGasket_ge_098`, `centeredHausdorffMeasure_sierpinskiGasket_ge_ofReal_098`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_D14_ge_098`, `centeredHausdorffMeasure_restrict_closedBall_barycenter_03108_ge_098` |

## Formalization Notes

- **General $\mathbb{R}^n$ Lemma 4 and OSC Remark 5 (`InvariantMeasure.lean`)**:
  `similarity_scaling_restricted_measure_part1` and `similarity_scaling_restricted_measure_part2`
  formalize Lemma 4 in full $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) generality using
  `OuterMeasure.restrict E β`, which holds for arbitrary subsets $E \subseteq \mathbb{R}^n$
  without measurability assumptions (in contrast to `MeasureTheory.Measure.restrict`, which trims
  non-measurable sets to the Borel $\sigma$-algebra). Remark 5 is formalized both for $S$
  (`sierpinskiMeasure_image_of_inter_eq`, `sierpinskiMeasure_closedBall_inter_image`) and for
  general contracting-similarity IFS attractors satisfying the open set condition
  (`ifsNaturalMeasure_image_of_inter_eq`, `ifsNaturalMeasure_closedBall_inter_image`).
- **Module-system transparency for discrete definitions (`DiscreteApprox.lean`, `DiscreteBounds.lean`,
  `BarycentricSpherical.lean`)**:
  All public discrete approximation, candidate, density, and bound definitions are marked
  `@[expose]` and paired with definitional `*_def` lemmas so downstream strict `module` files can
  both `unfold` and `rw` them directly.
- **Certified numerical bounds vs. exhaustive $k = 9 \dots 14$ Table 1 searches (`NumericalBounds.lean`,
  `DiscreteNumericalBounds.lean`, `Table1AndLowerBounds.lean`, `Table1Extended.lean`, `Table1K7.lean`,
  `Table1K8.lean`, `Table1K8To14.lean`, `LowerBound098.lean`)**:
  All certified numerical results are proved in the Lean kernel under standard Lean axioms without
  `native_decide`:
  - Continuous and Eq. (34) bounds (`NumericalBounds.lean`): $1.160235 \le C_{\mathrm{sph}}(x_b) \le
    1.161408$, $0.8610 \le (C_{\mathrm{sph}}(x_b))^{-1} \le 0.8619$,
    $\mathcal{H}_{\mathrm{sph}}^s(S) \le 0.8619$, $C^s(S) \le 1.005611$, and
    $C^s\lfloor_S(B(x_b, 0.3108)) \le 0.549513$.
  - Exact $k = 14$ barycentric spherical values and Example 16 at $D_{14}$
    (`DiscreteNumericalBounds.lean`): $D_{14} = \sqrt{58343673} / 24576 \in [0.310803, 0.310804]$,
    exact attainment `discreteBarycentricSphericalMaxDensity_14_eq`,
    $1.160630 \le C_{\mathrm{sph}}^{14}(x_b) \le 1.16063002$,
    $1.160235 \le \underline{C}_{\mathrm{sph}}^{14}(x_b) \le 1.160236$,
    $1.161407 \le \overline{C}_{\mathrm{sph}}^{14}(x_b) \le 1.161408$, exact $\mu_{14}$ ball
    evaluations, $\mu^*(B(x_b, D_{14})) \in [0.546184, 0.546436]$, and
    $C^s\lfloor_S(B(x_b, D_{14})) \le 0.549513$.
  - Exact Table 1 ($k = 5, 6, 7, 8$) and unconditional lower bounds (`Table1AndLowerBounds.lean`,
    `Table1Extended.lean`, `Table1K7.lean`, `Table1K8.lean`, `LowerBound098.lean`):
    $C_5 = 27/32 = 0.843750$, $0.409736 \le C_5^{\inf} \le 0.409737$, $C_5^{\sup} = 27/10 = 2.700000$;
    $C_6 = (27/4)(\sqrt{21}/16)^s \in [0.9303636, 0.9303637]$, $0.622414 \le C_6^{\inf} \le 0.622415$,
    $C_6^{\sup} = (729/80)(\sqrt{21}/16)^s \in [1.255990, 1.255991]$;
    $C_7 = (2187/308)(\sqrt{21}/16)^s \in [0.978694, 0.978695]$, $0.790389 \le C_7^{\inf} \le 0.790390$,
    $C_7^{\sup} = (729/88)(\sqrt{21}/16)^s \in [1.141809, 1.141810]$;
    $C_8 = (6561/920)(\sqrt{343}/64)^s \in [0.999143, 0.999144]$,
    $0.894667 \le C_8^{\inf} \le 0.894668$,
    $C_8^{\sup} = (6561/860)(\sqrt{343}/64)^s \in [1.068850, 1.068851]$;
    Theorem 10 instantiated at $k = 5, 6, 7, 8$; unconditional $0.90 \le C^s(S)$
    (`Table1AndLowerBounds.lean`) and tightened unconditional $0.98 \le C^s(S)$
    (`LowerBound098.lean`); and unconditional $0.535260 \le C^s\lfloor_S(B(x_b, r))$ for
    $r \in \{D_{14}, 0.3108\}$ (improving on `0.491565`, alongside the conditional lower bound
    $1.003109 \le C^s(S) \implies 0.547803 \le C^s\lfloor_S(B(x_b, r))$).
  - Table 1 ($k = 9 \dots 14$) candidate evaluations and Example 16 product (`Table1K8To14.lean`):
    exact candidate membership $(x^*, d_k) \in \mathrm{discreteCenteredCandidates}\,k$, exact
    $\mu_k$ ball counts, exact closed-form inverse densities $\theta_{\mu_k}^s(x^*, d_k)^{-1}$
    (upper-bounding `discreteCenteredApprox k`), unconditional $C^s(S) \le C_k^{\sup}$ for every
    $k = 8 \dots 14$ (matching all Table 1 $C_k^{\sup}$ entries, including
    $C_{14}^{\sup} \in [1.005610, 1.005611]$), and the $K_k$-scaled values
    $K_k \theta_{\mu_k}^s(x^*, d_k)^{-1}$ matching all Table 1 $C_k^{\inf}$ entries (including
    $[1.003109, 1.003110]$ at $k = 14$).
    In Example 16, the exact unrounded product
    $\theta_{\mu_{14}}^s(x^*, d_{14})^{-1} \mu_{14}(B(x_b, D_{14}))$ lies in
    $[0.548969, 0.548970]$ (`example16_k14_candidate_product_bounds`,
    `example16_k14_product_bounds_of_min`); the paper's stated `0.548968` equals the product of
    the 6-digit rounded values $1.004903 \times 0.546290 = 0.54896845987$
    (`example16_rounded_six_digit_product_bounds`), whereas the unrounded factors
    $1.00490267\dots \times 0.546290808\dots = 0.548969095\dots$ round to $0.548969$.
  - Exhaustive global optimality proofs over all pairs in $(A_k \cap S_{01}) \times A_k$ for
    $k = 9 \dots 14$ (growing by $\approx 3\times$ per step from $1{,}095$ grid centers at $k = 9$
    up to $|A_{14} \cap S_{01}| \times |A_{14}| \approx 6.35 \times 10^{11}$ pairs to prove
    $C_k = \theta_{\mu_k}^s(x^*, d_k)^{-1}$ and unconditional $C_{14}^{\inf} \le C^s(S)$) and
    the continuous $0.18\%$-margin lower bound $1.003109 \le C^s(S)$ (measured via optimized
    barycentric branch-and-bound at $33{,}995$ spatial/radius subregions and
    $21{,}620{,}266$ `cylUpper` kernel node checks, $\approx 3.5$–$4$ CPU-hours without
    `native_decide`, which would also make $0.547803 \le C^s\lfloor_S(B(x_b, D_{14}))$
    unconditional) exceed practical Lean 4 kernel-reduction limits without `native_decide`; the
    exact discrete definitions and error-bound theorems for all $k$ are formalized in
    `DiscreteBounds.lean` and `BarycentricSpherical.lean`. Comparison packing-measure figures
    recalled from [LLMM2] and the paper's heuristic numerical conjectures
    ($C^s(S) \sim 1.0049$, $\mathcal{H}_{\mathrm{sph}}^s(S) \sim 0.8616$) are background remarks
    outside the theorem-proving scope.

## Source & Attribution

- **Title**: *On the Centred Hausdorff Measure of the Sierpinski Gasket*
- **Authors / Creators**: Marta Llorente, María Eugenia Mera, and Manuel Morán
- **Source**: [arXiv:2301.08298v1](https://arxiv.org/abs/2301.08298) (`arXiv:2301.08298v1`)
- **Copyright**: Copyright © 2023 Marta Llorente, María Eugenia Mera, and Manuel Morán, retained
  under the Creative Commons Attribution 4.0 International license.
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license, both the original
  work and this adapted formalization are provided "as-is", without warranties or conditions of
  any kind, either express or implied.
- **Modification / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2301_08298/`, together
  with `README.md`, are an AI-generated formalization adapted from the source preprint by
  translating and formalizing its mathematical definitions, statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: Neither the original authors nor any affiliated institution endorses
  this formalization or its adaptation.
