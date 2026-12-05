# On the Centred Hausdorff Measure of the Sierpinski Gasket (`arXiv:2301.08298`)

Lean 4 formalization of Marta Llorente, María Eugenia Mera, and Manuel Morán,
*"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`).

## Scope

All core theoretical definitions, lemmas, theorems, and remarks of `arXiv:2301.08298`
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Preliminaries & Sierpinski Gasket Geometry)**: Euclidean planar Sierpinski gasket
  $S \subset \mathbb{R}^2$ as the attractor of the three similarity contractions $f_0, f_1, f_2$ of
  ratio $1/2$, similarity dimension $s = \log 3 / \log 2$, open set condition via the open rhombus
  feasible set $\mathcal{R}$, symmetry reflections $\pi_0, \pi_1, \pi_2, \pi_4$, internal
  homotheties, and invariant self-similar probability measure $\mu^*$.
- **Section 2.1 ($C$-Computability of $C^s(S)$)**: Similarity scaling of restricted metric
  measures (Lemma 4 and Remark 5), density equivalence of balls (Definition 6), null $\mu^*$-measure
  of Euclidean circles, continuity of $(x, d) \mapsto \mu^*(B(x, d))$, and the compactness reduction
  theorem (Theorem 7, Eq. (9)) showing that $C^s(S)$ is attained as the minimum of
  $(\theta_{\mu^*}^s(x, d))^{-1}$ on the compact domain
  $S_{01} \times [\sqrt{3}/16, \sqrt{3}/8]$.
- **Section 2.2 ($A$-Computability of $C^s(S)$)**: Discrete vertex sets $A_k$ (Eq. (17)),
  approximating probability measures $\mu_k$ (Eq. (18)), unique tip-vertex characterization,
  two-code formula (Eq. (19)), exact cylinder-union measure (Eq. (20)), cylinder and ball comparison
  bounds (Lemmas 8 and 9), explicit two-sided error bounds $C_k^{\inf} \le C^s(S) \le C_k^{\sup}$
  for every $k \ge 4$ (Theorem 10, Eq. (24)), and algorithmic convergence $C_k \to C^s(S)$ as
  $k \to \infty$ (Remark 11).
- **Section 3 (Spherical Hausdorff Measure & Restricted Ball Measures)**: Continuous and discrete
  barycentric spherical maximum densities $C_{sph}(x_b)$ and $C_{sph}^k(x_b)$ (Eqs. (32)–(33)),
  symmetry reduction to $x = (x_1, x_2) \in A_k \cap S_2$ with $x_1 \le 1/2$, two-sided discrete
  bounds $\underline{C}_{sph}^k(x_b) \le C_{sph}(x_b) \le \overline{C}_{sph}^k(x_b)$ for $k \ge 3$
  (Lemma 14), upper bound $\mathcal{H}_{sph}^s(S) \le (C_{sph}(x_b))^{-1}$ (Eq. (34)), and exact
  scaling plus discrete bounds for $C^s\lfloor_S(B(x, d))$ (Remark 15, Eqs. (35)–(36)).

*(Note: Remark 13, which summarizes the packing-measure bounds from [LLMM2] for comparison, and the
empirical $k = 14$ floating-point numerical evaluations in Table 1, Section 3, and Example 16 are
not formalized. All exact definitions of $C_k, C_k^{\inf}, C_k^{\sup}, C_{sph}^k(x_b),
\underline{C}_{sph}^k(x_b), \overline{C}_{sph}^k(x_b)$ and all theoretical guarantees of the paper
are formalized in full.)*

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Root umbrella | [`Papers/arxiv_2301_08298.lean`](Papers/arxiv_2301_08298/) | Re-exports all paper modules |
| Sec. 1.1–1.2 (Gasket IFS, OSC, symmetries, homotheties, barycenter) | [`Geometry.lean`](Papers/arxiv_2301_08298/Geometry.lean) | `sierpinskiSim`, `sierpinskiDim`, `sierpinskiGasket`, `sierpinskiCylinder`, `sierpinskiRhombus`, `satisfiesOSC_sierpinskiSim`, `sierpinskiReflect`, `sierpinskiReflectH4`, `sierpinskiHomothety`, `sierpinskiBarycenter` |
| Sec. 1.2, Lemma 4, Remark 5, Definition 6 (Invariant measure $\mu^*$, scaling, density equivalence) | [`InvariantMeasure.lean`](Papers/arxiv_2301_08298/InvariantMeasure.lean) | `sierpinskiMeasure`, `sierpinskiMeasure_sierpinskiCylinder`, `restrict_centeredHausdorffMeasure_sierpinskiGasket`, `similarity_scaling_restricted_measure_part1`, `similarity_scaling_restricted_measure_part2`, `AreDensityEquivalent` |
| Sec. 2.1, Theorem 7 (Eq. (9)) | [`Reduction.lean`](Papers/arxiv_2301_08298/Reduction.lean) | `sierpinskiMeasure_sphere_eq_zero`, `continuous_sierpinskiMeasure_closedBall`, `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_Icc`, `exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket` |
| Sec. 2.2 (Eqs. (17)–(20): discrete sets $A_k$, measures $\mu_k$, cylinder unions) | [`DiscreteApprox.lean`](Papers/arxiv_2301_08298/DiscreteApprox.lean) | `sierpinskiApproxFinset`, `sierpinskiApproxSet`, `cylinderTip`, `sierpinskiCylinder_inter_sierpinskiApproxSet_eq_singleton`, `sierpinskiApproxMeasure`, `sierpinskiApproxMeasure_eq_two_code`, `sierpinskiMeasure_iUnion_cylinders_eq` |
| Sec. 2.2, Lemmas 8–9, Theorem 10, Remark 11 | [`DiscreteBounds.lean`](Papers/arxiv_2301_08298/DiscreteBounds.lean) | `sierpinskiMeasure_iUnion_cylinders_le`, `sierpinskiApproxMeasure_le_iUnion_cylinders`, `sierpinskiMeasure_closedBall_ge_approx`, `exists_approxRadius_sierpinskiMeasure_closedBall_le`, `discreteCenteredApprox`, `discreteCenteredLowerBound`, `discreteCenteredUpperBound`, `discreteCentered_bounds`, `tendsto_discreteCenteredApprox` |
| Sec. 3, Lemma 14, Eq. (34), Remark 15 (Eqs. (35)–(36)) | [`BarycentricSpherical.lean`](Papers/arxiv_2301_08298/BarycentricSpherical.lean) | `barycentricSphericalMaxDensity`, `discreteBarycentricSphericalMaxDensity`, `discreteBarycentricSphericalMaxDensity_eq_symm`, `barycentricSphericalDensity_bounds`, `sphericalHausdorffMeasure_sierpinskiGasket_le_inv_barycentric`, `centeredHausdorffMeasure_restrict_closedBall_eq`, `centeredHausdorffMeasure_restrict_closedBall_bounds` |

## Source & Attribution

- **Title**: *On the Centred Hausdorff Measure of the Sierpinski Gasket*
- **Authors / Creators**: Marta Llorente, María Eugenia Mera, and Manuel Morán
- **Source**: [arXiv:2301.08298](https://arxiv.org/abs/2301.08298) (`arXiv:2301.08298`)
- **Copyright**: Copyright © 2023 Marta Llorente, María Eugenia Mera, and Manuel Morán, retained
  under the Creative Commons Attribution 4.0 International license.
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license, both the original
  work and this adapted formalization are provided "as-is", without warranties or conditions of
  any kind, either express or implied.
- **Modification / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2301_08298/` and
  `Papers/arxiv_2301_08298.lean`, together with `README.md`, are an AI-generated
  formalization adapted from the source preprint by translating and formalizing its mathematical
  definitions, statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: Neither the original authors nor any affiliated institution endorses
  this formalization or its adaptation.
