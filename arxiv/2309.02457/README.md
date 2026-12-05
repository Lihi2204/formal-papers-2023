# Formalization of `arXiv:2309.02457`

## Formalization Notes

All line references and numbering below follow the compiled LaTeX source `intersectant_sphere_packing0416.tex` of Xu Xu and Chao Zheng, *Rigidity of generalized Thurston's sphere packings on 3-dimensional manifolds with boundary* (`arXiv:2309.02457`, DOI `10.1142/s0219199724500354`). Every item below is a minor, repairable discrepancy; all main theorems (Theorems 1.3, 1.6, 2.10, 3.1, 3.3 and Corollary 1.8) hold on the genuine geometric admissible space.

### 1. Omitted ultraparallel edge-length condition `c_{ij} > 1` in Lemma 2.2 and Corollaries 2.11–2.12

- **Source locations**:
  - Lemma 2.2 (`intersectant_sphere_packing0416.tex:356–358`)
  - Corollary 2.11 (`intersectant_sphere_packing0416.tex:763–774`)
  - Corollary 2.12 (`intersectant_sphere_packing0416.tex:822–848`)
- **Note**:
  For positive radii $r_i, r_j > 0$ and weight $\Phi_{ij} \in [0, \frac{\pi}{2}]$, the edge length
  $$l_{ij} = \operatorname{arcosh}(\sinh r_i \sinh r_j + \cos \Phi_{ij} \cosh r_i \cosh r_j)$$
  is well-defined and strictly positive if and only if the ultraparallel condition
  $$c_{ij} = \sinh r_i \sinh r_j + \cos \Phi_{ij} \cosh r_i \cosh r_j > 1$$
  holds (equivalently, $\tanh r_i \tanh r_j + \cos \Phi_{ij} > \operatorname{sech} r_i \operatorname{sech} r_j$). Whenever $\Phi_{ij} > 0$, $\cos \Phi_{ij} < 1$, so for sufficiently small positive radii $r_i, r_j > 0$ one has $c_{ij} < 1$ even while the polynomial $Q_2(t_i, t_j, t_k, t_h) > 0$.
  - Lemma 2.2 states that a radius tuple $r \in \mathbb{R}^4_{>0}$ defines a non-degenerate hyper-ideal tetrahedron if and only if $Q_2 > 0$, omitting the prerequisite $c_{ij} > 1$ for all six edges.
  - Corollaries 2.11 and 2.12 assert that the admissible space $\Omega_{ijkh}(\Phi)$ equals all of $\mathbb{R}^4_{>0}$ whenever at least three of $A_i, A_j, A_k, A_h$ are non-positive (Corollary 2.11) or when $\cos\Phi \equiv C \in [\frac{1}{3}, 1]$ (Corollary 2.12). That identity holds for the algebraic positivity locus $\{r \in \mathbb{R}^4_{>0} \mid Q_2(\tanh r) > 0\}$, whereas for the geometric admissible space $\{r \in \mathbb{R}^4_{>0} \mid (\forall e, c_e > 1) \land Q_2(\tanh r) > 0\}$ one has $\Omega_{ijkh}(\Phi) = \mathbb{R}^4_{>0}$ only when $\Phi \equiv 0$.
  - In the paper's Section 2 algebraic analysis, Lemmas 2.6–2.7 (`not_two_nonpos_linearH`, `not_four_pos_linearH`) and Corollary 2.9 (`existsUnique_neg_linearH`) follow the paper's algebraic degeneracy condition $Q_2(\tanh r) \le 0$. On $[0, \arccos\frac{1}{3}]^6 \times \mathbb{R}^4_{>0}$, this algebraic degeneracy condition is vacuously unsatisfiable (since $Q_2 > 0$ holds unconditionally there, whereas geometric degeneracy can still occur via $c_e \le 1$), and those lemmas are used non-circularly to establish the algebraic locus characterization.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2309_02457.erratum_ultraparallel_counterexample` (`Section2Admissible.lean`): at constant weight $\Phi \equiv \arccos\frac{1}{3}$ (so $\cos\Phi \equiv \frac{1}{3}$) and constant radius $r \equiv \frac{1}{10}$, all six edge weights lie in $[0, \arccos\frac{1}{3}]$ and $Q_2(\tanh r) > 0$, yet $c_e < 1$ for every edge $e$, so $r \notin \Omega_{ijkh}(\Phi)$.
  - `Papers.arxiv_2309_02457.erratum_lemma_2_2_counterexample` (`Defs.lean`): at the same data $\Phi \equiv \arccos\frac{1}{3}$ and $r \equiv \frac{1}{10}$, $Q_2(\tanh r) > 0$ while no hyper-ideal tetrahedron realization exists (`tetraEdgeLengths Φ r ∉ HyperidealTetrahedron.lengthSpace`).
- **Repair & downstream validity**:
  - `Papers.arxiv_2309_02457.lemma_2_2_nondegenerate` and `lemma_2_2_realizable_iff` (`Defs.lean`) prove the exact equivalence including `∀ e, 1 < tetraEdgeCosh Φ r e`.
  - `Papers.arxiv_2309_02457.theorem_2_10_admissibleSpace_properties` (`Section2Admissible.lean`) proves that **both** `tetraAlgebraicSpace Φ` and the true geometric admissible space `tetraGeometricSpace Φ` are nonempty, open, contractible, homotopy-equivalent to $\mathbb{R}^4_{>0}$, path-connected, and simply connected for all $\Phi \in [0, \arccos\frac{1}{3}]^6$.
  - `Papers.arxiv_2309_02457.corollary_2_11_algebraicSpace_eq_posQuad`, `corollary_2_12_constant_weight_algebraicSpace`, and `remark_2_13_tangential_geometricSpace` (`Section2Admissible.lean`) establish the exact algebraic statements for Corollaries 2.11–2.12 and the geometric equality $\Omega_{ijkh}(0) = \mathbb{R}^4_{>0}$ for tangential sphere packings ($\Phi \equiv 0$, Remark 2.13).

### 2. Duplicate face-angle sum in Corollary 2.11

- **Source location**: Corollary 2.11 (`intersectant_sphere_packing0416.tex:769` and `772`).
- **Note**: The displayed list of four triangle-angle-sum inequalities repeats $\Phi_{ij} + \Phi_{ik} + \Phi_{jk} \ge \pi$ on both the first and fourth lines, omitting the fourth face $\Phi_{jk} + \Phi_{jh} + \Phi_{kh} \ge \pi$ (which is correctly used in the proof at line 811).
- **Formalization**: `Papers.arxiv_2309_02457.corollary_2_11_algebraicSpace_eq_posQuad_of_angle_sums` (`Section2Admissible.lean`) uses all four distinct faces via `faceAngleSum Φ ν ≥ Real.pi` for all `ν : Fin 4`.

### 3. Equivalence remark on `A_\nu \le 0`

- **Source location**: Prose immediately following the proof of Theorem 2.10 (`intersectant_sphere_packing0416.tex:759–760`).
- **Note**: The paper remarks that $\Omega_{ijkh}(\Phi) = \mathbb{R}^4_{>0}$ if and only if $A_\nu \le 0$ for all $\nu \in \{i, j, k, h\}$. Only the backward direction (for the algebraic locus) is valid; at $\Phi \equiv 0$, $A_\nu = 4 > 0$ for every $\nu$ while both the algebraic and geometric admissible spaces equal $\mathbb{R}^4_{>0}$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2309_02457.erratum_iff_remark_counterexample` (`Section2Admissible.lean`): at $\Phi \equiv 0$, `tetraAlgebraicSpace Φ = posQuad4` and `tetraGeometricSpace Φ = posQuad4`, yet `coeffA Φ ν = 4 > 0` for every `ν : Fin 4`.

### 4. Minor typographical slips in Section 3

- **Proof of Theorem 1.6 (`intersectant_sphere_packing0416.tex:1014–1015`)**: From $K_i(r_1) = K_i(r_2)$ for all $i \in V$, the derivative $f'(t) = \sum_i K_i((1 - t)r_1 + t r_2)(r_{2,i} - r_{1,i})$ satisfies $f'(0) = f'(1)$ (not necessarily $f'(0) = f'(1) = 0$). Strict concavity of $f$ on $[0, 1]$ (equivalently strict antitonicity of $f'$) directly contradicts $f'(0) = f'(1)$ when $r_1 \neq r_2$. Formalized cleanly in `Papers.arxiv_2309_02457.injOn_grad_of_isNegDefMatrix` (`Concavity.lean`).
- **Statement of Theorem 3.3 (`intersectant_sphere_packing0416.tex:1029`)**: The concluding sentence begins *"Suppose there exists a neighborhood $U \subseteq \Omega(\Phi)$ of $\overline{r}$..."* instead of *"Then for any $\overline{r} \in \Omega(\Phi)$, there exists a neighborhood $U \subseteq \Omega(\Phi)$ of $\overline{r}$..."*. Formalized with the intended conclusion in `Papers.arxiv_2309_02457.theorem_3_3_ricci_local_rigidity` (`Rigidity.lean`).

## Source & Attribution

- **Title**: *Rigidity of generalized Thurston's sphere packings on 3-dimensional manifolds with boundary*
- **Author(s)**: Xu Xu, Chao Zheng
- **Copyright**: Copyright © 2023 Xu Xu, Chao Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.02457 (`arXiv:2309.02457v1`, 2023); DOI: https://doi.org/10.1142/s0219199724500354 (*Communications in Contemporary Mathematics*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Xu Xu and Chao Zheng's paper *Rigidity of generalized Thurston's sphere packings on 3-dimensional manifolds with boundary* (`arXiv:2309.02457`, source file `intersectant_sphere_packing0416.tex`) in Lean 4 inside `namespace Papers.arxiv_2309_02457`, re-exported via `Papers/arxiv_2309_02457.lean`.

Every definition, lemma, proposition, theorem, corollary, and remark in the compiled LaTeX source is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems. All supporting hyperideal-tetrahedron foundations (Gram matrix and Luo–Yang realizability, eleven-simplex triangulation and volume additivity, Bao–Bonahon/Fujii dihedral-angle homeomorphism and contractibility, Luo's positive-definite dihedral Jacobian, and the generalized 3D hyperbolic Schläfli differential volume formula) are likewise proved from first principles under standard Lean axioms in `PaperLib/Geometry/Hyperbolic/HyperidealTetrahedron/`.

Minor repairable discrepancies in the source paper (most notably the omitted ultraparallel condition `c_{ij} > 1` in Lemma 2.2 and Corollaries 2.11–2.12, a duplicated face-angle sum in Corollary 2.11, and a casual `iff` remark on lines 759–760) are documented with formal counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes). All main theorems — Theorem 1.3, Theorem 1.6, Corollary 1.8, Theorem 2.10 (simply connectedness and contractibility of the admissible space on a tetrahedron), Theorem 3.1, and Theorem 3.3 — hold on the genuine geometric admissible space.

## Module Structure

### Supporting Hyperideal-Tetrahedron Modules (`PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.*`)

| Module | Contents |
|---|---|
| `GramMatrix` | Edge indexing on `Fin 4` / `Fin 6`, truncated hyperideal Gram matrix `gramMatrix`, `gramNegDet`, `lengthSpace`, Jacobi cofactor identities, vertex-triangle edge lengths, and dihedral angles `dihedralAngle` / `dihedralMap`. |
| `Realization` | Lorentzian hyperboloid realizations `IsAdmissibleRealization`, truncated polyhedron `kleinPolyhedron`, hyperbolic volume `volume`, Cholesky realization `choleskyNormals`, and the Luo–Yang TFAE characterization (`luo_yang_tfae`, Proposition 2.1). |
| `Triangulation` | Canonical eleven-simplex cone triangulation `triSimplex`, nondegeneracy, covering, Lebesgue-null overlaps, exact volume additivity `volume_eq_sum_triSimplex`, and Lorentzian dihedral-angle additivity identities. |
| `DihedralJacobian` | Angle space `angleSpace`, angle Gram matrix `angleGramMatrix`, inverse map `lengthOfAngles`, homeomorphism `angleLengthHomeomorph : angleSpace ≃ₜ lengthSpace`, contractibility `contractibleSpace_lengthSpace` (Remark 3.2), and symmetry plus strict positive definiteness of `dihedralJacobian` (`dihedralJacobian_posDef`, Theorem 3.1 / Luo 2005). |
| `Schlafli` | Generalized 3D hyperbolic Schläfli differential volume formula (`hasDerivAt_volume`, `hasFDerivAt_volume`) and exact co-volume differential (`hasFDerivAt_covolume`). |

### Paper Modules (`Papers.arxiv_2309_02457.*`)

| Module | Contents |
|---|---|
| `Combinatorics` | Ideally triangulated compact 3-manifolds with boundary (`IdealTriangulation3 V`), link Euler characteristic `linkEulerChar`, double-counting identities, tetrahedral vertex/edge indexing, and the concrete `Fin 5` triangulation `boundaryFourSimplex`. |
| `Section2Algebra` | Hyperbolic pentagon edge formula `spEdgeCosh`, hyperbolic tangent variables `tanhVec`, polynomials `polyQ1`, `polyQ2`, `polyQ3`, linear forms `linearH`, quadratic coefficients `coeffA`/`coeffB`/`coeffC`, discriminant `discrimDelta`, Equations (2.3) and (2.6), and `S₄`-equivariance. |
| `Section2Admissible` | Algebraic locus `tetraAlgebraicSpace` and geometric locus `tetraGeometricSpace`, Lemmas 2.3–2.7, Remarks 2.5, 2.8, and 2.13, Corollary 2.9, Theorem 2.10 (`theorem_2_10_admissibleSpace_properties`: openness, nonemptiness, contractibility, homotopy equivalence to `posQuad4`, path-connectedness, and simple connectedness), Corollaries 2.11–2.12, and Section 2 formalization notes counterexamples. |
| `PentagonHessian` | Edge length `spEdgeLength`, pentagon derivative `coshTheta`, smoothness, explicit first and second derivatives `spEdgeHessDiag`/`spEdgeHessOff`, negative (semi)definiteness of `spEdgeHessQuad`, and full rank of the `4 × 6` tetrahedral edge Jacobian `tetraEdgeJacobian`. |
| `Defs` | Definitions 1.1, 1.2, 1.4 (`IsSpherePackingMetric`, `admissibleSpace`, `ricciCurvature`, `scalarCurvature`), Remark 1.5 (`scalarCurvature_eq_euler_add_area_of_zero_weight`), Proposition 2.1 (`prop_2_1_luo_yang`), Lemma 2.2 (`lemma_2_2_nondegenerate`, `lemma_2_2_realizable_iff`, `erratum_lemma_2_2_counterexample`), and energy functionals `energyG` and `shiftedEnergyG`. |
| `Concavity` | Matrix negative definiteness `IsNegDefMatrix`, persistence on open balls, strict concavity and gradient injectivity on convex domains (`exists_open_convex_nhds_injOn_grad`), and the explicit positive-Ricci witness on `boundaryFourSimplex`. |
| `EnergyHessian` | First derivatives of edge lengths, dihedral angles, and Ricci curvature; exact gradients of `energyG` (`hasFDerivAt_energyG`, Eq. (3.2)) and `shiftedEnergyG` (`hasFDerivAt_shiftedEnergyG`); explicit Hessians `hessEnergyG` (Eq. (3.3)) and `hessShiftedEnergyG`; continuity, symmetry, and strict negative definiteness (`isNegDefMatrix_hessEnergyG`, `isNegDefMatrix_hessShiftedEnergyG_self`). |
| `Rigidity` | Main rigidity theorems: Theorem 1.3 (`theorem_1_3_infinitesimal_rigidity_differential`, `theorem_1_3_no_iso_ricci_deformation`), Theorem 1.6 (`theorem_1_6_local_rigidity`), Remark 1.7, Corollary 1.8 (`corollary_1_8_local_rigidity_nonneg_ricci`), Theorem 3.1, Remark 3.2, Theorem 3.3 (`theorem_3_3_ricci_local_rigidity`), and joint non-vacuity witnesses on `boundaryFourSimplex`. |

## Claim-by-Claim Mapping

Numbering follows the compiled LaTeX counters in `intersectant_sphere_packing0416.tex` (shared `[theorem]` counter per section, omitting `%`-commented blocks at lines 496–502 and 564–670).

| Paper Claim | Source Location | Formalized Declaration(s) in `Papers.arxiv_2309_02457` |
|---|---|---|
| Definition 1.1 | `intersectant_sphere_packing0416.tex:151` | `IsSpherePackingMetric`, `admissibleSpace` (`Defs.lean`) |
| Definition 1.2 | `intersectant_sphere_packing0416.tex:196` | `ricciCurvature` (`Defs.lean`) |
| Theorem 1.3 | `intersectant_sphere_packing0416.tex:207` | `theorem_1_3_infinitesimal_rigidity_differential`, `theorem_1_3_no_iso_ricci_deformation` (`Rigidity.lean`) |
| Definition 1.4 | `intersectant_sphere_packing0416.tex:216` | `scalarCurvature`, `vertexCoshTheta` (`Defs.lean`) |
| Remark 1.5 | `intersectant_sphere_packing0416.tex:226` | `scalarCurvature_eq_euler_add_area_of_zero_weight` (`Defs.lean`) |
| Theorem 1.6 | `intersectant_sphere_packing0416.tex:239` | `theorem_1_6_local_rigidity`, `local_rigidity_of_isHalfPiWeight` (`Rigidity.lean`) |
| Remark 1.7 | `intersectant_sphere_packing0416.tex:247` | `remark_1_7_zero_weight_local_rigidity`, `remark_1_7_no_iso_scalar_deformation` (`Rigidity.lean`) |
| Corollary 1.8 | `intersectant_sphere_packing0416.tex:256` | `corollary_1_8_local_rigidity_nonneg_ricci` (`Rigidity.lean`) |
| Proposition 2.1 | `intersectant_sphere_packing0416.tex:281` | `prop_2_1_luo_yang` (`Defs.lean`), `HyperidealTetrahedron.luo_yang_tfae` (`Realization.lean`) |
| Lemma 2.2 | `intersectant_sphere_packing0416.tex:356` | `lemma_2_2_nondegenerate`, `lemma_2_2_realizable_iff`, `erratum_lemma_2_2_counterexample` (`Defs.lean`; see [Formalization Notes](#formalization-notes)) |
| Lemma 2.3 | `intersectant_sphere_packing0416.tex:425` | `polyQ3_nonneg_of_coeffA_nonneg`, `polyQ3_pos_of_coeffA_pos` (`Section2Admissible.lean`) |
| Lemma 2.4 & Remark 2.5 | `intersectant_sphere_packing0416.tex:470, 492` | `discrimDelta_eq_four_mul_polyQ3`, `discrimDelta_pos_of_coeffA_pos` (`Section2Admissible.lean`) |
| Lemma 2.6 | `intersectant_sphere_packing0416.tex:504` | `not_two_nonpos_linearH` (`Section2Admissible.lean`) |
| Lemma 2.7 | `intersectant_sphere_packing0416.tex:675` | `not_four_pos_linearH` (`Section2Admissible.lean`) |
| Remark 2.8 | `intersectant_sphere_packing0416.tex:699` | `polyQ3_nonneg_of_arccos_one_third`, `disjoint_exceptionalWeightSet_arccos_one_third` (`Section2Admissible.lean`, `Section2Algebra.lean`) |
| Corollary 2.9 | `intersectant_sphere_packing0416.tex:709` | `existsUnique_neg_linearH` (`Section2Admissible.lean`) |
| Theorem 2.10 | `intersectant_sphere_packing0416.tex:716` | `theorem_2_10_admissibleSpace_properties` (`Section2Admissible.lean`) |
| Corollary 2.11 | `intersectant_sphere_packing0416.tex:763` | `corollary_2_11_algebraicSpace_eq_posQuad`, `corollary_2_11_algebraicSpace_eq_posQuad_of_angle_sums` (`Section2Admissible.lean`; see [Formalization Notes](#formalization-notes)) |
| Corollary 2.12 | `intersectant_sphere_packing0416.tex:822` | `corollary_2_12_constant_weight_algebraicSpace` (`Section2Admissible.lean`; see [Formalization Notes](#formalization-notes)) |
| Remark 2.13 | `intersectant_sphere_packing0416.tex:850` | `remark_2_13_tangential_geometricSpace` (`Section2Admissible.lean`) |
| Schläfli formula (Eq. (3.1)) | `intersectant_sphere_packing0416.tex:860` | `HyperidealTetrahedron.hasDerivAt_volume`, `hasFDerivAt_volume`, `hasFDerivAt_covolume` (`Schlafli.lean`) |
| Gradient (Eq. (3.2)) & Hessian (Eq. (3.3)) | `intersectant_sphere_packing0416.tex:870, 900` | `hasFDerivAt_energyG`, `hasFDerivAt_scalarCurvature`, `hessEnergyG`, `isNegDefMatrix_hessEnergyG` (`EnergyHessian.lean`) |
| Theorem 3.1 | `intersectant_sphere_packing0416.tex:932` | `theorem_3_1_dihedral_jacobian_posDef` (`Rigidity.lean`), `HyperidealTetrahedron.dihedralJacobian_posDef` (`DihedralJacobian.lean`) |
| Remark 3.2 | `intersectant_sphere_packing0416.tex:936` | `remark_3_2_lengthSpace_topology` (`Rigidity.lean`), `HyperidealTetrahedron.contractibleSpace_lengthSpace` (`DihedralJacobian.lean`) |
| Theorem 3.3 | `intersectant_sphere_packing0416.tex:1026` | `theorem_3_3_ricci_local_rigidity`, `ricci_local_rigidity_of_isHalfPiWeight` (`Rigidity.lean`) |
