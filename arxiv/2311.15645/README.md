# Hagge Configurations and a Projective Generalization of Inversion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author**: Zoltán Szilasi
* **Title**: *Hagge configurations and a projective generalization of inversion*
* **arXiv**: [`arXiv:2311.15645v1`](https://arxiv.org/abs/2311.15645) (submitted 27 Nov 2023)

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, geometric
observations, theorems, and proofs of `arXiv:2311.15645v1` inside `namespace Papers.arxiv_2311_15645`,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper gives a synthetic projective proof of a circle concurrency theorem due to Karl Hagge
(Theorem 1) by combining Euclidean circle inversion with Desargues's involution theorem and
Frégier's theorem on conic involutions, and then replaces Euclidean circle inversion by the Steiner
quadratic correspondence with respect to a pair of conics sharing a self-polar triangle to obtain a
general theorem on five conics in any Pappian projective plane satisfying Fano's axiom (Theorem 2).

## Formalization Notes

This section records two minor mathematical discrepancies identified during the Lean 4
formalization of Zoltán Szilasi, *"Hagge configurations and a projective generalization of
inversion"* (`arXiv:2311.15645v1`), together with the standard non-degeneracy conventions made
explicit in the formalized theorem statements. Neither discrepancy affects the validity of
Theorem 1 or Theorem 2.

---

### 1. Section 3, Observation (3), line 107 (`arXiv:2311.15645v1`): Number of Reference-Triangle Vertices Required for the Steiner Image of a Conic to Be a Line

* **Source Location**: `hagge_en.tex`, Section 3, Observation (3),
  line 107 (`arXiv:2311.15645v1`):
  > *From the involutiveness of $\mathcal{S}$ it follows that the image of a conic passing through a
  > vertex of $\Delta$ is a line.*
* **Mathematical Explanation**:
  In homogeneous coordinates where the shared self-polar triangle of $\Sigma_1$ and $\Sigma_2$ is
  $\Delta = (e_0, e_1, e_2)$, the Steiner correspondence takes the diagonal standard Cremona form
  $$\mathcal{S}(x : y : z) = (\alpha y z : \beta z x : \gamma x y)$$
  with $\alpha, \beta, \gamma \neq 0$. A conic $C$ given by
  $$a x^2 + b y^2 + c z^2 + 2 d y z + 2 e z x + 2 f x y = 0$$
  passes through $e_0 = (1 : 0 : 0)$ if and only if $a = 0$, through $e_1 = (0 : 1 : 0)$ if and
  only if $b = 0$, and through $e_2 = (0 : 0 : 1)$ if and only if $c = 0$.
  * When $C$ passes through **all three** vertices $e_0, e_1, e_2$ of $\Delta$ ($a = b = c = 0$),
    substituting $(x, y, z) = (\beta \gamma y' z', \alpha \gamma z' x', \alpha \beta x' y')$ and
    factoring out the exceptional divisor $x' y' z'$ leaves the linear equation
    $$\frac{d}{\alpha} x' + \frac{e}{\beta} y' + \frac{f}{\gamma} z' = 0,$$
    which is indeed a line (matching Observation (2), where the preimage of a general line is a
    conic passing through all three vertices of $\Delta$). Notice that in the proof of Theorem 2 on
    line 113, Observation (3) is applied exclusively to the four conics $\Sigma$, $BCDEF$, $ACDEF$,
    and $ABDEF$, every one of which passes through all three vertices $D, E, F$ of $\Delta$.
  * By contrast, if a nondegenerate conic $C$ passes through only **one** vertex $e_0$ of $\Delta$
    ($a = 0$ with $(b, c) \neq (0, 0)$), its image under $\mathcal{S}$ has degree $2 \cdot 2 - 1 = 3$
    (a nodal cubic) rather than $1$, so the images of points of $C$ outside the side lines of
    $\Delta$ are not collinear.
* **Compiling Lean 4 Counterexample**:
  `Papers.arxiv_2311_15645.not_collinear_steinerCorrespondence_conic_through_one_vertex_rat` in
  `Papers/arxiv_2311_15645/SteinerCorrespondence.lean` exhibits the nondegenerate diagonal conics
  $\Sigma_1 = \mathrm{diag}(1, 1, 1)$ and $\Sigma_2 = \mathrm{diag}(1, 2, -1)$ (sharing the
  self-polar triangle $\Delta = \{e_0, e_1, e_2\}$, with
  $\mathcal{S}(x, y, z) = (-3 y z, 2 z x, x y)$) and the nondegenerate symmetric conic
  $M : y^2 + z^2 - 2 y z - 2 z x = 0$ ($\det M = -1 \neq 0$) in $\mathbb{P}^2(\mathbb{Q})$,
  which passes through the vertex $e_0 = (1, 0, 0)$ of $\Delta$ and contains the three points
  $P_1 = (2, 3, 1)$, $P_2 = (1, 4, 2)$, and $P_3 = (8, 5, 1)$ off the side lines of $\Delta$, whose
  Steiner images have determinant $\det[\mathcal{S}(P_1), \mathcal{S}(P_2), \mathcal{S}(P_3)] = 792 \neq 0$.
* **Formalized statement**:
  `Papers.arxiv_2311_15645.dotProduct_steinerDiagImageLine_eq_zero_iff` and
  `Papers.arxiv_2311_15645.det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic` in
  `Papers/arxiv_2311_15645/SteinerCorrespondence.lean` prove that for any symmetric conic $M$
  passing through all three vertices $e_0, e_1, e_2$ of $\Delta$, a point $q$ lies on $M$ if and
  only if its Steiner image $\mathcal{S}(q)$ lies on the line
  $\ell_M = (\beta \gamma M_{12}, \alpha \gamma M_{02}, \alpha \beta M_{01})$, and hence any three
  points on a nondegenerate such conic $M$ have collinear Steiner images.

---

### 2. Section 3, Proof of Theorem 2, line 113 (`arXiv:2311.15645v1`): Transposition of $A'$ and $B'$ in the Collinear Image Triples

* **Source Location**: `hagge_en.tex`, Section 3, proof of
  Theorem 2, line 113 (`arXiv:2311.15645v1`):
  > *Then the sets $\{U',V',W'\}$, $\{U',A',C'\}$, $\{V',B',C'\}$, $\{W',A',B'\}$ are collinear.*
* **Mathematical Explanation**:
  By the statement of Theorem 2 (lines 65–67), $U$ lies on the conic $BCDEF$, $V$ lies on the conic
  $ACDEF$, and $W$ lies on the conic $ABDEF$. Under the Steiner correspondence with respect to
  $\Delta = DEF$, the image of $BCDEF$ passes through $U', B', C'$, the image of $ACDEF$ passes
  through $V', A', C'$, and the image of $ABDEF$ passes through $W', A', B'$. Consequently, the
  four collinear image triples are
  $$\{U', V', W'\}, \quad \{U', B', C'\}, \quad \{V', A', C'\}, \quad \{W', A', B'\}$$
  (matching the parallel proof of Theorem 1 in Section 2, line 90), rather than $\{U', A', C'\}$
  and $\{V', B', C'\}$. With $\{U', B', C'\}$ and $\{V', A', C'\}$, the points $U'$, $V'$, $W'$ are
  the intersections of the line $U'V'W'$ with the sides $B'C'$, $A'C'$, $A'B'$ opposite to the rays
  $DA'$, $DB'$, $DC'$ in the complete quadrangle $A'B'C'D$, which is the exact pairing required by
  Desargues's involution theorem in the next sentence of the proof.
* **Compiling Lean 4 Counterexample**:
  `Papers.arxiv_2311_15645.theorem2_hagge_conic_and_errata_line113_witness_rat` in
  `Papers/arxiv_2311_15645/Theorem2HaggeConic.lean` constructs an explicit rational configuration in
  $\mathbb{P}^2(\mathbb{Q})$ satisfying every hypothesis of Theorem 2 with nondegenerate diagonal
  conics $\Sigma_1 = \mathrm{diag}(1, 1, 1)$ and $\Sigma_2 = \mathrm{diag}(1, 2, -1)$ where
  $\{U', V', W'\}$, $\{U', B', C'\}$, $\{V', A', C'\}$, and $\{W', A', B'\}$ are collinear while
  $\{U', A', C'\}$ and $\{V', B', C'\}$ are not collinear
  ($\det[U', A', C'] = -90720 \neq 0$ and $\det[V', B', C'] = -491400 \neq 0$).
* **Formalized statement**:
  `Papers.arxiv_2311_15645.theorem2_hagge_conic_reference_frame` and
  `Papers.arxiv_2311_15645.theorem2_hagge_conic_pappian` in
  `Papers/arxiv_2311_15645/Theorem2HaggeConic.lean` prove Theorem 2 using the collinear triples
  $\{U', V', W'\}$, $\{U', B', C'\}$, $\{V', A', C'\}$, and $\{W', A', B'\}$.

---

### Explicit Non-Degeneracy Conventions in Theorems 1 and 2

In accordance with standard classical projective geometry conventions, the formalized statements of
Theorem 1 (`Papers/arxiv_2311_15645/Theorem1Inversion.lean`) and Theorem 2
(`Papers/arxiv_2311_15645/Theorem2HaggeConic.lean`) make explicit that $\Sigma$ is distinct from
the three auxiliary circles $BCD$, $ACD$, $ABD$ (respectively the three auxiliary conics $BCDEF$,
$ACDEF$, $ABDEF$), and in Theorem 2 that $U$, $V$, $W$ are the fourth intersection points outside
$\{D, E, F\}$ (where the paper's prose writes $\Sigma \setminus \{D\}$).

## Source & Attribution

* **Title**: *Hagge configurations and a projective generalization of inversion*
* **Author / Creator**: Zoltán Szilasi
* **Copyright**: Copyright © 2023 Zoltán Szilasi (retained under the license)
* **Source**: [`https://arxiv.org/abs/2311.15645`](https://arxiv.org/abs/2311.15645) (`arXiv:2311.15645v1`)
* **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([Full Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original work is provided "as-is" and "as-available" without
  representations or warranties of any kind, as set forth in Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2311_15645/`
  together with this `README.md` are an AI-generated
  formalization adapted from the source preprint `arXiv:2311.15645v1`, translating its mathematical
  definitions, intermediate observations, and theorem proofs into Lean 4.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert or imply that the original author endorses this adaptation or its use.

## Canonical Shared Carriers

The formalization states all geometric objects and theorems on shared canonical carriers from
`Mathlib` and `PaperLib`:

* **Euclidean Plane & Circles**: `EuclideanSpace ℝ (Fin 2)` and `EuclideanGeometry.Sphere`
  (`Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Geometry.Euclidean.Sphere.Basic`).
* **Euclidean Circle Inversion & Hyperplane Images**: `EuclideanGeometry.inversion` and
  `EuclideanGeometry.inversion_mem_perpBisector_inversion_iff`
  (`Mathlib.Geometry.Euclidean.Inversion.Basic`,
  `Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane`).
* **Projective Plane Conics, Veronese Parametrization & Incidence**:
  `EuclideanGeometry.IsOnConic`, `EuclideanGeometry.affineToProj`,
  `EuclideanGeometry.veronese`, `EuclideanGeometry.veroneseConicMatrix`,
  `EuclideanGeometry.exists_smul_veronese_of_isOnConic`, and
  `EuclideanGeometry.exists_congruence_veroneseConic`
  (`PaperLib.Geometry.Euclidean.ProjectiveConic`).
* **Projective Line Cross-Ratio**: `Projectivization.detFinTwo` and `Projectivization.crossRatio`
  (`PaperLib.LinearAlgebra.Projectivization.CrossRatio`).

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Facts (A) & (B) (lines 78–84) | `Papers/arxiv_2311_15645/ProjectiveInvolution.lean` | `AreParamInvolutionPairs`, `paramInvolutionMatrix_det_eq`, `areParamInvolutionPairs_iff_crossRatio_eq`, `ArePencilInvolutionPairs`, `arePencilInvolutionPairs_iff_areParamInvolutionPairs`, `arePencilInvolutionPairs_iff_of_mem_line`, `desargues_involution_universal_identity`, `desargues_involution_theorem`, `det_veronese_three`, `det_cross_veronese_chords`, `pencilInvolution_diff_veronese`, `concurrent_chords_of_conic_involution`, `fregier_conic_involution_iff`, `desargues_involution_witness_rat`, `fregier_conic_involution_witness_rat` |
| Section 1, Theorem 1 (lines 54–56) & Section 2 (lines 86–95) | `Papers/arxiv_2311_15645/Theorem1Inversion.lean` | `sphereConicMatrix`, `sphereConicMatrix_det`, `isOnConic_sphereConicMatrix_affineToProj_iff`, `perpBisectorCovector`, `dotProduct_perpBisectorCovector_affineToProj_eq_zero_iff`, `det_affineToProj_inversion`, `dotProduct_perpBisectorCovector_inversion_eq_zero_iff`, `det_affineToProj_inversion_eq_zero_of_mem_sphere`, `arePencilInvolutionPairs_of_inversion`, `theorem1_hagge_circle_projective`, `theorem1_hagge_circle_euclidean`, `theorem1_hagge_circle_witness` |
| Section 3, Observations (1)–(5) (lines 97–111) | `Papers/arxiv_2311_15645/SteinerCorrespondence.lean` | `polarLine`, `polePoint`, `IsSelfPolarTriangle`, `isSelfPolarTriangle_diagonal`, `frameMatrix`, `steinerCorrespondence`, `mulVec_steinerCorrespondence_conj`, `steinerCorrespondence_diagonal`, `steinerCorrespondence_diagonal_vertices`, `steinerCorrespondence_diagonal_involutive`, `steinerCorrespondence_diagonal_ne_zero_of_not_vertex`, `steinerDiagConicMatrix`, `isOnConic_steinerDiagConicMatrix_of_mem_line`, `steinerCorrespondence_diagonal_side_lines`, `steinerDiagImageLine`, `dotProduct_steinerDiagImageLine_eq_zero_iff`, `det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic`, `not_collinear_steinerCorrespondence_conic_through_one_vertex_rat`, `det_e0_steinerCorrespondence_diagonal`, `arePencilInvolutionPairs_steinerCorrespondence_diagonal_iff`, `dotProduct_oppositeSide_polePoint_eq_zero_of_mem_vertex`, `det_e0_steinerCorrespondence_diagonal_eq_zero_of_collinear` |
| Section 1, Theorem 2 (lines 65–74) & Section 3 (line 113) | `Papers/arxiv_2311_15645/Theorem2HaggeConic.lean` | `coord0_ne_zero_of_isOnConic_standard_vertices`, `coords_ne_zero_of_isOnConic_standard_vertices`, `crossProduct_e1_e2_ne_zero_of_collinear_e0`, `theorem2_hagge_conic_reference_frame`, `theorem2_hagge_conic_pappian`, `theorem2_hagge_conic_euclidean`, `circularPointPos`, `circularPointNeg`, `complexSphereConicMatrix`, `isOnConic_complexSphereConicMatrix_circularPoints`, `det_complexAffineToProj_circularPoints`, `theorem1_from_theorem2_via_circularPoints`, `theorem2_hagge_conic_and_errata_line113_witness_rat` |
