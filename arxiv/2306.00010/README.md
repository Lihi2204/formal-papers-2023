# Trainable and Explainable Simplicial Map Neural Networks (`arXiv:2306.00010v1`)

Lean 4 formalization of Eduardo Paluzo-Hidalgo, Miguel A. Gutiérrez-Naranjo, and Rocio Gonzalez-Diaz, *"Trainable and Explainable Simplicial Map Neural Networks"*, `arXiv:2306.00010v1` (DOI: `10.1016/j.ins.2024.120474`).

## Formalization Notes

The notes below record mathematical discrepancies and minor typographical notes found in the compiled source `main.tex` (`arXiv:2306.00010v1`, *"Trainable and Explainable Simplicial Map Neural Networks"* by Eduardo Paluzo-Hidalgo, Miguel A. Gutiérrez-Naranjo, and Rocio Gonzalez-Diaz).

---

### 1. Missing Interior-Origin Hypothesis in Lemma 1 (`Continuity`, Section 3)

- **Source location**: `main.tex` (`arXiv:2306.00010v1`), Section 3, lines 311 and 460–471 (`Lemma 1`).
- **Description of discrepancy**:
  Line 311 assumes only $o \in |\operatorname{Del}(U)|$, which allows the origin $o$ to lie on the boundary $\partial |\operatorname{Del}(U)|$. When $o \in \partial |\operatorname{Del}(U)|$, exterior points $y_k \notin |\operatorname{Del}(U)|$ approaching $p \in |\operatorname{Del}(U)|$ along the exterior side of the boundary facet containing $o$ never lie in any positive radial dilation $r \cdot |\operatorname{Del}(U)|$ ($r > 0$), and the radial cone $\langle w^{y_k}, \mu \rangle$ over that boundary facet retains non-vanishing weight on $w^{y_k}$ as $y_k \to p$, causing discontinuity of both the Minkowski-gauge extension and the visible-facet cone extension at $p$.
- **Lean counterexample**:
  `Papers.arxiv_2306_00010.lemma1_boundary_origin_counterexample` in `Papers/arxiv_2306_00010/RepairCounterexamples.lean` constructs a centered 2D dataset $V_1$ (`centerOfMass V₁ = 0`, `‖v‖ < 2`) and Delaunay triangle $U_1 = \{(0, 0), (1, 0), (0, 1)\} \subseteq V_1$ (`0 ∈ K_U.space \ interior K_U.space`), and proves that along $y_k = (3/4, -1/(k+1)) \to p = (3/4, 0)$, both `extBaryCoord`/`smnnPhiU` and the visible-facet cone formula (`visibleBoundaryFacets`, `sphereProj`, `baryCoordFace`) are discontinuous at $p$.
- **Formalized statement**:
  `Papers.arxiv_2306_00010.continuousOn_extBaryCoord`, `Papers.arxiv_2306_00010.continuousOn_smnnExtFeatureVec`, `Papers.arxiv_2306_00010.continuousOn_smnnPhiU`, and `Papers/arxiv_2306_00010/ConeExtensionBridge.lean` assume `hzero : K.space ∈ nhds (0 : Euc n)` ($o \in \operatorname{int}(|\operatorname{Del}(U)|)$).

---

### 2. Missing Subcomplex Hypothesis in Lemma 2 (`Consistence`, Section 3)

- **Source location**: `main.tex` (`arXiv:2306.00010v1`), Sections 2.3 and 3, lines 223–230 and 474–490 (`Lemma 2`).
- **Description of discrepancy**:
  Section 2.3 defines $\varphi$ on $\operatorname{Del}(V \cup P)$ for an arbitrary surrounding convex polytope $P$, and Lemma 2 assumes $U = V$ without requiring $\operatorname{Del}(V)$ to be a subcomplex of $\operatorname{Del}(V \cup P)$. Even when $P$ strictly surrounds $V$ ($V \subset \operatorname{int}(\operatorname{conv} P)$), a vertex of $P$ can fall inside the circumsphere of a Delaunay simplex of $V$, retriangulating $V$ in $\operatorname{Del}(V \cup P)$ and assigning nonzero weight to the background polytope vertex $\ell^0$ inside $\operatorname{int}(|\operatorname{Del}(V)|)$, changing $\arg\max \varphi(x)$.
- **Lean counterexample**:
  `Papers.arxiv_2306_00010.lemma2_non_subcomplex_counterexample` in `Papers/arxiv_2306_00010/RepairLemma2Counterexample.lean` (re-exported by `RepairCounterexamples.lean`) instantiates centered $V = \{(-1, 2), (-1, -2), (2, 0)\}$ and $P = \{(-2, 0), (3, 12), (3, -12)\}$ ($V \subset \operatorname{int}(\operatorname{conv} P)$), constructs the full 7-triangle 2D Delaunay complex $K_{V \cup P}$, and shows that at $x = (-1/2, 0) \in \operatorname{int}(|K_V|)$, `argmaxSet` under `smnnPhiU K_V` equals $\{0\}$ whereas `simplicialMap K_VP` places maximum weight $5/8$ on $\ell^0$ (`{j | j.succ ∈ argmaxSet (φ_VP x)} = ∅`).
- **Formalized statement**:
  `Papers.arxiv_2306_00010.consistence_argmax_eq_of_le` in `Papers/arxiv_2306_00010/BoundaryConsistency.lean` proves Lemma 2 under the explicit subcomplex hypothesis `hsub : K_V ≤ K_VP` (while `consistence_argmax_eq` covers the shared-complex case). Because the $k$-class softmax classifier `smnnPhiU` outputs vectors indexed by `Fin k` whereas the $(k+1)$-class simplicial map `simplicialMap` outputs vectors indexed by `Fin (k + 1)` with the `unknown` class $\ell^0$ at index `0`, the formalization aligns the two argmax sets via the index shift `j ↦ j.succ` (`argmaxSet (smnnPhiU ...) = {j : Fin k | j.succ ∈ argmaxSet (simplicialMap ...)}`).

---

### 3. Missing Interior-Simplex Homogeneity Hypothesis in Lemma 3 ($\mathcal{L}$-optimum simplicial map, Section 3)

- **Source location**: `main.tex` (`arXiv:2306.00010v1`), Section 3, Lemma 3 (lines 504–524).
- **Description of discrepancy**:
  Lemma 3 states that if $U \subseteq V$ satisfies:
  1. $\varphi_U^{(0)}(u) = \varphi^{(0)}(u)$ for all $u \in U$, and
  2. whenever $v \in V$ satisfies $\varphi^{(0)}(v) \neq \varphi^{(0)}(u)$ and $\langle v, u \rangle \in \operatorname{Del}(V)$ then $v \in U$,

  then $\arg\max \varphi_U(x) = \arg\max \varphi(x)$ for all $x \in |\operatorname{Del}(U)|$.

  Condition (2) restricts only vertices $v \in V$ that share a $1$-simplex $\langle v, u \rangle \in \operatorname{Del}(V)$ with some $u \in U$. When $V \setminus U$ contains a vertex $v_{\mathrm{int}} \in |\operatorname{Del}(U)|$ separated from $U$ by a buffer layer of vertices in $V \setminus U$ carrying the same label as $U$, $v_{\mathrm{int}}$ shares no edge in $\operatorname{Del}(V)$ with $U$ yet can carry a different class label, altering $\arg\max \varphi(v_{\mathrm{int}})$ inside $|\operatorname{Del}(U)|$.
- **Lean counterexample**:
  `Papers.arxiv_2306_00010.lemma3_unguarded_counterexample` and `Papers.arxiv_2306_00010.lemma3_1d_isDelaunay` in `Papers/arxiv_2306_00010/Counterexamples.lean` instantiate $n = 1$, $k = 2$, $V = \{-2, -1, 0, 1, 2\} \subset \mathbb{R}^1$ with exact 1D Delaunay complex $K_V$ having $1$-simplices $[-2, -1], [-1, 0], [0, 1], [1, 2]$, support set $U = \{-2, 2\} \subset V$ with single $1$-simplex $[-2, 2]$, and labels $(0, 0, 1, 0, 0)$. Every vertex of $V$ adjacent in $K_V$ to $U$ has label $0$, yet at $x = 0 \in |K_U|$, $\arg\max \varphi_U(0) = \{0\} \neq \{1\} = \arg\max \varphi(0)$.
- **Formalized statement**:
  `Papers.arxiv_2306_00010.optimum_subcomplex_argmax_eq` in `Papers/arxiv_2306_00010/BoundaryConsistency.lean` replaces the paper's unguarded edge-adjacency condition (2) with the stronger subspace inclusion hypothesis `hsub_space : K_U.space ⊆ K_VP.space` and facewise homogeneity hypothesis `hlocal` (every face $\sigma \in K_U$ either belongs to $K_{V \cup P}$ or is monochromatic with every intersecting face of $K_{V \cup P}$ contained in $V$ and carrying the same class label), establishing $\arg\max \varphi_U(x) = \arg\max \varphi(x)$ (under the same `j.succ` index alignment between `Fin k` and `Fin (k + 1)`) for all $x \in |K_U|$.

---

### 4. Minor Typographical Notes in Section 3 (`arXiv:2306.00010v1`)

1. **Hyperplane offset sign (`main.tex`, lines 324 and 329)**:
   Line 324 writes the hyperplane linear form as $N \cdot y + c$, while line 329 writes $c = N \cdot u^{i_1}$ for $\mu = \langle u^{i_1}, \dots, u^{i_n} \rangle$. For $N \cdot y + c = 0$ to hold on $\mu$, the signed offset is $c = -N \cdot u^{i_1}$ (equivalently $N \cdot (y - u^{i_1})$), which is used in `Papers.arxiv_2306_00010.visibleBoundaryFacets`. `Papers.arxiv_2306_00010.hyperplane_offset_sign_counterexample` in `Papers/arxiv_2306_00010/RepairCounterexamples.lean` verifies on `K_ex` at $x = (0, 1/2)$ that the literal offset $c = N \cdot u^{i_1}$ yields $N \cdot u_0 + N \cdot u_1 = 0$ on every boundary facet (falsifying $(N \cdot u_0 + c)(N \cdot x + c) < 0$), whereas `visibleBoundaryFacets K_ex x` is nonempty.
2. **Coordinate slot order and simplex label typos in Example 1 (`main.tex`, lines 390–408)**:
   For $\tilde{v}^1 = (-1/4, -1/4)$, $\tilde{v}^2 = (-1/4, 1/4)$, $\tilde{v}^3 = (1/4, -1/4)$, $\tilde{v}^4 = (1/4, 1/4)$ and $\tilde{x}^1 = (0, -3/20)$, the convex combination is $\tilde{x}^1 = 0.3\,\tilde{v}^1 + 0.2\,\tilde{v}^2 + 0.5\,\tilde{v}^3$ (`example1_centerOfMass_and_values` and `example1_smnnPhiU_values` in `Papers/arxiv_2306_00010/WorkedExamples.lean`), so the $4$-tuple of weights on $(\tilde{v}^1, \tilde{v}^2, \tilde{v}^3, \tilde{v}^4)$ is $(0.3, 0.2, 0.5, 0)$ rather than $(0.3, 0.2, 0, 0.5)$, giving logits $\mathcal{M}_U \cdot \xi_U(\tilde{x}^1) = (0.5, 0.5)$ and $\varphi_U(\tilde{x}^1) = (0.5, 0.5)$. Similarly, line 391 repeats $\tilde{\sigma}^1$ for the second triangle $\tilde{\sigma}^2 = \langle \tilde{v}^2, \tilde{v}^3, \tilde{v}^4 \rangle$. For $\tilde{x}^2 = (0, 1/2)$ on lines 406–408, line 406 mistakenly prints $\{w^x, \tilde{v}^1, \tilde{v}^2\}$ in place of the top-edge boundary cone simplex: under the text ordering (line 384) this cone simplex is $\langle w^x, \tilde{v}^2, \tilde{v}^4 \rangle$ with $\xi_U(\tilde{x}^2) = (0, 1/3, 0, 1/3)$, whereas Figure 4 (`images/example_hand.png`) swaps the labels $\tilde{v}^3$ and $\tilde{v}^4$ so the cone simplex reads $\langle \tilde{v}^5, \tilde{v}^2, \tilde{v}^3 \rangle$ with $\xi_U(\tilde{x}^2) = (0, 1/3, 1/3, 0)$. Under both vertex orderings the linear logits are $\mathcal{M}_U \cdot \xi_U(\tilde{x}^2) = (1/3, 1/3)$, so the softmax classifier output is $\varphi_U(\tilde{x}^2) = \operatorname{softmax}(1/3, 1/3) = (0.5, 0.5)$.

## Source & Attribution

- **Title**: *Trainable and Explainable Simplicial Map Neural Networks*
- **Author(s)**: Eduardo Paluzo-Hidalgo, Miguel A. Gutiérrez-Naranjo, Rocio Gonzalez-Diaz
- **Copyright**: Copyright © 2023 Eduardo Paluzo-Hidalgo, Miguel A. Gutiérrez-Naranjo, Rocio Gonzalez-Diaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.00010 (`arXiv:2306.00010v1`); DOI: https://doi.org/10.1016/j.ins.2024.120474; arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all mathematical constructions and results in Sections 2–7 of `arXiv:2306.00010v1` (simplicial complexes, barycentric coordinates, Delaunay empty-circumsphere condition, simplicial maps, matrix-vector SMNN representation, radial hypersphere extension $\xi_U$ and $\varphi_U$ including equivalence between the visible-facet cone algorithm and the Minkowski-gauge formula, repaired Lemma 1 (`Continuity`), repaired Lemma 2 (`Consistence`), repaired Lemma 3 ($\mathcal{L}$-optimum simplicial map), Theorem 1 (categorical cross-entropy gradient), SGD parameter updates and descent guarantees, simplexwise vertex contribution decomposition, and $\varepsilon$-representative support sets).
- **Empirical illustrations & experiments**: Figure 5 in Section 4, the Iris dataset illustration in Figure 6 / Section 5, and Tables 1–3 and Figures 7–8 in Section 7 report empirical illustrations and benchmark measurements rather than formal theorem statements; the Section 7 mathematical definition of an $\varepsilon$-representative subset is formalized (`IsEpsRepresentative`).
- **Formalization notes**: All Section 3 mathematical discrepancies in `main.tex` (boundary-origin discontinuity in Lemma 1, literal hyperplane offset sign `c = N · u₁` at line 329, non-subcomplex surrounding polytopes in Lemma 2, and interior-vertex disagreement in Lemma 3) are formally disproved by Lean 4 counterexamples in `Counterexamples.lean` and `RepairCounterexamples.lean` and detailed under `## Formalization Notes`.

## Module & Source Correspondence

| Module | Source Section (`arXiv:2306.00010v1`) | Key Formalized Declarations |
| --- | --- | --- |
| `Papers/arxiv_2306_00010.lean` | Umbrella export | Re-exports all ten formalization modules |
| `Papers/arxiv_2306_00010/SimplicialMapNN.lean` | Section 2 | `IsPureComplex`, `baryCoordFace`, `baryCoordFace_pos_iff_mem_intrinsicInterior`, `baryCoordComplex`, `baryCoordComplex_unique_on_face`, `IsDelaunaySimplex`, `isDelaunaySimplex_pair_iff_isDelaunayEdge`, `simplicialMap`, `continuousOn_simplicialMap`, `oneHotVec`, `classificationTargetComplex`, `classificationTargetComplex_space_eq_probSimplex`, `classificationVertexMap`, `classificationVertexMap_isSimplicialMap`, `classificationSimplicialMap`, `smnnWeightMatrix`, `smnnFeatureVec`, `smnnEval_eq_simplicialMap` |
| `Papers/arxiv_2306_00010/TrainingAndExplainability.lean` | Sections 3–7 | `softmax`, `argmaxSet_softmax`, `crossEntropyLoss`, `smnnLoss`, `hasDerivAt_smnnLoss_entry` (Theorem 1), `hasFDerivAt_smnnLoss`, `sgdStep`, `sgdEpoch`, `sgdEpoch_eq_of_forall_feature_eq_zero`, `sgdStep_directional_deriv_nonpos_of_nonneg`, `sgdStep_directional_deriv_neg_of_pos`, `exists_sgdStep_loss_lt`, `vertexContribution`, `mulVec_eq_sum_support_vertexContribution`, `IsEpsRepresentative` |
| `Papers/arxiv_2306_00010/BoundaryExtension.lean` | Section 3 | `centerOfMass`, `centeredDataset`, `subset_ball_of_norm_lt`, `boundaryFacets`, `mem_boundaryFacets_iff_existsUnique`, `visibleBoundaryFacets`, `sphereProj`, `extScaleFactor`, `extBaryCoord`, `cone_convexCombination_eq`, `continuousOn_extBaryCoord` (Lemma 1), `continuousOn_smnnExtFeatureVec` (Lemma 1) |
| `Papers/arxiv_2306_00010/ConeExtensionBridge.lean` | Section 3 | `K_space_inner_finsetFacetNormal_le_zero`, `mem_visibleBoundaryFacets_of_mem_convexHull`, `coneSimplex_affineIndependent`, `mem_coneSimplex_of_notMem_space`, `coneSimplex_baryCoordFace_eq_extBaryCoord`, `exists_boundaryFacet_mem_convexHull_of_mem_frontier`, `exists_visibleBoundaryFacet_coneSimplex` |
| `Papers/arxiv_2306_00010/BoundaryConsistency.lean` | Sections 3–4 | `smnnPhiU`, `smnnPhiU_mem_space`, `continuousOn_smnnPhiU` (Repaired Lemma 1), `consistence_argmax_eq`, `consistence_argmax_eq_of_le` (Repaired Lemma 2), `optimum_subcomplex_argmax_eq` (Repaired Lemma 3), `hasDerivAt_smnnLoss_smnnPhiU` (Theorem 1) |
| `Papers/arxiv_2306_00010/Counterexamples.lean` | Section 3 (Lemma 3) & shared helpers | `pt1`, `pt2`, `simplexComplex`, `K_ex`, `lemma3_unguarded_counterexample`, `lemma3_1d_isDelaunay` |
| `Papers/arxiv_2306_00010/WorkedExamples.lean` | Section 3 (Example 1) & Section 5 | `example1_centerOfMass_and_values`, `example1_smnnPhiU_values`, `explainability_equal_distance_unequal_contribution`, `explainability_smnnFeatureVec_unequal_contribution` |
| `Papers/arxiv_2306_00010/NonVacuityWitnesses.lean` | Sections 3–4 non-vacuity | `joint_intended_domain_nonvacuity`, `joint_consistency_and_optimum_nonvacuity` |
| `Papers/arxiv_2306_00010/RepairCounterexamples.lean` | Section 3 counterexamples & hypothesis refinements | `lemma1_boundary_origin_counterexample`, `hyperplane_offset_sign_counterexample` |
| `Papers/arxiv_2306_00010/RepairLemma2Counterexample.lean` | Section 3 Lemma 2 counterexample | `lemma2_non_subcomplex_counterexample` |
