# On Steiner Trees of the Regular Simplex (`arXiv:2312.01252v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Steiner Trees of the Regular Simplex* by Henry Fleischmann,
Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, and Jakub Petr (`arXiv:2312.01252v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Steiner Trees of the Regular Simplex*
- **Author(s)**: Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr
- **Copyright**: Copyright © 2023 Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01252 (`arXiv:2312.01252v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All paper-specific definitions, theorems, counterexamples, and non-vacuity witnesses live in
`namespace Papers.arxiv_2312_01252` across the standalone package modules listed below.
Reusable textbook theory developed for this formalization is placed in `PaperLib` under universal
`namespace PaperLib` across `PaperLib/Geometry/Euclidean/SteinerTree/`,
`PaperLib/Combinatorics/SimpleGraph/SemiRegularTree/`, and `PaperLib/Computability/Complexity/`.

| Module | Sections | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2312_01252/Defs.lean` | §1–§2 | `regularSimplexTerminals`, `graphEdgeTerminals`, `IsRegularUnitSimplicialComplex`, `simplexPartitionNumber`, Theorems 2.1–2.5 (`thm_2_1_angle_ge_two_pi_div_three` – `thm_2_5_existsUnique_minTopology_of_affineIndependent`), collinear counterexample `thm_2_5_counterexample_collinear_four`, Conjectures 1.1, 1.2, 1.3, 4.1, A.1 (`SimplicialComplexSteinerTreesConjecture`, disproved in `simplicialComplexSteinerTreesConjecture_disproof`), and weakened `GraphEdgeSimplicialComplexSteinerTreesConjecture` |
| `Papers/arxiv_2312_01252/StructuralProperties.lean` | §3 (Part 1) | Theorem 3.1 (`thm_3_1_steiner_edge_lower_bound`, `thm_3_1_steiner_edge_lower_bound_euclideanSpace`: `(√6 / 2 - 1)` lower bound on Steiner–Steiner edge length) |
| `Papers/arxiv_2312_01252/CoordinateBounds.lean` | §3 (Part 2) | Lemma 3.2 (`lem_3_2_strict_coord_bounds_of_isFull`), Corollary 3.3 (`cor_3_3_mem_intrinsicInterior_convexHull_of_isFull`), 3D non-full tetrahedron counterexample `lem_3_2_and_cor_3_3_counterexample_nonfull_tetrahedron`, Lemma 3.4 (`lem_3_4_extreme_coord_terminal_is_leaf`) |
| `Papers/arxiv_2312_01252/TopologyAndSimplex.lean` | §4 & §5.1 (Part 1) | Claim 4.1 (`claim_4_1_unique_goodBinary`), Eq. (4.1) (`eq_4_1_terminalWienerIndex_sum_edge_cuts`), Theorem 4.2 (`thm_4_3_unique_min_terminalWienerIndex`), Definition 4.1, Theorem 4.3 (`thm_4_5_unique_semiRegular_fullSteiner`), Definitions 5.1 & 5.2, Observation 5.2 (`obs_5_4_swap_children_automorphism`), Lemma 5.1 (`lem_5_2_induced_fullBinary_symmetries`) |
| `Papers/arxiv_2312_01252/SimplexFacesAndOrphan.lean` | §5.1 (Part 2) | Corollary 5.3 (`cor_5_5_terminals_are_leaves`) + fixed-topology counterexample `cor_5_5_counterexample_fixed_topology`, Lemma 5.4 (`lem_5_6_ray_exits_not_both_in_face`), Corollary 5.5 (`cor_5_7_other_rays_mem_simplexFace`), Theorem 5.6 (`thm_5_8_terminal_steiner_dist_gt_inv_sqrt_three`), Remark 5.7 (`rem_5_9_shared_steiner_terminal_dist`) |
| `Papers/arxiv_2312_01252/DoublingConstruction.lean` | §5.2 | Definition 5.3 (`splitPoint`), Lemma 5.8 (`lem_5_11_angle_splitPoint`), Definition 5.4 (`SteinerTree.IsCandidateOptimal`, `IsDoublableSimplexTree`), Theorem 5.9 (`thm_5_13_double_simplex_tree`) |
| `Papers/arxiv_2312_01252/PowerOfTwoConstruction.lean` | §5.2 (Cor. 5.10) & §5.3 | Iterated doubling Corollary 5.10 (`iterateDoubleSimplexTree`, `cor_5_14_iterate_double_simplex_tree`), explicit `d = 4` & `d = 2^k` constructions (`baseFourSimplexTree`, `powerOfTwoSimplexTree`, `steinerPointAllZeros` formulas & `steinerPointAllZeros_mem_steinerPoints`), Conjecture 5.11, Proposition 5.12 (`prop_5_16_steinerRatio_recurrence`, `prop_5_16_limiting_steinerRatio`, `prop_5_16_tendsto_steinerRatio`, `prop_5_16_strictAnti_baseFourSimplexTree`) |
| `Papers/arxiv_2312_01252/GraphEmbeddings.lean` | §6 | Universal fullness on `graphEdgeTerminals G` (`isFull_of_isOptimal_graphEdgeTerminals`), isolated-vertex counterexample `lem_6_1_and_6_2_counterexample_isolated_vertices`, sharp repaired Lemma 6.2 (`lem_6_2_disjoint_closed_neighborhoods`), sharp repaired Lemma 6.1 (`lem_6_1_min_steiner_graph_diam_le_two`) |
| `Papers/arxiv_2312_01252/Inapproximability.lean` | Appendix A | Claims A.1 (`claim_A_1_disjoint_edges_not_same_unitSimplex`) & A.2 (`claim_A_2_empty_inter_not_same_unitSimplex`), `graphToSteinerInstance`, Theorem A.2 (`thm_A_2_apx_hardness_of_graphEdge_gap`, `thm_A_2_apx_hardness_of_graphEdge_conjecture`, `thm_A_2_notMem_PromiseP_of_graphEdge_conjecture`, and corollaries `thm_A_2_apx_hardness_of_simplicial_conjecture`, `thm_A_2_notMem_PromiseP_of_simplicial_conjecture`) |

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open conjectures stated in the paper are formalized as `Prop` definitions and passed only as explicit theorem hypotheses where applicable:
  - `GilbertPollakConjecture` (Conjecture 1.1, `arxiv.tex:118-120`)
  - `SimplexIsTheBestConjecture` (Conjecture 1.2, `arxiv.tex:124-126`)
  - `SimplexIsTheBestGraphEmbedConjecture` (Conjecture 1.3, `arxiv.tex:131-133`)
  - `OptimalTopologyRegularSimplexConjecture` (Conjecture 4.1, `arxiv.tex:348-350`)
  - `PowerOfTwoSimplexOptimalityConjecture` and `IteratedDoublingGeneralOptimalityConjecture` (Conjecture 5.11, `arxiv.tex:714-716`)
  - `GraphEdgeSteinerGapProperty` and `GraphEdgeSimplicialComplexSteinerTreesConjecture` (weakened non-vacuous form of Conjecture A.1 restricted to `unitGraphEdgeTerminals G` on finite triangle-free graphs `G`, `arxiv.tex:104-112, 862, 888`; explicit hypothesis of Theorem A.2 `thm_A_2_apx_hardness_of_graphEdge_gap`, `thm_A_2_apx_hardness_of_graphEdge_conjecture`, and `thm_A_2_notMem_PromiseP_of_graphEdge_conjecture`, while Theorem A.2's polynomial-time reduction and approximation-gap transfer are proved unconditionally under standard Lean axioms)
  - `SimplicialComplexSteinerTreesConjecture` (literal Conjecture A.1, `arxiv.tex:837-845`; proved false in `simplicialComplexSteinerTreesConjecture_disproof`, with `thm_A_2_apx_hardness_of_simplicial_conjecture` and `thm_A_2_notMem_PromiseP_of_simplicial_conjecture` retained as corollaries of the graph-edge form)

## Formalization Notes

During formalization of `arXiv:2312.01252`, six minor omitted non-degeneracy conditions, metric
restrictions, or displayed-formula boundary indices in statements were identified; in each case, a
public `0`-`sorry` counterexample to the literal phrasing and the sharp repaired theorem (together
with all downstream results) are proved under standard Lean axioms:

1. **Theorem 2.5 (`arxiv.tex:177-180`, recalled from Gilbert and Pollak [GP68, Theorem 3.1])**:
   The statement omits a non-degeneracy / affine-independence hypothesis ruling out collapsed edges
   on collinear terminals (which Gilbert and Pollak impose by excluding degenerate collinear full
   trees). When four collinear terminals `P = {0, 1, 2, 3} ⊆ ℝ¹` (`EuclideanSpace ℝ (Fin 1)`) are
   connected by the full Steiner topology `{0, 3} ~ s_0 ~ s_1 ~ {1, 2}`, every placement of the two
   degree-`3` Steiner points `s_0 = s_1 = t` for `t ∈ [1, 2]` achieves the exact minimum total
   length `4` (`Papers.arxiv_2312_01252.thm_2_5_counterexample_collinear_four` in `Defs.lean`).
   Either requiring nonzero edge lengths (`thm_2_5_unique_minTopology_of_nondegenerate`) or adding
   `AffineIndependent ℝ (Subtype.val : ↥P → E)` restores uniqueness
   (`Papers.arxiv_2312_01252.thm_2_5_existsUnique_minTopology_of_affineIndependent`), which
   suffices for all applications to `regularSimplexTerminals d`.
2. **Lemma 3.2 and Corollary 3.3 (`arxiv.tex:253-258` and `arxiv.tex:276-278`)**:
   Both statements omit the hypothesis that the optimal Steiner tree `T` is full (`T.IsFull`).
   Their proofs eliminate Steiner points across the whole tree to express a Steiner point as a
   strictly positive convex combination of *all* terminals in `P`, which fails when a degree-`2`
   terminal disconnects `T` into two full components. Explicitly, in `ℝ³`, taking the equilateral
   triangle `(-1, 0, 0), (1, 0, 0), (0, √3, 0)` of side `2` in the plane `z = 0` together with a
   fourth terminal `(0, √3 + 1/10, 1/100)` yields a `4`-terminal affinely independent configuration
   in which every optimal Steiner tree has a single Steiner point `(0, √3 / 3, 0)` lying on the
   `z = 0` boundary face rather than in the strict coordinate interval `(0, 1/100)` or
   `intrinsicInterior ℝ (convexHull ℝ P)`
   (`Papers.arxiv_2312_01252.lem_3_2_and_cor_3_3_counterexample_nonfull_tetrahedron` in
   `CoordinateBounds.lean`). Under `T.IsFull`, both results hold in full generality
   (`Papers.arxiv_2312_01252.lem_3_2_strict_coord_bounds_of_isFull` and
   `Papers.arxiv_2312_01252.cor_3_3_mem_intrinsicInterior_convexHull_of_isFull`), and every
   application in Sections 5 and 6 (`regularSimplexTerminals n` and `graphEdgeTerminals G`) is
   proved to satisfy `T.IsFull` unconditionally (`cor_5_5_terminals_are_leaves`,
   `isFull_of_isOptimal_graphEdgeTerminals`).
3. **Corollary 5.3 (`arxiv.tex:466-468`)**:
   Corollary 5.3 is phrased for any "relatively minimal" (fixed-topology minimal) Steiner tree of
   the regular simplex, whereas Lemma 3.4 requires global/angle optimality (`2π / 3` wedge bound at
   terminals); a fixed spanning-path topology `e_0 — e_1 — e_2` on `regularSimplexTerminals 3` has
   zero Steiner points (hence is vacuously relatively minimal) while terminal `e_1` has degree `2`
   (`Papers.arxiv_2312_01252.cor_5_5_counterexample_fixed_topology` in
   `SimplexFacesAndOrphan.lean`). Stating Corollary 5.3 for optimal Steiner trees
   (`Papers.arxiv_2312_01252.cor_5_5_terminals_are_leaves`) matches all downstream uses in
   Sections 5.1–5.3.
4. **Lemmas 6.1 and 6.2 (`arxiv.tex:756-763`)**:
   Because `graphEdgeTerminals G` depends only on the edge set `E(G)`, adding an isolated vertex to
   the `2`-edge star `K_{1, 2}` produces a disconnected `2`-edge graph `G` containing isolated
   vertices with disjoint closed neighborhoods whose embedding nevertheless achieves the global
   minimum Steiner tree cost `√2` among all `2`-edge simple graphs
   (`Papers.arxiv_2312_01252.lem_6_1_and_6_2_counterexample_isolated_vertices` in
   `GraphEmbeddings.lean`). Restricting to finite simple graphs without isolated vertices
   (`∀ v, ∃ w, G.Adj v w`) makes both Lemma 6.2 and Lemma 6.1 hold cleanly
   (`Papers.arxiv_2312_01252.lem_6_2_disjoint_closed_neighborhoods` and
   `Papers.arxiv_2312_01252.lem_6_1_min_steiner_graph_diam_le_two`).
5. **Unrolled Coordinate Summation in Section 5.3 (`arxiv.tex:704-709`)**:
   The displayed equations at `arxiv.tex:680` and `arxiv.tex:698` for `s^k_{b_j}` are exact
   (`steinerPointAllZeros_one_apply` and `steinerPointAllZeros_succ_apply`), and unrolling
   `arxiv.tex:698` from `j` down to `2` takes `j - 1` steps (`r = 0, …, j - 2`, stopping at
   denominator `(√2)^{j-2} 2^{k-3}` with `2^{k-2}` nonzero entries); the displayed final line
   (`arxiv.tex:708`) writes the `r = j - 1` index (`(√2)^{j-1} 2^{k-2}` with `2^{k-1}` nonzero
   entries), which at `k = 3, j = 2` makes the coordinates sum strictly above `1`
   (`Papers.arxiv_2312_01252.steinerPointAllZeros_unrolled_off_by_one_disproof` in
   `PowerOfTwoConstruction.lean`). The sharp `j - 1`-term closed form is proved in
   `Papers.arxiv_2312_01252.steinerPointAllZeros_closed_form`.
6. **Literal Conjecture A.1 (`arxiv.tex:837-845, 888`)**:
   Under the literal phrasing of Conjecture A.1 (`SimplicialComplexSteinerTreesConjecture`) over
   arbitrary `IsRegularUnitSimplicialComplex P`—including the convention (`arxiv.tex:845`) that
   every singleton `{x}` is a unit regular simplex—Soundness fails even for `r = 1 / 2`,
   `α = 1 / 2`: for any `s > 0`, `β > 0`, and `M ≥ 1`, taking `M` equispaced points
   `0, δ, …, (M - 1) * δ` in `ℝ¹` with `δ = min (1 / (2 * M)) (s / 2)` gives a `0`-dimensional
   regular unit simplicial complex with all pairwise distances `< 1` (so
   `simplexPartitionNumber P = M ≥ (1 + α) r M`) whose path Steiner tree has cost at most
   `(s / 2) * M < (1 + β) * s * M`
   (`Papers.arxiv_2312_01252.simplicialComplexSteinerTreesConjecture_disproof` in `Defs.lean`).
   (Completeness also fails on `r m` unit simplices placed far apart, and Soundness fails even on
   connected complexes via alternating unit segments between two `ε`-balls at distance `1`.)
   As remarked at `arxiv.tex:104-112, 862, 888`, the reduction of Theorem A.2 uses only the
   weaker, non-vacuous hypothesis restricted to embedded triangle-free graph complexes
   `unitGraphEdgeTerminals G`—where distinct terminals always have distance `1` or `√2`
   (`dist_mem_one_or_sqrt_two_unitGraphEdgeTerminals`)—formalized as
   `GraphEdgeSteinerGapProperty` / `GraphEdgeSimplicialComplexSteinerTreesConjecture`, from which
   `thm_A_2_apx_hardness_of_graphEdge_gap`, `thm_A_2_apx_hardness_of_graphEdge_conjecture`, and
   `thm_A_2_notMem_PromiseP_of_graphEdge_conjecture` are proved directly (with
   `thm_A_2_apx_hardness_of_simplicial_conjecture` and
   `thm_A_2_notMem_PromiseP_of_simplicial_conjecture` as corollaries).
7. **Additional Formalization Hypotheses & Conventions**:
   - **Lemma 5.1 (`lem_5_2_induced_fullBinary_symmetries`)**: `InducedFullBinarySubtree.leaf_degree_one`
     is included as an explicit structural hypothesis when `T` is only assumed `IsRelativelyMinimal`.
     For optimal Steiner trees of the regular simplex, this condition holds automatically by
     Corollary 5.3 (`cor_5_5_terminals_are_leaves`), and it ensures that swapping terminal subtrees
     of `T'` induces a topology-preserving coordinate permutation fixing `(T \ T') ∪ {r_{T'}}`.
   - **Conjecture 5.11 (`PowerOfTwoSimplexOptimalityConjecture`)**: formalized with the restriction
     `2 ≤ k` (`powerOfTwoSimplexTree k hk` iterates `doubleSimplexTree` starting from `d = 4` at
     `k = 2`), since the `k = 1` case (`regularSimplexTerminals 2`) is trivially the single line
     segment between the two terminals with `0` Steiner points.
   - **Identifier numbering note**: in `arxiv.tex`, `Claim` and `Definition` use independent
     `[section]` counters rather than sharing the `[theorem]` counter; existing Lean declaration
     identifiers in Sections 4–5 (`thm_4_3_*`, `thm_4_5_*`, `lem_5_2_*`, `obs_5_4_*`,
     `cor_5_5_*`, `lem_5_6_*`, `cor_5_7_*`, `thm_5_8_*`, `rem_5_9_*`, `lem_5_11_*`, `thm_5_13_*`,
     `cor_5_14_*`, `prop_5_16_*`) are preserved verbatim, while docstrings and this `README.md`
     use the exact compiled LaTeX numbering.
