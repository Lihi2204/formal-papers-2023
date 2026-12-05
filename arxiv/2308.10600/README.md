# Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs

Lean 4 (`v4.36.0`) formalization of Cornelius Brand, Robert Ganian, Sebastian Röder, and Florian
Schager, *Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs* (`arXiv:2308.10600`).
All theorems, lemmas, observations, corollaries, structural bounds, multi-tape Turing machine
kernelizations, and cited external prerequisites (Didimo–Eades–Liotta forbidden straight-line RAC
subgraphs $K_6$, $K_{3,5}$, $K_{4,4}$, Bieker's existential-theory-of-the-reals encoding, and a
single-exponential real algebraic feasibility solver) are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem
axioms.

All declarations live inside `namespace Papers.arxiv_2308_10600` and are re-exported by
[`Papers/arxiv_2308_10600.lean`](Papers/arxiv_2308_10600/).

## Source & Attribution

- **Title**: *Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs*
- **Author(s)**: Cornelius Brand, Robert Ganian, Sebastian Röder, Florian Schager
- **Copyright**: Copyright © 2023 Cornelius Brand, Robert Ganian, Sebastian Röder, Florian Schager (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.10600 (`arXiv:2308.10600`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three intermediate lemmas in the compiled version of `arXiv:2308.10600` (`main.tex` with
`\longtrue`) require sharpened statements to hold in full generality. In each case we formalize
both a compiling counterexample to the literal statement under standard Lean axioms and a repaired
version that establishes all downstream theorems and corollaries unchanged.

1. **Lemma 2 (`lemma:polyline_construction`, `main.tex:400-406`, `arXiv:2308.10600`)**:
   - *Observation*: The literal statement asserts that for any straight-line representation $L$ of a
     long path intersecting $k$ segments of $\delta'$, there exists a polyline $L^\star$ with at
     most $3k$ bends that intersects *precisely* the segments intersected by $L$, crossing each
     segment *precisely once* and at a right angle. When $L$ passes through a vertex at the shared
     endpoint of two collinear segments $e_1 = [(-2,0),(0,0)]$ and $e_2 = [(0,0),(2,0)]$ enclosed
     by boundary segments on $[-2,2] \times [-2,0]$, parity of crossings of the horizontal axis
     prevents any simple polyline avoiding $(0,0)$ and the outer walls from crossing each of $e_1$
     and $e_2$ precisely once at a right angle.
   - *Counterexample*: `Papers.arxiv_2308_10600.not_literal_polyline_construction` in
     [`PolylineDetour.lean`](Papers/arxiv_2308_10600/PolylineDetour.lean).
   - *Repair*: `Papers.arxiv_2308_10600.exists_multi_rac_polyline_extension` in
     [`PolylineExtension.lean`](Papers/arxiv_2308_10600/PolylineExtension.lean) routes all $t$ long paths via generic-position
     perturbation and 3-bend reflection jogs around each crossed segment (relying on
     `PolylineGeneric.lean` and `PolylineBuild.lean`), requiring at most $3(|S_0| + 2t) + 2$
     subdivisions per long path and introducing zero bends on the path edges.

2. **Lemma 3 (`lemma:number_of_crossings`, `main.tex:480-484`, `arXiv:2308.10600`)**:
   - *Observation*: Using the literal gap condition $p_i > 9 \ell \cdot p_{i-1}$ (`main.tex:387`),
     the claimed upper bound of $3 \ell \cdot p_{i_0}$ segment intersections along a long path fails
     for two reasons: an edge with $\beta(e) \le 3$ bends consists of up to $4$ straight-line
     segments (not $3$), and $p_0 = |F|$ can exceed $p_{i_0}$. On the 4-vertex 2-core graph
     `exL3Graph` with $p_0 = 3$, $p_1 = 1$, $p_2 = 1$, $p_3 = 100$, and $\ell = 3$, the literal
     threshold gives $i_0 = 2$ and $3 \ell p_{i_0} = 9$, yet `exL3Graph` admits a valid $13$-bend
     $3$-per-edge RAC drawing in which $11 > 9$ distinct segments properly cross the straight-line
     segment between the endpoints of $P_3$.
   - *Counterexample*: `Papers.arxiv_2308_10600.not_literal_number_of_crossings` in
     [`FeedbackEdgeCounterexample.lean`](Papers/arxiv_2308_10600/FeedbackEdgeCounterexample.lean).
   - *Repair*: `Papers.arxiv_2308_10600.fenCutoff` and `fenShortEdgeSum_le` in
     [`FeedbackEdgeKernel.lean`](Papers/arxiv_2308_10600/FeedbackEdgeKernel.lean) use the cumulative gap threshold
     $p_i \ge 12 \cdot S_{i-1} + 6 \ell + 2$, which suffices for
     `exists_multi_rac_polyline_extension` while still yielding the exact Theorem 2 bound
     $(36 \cdot \mathbf{fen}(G))^{4 \cdot \mathbf{fen}(G)}$ (`exists_fen_kernel`,
     `numEdges_feKernel_le`).

3. **Lemma 6 (`lemma:max_of_type_2`, `main.tex:658-663`, `arXiv:2308.10600`)**:
   - *Observation*: The literal bound $3k + 6 + b$ on the number of members of a degree-$2$
     vertex-cover type $T$ involved in crossings underestimates both the number of layers crossed
     by bent segments and the two-sided endpoints of unbent segments. On $K_{2,26}$ (`exL6Graph`)
     with vertex cover $C = \{0, 1\}$ ($k = 2$), every vertex outside $C$ having degree $2$, $b = 13$,
     and $\beta \equiv 1$, there exists a $13$-bend $1$-per-edge RAC drawing in which $26$ members
     of $T$ are involved in crossings, exceeding $3k + 6 + b = 25$.
   - *Counterexample*: `Papers.arxiv_2308_10600.not_literal_max_of_type_2` in
     [`VertexCoverCounterexample.lean`](Papers/arxiv_2308_10600/VertexCoverCounterexample.lean).
   - *Repair*: `Papers.arxiv_2308_10600.card_type2_crossing_or_bent_le` and
     `card_type2_crossing_le` in [`VertexCoverLayers.lean`](Papers/arxiv_2308_10600/VertexCoverLayers.lean) establish the
     bound $4 |C| + 9 + 5b$ on the number of members of $T$ that are bent or involved in crossings,
     preserving Theorem 3 ($\mathcal{O}(b \cdot 2^k)$), Theorem 4, and Corollaries 2 and 3.

*Additional modeling notes*:
- All structural results hold for arbitrary finite simple undirected graphs (not only connected
  graphs as assumed without loss of generality at `main.tex:244`).
- In Lemma 7 (`lemma:type2_no_crossing`, `main.tex:698-701`), `hasBRACDrawing_addType2Vertex`
  explicitly includes the hypothesis `MemberBendFree D w` matching the paper's straight-line
  layering-triangle proof (`main.tex:706`) and allowing any $\beta'$ extending $\beta$ on $G$; this
  hypothesis is discharged automatically in Theorem 3 via `card_type2_crossing_or_bent_le`.
- Algorithmic complexity bounds (`ExplicitAlgorithm`, `FeedbackEdgeComplexity`,
  `VertexCoverComplexity`, `NeighborhoodDiversityComplexity`) are proved in the multi-tape Turing
  machine framework of `CslibFrontier.Computability.Complexity`, where the kernelization algorithms
  run in polynomial time (`ComputableInPolyTime`, yielding `IsKernelization`, `HasKernel`, and
  `BRAC ∈ FPT`) and the combined decision algorithms satisfy the explicit asymptotic `DecidableInTimeO`
  runtime bounds of Theorem 1 and Corollaries 1–3 (with polynomial-time preprocessing in place of
  the paper's informal RAM linear-time remark).

## Statement-by-Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2308_10600` | Module | Notes |
| :--- | :--- | :--- | :--- |
| Polyline / RAC / BRAC drawings (`main.tex:202-231`) | `PolylineDrawing`, `PolylineDrawing.IsRAC`, `PolylineDrawing.IsBRAC`, `HasBRACDrawing`, `StraightLineDrawing`, `HasStraightLineRACDrawing` | [`Defs.lean`](Papers/arxiv_2308_10600/Defs.lean) | Uses `CslibFrontier` `Route ℂ` |
| Problem `BRAC` (`main.tex:235-241`) | `BRACInstance`, `encBRAC`, `BRAC`, `mem_BRAC_iff` | [`BRACInstance.lean`](Papers/arxiv_2308_10600/BRACInstance.lean) | Uses `CslibFrontier` `Graph` |
| Parameters $\mathbf{fen}$, $\mathbf{vcn}$, $\mathbf{nd}$ (`main.tex:270-275`, `764-766`) | `feedbackEdgeNum`, `vcn`, `SimpleGraph.neighborhoodDiversity` | [`Defs.lean`](Papers/arxiv_2308_10600/Defs.lean) | Reuses `PaperLib` `neighborhoodDiversity` |
| **Theorem 1** (`theorem:explicit_runtime`, `main.tex:285-289`) | `brac_decidableInTimeO`, `brac_decidableInTimeO_of_poly_enc`, `brac_mem_DTIME` | [`ExplicitAlgorithm.lean`](Papers/arxiv_2308_10600/ExplicitAlgorithm.lean) | Self-contained ETR solver (`RealFeasibility*`, `StraightLineRACPoly`, `Subdivision`) |
| **Observation 1** (`obs:fenleaves`, `main.tex:328-333`) | `hasBRACDrawing_induce_compl_singleton_iff_of_degree_eq_one`, `hasBRACDrawing_twoCore_iff` | [`PolylineDetour.lean`](Papers/arxiv_2308_10600/PolylineDetour.lean), [`ForestPathPartition.lean`](Papers/arxiv_2308_10600/ForestPathPartition.lean) | Degree-1 & iterated 2-core reduction |
| Special vertices & Path partition (`main.tex:360-370`) | `specialVerts`, `card_specialVerts_le`, `ForestPathDecomp`, `exists_forestPathDecomp` | [`ForestPathPartition.lean`](Papers/arxiv_2308_10600/ForestPathPartition.lean) | Exact `≤ 4 * |F'| - 2` bound |
| **Lemma 2** (`lemma:polyline_construction`, `main.tex:400-406`) | `not_literal_polyline_construction`, `exists_multi_rac_polyline_extension` | [`PolylineDetour.lean`](Papers/arxiv_2308_10600/PolylineDetour.lean), [`PolylineExtension.lean`](Papers/arxiv_2308_10600/PolylineExtension.lean) | Counterexample + repaired multi-path RAC extension |
| **Lemma 3** (`lemma:number_of_crossings`, `main.tex:480-484`) | `not_literal_number_of_crossings`, `fenCutoff`, `fenShortEdgeSum_le`, `hasBRACDrawing_of_fenShort` | [`FeedbackEdgeCounterexample.lean`](Papers/arxiv_2308_10600/FeedbackEdgeCounterexample.lean), [`FeedbackEdgeKernel.lean`](Papers/arxiv_2308_10600/FeedbackEdgeKernel.lean) | Counterexample + repaired cumulative threshold |
| **Theorem 2** (`thm:fenkernel`, `main.tex:498-503`) | `exists_fen_kernel_of_fes`, `exists_fen_kernel`, `feKernel_polyTime`, `numEdges_feKernel_le`, `feKernel_isKernelization`, `brac_hasKernel_fe` | [`FeedbackEdgeKernel.lean`](Papers/arxiv_2308_10600/FeedbackEdgeKernel.lean), [`FeedbackEdgeAlg.lean`](Papers/arxiv_2308_10600/FeedbackEdgeAlg.lean), [`FeedbackEdgeComplexity.lean`](Papers/arxiv_2308_10600/FeedbackEdgeComplexity.lean) | Exact `(36 * fe) ^ (4 * fe)` kernel + poly-time TM kernelization |
| **Corollary 1** (`main.tex:567-569`) | `brac_mem_FPT_fe`, `brac_decidableInTimeO_fe` | [`FeedbackEdgeComplexity.lean`](Papers/arxiv_2308_10600/FeedbackEdgeComplexity.lean) | `FPT` & `2 ^ (fe ^ O(fe)) + poly` time |
| Cited forbidden RAC subgraphs & Fig. 1 (`main.tex:118-133`, `611`, `788`, `792`) | `not_hasStraightLineRACDrawing_completeGraph_six`, `hasStraightLineRACDrawing_completeGraph_five`, `not_hasStraightLineRACDrawing_completeBipartite_three_five`, `not_hasStraightLineRACDrawing_completeBipartite_four_four`, `hasStraightLineRACDrawing_completeBipartite_three_four` | [`ForbiddenClique.lean`](Papers/arxiv_2308_10600/ForbiddenClique.lean), [`ForbiddenBipartite.lean`](Papers/arxiv_2308_10600/ForbiddenBipartite.lean), [`ForbiddenK44.lean`](Papers/arxiv_2308_10600/ForbiddenK44.lean) | Self-contained proofs + tightness witnesses |
| **Lemma 4** (`lemma:bigger_types`, `main.tex:605-608`) | `card_vcTypeClass_le_of_three_le` | [`VertexCoverGeometry.lean`](Papers/arxiv_2308_10600/VertexCoverGeometry.lean) | Exact `max 2 (7 - i) + b` bound |
| **Lemma 5** (`lemma:crossing_edges`, `main.tex:624-630`) | `card_type2_self_crossing_le_four` | [`VertexCoverGeometry.lean`](Papers/arxiv_2308_10600/VertexCoverGeometry.lean) | Holds for any RAC polyline drawing |
| **Lemma 6** (`lemma:max_of_type_2`, `main.tex:658-663`) | `not_literal_max_of_type_2`, `card_type2_crossing_or_bent_le`, `card_type2_crossing_le` | [`VertexCoverCounterexample.lean`](Papers/arxiv_2308_10600/VertexCoverCounterexample.lean), [`VertexCoverLayers.lean`](Papers/arxiv_2308_10600/VertexCoverLayers.lean) | Counterexample + repaired `4 * k + 9 + 5 * b` bound |
| **Lemma 7** (`lemma:type2_no_crossing`, `main.tex:696-701`) | `hasBRACDrawing_addType2Vertex` | [`VertexCoverPerturb.lean`](Papers/arxiv_2308_10600/VertexCoverPerturb.lean) | With `MemberBendFree D w` matching `main.tex:706` |
| **Theorem 3** (`theorem:vertex_cover`, `main.tex:718-721`) | `exists_vc_kernel_of_vc`, `exists_vc_kernel`, `vcKernel_polyTime`, `numEdges_vcKernel_le`, `vcKernel_isKernelization`, `brac_hasKernel_vc` | [`VertexCoverKernel.lean`](Papers/arxiv_2308_10600/VertexCoverKernel.lean), [`VertexCoverTrimAlg.lean`](Papers/arxiv_2308_10600/VertexCoverTrimAlg.lean), [`VertexCoverComplexity.lean`](Papers/arxiv_2308_10600/VertexCoverComplexity.lean) | `O(b * 2 ^ k)` kernel + poly-time TM kernelization |
| **Corollary 2** (`main.tex:735-737`) | `brac_mem_FPT_vc`, `brac_decidableInTimeO_vc` | [`VertexCoverComplexity.lean`](Papers/arxiv_2308_10600/VertexCoverComplexity.lean) | `FPT` & `2 ^ (2 ^ O(vcn + log b)) + poly` time |
| **Lemma 8** (`lemma:ND_VC`, `main.tex:776-781`) | `vcn_le_five_mul_neighborhoodDiversity_add` | [`NeighborhoodDiversity.lean`](Papers/arxiv_2308_10600/NeighborhoodDiversity.lean) | Exact `vcn G ≤ 5 * nd G + b` bound |
| **Theorem 4** (`main.tex:812-814`) | `exists_nd_kernel`, `ndKernel_polyTime`, `numEdges_ndKernel_le`, `ndKernel_isKernelization`, `brac_hasKernel_nd` | [`VertexCoverKernel.lean`](Papers/arxiv_2308_10600/VertexCoverKernel.lean), [`NeighborhoodDiversityComplexity.lean`](Papers/arxiv_2308_10600/NeighborhoodDiversityComplexity.lean) | Proves stronger polynomial-in-`(nd, b)` kernel |
| **Corollary 3** (`main.tex:816-818`) | `brac_mem_FPT_nd`, `brac_decidableInTimeO_nd` | [`NeighborhoodDiversityComplexity.lean`](Papers/arxiv_2308_10600/NeighborhoodDiversityComplexity.lean) | `FPT` & `2 ^ (b ^ O(nd)) + poly` time |
| Concrete joint-hypothesis witnesses | `k5InstanceBRAC`, `mem_BRAC_k5InstanceBRAC`, `k5InstanceBRAC_params`, `noInstanceBRAC`, `not_mem_BRAC_noInstanceBRAC` | [`NeighborhoodDiversityComplexity.lean`](Papers/arxiv_2308_10600/NeighborhoodDiversityComplexity.lean), [`KernelCommon.lean`](Papers/arxiv_2308_10600/KernelCommon.lean) | Non-degenerate yes-instance ($K_5$) and no-instance ($K_6$) |

## Upstream Declarations Reused

- **`PaperLib`**:
  - `PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity` (`SimpleGraph.neighborhoodDiversity`, `SimpleGraph.AreTwins`, `SimpleGraph.IsTwinPartition`, `SimpleGraph.exists_isTwinPartition_neighborhoodDiversity`)
  - `PaperLib.Topology.JordanCurve.PlanarGraph.Basic` (`IsTopologicallyPlanar` bridge for crossing-free straight-line drawings)
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Geometry.Polygonal.{Route,Segment,Reverse}` (polygonal routes, simplicity, reversal, and segment geometry)
  - `CslibFrontier.Foundations.Analysis.MvPolynomial.CriticalRootFeasibility` (critical-point real root existence and univariate reduction)
  - `CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RatPoly` & `CslibFrontier.Computability.Complexity.RealAlgebraic.RootIsolation` (decidable real root existence for rational univariate polynomials in polynomial time)
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.Charpoly.TraceExponential` (Newton's identities for characteristic polynomials from matrix traces)
  - `CslibFrontier.Computability.Complexity.Problems.Graph` (`Graph`, `Graph.induced`, `Graph.distinctVertices`, `encGraph`)
  - `CslibFrontier.Computability.Complexity.Classes.Time` & `FineGrained` (`DTIME`, `DecidableInTimeO`, `ComputableInO`)
  - `CslibFrontier.Computability.Complexity.Parameterized.Kernelization` (`IsKernelization`, `HasKernel`, `FPT`)
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.*` & `CslibFrontier.Tactic.PolyTime` (`ComputableInPolyTime`, binary/unary/list/integer/rational encodings and polynomial-time combinators)
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsVertexCover`, `SimpleGraph.IsAcyclic`, `SimpleGraph.induce`, `Sym2`, `Complex`, `MvPolynomial`, `Polynomial`, `Finset`, `Fintype`.
