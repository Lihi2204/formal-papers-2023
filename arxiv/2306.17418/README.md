# ReLU Neural Networks, Polyhedral Decompositions, and Persistent Homology (`arXiv:2306.17418v1`)

Lean 4 formalization of Yajing Liu, Christina M Cole, Chris Peterson, and Michael Kirby,
*"ReLU Neural Networks, Polyhedral Decompositions, and Persistent Homology"* (`arXiv:2306.17418v1`,
2023-06-30; compiled LaTeX source in `arXiv.tex`
and Appendix B dictionary diagram `poly_decomp_with_dicts.png`).

All declarations in `Papers/arxiv_2306_17418/` live strictly inside `namespace Papers.arxiv_2306_17418`
and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without custom axioms.

## Source & Attribution

- **Title**: *ReLU Neural Networks, Polyhedral Decompositions, and Persistent Homology*
- **Author(s)**: Yajing Liu, Christina M Cole, Chris Peterson, Michael Kirby
- **Copyright**: Copyright © 2023 Yajing Liu, Christina M Cole, Chris Peterson, Michael Kirby (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.17418 (`arXiv:2306.17418v1`, staged version `arXiv:2306.17418v1`); arXiv math.AT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: `main.tex` is a 14-line empty template, whereas the compiled preprint source is `arXiv.tex`.)*

## Module Map

Root import: [`Papers/arxiv_2306_17418.lean`](Papers/arxiv_2306_17418/)

| Module | Sections / Labels | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2306_17418/Defs.lean) | Sec. 2.1–2.3 | `ReluFFNN`, coordinatewise `TauCeti.Neuromanifold.reluActivation`, binary vectors `bitVec`, effective linear models `(A, c)`, closed polyhedra `polyhedron`, piecewise-affine map `pieceAffineMap`, continuity & PL property |
| [`ActivationRegions.lean`](Papers/arxiv_2306_17418/ActivationRegions.lean) | Sec. 2.2–2.3 | Interior bit-vector invariance, separation across cells, closure recovery of realized fibers, boundary zero pre-activation, sharp `L = 1` boundary iff, Discrepancies 1–3 |
| [`IrredundantSubsystems.lean`](Papers/arxiv_2306_17418/IrredundantSubsystems.lean) | Sec. 2.3 | Deleted polyhedra, LP redundancy criterion, minimal irredundant subsystems, geometric facet cardinality invariance, `PairwiseNonPosProportional` uniqueness, active bits, Discrepancy 4 |
| [`DualGraph.lean`](Papers/arxiv_2306_17418/DualGraph.lean) | Sec. 2.3 & Sec. 3 | `FullDimCell`, `cellBitVec`, `SharesFacet`, `HasCodimOneInter`, `dualGraph`, `codimOneDualGraph`, general-depth single-bit-flip, active-bit neighbor existence, dual-graph connectedness, bipartiteness, and Hamming geodesic lower bound under `NoCodimOneDoubleZero`, plus exact `L = 1` facet/Hamming equivalence and geodesic equality |
| [`PolyhedralExamples.lean`](Papers/arxiv_2306_17418/PolyhedralExamples.lean) | Sec. 2.3 & App. B (`\label{appendix:2Dpoly}`, Fig. 6) | Joint non-vacuity 3-line `L = 1` witness (`7 < 8`, bounded + unbounded cells), Discrepancy 5 (5-cone `L = 2` odd cycle), Discrepancy 6 (`L = 2` disjoint Hamming-1 cells on `ℝ¹`), Appendix B 27-region dictionary and `(15, 12)` bipartition |
| [`BitVectorSearch.lean`](Papers/arxiv_2306_17418/BitVectorSearch.lean) | Sec. 3 & App. A | Bounded-box polyhedra `(Ã, c̃)`, Algorithm 1 & 2, finite worklist loop & termination, general-depth active-bit degree equality and reachability completeness under `NoCodimOneDoubleZero`, Discrepancies 7–8 |
| [`VietorisRipsComplex.lean`](Papers/arxiv_2306_17418/VietorisRipsComplex.lean) | Sec. 4.1 | `sampleDistMatrix`, `{0, 1}` threshold adjacency matrices `A(t)`, threshold graphs `G(t)`, Vietoris–Rips clique complexes `CL(t)`, induced chain & homology maps, finite-dimensionality over fields |
| [`VietorisRipsPersistence.lean`](Papers/arxiv_2306_17418/VietorisRipsPersistence.lean) | Sec. 4.1 | Graded `𝔽[X]` persistence modules (`PersistenceGradedModule`, `vietorisRipsPersistenceModule`) and PID invariant-factor interval barcode decomposition (`exists_barcode_vietorisRipsPersistenceModule`) |
| [`HammingPersistence.lean`](Papers/arxiv_2306_17418/HammingPersistence.lean) | Sec. 4.2, Sec. 5, App. C | `activationHammingDist`/`Matrix`, `ReluFFNN.hammingMatrix` persistence bridge, cross-metric sensitivity (`coordReluNet`), `Fin 4` circle `ReluFFNN` witness (`β₀ = 1, β₁ = 1` at `t = 2`; `β₁ = 0` at `t = 4`), `maxDistMatrix`/`minDistMatrix` (`exists_minDistMatrix_not_triangle`), parametric circle and Clifford `2`-torus samplings |

## Verification Scope & Notes

- **Canonical carriers**: Built directly over `TauCeti.Neuromanifold.MLPSpec`, `TauCeti.IsConvexPolyhedron`, `TauCeti.IsPiecewiseAffineOn`, `Optimization.LatticeFree.{halfspaceInter,halfspaceFacet,IsIrredundantHalfspaceRep}`, `Convex.{IsFacet,affineDim}`, `SimpleGraph`, `hammingDist`, `AbstractSimplicialComplex.{vietorisRipsComplex,SimplicialHomology,bettiNumber}`, `TauCeti.orderedSimplicialChainComplex`, `Module.AEval'`, and `TauCeti.InternalGrading`.
- **Empirical experiments in the preprint**: Sections 3.2, 4.2, and Appendix C include numerical plots produced by TensorFlow training on synthetic quadratic regressions (`eqs. (8)–(9)`, Figs. 1–2) and ResNet-50 / ImageNet Ripser barcode computations (Examples 4.1–4.6, Figs. 3–5, 7–8) whose trained network weight tensors and ImageNet image arrays are not published in `arXiv.tex`. The formalization covers all mathematical statements, definitions, structural theorems, algorithms, the full 27-region dictionary and bipartition of Appendix B, concrete `ReluFFNN` circle and counterexample witnesses, monotone Boolean `max`/`min` matrix properties (including `exists_minDistMatrix_not_triangle` showing `minDistMatrix` can violate the triangle inequality), and parametric circle / Clifford `2`-torus geometry under standard Lean axioms.
- **Compiled-source discrepancies**: Eight mathematical statements in `arXiv:2306.17418v1` require sharpened hypotheses (`NoCodimOneDoubleZero`, `L = 1`, or `PairwiseNonPosProportional`); each is documented with a compiling `ReluFFNN` counterexample and repaired theorem in [Formalization Notes](#formalization-notes).

## Formalization Notes

The following discrepancies occur in compiled statements of Yajing Liu, Christina M Cole,
Chris Peterson, and Michael Kirby, *"ReLU Neural Networks, Polyhedral Decompositions, and Persistent
Homology"* (`arXiv:2306.17418v1`, `arXiv.tex`), under the paper's
standing assumptions. For each item we provide an explicit compiling counterexample on genuine
`ReluFFNN` carriers and the corresponding sharpened theorem proved under standard Lean axioms.

1. **Strict activation fibers need not be closed polyhedra** (`arXiv:2306.17418v1`, Section 2.2,
   `arXiv.tex` line 202).
   - *Source statement*: Claims that for a given binary vector `s(x)`, the fiber
     `{x' ∈ ℝ^m | s(x') = s(x)}` forms a convex polyhedron in `ℝ^m`, whereas `\label{eq:bitvector}`
     uses strict inequality `w x + b > 0` for bit `1` and `≤ 0` for bit `0`.
   - *Counterexample*: [`exists_activationFiber_not_isConvexPolyhedron`](Papers/arxiv_2306_17418/ActivationRegions.lean)
     constructs a 1-hidden-layer network (`width = ![1, 1, 1]`, `W₁ = [[1]]`, `b₁ = [0]`) at
     `x = 1`, whose strict activation fiber is `(0, ∞)`, which is neither closed nor a
     `TauCeti.IsConvexPolyhedron`.
   - *Repair*: Section 2.3 replaces strict inequalities by the closed
     system `Ax ≤ c` (`ReluFFNN.polyhedron`), which is always a closed convex polyhedron
     (`ReluFFNN.isConvexPolyhedron_polyhedron`), and for any realized full-dimensional fiber its
     topological closure recovers `N.polyhedron s` (`ReluFFNN.closure_bitVecFiber_eq_polyhedron`).

2. **Distinct binary vectors can yield the same full-dimensional polyhedron for `L ≥ 2`**
   (`arXiv:2306.17418v1`, Section 1 line 134, Section 2.3 lines 255–264, Appendix A Algorithm 1
   `\label{alg:bruteforce}` lines 569–570).
   - *Source statement*: Pairs each polyhedron with a unique binary vector and checks only
     full-dimensionality of `A^{(j)}x ≤ c^{(j)}` over `s^{(j)} ∈ {0, 1}^h` in Algorithm 1 without
     verifying realizability (`s^{(j)} ∈ Set.range N.bitVec`).
   - *Counterexample*: [`exists_ne_bitVec_eq_fullDim_polyhedron`](Papers/arxiv_2306_17418/ActivationRegions.lean) constructs
     the 2-hidden-layer network `z₁ = ReLU(x)`, `z₂ = ReLU(z₁)` with nonzero hidden weights where
     `s₁ = (false, false)` and `s₂ = (false, true)` both determine `(-∞, 0]`, which is
     full-dimensional (`(interior (N.polyhedron s₁)).Nonempty`), even though `s₂ ∉ Set.range N.bitVec`.
   - *Repair*: Interior points uniquely identify realized patterns
     (`ReluFFNN.bitVec_eq_self_of_mem_interior_polyhedron`), `ReluFFNN.cellBitVec_injective` gives
     injectivity on full-dimensional cells (`ReluFFNN.bruteForceRealizedFullDimPatterns`), and for
     `L = 1` with nonzero hidden weights every full-dimensional pattern is automatically realized
     (`ReluFFNN.bruteForceFullDimPatterns_eq_range_cellBitVec_of_layer_one`).

3. **Zero pre-activation can occur strictly inside a polyhedron's interior for `L ≥ 2`**
   (`arXiv:2306.17418v1`, Section 2.3 summary bullet 8, `arXiv.tex` line 315).
   - *Source statement*: Claims that *"Input values that determine a value of 0 on some node, before
     applying ReLU, are precisely the input values that lie on the boundary of distinct convex
     polyhedra."*
   - *Counterexample*: [`exists_preActivation_eq_zero_mem_interior_polyhedron`](Papers/arxiv_2306_17418/ActivationRegions.lean)
     constructs a 2-hidden-layer network on `ℝ²` (`W₁ = I₂`, `b₁ = 0`, `W₂ = [[1, -1]]`, `b₂ = 0`,
     `W₃ = [[1]]`, `b₃ = 0`) with all hidden weight rows nonzero, where `x = (-1, -1)` yields
     `N.preActivation 1 x 0 = 0` while lying strictly in `interior (N.polyhedron (N.bitVec x))` and
     in `frontier (N.polyhedron s)` for no pattern `s`.
   - *Repair*: Every boundary point has some zero pre-activation
     (`ReluFFNN.exists_preActivation_eq_zero_of_mem_frontier_polyhedron`), and for `L = 1` with
     nonzero hidden weight rows the full biconditional holds
     (`ReluFFNN.exists_preActivation_eq_zero_iff_mem_frontier_inter`).

4. **Minimal irredundant inequality subsets need not be unique without non-proportionality**
   (`arXiv:2306.17418v1`, Section 2.3, `arXiv.tex` line 282).
   - *Source statement*: Claims that for a full-dimensional polyhedron `P` cut out by `Ax ≤ c`,
     there is a *"unique smallest subset of inequalities, which we denote by `(A', c')`."*
   - *Counterexample*: [`exists_two_minimalIrredundantSubsets_reluFFNN`](Papers/arxiv_2306_17418/IrredundantSubsystems.lean)
     constructs a 1-hidden-layer network on `ℝ¹` (`width = ![1, 2, 1]`, `W₁ = [[1], [2]]`, `b₁ = 0`)
     where `N.polyhedron (fun _ ↦ false) = (-∞, 0]` is full-dimensional yet admits two distinct
     inclusion-minimal irredundant row subsets `{⟨0, 0⟩}` and `{⟨0, 1⟩}`.
   - *Repair*: All minimal irredundant subsets share the exact cardinality of geometric facets
     (`card_eq_of_isMinimalIrredundantSubset`), and adding `PairwiseNonPosProportional` yields
     uniqueness (`existsUnique_isMinimalIrredundantSubset`).

5. **For `L ≥ 2`, facet-adjacent cones can differ in 2 bits and dual graphs need not be bipartite**
   (`arXiv:2306.17418v1`, Section 1 line 138 and Section 2.3 lines 300, 316).
   - *Source statement*: Claims for general ReLU FFNNs that *"It is not hard to show that this dual
     graph is bipartite"* (line 300) and that facet-sharing polyhedra differ in one bit (line 316).
   - *Counterexample*: [`exists_oddCycle_dualGraph_reluFFNN`](Papers/arxiv_2306_17418/PolyhedralExamples.lean) constructs the
     5-cone `L = 2` network on `ℝ²` (`W₁ = I₂`, `b₁ = 0`, `W₂ = [[1, -1]]`, `b₂ = 0`, `W₃ = [[1]]`,
     `b₃ = 0`) with nonzero hidden weights, where cones `C₃ = {x₀ ≤ 0, x₁ ≤ 0}` and
     `C₄ = {0 ≤ x₀, x₁ ≤ 0}` share the 1D facet `{0} × (-∞, 0]` yet have `hammingDist = 2`, and the
     5 cones form a `5`-cycle in `N.dualGraph`, so neither `N.dualGraph` nor `N.codimOneDualGraph`
     is bipartite.
   - *Repair*: Under `ReluFFNN.NoCodimOneDoubleZero` (no two distinct hidden nodes vanish together
     on a codimension-1 set), codimension-1 and facet-adjacent cells always have `hammingDist = 1`
     (`ReluFFNN.hammingDist_cellBitVec_eq_one_of_sharesFacet`) and both dual graphs are bipartite for
     arbitrary depth `L` (`ReluFFNN.isBipartite_dualGraph`, `ReluFFNN.isBipartite_codimOneDualGraph`).

6. **Hamming distance `1` does not imply facet-sharing or dual-graph adjacency for `L ≥ 2`**
   (`arXiv:2306.17418v1`, Section 1 line 138 and Section 3 lines 369, 406).
   - *Source statement*: Claims that two polyhedra share a facet if and only if their binary
     vectors differ in exactly one bit.
   - *Counterexample*: [`exists_hammingDist_eq_one_disjoint_polyhedra`](Papers/arxiv_2306_17418/PolyhedralExamples.lean)
     constructs a 2-hidden-layer network on `ℝ¹` (`width = ![1, 2, 1, 1]`, `W₁ = [[1], [1]]`,
     `b₁ = [0, 10]`, `W₂ = [[-2, 1]]`, `b₂ = [-9]`) with nonzero hidden weights and satisfying
     `NoCodimOneDoubleZero` (vanishing sets `{0}`, `{-10}`, `{-1, 1}` are pairwise disjoint), whose
     full-dimensional cells `C₁ = [-10, -1]` and `C₂ = [1, ∞)` have `hammingDist = 1` yet are
     strictly `Disjoint`, share no facet, and have `N.dualGraph.dist C₁ C₂ ≠ 1`.
   - *Repair*: Under `NoCodimOneDoubleZero`, `N.dualGraph` remains connected at arbitrary depth `L`
     (`ReluFFNN.connected_dualGraph`); moreover, for `L = 1` with nonzero hidden weights and
     `NoCodimOneDoubleZero`, facet-sharing, codimension-1 intersection, and Hamming distance `1`
     coincide (`ReluFFNN.sharesFacet_iff_hammingDist_eq_one_layer_one`), and
     `N.dualGraph.dist = hammingDist` (`ReluFFNN.dist_dualGraph_eq_hammingDist_layer_one`).

7. **Flipping an active bit in Algorithm 2 need not yield a full-dimensional polyhedron without `NoCodimOneDoubleZero`**
   (`arXiv:2306.17418v1`, Section 3 lines 335–337 and Appendix A `\label{alg:traversal_pruning}` lines
   587–590).
   - *Source statement*: Claims for general ReLU FFNNs (without a general-position hypothesis) that
     flipping each active bit of a polyhedron `P` yields a neighboring polyhedron of the
     decomposition and that active-bit count equals nearest-neighbor degree.
   - *Counterexample*: [`exists_alg2Neighbor_not_fullDim`](Papers/arxiv_2306_17418/BitVectorSearch.lean) shows in the 5-cone
     `L = 2` network (which violates `NoCodimOneDoubleZero` along the ray `{0} × (-∞, 0]`) that
     cell `C₃ = {x₀ ≤ 0, x₁ ≤ 0}` (`s = (false, false, false)`) has active bit `⟨0, 0⟩`, yet
     flipping `⟨0, 0⟩` produces `(true, false, false)`, whose polyhedron is the 1-dimensional ray
     `{0} × (-∞, 0]` with empty interior and `∉ Set.range N.bitVec`.
   - *Repair*: Under `ReluFFNN.NoCodimOneDoubleZero`, all of these properties hold for **arbitrary
     depth `L : ℕ`**: every active bit yields an adjacent full-dimensional cell
     (`ReluFFNN.exists_adj_of_isActiveBit`), active bits correspond bijectively to
     `N.dualGraph`-neighbors (`ReluFFNN.alg2NeighborEquiv`), their count equals `N.dualGraph.degree C`
     (`ReluFFNN.card_activeBits_eq_degree_dualGraph`), `N.dualGraph` is connected
     (`ReluFFNN.connected_dualGraph`), and Algorithm 2 reaches every full-dimensional cell from any
     interior or off-crease initial point `x₀`
     (`ReluFFNN.alg2Reachable_eq_range_cellBitVec_of_mem_interior`,
     `ReluFFNN.alg2Reachable_eq_range_cellBitVec`,
     `ReluFFNN.alg2Loop_eq_range_cellBitVec_of_mem_interior`,
     `ReluFFNN.alg2Loop_eq_range_cellBitVec`).

8. **Halting bounded-box traversal on boundary-hitting cells can miss corner cells inside the box**
   (`arXiv:2306.17418v1`, Section 3, `arXiv.tex` line 370).
   - *Source statement*: Claims that in bounded-region traversal, labeling any newly discovered
     boundary-hitting cell with `1` (halting further neighbor expansion from it) still visits all
     polyhedra in the bounded region whenever the initial cell does not hit the boundary.
   - *Counterexample*: [`exists_boundedCornerCell_missed_if_boundaryHalts`](Papers/arxiv_2306_17418/BitVectorSearch.lean)
     constructs the general-position 1-hidden-layer 4-line network `x₀ = ±1/2`, `x₁ = ±1/2` on
     `[-1, 1]²`: starting at `C₀ = [-1/2, 1/2]²` (strictly inside `(-1, 1)²`), the corner cell
     `C_c = [1/2, ∞) × [1/2, ∞)` meets `[-1, 1]²` in full dimension and hits `∂([-1, 1]²)`, yet
     every `N.dualGraph`-neighbor of `C_c` also hits `∂([-1, 1]²)`, so no walk staying off
     boundary-hitting cells reaches `C_c`.
   - *Repair*: Computing active facets directly on the bounded polyhedron `N.boundedPolyhedron s a b`
     preserves interior facets between boundary-hitting cells inside the box (whereas interior cells
     not hitting `∂([a, b])` satisfy `N.boundedPolyhedron s a b = N.polyhedron s` by
     `ReluFFNN.boundedPolyhedron_eq_polyhedron_of_not_hitsBoxBoundary`).
