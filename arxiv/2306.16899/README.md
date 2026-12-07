# Lean 4 Formalization of arXiv:2306.16899v2

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Maël Dumas and Anthony Perez,
*"An improved kernelization algorithm for Trivially Perfect Editing"* (`arXiv:2306.16899v2`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *An improved kernelization algorithm for Trivially Perfect Editing*
- **Author(s)**: Maël Dumas, Anthony Perez
- **Copyright**: Copyright © 2023 Maël Dumas, Anthony Perez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16899 (`arXiv:2306.16899v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results Formalized

The formalization proves the full structural and algorithmic pipeline of `arXiv:2306.16899v2`:

1. **Definitions, Universal Clique Decompositions, and Preliminaries**
   (`Defs.lean`, `UCD.lean`):
   `{P_4, C_4}`-free characterization of trivially perfect graphs (`IsTriviallyPerfect`), universal
   clique decompositions (`UniversalCliqueForest`, `UniversalCliqueDecomposition`,
   `isTriviallyPerfect_iff_exists_ucd`), trivially perfect reconstruction (`lem_TP_recons`),
   `r`-packings (`obs_packing`), anti-matchings (`obs_c4dam`), and graph blow-ups (`prop_blowup`).
2. **Reduction Rules 1–5 and Safeness** (`Rules123.lean`, `Combs.lean`, `Rule4.lean`, `Teeth.lean`):
   Safeness of Rules 1–3 (`rule1_safe`, `rule2_safe`, `lem_moduleTP`), comb decompositions and
   uniqueness (`CombDecomp`, `obs_combmodules`, `prop_unique_isTriviallyPerfect`,
   `prop_unique_decomp`), safeness of Rule 4 on comb shafts (`lem_shaft`, `obs_shaft`), and
   safeness of Rule 5 on comb teeth (`lem_teeth`).
3. **Structural Module Bounds, Constructive Lemma 5, and Quadratic Kernel Size**
   (`Nodam.lean`, `PolyNodam.lean`, `PolyNodamCorrect.lean`, `ModuleBounds.lean`, `Strategy.lean`):
   The repaired comb-decomposition bound for anti-matching-free trivially perfect graphs
   (`lem_nodam_repaired`, together with the concrete counterexample to the literal statement of
   Lemma 5 in `nodamCounterexampleGraph` / `lem_nodam_literal_counterexample`) and its
   constructive polynomial-time Turing-machine implementation (`nodamCombAux`, `nodamComb`,
   `lem_nodam_polyTime`, `lem_nodam_comb_correct`, `lem_nodam_poly`), the `11k + 2` bound on
   reduced trivially perfect modules (`lem_reducedmodule`), the `45k + 8` comb-size bound
   (`lem_combs`), the general strategy theorem (`thm_strategy`), and the resulting explicit
   quadratic vertex bound `|V(G)| ≤ 276k² + 58k` on reduced YES-instances (`reduced_vertex_bound`).
4. **Polynomial-Time Exhaustive Reduction and Formal Kernelization Certificates**
   (`PolyRules12.lean`, `PolyRule3.lean`, `PolyCombs.lean`, `PolyCombsPoly.lean`,
   `PolyCombsComplete.lean`, `PolyReduce.lean`, `Kernel.lean`):
   Executable polynomial-time implementation of Rules 1–5 (`reduceVerts`), proved polynomial-time
   computable in `CslibFrontier`'s multi-tape Turing machine model (`lem_rulespoly_polyTime`) and
   sound/complete (`lem_rulespoly`), yielding formal `Cslib.Complexity.IsKernelization` and
   `Cslib.Complexity.HasPolyKernel` certificates with explicit `O(k²)` vertex bound
   `max (276k² + 58k) 4` (`276k² + 58k` for `k ≥ 1`) for **Trivially Perfect Editing**
   (`isKernelization_tpeKernel`, `thm_result`), **Trivially Perfect Deletion**
   (`isKernelization_tpdKernel`, `thm_resultTPD`), and **Trivially Perfect Completion**
   (`isKernelization_tpcKernel`, `thm_resultTPC`).

## 1:1 Mapping to Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2306_16899`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:strategy`) | `thm_strategy`, `reduced_vertex_bound` | `Strategy.lean` |
| Definition 1 (`def:ucd`) | `RootedForest`, `UniversalCliqueForest`, `UniversalCliqueDecomposition`, `isTriviallyPerfect_iff_exists_ucd` | `UCD.lean` |
| Lemma 1 (`lem:TP_recons`) | `lem_TP_recons` | `Defs.lean` |
| Definition 2 (`r`-packing), Observation 1 (`obs:packing`) | `IsRPacking`, `obs_packing`, `exists_isRPacking` | `Defs.lean` |
| Definition 3 (`def:am`) | `IsAntiMatching`, `antiMatchingVerts` | `Defs.lean` |
| Observation 2 (`obs:c4dam`) | `obs_c4dam` | `Defs.lean` |
| Definition 4 (`def:blowup`) | `blowup` | `Defs.lean` |
| Proposition 1 (`prop:blowup`) | `prop_blowup` | `Defs.lean` |
| Rule 1 (`rule:compTP`), Rule 2 (`rule:borneCC-TP`), Lemma 2 (`lem:simple`) | `ReducedRule1`, `ReducedRule2`, `rule1_safe`, `rule2_safe`, `stepRule1`, `stepRule2`, `computableInPolyTime_stepRule1`, `computableInPolyTime_stepRule2` | `Rules123.lean`, `PolyRules12.lean` |
| Rule 3 (`rule:dam`), Lemma 3 (`lem:moduleTP`) | `ReducedRule3`, `lem_moduleTP` | `Rules123.lean` |
| Definition 5 (`def:comb`) | `CombDecomp`, `IsComb` | `Combs.lean` |
| Proposition 2 (`prop:unique`) | `prop_unique_isTriviallyPerfect`, `prop_unique_decomp` | `Combs.lean` |
| Observation 3 (`obs:combmodules`) | `obs_combmodules` | `Combs.lean` |
| Rule 4 (`rule:shaft`), Lemma 4 (`lem:shaft`), Claims 1–2 (`claim:RMmodule`, `claim:tp`), Observation 4 (`obs:shaft`) | `ReducedRule4`, `rule4_lift`, `lem_shaft`, `obs_shaft` | `Combs.lean`, `Rule4.lean` |
| Lemma 5 (`lem:nodam`) | `nodamCounterexampleGraph`, `lem_nodam_literal_counterexample`, `lem_nodam_repaired`, `nodamCombAux`, `nodamComb`, `lem_nodam_polyTime`, `lem_nodam_comb_correct`, `lem_nodam_poly` | `Nodam.lean`, `PolyNodam.lean`, `PolyNodamCorrect.lean` |
| Lemma 6 (`lem:reducedmodule`) | `lem_reducedmodule` | `ModuleBounds.lean` |
| Rule 5 (`rule:teeth`), Lemma 7 (`lem:teeth`), Claims 3–5 (`claim:rbclique`, `claim:CMmodule`, `claim:tpteeth`) | `ReducedRule5`, `rule5_lift`, `lem_teeth` | `Teeth.lean` |
| Lemma 8 (`lem:combs`) | `lem_combs` | `ModuleBounds.lean` |
| Lemma 9 (`lem:rulespoly`) | `reduceVerts`, `lem_rulespoly_polyTime`, `lem_rulespoly` | `PolyRules12.lean`, `PolyRule3.lean`, `PolyCombs.lean`, `PolyCombsPoly.lean`, `PolyCombsComplete.lean`, `PolyReduce.lean` |
| Theorem 2 (`thm:result`) | `tpeKernel`, `isKernelization_tpeKernel`, `thm_result`, `length_tpeKernel_vertices_le_of_pos` | `Kernel.lean` |
| Theorem 3 (`thm:resultTPD`) | `isKernelization_tpdKernel`, `thm_resultTPD` | `Kernel.lean` |
| Section 5 Completion remark | `isKernelization_tpcKernel`, `thm_resultTPC` | `Kernel.lean` |

## Upstream Library Reuse

- **`PaperLib`**: `SimpleGraph.IsCograph`, `SimpleGraph.isCograph_iff_forall_four`,
  `SimpleGraph.Embedding.isCograph` (`PaperLib.Combinatorics.StructuralDecomposition.Cograph`);
  `SimpleGraph.IsModule` (`PaperLib.Combinatorics.StructuralDecomposition.Twin` / `Modular`).
- **`CslibFrontier` / `Cslib`**: `Cslib.Complexity.IsKernelization`,
  `Cslib.Complexity.HasPolyKernel`, `Cslib.polynomiallyBounded_iff_le`,
  `Cslib.Complexity.Graph`, `Cslib.Complexity.Graph.maximumMatching` (Blossom maximum-matching
  polytime procedure reused for Rule 3 anti-matching detection), and the multi-tape
  Turing machine `ComputableInPolyTime` closure library.
- **`Mathlib`**: `SimpleGraph`, cliques, connected components, graph embeddings and isomorphisms,
  `Sym2`, and `Finset`/`Fintype` cardinality API.

## Formalization Notes

1. **Lemma 5 (`lem:nodam`) — boundary case for a large terminal critical clique**:
   In `arXiv:2306.16899v2`, Lemma 5 states that every connected trivially perfect graph `G` with
   maximum anti-matching size `α` admits a comb `(C, R)` spanning `V(G)` with `|R| ≤ 4α`. Under
   Definition 5 (`def:comb`), every tooth `R_i` of a comb is nonempty and `R` is the union of all
   teeth. When the universal-clique decomposition tree is a single path ending in a large leaf
   critical clique `U_last` paired with a single small sibling, placing `U_last` inside a tooth
   can force `|R| > 4α` (and complete graphs have `α = 0` with no nonempty teeth at all).
   - **Concrete counterexample**: `Papers.arxiv_2306_16899.nodamCounterexampleGraph` is the
     7-vertex graph `K_1 ⋈ (K_1 ⊕ K_5)` on `Fin 7` (vertex `0` universal, vertex `1` isolated in
     `G \ {0}`, and `{2, 3, 4, 5, 6}` a 5-clique). The theorem
     `Papers.arxiv_2306_16899.lem_nodam_literal_counterexample` proves that this graph is
     connected, trivially perfect, has no anti-matching of size `2` (`α = 1`), and yet admits no
     comb `(C, R)` covering `V(G)` with `|R| ≤ 4` (every spanning comb satisfies `4 < |R|`).
   - **Repaired statement (`Papers.arxiv_2306_16899.lem_nodam_repaired`)**: Every finite
     connected trivially perfect graph with no `(α + 1)`-sized anti-matching is either complete
     (`G = ⊤`), or admits a comb `(C, R)` and a (possibly empty) terminal critical clique
     `U_last = V_f` disjoint from `C ∪ R` such that `C ∪ R ∪ U_last = Set.univ`, `D.Vp = ∅`,
     `D.Vf = U_last`, and either `U_last = ∅` with `|R| ≤ 4α` or `U_last.Nonempty` with
     `IsCriticalClique G U_last` and `|R| ≤ α`.
   - **Constructive polynomial-time algorithm (`PolyNodam.lean`, `PolyNodamCorrect.lean`)**:
     Complementing `lem_nodam_repaired`, `nodamComb` (parameterized variant `nodamCombAux`)
     implements the constructive decomposition of Lemma 5 directly over `Cslib.Complexity.Graph`
     (computing `α = |(compGraph G vs).maximumMatching|`), is proved polynomial-time computable in
     `CslibFrontier`'s multi-tape Turing machine model (`lem_nodam_polyTime`,
     `computableInPolyTime_nodamCombAux`), and satisfies the exact sharp soundness, completeness,
     and tooth/terminal-clique bounds of `lem_nodam_repaired` (`lem_nodam_comb_correct`,
     `lem_nodam_poly`).
   - **Downstream impact**: None on any subsequent lemma or theorem. Because Rule 2 bounds every
     critical clique by `|U_last| ≤ k + 1` and `obs_shaft` gives `|C| ≤ 6k + 2`,
     `lem_nodam_repaired` yields the exact downstream bound in Lemma 6 (`lem_reducedmodule`) with
     zero loss: in the `U_last = ∅` branch, `|C| ≤ 6k + 2` and `|R| ≤ 4α ≤ 4k` give
     `|M| ≤ 10k + 2 ≤ 11k + 2`; in the `U_last.Nonempty` branch, `1 ≤ α ≤ k` holds (forced by a
     non-edge between the nonempty disjoint sets `R` and `U_last`), so `|C| ≤ 6k + 2`,
     `|R| ≤ α ≤ k`, and `|U_last| ≤ k + 1` give `|M| ≤ 8k + 3 ≤ 10k + 2 ≤ 11k + 2`.

2. **Lemma 6 (`lem:reducedmodule`) — explicit bound and critical-clique cases**:
   Using `lem_nodam_repaired` together with Rules 2, 3, and 4, `lem_reducedmodule` proves the
   explicit bound `|M| ≤ 11k + 2` for every trivially perfect module `M` of a graph reduced under
   Rules 2–4: disconnected modules satisfy `|M| ≤ 11k + 2` (at most one component has size `> k`,
   bounded by `10k + 2`, with the remaining components of total size `≤ k`; when all components
   have size `≤ k`, `card_le_three_mul_of_components_le` gives `|M| ≤ 3k`), complete modules
   satisfy `|M| ≤ k + 1` by Rule 2, and non-complete connected modules are covered by
   `lem_nodam_repaired` (`|C| ≤ 6k + 2` by `obs_shaft`, `|R| ≤ 4k` when `U_last = ∅` giving
   `10k + 2 ≤ 11k + 2`, or `|R| ≤ k` and `|U_last| ≤ k + 1` with `1 ≤ k` giving `8k + 3 ≤ 11k + 2`; when a
   critical clique of `G[M]` lifts to a larger critical clique of `G`, Rule 2 still bounds each
   critical clique of `G[M]` by `k + 1`).

3. **Claim 5 (`claim:tpteeth`) and Lemma 7 (`lem:teeth`)**:
   In `main.tex`, Claim 5 writes `H = G △ F*` using the edit set `F*` from Claim 4, whereas
   blowing up the unaffected vertex `r_b` to `G[R_b]` actually drops edits in `F*` incident to
   `R_b`. In `Teeth.lean`, `rule5_lift` filters `F*` to drop edits incident to `R_b` when blowing
   up `r_b` to `G[R_b]`, producing a valid edit set of size at most `k` for `G` that preserves
   Editing, Deletion, and Completion simultaneously (`rule5_lift`, `lem_teeth`).

4. **Theorem 1 (`thm:strategy`) and explicit constant (`reduced_vertex_bound`)**:
   In `Strategy.lean`, `thm_strategy` uses the universal clique decomposition (UCD) forest and
   LCA+roots closure `A'` (`|A'| ≤ 4k`) to prove the explicit bound
   `|V(G)| ≤ 8k² + 10k + 4k(2p(k) + c(k))`. Instantiating this with `lem_reducedmodule`
   (`p(k) = 11k + 2`) and `lem_combs` (`c(k) = 45k + 8`) yields the explicit quadratic vertex
   bound `|V(G)| ≤ 276k² + 58k` for every YES-instance reduced under Rules 1–5
   (`reduced_vertex_bound`).

5. **Lemma 9 (`lem:rulespoly`) and Theorems 2–3 (`Kernel.lean`)**:
   Rather than relying on an unverified modular-decomposition oracle, `PolyRule3.lean` and
   `PolyCombs.lean`–`PolyReduce.lean` implement Rules 1–5 directly as executable polynomial-time
   algorithms in `CslibFrontier`'s multi-tape Turing machine framework: Rule 3 enumerates
   candidate modules via both `minModule` (minimal modules generated by vertex pairs) and
   `disconnModule` (disconnected module candidates) and tests for `(k + 1)`-anti-matchings via
   `Cslib.Complexity.Graph.maximumMatching` on the complement graph; Rules 4 and 5 enumerate
   vertex triples `(x₀, x₁, x_last)` uniquely determining every comb (`combCandidate_complete`),
   and `reduceVerts` iterates `stepAll` at most `|V|` times (`lem_rulespoly_polyTime`,
   `lem_rulespoly`). For `k = 0`, rejecting oversized instances maps to the fixed 4-vertex `P_4`
   NO-instance `tpeNoInstance`, giving vertex count `≤ max (276k² + 58k) 4` for all `k` (and
   `≤ 276k² + 58k` for `k ≥ 1`, `length_tpeKernel_vertices_le_of_pos`).
