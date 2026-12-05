# Parameterised and Fine-grained Subgraph Counting, modulo $2$

Lean 4 formalization of Leslie Ann Goldberg and Marc Roth, *"Parameterised and Fine-grained Subgraph Counting, modulo $2$"* (`arXiv:2301.01696`, DOI `10.1007/s00453-023-01178-0`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Parameterised and Fine-grained Subgraph Counting, modulo $2$*
- **Author(s)**: Leslie Ann Goldberg, Marc Roth
- **Copyright**: \Copyright{Leslie Ann Goldberg and Marc Roth}
- **Source**: https://arxiv.org/abs/2301.01696 (`arXiv:2301.01696`); DOI: https://doi.org/10.1007/s00453-023-01178-0
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Main Results

All definitions and theorems live in `namespace Papers.arxiv_2301_01696` and are exported through [`Papers/arxiv_2301_01696.lean`](Papers/arxiv_2301_01696/) and [`Papers/arxiv_2301_01696/Main.lean`](Papers/arxiv_2301_01696/Main.lean):

1. **Main Theorem 1 — Dichotomy for Hereditary Graph Classes (`thm:main_hereditary`)**:
   - [`thm_main_hereditary`](Papers/arxiv_2301_01696/Hereditary.lean): For every hereditary class of graphs `ℋ`:
     - If `IsMatchingSplittable ℋ`, then `ParitySub ℋ` is solvable in polynomial time (`∈ P`, hence `∈ FPT`).
     - Otherwise, `ParitySub ℋ` is `⊕W[1]`-complete (`ParityW1Complete`) and, assuming the randomised Exponential Time Hypothesis (`rETH`), cannot be solved in time `f(|H|) · |G|^{o(|V(H)| / log |V(H)|)}` (`¬SolvableInSubLogExpTime`).
2. **Main Theorem 2 — Dichotomy for Recursively Enumerable Classes of Trees (`thm:main`)**:
   - [`thm_main`](Papers/arxiv_2301_01696/TreeDichotomy.lean): For every recursively enumerable class `𝒯` of trees:
     - If `IsMatchingSplittable 𝒯`, then `ParitySub 𝒯` is solvable in polynomial time (`∈ P`, hence `∈ FPT`).
     - Otherwise, `ParitySub 𝒯` is `⊕W[1]`-complete (`ParityW1Complete`).

Both main theorems are accompanied by joint-hypothesis non-vacuity witnesses on concrete infinite intended-domain graph classes in [`Main.lean`](Papers/arxiv_2301_01696/Main.lean) (graphs of maximum degree `≤ 1`, all finite graphs, all star trees, and all finite trees).

## Source-to-Lean Correspondence

| Paper section / label (`main.tex`) | Lean declaration(s) | Module(s) |
| :--- | :--- | :--- |
| §1, `thm:main_hereditary` (`main.tex:296`) | `thm_main_hereditary`, `thm_main_hereditary_tractable`, `thm_main_hereditary_intractable` | [`Hereditary.lean`](Papers/arxiv_2301_01696/Hereditary.lean) |
| §1, `thm:main` (`main.tex:300`) | `thm_main`, `thm_main_tractable`, `thm_main_intractable` | [`TreeDichotomy.lean`](Papers/arxiv_2301_01696/TreeDichotomy.lean) |
| §2.1–2.2, Matching split & upper bound (`CurticapeanDH21`) | `HasMatchingSplitLe`, `IsMatchingSplittable`, `isMatchingSplittable_mem_P`, `isMatchingSplittable_mem_FPT` | [`Defs.lean`](Papers/arxiv_2301_01696/Defs.lean), [`MatchingSplit.lean`](Papers/arxiv_2301_01696/MatchingSplit.lean) |
| §2.2–2.3, Fractures, Möbius inversion & edge-coloured basis | `Fracture`, `fractureGraph`, `fractureMobius_top`, `colSubCount_eq_fracture_lincomb`, `fracture_lincomb_inversion_mod_two` | [`Defs.lean`](Papers/arxiv_2301_01696/Defs.lean), [`FractureTheory.lean`](Papers/arxiv_2301_01696/FractureTheory.lean), [`FractureBasis.lean`](Papers/arxiv_2301_01696/FractureBasis.lean) |
| §2.4, Complexity monotonicity (`lem:complexity_monotonicty`) & colour removal (`lem:remove_edgecols`) | `FractureReduction`, `FracturePipeline`, `parityW1Hard_paritySub_of_computableQuotientCheck` | [`FractureReduction.lean`](Papers/arxiv_2301_01696/FractureReduction.lean), [`FracturePipeline.lean`](Papers/arxiv_2301_01696/FracturePipeline.lean), [`ParityW1.lean`](Papers/arxiv_2301_01696/ParityW1.lean) |
| §2.4, Grid-minor `⊕W[1]`-hardness & Beneš `rETH` lower bounds | `parityW1Hard_parityCpHom_of_gridMinorFamily`, `rETH_not_solvableInSubPolyExpTime_parityClique`, `rETH_not_solvableInSubLogExpTime_parityCpHom_subdivWBenes`, `rETH_not_solvableInSubLogExpTime_parityCpHom_lineCBBenes` | [`GridMinorPoly.lean`](Papers/arxiv_2301_01696/GridMinorPoly.lean), [`FineGrainedClique.lean`](Papers/arxiv_2301_01696/FineGrainedClique.lean), [`BenesLowerBound.lean`](Papers/arxiv_2301_01696/BenesLowerBound.lean) |
| §3, Hereditary characterization (`JansenM15`) | `matchsplit_characterisation` | [`HereditaryChar.lean`](Papers/arxiv_2301_01696/HereditaryChar.lean) |
| §3, Cliques & bicliques (`lem:cliques_and_bicliques`) | `parityW1Hard_paritySub_cliques`, `parityW1Hard_paritySub_bicliques`, `rETH_not_solvableInSubPolyExpTime_paritySub_bicliques` | [`Hereditary.lean`](Papers/arxiv_2301_01696/Hereditary.lean), [`HereditaryBiclique.lean`](Papers/arxiv_2301_01696/HereditaryBiclique.lean) |
| §3.1, Triangle packings | `odd_fractureCoeff_lineGraph_trianglePacking`, `parityW1Hard_paritySub_trianglePackings`, `rETH_not_solvableInSubLogExpTime_paritySub_trianglePackings` | [`HereditaryTri.lean`](Papers/arxiv_2301_01696/HereditaryTri.lean), [`HereditaryTriW1.lean`](Papers/arxiv_2301_01696/HereditaryTriW1.lean) |
| §3.2, `P_2`-packings | `odd_fractureCoeff_subdivGraph_p2Packing`, `parityW1Hard_paritySub_p2Packings`, `rETH_not_solvableInSubLogExpTime_paritySub_p2Packings` | [`HereditaryP2.lean`](Papers/arxiv_2301_01696/HereditaryP2.lean), [`HereditaryP2W1.lean`](Papers/arxiv_2301_01696/HereditaryP2W1.lean) |
| §4, Tree trichotomy (`lem:non-matchsplit-trees`) | `lem_non_matchsplit_trees` | [`TreeStructure.lean`](Papers/arxiv_2301_01696/TreeStructure.lean), [`TreeMatchSplit.lean`](Papers/arxiv_2301_01696/TreeMatchSplit.lean) |
| §4.1, Unbounded `hal`-number (`lem:theprevone`, `cor:strongHgadget`, `lem:unique_fracture_caseH`, `lem:success_Hgadgets`, `lem:TreeHardnessCaseH`) | `lem_theprevone`, `cor_strongHgadget`, `lem_unique_fracture_caseH`, `lem_success_Hgadgets`, `lem_TreeHardnessCaseH_unboundedTwoPaths`, `lem_TreeHardnessCaseH` | [`TreeHalGadget.lean`](Papers/arxiv_2301_01696/TreeHalGadget.lean), [`TreeCaseH2Path.lean`](Papers/arxiv_2301_01696/TreeCaseH2Path.lean), [`TreeCaseH.lean`](Papers/arxiv_2301_01696/TreeCaseH.lean) |
| §4.2, Unbounded star number (`lem:unique_fracture_caseStar`, `lem:success_stars`, `lem:TreeHardnessCaseStar`) | `lem_unique_fracture_caseStar`, `lem_success_stars`, `lem_TreeHardnessCaseStar` | [`TreeCaseStarDef.lean`](Papers/arxiv_2301_01696/TreeCaseStarDef.lean), [`TreeCaseStar.lean`](Papers/arxiv_2301_01696/TreeCaseStar.lean) |
| §4.3, Unbounded fork number (`lem:longRays`, `lem:anotherlongRays`, `lem:blah`, `lem:main_forks`, `lem:TreeHardnessCaseFork`) | `lem_longRays`, `lem_anotherlongRays`, `lem_blah`, `lem_main_forks`, `lem_TreeHardnessCaseFork` | [`TreeCaseForkExt.lean`](Papers/arxiv_2301_01696/TreeCaseForkExt.lean), [`TreeCaseForkInv.lean`](Papers/arxiv_2301_01696/TreeCaseForkInv.lean), [`TreeCaseFork.lean`](Papers/arxiv_2301_01696/TreeCaseFork.lean) |

## Formalization Notes

- **Index range in Definition `def:taustar` (`arXiv:2301.01696`, `main.tex:1354`)**: The third bullet of Definition `def:taustar` states that *"the vertices $v_2$, $v_4$ and $v_6$ have degree $3$ in $Q$. For each $i \in \{2, 4, 5\}$ we let $\tau_{v_i}$ be the partition consisting of one block of size $2$ ... and one block of size $1$ ..."*. Here $i \in \{2, 4, 5\}$ is a typographical slip for $i \in \{2, 4, 6\}$, since the second bullet (`main.tex:1353`) already notes that $v_5$ has degree $2$ in $Q$ and defines $\tau_{v_5}$ to consist of two singleton blocks (matching Figure `fig:D_tauCaseStar`). The Lean theorem [`Papers.arxiv_2301_01696.starQ_v5_deg_two_v6_deg_three`](Papers/arxiv_2301_01696/Main.lean) verifies on `starQ k d` (for all `k ≥ 2`, `d ≥ 3`, and every gadget `v < (2k)^2`) that the spine vertex corresponding to $v_5$ has degree `2` (so it cannot admit a `(2, 1)`-block partition of three incident edges) while the spine vertex corresponding to $v_6$ has degree `3`. In [`TreeCaseStarDef.lean`](Papers/arxiv_2301_01696/TreeCaseStarDef.lean) and [`TreeCaseStar.lean`](Papers/arxiv_2301_01696/TreeCaseStar.lean), the fracture is defined using the intended degree-3 set $\{v_2, v_4, v_6\}$, and all downstream results (`lem_unique_fracture_caseStar`, `lem_success_stars`, `lem_TreeHardnessCaseStar`, `thm_main`) are proved without modification to their statements.
