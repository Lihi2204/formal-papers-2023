# Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive Deformation-based Edit Distance

Complete, `sorry`-free Lean 4 formalization of Florian Wetzels, Markus Anders, and Christoph Garth, *"Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive Deformation-based Edit Distance"* (`arXiv:2308.08484`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2308_08484` and are re-exported by [`Papers/arxiv_2308_08484.lean`](Papers/arxiv_2308_08484/).

## Source & Attribution

- **Title**: *Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive Deformation-based Edit Distance*
- **Author(s)**: Florian Wetzels, Markus Anders, Christoph Garth
- **Copyright**: Copyright © 2023 Florian Wetzels, Markus Anders, Christoph Garth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.08484 (`arXiv:2308.08484`); arXiv:2308.08484
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Source Correspondence

| Source (`main.tex`) | Lean declaration (`Papers.arxiv_2308_08484.*`) | Summary |
| :--- | :--- | :--- |
| Sec. 1 (`main.tex:348-353`) | `RootedTree`, `RootedTree.children`, `RootedTree.deg`, `RootedTree.descendants`, `EdgeMergeTree.bot` | Finite rooted trees, child-degree, descendants, and empty tree $\bot$ |
| Sec. 1 Def. (`main.tex:360-367`) | `NodeMergeTree` | Node-labeled abstract merge trees ($\deg(\mathrm{root}) = 1$, $\deg(v) \neq 1$, $f(c) > f(p)$) |
| Sec. 1 (`main.tex:369-374`) | `EdgeMergeTree`, `NodeMergeTree.toEdgeMergeTree_toNodeMergeTree`, `EdgeMergeTree.toNodeMergeTree_toEdgeMergeTree`, `EdgeMergeTree.totalPersistence` | Edge-labeled abstract merge trees, exact interchangeability with node labels up to root shift, total persistence $\|T\|$ |
| Sec. 1 (`main.tex:386-391`) | `RootedTree.IsPath`, `RootedTree.pathFromRoot`, `EdgeMergeTree.pathWeight`, `EdgeMergeTree.ancPathWeight` | Root-to-leaf paths and lifted path persistence $\ell(v_1 \dots v_k)$ |
| Sec. 1 (`main.tex:449-470`) | `EdgeMergeTree.relabel`, `EdgeMergeTree.contract`, `EditStep`, `EditSeq`, `EditReach`, `editDist`, `editDist_nonneg`, `editDist_self`, `editDist_symm`, `editDist_triangle`, `editDist_eq_zero_iff_iso` | Deformation-based edit operations (with degree-1 pruning), edit sequences, unconstrained deformation-based edit distance $\delta_E$, and metric properties up to isomorphism |
| Sec. 2 (`main.tex:505-564`) | `EdgeMergeTree.ValidSubset`, `RootedTree.IsPruned`, `RootedTree.imaginaryParent`, `DeformationMapping`, `DeformationMapping.cost_eq_paper_formula`, `editDist_eq_mapDist`, `exists_min_deformationMapping_editDist`, `exists_min_editReach` | Static deformation mappings, pruning and imaginary-parent variables, Section 2 path-cost formula, exact equivalence $\delta_E(T_1, T_2) = \min_M c(M)$, and minimum attainment |
| Sec. 2 (`main.tex:566-586`) | `DeformationILP`, `DeformationILP.objective`, `DeformationILP.ofMapping`, `DeformationILP.toMapping`, `editDist_eq_sInf_ilpObjective` | Binary integer linear program (`mapVar`, `delVar`, `subDelVar`, `prunedVar`, `parentVar`, linearized `pmVar`) and exact soundness/completeness |
| Sec. 2 (`main.tex:588-616`) | `reencoding_four_part_lower_bound` | Soundness of the 4-part reencoding lower bound on path-mapping variables |
| Sec. 2 (`main.tex:619-636`) | `leaf_symmetry_of_mapping`, `leaf_extension_cost_le`, `root_symmetry_of_mapping` | Soundness of leaf-to-leaf and root-to-root symmetry reductions |
| Sec. 3 (`main.tex:659-663`, Fig. 2) | `baseElemGadget`, `elemGadget`, `editDist_elemGadget_baseElemGadget`, `editDist_elemGadget_elemGadget` | Element gadgets $G, G_i$ with $\delta_E(G_i, G) = 1$ and $\delta_E(G_i, G_j) = 2$ ($i \neq j$) |
| Sec. 3 (`main.tex:838-866`, Figs. 3–4) | `redTree1`, `redTree2`, `totalPersistence_redTree1_sub_redTree2`, `editDist_redTree_eq_of_hasExactCover`, `hasExactCover_of_editDist_redTree_le`, `editDist_redTree_le_iff`, `editDist_redTree_gt_of_not_hasExactCover` | Reduction trees $T_1, T_2$, total persistence difference $\|T_1\| - \|T_2\| = 3n - 2k$, and $\delta_E(T_1, T_2) \le 3n - 2k \iff \text{X3C}$ |
| Sec. 3 (`main.tex:868`) | `RawMergeTree`, `MergeTreeEditDecision`, `exists_rawMergeTree_iso`, `mergeTreeEditDecision_mem_NP` | Binary-encoded decision problem and membership in `Cslib.Complexity.NP` |
| Sec. 3 Thm. 1 (`main.tex:643-645, 868`) | `reduceX3C`, `computableInPolyTime_reduceX3C`, `reduceX3C_mem_iff`, `polyTimeReducible_threeExactCover_mergeTreeEditDecision`, `mergeTreeEditDecision_npHard`, `mergeTreeEditDecision_npComplete` | Polynomial-time many-one reduction from `ThreeExactCover`, NP-hardness, and **Theorem 1** (NP-completeness) |
| Sec. 4 (`main.tex:1041-1237`, Fig. 6) | `saddleTreeLeft`, `saddleTreeRight`, `saddleTreeLeft_not_iso_right`, `witness_saddle_swap_bound`, `witness_ilp_optimal_saddle_swap`, `witness_x3c_yes`, `witness_x3c_no` | Concrete non-degenerate witnesses: horizontal saddle-swap bound $0 < \delta_E \le 2\varepsilon$, optimal ILP solution, and $k = 2, n = 3$ X3C yes/no instances |

## Module Structure

| Module | Contents |
| :--- | :--- |
| `MergeTree.lean` | `RootedTree`, `NodeMergeTree`, `EdgeMergeTree`, node/edge interchangeability, paths, total persistence, `TreeIso`, `EdgeMergeTree.Iso` |
| `EditOps.lean` | Edge relabeling (`relabel`) and continuous edge contraction with degree-1 pruning (`contract`) and structural invariants |
| `ValidSubset.lean` | Contraction-valid vertex subsets (`ValidSubset`), active branches, pruning, canonical paths, induced weights, and deletion cost |
| `EditDistance.lean` | `EditStep`, `EditSeq`, `EditReach`, `editDist`, pseudometric laws, persistence lower bound, and contraction reachability |
| `Mapping.lean` | Static `DeformationMapping`, `cost`, `savedWeight`, `mapDist`, finiteness of mapping costs, and Section 2 cost decompositions |
| `MappingSteps.lean` | One-step triangle inequalities for `DeformationMapping` under isomorphism, relabel, insertion, and non-leaf contraction |
| `MappingEquiv.lean` | Leaf-contraction step, exact equivalence `editDist_eq_mapDist`, minimum attainment, identity of indiscernibles, and integrality |
| `ILP.lean` | `DeformationILP`, `editDist_eq_sInf_ilpObjective`, `reencoding_four_part_lower_bound`, leaf and root symmetry reductions |
| `Gadgets.lean` | Element gadgets `G`/`G_i`, exact gadget distances `1` and `2`, reduction trees `redTree1`/`redTree2`, and persistence formulas |
| `ReductionForward.lean` | Pruned-vertex to deleted-leaf injection, vertex/leaf/depth statistics of `T₁` and `T₂`, and forward X3C correctness |
| `Reduction.lean` | Reverse X3C correctness (`hasExactCover_of_editDist_redTree_le`), exact threshold equivalence, and strict gap for no-instances |
| `RawTree.lean` | Binary-encoded `RawMergeTree`, `MergeTreeEditDecision`, universality of `RawMergeTree`, and `mergeTreeEditDecision_mem_NP` |
| `RawReduction.lean` | Cross-type `editDist` isomorphism invariance, generic bijection builder, `rawRedTree1`/`rawRedTree2`, `reduceX3C`, and `computableInPolyTime_reduceX3C` |
| `NPComplete.lean` | Validity and isomorphism of `rawRedTree1`/`rawRedTree2`, `reduceX3C_mem_iff`, `mergeTreeEditDecision_npHard`, and `mergeTreeEditDecision_npComplete` |
| `Witnesses.lean` | Concrete non-degenerate intended-domain witnesses (Fig. 6 saddle swap, ILP optimality, gadget distances, `k = 2, n = 3` X3C instances) |

## Representation & Proof Architecture

- **Upstream complexity framework**: The NP-completeness proof uses the multi-tape Turing machine polynomial-time framework in `CslibFrontier` (`Cslib.Complexity.NP`, `NPHard`, `NPComplete`, `PolyTimeReducible`, `mem_NP_of_subsetWitness`, `Turing.MultiTapeTM.ComputableInPolyTime`) and reduces directly from the library's NP-hard `Cslib.Complexity.ThreeExactCover` (`ThreeExactCover_npHard`).
- **Binary tree encoding (`RawMergeTree`)**: An integer-weighted abstract merge tree is encoded as a topologically ordered list of `(parent, weight)` pairs for non-root vertices `1, …, L.length` with root `0`, using binary natural-number encoding `encMergeTreeEditInstance = encPair (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))) encNat`. `exists_rawMergeTree_iso` verifies that every finite `ℕ`-weighted `EdgeMergeTree` has an isomorphic valid `RawMergeTree`.
- **X3C boundary cases**: The gadget trees `T₁` and `T₂` of Section 3 satisfy merge-tree validity ($\deg(v) \neq 1$ for $v \neq \mathrm{root}$) whenever $n \ge 2$ and $1 \le k \le n$. Degenerate X3C list inputs (non-triples, $m = 0$, $m \bmod 3 \neq 0$, $n < k$, or $n = 1$) are decided directly by `reduceX3C` and mapped to constant valid yes/no instances `yesMergeTreeInstance` and `noMergeTreeInstance`, preserving polynomial-time computability and full equivalence on all `List (List ℕ)` inputs.
- **Experimental sections**: Sections 4–5 of the preprint discuss conceptual intuition and empirical experiments on synthetic ensembles and the TOSCA dataset (with formal stability analysis explicitly left to future work by the authors); `Witnesses.lean` formalizes the paper's Fig. 6 horizontal saddle-swap construction as a concrete theorem (`0 < editDist ≤ 2ε`).
