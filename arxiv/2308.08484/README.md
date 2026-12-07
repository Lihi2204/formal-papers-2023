# Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive Deformation-based Edit Distance

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Florian Wetzels, Markus Anders, and Christoph Garth, *"Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive Deformation-based Edit Distance"* (`arXiv:2308.08484`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2308_08484` across the modules under [`Papers/arxiv_2308_08484/`](Papers/arxiv_2308_08484/).

## Source & Attribution

- **Title**: *Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive Deformation-based Edit Distance*
- **Author(s)**: Florian Wetzels, Markus Anders, Christoph Garth
- **Copyright**: Copyright © 2023 Florian Wetzels, Markus Anders, Christoph Garth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.08484 (`arXiv:2308.08484v1`); arXiv:2308.08484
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
| Sec. 1 (`main.tex:449-470`) | `EdgeMergeTree.relabel`, `EdgeMergeTree.contract`, `EditStep`, `EditReach`, `editDist`, `editDist_nonneg`, `editDist_self`, `editDist_symm`, `editDist_triangle`, `editDist_eq_zero_iff_iso` | Deformation-based edit operations (with degree-1 pruning), edit sequences, unconstrained deformation-based edit distance $\delta_E$, and metric properties up to isomorphism |
| Sec. 2 (`main.tex:505-564`) | `EdgeMergeTree.ValidSubset`, `RootedTree.IsPruned`, `RootedTree.imaginaryParent`, `DeformationMapping`, `DeformationMapping.cost_eq_paper_formula`, `editDist_eq_mapDist`, `exists_min_deformationMapping_editDist`, `exists_min_editReach` | Static deformation mappings, pruning and imaginary-parent variables, Section 2 path-cost formula, exact equivalence $\delta_E(T_1, T_2) = \min_M c(M)$, and minimum attainment |
| Sec. 2 (`main.tex:566-586`) | `RawMapping`, `RawMapping.exists_deformationMapping_le`, `DeformationILP`, `DeformationILP.objective`, `DeformationILP.ofRawMapping`, `DeformationILP.ofMapping`, `DeformationILP.toRawMapping`, `mapDist_eq_sInf_ilpObjective`, `editDist_eq_sInf_ilpObjective` | Binary `{0, 1}` integer linear program (`mapVar`, `delVar₁/₂`, `subDelVar₁/₂`, `activeGeOne₁/₂`, `activeGeTwo₁/₂`, `prunedVar₁/₂`, `parentVar₁/₂`, linearized `pmVar`) via explicit linear inequalities without `ValidSubset` preconditions, `RawMapping` normalization, and exact soundness/completeness |
| Sec. 2 (`main.tex:588-616`) | `reencoding_three_part_lower_bound`, `reencoding_three_part_lower_bound_exact`, `reencoding_three_part_lower_bound_editDist`, `reencoding_four_part_lower_bound`, `reencoding_four_part_lower_bound_exact`, `reencoding_four_part_lower_bound_editDist` | Unconditional 3-part reencoding lower bounds (Parts 1–3) and mapped-upper-endpoint 4-part lower bounds in persistence-difference, `mapDist`, and `editDist` forms |
| Sec. 2 (`main.tex:619-636`) | `leaf_symmetry_of_mapping`, `leaf_extension_cost_le`, `root_symmetry_of_mapping` | Soundness of leaf-to-leaf and root-to-root symmetry reductions |
| Sec. 3 (`main.tex:659-663`, Fig. 2) | `baseElemGadget`, `elemGadget`, `editDist_elemGadget_baseElemGadget`, `editDist_elemGadget_elemGadget` | Element gadgets $G, G_i$ with $\delta_E(G_i, G) = 1$ and $\delta_E(G_i, G_j) = 2$ ($i \neq j$) |
| Sec. 3 (`main.tex:838-866`, Figs. 3–4) | `redTree1`, `redTree2`, `totalPersistence_redTree1_sub_redTree2`, `editDist_redTree_eq_of_hasExactCover`, `hasExactCover_of_editDist_redTree_le`, `editDist_redTree_le_iff`, `editDist_redTree_gt_of_not_hasExactCover` | Reduction trees $T_1, T_2$, total persistence difference $\|T_1\| - \|T_2\| = 3n - 2k$, and $\delta_E(T_1, T_2) \le 3n - 2k \iff \text{X3C}$ |
| Sec. 3 (`main.tex:868`) | `RawMergeTree`, `MergeTreeEditDecision`, `exists_rawMergeTree_iso`, `mergeTreeEditDecision_mem_NP` | Binary-encoded decision problem and membership in `Cslib.Complexity.NP` |
| Sec. 3 Thm. 1 (`main.tex:643-645, 868`) | `reduceX3C`, `computableInPolyTime_reduceX3C`, `reduceX3C_mem_iff`, `polyTimeReducible_threeExactCover_mergeTreeEditDecision`, `mergeTreeEditDecision_npHard`, `mergeTreeEditDecision_npComplete` | Polynomial-time many-one reduction from `ThreeExactCover`, NP-hardness, and **Theorem 1** (NP-completeness) |
| Sec. 4 (`main.tex:1041-1237`, Fig. 6) | `saddleTreeLeft`, `saddleTreeRight`, `saddleTreeLeft_not_iso_right`, `witness_saddle_swap_bound`, `witness_ilp_optimal_saddle_swap`, `witness_reencoding_part4_counterexample`, `witness_x3c_yes`, `witness_x3c_no` | Concrete non-degenerate witnesses: horizontal saddle-swap bound $0 < \delta_E \le 2\varepsilon$, optimal ILP solution, Part 4 reencoding counterexample, and $k = 2, n = 3$ X3C yes/no instances |

## Module Structure

| Module | Contents |
| :--- | :--- |
| `MergeTree.lean` | `RootedTree`, `NodeMergeTree`, `EdgeMergeTree`, node/edge interchangeability, paths, total persistence, `TreeIso`, `EdgeMergeTree.Iso` |
| `EditOps.lean` | Edge relabeling (`relabel`) and continuous edge contraction with degree-1 pruning (`contract`) and structural invariants |
| `ValidSubset.lean` | Contraction-valid vertex subsets (`ValidSubset`), active branches, pruning, canonical paths, induced weights, and deletion cost |
| `EditDistance.lean` | `EditStep`, `EditReach`, `editDist`, pseudometric laws, persistence lower bound, and contraction reachability |
| `Mapping.lean` | Static `DeformationMapping`, `cost`, `savedWeight`, `mapDist`, finiteness of mapping costs, and Section 2 cost decompositions |
| `MappingSteps.lean` | One-step triangle inequalities for `DeformationMapping` under isomorphism, relabel, insertion, and non-leaf contraction |
| `MappingEquiv.lean` | Leaf-contraction step, exact equivalence `editDist_eq_mapDist`, minimum attainment, identity of indiscernibles, and integrality |
| `RawMapping.lean` | Unvalidated ancestor-preserving `RawMapping`, cost symmetry, root-degree and inner-degree repair steps |
| `RawMappingNorm.lean` | Leaf-preservation repair and full normalization `RawMapping.exists_deformationMapping_le` |
| `ReencodingTrees.lean` | Ancestor paths, imaginary parents, subtree/outer-tree projections (`subtreeTree`, `outerTree`), and persistence bounds |
| `Reencoding.lean` | Unconditional 3-part and mapped-upper-endpoint 4-part reencoding lower bounds (`mapDist`, `editDist`, persistence-difference) |
| `ILP.lean` | Pure `{0, 1}` integer linear inequality `DeformationILP`, `ofRawMapping`/`toRawMapping`, `editDist_eq_sInf_ilpObjective`, leaf and root symmetry reductions |
| `Gadgets.lean` | Element gadgets `G`/`G_i`, exact gadget distances `1` and `2`, reduction trees `redTree1`/`redTree2`, and persistence formulas |
| `ReductionForward.lean` | Pruned-vertex to deleted-leaf injection, vertex/leaf/depth statistics of `T₁` and `T₂`, and forward X3C correctness |
| `Reduction.lean` | Reverse X3C correctness (`hasExactCover_of_editDist_redTree_le`), exact threshold equivalence, and strict gap for no-instances |
| `RawTree.lean` | Binary-encoded `RawMergeTree`, `MergeTreeEditDecision`, universality of `RawMergeTree`, and `mergeTreeEditDecision_mem_NP` |
| `RawReduction.lean` | Cross-type `editDist` isomorphism invariance, generic bijection builder, `rawRedTree1`/`rawRedTree2`, `reduceX3C`, and `computableInPolyTime_reduceX3C` |
| `NPComplete.lean` | Validity and isomorphism of `rawRedTree1`/`rawRedTree2`, `reduceX3C_mem_iff`, `mergeTreeEditDecision_npHard`, and `mergeTreeEditDecision_npComplete` |
| `Witnesses.lean` | Concrete non-degenerate intended-domain witnesses (Fig. 6 saddle swap, ILP optimality, Part 4 reencoding counterexample, gadget distances, `k = 2, n = 3` X3C instances) |

## Formalization Notes

- **Section 2 reencoding lower bound (`main.tex:603-615`)**: Parts 1–3 of the reencoding bound hold unconditionally for every matched edge `e₁ ↦ e₂` and its imaginary parents `s₁, s₂`, proved in recursive `mapDist`, recursive `editDist`, and persistence-difference forms (`reencoding_three_part_lower_bound_exact`, `reencoding_three_part_lower_bound_editDist`, and `reencoding_three_part_lower_bound`). Part 4 (`main.tex:612-613`), which bounds the cost outside the subtrees of `s₁` and `s₂` by the outer-tree distance, does not hold unconditionally when `s₁` or `s₂` is a contracted (unmapped) internal vertex whose branches outside the path `s₁…e₁` contain mapped vertices: `witness_reencoding_part4_counterexample` constructs an explicit valid deformation mapping on the 6-vertex Fig. 6 saddle-swap pair (`ε = 1`, vertex `2` contracted in both trees, `e₁ = e₂ = 4`, unmapped imaginary parents `s₁ = s₂ = 2 ∉ M.K₁`, `M.cost = 2`) for which both the outer persistence difference and `editDist` of the outer trees equal `4 > 2 = M.cost`. Requiring that the upper endpoints are mapped (`s₁ ∈ M.K₁` and `π(s₁) = s₂`) restores Part 4 cleanly (`reencoding_four_part_lower_bound_exact`, `reencoding_four_part_lower_bound_editDist`, and `reencoding_four_part_lower_bound`).
- **Section 2 binary integer linear program (`main.tex:479-486, 535-586`)**: `DeformationILP` formalizes the Section 2 integer program directly using `{0, 1}`-bounded integer (`ℤ`) variables (`0 ≤ x ≤ 1`) and explicit linear equalities and inequalities (`subDelVar₁/₂`, `activeGeOne₁/₂`, `activeGeTwo₁/₂`, `prunedVar₁/₂`, `parentVar₁/₂`, `pmVar`) with no semantic `ValidSubset` fields. Extraction of an unvalidated `RawMapping` (`DeformationILP.toRawMapping`) and cost-nonincreasing normalization into a contraction-valid `DeformationMapping` (`RawMapping.exists_deformationMapping_le`) yield exact equivalence (`mapDist_eq_sInf_ilpObjective`, `editDist_eq_sInf_ilpObjective`).
- **Binary-encoded integer weights in `MergeTreeEditDecision` (`main.tex:643-645, 868`)**: Abstract `EdgeMergeTree` and all Section 1–2 edit-distance, mapping, ILP, and reencoding results use arbitrary strictly positive real edge weights (`ℝ_{>0}`), while the Turing-machine decision problem `MergeTreeEditDecision` restricts edge weights and thresholds to binary-encoded natural numbers (`ℕ_{>0}` / `ℕ`), which is standard and necessary for binary-tape polynomial-time NP-completeness (`mergeTreeEditDecision_npComplete`).

## Representation & Proof Architecture

- **Upstream complexity framework**: The NP-completeness proof uses the multi-tape Turing machine polynomial-time framework in `CslibFrontier` (`Cslib.Complexity.NP`, `NPHard`, `NPComplete`, `PolyTimeReducible`, `mem_NP_of_subsetWitness`, `Turing.MultiTapeTM.ComputableInPolyTime`) and reduces directly from the library's NP-hard `Cslib.Complexity.ThreeExactCover` (`ThreeExactCover_npHard`).
- **Binary tree encoding (`RawMergeTree`)**: An integer-weighted abstract merge tree is encoded as a topologically ordered list of `(parent, weight)` pairs for non-root vertices `1, …, L.length` with root `0`, using binary natural-number encoding `encMergeTreeEditInstance = encPair (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat))) encNat`. `exists_rawMergeTree_iso` verifies that every finite `ℕ`-weighted `EdgeMergeTree` has an isomorphic valid `RawMergeTree`.
- **X3C boundary cases**: The gadget trees `T₁` and `T₂` of Section 3 satisfy merge-tree validity ($\deg(v) \neq 1$ for $v \neq \mathrm{root}$) whenever $n \ge 2$ and $1 \le k \le n$. Degenerate X3C list inputs (non-triples, $m = 0$, $m \bmod 3 \neq 0$, $n < k$, or $n = 1$) are decided directly by `reduceX3C` and mapped to constant valid yes/no instances `yesMergeTreeInstance` and `noMergeTreeInstance`, preserving polynomial-time computability and full equivalence on all `List (List ℕ)` inputs.
- **Experimental sections**: Sections 4–5 of the preprint discuss conceptual intuition and empirical experiments on synthetic ensembles and the TOSCA dataset (with formal stability analysis explicitly left to future work by the authors); `Witnesses.lean` formalizes the paper's Fig. 6 horizontal saddle-swap construction as a concrete theorem (`0 < editDist ≤ 2ε`).
