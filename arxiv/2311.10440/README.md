# Parallel Verification of Natural Deduction Proof Graphs

## Source & Attribution

- **Title**: *Parallel Verification of Natural Deduction Proof Graphs*
- **Author(s)**: James T. Oswald, Brandon Rozek
- **Copyright**: Copyright © 2023 James T. Oswald, Brandon Rozek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.10440 (`arXiv:2311.10440`); DOI: https://doi.org/10.4204/EPTCS.396.4; EPTCS 396, 2023, pp. 36-51
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

This package provides a complete, 0-`sorry`, 0-megatheorem Lean 4 formalization of Oswald and Rozek (*Parallel Verification of Natural Deduction Proof Graphs*, EPTCS 396, 2023, pp. 36–51; `arXiv:2311.10440`):

- **Section 2.1 — Propositional Natural Deduction (`NaturalDeduction.lean`, `main.tex:161-227`)**:
  - Full BNF syntax `Formula α` (`atom`, `neg`, `conj`, `disj`, `imp`, `iff`), classical Boolean valuation semantics (`Formula.eval`, `Entails`, `IsSemanticTautology`), and all 14 rule labels (`NDRule`) with their three-way partition into assumption, introduction, and elimination rules (`NDRule.category_partition`, `main.tex:201`).
  - Both the literal Figure 1 sequent relation (`PrintedDerivable`, `main.tex:170-185`) and the symmetric-discharge calculus (`NDProof`, `NDDerivable`, `main.tex:209-225, 328-338, 414-428`), together with admissible weakening via the `A + ∧I + ∧E_l` gadget (`NDProof.weaken`), soundness (`PrintedDerivable.sound`, `NDProof.sound`), subsumption (`PrintedDerivable.toNDDerivable`), and full Kalmár soundness and completeness (`ndDerivable_iff_entails`, `ndDerivable_empty_iff_isSemanticTautology`).
- **Sections 2.2 & 3 — Proof Graphs and Topological Layering (`ProofGraph.lean`, `main.tex:232-371`)**:
  - General finite directed hypergraphs `GeneralHypergraph V` (`E ⊆ P(V) × P(V)`, `main.tex:255`), single-conclusion natural deduction proof graphs `ProofGraph α V` (`main.tex:257-266`), embedding `ProofGraph.toGeneralHypergraph`, and equivalence between well-foundedness and cycle-freeness (`ProofGraph.isAcyclic_iff_hasNoCycle`, `main.tex:252-254`).
  - Decidable syntactic step checking (`ProofGraph.syntaxValid`), step evaluation and assumption updates (`ProofGraph.evalStep`, `ProofGraph.stepValid`, `ProofGraph.assumptionValid`, `ProofGraph.nextAssumptions`), and exact factorization `stepValid_eq_syntaxValid_and_assumptionValid` (`main.tex:314-343, 662-666, 709-713`).
  - Equation (1) inductive layer assignment (`ProofGraph.layer`, `ProofGraph.layer_eq`, `ProofGraph.layer_of_assume`, `ProofGraph.layer_lt_of_mem_parents`, `ProofGraph.not_mem_parents_of_same_layer`), the induced topological partial ordering (`ProofGraph.LayerLe`, `layerLe_refl`, `layerLe_trans`, `layerLe_antisymm`, `layerLe_of_mem_parents`, `main.tex:352-370`), and `ProofGraph.layerMap`.
- **Section 3.1 & Theorem 1 — Single-Threaded Verification (`Verification.lean`, `main.tex:373-455`)**:
  - Declarative proof-graph validity (`ProofGraph.IsValidProofGraph`), canonical assumption propagation (`ProofGraph.canonicalAssumptions`), uniqueness (`ProofGraph.assumptions_eq_canonicalAssumptions`), soundness to `NDDerivable` and `Entails`, constructive sequential-to-graph completeness (`NDProof.toValidRootedGraph`, `ndDerivable_iff_exists_validProofGraph`), Algorithm 1 (`verifySingle`), and **Theorem 1** (`verifySingle_correct`, `main.tex:430-433`).
- **Sections 2.3 & 3.2–3.4 — Parallel Verification Algorithms (`ParallelVerification.lean`, `main.tex:290-305, 486-773`)**:
  - SPMD distribution and parallel reductions (`threadItems`, `parallelAndReduce`, `parallelSumReduce`, `parallelSumReduce_example_one_to_four`, `parallelAndReduce_eq_all`).
  - Algorithm 2 (`verifyParallel`, `computeLayerAIds`, `computeLayerAIds_thread_safe`, `commitAIds`, `verifyParallel_correct`), static load-imbalance arithmetic (`threadNodeCount`, `underloadedThreadCount`, `underloaded_threads_exact`) and Algorithm 3 (`verifyLoadBalance`, `verifyLoadBalance_correct`), Algorithm 4 (`verifySyntaxAll`, `verifySyntaxFirst`, `verifySyntaxFirst_early_exit`, `verifySyntaxFirst_correct`), master 4-way verifier equivalence (`all_four_verifiers_eq`), and PRAM work-span bounds (`serialWork`, `parallelSpanAlg2`, `parallelSpanAlg4`, `parallelSpanAlg4_lt_alg2`).
- **Section 4 — Directed Acyclic Network Topologies (`Topologies.lean`, `main.tex:775-879`)**:
  - Complete constructions and structural/complexity proofs for **Straight Line `(n)`** (`straightDANT`), **Parallel Branches `(b, n)`** (`branchDANT`), and **Tree `(h)`** (`treeDANT`), including acyclicity, validity, acceptance by Algorithms 1–4, exact vertex counts, exact Equation (1) layer formulas and widths, PRAM critical-path speedups (`straightDANT_spanAlg2_eq_serialWork`, `treeDANT_exponential_span_speedup`), and the strong-scaling benchmark profiles (`straightDANT_150_profile`, `branchDANT_150_100_profile`, `treeDANT_16_profile`).
- **Concrete Paper Witnesses & Edge-Case Analysis (`Examples.lean`, `Counterexamples.lean`)**:
  - Machine-checked positive witnesses for Figure 2 (`figure2ProofGraph`, 9 nodes), Figure 4 Left (`figure4ProofGraph`, 4 nodes), Figure 5 (`figure5ProofGraph`, all 26 nodes of logical `∨`-over-`∧` distributivity), shared-subproof DAG reuse (`sharedSubproofGraph`), and negative syntax-invalid / assumption-invalid counter-witnesses (`invalidSyntaxGraph`, `invalidAssumptionGraph`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2311_10440.lean` | Root umbrella module re-exporting all seven submodules. |
| `Papers/arxiv_2311_10440/NaturalDeduction.lean` | BNF formulas, Boolean semantics, 14 `NDRule`s, `PrintedDerivable`, `NDProof` / `NDDerivable`, weakening, soundness, and Kalmár completeness (`main.tex:161-227`). |
| `Papers/arxiv_2311_10440/ProofGraph.lean` | `GeneralHypergraph`, `ProofGraph`, acyclicity, step syntax/assumption checks, Equation (1) `layer`, `LayerLe`, and `layerMap` (`main.tex:232-371`). |
| `Papers/arxiv_2311_10440/Verification.lean` | `IsValidProofGraph`, `canonicalAssumptions`, `NDProof.toValidRootedGraph`, Algorithm 1 (`verifySingle`), and **Theorem 1** (`verifySingle_correct`, `main.tex:373-455`). |
| `Papers/arxiv_2311_10440/ParallelVerification.lean` | SPMD reductions, Algorithm 2 (`verifyParallel`), Algorithm 3 (`verifyLoadBalance`), Algorithm 4 (`verifySyntaxFirst`), `all_four_verifiers_eq`, and PRAM work-span bounds (`main.tex:290-305, 486-773`). |
| `Papers/arxiv_2311_10440/Topologies.lean` | `straightDANT`, `branchDANT`, `treeDANT`, exact vertex/layer/width formulas, PRAM scaling theorems, and benchmark profiles (`main.tex:775-879`). |
| `Papers/arxiv_2311_10440/Examples.lean` | Concrete proof graphs for Figures 2, 4, and 5, shared-subproof DAG witness, and negative invalid-graph witnesses (`invalidSyntaxGraph`, `invalidAssumptionGraph`). |
| `Papers/arxiv_2311_10440/Counterexamples.lean` | Machine-checked `*_counterexample` theorems for Figure 1's asymmetric `¬I`/`¬E` rules, Algorithm 3's literal `AllNodes` index, and Section 4's DANT vertex-count boundary prose. |

## Formalization Notes

### Asymmetric Negation Schemata in Figure 1 (`main.tex:180-186, 212-220`)

Section 2.1 (`main.tex:186`) states that the inference system of Figure 1 is equivalent to Prawitz's classical natural deduction (`main.tex:94-95, 186`). However, Figure 1 prints asymmetric discharge schemata for negation introduction (`¬I`, `main.tex:180`, premises `Γ ∪ {φ} ⊢ ψ` and `Σ ⊢ ¬ψ`) and negation elimination (`¬E`, `main.tex:181`, premises `Γ ∪ {¬φ} ⊢ ψ` and `Σ ⊢ ¬ψ`), leaving the negated premise `Σ ⊢ ¬ψ` without an assumption-discharge slot. In `Counterexamples.lean`, `printed_negation_incompleteness_counterexample` proves via the invariant `printedDerivable_preserves_negFalseEval` that the literal printed calculus `PrintedDerivable` cannot derive `∅ ⊢ ¬(p ∧ ¬p)` or `∅ ⊢ p ∨ ¬p`, and `printed_negElim_figure2_counterexample` proves that step `B_6` of Figure 2 (`main.tex:212-220, 424`) — which discharges `¬B` from `{¬B, ¬A} ⊢ ¬A` against `{A} ⊢ A` to conclude `{¬A, A} ⊢ B` — does not match the literal asymmetric `¬E` rule. Formalizing symmetric contradiction discharge across `Γ₁ ∪ Γ₂` in `NDProof` / `ProofGraph.evalStep` validates `figure2ProofGraph` (`figure2ProofGraph_verified`) and restores full classical soundness and completeness (`ndDerivable_iff_entails`, `ndDerivable_empty_iff_isSemanticTautology`).

### Future-Layer Array Indexing in Algorithm 3 (`main.tex:626, 639-652, 676-704`)

Algorithm 3 (`main.tex:626, 640-652`) initializes `numSyntaxVerified = 0` and assigns each underloaded thread on a layer to pre-verify `AllNodes[numSyntaxVerified + threadId]`, incrementing `numSyntaxVerified` after each layer by the total number of syntax checks (`nl` plus the number of underloaded threads). In `Counterexamples.lean`, `alg3_literal_index_figure5_counterexample` traces this literal offset on `figure5ProofGraph` (`26` vertices with layer widths `[8, 9, 4, 2, 2, 1]` on `3` threads) and proves both that Layer `0` (`numSyntaxVerified = 0`, underloaded `threadId = 2`) indexes `AllNodes[2]` inside Layer `0` rather than a future layer (`main.tex:662`), and that by Layer `4` (`numSyntaxVerified = 27`, `threadId = 2`) the index `29` exceeds `AllNodes.length = 26`. In `ParallelVerification.lean`, `verifyLoadBalance` repairs this by drawing pre-verified future nodes from a bounds-checked tail cursor (`extraStart = tailBound - extraCount`), preserving exact verifier equivalence (`verifyLoadBalance_correct`, `verifyLoadBalance_eq_verifySingle`).

### DANT Vertex-Count Boundary Prose in Section 4 (`main.tex:811-812, 824, 854-855`)

Two informal vertex-count remarks in Section 4 conflate assumption or inference counts with total vertex counts:
- `main.tex:854-855` describes `Tree (16)` (`h = 16` conjunction-introduction levels above `2^{16}` assumptions) as having `"a total number of 2^{16} vertices"`. In `Counterexamples.lean`, `treeDANT_h16_vertex_count_counterexample` proves `(treeDANT 16).nodeList.length ≠ 2 ^ 16`: Layer `0` has `2 ^ 16 = 65,536` assumption vertices (`treeDANT_assumption_count`), while the balanced binary tree has `2 ^ 17 - 1 = 131,071` total vertices (`treeDANT_nodeList_length`).
- `main.tex:824` states that `Parallel Branches (b, n)` is isomorphic to `Straight Line (n)` when `b = 1`. Because `Straight Line (n)` (`main.tex:811-812`) has `n` total vertices whereas `Parallel Branches (1, n)` (`main.tex:820-822`) performs `n` disjunction introductions above `1` assumption (`n + 1` vertices), `branchDANT_one_card_counterexample` proves `(branchDANT 1 n).nodeList.length ≠ (straightDANT n).nodeList.length` and establishes the repaired equality `(branchDANT 1 n).nodeList.length = (straightDANT (n + 1)).nodeList.length` (`branchDANT_nodeList_length`).
