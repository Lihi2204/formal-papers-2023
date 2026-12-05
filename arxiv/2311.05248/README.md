# Formalization of `arXiv:2311.05248v1`: *A General Space of Belief Updates for Model Misspecification in Bayesian Networks*

> **Notice on Refuted Claims**: Proposition 6 (`main.tex:403-405`, `main.tex:420-430`) of `arXiv:2311.05248v1` is irreparably false on both reversibility and irreducibility. This formalization proves **100% of all sound definitions, lemmas, propositions, and the Section 4 extended example** under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proves formal standard-Lean-axioms disproofs for both claims of Proposition 6 along with standing-hypothesis witnesses, and documents repairs for minor boundary omissions in Definition 6. No downstream claims depend on Proposition 6. See [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A General Space of Belief Updates for Model Misspecification in Bayesian Networks*
- **Author(s)**: Tianjin Li
- **Copyright**: Copyright © 2023 Tianjin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.05248 (`arXiv:2311.05248v1`, submitted 2023-11-09); arXiv `stat.ME` (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2311_05248` compiles with **zero `sorry`s** using only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external axioms or conjecture assumptions are introduced.

All declarations live strictly in `namespace Papers.arxiv_2311_05248` and build directly on canonical shared carriers (`Digraph`, `Digraph.IsAcyclic`, `Digraph.IsOrientationOf`, `Digraph.IsTopologicalOrdering`, `ProbabilityTheory.IsCondProbTableFamily`, `ProbabilityTheory.bayesianJointDist`, `Finpartition`, `SimpleGraph.IsBipartiteWith`, `TauCeti.ArrowWalk`, `TauCeti.ReachableAvoiding`, `ProbabilityTheory.Kernel.ofPMF`, `ProbabilityTheory.Kernel.IsReversible`, and `ProbabilityTheory.Kernel.IsIrreducible`).

## Refuted Key Results

Both claims of **Proposition 6 (main.tex:403-405, justified main.tex:420-430, arXiv:2311.05248v1)** (*"Each step in the walks defined is reversible. Thus, the random walk is irreducible."*) are refuted under all standing hypotheses of the paper using only standard Lean axioms by `Papers.arxiv_2311_05248.irreducibility_step_reversibility_false` and `Papers.arxiv_2311_05248.irreducibility_not_irreducible`:

- **Failure of step-level and Markov reversibility (`Papers.arxiv_2311_05248.irreducibility_step_reversibility_false`)**: constructs a 6-vertex weakly connected DAG (`Papers.arxiv_2311_05248.d6Digraph`) with positive Boolean CPT family (`isCondProbTableFamily_d6BoolCPT`) satisfying `d6_standing_hypotheses` for **every** partition `P` (`isolatedParams = ∅`, connected `undirectedModuleGraph`, `sharedParams = ∅` at finer splits, and every module containing a unique parameter as assumed in Proposition 4), yet splitting `{X₁, X₂}` from `P₁ = {{X₁, X₂}, {X₃}}` yields `0 < κ s₁ {s₂}` while `κ s₂ {s₁} = 0` because `M({X₁}) ∩ M({X₂}) = ∅` forbids merging back via Step 2(a). In particular `¬ κ.IsReversible π` for every measure `π` assigning `0 < π {s₁}`.
- **Failure of irreducibility — absorbing split states (`Papers.arxiv_2311_05248.irreducibility_not_irreducible`)**: exhibits a 5-vertex weakly connected DAG (`Papers.arxiv_2311_05248.d5Digraph`, `isCondProbTableFamily_d5BoolCPT`) where splitting `nullWalkPoint` reaches a 2-module state `s_split` with `dirGraph = ⊥` and `randomWalkPMF s_split = PMF.pure s_split`, from which `nullWalkPoint` has transition probability `0` for all `n : ℕ`, refuting `ProbabilityTheory.Kernel.IsIrreducible MeasureTheory.Measure.count κ`.

See [Formalization Notes](#formalization-notes) for the full analysis and boundary repairs on Definition 6.

Downstream results not formalized (depend on refuted Proposition 6): None.

## Module Architecture

- `Papers/arxiv-2311.05248.lean` — Root umbrella importing all 12 modules.
- [Modules.lean](Papers/arxiv_2311_05248/Modules.lean) — Definition 1 (`moduleVertices`), Proposition 1 (`moduleVertices_biUnion_parts`), Definition 2 (`undirectedModuleGraph`), Definition 3 (`IsDirectedModuleGraph`), and parameter classifications (`sharedParams`, `uniqueParams`, `isolatedParams`).
- [Decisions.lean](Papers/arxiv_2311_05248/Decisions.lean) — Topological parameter-module ranking (`paramModuleAt`, topological-order invariance `paramModuleAt_eq_of_isTopologicalOrdering`), Definition 4 (`ParamDecision`, `DecisionSet`), and Algorithm 1 enumeration proposition (`card_decisionPartitions`, `card_decisionsWithPartition`, `card_paramDecision`, `card_decisionSet`).
- [CutPosterior.lean](Papers/arxiv_2311_05248/CutPosterior.lean) — DAG topological ordering lemma (`dag_iff_exists_isTopologicalOrdering`), Algorithm 2 partitions (`moduleUpdateSet`, `moduleTildeSet`, `moduleCondSet`, `condSourceModule_adj`), update terms and probabilistic tilde-cut posterior density (`moduleCondDensity`, `sum_moduleCondDensity_eq_one`, `tildeCutPosteriorDensity`, recovery of exact Bayesian posterior on `Finpartition.indiscrete`), Proposition 3 (`cutPosteriorFactors_surjective`), and Proposition 4 (`cutPosteriorFactors_injective`).
- [ToyExample.lean](Papers/arxiv_2311_05248/ToyExample.lean) — Section 4 running example (`main.tex:251-286`, Figures 1–3): both literal Figure 1 (`toyDigraphFig1`, `9` decision sets) and the Figure 2 Panel B / equations `(3)`–`(4)` model (`toyDigraphPanelB`, `3` decision sets), `toyPartition`, `toyDirectedModuleGraph`, and `toyOrdering`.
- [ToyDecisions.lean](Papers/arxiv_2311_05248/ToyDecisions.lean) — Parameter 3 decisions (`toyParamDecisionPi1`, `toyParamDecisionPi2`, `toyParamDecisionThird`), Figure 4 bipartite graph property (`no_edge_within_updateVerts_fin2`), and sharpness of Proposition 4 (`cutPosteriorFactors_injective_toyDigraphPanelB` even though `M_Red ∩ \doubleunderline{\Theta} = ∅`).
- [ToyPosteriors.lean](Papers/arxiv_2311_05248/ToyPosteriors.lean) — Closed-form verification of Section 4 equations `(3)` and `(4)` (`tildeCutPosteriorDensity_toyPi1_eq`, `tildeCutPosteriorDensity_toyPi2_eq`) and explicit separating Boolean CPT family (`tildeCutPosteriorDensity_toyPi1_ne_toyPi2`, evaluating to `3/10 ≠ 1/10`).
- [ThreeModuleRegression.lean](Papers/arxiv_2311_05248/ThreeModuleRegression.lean) — 3-module tilde-conditioning regression witness on a 5-vertex DAG (`threeModDigraph`, `threeModDecisionSet`, `isCondProbTableFamily_threeModCPT`) verifying cross-module tilde-copy lookup and exact normalization (`threeMod_condDensity_B2_sum_eq_one`, `threeMod_tildeCutPosterior_sum_eq_one`).
- [RandomWalkStep1.lean](Papers/arxiv_2311_05248/RandomWalkStep1.lean) — `CutWalkPoint`, `nullWalkPoint`, Lemma 2 (`decisionmutuallyconnected`), repaired Definition 6 Step 1 moves (`step1a1MoveToT`, `step1a1Rewire`, `step1a2MoveToC`, `step1bChangeKeepIdx`), and counterexamples for literal Step 1(a)(ii).
- [RandomWalkMerge.lean](Papers/arxiv_2311_05248/RandomWalkMerge.lean) — Definition 6 Step 2(a) module merging (`mergePartition`, `contractDigraph`, `mergeParamDecision`, `mergeCutWalkPoint`), rank adjacency/preservation lemmas, `keepIdx` counterexample, and merge well-definedness (`decisionwelldefined_merge`).
- [RandomWalk.lean](Papers/arxiv_2311_05248/RandomWalk.lean) — Definition 6 Step 2(b) module splitting (`splitPartition`, `splitDigraph`, `splitParamDecision`, `splitCutWalkPoint`), rank adjacency/preservation lemmas, counterexamples for literal Step 2(b)(1)(b), and full Proposition 5 (`decisionwelldefined`).
- [RandomWalkKernel.lean](Papers/arxiv_2311_05248/RandomWalkKernel.lean) — Full discrete-time Markov kernel `randomWalkKernel` of Definition 6 via `PMF` and `ProbabilityTheory.Kernel.ofPMF`, order-preservation predicates (`MergePreservesOrder`, `SplitPreservesOrder`), explicit non-vacuity witness (`defaultWalkParams`), and scoped measurability/countability instances (`cutWalkPointMeasurableSpace`, `cutWalkPointCountable`).
- [IrreducibilityDisproof.lean](Papers/arxiv_2311_05248/IrreducibilityDisproof.lean) — Standard-Lean-axioms formal disproofs of Proposition 6 (`irreducibility_not_irreducible` on `d5Digraph`, `irreducibility_step_reversibility_false` and `d6_standing_hypotheses` on `d6Digraph`).

## Source Correspondence

| Source Location (`main.tex`, `arXiv:2311.05248v1`) | Lean Declaration(s) in `Papers.arxiv_2311_05248` | Status |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:125-131`) | `moduleVertices`, `mem_moduleVertices_iff_mem_or_adj_reachableAvoiding` | Formalized |
| Proposition 1 (`main.tex:135-140`) | `moduleVertices_union`, `moduleVertices_biUnion_parts`, `moduleVerticesFinset_sup_parts` | Formalized |
| Definition 2 (`main.tex:148-150`) | `undirectedModuleGraph` | Formalized |
| Definition 3 (`main.tex:153-155`) | `IsDirectedModuleGraph`, `exists_isDirectedModuleGraph` | Formalized |
| Definition 4 (`main.tex:164-173`) | `paramModuleAt`, `paramModuleRank`, `paramModuleAt_eq_of_isTopologicalOrdering`, `ParamDecision`, `DecisionSet` | Formalized |
| Algorithm 1 Proposition (`main.tex:185-191`) | `card_decisionPartitions`, `card_decisionsWithPartition`, `card_paramDecision`, `card_decisionSet` | Formalized |
| DAG Topological Lemma (`main.tex:197-199`) | `dag_iff_exists_isTopologicalOrdering` | Formalized |
| Definition 5 / Algorithm 2 (`main.tex:201-234`) | `moduleUpdateSet`, `moduleTildeSet`, `moduleCondSet`, `condSourceModule_adj`, `moduleUpdateTerm`, `cutPosteriorFactors`, `moduleCondDensity`, `sum_moduleCondDensity_eq_one`, `tildeCutPosteriorDensity`, `tildeCutPosterior_indiscrete_eq_bayesian`, `threeMod_condDensity_B2_sum_eq_one`, `threeMod_tildeCutPosterior_sum_eq_one` | Formalized |
| Proposition 3 (`main.tex:237-239`) | `cutPosteriorFactors_surjective` | Formalized |
| Proposition 4 (`main.tex:245-248`) | `cutPosteriorFactors_injective`, `cutPosteriorFactors_injective_toyDigraphPanelB` | Formalized |
| Section 4 Example (`main.tex:251-305`, Figs 1–4, eqs `(3)`–`(4)`) | `toyDigraphFig1`, `toyDigraphPanelB`, `toyDirectedModuleGraph`, `toyDecisionSetPi1`, `toyDecisionSetPi2`, `tildeCutPosteriorDensity_toyPi1_eq`, `tildeCutPosteriorDensity_toyPi2_eq`, `tildeCutPosteriorDensity_toyPi1_ne_toyPi2` | Formalized (with note on `ϕ → X` & Fig 4B) |
| Definition 6 (`main.tex:350-388`) | `defaultWalkParams`, `MergePreservesOrder`, `SplitPreservesOrder`, `step1a1MoveToT`, `step1a1Rewire`, `step1a2MoveToC`, `step1bChangeKeepIdx`, `mergeCutWalkPoint`, `splitCutWalkPoint`, `randomWalkPMF`, `randomWalkKernel` | Formalized with boundary repairs |
| Lemma 2 (`main.tex:394-396`) | `undirectedModuleGraph_isClique_moduleSetOfParam`, `decisionmutuallyconnected` | Formalized |
| Proposition 5 (`main.tex:399-401, 417-418`) | `decisionwelldefined_merge`, `decisionwelldefined_split`, `decisionwelldefined` | Formalized (under boundary repairs) |
| Proposition 6 (`main.tex:403-405, 420-430`) | `irreducibility_not_irreducible`, `irreducibility_step_reversibility_false` | **Refuted** (formal disproofs; see [Formalization Notes](#formalization-notes)) |

## Formalization Notes

This document records mathematical discrepancies identified during Lean 4 formalization of Tianjin Li, *A General Space of Belief Updates for Model Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`, `main.tex`). All disproofs and counterexamples below are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2311_05248`.

---

### Refuted Result

### Proposition 6 (`main.tex:403-405`, justified `main.tex:420-430`, `arXiv:2311.05248v1`)

> *"Each step in the walks defined is reversible. Thus, the random walk is irreducible."*

Both assertions—step-level/Markov reversibility and irreducibility of the Definition 6 random walk `randomWalkKernel`—are irreparably false under all standing assumptions of the paper:

1. **Reversibility fails even on weakly connected DAGs satisfying Proposition 4's hypothesis for every partition and with `Θ_S = ∅` (`IrreducibilityDisproof.lean`)**:
   - In Definition 6 Step 2(b), splitting a block `K` into `K₁ ∪ K₂` requires only a partition of core data nodes `X_k^*` and can produce sub-modules `M_i, M_j` with `M_i ∩ M_j = ∅`, hence **no edge** between `M_i` and `M_j` in `G_M'`. In contrast, Step 2(a) (`main.tex:369`) can only merge pairs of modules joined by an edge in `G_M`. Consequently, a Step 2(b) split into disjoint modules has **no** single-step reverse Step 2(a) merge.
   - **Verified counterexample (`Papers.arxiv_2311_05248.irreducibility_step_reversibility_false`)**: On the 6-vertex weakly connected DAG `d6Digraph` (`0 → 2`, `1 → 3`, `2 → 4`, `3 → 4`, `4 → 5`, data nodes `d6DataNodes = {2, 3, 5}`) with positive Boolean CPT family `d6BoolCPT` (`isCondProbTableFamily_d6BoolCPT`), `d6_standing_hypotheses` proves that **every** partition `P` satisfies `isolatedParams = ∅`, `(undirectedModuleGraph d6Digraph d6DataNodes P).Connected`, `sharedParams = ∅` on finer splits, and `∃ θ ∈ \doubleunderline{\Theta}` inside every module (so Proposition 4's hypothesis holds everywhere). Starting from the 2-module state `s₁` on `P₁ = {{2, 3}, {5}}`, Step 2(b) splits `{2, 3}` into `{2}` and `{3}` to reach `s₂` with `0 < κ s₁ {s₂}`, whereas `moduleVertices {2} = {0, 2}` and `moduleVertices {3} = {1, 3}` are disjoint so `κ s₂ {s₁} = 0`. Hence 1-step reversibility fails, and `¬ κ.IsReversible π` for every measure `π` with `0 < π {s₁}`.

2. **Irreducibility fails (`IrreducibilityDisproof.lean`)**:
   - The justification in `main.tex:428-430` relies on merging back to the 1-module `nullWalkPoint` (`main.tex:427`) and then reversing steps via reversibility. Even reachability from `s` back to `nullWalkPoint` fails when a split isolates a collider parameter into `Θ_S` (which is explicitly in scope in Definition 5 / `main.tex:223-226` and `main.tex:428`).
   - **Verified counterexample (`Papers.arxiv_2311_05248.irreducibility_not_irreducible`)**: On the 5-vertex weakly connected DAG `d5Digraph` (`0 → 2`, `1 → 3`, `2 → 4`, `3 → 4`, `d5DataNodes = {2, 3}`) with `d5BoolCPT` (`isCondProbTableFamily_d5BoolCPT`), splitting `nullWalkPoint` moves with `0 < κ nullWalkPoint {s_split}` to a 2-module state `s_split` with `P' = {{2}, {3}}`, `dirGraph = ⊥`, `sharedParams = ∅`, and singleton blocks (`|B| ≤ 1`). Every substep of `randomWalkPMF` maps `s_split` to `PMF.pure s_split`, so `((κ ^ n) s_split {nullWalkPoint}) = 0` for all `n : ℕ` (`¬ κ.Reaches s_split nullWalkPoint`) and `¬ Kernel.IsIrreducible Measure.count κ`.

Downstream results omitted (depend on refuted Proposition 6): None.

---

### Repairable Discrepancies & Minor Notation Notes

1. **Definition 6, Step 1(a)(ii) (`main.tex:363`) — Missing `i ≠ 0` (`v_i ≠ v₁`) and `i ≠ x_θ` (`v_i ≠ v_{x_θ}`) guards**:
   - The literal text instructs sampling any `v_i ∈ T_θ` with degree `0` and moving it to `C_θ` with a neighbor `v_j ∈ T_θ`, `j < i`.
   - `Papers.arxiv_2311_05248.step1a2_literal_counterexample_zero` and `Papers.arxiv_2311_05248.step1a2_literal_counterexample_keepIdx` prove that moving `v₁` (`0`) violates `0 ∈ T_θ'` (and admits no `k < 0`), while moving `v_{x_θ}` (`d.keepIdx`) violates `x_θ ∈ T_θ'`.
   - **Repair**: `step1a2MoveToC` and `step1ThetaPMF` require `i ≠ 0 ∧ i ≠ d.keepIdx`, preserving `ParamDecision` validity.

2. **Definition 6, Step 2(a) (`main.tex:371-375`) — Unshifted `x_θ` (`keepIdx`) across vertex contraction**:
   - Step 2(a) describes how `D_θ` updates in cases `(i)`–`(iii)` and concludes *"Keeping other decisions the same"*, without updating `x_θ` when module indices shift down by `1` or when Case `(iii)` removes a `C`-vertex whose partner in `T_θ` holds `x_θ`.
   - `Papers.arxiv_2311_05248.step2a_literal_keepIdx_counterexample` proves that an unshifted `keepIdx` can fall out of `Fin (m - 1)` bounds (and miss `updateVerts`).
   - **Repair**: `mergeParamDecision` maps `d.keepIdx` through `contractIdx`, enabling the verified proof of `decisionwelldefined_merge` (Proposition 5).

3. **Definition 6, Step 2(b)(1)(b) (`main.tex:381`) — Missing rank ordering `S'(M_i) < S'(M_j)` and parent-index bound, plus unshifted `x_θ`**:
   - Step 2(b)(1)(b) puts `M_i ∈ T_θ'`, `M_j ∈ C_θ'`, and picks `M_j`'s neighbor randomly without enforcing `S'(M_i) < S'(M_j)` or choosing a neighbor in `T_θ'` with strictly smaller rank than `M_j`, and without shifting `x_θ` across the inserted vertex.
   - `Papers.arxiv_2311_05248.step2b_literal_counterexample_zero` and `Papers.arxiv_2311_05248.step2b_literal_counterexample_neighbor` prove that placing `0` (`v₁`) in `C_θ'` or wiring a vertex to a higher-index neighbor violates Definition 4(2)–(3).
   - **Repair**: `splitParamDecision` orders `(first, second)` by rank in `S'`, places `first ∈ T_θ'` and `second ∈ C_θ'` with `parent1b ∈ T_θ'` satisfying `parent1b < r + 1`, and shifts `keepIdx` via `splitShift`, enabling the verified proof of `decisionwelldefined_split` and `decisionwelldefined`.

4. **Section 4 Running Example Figures vs. Equations `(3)`–`(4)` (`main.tex:253-305`, `images/example_1*.png`)**:
   - **Figures 1 & 2 (`example_1.png`, `example_1.1.png`)**: The network diagram includes the directed edge `ϕ → X`, under which Definition 1 puts `ϕ` in both the Red and Green modules (`sharedParams = {θ, ϕ}`, `card_decisionSet_toyDigraphFig1 = 9`). In contrast, the Red outline `{W, θ, X}` in Figure 2 Panel B and equations `(3)`–`(4)` (`main.tex:294-295`) omit `ϕ → X` so only `θ` is shared (`card_decisionSet_toyDigraphPanelB = 3`). Both DAGs (`toyDigraphFig1` and `toyDigraphPanelB`) are formalized cleanly in `ToyExample.lean`, `ToyDecisions.lean`, and `ToyPosteriors.lean`.
   - **Figure 4 Panel B (`example_1.3.png`)**: Draws a visual line connecting the two `'Update'` vertices of `θ` in `π₂`; `Papers.arxiv_2311_05248.no_edge_within_updateVerts_fin2` proves no bipartite `ParamDecision 2` graph has an edge inside `T_θ`.

5. **Minor typographical slips (`main.tex:167`, `main.tex:238`, `main.tex:408`)**:
   - `main.tex:167` prints `V(D_θ) = (v_1, v_2, ..., v_{|M|})` in Definition 4, where context (`1 ≤ x_θ ≤ |M_θ|` and `2^{|M_θ|-1}`) clearly intends `|M_θ|`.
   - `main.tex:238` (Proposition 3) and `main.tex:408` refer to *"Algorithm 4"*, which from `main.tex:201-232` refers to Algorithm 2.
