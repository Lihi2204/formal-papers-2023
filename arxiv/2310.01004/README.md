# The Recursive Arrival Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Webster, *"The Recursive Arrival Problem"*, EPTCS 390, 2023,
pp. 168–184 (`arXiv:2310.01004`, DOI `10.4204/EPTCS.390.11`).

## Source & Attribution

- **Title**: *The Recursive Arrival Problem*
- **Author(s)**: Thomas Webster
- **Copyright**: Copyright © 2023 Thomas Webster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.01004 (`arXiv:2310.01004v1`); DOI: https://doi.org/10.4204/EPTCS.390.11; EPTCS 390, 2023, pp. 168-184
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Recursive Arrival generalizes Dohrau, Gärtner, Kohler, Matoušek, and Welzl's zero-player switching
game *Arrival* to tuples of finite switch-graph components `G = (G¹, …, Gᵏ)` capable of mutually
recursive box invocations under local switch semantics (where each recursive invocation enters its
callee component with all switches reset to `q⁰`, and returns its caller's saved switch state upon
exit). Using the multi-tape Turing-machine and Boolean-circuit complexity framework of
`CslibFrontier` (`P`, `NP`, `coNP`, `UP`, `coUP`, `FNP`, `TFNP`, `PLS`, `PPAD`, `EOPL`, `SOPL`,
`ComputableInLogSpace`, `ComputableInPolyTime`, `MonotoneCircuitValue`) together with reusable
`PaperLib` modules for finite switch graphs (`PaperLib.Combinatorics.Digraph.SwitchGraph`),
unambiguous polynomial-time witness schemes (`PaperLib.Computability.Complexity.UnambiguousTime`),
and the class `UEOPL` (`PaperLib.Computability.Complexity.UniqueEOPL`), this package formalizes
every definition, proposition, lemma, and theorem of `arXiv:2310.01004`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2310_01004.Defs` | General multi-entry recursive switch graphs, single-entry `RecArrivalGraph` (**Definition 2.6**), call stacks, local semantics `step`/`compRun`/`mainRun`, context-freeness of sub-calls (`compRun_decompose`), and **Lemma 2.7** (`rec_depth_bound`) |
| `Papers.arxiv_2310_01004.SwitchGraph` | Section 2 standard switch graphs, `SimArrival`, **Proposition 2.3** (`sim_switch_flow_witness`), **Proposition 2.4** (`sim_run_like_ver`, `computableInPolyTime_checkSimRunLikeLue`), **Proposition 2.5** (`sim_last_used_edge_well_def`, `computableInPolyTime_computeSimLue`), and `sim_last_used_edge_well_def_zero_counterexample` |
| `Papers.arxiv_2310_01004.CompSwitchingFlow` | Component edge sets `E_l`, `F_{b,l}`, `F_l`, flow vectors `ℱ_l`/`ℱ`/`ℱ^N`, `Val(X)`, `CC(X, l)`, component switching flows, unique current vertex `d^l_x`, Box Condition equivalence (`boxUnique_iff_exists_except_zero`), and component last-used-edge graphs `G*_{l, x^l}` |
| `Papers.arxiv_2310_01004.RecSwitchingFlow` | Recursive switching flows `ℛ` (`IsRecSwitchingFlow`), `K_X`, `J_X`, call graphs `C^Pen_X` and `C^Com_X`, run-like recursive switching flows `𝒳` (`IsRunLikeRSF`), and **Lemma 4.1** (`unique_inc_rsf`) |
| `Papers.arxiv_2310_01004.SwitchingFlow` | **Lemma 4.2** (`unique_dec_rsf`, unique decrement on non-zero `X ∈ 𝒳`), uniqueness of `X ∈ 𝒳` for each total flow `Val(X)` (`isRunLikeRSF_eq_of_flowVal_eq`), Figure 3 example (`fig3_rsf_does_not_certify_termination`), and empty-exit Box Condition witness (`empty_exit_box_condition_witness`) |
| `Papers.arxiv_2310_01004.RunProfile` | Computable increment/decrement maps `computeIncPair`/`computeDecPair`, line enumeration `recFlowLine`, first-entry/exit times `S_l`/`T_l`, and recursive run profiles `Run(G, t)` (`recRunProfile`) |
| `Papers.arxiv_2310_01004.RunLikeFlow` | Milestone synchronization and exact run-profile characterization `X ∈ 𝒳 ↔ ∃ t, X = Run(G, t)` (`isRunLikeRSF_iff_exists_recRunProfile`) |
| `Papers.arxiv_2310_01004.FinishedFlow` | State-space pigeonhole bound, overflowing/just-overflowing/post-overflowing/finished flows, `not_isOverflowing_of_isLassoedRSF`, unique finished run-like flow (`existsUnique_finished_runLikeRSF`), termination certification, `Adv`/`Prev`/`Val` local-search laws, and `literal_justOverflowing_counterexample` |
| `Papers.arxiv_2310_01004.Encoding` | Concrete `RecArrivalGraphInstance` (`encRecArrivalGraph`, no `Ex_1 ≠ ∅` restriction), `RecursiveArrivalInstance` (`encRecursiveArrival`), `RecursiveArrival`, `TwoExitRecursiveArrival`, fixed-width flow bit-encoding on `ℱ^N`, polynomial bit-width bound, and `SearchRecursiveArrival` |
| `Papers.arxiv_2310_01004.PHardness` | Section 3 zero-workspace logspace transducer reduction `mcvpToRecArrival` from `MonotoneCircuitValue`, **Theorem 3.1** (`twoExitRecursiveArrival_logSpaceHard`, `twoExitRecursiveArrival_polyTimeHard`, `recursiveArrival_logSpaceHard`, `recursiveArrival_polyTimeHard`) |
| `Papers.arxiv_2310_01004.FlowCheck`, `FlowCheckSpec`, `FlowCheckPoly` | Executable verification and `Adv`/`Prev`/`Val` on packed flow bitstrings, exact semantic equivalence proofs, and `ComputableInPolyTime` certificates |
| `Papers.arxiv_2310_01004.Complexity` | **Theorem 4.3** (`recursiveArrival_mem_UP_inter_coUP`, `recursiveArrival_mem_NP_inter_coNP`), **Theorem 4.4** (`searchRecursiveArrival_mem_UEOPL`, `searchRecursiveArrival_searchReducible_UniqueEOPL`, plus `EOPL`, `PLS ∩ PPAD`, `SOPL`, `TFNP` corollaries), and unconditional non-vacuity witnesses (`recursiveArrival_nonvacuity`, `emptyExitGraph_nonvacuity`) |

## Main Results Correspondence

| Source Label | Description | Lean Declaration |
| :--- | :--- | :--- |
| `def:sim:arrival-graph`, `def:sim:edge-switching-flow`, `prob:sim:arrival` | Switch graphs, switching flows, and non-recursive `Arrival` | `PaperLib.SwitchGraph`, `Papers.arxiv_2310_01004.SimArrival` |
| Proposition 2.3 (`thm:sim:switch-flow-witness`) | Bounded run-like switching-flow certificates for termination and non-termination | `PaperLib.SwitchGraph.terminatesAt_iff_exists_bounded_runLike`, `PaperLib.SwitchGraph.not_terminates_iff_exists_overflow_runLike`, `Papers.arxiv_2310_01004.sim_switch_flow_witness` |
| Proposition 2.4 (`sim:run-like-ver`) | Last-used-edge characterization of run-like switching flows and polynomial-time decidability | `PaperLib.SwitchGraph.existsUnique_runProfile_eq_iff`, `Papers.arxiv_2310_01004.sim_run_like_ver`, `Papers.arxiv_2310_01004.computableInPolyTime_checkSimRunLikeLue` |
| Proposition 2.5 (`sim:last-used-edge-well-def`) | Unique last-used incoming edge and polynomial-time extraction (`1 ≤ t`) | `PaperLib.SwitchGraph.lastUsedEdge_spec`, `Papers.arxiv_2310_01004.sim_last_used_edge_well_def`, `Papers.arxiv_2310_01004.computableInPolyTime_computeSimLue` |
| Definition 2.6 (`def:rec:rec-arrival-graph`), `prob:loc:gen-local-term-refined` | Recursive switch graphs, local semantics, `Recursive Arrival`, and `2-exit Recursive Arrival` | `Papers.arxiv_2310_01004.GenRecArrivalGraph`, `Papers.arxiv_2310_01004.RecArrivalGraph`, `Papers.arxiv_2310_01004.RecursiveArrival`, `Papers.arxiv_2310_01004.TwoExitRecursiveArrival` |
| Lemma 2.7 (`cor:loc:rec-depth-bound`) | Runs reaching call-stack depth `|β| ≥ k` do not terminate | `Papers.arxiv_2310_01004.RecArrivalGraph.rec_depth_bound` |
| Theorem 3.1 (`thm:loc:2ex-phard`) | `2-exit Recursive Arrival` (and `Recursive Arrival`) is `P`-hard under logspace and poly-time reductions | `Papers.arxiv_2310_01004.twoExitRecursiveArrival_logSpaceHard`, `Papers.arxiv_2310_01004.twoExitRecursiveArrival_polyTimeHard`, `Papers.arxiv_2310_01004.recursiveArrival_logSpaceHard`, `Papers.arxiv_2310_01004.recursiveArrival_polyTimeHard` |
| Section 4 (`local-rec-arrival.tex:149-289`) | Component/recursive switching flows `ℛ`, Fig. 3 example, run-like flows `𝒳`, and `X ∈ 𝒳 ↔ ∃ t, X = Run(G, t)` | `Papers.arxiv_2310_01004.RecArrivalGraph.IsCompSwitchingFlowTo`, `Papers.arxiv_2310_01004.RecArrivalGraph.IsRecSwitchingFlow`, `Papers.arxiv_2310_01004.RecArrivalGraph.fig3_rsf_does_not_certify_termination`, `Papers.arxiv_2310_01004.RecArrivalGraph.IsRunLikeRSF`, `Papers.arxiv_2310_01004.RecArrivalGraph.isRunLikeRSF_iff_exists_recRunProfile` |
| Lemma 4.1 (`lem:unique-inc-rsf`) | Unique edge increment `X + U_{i,e} ∈ 𝒳` iff `X` is neither complete nor lassoed | `Papers.arxiv_2310_01004.RecArrivalGraph.unique_inc_rsf` |
| Lemma 4.2 (`lem:unique-dec-rsf`) | Unique edge decrement `X - U_{i,e} ∈ 𝒳` for every non-zero `X ∈ 𝒳` | `Papers.arxiv_2310_01004.RecArrivalGraph.unique_dec_rsf` |
| Theorem 4.3 (`thm:ra-in-np-conp`) | `Recursive Arrival` (and `2-exit Recursive Arrival`) in `UP ∩ coUP ⊆ NP ∩ coNP` | `Papers.arxiv_2310_01004.recursiveArrival_mem_UP_inter_coUP`, `Papers.arxiv_2310_01004.recursiveArrival_mem_NP_inter_coNP`, `Papers.arxiv_2310_01004.twoExitRecursiveArrival_mem_UP_inter_coUP`, `Papers.arxiv_2310_01004.twoExitRecursiveArrival_mem_NP_inter_coNP` |
| `prob:search-recursive-arrival` | Total search problem `Search Recursive Arrival` on `RecArrivalGraphInstance` (`encRecArrivalGraph`, allowing `Ex_1 = ∅`) with unique finished flow witness | `Papers.arxiv_2310_01004.SearchRecursiveArrival`, `Papers.arxiv_2310_01004.searchRecursiveArrival_existsUnique`, `Papers.arxiv_2310_01004.emptyExitGraph_nonvacuity` |
| Theorem 4.4 (`srecarrivalinueopl`) | `Search Recursive Arrival ∈ UEOPL` (and hence `EOPL`, `PLS ∩ PPAD`, `SOPL`, `TFNP`) | `Papers.arxiv_2310_01004.searchRecursiveArrival_mem_UEOPL`, `Papers.arxiv_2310_01004.searchRecursiveArrival_searchReducible_UniqueEOPL`, `Papers.arxiv_2310_01004.searchRecursiveArrival_mem_EOPL`, `Papers.arxiv_2310_01004.searchRecursiveArrival_mem_PLS_inter_PPAD`, `Papers.arxiv_2310_01004.searchRecursiveArrival_mem_SOPL`, `Papers.arxiv_2310_01004.searchRecursiveArrival_mem_TFNP` |

## Formalization Notes

1. **Last-used-edge characterization of `just-overflowing` and `post-overflowing` flows
   (`local-rec-arrival.tex:336-345`, `arXiv:2310.01004`).** Lines 340–345 define a non-complete
   run-like flow `X ∈ 𝒳` to be *just-overflowing* when there exists a unique `(i, e')` with
   `x^i_{e'} = 2^{p(|V_i|)} + 1` and `e'` is an incoming edge to `d^i_X` (and *post-overflowing*
   when some coordinate exceeds `2^{p(|V_l|)} + 1` or equals `2^{p(|V_l|)} + 1` on an edge not
   incoming to `d^l_X`), without requiring `(i, e')` to be the unique last-used decrement edge of
   Lemma 4.2 (i.e., `X - U_{i, e'}` non-overflowing). Even when all other coordinates are at most
   `2^{p(|V_l|)}`, if the run transitions from a unique first overflowing step `X₁ = Run(G, t₁)`
   (ending at `d^i_{X₁} = v`) through edges below `2^{p(|V_i|)}` and later re-enters `v` via a
   *different* incoming edge, the resulting flow `X₂ = Run(G, t₂) ≠ X₁` still has `(i, e')` as its
   unique coordinate equal to `2^{p(|V_i|)} + 1` with `e'` incoming to `d^i_{X₂} = v`, so under
   the literal predicate `X₂` is classified as just-overflowing rather than post-overflowing
   (yielding two distinct finished flows in `𝒳 ∩ ℱ^N` and `Adv(Prev(X₂)) = Prev(X₂) ≠ X₂`, a
   spurious `(UV2)` start of line). Theorem
   `Papers.arxiv_2310_01004.RecArrivalGraph.literal_justOverflowing_counterexample` verifies this
   on an explicit 5-node 1-component instance for every function `p : ℕ → ℕ`. Requiring `(i, e')` to
   be the Lemma 4.2 decrement edge (equivalently `¬IsOverflowing (X - U_{i, e'})`, see
   `RecArrivalGraph.IsJustOverflowing` and
   `RecArrivalGraph.IsRunLikeRSF.isJustOverflowing_iff_decEdge`) remains directly polynomial-time
   checkable and makes both uniqueness of the finished flow (`existsUnique_finished_runLikeRSF`) and
   all requirements of Theorems 4.3 and 4.4 hold in full. Furthermore,
   `RecArrivalGraph.IsRunLikeRSF.not_isOverflowing_of_isLassoedRSF` proves that every lassoed
   run-like flow is automatically non-overflowing, so `RecArrivalGraph.IsFinishedRSF` matches the
   complete and lassoed branches of `local-rec-arrival.tex:336-343` without extra conditions.

2. **Box Condition on boxes calling empty-exit components (`local-rec-arrival.tex:165, 182`,
   `arXiv:2310.01004`).** When a box `b ∈ B_l` calls a component with `Ex_{Y_l(b)} = ∅`, the summary
   edge set `F_{b, l}` is empty, so the prose formulation *"at most one of the edges in `F_{b, l}` is
   used"* (`local-rec-arrival.tex:182`, formalized as `IsCompSwitchingFlowTo.boxUnique`) holds,
   whereas the existential display `∃ e' ∈ F_{b, l}, ∀ e ∈ F_{b, l} \ {e'}, x_e = 0`
   (`local-rec-arrival.tex:165`) is uninhabited (`RecArrivalGraph.empty_exit_box_condition_witness`);
   whenever `Ex_{Y_l(b)}` is nonempty, the two statements are equivalent
   (`RecArrivalGraph.boxUnique_iff_exists_except_zero`).

3. **Explicit `1 ≤ t` guard in Proposition 2.5 (`sim:last-used-edge-well-def`,
   `arrival-introduction.tex:83-91`, `arXiv:2310.01004`).** Lines 83–91 state that for any
   `t ∈ ℕ` with run profile `x = run(o, t)`, `G*_x` identifies the unique edge `(v_{t-1}, v_t)`
   traversed at step `t`. When `t = 0`, `v_{t-1}` does not exist and `E*_{run(o, 0)} = ∅`, so
   neither disjunct of Proposition 2.5 holds (`sim_last_used_edge_well_def_zero_counterexample`);
   `sim_last_used_edge_well_def` therefore makes the implicitly intended assumption `1 ≤ t` explicit.
