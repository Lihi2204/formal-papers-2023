# Formalization of *An Improved Exact Algorithm for Knot-Free Vertex Deletion* (`arXiv:2303.10866`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Improved Exact Algorithm for Knot-Free Vertex Deletion*
- **Author(s)**: Ajaykrishnan E S, Soumen Maity, Abhishek Sahu, Saket Saurabh
- **Copyright**: Copyright © 2023 Ajaykrishnan E S, Soumen Maity, Abhishek Sahu, Saket Saurabh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10866 (`arXiv:2303.10866v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, reduction rules, auxiliary propositions, subroutine correctness lemmas, branching-vector analyses, computable branching algorithm `KFVD`, upper bounds, and disjoint-triangles lower bounds of `arXiv:2303.10866` (`main.tex`) in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2303_10866`.

The formalization builds on Mathlib's `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`) for finite loopless directed graphs (`Std.Irrefl D.Adj`) and reuses `Cslib.BranchingVector.charSum` (`CslibFrontier.Foundations.Data.BranchingVector`) for the Measure & Conquer characteristic-sum certificates.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2303_10866.lean` | Root entry point re-exporting all submodules and combined Theorems 1–2 |
| `Papers/arxiv_2303_10866/Defs.lean` | Induced subgraphs, knots, KFVD sets, Definitions 1–2, `R⁻`/`R`/`R⁺`, `ψ`, `𝒮ₓ`, `𝒞ₓ`, Algorithm 1 (`update`) |
| `Papers/arxiv_2303_10866/Auxiliary.lean` | Proposition 1, Corollary 1, Reduction Rules 1–3, Propositions 2–3, Corollary 2, exact potential-drop identities |
| `Papers/arxiv_2303_10866/Subroutines.lean` | Lemmas 1–5, sharp 2-cycle classification for Lemma 2, sequential dominance pruning `pruneDominated` for Lemma 4 |
| `Papers/arxiv_2303_10866/BranchingBounds.lean` | Measure & Conquer `Cslib.BranchingVector.charSum` bounds for Subroutines 1–4 at `1.098267` (`1.098267^4 ≤ 1.4549`) |
| `Papers/arxiv_2303_10866/Reduction.lean` | Exhaustive RR2/RR3 reduction `reduceRR23`, `KFVDResult` combinators, selection helpers, and Measure & Conquer list bounds |
| `Papers/arxiv_2303_10866/Algorithm.lean` | Computable Algorithm 2 (`kfvdAlgo`), soundness, completeness, and Measure & Conquer search-tree complexity induction |
| `Papers/arxiv_2303_10866/UpperBounds.lean` | Headline `O*(1.4549^n)` upper bound (`Theorem 3`) and order-independent `1.4549^n` enumeration bound (`Theorem 5`) |
| `Papers/arxiv_2303_10866/LowerBounds.lean` | Disjoint-triangles family `disjointTriangles k` proving exact `3^k ≥ 1.4422^(3k)` bounds (`Theorem 4` and `Theorem 6`) |
| `Papers/arxiv_2303_10866/Counterexamples.lean` | Compiling counterexamples for the notes below and a joint non-vacuity witness (`nonvacuity_witness_main_theorems`) |

## Mapping of Paper Results

| Source item (`main.tex`) | Lean 4 declaration(s) in `Papers.arxiv_2303_10866` |
| :--- | :--- |
| Theorem 1 (`main.tex:100-102`) | `theorem1_exact_algorithm_bounds` |
| Theorem 2 (`main.tex:104-106`) | `theorem2_minimal_kfvd_bounds` |
| Proposition 1 (`prop:1`, `main.tex:129-131`) | `isKnotFreeIn_iff_forall_reaches_sink`, `isKnotFree_iff_forall_reaches_sink` |
| Corollary 1 (`cor1`, `main.tex:133-135`) | `outNbrsSet_sinksIn_eq_of_isMinimalKFVDIn`, `cor1_outNbrsSet_sinks_eq` |
| Definition 1 (`main.tex:142-144`) | `phiVal`, `phiSet`, `phi4Val`, `phi4`, `phiSet_eq_phi4_div_four` |
| Definition 2 (`main.tex:146-148`) | `IsFeasible`, `IsMinimalFeasible`, `IsOptimalFeasible`, `kfvdOpt` |
| Algorithm 1 (`helper1`, `main.tex:154-173`) | `updateSink`, `updateNonSinks`, `updateInstance` |
| Reduction Rule 1 (`rr1`, `main.tex:176-178`) | `rr1_feasible_eq_univ`, `rr1_kfvdOpt_empty` |
| Reduction Rule 2 (`rr2`, `main.tex:180-182`) | `rr2_isMinimalKFVDIn_iff`, `rr2_isOptimalKFVDIn_iff`, `rr2_isPlainMinimalWithSinksIn_imp`, `rr2_kfvdOpt_eq_of_mem_U` |
| Reduction Rule 3 (`rr3`, `main.tex:184-186`) | `rr3_isMinimalKFVDIn_iff`, `rr3_isOptimalKFVDIn_iff`, `rr3_isPlainMinimalWithSinksIn_imp`, `rr3_kfvdOpt_eq_of_mem_U` |
| Proposition 2 (`claim:1`, `main.tex:188-190`) | `disjoint_inReach_of_isMinimalFeasible`, `claim1_minimalFeasible` |
| Proposition 3 (`prop:2`, `main.tex:195-197`) | `prop2_backward_isKFVDIn`, `prop2_backward_feasible`, `prop2_forward_minimalFeasible`, `prop2_plainMinimal_forward` |
| Corollary 2 (`cor2`, `main.tex:209-211`) | `cor2_kfvdOpt_eq` |
| Algorithm 2 (`alg_1`/`algo1`, `main.tex:226-276`) | `reduceRR23`, `KFVDResult`, `kfvdBranch`, `kfvdAlgo`, `kfvdAlgo_correct` |
| Lemma 1 (`lem:subroutine1`, `main.tex:286-288`) | `lemma_subroutine1`, `subroutine1_plainMinimal`, `sub1_charSum_le_one` |
| Lemma 2 (`lem:neighbourhood`, `main.tex:302-304`) | `card_nbrs_inter_U_le_two`, `card_candSinkSet_le_two_of_three_le_card_reachSet`, `card_candSinkSet_le_two_of_undecided_nbr`, `card_candSinkSet_le_three_and_structure` |
| Lemma 3 (`lem:subroutine2`, `main.tex:319-321`) | `exists_sink_mem_insert_candSinkSet`, `lemma_subroutine2`, `sub2_charSum_le_one_of_card_le_two`, `sub2_card_eq_three_post_rr` |
| Lemma 4 (`lem:subroutine3`, `main.tex:378-380`) | `pruneDominated`, `subroutine3_plainMinimal`, `lemma_subroutine3_kfvdOpt_of_mem_U`, `sub3_charSum_le_one` |
| Lemma 5 (`lem:subroutine4`, `main.tex:493-495`) | `subroutine4_forced_sink`, `lemma_subroutine4`, `subroutine4_empty_plainMinimal`, `sub4_charSum_le_one` |
| Theorem 3 (`main.tex:528-530`) | `theorem3_algorithm_upper_bound` |
| Theorem 4 (`main.tex:545-547`) | `theorem4_algorithm_lower_bound` |
| Theorem 5 (`main.tex:553-555`) | `theorem5_minimal_kfvd_upper_bound` |
| Theorem 6 (`main.tex:561-563`) | `theorem6_minimal_kfvd_lower_bound` |

## Axioms

- **Additional axioms / `sorry` / `native_decide`**: None (all theorems, including all counterexamples and witnesses, are proved unconditionally under standard Lean axioms).
- **Upstream declarations reused**: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`) and `Cslib.BranchingVector.charSum`, `Cslib.BranchingVector.charSum_antitone`, `Cslib.BranchingVector.charSum_eq_sum_inv_pow`, `Cslib.BranchingVector.rpow_neg_natCast_eq_inv_pow` (`CslibFrontier.Foundations.Data.BranchingVector`).

## Formalization Notes

All six headline theorems (Theorems 1–6) of `arXiv:2303.10866` hold unconditionally on finite loopless digraphs (`Std.Irrefl D.Adj`). During formalization, we identified six minor edge cases in intermediate statements of `main.tex` (`arXiv:2303.10866`), each of which admits a clean sharp repair that preserves the main results:

1. **Proposition 2 (`claim:1`, `main.tex:188-190`) — self-exclusion in `R⁺(x)`**: Because `main.tex:123` specifies $v \in R^-(v)$ and `main.tex:152` specifies $u \in R^+(v) \iff v \in R^-(u)$, any sink $x \in Z_{\min}$ belongs to $Z_{\min} \cap R^+(x)$, falsifying the literal statement $Z_{\min} \cap R^+(x) = \emptyset$. Counterexample: `Papers.arxiv_2303_10866.counterexample_claim1_self_in_outReach` (on the 2-cycle `twoCycleDigraph`). Sharp repair: $Z_{\min} \cap (R^+(x) \setminus \{x\}) = \emptyset$ (`Papers.arxiv_2303_10866.claim1_minimalFeasible`).
2. **Reduction Rules 2 and 3 (`rr2` and `rr3`, `main.tex:180-186`) on semi-decided vertices**: Both reduction rules hold verbatim for plain digraphs (`rr2_isOptimalKFVDIn_iff`, `rr3_isOptimalKFVDIn_iff`) and for undecided vertices $v \in U$ (`rr2_kfvdOpt_eq_of_mem_U`, `rr3_kfvdOpt_eq_of_mem_U`), as well as for the plain-minimal sink-constrained invariant `IsPlainMinimalWithSinksIn` (`rr2_isPlainMinimalWithSinksIn_imp`, `rr3_isPlainMinimalWithSinksIn_imp`). However, deleting a semi-decided source or sink ($v \notin U$) can strictly decrease the `Definition 2` feasible optimum `kfvdOpt`. Counterexamples: `Papers.arxiv_2303_10866.counterexample_rr2_semidecided` and `Papers.arxiv_2303_10866.counterexample_rr3_semidecided`. Using `IsPlainMinimalWithSinksIn` as the search-tree invariant (`kfvdBranch_sound`, `kfvdBranch_complete`) keeps Algorithm 2 completely sound and exact on plain digraphs.
3. **Lemma 2 (`lem:neighbourhood`, `main.tex:302-304`) — solitary semi-decided 2-cycle**: The proof assumes $d^+(x), d^-(x) \ge 1$ yields two distinct neighbors of $x$ ($\phi(N(x)) \ge 0.5$). When $N^+(x) = N^-(x) = \{y\}$ with $y \notin U$, we have $\phi(R(x)) = 1.25$, permitting $|\mathcal{C}_x| = 3$ while every $v \in U$ satisfies $\psi(v) \le 3.5 < 3.75$. Counterexample: `Papers.arxiv_2303_10866.counterexample_lemma2_two_cycle` (6-vertex loopless digraph `lem2CounterDigraph`). Sharp repair: $|\mathcal{C}_x| \le 2$ holds whenever $|R(x)| \ge 3$ or $|N(x) \cap U| \ge 1$ (`card_candSinkSet_le_two_of_three_le_card_reachSet`, `card_candSinkSet_le_two_of_undecided_nbr`), and unconditionally $|\mathcal{C}_x| \le 3$; when $|\mathcal{C}_x| = 3$ in Subroutine 2, the $x$-branch immediately creates an undecided sink $z \in U_1$ deleted by Reduction Rule 3 (`sub2_card_eq_three_post_rr`, `phi4_le_sub_four_of_sink_in_U`), yielding post-RR3 potential drops $(4.5, 3.5, 3.5, 3.5)$ with characteristic sum $< 1$ at $1.4549^{1/4}$ (`charSum_18_14_14_14_le_one`).
4. **Lemma 4 (`lem:subroutine3`, `main.tex:378-380`) — semi-decided survivor `y ∈ 𝒮ₓ \ U`**: For a semi-decided vertex $y \in \mathcal{S}_x \setminus U$, `Definition 2` feasible minimality does not prevent $y$ from being deleted without an undecided sink in $N^-(y)$, so the literal `kfvdOpt` identity can fail. Counterexample: `Papers.arxiv_2303_10866.counterexample_lemma4_semidecided_survivor` (5-vertex digraph `lem4SemidecDigraph`, `kfvdOpt ≤ 3 < 4`). Sharp repair: the recurrence holds unconditionally for `IsPlainMinimalWithSinksIn` (`subroutine3_plainMinimal`), and holds for `kfvdOpt` whenever $y \in U$ (`lemma_subroutine3_kfvdOpt_of_mem_U`).
5. **Lemma 4 (`lem:subroutine3`, `main.tex:376`) — symmetric dominance set `Dₓ`**: Defining $D_x = \{u \in R^+(y) \mid \exists v \in R^+(y), v \ne u, N^+(v) \subseteq N^+(u)\}$ simultaneously removes every pair of vertices sharing the same out-neighborhood ($N^+(s_1) = N^+(s_2)$), which can leave $B_x = R^+(y) \setminus D_x = \emptyset$ even on a 2-cycle-free oriented digraph. Counterexample: `Papers.arxiv_2303_10866.counterexample_lemma4_symmetric_Dx` (5-vertex oriented digraph `lem4SymDxDigraph`, `kfvdOpt ≤ 1 < 2`). Sharp repair: Algorithm 2's sequential pruning loop (`main.tex:264-266`), formalized as `Papers.arxiv_2303_10866.pruneDominated`, retains one representative per minimal $N^+$-equivalence class (`pruneDominated_incomparable`, `pruneDominated_dominates`, `subroutine3_plainMinimal`).
6. **Subroutine 3 Subcase 2.2 (`main.tex:476`) — choice of `y ∈ 𝒮ₓ`**: Choosing an arbitrary $y \in \mathcal{S}_x \setminus U$ can yield a branching vector $(3.0, 2.5, 3.25)$ (scaled: `[12, 10, 13]`) whose characteristic sum strictly exceeds $1$ at $1.4549^{1/4}$ (`one_lt_charSum_12_10_13_at_kfvdBase`), even when all three children are already source- and sink-free. Counterexample: `Papers.arxiv_2303_10866.counterexample_subroutine3_arbitrary_y_bv` (6-vertex loopless digraph `sub3BadYDigraph`). Sharp repair: instantiating Algorithm 2's selection `pick y ∈ 𝒮ₓ` (`main.tex:262`) to prefer $y \in \mathcal{S}_x \cap U$ whenever $\mathcal{S}_x \cap U \ne \emptyset$ eliminates this configuration completely and ensures `charSum ≤ 1` at `branchBase4` unconditionally (`sub3_charSum_le_one`, `kfvdBranch_complexity`).
