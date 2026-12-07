# Formalization of *Partitioning Strategies for Distributed SMT Solving* (`arXiv:2306.05854`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Partitioning Strategies for Distributed SMT Solving*
- **Author(s)**: Amalee Wilson, Andres Noetzli, Andrew Reynolds, Byron Cook, Cesare Tinelli, Clark Barrett
- **Copyright**: Copyright © 2023 Amalee Wilson, Andres Noetzli, Andrew Reynolds, Byron Cook, Cesare Tinelli, Clark Barrett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05854 (`arXiv:2306.05854v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the logical framework, partitioning algorithms, correctness invariants, and
evaluation metrics of *Partitioning Strategies for Distributed SMT Solving* (`arXiv:2306.05854`,
`main.tex`) unconditionally under standard Lean axioms in
`namespace Papers.arxiv_2306_05854`.

All definitions and proofs reuse canonical upstream carriers from `Mathlib.ModelTheory`
(`FirstOrder.Language`, `FirstOrder.Language.BoundedFormula`, `FirstOrder.Language.Theory`) and
`CslibFrontier` (`Cslib.Logic.PL.{Literal, Clause, Term, CNF, DNF}`,
`Cslib.Algorithms.Lean.CDCL.{Entry, Trail, Activity, VarOrder}`). Empirical benchmark evaluations
and heuristic portfolio constructions in Section 5 (`main.tex:892-925`, including Subsections
5.1–5.2 on strategy selection, graduated, scrambling, and hybrid portfolios, multijob scheduling,
and comparison to OpenSMT2) contain no formal theorems and are not formalized, while Section 5's
mathematical definitions and properties—simulated parallel solving time (`main.tex:909`) and PAR-2
score (`main.tex:911`)—are formalized in full.

## Modules

- [`Papers/arxiv_2306_05854/Syntax.lean`](Papers/arxiv_2306_05854/Syntax.lean) — Many-sorted first-order logic with a built-in Boolean sort (`MSSignature`, `MSTerm`, `MSFormula`, `MSTerm.IsAtom`, `MSInterp`, `MSTheory`), semantics modulo a theory, Boolean abstraction bridges to `Cslib.Logic.PL`, signature extensions (`MSSignature.addInternal`) with AST-level internal-symbol filtering (`tryRestrictTerm`, `filterOriginalAtoms`), and a faithful embedding of `Mathlib.ModelTheory` (`ofFirstOrderLanguage`, `ofFOFormula`, `ofFOTheory`, `satisfiable_ofFOTheory_iff`).
- [`Papers/arxiv_2306_05854/Partitioning.lean`](Papers/arxiv_2306_05854/Partitioning.lean) — Parallel subproblem equisatisfiability (`subproblem_equisat_satisfiable_iff`, `subproblem_satisfiable_of_mem`, `subproblem_unsatisfiable_of_forall`), partition disjointness and exactness (`IsDisjointFor`, `IsPairwiseDisjoint`, `IsCovering`, `isExactPartition_iff_existsUnique`), Cube-and-Conquer (`cubeOfSign`, `allCubes`, `cubePartitionFormulas_isExactPartition`, `allCubes_two_atoms`), Scattering (`scatterEmitted`, `scatterPartitionFormulas_isExactPartition`, `satisfies_blockingLemmas_scatterEmitted_iff`), early-termination soundness (`early_sat_soundness`, `early_unsat_no_partitions_soundness`, `early_unsat_with_partitions_satisfiable_iff`), and `FirstOrder.Language` specialization corollaries.
- [`Papers/arxiv_2306_05854/Algorithm.lean`](Papers/arxiv_2306_05854/Algorithm.lean) — CDCL($T$) conflict-clause inconsistency (`conflictClause_trail_inconsistent`), theory-lemma equivalence (`add_conflictClause_equiv`, `add_theoryLemma_equiv`), decision-trail mutual-entailment independence (`mutuallyEntailing_not_both_decisions`), atom sources (`HEAP`, `DECISION`, `CL`) and selection heuristics (`RAND`, `SPEC`) via `Cslib.Algorithms.Lean.CDCL.{Activity, VarOrder, Trail}` and `Cslib.Logic.PL.CNF.occurrences`, Algorithm 1 (`algorithm1Step`, `algorithm1Run`) with nonnegative real (`NNReal`) timing parameters `t₁, t₂, elapsedTime`, exactness and equisatisfiability on termination (`algorithm1_done_isExactPartition`, `algorithm1_done_satisfiable_iff`), partition counts (`algorithm1_done_cube_count`, `algorithm1_done_scatter_count`), intermediate scattering soundness (`algorithm1_scatter_intermediate_soundness`), the $N - 1$ call lower bound for `SCATTER` (`scatter_min_calls_to_finish`), irrelevance of $t_2$ for `CUBE` (`cube_t2_irrelevant`), `CHECK` timing determinism (`check_timing_deterministic`), and signature preservation (`algorithm1_emitted_usesOnlyOriginal`).
- [`Papers/arxiv_2306_05854/Evaluation.lean`](Papers/arxiv_2306_05854/Evaluation.lean) — Simulated parallel solving time (`parallelSolveTime`, `parallelSolveTime_unsat`, `parallelSolveTime_sat`, `parallelSolveTime_le_add_max`), PAR-2 score (`par2Score`, `par2Score_eq_solved_add_penalty`, `par2Score_nonneg`, `par2Score_le_max`, `par2Score_strictly_improves_on_solve`), and concrete non-degenerate witnesses on a two-sorted integer/Boolean SMT theory (`liaTheory`) and on `Mathlib.ModelTheory` (`early_unsat_necessity_witness`, `lia_two_atom_cube_witness`, `algorithm1_cube_witness`, `algorithm1_scatter_witness`, `algorithm1_scatter_fractional_time_witness`, `cdcl_conflict_and_trail_witness`, `fo_partition_witness`).

## Main Results Mapped to Source

| Source location (`main.tex`) | Mathematical claim / construction | Lean declaration(s) |
| :--- | :--- | :--- |
| §2 (`main.tex:462-470`) | Many-sorted FOL, theory $\mathcal{T} = (\Sigma, \mathbf{I})$, atoms, literals, cubes, validity | `MSSignature`, `MSTerm`, `MSTerm.IsAtom`, `MSInterp`, `MSTheory`, `valid_iff` |
| §2 (`main.tex:484-486`) | CDCL($T$) conflict clauses & theory lemmas preserve equivalence and witness inconsistency | `conflictClause_trail_inconsistent`, `add_conflictClause_equiv`, `add_theoryLemma_equiv` |
| §2 (`main.tex:497-505`) | Subproblem equisatisfiability soundness and partition disjointness | `subproblem_satisfiable_of_mem`, `subproblem_unsatisfiable_of_forall`, `IsDisjointFor`, `isExactPartition_iff_existsUnique` |
| §2, §4.2.1 (`main.tex:505, 687-691`) | Cube-and-Conquer yields $2^n$ mutually exclusive, exhaustive cubes (+ 2-atom example) | `cubeOfSign_existsUnique`, `cubePartitionFormulas_length`, `cubePartitionFormulas_isExactPartition`, `allCubes_two_atoms` |
| §2, §4.2.2 (`main.tex:508, 694-701`) | Scattering yields $N$ disjoint, exhaustive partitioning formulas and blocking-lemma equivalence | `scatterPartitionFormulas_length`, `scatterPartitionFormulas_isExactPartition`, `satisfies_blockingLemmas_scatterEmitted_iff` |
| §4 (`main.tex:606-613`) | Early SAT/UNSAT termination soundness and necessity of solving emitted partitions | `early_sat_soundness`, `early_unsat_no_partitions_soundness`, `early_unsat_with_partitions_satisfiable_iff`, `early_unsat_necessity_witness` |
| §4 (`main.tex:624-646`) | Algorithm 1 soundness, exactness, and partition counts | `algorithm1Step`, `algorithm1Run`, `algorithm1_done_isExactPartition`, `algorithm1_done_satisfiable_iff`, `algorithm1_done_cube_count`, `algorithm1_done_scatter_count` |
| §4.1 (`main.tex:649-678`) | `HEAP`/`DECISION`/`CL` + `SPEC`/`RAND` selection, trail independence, and internal-symbol filtering | `heapSpecVars_sorted`, `decisionSpecVars_eq_reverse_decisionVars`, `clSpecVars_sorted`, `mutuallyEntailing_not_both_decisions`, `collectAtoms_usesOnlyOriginal`, `algorithm1_emitted_usesOnlyOriginal` |
| §4.2.2 (`main.tex:700`) | `SCATTER` requires at least $N - 1$ calls to Algorithm 1 to emit $N$ partitions | `scatter_min_calls_to_finish`, `algorithm1_scatter_witness` |
| §4.3 (`main.tex:734, 737`) | Irrelevance of $t_2$ for `CUBE` and determinism of `CHECK` timing | `cube_t2_irrelevant`, `check_timing_deterministic` |
| §5 (`main.tex:909-911`) | Simulated parallel solving time and PAR-2 score decomposition & monotonicity | `parallelSolveTime_unsat`, `parallelSolveTime_sat`, `par2Score_eq_solved_add_penalty`, `par2Score_strictly_improves_on_solve` |

## Formalization Notes

- **Nonnegative real timing parameters**: `PartitionConfig.t1`, `PartitionConfig.t2`, and `SolverSnapshot.elapsedTime` are typed as `NNReal` to match `main.tex:632` ($t_1, t_2 \ge 0$) and support both integer `CHECK` counts and fractional-second `TIME` thresholds (exercised in `algorithm1_scatter_fractional_time_witness`).
- **Independent `cubeSize` field**: `PartitionConfig` carries `cubeSize : ℕ` separately from `numPartitions : ℕ` so that `SCATTER` supports arbitrary cube sizes (`main.tex:698`) while `CUBE` emits $2^{\text{cubeSize}}$ partitions (`algorithm1_done_cube_count`).
- **Totalization of empty lists in evaluation metrics**: `listMax` and `listMin` in `Evaluation.lean` default to `0` on `[]`; `parallelSolveTime_unsat`, `parallelSolveTime_sat`, and `parallelSolveTime_le_add_max` operate faithfully under the corresponding SAT/UNSAT conditions.
