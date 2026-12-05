# Continuous Energy-Constrained Scheduling Problem (arXiv:2311.16177)

Lean 4 formalization of the mathematical definitions, formulations, structural theorems, and algorithms in:

> Roel Brouwer, Marjan van den Akker, Han Hoogeveen,
> *A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling Problem*,
> `arXiv:2311.16177` (DOI: `10.1007/s10951-024-00824-x`).

All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor formal statement discrepancies identified while formalizing Roel Brouwer, Marjan van den Akker, and Han Hoogeveen, *A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling Problem* (`arXiv:2311.16177`, `sn-article.tex`), together with the amended formulations and compiling counterexamples in `Papers/arxiv_2311_16177/`.

### 1. Active-Interval Endpoint Overlap in Constraints C4 and C5 (Section 3, lines 167–168)

- **Source statement (`sn-article.tex`, lines 167–168)**:
  Constraint C4 states `p_j(t) = 0` for `t < S_j` or `t ≥ C_j`, whereas constraint C5 states `P_j^- ≤ p_j(t) ≤ P_j^+` for the closed interval `S_j ≤ t ≤ C_j`.
- **Note**:
  At the completion instant `t = C_j`, C4 requires `p_j(C_j) = 0` while C5 requires `P_j^- ≤ p_j(C_j)`. Whenever `P_j^- > 0`, no function `p_j : ℝ → ℝ` can satisfy both inequalities simultaneously at `t = C_j`.
- **Formalization & Counterexample**:
  In `Papers/arxiv_2311_16177/Problem.lean`, `CECSPInstance.IsFeasibleSchedule` enforces `P_j^- ≤ p_j(t) ≤ P_j^+` on the half-open active interval `t ∈ [S_j, C_j)` (`S_j ≤ t < C_j`), matching C4 and the Lebesgue integral energy constraint C1. The literal closed-interval predicate `CECSPInstance.IsLiteralClosedC5Feasible` is proved unsatisfiable whenever any job has `0 < P_j^-` in `Papers.arxiv_2311_16177.not_isLiteralClosedC5Feasible_of_pMin_pos`.

### 2. MILP Diagonal Ordering Variables `a_{i,i}` and Completion-Interval Zeroing `p_{j,2j} = 0` (Section 5, lines 229, 261–268, 297–301)

- **Source statement (`sn-article.tex`, lines 229, 261–268, 297–301)**:
  Section 5 states `p_{j, 2j} = 0` in prose (line 229), writes `a_{i,i'} + a_{i',i} = 1` for `i < i'` (Equation 11, line 300) without specifying the diagonal `a_{i,i}`, and imposes `p_{j,i} ≤ a_{i, 2j} M` (Equation 5, line 264) and `p_{j,i} ≤ a_{2j-1, i} M` (Equation 6, line 267) for all `i ∈ {1, ..., 2n}`.
- **Note**:
  1. Under strict ordering `a_{i,i} = 0`, evaluating Equation 6 at `i = 2j - 1` yields `p_{j, 2j-1} ≤ 0`, making every single-job instance with `E_j > 0` infeasible in the MILP.
  2. Under reflexive ordering `a_{i,i} = 1`, evaluating Equation 5 at `i = 2j` yields `p_{j, 2j} ≤ M`; if `p_{j, 2j} = 0` is omitted from the algebraic constraint list, a job can satisfy `∑_i p_{j,i} = E_j` by placing positive work in its completion interval `p_{j, 2j}` without obeying capacity or rate bounds.
- **Formalization & Counterexamples**:
  In `Papers/arxiv_2311_16177/MILPFormulation.lean`, `not_literalMILP_of_aDiagZero_singleJob` exhibits a well-formed single-job feasible CECSP instance with no literal MILP solution under `a_{i,i} = 0`, and `exists_literalMILP_aDiagOne_infeasible_CECSP` exhibits an infeasible single-job CECSP instance admitting a literal MILP solution under `a_{i,i} = 1` when `p_{j, 2j} = 0` is omitted.

### 3. Missing Tournament Transitivity on Pairwise Event Ordering Variables `a_{i,i'}` (Section 5, lines 297–319)

- **Source statement (`sn-article.tex`, lines 297–319)**:
  Equations 11–14 specify `a_{i,i'} + a_{i',i} = 1` (`i < i'`), `a_{2j-1, 2j} = 1`, out-degree difference bounds for immediate successors `b_{i,i'}`, and `∑_{i} ∑_{i' ≠ i} b_{i,i'} = 2n - 1`, without enforcing transitivity (`a_{i,i'} = 1 ∧ a_{i',i''} = 1 → a_{i,i''} = 1`).
- **Note**:
  Without transitivity, the binary relation `a` can contain directed cycles, creating ties in the out-degrees `∑_{i''} a_{i,i''}` among distinct events. Consequently, `b_{i,i'} = 1` can link non-consecutive events and skip over a job's starting interval, deactivating its C5 lower-bound inequality (Equation 8, line 280) even when all events occur at distinct times.
- **Formalization & Counterexample**:
  In `Papers/arxiv_2311_16177/MILPFormulation.lean`, `exists_literalMILP_aDiagOne_compZero_infeasible_CECSP` constructs a 4-job well-formed CECSP instance that is infeasible (due to C5 lower bounds on `[0, 1)`) yet admits a literal MILP solution satisfying `a_{i,i} = 1`, `p_{j, 2j} = 0`, `a_{2j-1, 2j} = 1`, and Equations (2)–(16) for every `M ≥ 80`. Adding tournament transitivity (`∀ i₁ i₂ i₃, a i₁ i₂ = 1 → a i₂ i₃ = 1 → a i₁ i₃ = 1`) in `CECSPInstance.IsMILPFeasible` restores exact equivalence between MILP and CECSP feasibility and optimality (`exists_isMILPFeasible_iff_exists_isFeasibleSchedule` and `exists_isMILPOptimal_iff_exists_isOptimalSchedule`).

## Source & Attribution

- **Title**: *A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling Problem*
- **Author(s)**: Roel Brouwer, Marjan van den Akker, Han Hoogeveen
- **Copyright**: Copyright © 2023 Roel Brouwer, Marjan van den Akker, Han Hoogeveen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.16177 (`arXiv:2311.16177`); DOI: https://doi.org/10.1007/s10951-024-00824-x; Springer Mathematics Journals (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, formulations, and proofs in Sections 3–7 and the simulated annealing parameter specification in Section 8.1 of `arXiv:2311.16177`:

- **Section 3 (`sec:prob-desc`)**: Continuous Energy-Constrained Scheduling Problem (CECSP) instances, continuous Lebesgue-integrable resource consumption profiles `p_j : ℝ → ℝ`, constraints C1–C6, lower-bound relaxation dropping `P_j^-`, and resolution of the endpoint overlap between C4 and C5 (see `## Formalization Notes`).
- **Section 4 (`sec:modeling`)**: Event-based schedule representation (`startEvent`, `compEvent`), valid chronological event orderings (`CEventOrder`), Theorem 1 (piecewise-constant rate averaging preserves feasibility and objective value), and Corollary 2 (existence of an interval-constant optimal schedule).
- **Section 5 (`sec:milp`)**: Event-based MILP formulation (Equations 1–16) with valid job-duration inequalities, resolution of two boundary/transitivity omissions in the printed formulation (see `## Formalization Notes`), exact equivalence between MILP and CECSP feasibility/optimality, and global optimality (`163 / 6`) of the three-job benchmark schedule in Table 1 / Figure 1.
- **Section 6 (`sec:hybrid-ls`) & Section 8.1 (`tab:sa-params`)**: Implicit event-window precedence preprocessing, fixed-order linear program with violation slacks (Equations 17–22) and exact equivalence with CECSP schedules at zero slack, the three event-order neighborhood operators (adjacent swap, single-event move, paired job move), and simulated annealing cooling and Algorithm 1 best-so-far monotonicity.
- **Section 7 (`sec:instances`, `sec:flow`, `sec:param-instgen`)**: Earliest-deadline-first greedy event-order construction, instance generation support properties, and the bipartite job-interval maximum-flow characterization of lower-bound-relaxed feasibility (Figure 2).

Empirical solver runtime and objective benchmark tables in Section 8 (CPLEX / simulated annealing experimental measurements on randomly sampled instances) are computational experiments rather than mathematical theorems and are not formalized beyond the Table 3 parameter definitions.

## Module Map

- `Papers/arxiv_2311_16177.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv_2311_16177/Problem.lean` — Core CECSP definitions, feasibility/optimality predicates, closed-vs-half-open C5 counterexample, and sorted release/deadline breakpoint partitions.
- `Papers/arxiv_2311_16177/EventModeling.lean` — Event indexing, `CEventOrder`, order lookups `I(e)` and `E(i)`, interval-energy averaging, Theorem 1, and Corollary 2.
- `Papers/arxiv_2311_16177/MILPFormulation.lean` — Pairwise-order MILP formulation, valid inequalities, statement discrepancy counterexamples, MILP–CECSP equivalence theorems, and three-job benchmark optimality proof.
- `Papers/arxiv_2311_16177/HybridLocalSearch.lean` — Implicit precedences, fixed-order slack LP, adjacent-swap / single-move / paired-move operators, simulated annealing parameters/cooling, and Algorithm 1 invariant.
- `Papers/arxiv_2311_16177/GreedyInit.lean` — Greedy initial event-order algorithm, mandatory/maximum period bounds, relaxation feasibility, and generated-instance support properties.
- `Papers/arxiv_2311_16177/FlowFeasibility.lean` — Bipartite job-interval flow network, bidirectional correspondence with relaxed schedules, max-flow feasibility equivalence, and minimum-cut infeasibility certificates.
