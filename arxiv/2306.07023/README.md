# Computational Team Assembly with Fairness Constraints (`arXiv:2306.07023`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 (`v4.36.0`) formalization of the mathematical problem formulation, five fairness
objectives, Section 5 uniform-skill-cost model, Table 1 worked example, and two-stage
multi-objective Pareto team-assembly algorithm from *Computational Team Assembly with Fairness
Constraints* (`arXiv:2306.07023`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Computational Team Assembly with Fairness Constraints*
- **Author(s)**: Rodrigo Borges, Otto Sahlgrens, Sami Koivunen, Kostas Stefanidis, Thomas Olsson, Arto Laitinen
- **Copyright**: Copyright © 2023 Rodrigo Borges, Otto Sahlgrens, Sami Koivunen, Kostas Stefanidis, Thomas Olsson, Arto Laitinen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.07023 (`arXiv:2306.07023v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source paper formulates fairness-aware team assembly as a five-objective minimization problem
(Section 4, Equations 1–7), proposes a two-stage Pareto-based algorithm (Section 4.1, Algorithm 1),
illustrates the objectives on a concrete 3-member, 4-requirement team (Section 3, Table 1), and
evaluates the algorithm empirically on a Freelancer dataset (Sections 5–6, Table 2).

This formalization covers all mathematical definitions, equations, analytical properties, the
Section 5 uniform-skill-cost specialization, exact verification of Table 1, and the deterministic
two-stage Pareto optimization core of Algorithm 1 (parameterized over any finite family of
sampled teams), all proved under standard Lean axioms inside `namespace Papers.arxiv_2306_07023`.
Empirical benchmark averages over the Freelancer dataset (Section 6, Table 2) and randomized
sampling trials are empirical evaluations outside deductive formalization.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2306_07023` | Umbrella re-export module |
| `Papers.arxiv_2306_07023.Defs` | `SensitiveAttr`, `Objective`, `CandidatePool`, `IsTeam`, `CoversProject`, Equations 1–7, `overallUnfairness`, `skillCostOrTop`, and `ofUniformSkillCost` |
| `Papers.arxiv_2306_07023.FairnessMetrics` | Variance identities, sharp upper/lower bounds, extremal characterizations, scaling/symmetry laws, the Workload–Representation–CostDiff coupling inequality, and Section 5 Freelancer cost formulas |
| `Papers.arxiv_2306_07023.ParetoAlgorithm` | Finite Pareto dominance and `paretoFront` via Mathlib's `MinimalFor`, positive weighted-sum scalarization, literal dominance characterization, and two-stage Algorithm 1 soundness and optimality |
| `Papers.arxiv_2306_07023.ExamplesAndNotes` | Exact verification of Table 1 (`tab:team_example`), coupling sharpness witness, non-degenerate Algorithm 1 conflict/reduction witness, and counterexamples backing `## Formalization Notes` |

## Source-to-Lean Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2306_07023` |
| :--- | :--- |
| Section 3, Table 1 (`tab:team_example`, `main.tex:110–122`) | `tableExamplePool`, `tableExample_isTeam`, `tableExample_coversProject`, `tableExample_memberCosts`, `tableExample_reqCosts`, `tableExample_teamCost`, `tableExample_costAttributes`, `tableExample_objectives` |
| Section 4, problem setup (`sec:prob`, `main.tex:128–135`) | `SensitiveAttr`, `Objective`, `CandidatePool`, `CandidatePool.HasSkill`, `CandidatePool.IsTeam`, `CandidatePool.coverage`, `CandidatePool.CoversProject` |
| Equation 1 (`eq:team_cost`, `main.tex:141`) | `CandidatePool.teamCost`, `CandidatePool.teamCost_eq_sum_memberCost`, `CandidatePool.teamCost_eq_sum_reqCost`, `CandidatePool.teamCost_pos_of_coversProject` |
| Equation 2 (`eq:work_load`, `main.tex:150`) | `CandidatePool.workload`, `CandidatePool.workload_sq_eq_second_moment_sub_sq_mean`, `CandidatePool.workload_eq_zero_iff`, `CandidatePool.workload_le_sqrt_card_sub_one_div_card_mul_teamCost`, `CandidatePool.workload_eq_upper_bound_of_single_contributor` |
| Equation 3 (`eq:expertise`, `main.tex:159`) | `CandidatePool.expertise`, `CandidatePool.expertise_sq_eq_second_moment_sub_sq_mean`, `CandidatePool.expertise_eq_zero_iff`, `CandidatePool.expertise_le_sqrt_card_sub_one_div_card_mul_teamCost` |
| Equation 4 (`eq:rep_par`, `main.tex:166`) | `CandidatePool.membersWithAttr`, `CandidatePool.representation`, `CandidatePool.representation_le_one`, `CandidatePool.representation_eq_zero_iff`, `CandidatePool.representation_eq_one_iff`, `CandidatePool.inv_card_le_representation_of_odd`, `CandidatePool.representation_flipAttr` |
| Equations 5–6 (`eq:cost_diff`, `main.tex:172–176`) | `CandidatePool.costAttribute`, `CandidatePool.costDiff`, `CandidatePool.costDiff_le_one`, `CandidatePool.costDiff_eq_zero_iff`, `CandidatePool.costDiff_eq_one_iff`, `CandidatePool.costDiff_scaleCost`, `CandidatePool.costDiff_flipAttr` |
| Objective trade-off coupling (Section 3 & Section 6) | `CandidatePool.abs_costDiff_sub_representation_le`, `CandidatePool.costDiff_eq_representation_of_workload_eq_zero`, `CandidatePool.odd_team_fairness_tradeoff`, `CandidatePool.not_workload_zero_and_costDiff_zero_of_odd`, `abs_costDiff_sub_representation_le_sharp` |
| Equation 7 & `Top-Sum` (`main.tex:180–185, 248`) | `CandidatePool.objectiveVec`, `CandidatePool.overallUnfairness`, `isMin_weightedSum_iff_paretoFront` |
| Section 4.1, Algorithm 1 (`alg:mobj`, `main.tex:191–249`) | `ParetoDominates`, `paretoFront`, `CandidatePool.filterCandidatesWithProjectSkills`, `CandidatePool.paretoCandidates`, `CandidatePool.coveredSkills_paretoCandidates_eq`, `CandidatePool.coveringTeams`, `CandidatePool.paretoTeams`, `CandidatePool.selectTopSumTeam`, `CandidatePool.selectTopSumTeam_spec`, `CandidatePool.selectTopObjectiveTeam`, `CandidatePool.selectTopObjectiveTeam_spec`, `CandidatePool.selectTopSumTeam_of_subset_powersetCard` |
| Section 5, Freelancer uniform-cost model (`main.tex:253–256`) | `CandidatePool.ofUniformSkillCost`, `CandidatePool.memberCost_ofUniformSkillCost`, `CandidatePool.teamCost_ofUniformSkillCost` |

## Formalization Notes

Several statements and pseudocode lines in `main.tex`
(`arXiv:2306.07023`) admit clarifications that we document here with compiling Lean witnesses
under standard Lean axioms:

1. **Pareto dominance wording (`main.tex:234, 246`)**: The prose states that one candidate or team
   dominates another "if it has at least one objective with a lower value than the other" (omitting
   the weak coordinatewise requirement that it is no worse in every other objective) and describes
   a two-case dichotomy where either one team dominates the other or neither dominates the other.
   Under that literal predicate (`Papers.arxiv_2306_07023.LiteralDominates`), two admissible
   covering teams can mutually dominate each other
   (`Papers.arxiv_2306_07023.literalDominates_not_asymmetric_on_teams`), and the non-dominated
   set of a nonempty family of trade-off teams is empty
   (`Papers.arxiv_2306_07023.literalNonDominated_empty_on_teams`), containing only componentwise
   utopia points (`Papers.arxiv_2306_07023.mem_literalNonDominated_iff_forall_le`). In
   `ParetoAlgorithm.lean`, `ParetoDominates` and `paretoFront` formalize standard minimization
   Pareto dominance via Mathlib's pointwise `Pi` preorder and `MinimalFor`, restoring asymmetry,
   nonemptiness, external stability, and weighted-sum optimality.

2. **Final team selection in Algorithm 1 (`main.tex:224` vs. `main.tex:248`)**: Pseudocode line 224
   writes `T = argmax(paretoTeams)` (with `\argmax` expanding to `\max` at `main.tex:21`), whereas
   the accompanying prose (`main.tex:248`) specifies that all five objectives are summed into an
   overall unfairness value and the algorithm selects the team with the lower unfairness value.
   `Papers.arxiv_2306_07023.argmax_unfairness_ne_argmin_on_paretoTeams` exhibits two
   Pareto-optimal covering teams with strictly distinct overall unfairness values, confirming that
   minimizing and maximizing overall unfairness diverge; `CandidatePool.selectTopSumTeam`
   formalizes the prose's minimization and proves global optimality over all covering teams
   (`CandidatePool.selectTopSumTeam_spec`).

3. **Stage 1 missing-skill cost encoding (`main.tex:130, 201, 234`)**: Section 4 represents an
   absent skill by cost `0` (`θ(s, u) = 0`) and a possessed skill by `θ(s, u) > 0`. Applying raw
   coordinatewise minimization in `ℝ` to Stage 1 (`MultiObjective(U_p, min)`) treats `0` (not
   having a skill) as strictly better than any positive cost, which can discard the sole provider
   of a required skill and break project coverage
   (`Papers.arxiv_2306_07023.rawCostPareto_loses_project_coverage`). Encoding absent skills as
   `⊤` in `WithTop ℝ` (`CandidatePool.skillCostOrTop`) yields `CandidatePool.paretoCandidates`,
   which provably preserves full project skill coverage and minimum skill costs
   (`CandidatePool.exists_mem_paretoCandidates_le_cost`,
   `CandidatePool.coveredSkills_paretoCandidates_eq`).

4. **Stage 1 attribute-unaware filtering (`main.tex:201, 234`)**: Because Stage 1 Pareto filtering
   compares candidates solely on skill costs without incorporating sensitive attributes, even
   coverage-preserving `WithTop ℝ` filtering can eliminate every candidate of a protected class
   when that class has uniformly higher skill costs—forcing every Stage 2 team built from
   `paretoCandidates` to attain `Representation = 1` and `CostDiff = 1` even when the pool `U`
   admits an admissible covering team with `Representation = 0`
   (`Papers.arxiv_2306_07023.stage1_paretoCandidates_eliminates_protected_class`).

5. **Team-size bounds and title convention (`main.tex:26, 75, 135`)**: Section 2 (`main.tex:75`)
   refers to a team as "two or more individuals", while Section 4 (`main.tex:135`) specifies "more
   than 2 and less than `|U|` individuals". `CandidatePool.IsTeam` adopts the Section 4 definition
   (`2 < T.card ∧ T.card < I.pool.card`), while the objective identities and bounds in
   `FairnessMetrics.lean` are proved more generally for any nonempty finite team `T`. The compiled
   LaTeX title (`main.tex:26`) reads *Multi-Objective Fairness in Team Assembly*, whereas the arXiv
   record title is *Computational Team Assembly with Fairness Constraints*.
