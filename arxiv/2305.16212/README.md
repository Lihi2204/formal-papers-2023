# Minimally Comparing Relational Abstract Domains (`arXiv:2305.16212`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, Algorithm 1 (`CommonVarSet`), termination,
fixed-point correctness, complexity analysis, entailment carry-over elimination, and concrete
relational abstract domain instantiations from Kenny Ballou and Elena Sherman, *"Minimally
Comparing Relational Abstract Domains"* (`arXiv:2305.16212`).

All proofs are verified with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Minimally Comparing Relational Abstract Domains*
- **Author(s)**: Kenny Ballou, Elena Sherman
- **Copyright**: Copyright © 2023 Kenny Ballou, Elena Sherman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.16212 (`arXiv:2305.16212v1`); DOI: https://doi.org/10.1007/978-3-031-45332-8_8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithmic specifications, proofs,
complexity claims, precision-comparison properties, and concrete worked examples in Sections 1–5
of `main.tex` (`arXiv:2305.16212`). The empirical benchmark
measurements in Sections 4–5 (running Soot and Z3 over 192 Java methods and plotting frequency
histograms in Tables 1–3 and Figure 3) are experimental software evaluations outside the scope of
formal proof.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2305_16212.Defs` | `RelationalDomain`, semantic precision orders (`PrecisionLE`, `PrecisionEquiv`, `PrecisionLT`, `PrecisionGT`, `PrecisionIncomp`, `PrecisionOutcome`), `DependsOn`, Equation (1) (`IsCommonVarFixedPoint`, `IsMinimalCommonVarFixedPoint`), operator properties (`BoundedBy`, `WeaklyExtensiveOn`, `ExtensiveOn`, `AdditiveOn`, `IdempotentOn`), operational semantics of Algorithm 1 (`CommonVarState`, `initState`, `step`, `runFuel`, `commonVarSetState`, `commonVarSet`), and the full-set closure variant (`fullSetStep`, `fullSetCommonVarSet`). |
| `Papers.arxiv_2305_16212.Algorithm` | Counterexamples to the unextended literal hypotheses, repaired termination (`terminates_of_weaklyExtensive`, `terminates_in_card_of_extensive`), `Ensure` postcondition (`commonVarSetState_eq_s1_s2`), Equation (1) correctness and minimality (`commonVarSet_isFixedPoint`, `commonVarSet_isMinimal`, `domainCommonVarSet_isMinimal`), bridges to `OrderHom.nextFixed`, `OrderHom.lfp`, and finite Kleene iteration, monotonicity in `Δ`, best/worst cases, and `fullSetCommonVarSet_isMinimal` for general `ClosureOperator`s. |
| `Papers.arxiv_2305_16212.Complexity` | Exact per-operator call bounds (`calls1_le_card_add_one`, `calls2_le_card_add_one`), iteration bounds (`iterations_le_two_mul_card`, `iterations_le_card_of_extensive`), non-asymptotic and `Cslib.CostIsBigO` `O(N) · (C_{Δ₁} + C_{Δ₂})` cost theorems (`totalDeltaCost_le`, `totalDeltaCost_isBigO`, `iterations_isBigO`), and the alternating-chain `Θ(N)` tightness family (`altOp1`, `altOp2`, `altChain_exact_complexity`). |
| `Papers.arxiv_2305_16212.Domains` | Precision outcome partition (`precisionOutcome_partition`), disjoint-support entailment factorization (`precisionLE_inter_iff_of_disjoint_vars`), carry-over and incomparability disentanglement (`carryOver_precision_of_unchanged`, `disentangle_incomparable_of_disjoint`), reachability and connected-component operators (`reachClosure`, `ccClosure`, `commonVarSet_reach_subset_cc`), `ConstraintFormula.ccDomain` end-to-end factorization (`ccDomain_algorithm1_precision_factorization`), `ZoneInvariant` and Figure 1 / Section 3.2 walkthrough (`fig1_incoming_precision`, `fig1_false_full_carryover`, `fig1_false_minimal_comparison`, `fig1_true_walkthrough`), the 7-interval Relational Predicates partition (`predBasis_partition`), and unconditional non-vacuity witnesses (`nonvacuity_commonVarSet_zones`, `nonvacuity_disentanglement`, `nonvacuity_ccDomain_factorization`). |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2305_16212` |
| :--- | :--- |
| Precision relations `⪯`, `≡`, `≺`, `≻`, `≺≻` (§1, §4.4, §5; `main.tex:196–202, 703–709, 741, 802`) | `PrecisionLE`, `PrecisionEquiv`, `PrecisionLT`, `PrecisionGT`, `PrecisionIncomp`, `PrecisionOutcome`, `precisionOutcome_partition` |
| Carry-over precision & incomparability disentanglement (§1, §2.1–2.2, §5.1–5.2; `main.tex:204–210, 289–295, 789–794, 828–834`) | `precisionLE_inter_iff_of_disjoint_vars`, `carryOver_precision_of_unchanged`, `disentangle_incomparable_of_disjoint`, `models_split_of_cc_closed`, `ccDomain_algorithm1_precision_factorization` |
| Figure 1 running example & Section 3.2 walkthrough (`main.tex:278–405, 540–557`) | `ZoneConstraint`, `ZoneInvariant`, `Fig1Var`, `fig1_incoming_precision`, `fig1_false_full_carryover`, `fig1_false_minimal_comparison`, `fig1_true_walkthrough` |
| Problem definition Equation (1) (`main.tex:451–463`) | `IsCommonVarFixedPoint`, `IsMinimalCommonVarFixedPoint`, `commonVarSet_isFixedPoint`, `commonVarSet_isMinimal`, `toSub_commonVarSet_eq_nextFixed`, `toSub_commonVarSet_eq_lfp`, `toSub_commonVarSet_eq_iterate_card` |
| Algorithm 1 `CommonVarSet` (`main.tex:466–496`) | `CommonVarState`, `initState`, `step`, `runFuel`, `commonVarSetState`, `commonVarSet`, `domainCommonVarSet`, `domainCommonVarSet_isMinimal` |
| Termination proof (`main.tex:470–471, 568–589`) | `termination_counterexample_empty`, `termination_counterexample_nonempty`, `step_card_sum_gt_of_weaklyExtensive`, `terminates_of_weaklyExtensive`, `commonVarSetState_eq_s1_s2`, `terminates_in_card_of_extensive` |
| Complexity `O(N) · (C_{Δ₁} + C_{Δ₂})` & worst-case single-variable growth (`main.tex:591–598`) | `calls1_le_card_add_one`, `calls2_le_card_add_one`, `iterations_le_two_mul_card`, `iterations_le_card_of_extensive`, `totalDeltaCost_le`, `iterations_isBigO`, `totalDeltaCost_isBigO`, `altChain_exact_complexity` |
| Best/worst cases & `Δ`-quality monotonicity (`main.tex:445–447, 559–567, 1064–1083`) | `commonVarSet_worst_case_full`, `commonVarSet_best_case_empty`, `commonVarSet_mono_operators` |
| Reachability vs. connected components & 7-interval predicate basis (§4; `main.tex:644–650, 716–721`) | `reachClosure`, `ccClosure`, `reachClosure_properties`, `ccClosure_properties`, `mem_reachClosure_iff_reflTransGenFinset`, `mem_ccClosure_iff_reachable`, `commonVarSet_reach_subset_cc`, `PredBasisInterval`, `predBasis_partition` |

## Upstream Libraries Reused

- **Mathlib**: `OrderHom.lfp`, `OrderHom.nextFixed`, `ClosureOperator`, `SimpleGraph`, `SimpleGraph.Reachable`, `Relation.ReflTransGen`, `Finset`, `Asymptotics.IsBigO`.
- **Cslib**: `Cslib.Foundations.Order.FixedPoints` (`OrderHom.nextFixed_le_of_map_le`).
- **CslibFrontier**: `CslibFrontier.Foundations.Order.FiniteFixedPoint` (`OrderHom.iterate_card_bot_eq_lfp`), `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`, `Cslib.CostIsBigO.of_le_add_mul`, `Cslib.CostIsBigO.of_le_nat`), and `CslibFrontier.Foundations.Relation.FiniteClosure` (`Relation.reflTransGenFinset`, `Relation.mem_reflTransGenFinset`).

## Formalization Notes

During formalization of `arXiv:2305.16212` (`main.tex`), two
hypotheses used implicitly in the paper's walkthrough and domain instantiations were found to be
necessary for the stated termination and fixed-point claims to hold in general:

1. **Progress / extensivity hypothesis for Algorithm 1 termination (`main.tex:470, 572–589`)**:
   The stated `Require` clause and termination proof assume only that `V(I₁) = V(I₂)` (finite)
   and `V(Δ(Iᵢ, X)) ⊆ V(Iᵢ)`. Without an assumption preventing `Δᵢ` from discarding the queried
   variables `S_{3-i} \ S_i` (for instance, when `V(Δ(I₂, X)) = ∅` as in the best case discussed
   at `main.tex:447`, or even when `V(Δ(Iᵢ, X))` is nonempty for every nonempty `X`), the loop
   can stagnate indefinitely:
   - `Papers.arxiv_2305_16212.termination_counterexample_empty` exhibits finite bounded,
     additive, idempotent operators on `Fin 2` with `f₂ X = ∅` where Algorithm 1 never terminates.
   - `Papers.arxiv_2305_16212.termination_counterexample_nonempty` exhibits finite bounded,
     additive, idempotent operators on `Fin 2` returning nonempty subsets on every nonempty input
     where Algorithm 1 still never terminates.

   Adding **weak extensivity** (`WeaklyExtensiveOn`: every nonempty `X ⊆ U` satisfies
   `∃ v ∈ fᵢ X, v ∈ X`) is sufficient for strict cardinality growth at every iteration
   (`step_card_sum_gt_of_weaklyExtensive`), termination in at most `2 * |U|` iterations
   (`terminates_of_weaklyExtensive`), and the `O(N) · (C_{Δ₁} + C_{Δ₂})` bound
   (`totalDeltaCost_isBigO`). Adding **full extensivity** (`ExtensiveOn`: `X ⊆ fᵢ X` for all
   `X ⊆ U`, used implicitly at `main.tex:551` where `V(Δ(I₁, {w})) = {w}` for `w → ⊤`) sharpens
   the iteration bound to `|U|` (`terminates_in_card_of_extensive`,
   `iterations_le_card_of_extensive`).

2. **Idempotence and additivity hypotheses for Equation (1) correctness (`main.tex:456–458, 498–504`)**:
   Because Algorithm 1 evaluates `V(Δ(Iᵢ, ·))` incrementally on set differences `S_{3-i} \ S_i`
   rather than on `S₁ ∪ S₂`, boundedness and full extensivity alone do not guarantee that the
   returned set `S` satisfies Equation (1) (`S = V(Δ(I₁, S)) = V(Δ(I₂, S))`):
   - `Papers.arxiv_2305_16212.fixedPoint_counterexample_non_idempotent` exhibits bounded,
     extensive, additive operators on `Fin 3` where Algorithm 1 terminates with `S = {0, 1}` yet
     `f₁ {0, 1} = {0, 1, 2} ≠ {0, 1}`.
   - `Papers.arxiv_2305_16212.fixedPoint_counterexample_non_additive` exhibits bounded,
     extensive, monotone, idempotent operators (genuine `ClosureOperator`s) on `Fin 3` where
     Algorithm 1 terminates with `S = {0, 1}` yet `f₁ {0, 1} = {0, 1, 2} ≠ {0, 1}`.

   Under boundedness, extensivity, finite additivity (`AdditiveOn`), and idempotence
   (`IdempotentOn`) — all of which hold for directed reachability and connected-component
   minimization (`reachClosure_properties`, `ccClosure_properties`) — Algorithm 1 computes the
   unique minimal solution to Equation (1) above `S₀ = dv₁ ∪ dv₂` (`commonVarSet_isMinimal`),
   coinciding with `OrderHom.nextFixed`, `OrderHom.lfp`, and finite Kleene iteration. For
   arbitrary non-additive `ClosureOperator`s, the full-set variant `fullSetCommonVarSet` computes
   the exact minimal common fixed point in at most `|U|` iterations
   (`fullSetCommonVarSet_isMinimal`, `fullSetCommonVarSet_closureOperator`).
