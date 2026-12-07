# An Evaluation Algorithm for Datalog with Equality (`arXiv:2302.05792`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Martin E. Bidlingmaier, *An Evaluation Algorithm for Datalog
with Equality* (`arXiv:2302.05792`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *An Evaluation Algorithm for Datalog with Equality*
- **Author(s)**: Martin E. Bidlingmaier
- **Copyright**: Copyright © 2023 Martin E. Bidlingmaier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.05792 (`arXiv:2302.05792v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: finite sets, relations (`Relation.ReflTransGen`, `Relation.EqvGen`), well-founded
  induction, equivalence/permutation utilities, and finiteness/cardinality lemmas.
- **`Batteries.Data.UnionFind`**: path-compressing union-find (`Batteries.UnionFind`) used directly
  as the carrier of canonical equivalence classes in `CongruenceClosure`, `Eval`, `Optimizations`,
  and `PointsTo`.
- **`Cslib.DataStructure.DisjointSet.{Partition,UnionFind}`** (via `cslib-frontier`): bridged to
  `Batteries.UnionFind` via `ufPartition`, `ufNumClasses_eq_partition_numComponents`, and
  `unionFind_near_constant_amortized` recalling Tarjan's amortized inverse-Ackermann bound
  (`Cslib.DataStructure.DisjointSet.UnionFind.tarjanUniformAmortized`).
- **`Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic`**: used directly as the target
  simply typed lambda calculus (`Stlc.Ty`, `Stlc.Typing`, `Context`) for Section 4.2 type inference
  soundness, principality, worked example `x y`, and cyclic-type impossibility (`TypeInference`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2302_05792` across the twelve standalone modules
under `Papers/arxiv_2302_05792/`:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §1–§2.1 | Multi-sorted RHL syntax, structures, homs/isos, surjective/equality-free/strong theories, weakly/strongly free models, multi-head splitting, premise equality elimination |
| `CongruenceClosure.lean` | §2.2 | Setoid reduction to equality-free Datalog, `Batteries.UnionFind` ↔ `Cslib` DisjointSet bridge & Tarjan amortized bound, binary congruence closure soundness & completeness |
| `PHL.lean` | §2.1 | Multi-sorted partial Horn logic (PHL), functionality/totality RHL sequents, bijection between partial structures and functional RHL structures, epic PHL sequents |
| `PHLFlatten.lean` | §2.1 | Flattening PHL terms, atoms, formulas, sequents, and theories to RHL; semantic equivalence and strength of flattened epic PHL theories |
| `Eval.lean` | §2.2 | Finite RHL states (`FinRHLState`), canonical normalization, `Evolves` homomorphisms, naive evaluation (`naiveRHLStep`, `naiveRHLRun`), weak/strong freeness upon termination |
| `EvalSurjective.lean` | §2.2–§2.3 | Universal termination of `naiveRHLRun` for surjective theories over finite signatures; union-find invariance on surjective equality-free Datalog |
| `Stratified.lean` | §2.3 | Non-existence of finite weakly free models (`succ` counterexample), stratified evaluation (`surjClosure`, `stratifiedRHLRun`) soundness & freeness, retract theory setup |
| `RetractNonterm.lean` | §2.3 | Proof that `naiveRHLRun` diverges on the retract theory (`f`, `g`, `g(f(x)) = x`) while an equivalent rewritten theory terminates in 1 step |
| `Termination.lean` | §2.3 | Proof that `stratifiedRHLRun` terminates in `≤ 2` outer iterations on every finite retract state and that finite strongly free retract models always exist |
| `Optimizations.lean` | §3.1–§3.4 | Semi-naive evaluation, normalization-delta necessity, online incremental closure, premise symmetries (binary functionality, antisymmetry), materialized hash-map indexing, occurrence-list normalization, split conclusion phases, functional projections |
| `PointsTo.lean` | §4.1 | Andersen vs. Steensgaard points-to analyses in Datalog/RHL, strongly free model characterizations, direct union-find equivalence, strict precision comparison |
| `TypeInference.lean` | §4.2 | STLC type inference in PHL/RHL bridged to `Cslib` `Stlc.{Ty,Typing}`: `main.tex:665` collapse counterexample, repaired theory soundness & principality, `x y` example, `x x` occurs-check theorem |

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2302_05792.*`) |
| :--- | :--- |
| Multi-head sequent splitting (§2.1, `main.tex:80-82`) | `satisfies_splitConclusion_iff_of_surjective`, `satisfies_splitConclusion_not_equiv_non_surjective` |
| Premise equality elimination (§2.1, `main.tex:103-104`) | `eliminatePremiseEq`, `satisfies_eliminatePremiseEq_iff` |
| Functionality & totality axioms, partial ↔ functional RHL (§2.1, `main.tex:113-137`) | `functionalitySequent`, `totalitySequent`, `satisfies_functionalitySequent_iff`, `functionality_totality_isStrong`, `toRHLStructure_ofFunctionalRHL` |
| PHL flattening & epic strength (§2.1, `main.tex:143-160`) | `flattenPHLTheory`, `phlStructure_satisfies_iff_flattened`, `flattenPHLTheory_isStrong_of_epic` |
| Weakly vs. strongly free models & uniqueness (§2.2, `main.tex:193-199`) | `surjective_theory_isStrong`, `stronglyFree_unique_up_to_iso`, `weaklyFree_not_unique` |
| Naive RHL evaluation & freeness on termination (§2.2, `main.tex:210-268, 352-361`) | `naiveRHLStep`, `naiveRHLRun`, `naiveRHL_terminating_weaklyFree`, `naiveRHL_terminating_stronglyFree`, `naiveRHLStep_surjective_equalityFree_uf` |
| Setoid reduction & binary congruence closure (§2.2, `main.tex:272-333`) | `setoidReduction_quotient_satisfies_iff`, `congruenceClosure`, `congruenceClosure_sound_and_complete` |
| Union-find amortized complexity (§2.2, `main.tex:339-345`) | `ufPartition`, `ufNumClasses_eq_partition_numComponents`, `unionFind_near_constant_amortized` |
| Surjective termination & `succ` counterexample (§2.3, `main.tex:369-370`) | `naiveRHL_surjective_terminates`, `nonSurjective_no_finite_weaklyFree_model` |
| Retract theory: finite strongly free models, naive divergence, rewrite termination (§2.3, `main.tex:375-419`) | `retractTheory_isStrong`, `retractTheory_finite_stronglyFree`, `naiveRHL_retract_nonterminating`, `altRetractTheory_equiv_retractTheory`, `altRetractTheory_naive_terminates` |
| Stratified evaluation: soundness, freeness, retract termination (§2.3, `main.tex:421-425`) | `stratifiedRHLRun`, `stratifiedRHL_terminating_weaklyFree`, `stratifiedRHL_terminating_stronglyFree`, `stratifiedRHL_retract_terminates` |
| Semi-naive evaluation, normalization deltas & online closure (§3.1, `main.tex:435-481`) | `semiNaive_matches_complete`, `semiNaive_fixpoint_satisfies`, `semiNaive_normalization_delta_necessary`, `online_incremental_closure_sound` |
| Premise symmetries: binary functionality & antisymmetry (§3.2, `main.tex:483-505`) | `symmetry_reduced_semiNaive_complete`, `binaryFunctionality_single_loop_complete`, `antisymmetry_single_loop_complete` |
| Indexing, occurrence-list normalization & split phases (§3.3, `main.tex:507-553`) | `SingleProjIndex`, `mem_singleProjIndex_iff`, `transitivity_indexedJoin_eq_nestedLoop`, `occurrenceList_normalize_eq_full_normalize`, `occurrenceList_longer_kept_minimizes_work`, `splitConclusion_phase_equiv` |
| Functional projections & signature tables (§3.4, `main.tex:555-570`) | `functionality_isFunctionalProjection`, `injectivity_isFunctionalProjection`, `functionalIndex_equiv_fullRelation` |
| Andersen vs. Steensgaard points-to analysis (§4.1, `main.tex:577-622`) | `andersen_free_pointsTo_iff`, `steensgaard_free_pointsTo_iff`, `andersen_subset_steensgaard`, `steensgaard_strictly_less_precise`, `PointsToStmt`, `steensgaardDirect`, `steensgaardDirect_iff_rhl` |
| STLC type inference, `Cslib` soundness/principality, `x y` & `x x` (§4.2, `main.tex:624-711`) | `literal_line665_collapses_fun_types`, `dom_cod_defined_iff_fun`, `fun_injective`, `bot_inhabited_of_fun_eq_list`, `typeInfer_unique_ctor_of_not_bot`, `app_axioms_imply_fun_typing`, `extractTy_typing_sound`, `extractTy_principal`, `xyModel_stronglyFree`, `xy_example_typing`, `self_app_cycle_no_finite_stlc_type` |

## Formalization Notes

Three minor discrepancies in the compiled text of `arXiv:2302.05792` (`main.tex`) were identified and resolved with formal witnesses under standard Lean axioms:

1. **Multi-head sequent splitting (`main.tex:80-82`, `arXiv:2302.05792`)**: The prose states that
   any RHL sequent with multiple atoms in its conclusion is equivalent to a set of single-head
   sequents. This equivalence holds for all surjective sequents (no existential variables shared
   between conclusion atoms), as proved in `Papers.arxiv_2302_05792.satisfies_splitConclusion_iff_of_surjective`.
   For non-surjective sequents whose conclusion atoms share an existential variable (e.g.,
   `⊤ ⟹ ∃ x, P(x) ∧ Q(x)`), splitting into `⊤ ⟹ ∃ x, P(x)` and `⊤ ⟹ ∃ x, Q(x)` strictly weakens
   the sequent, as proved on a concrete 2-element structure in
   `Papers.arxiv_2302_05792.satisfies_splitConclusion_not_equiv_non_surjective`.
2. **Typo in the inverse axiom for `Fun` (`main.tex:665`, `arXiv:2302.05792`)**: The displayed
   formula at `main.tex:665` reads
   $\sigma = \mathrm{Dom}(\kappa) \land \tau = \mathrm{Dom}(\kappa) \implies \kappa = \mathrm{Fun}(\sigma, \tau)$,
   repeating $\mathrm{Dom}(\kappa)$ instead of $\mathrm{Cod}(\kappa)$ in the second conjunct.
   Combined with `main.tex:666` ($\kappa = \mathrm{Fun}(\sigma, \tau) \implies \mathrm{Dom}(\kappa) = \sigma \land \mathrm{Cod}(\kappa) = \tau$)
   and functionality of $\mathrm{Cod}$, this forces $\sigma = \tau$ for every function type
   $\mathrm{Fun}(\sigma, \tau, \kappa)$ in every model of the literal theory
   (`Papers.arxiv_2302_05792.literal_line665_collapses_fun_types`, shown non-vacuous in
   `Papers.arxiv_2302_05792.literal_line665_nonvacuous`), which is incompatible with the
   `x y` example ($T_0 \mapsto T_1 \to T_2$, $T_1 \neq T_2$) at `main.tex:654`. Repairing the
   second conjunct to $\tau = \mathrm{Cod}(\kappa)$ in `Papers.arxiv_2302_05792.typeInferTheory`
   restores distinct function types (`typeInferTheory_admits_distinct_fun_types`,
   `xyModel_stronglyFree`, `xy_example_typing`) and yields all intended properties
   (`dom_cod_defined_iff_fun`, `fun_injective`, `extractTy_typing_sound`, `extractTy_principal`).
3. **Acyclicity / occurs check in Step 3 type extraction (`main.tex:653, 706-709`, `arXiv:2302.05792`)**:
   Step 3 states that whenever $\bot$ is empty after PHL closure, each type identifier can be
   recursively expanded into a maximal syntax tree representing $\mathrm{TmTy}(t)$. For
   self-application $x \, x$, however, `Papers.arxiv_2302_05792.selfAppModel` satisfies the
   repaired `typeInferTheory` with $\bot = \emptyset$ while containing the cyclic equation
   $T_0 = \mathrm{Fun}(T_0, T_1)$, so recursive expansion diverges and no finite
   `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` syntax tree or `Stlc.Typing` derivation exists
   (`Papers.arxiv_2302_05792.self_app_cycle_no_finite_stlc_type`,
   `Papers.arxiv_2302_05792.stlc_ty_ne_arrow_left`). Adding the standard occurs-check / acyclicity
   condition `WellFounded (funChild M)` makes recursive extraction `extractTy` well-defined, sound
   for `Stlc.Typing` (`extractTy_typing_sound`), and principal (`extractTy_principal`).
