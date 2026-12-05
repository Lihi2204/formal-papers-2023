# A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems

Lean 4 (`v4.36.0`) formalization of Josu Oca, Montserrat Hermo, and Alexander Bolotov,
*"A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems"*
(`arXiv:2307.00540`; compiled LaTeX title in `main.tex`: *"Revisiting the specification
decomposition for synthesis based on LTL solvers"*).

## Source & Attribution

- **Title**: *A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems*
- **Author(s)**: Josu Oca, Montserrat Hermo, Alexander Bolotov
- **Copyright**: Copyright © 2023 Josu Oca, Montserrat Hermo, Alexander Bolotov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00540 (`arXiv:2307.00540`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the Linear Temporal Logic (LTL) trace semantics, reactive strategies,
relational trace projection and join algebra, independent variable sets, projection formulae,
the `Partition` and `Look_for_dependent_variables` decomposition algorithms, and their soundness,
completeness (minimality), canonical uniqueness, termination, and quadratic solver-query
complexity under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, Remarks 1–2, relational-algebra properties `(a)`–`(d)`, Lemmas 1–8, Lemma 9(i),
Corollary 1, Algorithms 1–2, **Theorem 1** (`theorem:algorithm-correct`), **Proposition 1**
(`prop:complexity`), and worked examples are proved without `sorry` under standard Lean axioms.
For **Lemma 9(ii)** (`lem:trivial`, item `(ii)`, `main.tex:772-783`), the literal statement does
not hold in general: we provide a public counterexample theorem (`not_lemma_trivial_ii`) and a
sharp repaired version (`isCertifiedDependent_of_and_alwaysLiterals_of_independent`), while
proving Theorem 1 unconditionally via the Boolean-algebra structure of independent variable sets
(see [Formalization Notes](#formalization-notes)).

Infinite traces reuse `Cslib.ωSequence` from `Cslib.Foundations.Data.OmegaSequence.Defs` and
`Cslib.Foundations.Data.OmegaSequence.Init`.

## Module Structure

- `Papers/arxiv_2307_00540.lean`: Top-level export module (`Papers.arxiv_2307_00540`).
- `Papers/arxiv_2307_00540/LTL.lean`: Full LTL syntax and trace satisfaction (`LTLFormula`,
  `Trace`, `Sat`, `sat_map`), reactive strategies and realisability (Definitions 1–2), and
  environment-indexed trace models (Definitions 3–5, Remark 1).
- `Papers/arxiv_2307_00540/TraceAlgebra.lean`: Trace projection, trace-set projection,
  relational join, independence, certified dependence (Definitions 6–9, 11), Lemma 1, Remark 2,
  properties `(a)`–`(d)`, Lemma 5, and the Boolean algebra of independent variable sets.
- `Papers/arxiv_2307_00540/Projection.lean`: Projection formulae `φ'_W` (Definition 10),
  Lemmas 2–4, Lemma 6, Corollary 1, Lemma 7, Lemma 8, Lemma 9(i), the refutation of literal
  Lemma 9(ii), and the sharp repaired Lemma 9(ii).
- `Papers/arxiv_2307_00540/Algorithm.lean`: Sound and complete LTL solver oracle (`LTLSolver`,
  `classicalLTLSolver`), Algorithms 1–2 (`partition`, `lookForDependentVariables`, `whileLoop`),
  Theorem 1 (`lookForDependentVariables_correct`), full `Partition` correctness and uniqueness
  (`partition_correct`), and Proposition 1 (`partition_queries_le`, `partition_univ_queries_le`,
  `queryFormula_size_bound`).
- `Papers/arxiv_2307_00540/Examples.lean`: Worked paper examples (Examples 1–4, 8, and the
  Section 1 / Example 9 motivating specification `ex:intro`) and joint non-vacuity witnesses.

## Source-to-Lean Mapping

All declarations live in namespace `Papers.arxiv_2307_00540`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def. 1 (`def:winstr`, L254–260) | `Strategy`, `Strategy.trace`, `IsWinningStrategy` |
| Def. 2 (Realisability, L279–281) | `IsRealisable` |
| Def. 3 (Traces for env. plays, L287–291) | `envAt`, `sysAt`, `envPlayOf`, `CorrespondsTo` |
| Def. 4 (Models for env. play, L293–297) | `modelsForEnv` |
| Remark 1 (`remark:one`, L299–302) | `modelsForEnv_disjoint` |
| Def. 5 (`def:correct:one`, L304–308) | `models`, `mem_models_iff` |
| Def. 6 (`def:p-res`, L313–316) | `traceProj` |
| Def. 7 (`def:model_p`, L333–336) | `traceSetProj` |
| Lemma 1 (`lem:correctone`, L338–342) | `traceSetProj_models_eq_iUnion` |
| Def. 8 (`def:model-c`, L359–373) | `IsTraceOver`, `IsTraceSetOver`, `traceJoin` |
| Remark 2 (`lem:correcttwo`, L383–387) | `traceJoin_models_eq_iUnion` |
| Properties `(a)`–`(d)` (L394–426) | `traceJoin_comm`, `traceJoin_assoc`, `traceJoin_mono_left`, `traceJoin_mono_right`, `traceJoin_idemp_left`, `traceJoin_proj_self`, `traceSetProj_union_subset_traceJoin`, `traceSetProj_traceJoin` |
| Def. 9 (`def:model-ind`, L430–436) | `IsIndependent`, `IsDependent` |
| Def. 10 (`def:not`, L448–452) | `projFormula`, `projFormulaFinset`, `embedFormula` |
| Lemma 2 (`lem:totallynew`, L472–475) | `mem_traceJoin_of_sat_projFormula_and` |
| Lemma 3 (`lem: auxiliar`, L489–492) | `exists_extTrace_sat_projFormula_and` |
| Lemma 4 (`lem:important`, L507–514) | `exists_extTrace_extend_compl` |
| Lemma 5 (`lem:cero`, L534–537) | `isIndependent_iff_forall_disjoint_join` |
| Lemma 6 (`lem:first`, L566–571) | `isIndependent_iff_forall_sat_projFormula` |
| Corollary 1 (`cor:first`, L598–602) | `isDependent_iff_exists_sat_projFormula_neg` |
| Lemma 7 (`lem:alg-first`, L623–627) | `exists_differing_var_of_isDependent` |
| Def. 11 (`def:model-var-ind`, L664–668) | `IsCertifiedDependent` |
| Lemma 8 (`lem:alg-second`, L675–692) | `isCertifiedDependent_of_unsat_eq` |
| Lemma 9(i) (`lem:trivial`, L772–778) | `isIndependent_and_alwaysLiterals` |
| Lemma 9(ii) (`lem:trivial`, L779–782) | Refuted: `not_lemma_trivial_ii`; Repaired: `isCertifiedDependent_of_and_alwaysLiterals_of_decoupled`, `isCertifiedDependent_of_and_alwaysLiterals_of_independent` |
| Algorithm 1 (`Partition`, L811–833) | `partition`, `partition_correct` |
| Algorithm 2 (`Look_for_dependent_variables`, L839–867) | `whileLoop`, `lookForDependentVariables` |
| Theorem 1 (`theorem:algorithm-correct`, L918–922) | `lookForDependentVariables_correct`, `partition_correct` |
| Proposition 1 (`prop:complexity`, L1012–1015) | `partition_queries_le`, `partition_univ_queries_le`, `queryFormula_size_bound` |
| Examples 1–4, 8, 9 (`ex:intro`) | `ex1_isRealisable`, `ex1_proj_a`, `ex2_dependent_a`, `ex8_partition_eq`, `exIntro_partition_eq` |

## Formalization Notes

1. **Lemma 9(ii) (`lem:trivial`, item `(ii)`, `main.tex:772-783`, `arXiv:2307.00540`)**:
   The paper states that for any LTL formula $\varphi$, nonempty $W \subseteq \mathcal{S}$,
   $z \in \mathcal{S} \setminus W$, and $\Lambda_r = \square(\ell_1 \wedge \cdots \wedge \ell_r)$
   over literals in $\mathcal{S} \setminus (W \cup \{z\})$, certified dependence of $W$ on $z$ in
   $\varphi \wedge \Lambda_r$ implies certified dependence of $W$ on $z$ in $\varphi$. This
   implication does not hold unconditionally: for $\mathcal{E} = \{p\}$,
   $\mathcal{S} = \{a, b, c\}$, $W = \{a\}$, $z = b$, $\Lambda_1 = \square c$, and the realisable
   formula $\varphi = \square((p \vee \neg p) \wedge (c \to (a \leftrightarrow b)))$, every trace
   over $\{a, b\}$ extends to a model of $\varphi$ by setting $c$ false, so
   $(\Sigma_\varphi \upharpoonright \{a\}) \Join (\Sigma_\varphi \upharpoonright \{b\}) =
   \Sigma_\varphi \upharpoonright \{a, b\}$ (dependence is not certified in $\varphi$), whereas
   conjoining $\square c$ forces $a \leftrightarrow b$ and certifies the dependence of $\{a\}$ on
   $b$ in $\varphi \wedge \square c$. This counterexample is formalized in
   `Papers.arxiv_2307_00540.not_lemma_trivial_ii` (built from
   `isRealisable_trivialIICounterexampleFormula`,
   `not_isCertifiedDependent_trivialIICounterexample`, and
   `isCertifiedDependent_trivialIICounterexample_and_c`).

   A sharp sufficient condition repairing Lemma 9(ii) is that the set $R$ of variables occurring
   in $\Lambda_r$ decouples from $W \cup \{z\}$ in $\varphi$, i.e.
   $\Sigma_\varphi \upharpoonright (W \cup \{z\} \cup R) =
   (\Sigma_\varphi \upharpoonright (W \cup \{z\})) \Join (\Sigma_\varphi \upharpoonright R)$
   (in particular whenever $R$ is independent in $\varphi$); these repaired statements are proved
   in `Papers.arxiv_2307_00540.isCertifiedDependent_of_and_alwaysLiterals_of_decoupled` and
   `Papers.arxiv_2307_00540.isCertifiedDependent_of_and_alwaysLiterals_of_independent`.

2. **Proof of Theorem 1 (`theorem:algorithm-correct`, `main.tex:918-1004`, `arXiv:2307.00540`)**:
   In the source proof of Theorem 1, the argument extracts constant literals $\Lambda_r$ from the
   equality locks $\square(z_j \leftrightarrow z'_j)$ (`main.tex:938-946`) and applies Lemma 9(ii)
   to deduce that every variable $z$ added by the inner while-loop has certified dependence of $W$
   on $z$ in $\varphi$ (`main.tex:956-961`, Eq. `eq:porfin`). On the same formula
   $\varphi = \square((p \vee \neg p) \wedge (c \to (a \leftrightarrow b)))$, the while-loop can
   lock $c \leftrightarrow c'$ and exit with $z = b$ even though the dependence of $\{a\}$ on $b$
   in $\varphi$ is not certified (`Papers.arxiv_2307_00540.whileLoop_exit_not_certified_witness`).
   Nevertheless, **Theorem 1 itself holds unconditionally** (and so does full soundness,
   completeness, and canonical uniqueness of `Partition`). In `TraceAlgebra.lean` and
   `Algorithm.lean`, we prove that the independent variable sets of any LTL formula $\varphi$ form
   a Boolean algebra (`isIndependent_compl`, `isIndependent_inter`, `isIndependent_union`), and
   show directly (`isAtomicSubset_insert_of_whileLoop_unsat`) that any variable $z$ returned by
   the while-loop must belong to every independent set containing $W$. This yields an
   unconditional proof of `lookForDependentVariables_correct` and `partition_correct`.

3. **Minor formalization clarifications**:
   - In Algorithm 1 (`Partition`, `main.tex:826-831`), when the solver returns UNSAT ($\mu = \emptyset$),
     $W$ takes the singleton value $\{x\}$, matching Example 8 (`main.tex:886`).
   - In the `Requires` comment of Algorithm 2 (`main.tex:845`), the condition needed for arbitrary
     non-singleton calls is the stronger inseparability condition appearing in the statement of
     Theorem 1 (`IsInseparable φ W`, which holds trivially for every singleton $W = \{x\}$ passed
     by `Partition`, and implies `IsAtomicSubset φ W` via `isAtomicSubset_of_isInseparable`).
   - In the proof of Lemma 8 (`lem:alg-second`, Claim at `main.tex:710-731`), the formal proof
     constructs the extended witness $\widehat{\alpha}$ explicitly using independence of $U$ so
     that the agreement $z \in \widehat{\alpha}_i \leftrightarrow z' \in \widehat{\alpha}_i$ is
     preserved.
