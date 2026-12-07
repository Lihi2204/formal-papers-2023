# On Program Completion, with an Application to the Sum and Product Puzzle (`arXiv:2305.15360`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Lifschitz, *On Program Completion, with an Application to the Sum
and Product Puzzle* (`arXiv:2305.15360`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Every compiled result in
`main.tex` is formalized in `namespace Papers.arxiv_2305_15360`,
including full proofs of Lemmas 1–8, Lemmas 10–11, the Main Lemma, Theorems 1 and 2, the Section
3.2 entailment and non-converse, the Section 4 Sum and Product Puzzle axiomatization, reverse
completion, and kernel-verified unique solution `(4, 13)`, and the Section 6 combined-`b1` axiom
equivalence (see `## Formalization Notes` below for a minor head-criticality clarification in
Lemma 9, proved with counterexamples and sharp repairs without affecting any downstream result).

## Source & Attribution

- **Title**: *On Program Completion, with an Application to the Sum and Product Puzzle*
- **Author(s)**: Vladimir Lifschitz
- **Copyright**: Copyright © 2023 Vladimir Lifschitz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15360 (`arXiv:2305.15360v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization reuses `Cslib` relation foundations directly:

- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`) for positive dependency graph acyclicity
  in `IsTight`.
- `Cslib.Foundations.Relation.Termination` (`Relation.Terminating`,
  `Relation.Terminating.iff_isEmpty_chain`) for well-founded induction along the positive
  dependency graph of a finite tight regular program (`isTight_terminating`, used in the proof of
  Lemma 2).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2305_15360.Syntax` | Two-sorted syntax (`GenVar`, `IntVar`, `PrecomputedTerm`, `RegularProgram`, `Formula`) and syntactic variable/predicate-symbol API. |
| `Papers.arxiv_2305_15360.Semantics` | Two-sorted first-order semantics (`TwoSortedStructure`, `Valuation`, `Satisfies`, Herbrand structure `herbrandStructure` $S^\uparrow$, coincidence and quantifier lemmas). |
| `Papers.arxiv_2305_15360.Completion` | Critical-variable renamings, natural completion `ncomp` / `ncompWith`, completed definitions `completedDef` and `arithCompletedDef`, and Section 3.2 entailment and non-converse (`evenProgram`). |
| `Papers.arxiv_2305_15360.FandinnoCompletion` | Fandinno et al. value translations `valTerm`, `valArgs`, `valInterval`, `tauBBody`, and completion `comp`. |
| `Papers.arxiv_2305_15360.StableModels` | Abstract Gringo infinitary formulas `InfFormula`, reduct, `IsStableModel`, grounding `tauProgram`, tightness `IsTight` (via `Cslib`), and unconditional proofs of Lemma 1 and Lemma 2. |
| `Papers.arxiv_2305_15360.BodyEquiv` | Lemmas 3–8, counterexamples to literal Lemma 9 (`lemma9_literal_counterexample`, `lemma9_counterexample_herbrand_stableModel`), and sharp repairs (`lemma9_bodyCritical`, `lemma9_constraint`, `lemma9_rule_head_body`). |
| `Papers.arxiv_2305_15360.MainLemma` | Lemmas 10–11, Main Lemma (`main_lemma`, `main_lemma_with`), Theorems 1 and 2, and Section 3.3–3.4 concrete joint non-vacuity witness (`evenFooProgram`, `theorems_nonvacuity_evenFoo`). |
| `Papers.arxiv_2305_15360.SumProductPuzzle` | Section 4.1 puzzle predicates and unique definability (`puzzleAxioms_unique`), Section 4.2 tight program `sumProductProgram` (`(sp)`), all 8 arithmetic-completion equivalences, and Section 4.3 unique stable model (`sumProductProgram_unique_stableModel`). |
| `Papers.arxiv_2305_15360.SumProductSolution` | Kernel-verified solution `puzzleB3_iff` (`m = 4 ∧ n = 13`, zero `native_decide`), `sumProductProgram_unique_b3_atom`, and Section 6 combined-`b1` equivalence (`puzzleAxB1Combined_equiv`). |

## Correspondence with the Source Paper

All line numbers refer to `main.tex` (`arXiv:2305.15360`).

| Paper result (`main.tex`) | Lean declaration (`Papers.arxiv_2305_15360.*`) |
| :--- | :--- |
| Section 3.2 entailment (lines 317–321) | `completedDef_entails_arithCompletedDef` |
| Section 3.2 non-converse on `(r1a)` (lines 317–321) | `arithCompletedDef_not_entails_completedDef` |
| Theorem 1 (`\label{thm1}`, lines 397–399) | `theorem1` |
| Theorem 2 (`\label{thm2}`, lines 404–408) | `theorem2` |
| Section 3.3–3.4 example `(r1a)+(r2)+(r3)` tightness & model (lines 345–408) | `evenFooProgram_isTight`, `theorems_nonvacuity_evenFoo` |
| Section 4.1 unique definability of `(ax1)`–`(ax8)` (lines 480–486) | `puzzleAxioms_unique` |
| Section 4.2 tightness of `(sp)` (lines 586–588) | `sumProductProgram_isTight` |
| Section 4.2 arithmetic completion of `(sp)` $\Leftrightarrow$ `(ax1)`–`(ax8)` (lines 509–584) | `arithCompletedDef_sp_equiv_ax1`–`arithCompletedDef_sp_equiv_ax8`, `sumProductProgram_arithComp_equiv_axioms` |
| Section 4.3 unique stable model of `(sp)` (lines 585–595) | `sumProductProgram_stableModel_iff`, `sumProductProgram_unique_stableModel` |
| Section 4.3 exact puzzle solution `b3(4, 13)` (lines 592–595) | `puzzleB1_iff`, `puzzleB3_iff`, `sumProductProgram_unique_b3_atom` |
| Lemma 1 (`\label{lem1}`, lines 696–699) | `lemma1` |
| Lemma 2 (`\label{lem2}`, lines 700–703) | `lemma2` |
| Main Lemma (`\label{main}`, lines 704–707) | `main_lemma`, `main_lemma_with` |
| Lemma 3 (`\label{lem3}`, lines 718–723) | `lemma3` |
| Lemma 4 (`\label{lem4}`, lines 725–730) | `lemma4_pos`, `lemma4_neg` |
| Lemma 5 (`\label{lem5}`, lines 732–737) | `lemma5` |
| Lemma 6 (`\label{lem6}`, lines 739–745) | `lemma6` |
| Lemma 7 (`\label{lem7}`, lines 747–752) | `lemma7` |
| Lemma 8 (`\label{lem8}`, lines 770–784) | `lemma8a`, `lemma8b`, `lemma8_critical` |
| Lemma 9 (`\label{lem9}`, lines 786–794) | `lemma9_bodyCritical`, `lemma9_constraint`, `lemma9_rule_head_body` (with counterexamples `lemma9_literal_counterexample`, `lemma9_counterexample_herbrand_stableModel`; see below) |
| Lemma 10 (`\label{lem10}`, lines 796–803) | `lemma10` |
| Lemma 11 (`\label{lem11}`, lines 848–853) | `lemma11` |
| Section 6 combined-`b1` axiom remark (lines 937–943) | `puzzleAxB1Combined`, `puzzleAxB1Combined_equiv` |

## Formalization Notes

### Head-Only Critical Variables in Lemma 9 (`\label{lem9}`, `main.tex:786-794`)

In Section 3.1 (`main.tex:240-243`) of `arXiv:2305.15360`, a variable $X$ is defined to be
*critical* in a regular rule $R$ if it occurs anywhere in $R$ (head or body) in the scope of an
arithmetic operation or an interval comparison. Lemma 9 (`\label{lem9}`, `main.tex:786-794`)
states that for any regular rule $R$ with critical variables $\mathbf{X}$ renamed to integer
variables $\mathbf{I}$, the implication
$$\tau^B(\mathrm{Body}) \to \exists \mathbf{I}\,(\mathbf{I} = \mathbf{X})$$
is logically valid.

When a variable occurs critically only in the head of $R$ and not in the body, the implication
does not hold from $\tau^B(\mathrm{Body})$ alone. For example, for the safe, tight regular rule
`p(2 * X) ← q(X)` (`lemma9CounterexampleRule`), `X` is critical by the Section 3.1 definition
(`lemma9CounterexampleRule_criticalVars`), yet $\tau^B(q(X)) \to \exists I\,(I = X)$ fails in an
interpretation where $q(a)$ holds for a symbolic constant $a$ outside the integer sort:

- `Papers.arxiv_2305_15360.lemma9_literal_counterexample` proves the failure of logical validity
  of literal Lemma 9 under all standing hypotheses (including `IsValidRename`).
- `Papers.arxiv_2305_15360.lemma9_counterexample_herbrand_stableModel` further shows that the
  same failure occurs inside the Herbrand interpretation $S^\uparrow$ of the stable model
  $S = \{q(a)\}$ of the safe, tight regular program `{q(a) ←, p(2 * X) ← q(X)}`.

This slight overstatement in the intermediate statement of Lemma 9 does not affect any downstream
result of the paper:

- For **body-critical variables** (`lemma9_bodyCritical`), and therefore verbatim for every
  **constraint** (`lemma9_constraint`, used in Lemma 11), $\tau^B(\mathrm{Body}) \to
  \exists \mathbf{I}\,(\mathbf{I} = \mathbf{X})$ is logically valid.
- For **basic and choice rules** with head atom $p(\mathbf{t})$ (`lemma9_rule_head_body`), the
  conjunction $\tau^B(\mathrm{Body}) \land \mathrm{val}_{\mathbf{t}}(\mathbf{V})$ logically
  implies $\exists \mathbf{I}\,(\mathbf{I} = \mathbf{X})$ for all critical variables $\mathbf{X}$
  of $R$ (both head-critical and body-critical), which supplies the exact premise needed in the
  proof of Lemma 10.

Accordingly, Lemma 10, Lemma 11, the Main Lemma, Theorem 1, Theorem 2, and all Section 4 and
Section 6 results hold verbatim and are formalized unconditionally.
