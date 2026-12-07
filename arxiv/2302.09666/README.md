# Formalization of `arXiv:2302.09666v2`: Synchronizing Many Filesystems in Near Linear Time

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elod P. Csirmaz and Laszlo Csirmaz, *"Synchronizing Many Filesystems in
Near Linear Time"* (`arXiv:2302.09666v2`, `synchronizing-v2.tex`).

All definitions, structural theorems, algorithms, correctness proofs, and complexity step/flag
bounds in this formalization are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Synchronizing Many Filesystems in Near Linear Time*
- **Author(s)**: Elod P. Csirmaz, Laszlo Csirmaz
- **Copyright**: Copyright © 2023 Elod P. Csirmaz, Laszlo Csirmaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09666 (`arXiv:2302.09666v2`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Formalized mathematical content**: Covers all compiled mathematical definitions, theorems,
  claims, propositions, examples, and algorithms in Sections 2–6 and Section 8.2 of
  `synchronizing-v2.tex` (forest namespaces, filesystem commands, execution order, canonical sets
  and sequences, initial segments, state-based and operation-based update detection, pairwise and
  joint refluence, mergers, conflict graphs, Tardos's `up`-pointer algorithm, canonical checking
  and ordering, sequence canonization, greedy merger generation and non-universality, two-pass
  `C`-extension, four-pass all-mergers generation and its lazy linear-time flag refinement, and
  DAG unfolding/synchronization).
- **Section 8.2 discrepancy and repair**: The paper claims at `synchronizing-v2.tex:2869-2870`
  that finite vertex indegree in a DAG implies finite path equivalence classes. We formalize a
  counterexample on `ℕ ⊕ ℕ` (`infClassesDigraph`) showing this can fail on infinite non-well-founded
  acyclic DAGs, together with sharp repairs under `WellFounded D.Adj` and on finite acyclic DAGs;
  see [Formalization Notes](#formalization-notes).
- **Non-theorem sections**: Section 7 reports empirical Python runtime experiments on synthetic
  datasets, and Section 8.1 discusses directory attributes informally as an open problem; near-linear
  algorithmic complexity bounds are captured formally via exact upper bounds on pointer-chasing
  steps, discards, and flag-set cardinalities.

## Module Map

- [`Papers/arxiv_2302_09666/Defs.lean`](Papers/arxiv_2302_09666/Defs.lean) — Core definitions:
  `ForestNamespace`, `PathNode`, `ValType`, `NodeVal`, `HasTreeProperty`, `Filesystem`, `Cmd`,
  `execCmd`, `execSeq`, `SemEquiv`, `SemLe`, `ExecOrder`, `IsCanonicalSet`, `IsCanonicalSeq`,
  `IsInitialSegment`, `AreRefluent`, `AreJointlyRefluent`, `InConflict`, `IsConflictFree`,
  `IsMerger`, and `Claim1Cond`.
- [`Papers/arxiv_2302_09666/Canonical.lean`](Papers/arxiv_2302_09666/Canonical.lean) — Structural
  theory of canonical sets/sequences, Theorem 4 parts (a), (b), and (d)
  (`semEquiv_of_isCanonicalSeq`, `isNonBreaking_of_isCanonicalSeq`,
  `exists_isCanonicalSeq_of_isCanonicalSet`), Claim 9 (`setApplicable_iff_claim1Cond`), and
  initial-segment characterizations (`isInitialSegment_iff_semEquiv`).
- [`Papers/arxiv_2302_09666/UpdateAndRefluence.lean`](Papers/arxiv_2302_09666/UpdateAndRefluence.lean) —
  Set execution (`execSet`), unrestricted and finite-difference state-based update detectors
  (Theorem 6, `updateDetectorSet`, `isCanonicalCmdSet_updateDetectorSet`, `updateDetector`,
  `updateDetectorFintype`), operation-based canonization (`canonizeSet`, Theorem 4(c)),
  pairwise/joint refluence (Claim 10, Proposition 11, Claim 12, Theorem 13).
- [`Papers/arxiv_2302_09666/BasicAlgorithms.lean`](Papers/arxiv_2302_09666/BasicAlgorithms.lean) —
  Parent-consistent lexicographic orders (`IsLexConsistent`), lowest proper ancestors, Tardos's
  linear `up`-pointer algorithm (Algorithm 1, `algAddUp`, `algAddUpTotalSteps_le`), canonical
  recognition (Algorithm 2), canonical ordering (Algorithm 3), and concrete path-namespace examples
  (Equation (1)).
- [`Papers/arxiv_2302_09666/ConflictResolution.lean`](Papers/arxiv_2302_09666/ConflictResolution.lean) —
  Rooted-forest bridges to `PaperLib` (`Digraph.IsRootedForest`, `SimpleGraph.IsRootedForest`),
  conflict-free merger theorems (Proposition 14, Theorem 15, Proposition 16, Proposition 17),
  single-command canonical extension (Section 3.4), and `conflictGraph` edge elimination
  (Section 3.6).
- [`Papers/arxiv_2302_09666/RefluenceAlgorithm.lean`](Papers/arxiv_2302_09666/RefluenceAlgorithm.lean) —
  Universal `IsLexConsistent` existence (`exists_linearOrder_isLexConsistent`), concrete
  classification of the 3 proper initial segments of `exampleSetE`, stable-sort sequence
  canonization (Algorithm 4), and refluence checking (Algorithm 6, `algCheckRefluent_eq_true_iff`,
  pointer-count bounds `cmdUpCount`).
- [`Papers/arxiv_2302_09666/OperationalSync.lean`](Papers/arxiv_2302_09666/OperationalSync.lean) —
  Operational rollback-and-forward synchronization and non-applicability of rolled-back commands
  (Section 3.5), the 3-replica 4-merger example (`ex3A`, `ex3M₁`–`ex3M₄`), and
  asynchronous/offline synchronization (Section 3.7, Figure 2, `asyncSync_commutes`).
- [`Papers/arxiv_2302_09666/MergerAlgorithm.lean`](Papers/arxiv_2302_09666/MergerAlgorithm.lean) —
  Greedy merger generation (Algorithm 5, `algMerger`, `isMerger_of_algMerger`), non-universality
  (`algMergerWithChoice_ex3A_ne`), and the two-pass `C`-extending algorithm (`algMergerExtend`,
  `algConflictsUpSteps_le`).
- [`Papers/arxiv_2302_09666/AllMergers.lean`](Papers/arxiv_2302_09666/AllMergers.lean) — Four
  special conflict classes on jointly refluent command sets (`HasType1Conflict`–`HasType4Conflict`,
  `not_isConflictFree_biUnion_iff_specialConflict`) and soundness/completeness of the four-pass
  all-mergers algorithm (Algorithm 7, `AlgAllMergers`, `algAllMergers_iff_isMerger`).
- [`Papers/arxiv_2302_09666/AllMergersExtend.lean`](Papers/arxiv_2302_09666/AllMergersExtend.lean) —
  Shared up-pointer map `upMap`, node-ordered greedy scan `algGreedyMerger`, two-pass linear
  conflict filter `algFilterAgainst`, and randomized `C`-extension characterization
  (`algExtendMerger`, `AlgRandExtendMerger`, `algRandExtendMerger_iff_isMerger`).
- [`Papers/arxiv_2302_09666/AllMergersLazy.lean`](Papers/arxiv_2302_09666/AllMergersLazy.lean) —
  Lazy upward/downward flag-based linear-time refinement (`LazyState`, `upChase`, `flushDown1`,
  `flushDown3`, `LazyAllMergers`) of Algorithm 7, proving linear bounds
  (`lazyAllMergers_upChaseSteps_le`, `lazyAllMergers_flags_card_le`) and exact equivalence
  (`lazyAllMergers_iff_isMerger`).
- [`Papers/arxiv_2302_09666/DagFilesystems.lean`](Papers/arxiv_2302_09666/DagFilesystems.lean) —
  Section 8.2 DAG unfolding (`DagPath`, `endEquiv`, `quotientEndEquiv`, `quotientParentDigraphIso`),
  the `infClassesDigraph` counterexample and sharp `WellFounded D.Adj` / finite-acyclic finiteness
  repairs, `DagFilesystem`, `≃`-invariant commands and mergers (`IsDagMerger`),
  operational/asynchronous DAG sync (`operational_sync_dag`, `async_sync_dag`), and quotient DAG
  commands (`DagCmd`, `dagCmdFinsetEquiv`).

## Key Verified Results

- **Fundamental ATF theorems (`Canonical.lean`, `UpdateAndRefluence.lean`)**: Equivalence of
  canonical sequences on the same set (`semEquiv_of_isCanonicalSeq`), non-breaking and applicability
  (`setApplicable_iff_claim1Cond`), state-based update detection (`eq_updateDetector_of_execSet_eq_some`),
  pairwise-to-joint refluence (`areJointlyRefluent_of_pairwise_areRefluent`), and the index-set
  refluence criterion (`areJointlyRefluent_iff_checkRefluentCond`).
- **Linear-time core algorithms (`BasicAlgorithms.lean`, `RefluenceAlgorithm.lean`,
  `MergerAlgorithm.lean`)**: Exact correctness and linear step/discard bounds for Tardos's `up`
  pointers (`algAddUp_spec`, `algAddUpTotalSteps_le`), canonical set checking/ordering, sequence
  canonization, refluence checking, and greedy merger generation (`isMerger_of_algMerger`,
  `isMerger_algMergerExtend`), plus proof that Code 5 cannot generate `ex3M₃`.
- **Complete all-mergers algorithms (`AllMergers.lean`, `AllMergersExtend.lean`,
  `AllMergersLazy.lean`)**: Complete classification of conflicts into Types (1)–(4), exact iff
  soundness/completeness of `AlgRandExtendMerger`, `AlgAllMergers`, and `LazyAllMergers` with
  `≤ 4 * |nodes|` upward chase steps and `≤ 3 * |nodes|` total flags.
- **DAG generalization (`DagFilesystems.lean`)**: Isomorphism between unfolded quotient and original
  digraph (`quotientParentDigraphIso`), full operational and asynchronous DAG merger theorems, and
  resolved Section 8.2 equivalence-class finiteness characterization.

## Formalization Notes

This note documents discrepancies found while formalizing Elod P. Csirmaz and Laszlo Csirmaz,
*"Synchronizing Many Filesystems in Near Linear Time"* (`arXiv:2302.09666v2`,
`synchronizing-v2.tex`), together with formalized counterexamples
and sharp repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 8.2: Finite Indegree Alone Does Not Imply Finite Equivalence Classes (`synchronizing-v2.tex:2869-2870`)

- **Source location**: Section 8.2 (*Filesystems on directed acyclic graphs*),
  `synchronizing-v2.tex:2869-2870` (`arXiv:2302.09666v2`):
  > "It is clear that $\simeq$ is an equivalence relation, and factoring the filesystem by $\simeq$ yields the DAG. If every vertex in the DAG has finite indegree, then the equivalence classes are also finite."
- **Mathematical discrepancy**: On an infinite directed acyclic graph in which every vertex is
  reachable from a source and every vertex has finite indegree, an equivalence class of
  source-rooted directed walks ending at the same vertex (`Papers.arxiv_2302_09666.endEquiv`)
  can still be infinite if the DAG admits an infinite backwards-directed chain (i.e., `D.Adj` is
  not well-founded).
- **Formalized counterexample (`Papers/arxiv_2302_09666/DagFilesystems.lean`)**:
  - `Papers.arxiv_2302_09666.infClassesDigraph` defines a directed graph on `ℕ ⊕ ℕ` with arcs
    `.inl n → .inr n` and `.inr (n + 1) → .inr n`.
  - `Papers.arxiv_2302_09666.isAcyclic_infClassesDigraph` proves it is acyclic.
  - `Papers.arxiv_2302_09666.forall_source_reachable_infClassesDigraph` proves every vertex is
    reachable from a directed source (`Papers.arxiv_2302_09666.isSource_inl_infClassesDigraph`).
  - `Papers.arxiv_2302_09666.finite_inNeighborSet_infClassesDigraph` proves every vertex has a
    finite in-neighborhood of cardinality at most `2`.
  - `Papers.arxiv_2302_09666.infinite_endEquiv_class_infClassesDigraph` proves that the
    `endEquiv` class `{p : DagPath infClassesDigraph | p.target = .inr 0}` is infinite.
- **Sharp repair and downstream recovery (`Papers/arxiv_2302_09666/DagFilesystems.lean`)**:
  - `Papers.arxiv_2302_09666.finite_endEquiv_class_of_wellFounded` proves that if `WellFounded D.Adj`
    holds and every vertex has a finite in-neighborhood, then every `endEquiv` target equivalence
    class `{p : DagPath D | p.target = v}` is finite (and
    `Papers.arxiv_2302_09666.forall_source_reachable_of_wellFounded` yields source reachability).
  - `Papers.arxiv_2302_09666.finite_endEquiv_class_of_finite_isAcyclic` shows that on any finite
    acyclic digraph (`[Finite V]`, `D.IsAcyclic`), both well-foundedness
    (`Papers.arxiv_2302_09666.wellFounded_adj_of_finite_isAcyclic`) and finite in-neighborhoods
    hold automatically, so every `endEquiv` class is finite.
  - `Papers.arxiv_2302_09666.dagCmdFinsetEquivOfWellFounded` and
    `Papers.arxiv_2302_09666.dagCmdFinsetEquivOfFiniteIsAcyclic` recover the finite quotient DAG
    command equivalence under the sharp hypotheses (while `Papers.arxiv_2302_09666.dagCmdFinsetEquiv`
    and `Papers.arxiv_2302_09666.execSet_liftDagCmds_spec` apply directly whenever each
    `endEquiv` class is finite).

### 2. Theorem 6 (State-Based Update Detector): Finite-Difference Guard on Infinite Namespaces (`synchronizing-v2.tex:921-929`)

- **Source location**: Section 3.1 (*Update detector*), Theorem 6 (`synchronizing-v2.tex:921-929`,
  `arXiv:2302.09666v2`): defines
  $A_{\Phi \to \Psi} = \{\langle n, \Phi(n), \Psi(n)\rangle : n \in \mathbb{N} \text{ and } \Phi(n) \neq \Psi(n)\}$
  and states that $A_{\Phi \to \Psi}$ is canonical and $A_{\Phi \to \Psi}\Phi = \Psi$.
- **Mathematical scope on infinite namespaces**: Because `Papers.arxiv_2302_09666.ForestNamespace`
  permits infinite namespaces (such as `Papers.arxiv_2302_09666.PathNode`), two arbitrary
  filesystems `Φ, Ψ : Filesystem N C` may differ at infinitely many nodes.
  - `Papers.arxiv_2302_09666.updateDetectorSet` and
    `Papers.arxiv_2302_09666.isCanonicalCmdSet_updateDetectorSet` formalize the unrestricted command
    set $A_{\Phi \to \Psi} \subseteq \mathrm{Cmd}(N, C)$ and prove its canonicity
    (`Papers.arxiv_2302_09666.IsCanonicalCmdSet`) on any `ForestNamespace N` with no finiteness
    hypothesis.
  - Finite-sequence execution (`execSet`, `SetApplicable`) acts on `Finset (Cmd N C)`.
    `Papers.arxiv_2302_09666.updateDetector` packages $A_{\Phi \to \Psi}$ as a `Finset (Cmd N C)`
    under the sharp guard `hfin : {n : N | Φ n ≠ Ψ n}.Finite` and proves
    `execSet (updateDetector Φ Ψ hfin) Φ = some Ψ` (`Papers.arxiv_2302_09666.execSet_updateDetector`).
    Conversely, `Papers.arxiv_2302_09666.finite_diff_of_execSet_eq_some` proves this finiteness
    guard is necessary whenever any `Finset` command set transforms `Φ` to `Ψ`, and
    `Papers.arxiv_2302_09666.updateDetectorFintype` discharges it automatically when `[Fintype N]`.
