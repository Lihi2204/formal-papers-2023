# Formalization of *C-open Sets on Topological Spaces* (`arXiv:2305.03166`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *C-open Sets on Topological Spaces*
- **Author(s)**: M. H. Alqahtani
- **Copyright**: Copyright © 2023 M. H. Alqahtani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.03166 (`arXiv:2305.03166v1`); arXiv math.GN (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

> **Refuted Claims Notice (`arXiv:2305.03166v1`):** Two compiled statements in `main.tex` do not hold in full generality as written and are formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
> 1. **Theorem 22(iv) — Converse Direction (`main.tex:296`)**: `Papers.arxiv_2305_03166.not_isCOpen_of_cBorder_eq_empty` (and `Papers.arxiv_2305_03166.not_isCOpen_iff_cBorder_eq_empty`), with Euclidean $\mathbb{R}$ witness `Papers.arxiv_2305_03166.complCantorSet_cBorder_eq_empty_not_isCOpen` and Fortissimo-sum witness `Papers.arxiv_2305_03166.fortissimoSum_cBorder_eq_empty_not_isCOpen`.
> 2. **Theorem 44 (`main.tex:470-473`)**: `Papers.arxiv_2305_03166.not_compactSpace_of_cContinuous_cCompactSpace` and `Papers.arxiv_2305_03166.constZeroUnitToReal_cContinuous_cCompactSpace_not_compactSpace`.
>
> All sound definitions, lemmas, theorems, corollaries, and concrete separation examples across Sections 2–4—together with standing-hypothesis non-vacuity witnesses and sharp repaired theorems for both discrepancies—are proved with zero `sorry`s. See `## Formalization Notes` below.

## Scope

This package formalizes M. H. Alqahtani's *C-open Sets on Topological Spaces* (`arXiv:2305.03166v1`) inside `namespace Papers.arxiv_2305_03166`, built on the general topological infrastructure in `PaperLib.Topology.GeneralizedOpen.COpen` and `Mathlib`. Every sound definition, lemma, theorem, corollary, and concrete separation example across Sections 2–4 is proved with zero `sorry`s under standard Lean axioms, and the two refuted claims in the source preprint are accompanied by public disproof theorems, counterexamples, standing-hypothesis non-vacuity witnesses, and sharp repaired theorems.

## Formalization Notes

**Counterexamples and Repairs (`arXiv:2305.03166v1`):**

- **Theorem 22(iv) — Converse Direction (`main.tex:296`, `arXiv:2305.03166v1`)**:
  Source claim: "$K$ is a $C$-open set if and only if $Bd^{C}(K)=\emptyset$." Formally disproved under standard Lean axioms in
  `Papers.arxiv_2305_03166.not_isCOpen_of_cBorder_eq_empty` (`¬ (∀ (X : Type) [TopologicalSpace X] (K : Set X), cBorder K = ∅ → IsCOpen K)`)
  and `Papers.arxiv_2305_03166.not_isCOpen_iff_cBorder_eq_empty` (`¬ (∀ (X : Type) [TopologicalSpace X] (K : Set X), IsCOpen K ↔ cBorder K = ∅)`),
  with Euclidean $\mathbb{R}$ counterexamples `Papers.arxiv_2305_03166.complCantorSet_cBorder_eq_empty_not_isCOpen`,
  `Papers.arxiv_2305_03166.cBorder_compl_cantorSet_eq_empty`, `Papers.arxiv_2305_03166.not_isCOpen_compl_cantorSet`,
  `Papers.arxiv_2305_03166.not_isCOpen_cInterior_compl_cantorSet`, and `Papers.arxiv_2305_03166.not_isCClosed_cClosure_cantorSet`,
  Fortissimo-sum counterexamples `Papers.arxiv_2305_03166.fortissimoSum_cBorder_eq_empty_not_isCOpen`,
  `Papers.arxiv_2305_03166.cBorder_range_inl_fortissimoSum_eq_empty`, `Papers.arxiv_2305_03166.not_isCOpen_range_inl_fortissimoSum_counterexample`,
  and `Papers.arxiv_2305_03166.not_isCOpen_cInterior_range_inl_fortissimoSum`, standing-hypothesis non-vacuity witness
  `Papers.arxiv_2305_03166.exists_isCOpen_and_cBorder_eq_empty_real`, valid forward implication
  `Papers.arxiv_2305_03166.cBorder_eq_empty_of_isCOpen` ($K \in CO(X) \implies \mathrm{Bd}^C(K) = \emptyset$), and sharp repair
  `Papers.arxiv_2305_03166.cBorder_eq_empty_iff_cInterior_eq` ($\mathrm{Bd}^C(K) = \emptyset \iff \mathrm{int}^C(K) = K$).
  Theorem 22(v)–(vii) and all subsequent results in Sections 3–4 are independent of the false converse and are proved unconditionally without omission.

- **Theorem 44 (`main.tex:470-473`, `arXiv:2305.03166v1`)**:
  Source claim: "Let $h:(X, \mathcal{T}) \to (Y,\mathcal{P})$ is $C$-continuous function and $(X, \mathcal{T})$ is $C$-compact, then $Y$ is compact." Formally disproved under standard Lean axioms in
  `Papers.arxiv_2305_03166.not_compactSpace_of_cContinuous_cCompactSpace` (`¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (h : X → Y), CContinuous h → CCompactSpace X → CompactSpace Y)`)
  and `Papers.arxiv_2305_03166.constZeroUnitToReal_cContinuous_cCompactSpace_not_compactSpace` (`fun _ : Unit ↦ (0 : ℝ)`),
  with standing-hypothesis non-vacuity witness `Papers.arxiv_2305_03166.exists_cContinuous_cCompactSpace_witness`
  and sharp repaired theorems `Papers.arxiv_2305_03166.isCompact_range_of_cContinuous_cCompactSpace` (compactness of `Set.range h`)
  and `Papers.arxiv_2305_03166.compactSpace_of_cContinuous_surjective_cCompactSpace` (assuming `Function.Surjective h`).
  All subsequent preservation theorems in Section 4 explicitly assume surjectivity and are proved unconditionally without omission.

**Statement and Proof Notes:**

1. **Definition 9(i) and proof remarks on $\mathrm{int}^C(K)$ and $\mathrm{cl}^C(K)$ (`main.tex:171, 191-192, 242, 277`, `arXiv:2305.03166v1`)**:
   Definition 9(i) describes $\mathrm{int}^C(K)$ as "the largest $C$-open set contained in $K$", and the proofs of Theorems 11, 17(v), and 20(i) treat $\mathrm{int}^C(K)$ as $C$-open or $\mathrm{cl}^C(K)$ as $C$-closed. Because $CO(X)$ is closed under finite unions (Theorem 7) rather than arbitrary unions, $\mathrm{int}^C(K)$ is always open (`TopologicalSpace.isOpen_cInterior`) and $\mathrm{cl}^C(K)$ is always closed (`TopologicalSpace.isClosed_cClosure`), yet $\mathrm{int}^C(K)$ need not be $C$-open (`not_isCOpen_cInterior_compl_cantorSet`, `not_isCOpen_cInterior_range_inl_fortissimoSum`) and $\mathrm{cl}^C(K)$ need not be $C$-closed (`not_isCClosed_cClosure_cantorSet`). Theorems 11, 17(v), and 20(i) hold as stated and are proved directly from the union/intersection definitions without assuming $\mathrm{int}^C(K) \in CO(X)$ or $\mathrm{cl}^C(K) \in CC(X)$.

2. **Theorem 7 proof (`main.tex:142`, `arXiv:2305.03166v1`)**:
   In the proof of Theorem 7, the text writes $\mathrm{cl}(\bigcup_{i=1}^n K_i) \setminus \bigcup_{i=1}^n K_i = \bigcup_{i=1}^n (\mathrm{cl}(K_i) \setminus K_i)$. Only the inclusion $\subseteq$ holds in general (which suffices for countability); equality fails in Euclidean $\mathbb{R}$ for the $C$-open intervals $K_1 = (0, 1)$ and $K_2 = (0, 2)$ because $1 \in (\mathrm{cl}(K_1) \setminus K_1) \cap K_2$ (`not_closure_union_sdiff_eq_union_closure_sdiff_real`).

3. **Example 16 prose (`main.tex:224`, `arXiv:2305.03166v1`)**:
   The prose remarks that "any $C$-open set in $(\mathbb{R}, \mathcal{U})$ is an open interval or $\mathbb{R} \setminus F$, where $F$ is any countable closed set." In fact, $(0, 1) \cup (2, 3)$ is $C$-open in $\mathbb{R}$ (`isCOpen_Ioo_0_1_union_2_3_real`) without being an open interval or the complement of a countable closed set (`not_interval_or_compl_countable_Ioo_0_1_union_2_3_real`). The example's main assertion $D^C(K \cap H) \nsupseteq D^C(K) \cap D^C(H)$ for $K = (1, 2), H = (2, 3)$ holds (`not_inter_cDerivedSet_subset_cDerivedSet_inter_real`).

4. **$C$-open and $C$-closed maps (`main.tex:391`, `arXiv:2305.03166v1`)**:
   Canonical `PaperLib` predicates `TopologicalSpace.IsCOpenMap` ($\forall U, \text{IsOpen } U \to \text{IsCOpen } (h '' U)$) and `TopologicalSpace.IsCClosedMap` ($\forall V, \text{IsClosed } V \to \text{IsCClosed } (h '' V)$) formalize the image conditions directly; in Theorems 43 and 46, both `CContinuous h` and `IsCOpenMap h` are explicitly assumed as stated in `main.tex`.

5. **Example 49 prose (`main.tex:519`, `arXiv:2305.03166v1`)**:
   In the overlapping interval topology on $[-1, 1]$ generated by $[-1, b)$ ($b > 0$) and $(a, 1]$ ($a < 0$), the prose states "Then all sets of the form $(a, b)$ are also open." Open intervals $(a, b)$ with $a < 0 < b$ are indeed open (`isOpen_overlapping_Ioo_of_neg_lt_pos`), whereas nonempty intervals avoiding $0$—such as $(1/4, 1/2)$—are not open (`not_isOpen_overlapping_Ioo_quarter_half`) because every nonempty open set contains $0$ (`zero_mem_of_isOpen_nonempty_overlapping`). The example's main conclusions (compactness of the space and failure of $C$-compactness and $F$-compactness) hold (`compactSpace_overlappingInterval`, `not_cCompactSpace_overlappingInterval`, `not_fCompactSpace_overlappingInterval`).

## Module Layout

| Paper Section | Lean Module | Contents |
| :--- | :--- | :--- |
| General Theory | [`PaperLib.Topology.GeneralizedOpen.COpen`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/GeneralizedOpen/COpen.lean) | Reusable definitions and calculus of $F$-open, $F$-closed, $C$-open, $C$-closed sets, $C$-operators, $C$-continuity, $C$-homeomorphisms, and $C$-/$F$-covering properties |
| Umbrella | [`Papers.arxiv_2305_03166`](Papers/arxiv_2305_03166/) | Top-level module re-exporting Sections 2–4 |
| Section 2 | [`COpenSets.lean`](Papers/arxiv_2305_03166/COpenSets.lean) | Families $CO(X)$ and $CC(X)$, frontier and complement dualities, comparisons with open, closed, $F$-open, $F$-closed, regular open, and regular closed sets, finite union/intersection closure, and concrete topologies on $\mathbb{R}$ |
| Section 3 | [`COperators.lean`](Papers/arxiv_2305_03166/COperators.lean) | $C$-interior, $C$-closure, $C$-derived set, $C$-border, $C$-frontier, and $C$-exterior operators, their Kuratowski, lattice, and complement dualities, separation witnesses, formal disproofs of Theorem 22(iv) converse, and Euclidean/Fortissimo counterexamples |
| Section 4 | [`CContinuityAndCompactness.lean`](Papers/arxiv_2305_03166/CContinuityAndCompactness.lean) | $C$-continuity, $C$-open/closed maps, $C$-homeomorphisms, $C$-compactness, ambient-cover subset $C$-compactness (`IsCCompactSubset`), $C$-Lindelöfness, $C$-countable compactness, surjection preservation, co-countable and overlapping-interval examples, and Theorem 44 disproof and repairs |
| Metadata | [`formalization.yaml`](formalization.yaml) | Machine-readable `v0.4` formalization provenance and status metadata |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2305_03166
```
