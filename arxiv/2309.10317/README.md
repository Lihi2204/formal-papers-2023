# Formalization of `arXiv:2309.10317`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guangjun Zhu and Hong Wang, *Projective dimension and regularity of edge
ideals of some vertex-weighted oriented unicyclic graphs* (`arXiv:2309.10317v1`, September 2023),
built on canonical `Digraph`, `MvPolynomial.weightedEdgeIdeal`, `MvPolynomial.polarizeIdeal`, and
graded minimal free resolution (`TauCeti.polyReg`, `TauCeti.polyPd`, `TauCeti.IsBettiSplitting`,
`Ideal.depth`) carriers inside `namespace Papers.arxiv_2309_10317`.

All definitions, lemmas, theorems, corollaries, worked examples, literal counterexamples,
and joint non-vacuity witnesses are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms or imported external pillars. As
documented in [Formalization Notes](#formalization-notes), Theorem 1.2, Theorem 3.5, and
Corollary 3.6 omit the directed-cycle and outward-rooted-tree orientation hypotheses required by
their proof (the literal statements fail on `ce4Digraph` as shown by `thm_4_literal_disproof` and
`cor_3_literal_disproof`), and are formalized under the repaired structural predicate
`IsOrientedUnicyclic`.

## Formalization Notes

- **Standing weight & non-degeneracy conventions**: Following `main.tex:645,735`, every source
  vertex (`D.IsSource v`) carries weight `w v = 1` (and all vertex weights satisfy `1 ≤ w v`).
  Non-isolated vertices (`D.activeVertices`) in `lem_8_weightedRootedForest` and nontrivial edge
  sets (`∃ u v, D.Adj u v`, encoded inside `IsOrientedUnicyclic` for tree components) rule out
  degenerate zero-edge or isolated-vertex ideals where `I(D) = ⊥` or `|E(D)| = 0`.
- **Statement discrepancies & repairs**: Theorem 1.2, Theorem 3.5, and Corollary 3.6 are repaired
  under `IsOrientedUnicyclic D` alongside formal counterexamples refuting the literal unconstrained
  statements on `ce4Digraph`, and `lem_4_disjointSum_ideal` (Lemma 2.6) retains the properness
  hypotheses `I₁ ≠ ⊤, I₂ ≠ ⊤` inherited from Lemma 2.4 and Lemma 2.5.

Formalization target: Guangjun Zhu and Hong Wang, *Projective dimension and regularity of edge
ideals of some vertex-weighted oriented unicyclic graphs*, `arXiv:2309.10317v1` (September 2023,
`main.tex`).

### 1. Omitted orientation hypotheses in Theorem 1.2, Theorem 3.5, and Corollary 3.6

- **Compiled statement**: Theorem 1.2 (`main.tex:671–677`), Theorem 3.5 (`main.tex:1092–1098`),
  and Corollary 3.6 (`main.tex:1115–1118`) state that for any vertex-weighted oriented unicyclic
  graph $D = (V(D), E(D), w)$ (with $m$ connected components) satisfying $w(x) \ge 2$ whenever
  $d(x) \neq 1$:
  $$\mathrm{reg}(I(D)) = \sum_{x \in V(D)} w(x) - |E(D)| + 1, \qquad
    \mathrm{pd}(I(D)) = |E(D)| - 1, \qquad
    \mathrm{depth}(I(D)) = m.$$
- **Note**: Section 2 (`main.tex:703–724`) defines an *oriented graph* as any orientation of
  a simple graph, distinguishes *oriented trees* (polytrees) from *rooted trees* (all edges
  oriented away from the root by convention at `main.tex:722–723`), and defines an *oriented cycle*
  as a directed cycle (`main.tex:717–718`). Indeed, Example 3.8 (`main.tex:1137`) and Example 3.9
  (`main.tex:1143`) explicitly refer to graphs whose unique cycle is not a directed cycle as
  *"vertex-weighted oriented unicyclic graph[s]"*. However, the proof of Theorem 3.5
  (`main.tex:1099–1112`) reduces to Lemma 3.2 (which assumes *rooted* forests) and Theorem 3.4
  (which assumes a *directed* cycle with outward-oriented attached *rooted* forests). Without those
  structural orientation hypotheses (and nontriviality of tree components so $I(D_i) \neq 0$), the
  literal formulas fail even for connected oriented unicyclic graphs satisfying every standing and
  explicit hypothesis ($1 \le w(v)$, $w(s) = 1$ at sources per `main.tex:645,735`,
  $d(v) \neq 1 \implies w(v) \ge 2$, and no isolated vertices).
- **Counterexample (`Papers/arxiv_2309_10317/Witnesses.lean`)**:
  - `Papers.arxiv_2309_10317.ce4Digraph` on `Fin 4` with arcs
    $0 \to 1, 1 \to 2, 0 \to 2, 3 \to 0$ (whose unique 3-cycle is acyclic rather than directed, with
    one connected component and $|E| = |V| = 4$) and weights `ce4Weight = ![2, 2, 2, 1]` (vertex
    `3` is the unique source and has $d(3) = 1, w(3) = 1$; vertices `0, 1, 2` have $d(v) \ge 2$
    and $w(v) = 2$).
  - `Papers.arxiv_2309_10317.thm_4_and_cor_3_literal_counterexample` proves under standard Lean
    axioms that $\mathrm{reg}(I(D)) = 5 \neq 7 - 4 + 1 = 4$, $\mathrm{pd}(I(D)) = 2 \neq 4 - 1 = 3$,
    and $\mathrm{depth}(I(D)) = 2 \neq 1 = m$.
  - `Papers.arxiv_2309_10317.thm_4_literal_disproof` and
    `Papers.arxiv_2309_10317.cor_3_literal_disproof` formally refute the universally quantified
    literal statements over every field `k : Type`.
- **Amended formalization (`Papers/arxiv_2309_10317/Defs.lean`, `MainResults.lean`)**:
  `Papers.arxiv_2309_10317.IsOrientedUnicyclic` characterizes the intended oriented unicyclic
  graphs (one weakly connected component satisfying `IsAttachedUnicyclic` and all remaining
  components nontrivial outward-directed `Digraph.IsRootedTree`s). Under `IsOrientedUnicyclic D`
  (plus $1 \le w$, $w(s) = 1$ at sources, $d(v) \neq 1 \implies w(v) \ge 2$ for non-sources),
  `Papers.arxiv_2309_10317.thm_4_isOrientedUnicyclic` and
  `Papers.arxiv_2309_10317.cor_3_depth_isOrientedUnicyclic` (and `_fintype`) prove the exact
  formulas.

### 2. Inherited properness, non-degeneracy, and source-exemption hypotheses in Lemma 2.6 and Lemma 3.2

- **Lemma 2.6 (`main.tex:812–820`)**: Stated for *"two non-zero homogeneous ideals"*
  $I \subseteq S_1, J \subseteq S_2$, while line `811` derives it from Lemma 2.4 and Lemma 2.5,
  both of which assume proper nonzero ideals ($I \neq 0, I \neq S_1$; `main.tex:792,803`). When
  $I_1 = \top$, $I_1 + I_2 = \top$ has $\mathrm{pd}(\top) = 0 \neq
  \mathrm{pd}(\top) + \mathrm{pd}(I_2) + 1$ and (for $I_2 = (x_0^2)$) $\mathrm{reg}(\top) + 1 = 1
  \neq 0 + 2$, as proved in `Papers.arxiv_2309_10317.lem_4_literal_counterexample` and
  `lem_4_literal_disproof`. `Papers.arxiv_2309_10317.lem_4_disjointSum_ideal` explicitly retains
  the inherited `I₁ ≠ ⊤, I₂ ≠ ⊤` hypotheses.
- **Lemma 3.2 (`main.tex:896–902`)**: Implicitly requires at least one arc
  (`∃ u v, D.Adj u v`), no isolated vertices (`∀ v, v ∈ D.activeVertices`), and restricting
  $d(v) \neq 1 \implies w(v) \ge 2$ to non-sources (`¬ D.IsSource v`), which weakens the weight
  hypothesis (strengthening the theorem) so as not to contradict the standing convention
  $w(s) = 1$ at sources (`main.tex:645,735`) of out-degree $\ge 2$ — as used in the paper's own
  proof of Theorem 3.4 on $D \setminus e$ (`main.tex:965–973`).
  `Papers.arxiv_2309_10317.lem_8_weightedRootedForest` includes these conditions
  (`lem_8_weightedRootedTree` automatically rules out isolated vertices when an arc exists);
  `Witnesses.lean` provides a joint non-vacuity witness with a degree-2 out-star source
  (`lem_8_witness_star_forest`) and formal necessity counterexamples
  (`lem_8_empty_counterexample`, `lem_8_isolated_counterexample`,
  `lem_8_source_weight_counterexample`, `lem_8_source_exemption_vacuity`). The same non-source
  exemption in `hw_deg` is retained in `thm_4_isOrientedUnicyclic` and
  `cor_3_depth_isOrientedUnicyclic` for nontrivial rooted-tree components.

### Minor Typographical Notes

- Corollary 3.6 (`main.tex:1116`): prints `$mm$` for `$m$` connected components.
- Proof of Theorem 3.4, Case (2)(i) (`main.tex:1065–1067`): omits the intermediate
  $y_{s,\ell+1}, \dots, y_{s,t_s}$ and $(t_s - \ell)$ terms in $\mathrm{reg}(L_2)$ and $|E(H)|$
  that appear in lines `1057–1059` and `1073–1075`.

## Source & Attribution

- **Title**: *Projective dimension and regularity of edge ideals of some vertex-weighted oriented unicyclic graphs*
- **Author(s)**: Guangjun Zhu, Hong Wang
- **Copyright**: Copyright © 2023 Guangjun Zhu, Hong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10317v1 (`arXiv:2309.10317v1`, September 2023); arXiv math.AC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2309_10317/Defs.lean` | Monomial colon and squarefree polarization calculus, Section 2 preliminaries, digraph union (Definition 3.1), and unicyclic predicates (`IsDirectedCycle`, `IsAttachedUnicyclic`, `IsOrientedUnicyclic`) |
| `Papers/arxiv_2309_10317/WeightedForestCycle.lean` | Digraph cycle/tree structure lemmas, weighted rooted forests (Lemma 3.2), and weighted directed cycles (Lemma 3.3) |
| `Papers/arxiv_2309_10317/UnicyclicTheorem.lean` | Connected attached oriented unicyclic formula (Theorem 3.4 / Theorem 1.1) and explicit `C_n ∪ (⋃ j, T_j)` union theorems |
| `Papers/arxiv_2309_10317/MainResults.lean` | Iterated disjoint-sum Künneth formulas, repaired oriented unicyclic graphs (Theorem 3.5 / Theorem 1.2), and Auslander–Buchsbaum depth (Corollary 3.6) |
| `Papers/arxiv_2309_10317/SquarefreeEval.lean` | Reusable squarefree Betti-splitting, disjoint-block Künneth evaluation, and arc-list digraph enumeration helpers |
| `Papers/arxiv_2309_10317/Examples.lean` | Explicit polarization of a weighted 4-cycle (Example 2.9) and weight-condition counterexample (Example 3.7) |
| `Papers/arxiv_2309_10317/DirectionExamples.lean` | Direction-selection counterexamples (Example 3.8 and Example 3.9) |
| `Papers/arxiv_2309_10317/Witnesses.lean` | Joint non-vacuity witnesses (Lemma 3.2, Theorem 3.4, Theorem 3.5, Corollary 3.6) and literal counterexamples for Lemma 2.6, Lemma 3.2, Theorem 3.5, and Corollary 3.6 |

## Source Correspondence (`main.tex`)

| Compiled item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition 2.1 (`761–766`) | `TauCeti.IsBettiSplitting` |
| Lemma 2.2 (`771–776`) | `Papers.arxiv_2309_10317.lem_1_bettiSplitting`, `lem_1_bettiSplitting_principal` |
| Corollary 2.3 (`779–785`) | `Papers.arxiv_2309_10317.cor_1_bettiSplitting_reg_pd` |
| Lemma 2.4 (`790–798`) | `Papers.arxiv_2309_10317.lem_2_ideal_quotient_shift` |
| Lemma 2.5 (`800–808`) | `Papers.arxiv_2309_10317.lem_3_disjointSum_quotient` |
| Lemma 2.6 (`812–820`) | `Papers.arxiv_2309_10317.lem_4_disjointSum_ideal`, `disjointSum_fin_succ`, `disjointSum_fintype` (literal counterexample: `lem_4_literal_counterexample`, `lem_4_literal_disproof`) |
| Lemma 2.7 (`824–831`) | `Papers.arxiv_2309_10317.lem_5_mul_monomial` |
| Definition 2.8 (`834–843`) | `MvPolynomial.polarizeIdeal`, `polarizeIdeal_weightedEdgeIdeal_eq_squarefreeFamily` |
| Example 2.9 (`849–851`) | `Papers.arxiv_2309_10317.exm_1_polarization` |
| Lemma 2.10 (`857–865`) | `Papers.arxiv_2309_10317.lem_6_polarization_invariance` |
| Lemma 2.11 (`869–876`) | `Papers.arxiv_2309_10317.lem_7_ses_bounds` |
| Definition 3.1 (`886–890`) | `Papers.arxiv_2309_10317.digraphUnion` |
| Lemma 3.2 (`896–902`) | `Papers.arxiv_2309_10317.lem_8_weightedRootedForest`, `lem_8_weightedRootedTree` (witness & necessity: `lem_8_witness_star_forest`, `lem_8_empty_counterexample`, `lem_8_isolated_counterexample`, `lem_8_source_weight_counterexample`, `lem_8_source_exemption_vacuity`) |
| Lemma 3.3 (`904–910`) | `Papers.arxiv_2309_10317.lem_9_weightedDirectedCycle` |
| Theorem 1.1 (`661–669`), Theorem 3.4 (`917–925`) | `Papers.arxiv_2309_10317.thm_3_isAttachedUnicyclic`, `isAttachedUnicyclic_cycle_union_rootedForests`, `thm_3_cycle_union_rootedForests`, `thm_3_cycle_union_rootedTrees` |
| Theorem 1.2 (`671–677`), Theorem 3.5 (`1092–1098`) | `Papers.arxiv_2309_10317.thm_4_isOrientedUnicyclic` (repaired; literal disproofs: `thm_4_and_cor_3_literal_counterexample`, `thm_4_literal_disproof`) |
| Corollary 3.6 (`1115–1118`) | `Papers.arxiv_2309_10317.cor_3_depth_isOrientedUnicyclic`, `cor_3_depth_isOrientedUnicyclic_fintype` (repaired; literal disproof: `cor_3_literal_disproof`) |
| Example 3.7 (`1126–1131`) | `Papers.arxiv_2309_10317.exm_3_counterexample_weight` |
| Example 3.8 (`1136–1140`) | `Papers.arxiv_2309_10317.exm_6_counterexample_direction` |
| Example 3.9 (`1142–1146`) | `Papers.arxiv_2309_10317.example_7_counterexample_direction` |
