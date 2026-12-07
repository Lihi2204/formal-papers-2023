# On Zagreb Indices of Graphs (`arXiv:2305.05878`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Batmend Horoldagva and Kinkar Chandra Das, *On Zagreb indices of graphs* (`arXiv:2305.05878`), covering the compiled manuscript in main.tex through `\end{document}` (line 386; lines 387–462 after `\end{document}` belong to a separate manuscript and are excluded).

## Formalization Notes

The notes below record two mathematical discrepancies identified during the formalization of the proof of Theorem `\label{1k1}` in Section 2 of Batmend Horoldagva and Kinkar Chandra Das, *On Zagreb indices of graphs* (`arXiv:2305.05878`, compiled manuscript in main.tex through `\end{document}` on line 386), together with compiling Lean counterexamples in [WitnessesAndErrata.lean](Papers/arxiv_2305_05878/WitnessesAndErrata.lean) and the repaired constructive proof in [MainResults.lean](Papers/arxiv_2305_05878/MainResults.lean).

The headline statements of Section 2 (Lemmas `\label{1r1}` and `\label{1r2}`, Theorem `\label{1k1}`, Corollary `\label{1k2}`, and the unlabeled corollary $|C_n| > |\mathcal{G}_n|/2$) remain valid for all $n > 3$ under both the cleared-denominator full-$\mathcal{G}_n$ convention and the positive-edge convention.

---

### 1. Non-uniqueness of the preimage of $H \cong K_n - e$ in the strict-inequality step

- **Source location (`arXiv:2305.05878`)**: Section 2, Proof of Theorem `\label{1k1}`, main.tex, lines 291–298 (specifically line 297).
- **Compiled statement in source**: To establish strict inequality $|A| + |B| < |C|$ for $n > 3$, the proof selects $H \cong K_n - e$ ($e \in E(K_n)$), shows $H \in C$ and $\overline{H} \cong K_2 \cup (n - 2)K_1 \in C$, and asserts on line 297:
  > *"Otherwise, there is a graph $G$ in $A \cup B$ corresponds to $H$ in $C$. Then by Lemma \ref{1r1}, we have $\overline{G} \cong H$, that is, $G \cong \overline{H} \in C$, a contradiction as $G \in A \cup B$."*
- **Note**: Earlier in the proof (lines 279 and 285), the correspondence maps **irregular** graphs $G \in A \cup B$ to $\overline{G}$ via Lemma `\label{1r1}`, whereas it maps **regular** graphs $G \in B$ via single-edge deletion $G - e$ via Lemma `\label{1r2}`(i). For every $n > 3$, the complete graph $G = K_n$ is $(n - 1)$-regular with $m = \binom{n}{2} > 0$ edges and satisfies
  $$\frac{M_1(K_n)}{n} = (n - 1)^2 = \frac{M_2(K_n)}{m},$$
  so $K_n \in B$ (and $K_n \in B^+$). Under single-edge deletion, $K_n$ corresponds to $K_n - e \cong H \in C$, whereas $\overline{K}_n$ has $0$ edges while $H$ has $\binom{n}{2} - 1 \ge 5$ edges, so $\overline{K}_n \not\cong H$. Thus $H = K_n - e$ does lie in the image of $A \cup B$ (as the image of $K_n \in B$).
- **Compiling Lean counterexamples** ([WitnessesAndErrata.lean](Papers/arxiv_2305_05878/WitnessesAndErrata.lean)):
  - `Papers.arxiv_2305_05878.erratum_one_counterexample_fin_four`: concrete order-$4$ counterexample with $G = K_4$ (`3`-regular, `6` edges, `inZagrebClassB G`, `inZagrebPosClassB G`) and $H = K_4 - e$ (`inZagrebClassC H`, `5` edges), proving `Nonempty (G.deleteEdges {s(0, 1)} ≃g H)` and `¬ Nonempty (Gᶜ ≃g H)`.
  - `Papers.arxiv_2305_05878.erratum_one_counterexample`: general counterexample for every $n > 3$ with $G = K_n \in B_n^+$ and $H = K_n - e \in C_n$.
- **Repaired construction and proof** ([MainResults.lean](Papers/arxiv_2305_05878/MainResults.lean)):
  - For $n > 4$, $H' = K_2 \cup (n - 2)K_1$ (`singleEdgeGraph n`) lies in $C_n$ (`inZagrebClassC_singleEdgeGraph`) and has $n - 2 \ge 3$ isolated vertices, so it cannot be isomorphic to $G - e$ for any regular graph $G$ (which has at most two vertices of degree $r - 1$ and all remaining vertices of degree $r$), while its complement $K_n - e \in C_n$ (`inZagrebClassC_compl_singleEdgeGraph`) rules out $\overline{G_2}$ for $G_2 \in A \cup B$ (`singleEdgeGraph_notMem_image`).
  - For $n = 4$ (where $K_2 \cup 2K_1 \cong 2K_2 - e$ is the image of $2K_2 \in B_4$), the paw graph $H' = K_4 - \{13, 23\}$ (`pawGraph`) lies in $C_4$ (`inZagrebClassC_pawGraph`), has vertex degrees $(3, 2, 2, 1)$ whose maximum-to-minimum spread $3 - 1 = 2 > 1$ rules out $G - e$ for any regular graph $G$, and has complement $P_3 \cup K_1 \in C_4$ (`inZagrebClassC_compl_pawGraph`), ruling out $\overline{G_2}$ (`pawGraph_notMem_image`).
  - Combining both cases yields the unconditional strict inequality `theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC` in [MainResults.lean](Papers/arxiv_2305_05878/MainResults.lean).

---

### 2. Regular-graph surgery on edgeless graphs and mixed surgery collisions

- **Source location (`arXiv:2305.05878`)**: Section 2, Proof of Theorem `\label{1k1}`, main.tex, lines 279 and 285–287.
- **Compiled statement in source**: Line 279 notes that for a regular graph $G$, Lemma `\label{1r2}` gives $G - e \in C$ ($e \in E(G)$) and $G + e \in C$ ($e \notin E(G)$). Line 285 states:
  > *"When $G_1$ and $G_2$ are both regular, then by Lemma \ref{1r2}, $H_1$ and $H_2$ are not isomorphic. Otherwise, one of them ($G_1$ or $G_2$) is regular and the other one is irregular. Without loss of generality, we can assume that $G_1$ is regular and $G_2$ is irregular. Then $H_1 \cong G_1 - e$ for some $e \in E(G_1)$ and $H_2 \cong \overline{G_2}$."*
- **Note**:
  1. *Edgeless regular graph ($0$-regular)*: Under the partition $|A| + |B| + |C| = |\mathcal{G}_n|$ (line 185), the $0$-regular edgeless graph $G_0 = \overline{K}_n$ lies in $B$ (with cleared denominators $m\,M_1(\overline{K}_n) = 0 = n\,M_2(\overline{K}_n)$), and satisfies $E(\overline{K}_n) = \emptyset$, so no edge $e \in E(G_1)$ exists to form $G_1 - e$.
  2. *Non-injectivity under mixed surgery and missing reconstruction argument*: Lemma `\label{1r2}` establishes class membership in $C$ rather than isomorphism reconstruction ($G_1 - e_1 \cong G_2 - e_2 \implies G_1 \cong G_2$). Moreover, if one maps $\overline{K}_n$ via edge addition $\overline{K}_n + e$ (or mixes $G + e$ and $G - e$ across different regular graphs in $B$), distinct regular graphs collide in $C$: at order $n = 4$, $\overline{K}_4 \in B_4$ and $2K_2 \in B_4^+$ are non-isomorphic yet $\overline{K}_4 + e \cong K_2 \cup 2K_1 \cong 2K_2 - e$; even among positive-edge regular graphs ($m > 0$), $C_4 \in B_4^+$ ($2$-regular) and $K_4 \in B_4^+$ ($3$-regular) are non-isomorphic yet $C_4 + e \cong K_4 - e$.
- **Compiling Lean counterexamples** ([WitnessesAndErrata.lean](Papers/arxiv_2305_05878/WitnessesAndErrata.lean)):
  - `Papers.arxiv_2305_05878.erratum_two_edgeless_no_edge`: proves for all $n > 3$ that $G_0 = \overline{K}_n$ satisfies `G₀.IsRegular` and `inZagrebClassB G₀` while `G₀.edgeFinset = ∅`.
  - `Papers.arxiv_2305_05878.erratum_two_mixed_surgery_collision`: proves both order-$4$ surgery collisions $(\overline{K}_4 + e) \simeq_g (2K_2 - e)$ between $\overline{K}_4 \in B_4$ and $2K_2 \in B_4^+$ and $(C_4 + e) \simeq_g (K_4 - e)$ between $C_4, K_4 \in B_4^+$.
- **Repaired construction and proof** ([Complement.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/Complement.lean) and [MainResults.lean](Papers/arxiv_2305_05878/MainResults.lean)):
  - `SimpleGraph.IsRegularOfDegree.nonempty_iso_of_deleteEdge_iso` proves reconstruction for single-edge deletions of positive-degree regular graphs ($r_1, r_2 \ge 1$, $n > 3$): $(G_1 - e_1) \cong (G_2 - e_2)$ implies $G_1 \cong G_2$ because $n \cdot \max_v d_{G_i - e_i}(v) = n r_i$ recovers $r_1 = r_2$ and the unique two vertices of degree $r_i - 1$ identify the deleted edge.
  - `zagrebInjection` sends irregular $G \in A \cup B$ to $\overline{G}$, positive-edge regular $G \in B^+$ uniformly to $G - e$, and the unique edgeless graph $\overline{K}_n \in B$ to $P_3 \cup (n - 3)K_1$ (`pathThreePlusIsolated n`), whose degree spread $2 - 0 = 2 > 1$ prevents collisions with $G - e$ and whose complement in $C_n$ prevents collisions with $\overline{G_2}$. Both `theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC` and the positive-edge variant `theorem_card_zagrebPosClassA_add_card_zagrebPosClassB_lt_card_zagrebPosClassC` follow under standard Lean axioms.

## Source & Attribution

- **Title**: *On Zagreb indices of graphs*
- **Author(s)**: Batmend Horoldagva, Kinkar Chandra Das
- **Copyright**: Copyright © 2023 Batmend Horoldagva, Kinkar Chandra Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05878 (`arXiv:2305.05878v1`); MATCH Commun. Math. Comput. Chem. 85 (2021) 295-301
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For a finite simple graph $G = (V, E)$ with $n = |V|$ vertices and $m = |E|$ edges, the first and second Zagreb indices are
$$M_1(G) = \sum_{v \in V} d_G(v)^2 \qquad \text{and} \qquad M_2(G) = \sum_{uv \in E} d_G(u)\,d_G(v).$$
The unlabeled simple graphs $\mathcal{G}_n$ of order $n$ are partitioned into three disjoint classes $A_n, B_n, C_n \subseteq \mathcal{G}_n$ according to whether $M_1(G)/n$ is strictly greater than, equal to, or strictly less than $M_2(G)/m$ (formalized via cleared denominators $m\,M_1(G) \lesseqgtr n\,M_2(G)$ so that $\overline{K}_n \in B_n$ preserves $|A_n| + |B_n| + |C_n| = |\mathcal{G}_n|$, alongside explicit positive-edge subclasses $A_n^+, B_n^+, C_n^+$).

### Scope and Conditional Hypotheses

- **Proved results**: All definitions, lemmas, the main theorem, and both corollaries in Sections 1 and 2 (`\label{1r1}`, and the unlabeled corollary $|C_n| > |\mathcal{G}_n|/2$) are formalized and proved in Lean 4.
- **Open conjecture**: Conjecture `\label{1pk1}` ($|A_n| < |B_n|$) is an open conjecture and is formalized as explicit `Prop` predicates (`ZagrebRatioConjectureFor` and `ZagrebRatioConjecture`), together with unconditional proofs for all $0 < n \le 4$ (`zagrebRatioConjectureFor_of_pos_le_four`) and conditional theorems assuming `ZagrebRatioConjecture`.
- **Section 2 proof discrepancy repairs**: Two proof steps in the source proof of Theorem `\label{1k1}` (`main.tex`, lines 285–287 and line 297) contain mathematical discrepancies; see `## Formalization Notes` and [WitnessesAndErrata.lean](Papers/arxiv_2305_05878/WitnessesAndErrata.lean) for details, compiling counterexamples, and the repaired constructive injection `zagrebInjection`.

## Module Organization & Source Mapping

| Source Location (`arXiv:2305.05878`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1 (lines 171–175), Eqs. `(1)`–`(3)` | Zagreb indices $M_1, M_2$, Cauchy–Schwarz regularity defect, $M_1(G^c)$, $M_2(G^c)$, single-edge surgery, and regular-graph reconstruction | [`PaperLib.Combinatorics.TopologicalIndex.Complement`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/Complement.lean): `four_mul_card_edgeFinset_sq_lt_card_mul_firstZagrebIndex_of_not_isRegular`, `firstZagrebIndex_compl`, `secondZagrebIndex_compl`, `card_mul_secondZagrebIndex_compl_sub`, `IsRegularOfDegree.nonempty_iso_of_deleteEdge_iso` |
| Section 1 (lines 179–185) | Zagreb ratio classes $A, B, C$, positive-edge subclasses $A^+, B^+, C^+$, and partition $|A_n| + |B_n| + |C_n| = |\mathcal{G}_n|$ | [`Classes`](Papers/arxiv_2305_05878/Classes.lean): `inZagrebClassA/B/C`, `zagrebClassA/B/C`, `zagrebPosClassA/B/C`, `card_zagrebClassA_add_card_zagrebClassB_add_card_zagrebClassC` |
| Section 2, Lemma `\label{1r1}` | $G \in A \implies \overline{G} \in C$; irregular $G \in B \implies \overline{G} \in C$ ($n > 1$) | [`Classes`](Papers/arxiv_2305_05878/Classes.lean): `lemma_compl_of_inZagrebClassA`, `lemma_compl_of_not_isRegular_of_inZagrebClassB` |
| Section 2, Lemma `\label{1r2}` | Regular $G$ ($n > 3$) $\implies G - e \in C$ and $G + e \in C$ | [`Classes`](Papers/arxiv_2305_05878/Classes.lean): `lemma_deleteEdge_of_isRegular`, `lemma_deleteEdge_mem_of_isRegular`, `lemma_sup_edge_of_isRegular`, `lemma_sup_edge_mem_of_isRegular` |
| Section 2, Theorem `\label{1k1}` | Main inequality $|A_n| + |B_n| < |C_n|$ (and $|A_n^+| + |B_n^+| < |C_n^+|$) for $n > 3$ | [`MainResults`](Papers/arxiv_2305_05878/MainResults.lean): `zagrebInjection`, `zagrebInjection_mem_zagrebClassC`, `zagrebInjection_injOn`, `theorem_card_zagrebClassA_add_card_zagrebClassB_lt_card_zagrebClassC`, `theorem_card_zagrebPosClassA_add_card_zagrebPosClassB_lt_card_zagrebPosClassC` |
| Section 2, Corollary `\label{1k2}` | Individual bounds $|A_n| < |C_n|$ and $|B_n| < |C_n|$ for $n > 3$ | [`MainResults`](Papers/arxiv_2305_05878/MainResults.lean): `corollary_card_zagrebClassA_lt_and_card_zagrebClassB_lt_card_zagrebClassC`, `corollary_card_zagrebPosClassA_lt_and_card_zagrebPosClassB_lt_card_zagrebPosClassC` |
| Section 2, Second Corollary (line 304) | Majority bound $|C_n| > |\mathcal{G}_n|/2$ for $n > 3$ | [`MainResults`](Papers/arxiv_2305_05878/MainResults.lean): `corollary_unlabeledGraphCount_lt_two_mul_card_zagrebClassC`, `corollary_half_unlabeledGraphCount_lt_card_zagrebClassC` |
| Section 2, Conjecture `\label{1pk1}` | Open conjecture $|A_n| < |B_n|$, order-4 exact counts, and $0 < n \le 4$ proof | [`MainResults`](Papers/arxiv_2305_05878/MainResults.lean) & [`WitnessesAndErrata`](Papers/arxiv_2305_05878/WitnessesAndErrata.lean): `ZagrebRatioConjecture`, `unlabeledGraphCount_four`, `card_zagrebClassA_four`, `card_zagrebClassB_four`, `card_zagrebClassC_four`, `zagrebRatioConjectureFor_of_pos_le_four` |
| Section 2, Proof of `\label{1k1}` | Non-degenerate class witnesses and proof discrepancy counterexamples | [`WitnessesAndErrata`](Papers/arxiv_2305_05878/WitnessesAndErrata.lean): `classAGraphNine`, `starGraphFour`, `matchingTwoFour`, `cycleFour`, `erratum_one_counterexample`, `erratum_two_edgeless_no_edge`, `erratum_two_mixed_surgery_collision` |

## Building & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2305_05878'
```
