# Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes

Lean 4 formalization of the mathematical definitions, expander bounds, and existence theorems in
Swastik Kopparty, Noga Ron-Zewi, and Shubhangi Saraf,
*"Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes"*
(`arXiv:2310.19149v1`), proving the paper's formal definitions, lemmas, and structural existence
theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without modeling
polynomial-time algorithmic explicitness, and repairing a boundary discrepancy in Lemma 4.1.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of
Swastik Kopparty, Noga Ron-Zewi, and Shubhangi Saraf,
*"Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes"*
(`arXiv:2310.19149v1`).

### 1. Strict vs. Weak Inequality in Lemma 4.1

- **Source location**: `arXiv:2310.19149v1`, Section 4.1, Lemma 4.1 (`\label{lem:comb_one_UN_comp}`,
  `Main.tex` lines 409–414, proof lines 432–436).
- **Statement in `arXiv:2310.19149v1`**:
  > Suppose that $G = (L \cup R, E)$ is a $(d_1, d_2)$-regular bipartite graph that is a
  > $(\delta, \alpha)$-expander for $d_2 > \frac{1}{\alpha}$, and that $G' = (L' \cup R', E')$
  > is a $d'$-left regular bipartite graph that is a $\frac{1}{\alpha d_2}$-UN expander with
  > $L' = [d_2]$. Then $G \circ G' = (L'' \cup R'', E'')$ is a $\delta$-UN expander.
- **Note**:
  In the proof (line 433), applying Lemma 4.2 to a nonempty subset
  $S \subseteq L$ with $|S| < \delta |L|$ yields a vertex $v \in \Gamma_G(S)$ satisfying the
  *weak* inequality
  $$|\Gamma_G(v) \cap S| \;\le\; \frac{1}{\alpha}.$$
  Line 435 then writes $|I| < \frac{1}{\alpha} = \frac{1}{\alpha d_2} \cdot |L'|$, which does not
  follow when $\frac{1}{\alpha} \in \mathbb{N}$ and equality $|\Gamma_G(v) \cap S| = \frac{1}{\alpha}$
  holds at every neighbor $v \in \Gamma_G(S)$. Because Definition 2.6 (`Main.tex` line 225) only
  requires $G'$ to have a unique neighbor on nonempty subsets $I \subseteq L'$ of *strictly*
  smaller size $|I| < \frac{1}{\alpha d_2} |L'| = \frac{1}{\alpha}$, an inner
  $\frac{1}{\alpha d_2}$-UN expander need not have a unique neighbor when $|I| = \frac{1}{\alpha}$.
- **Explicit finite-graph counterexample**:
  Take $\delta = \frac{1}{2}$, $\alpha = \frac{1}{2}$ (so $\frac{1}{\alpha} = 2 \in \mathbb{N}$),
  $d_1 = 2$, $d_2 = 3 > \frac{1}{\alpha}$, and $d' = 1$:
  - Let $G = (L \cup R, E)$ with $|L| = 9$ and $|R| = 6$ be the edge-vertex incidence graph of
    the triangular prism graph $K_3 \square K_2$, with edges
    $e_0 = \{0,1\}$, $e_1 = \{1,2\}$, $e_2 = \{2,0\}$, $e_3 = \{0,3\}$, $e_4 = \{1,4\}$,
    $e_5 = \{2,5\}$, $e_6 = \{3,4\}$, $e_7 = \{4,5\}$, and $e_8 = \{5,3\}$. Then $G$ is
    $(2, 3)$-regular, and since $K_3 \square K_2$ is a simple graph, every nonempty subset
    $S \subseteq L$ of size $|S| < \frac{1}{2} \cdot 9 = 4.5$ ($1 \le |S| \le 4$) spans at least
    $|S| = \frac{1}{2} \cdot 2 |S|$ vertices, so $G$ is a $(\frac{1}{2}, \frac{1}{2})$-combinatorial
    expander.
  - Let $G' = K_{3, 1}$ on $L' = \{0, 1, 2\}$ and $R' = \{0\}$, which is $1$-left regular and is a
    $(\frac{1}{\alpha d_2}) = \frac{2}{3}$-UN expander because any nonempty $I \subseteq L'$ with
    $|I| < \frac{2}{3} \cdot 3 = 2$ has $|I| = 1$ and hence has $0 \in R'$ as a unique neighbor.
  - Order the three edges incident to each $v \in \{0, 1, 2\}$ in $G$ so that the edges from the
    triangle $S = \{e_0, e_1, e_2\}$ occupy indices $\{0, 1\}$. Then $S$ is nonempty with
    $|S| = 3 < 4.5$, yet every $v \in \Gamma_G(S) = \{0, 1, 2\}$ has $|\Gamma_G(v) \cap S| = 2$
    (with $I_v = \{0, 1\}$), so $(v, 0)$ is adjacent to two elements of $S$ for $v \in \{0, 1, 2\}$
    and zero elements of $S$ for $v \in \{3, 4, 5\}$. Thus $\Gamma^{\mathrm{uni}}_{G \circ G'}(S) = \emptyset$,
    and $G \circ G'$ is not a $\frac{1}{2}$-UN expander.

  This counterexample is formalized and verified in Lean as
  `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_counterexample` in
  `Papers/arxiv_2310_19149/CombinatorialConstruction.lean`.
- **Sharp amended statements**:
  Under the standing positivity assumptions $d_1 > 0$ and $\alpha > 0$, the conclusion holds if
  either:
  1. $G'$ is a $\delta'$-UN expander for some $\delta' > \frac{1}{\alpha d_2}$ (formalized as
     `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_of_lt`), or
  2. $G'$ is a $\frac{1}{\alpha d_2}$-UN expander with $d_2 > \frac{1}{\alpha}$ and
     $\frac{1}{\alpha} \notin \mathbb{N}$ (formalized as
     `Papers.arxiv_2310_19149.lem_comb_one_UN_comp_of_not_nat`).

  Note that Lemma 4.3 and Theorem 4.5
  are unaffected and hold as stated (including when $\frac{1}{\gamma \alpha} \in \mathbb{N}$),
  because $\gamma \in (0, 1)$ forces strict inequality on the complementary fraction of neighbors
  in $\Gamma_G(S)$ (`Papers.arxiv_2310_19149.lem_comb_more_UN_comp`).

## Source & Attribution

- **Title**: *Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes*
- **Author(s)**: Swastik Kopparty, Noga Ron-Zewi, Shubhangi Saraf
- **Copyright**: Copyright © 2023 Swastik Kopparty, Noga Ron-Zewi, Shubhangi Saraf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.19149 (`arXiv:2310.19149v1`); arXiv cs.CC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper gives constructions of unbalanced bipartite unique-neighbor (UN) and strong
unique-neighbor expanders via the Alon–Capalbo / Asherov–Dinur routed product $G \circ G'$,
inspired by Sipser and Spielman's analysis of expander LDPC codes:

1. **Spectral-to-UN construction (Section 3)**: Routing the $(2, d)$-biregular edge-vertex
   incidence graph $I(G_N)$ of a constant-degree $(d, \lambda)$-spectral expander $G_N$
   with a constant-size unbalanced $(\delta', \alpha')$-UN expander $G'_d$ on $d$ left vertices
   yields a constant-degree $\beta$-unbalanced strong UN expander family (`thm_spectral_UN`), for
   every target imbalance $\beta \in (0, 1]$.
2. **Combinatorial-to-UN construction (Section 4)**: Routing an outer $(d, d_2)$-biregular
   ($d_2 \ge d/\mu$) $(\delta, \alpha)$-combinatorial expander $G_n$ with a constant-size unbalanced
   lossless UN expander $G'_{d_2}$ preserves the subset-size threshold $\delta$ and achieves UN
   expansion factor $(1 - \epsilon)\alpha$ arbitrarily close to $\alpha$ (`comb_UN_single`,
   `thm_comb_UN`), extending the Sipser–Spielman lossless regime $\alpha > 1/2$ (`fact_comb_to_UN`)
   to arbitrary $\alpha > 0$.

### Scope and Formalization Notes

- **Axioms**: Every theorem in `Papers.arxiv_2310_19149` (including constant-degree spectral
  expander family existence `thm_spectral_explicit` via Gabber–Galil / fourth-moment Fourier
  analysis and probabilistic-method unbalanced lossless expander existence `lem_UN_random` via
  uniform $d$-subset finite counting) is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Existential vs. algorithmic explicitness**: Theorem 2.3 (`thm_spectral_explicit`), Theorem 3.7
  (`thm_spectral_UN`), and Theorem 4.5 (`comb_UN_single`, `thm_comb_UN`) are formalized purely as
  mathematical existence statements (`∃ ...`, using `Classical.choice` in `thm_comb_UN`).
  Polynomial-time constructibility and constant-time brute-force search (`Main.tex` lines 188, 376,
  385, 488, 491, 501) are not modeled.
- **Vertex-count interval in `thm_spectral_explicit`**: Theorem 2.3 (`thm_spectral_explicit`,
  inheriting `SimpleGraph.exists_isSpectralExpander_family_ge`) establishes existence of a
  $d$-regular $(\delta d)$-spectral expander ($1 \le d$, $d_0 \le d$) on $n \in [N/2, N]$ vertices
  for every $N \ge N_0$, rather than for every vertex count $n$ directly (`Main.tex` line 188).
- **Inequality relaxations in Theorems 3.7 and 4.5**:
  - `thm_spectral_UN` proves $|L| \ge n$, $|R| \le \beta n$, and `H.IsUnbalanced β` rather than
    exact equality $|R| = \beta n$ (`Main.tex` line 378), matching the proof (`Main.tex` line 390).
  - `comb_UN_single` and `thm_comb_UN` relax the outer right-degree hypothesis from $d_2 = d/\mu$
    (`Main.tex` line 489) to $(d : \mathbb{R})/\mu \le d_2$ and conclude `H.IsUnbalanced β`
    ($|R'| \le \beta n$) rather than exact equality $|R'| = \beta n$ (`Main.tex` line 492),
    matching the proof (`Main.tex` line 505).
- **Spectral expander convention**: Following the paper's connected non-bipartite setting
  (Section 2.1, Definition 2.1; `Main.tex` line 168), `SimpleGraph.IsSpectralExpander` requires
  `G.Connected` and bounds $|\lambda_i| \le \lambda$ for all eigenvalue indices $i > 0$ (including
  $\lambda_n = -d$ if $G$ were bipartite), whereas Definition 2.1 (`Main.tex` lines 170–173)
  writes $\max\{|\lambda_i| \mid \lambda_i \ne \pm d\} \le \lambda$ without stating connectedness.
  Thus `SimpleGraph.IsSpectralExpander` is stronger in the conclusion of `thm_spectral_explicit`
  (satisfied by non-bipartite connected expanders) and slightly narrows the hypothesis scope of
  `thm_eml` and Section 3 lemmas by excluding disconnected or bipartite regular graphs.
- **Formalization notes**: Lemma 4.1 has a boundary discrepancy when
  $1/\alpha \in \mathbb{N}$ because its proof converts $|\Gamma_G(v) \cap S| \le 1/\alpha$ into a
  strict inequality $|I| < 1/\alpha$. Both sharp amended versions (`lem_comb_one_UN_comp_of_lt`
  and `lem_comb_one_UN_comp_of_not_nat`) and a compiling finite-graph counterexample
  (`lem_comb_one_UN_comp_counterexample`) are formalized in `CombinatorialConstruction.lean` and
  documented in `## Formalization Notes`.
- **Routine domain guards**: Standard implicit positivity/nonemptiness conditions from the prose
  ($S \ne \emptyset$, $\delta \ge 0$, $\alpha > 0$, $\alpha' \ge 0$, $d_1 > 0$) are stated explicitly
  in the corresponding helper and composition lemmas (`lem_spectral_one_UN`,
  `lem_spectral_one_UN_comp`, `lem_spectral_more_UN`, `lem_spectral_more_UN_comp`,
  `lem_comb_one_UN`, `lem_comb_one_UN_comp_of_lt`, `lem_comb_one_UN_comp_of_not_nat`,
  `lem_comb_more_UN`, `lem_comb_more_UN_comp`), and `thm_comb_UN` parameterizes the outer graph
  family over an arbitrary sequence of left vertex counts $n_k$ with $d_2(k) \ge d/\mu$.

## Module & Statement Mapping

| Paper Section & Item | Source Label | Lean Module & Declaration(s) |
|:--- |:--- |:--- |
| §1, Fact 1.1 | `\label{fact:comb_to_UN}` | `Preliminaries`: `Papers.arxiv_2310_19149.fact_comb_to_UN` |
| §2.1, Def. 2.1 | — | `SimpleGraph.IsSpectralExpander` |
| §2.1, Thm. 2.2 (EML) | `\label{thm:eml}` | `Preliminaries`: `Papers.arxiv_2310_19149.thm_eml` |
| §2.1, Thm. 2.3 | `\label{thm:spectral_explicit}` | `Preliminaries`: `Papers.arxiv_2310_19149.thm_spectral_explicit` |
| §2.1, Def. 2.4 | — | `SimpleGraph.edgeVertexIncidenceGraph`, `Preliminaries`: `edgeVertexIncidenceGraph_biregular` |
| §2.2, Def. 2.5 | — | `BipartiteGraph.IsLeftRegular`, `IsBiregular`, `IsUnbalanced`, `IsCombinatorialExpander` |
| §2.3, Def. 2.6 | — | `BipartiteGraph.IsWeakUniqueNeighborExpander`, `BipartiteGraph.IsStrongUniqueNeighborExpander` |
| §2.3, Lem. 2.7 | `\label{lem:UN_random}` | `Preliminaries`: `Papers.arxiv_2310_19149.lem_UN_random` |
| §2.4, Def. 2.8 | — | `BipartiteGraph.routedProduct`, `Preliminaries`: `routedProduct_leftRegular_and_unbalanced` |
| §3.1, Lem. 3.1 | `\label{lem:spectral_one_UN_comp}` | `SpectralConstruction`: `Papers.arxiv_2310_19149.lem_spectral_one_UN_comp` |
| §3.1, Lem. 3.2 | `\label{lem:spectral_one_UN}` | `SpectralConstruction`: `Papers.arxiv_2310_19149.lem_spectral_one_UN` |
| §3.1, Lem. 3.3 | `\label{lem:spectral_one_UN'}` | `SpectralConstruction`: `Papers.arxiv_2310_19149.lem_spectral_one_UN'` |
| §3.2, Lem. 3.4 | `\label{lem:spectral_more_UN_comp}` | `SpectralConstruction`: `Papers.arxiv_2310_19149.lem_spectral_more_UN_comp` |
| §3.2, Lem. 3.5 | `\label{lem:spectral_more_UN}` | `SpectralConstruction`: `Papers.arxiv_2310_19149.lem_spectral_more_UN` |
| §3.2, Lem. 3.6 | `\label{lem:spectral_more_UN'}` | `SpectralConstruction`: `Papers.arxiv_2310_19149.lem_spectral_more_UN'` |
| §3.3, Thm. 3.7 | `\label{thm:spectral_UN}` | `SpectralConstruction`: `Papers.arxiv_2310_19149.thm_spectral_UN` |
| §4.1, Lem. 4.1 | `\label{lem:comb_one_UN_comp}` | `CombinatorialConstruction`: `lem_comb_one_UN_comp_of_lt`, `lem_comb_one_UN_comp_of_not_nat`, `lem_comb_one_UN_comp_counterexample` |
| §4.1, Lem. 4.2 | `\label{lem:comb_one_UN}` | `CombinatorialConstruction`: `Papers.arxiv_2310_19149.lem_comb_one_UN` |
| §4.2, Lem. 4.3 | `\label{lem:comb_more_UN_comp}` | `CombinatorialConstruction`: `Papers.arxiv_2310_19149.lem_comb_more_UN_comp` |
| §4.2, Lem. 4.4 | `\label{lem:comb_more_UN}` | `CombinatorialConstruction`: `Papers.arxiv_2310_19149.lem_comb_more_UN` |
| §4.3, Thm. 4.5 | `\label{thm:comb_UN}` | `CombinatorialConstruction`: `comb_UN_single`, `thm_comb_UN`; `CombinatorialWitness`: `comb_UN_single_witness`, `thm_comb_UN_witness` |
