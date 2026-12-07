# Size-Ramsey Numbers of Structurally Sparse Graphs (`arXiv:2307.12028v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Size‐Ramsey Numbers of Structurally Sparse Graphs* by Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, and Raphael Steiner (`arXiv:2307.12028v2`, published in *Random Structures & Algorithms*, DOI `10.1002/rsa.70059`), formalized under standard Lean axioms together with two peer-reviewed published external `PaperLib` megatheorems disclosed below.

## Formalization Notes

**Paper**: Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, and Raphael Steiner, *Size‐Ramsey Numbers of Structurally Sparse Graphs*, `arXiv:2307.12028v2` (`https://arxiv.org/abs/2307.12028`), published in *Random Structures & Algorithms* (`https://doi.org/10.1002/rsa.70059`).

All mathematical results in `main.tex` (`arXiv:2307.12028v2`) hold after two minor statement adjustments noted below. Both adjustments leave all downstream proofs and main theorems (Corollary 2.2, Lemma 3.5, Lemma 3.6, Lemma 3.7, Theorem 1.1, Theorem 1.2, and the planar graph bound) intact. Every counterexample listed below is proved in `namespace Papers.arxiv_2307_12028` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 2.1(i)–(ii) (`\label{lem:embedintoproduct}`, `main.tex:411–417`)

#### Source Statement
- **Part (i)** (`main.tex:414`): For every $\Delta > 0$, there exists $d > 0$ depending solely on $\Delta$ such that for every $n$-vertex graph $G$ of maximum degree at most $\Delta$ and treewidth at most $t$, there exists a tree $T$ such that $G \subseteq T \boxtimes K_s$, where $n \ge s = \Theta_\Delta(t \log n)$, $v(T) = O_\Delta(n / s)$, and $\Delta(T) \le d$.
- **Part (ii)** (`main.tex:415`): For every subgraph-closed graph class $\mathcal{G}$ and increasing function $t : \mathbb{R}_+ \to \mathbb{R}_+$ in $\Omega(\log x)$ with $t(\lambda x) \le \lambda^\alpha t(x)$ ($\alpha > 0$) bounding the treewidth of $n$-vertex graphs in $\mathcal{G}$, every $n$-vertex graph $G \in \mathcal{G}$ of maximum degree at most $\Delta$ satisfies $G \subseteq T \boxtimes K_s$ for a tree $T$ with $n \ge s = \Theta_{\Delta,\alpha}(t(n))$, $v(T) = O_\Delta(n / s)$, and $\Delta(T) \le d$.

#### Boundary Observation
1. **Simultaneous $n \ge s$ and $s = \Theta_\Delta(t \log n)$ when $t \log n \gg n$ (`Part (i)`)**: Because treewidth upper bounds satisfy only $t \ge \mathrm{tw}(G)$ (and even for graphs with $\mathrm{tw}(G) = \Theta(n)$ or loose upper bounds $t = n - 1$), when $t \log n$ exceeds $n / c_1$ one cannot simultaneously satisfy $s \le n$ and $s \ge c_1 t \log n$. For $\Delta = 2$, taking $G = C_{2^k}$ ($n = 2^k \to \infty$) with $t = n - 1$ gives $\mathrm{tw}(C_n) = 2 \le t$ and $\Delta(C_n) = 2$, yet $c_1 (n - 1) \log n > n$ for $k = \lceil 4 / c_1 \rceil + 2$.
2. **Dependence on $c_{\log}$ and clamping $s \le n$ (`Part (ii)`)**: In the proof of Part (ii) (`main.tex:525–533`), the geometric sum of separator sizes adds $1$ per recursion level over $\lceil \log_{3/2} n \rceil + 1$ levels, which is absorbed into $O(t(n))$ using the lower bound $t(n) \ge c_{\log} \log n$; thus the upper implied constant in $s = \Theta(t(n))$ depends on $c_{\log}$ in addition to $(\Delta, \alpha)$. Furthermore, when $t(n) > n / c_1$ on a graph of order $n$ (for instance $G = C_4$ in planar graphs with $t(x) = M \sqrt{x}$ for large $M$), $s \le n$ and $s \ge c_1 t(n)$ cannot hold simultaneously without clamping $s$ at $n$.

#### Formalized Counterexamples and Amended Statements (`Papers/arxiv_2307_12028/TreeProductEmbedding.lean`)
- **Counterexample for Part (i)**: `Papers.arxiv_2307_12028.not_exists_embed_into_product_le_card_part_one` (witnessed on `SimpleGraph.cycleGraph (2 ^ k)` for arbitrarily large $n = 2^k$).
- **Counterexample for Part (ii)**: `Papers.arxiv_2307_12028.not_exists_embed_into_product_le_card_part_two` (witnessed on `SimpleGraph.IsWagnerPlanar` and `SimpleGraph.cycleGraph 4`).
- **Non-vacuity witness**: `Papers.arxiv_2307_12028.exists_tree_strongProd_cycleGraph_four`.
- **Amended theorems**:
  - `Papers.arxiv_2307_12028.exists_tree_strongProd_of_treewidth_le` (clamped $1 \le s \le n$ with $s = \Theta_\Delta(\min(n, \max(1, t \log n)))$ and $|V(T)| \le C_v n / s$ for all $n \ge 1$ and $t \ge 0$), alongside unclamped `Papers.arxiv_2307_12028.exists_tree_strongProd_of_treewidth_le_unclamped` ($s = \Theta_\Delta(t \log n)$ and $|V(T)| \le C_v n / s + 1$ without requiring $s \le n$).
  - `Papers.arxiv_2307_12028.exists_tree_strongProd_of_hereditary` and `Papers.arxiv_2307_12028.exists_tree_strongProd_of_hereditary_all_pos` (with constants $c_1, c_2 > 0$ depending on $(\Delta, \alpha, c_{\log})$ and $s = \Theta_{\Delta,\alpha,c_{\log}}(\min(n, \max(1, t(n))))$), alongside unclamped `Papers.arxiv_2307_12028.exists_tree_strongProd_of_hereditary_unclamped`.
  - Downstream Corollary 2.2 (`Papers.arxiv_2307_12028.exists_tree_strongProd_of_isMinorClosedPred`), Theorem 1.1, and Theorem 1.2 follow without modification because when $s = n$, $|V(T)| = O(1)$ and $T \boxtimes K_n$ already contains $K_n \supseteq G$.

---

### 2. Lemma A.5 (`\label{lem:auxiliary-graph-not-too-dense}`, `main.tex:730–733`)

#### Source Statement
- **Lemma A.5** (`main.tex:730–733`, adapting Corollary 12 of Kohayakawa, Rödl, Schacht, and Szemerédi, 2011): For every integer $\Delta \ge 1$ and real $\xi > 0$, there exists $C > 1$ such that if $p > C (\log N / N)^{1/\Delta}$, then
  $$\Pr\Bigl[G(N, p) \in \bigcap_{k=1}^{\Delta} \mathscr{C}^k_{N,p}(\xi)\Bigr] = 1 - e^{-100 \log^2 N}.$$

#### Boundary Observation
- In the displayed conclusion (`main.tex:732`), `=` appears in place of the lower bound `\ge` (compare Lemma A.3 on `main.tex:675`, which writes `\ge 1 - N^{-\Omega(N p^{\Delta - 2})}`, and the proof on `main.tex:735–740`, which upper-bounds the failure probability by $e^{-100 \log^2 N}$). Because Definition A.4 (`main.tex:720`) permits $0 < p \le 1$, at $p = 1$ (which satisfies $1 > C (\log N / N)^{1/\Delta}$ for all sufficiently large $N$) every $N$-vertex graph trivially satisfies $\mathscr{C}^k_{N,1}(\xi)$ since $e_{\Gamma(k,G)}(\mathcal{F}_k, U) \le |\mathcal{F}_k| |U| \le |\mathcal{F}_k| |U| + 6 \xi N |\mathcal{F}_k|$, so the exact probability in $G(N, 1)$ is $1 > 1 - e^{-100 \log^2 N}$.

#### Formalized Counterexamples and Amended Statements (`Papers/arxiv_2307_12028/AppendixCongestion.lean`)
- **Counterexamples to literal equality**: `Papers.arxiv_2307_12028.not_forall_congestion_prob_eq` and `Papers.arxiv_2307_12028.not_exists_congestion_prob_eq` (constructing arbitrarily large $N = (\lceil 2 C^\Delta \rceil + 2)^2 \ge 2$ at $p = 1$).
- **Non-vacuity witness at $p = 1$**: `Papers.arxiv_2307_12028.hasCongestionProperty_one`.
- **Amended theorems**: `Papers.arxiv_2307_12028.exists_congestion_fail_prob_le`, `Papers.arxiv_2307_12028.exists_congestion_prob_ge` (proving $\Pr[G(N, p) \in \bigcap_{k=1}^{\Delta} \mathscr{C}^k_{N,p}(\xi)] \ge 1 - e^{-100 \log^2 N}$), and induced-subgraph versions `Papers.arxiv_2307_12028.exists_congestion_fail_prob_le_induce` and `Papers.arxiv_2307_12028.exists_congestion_prob_ge_induce`, which are used directly in the proof of Lemma 3.7 and Lemma 3.6.

## Source & Attribution

- **Title**: *Size‐Ramsey Numbers of Structurally Sparse Graphs* (`arXiv:2307.12028v2` header: *\vspace{-0.85 cm} Size-Ramsey numbers of structurally sparse graphs*)
- **Author(s)**: Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, Raphael Steiner
- **Copyright**: Copyright © 2023–2026 Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.12028 (`arXiv:2307.12028v2`), published in *Random Structures & Algorithms*, DOI: https://doi.org/10.1002/rsa.70059
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2307.12028v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `SeparatorOrdering.lean`: Robertson–Seymour $\frac{2}{3}$-balanced treewidth separators (Lemma 2.3), Goldberg–West partial-coloring interval partitions (Theorem 2.4), separator-respecting vertex orderings (Lemma 2.5), and balanced color-halving vertex separations (Corollary 2.6).
- `TreePowerPartition.lean`: $r$-th graph power `graphPower` and recursive binary-tree partition embedding into $T^r$ (Lemma 2.7).
- `TreeProductEmbedding.lean`: Strong-product embeddings into $T \boxtimes K_s$ for bounded-degree graphs of bounded or sublinearly hereditary treewidth (Lemma 2.1(i)–(ii)), boundary counterexamples, and proper minor-closed / planar corollaries (Corollary 2.2).
- `ColoredBlowupRegularity.lean`: Universal bounded-treewidth Ramsey hosts (Theorem 3.1), $(\varepsilon, \alpha, p)$-lower-dense and $(\lambda, p)$-uniform pairs (Definitions 3.2–3.3), and multicolored blow-up regularity extraction (Lemma 3.4).
- `SmallBlowupSizeRamsey.lean`: Greedy embedding into monochromatic lower-dense blow-ups and Lemma 3.5 ($\hat{r}_k(H) = O(\tau s^2)$).
- `AppendixCongestion.lean`: Auxiliary common-neighborhood bipartite graph $\Gamma(k, G)$, the $(\xi, p)$-congestion property $\mathscr{C}^k_{N,p}(\xi)$ (Definition A.4), $p = 1$ equality disproofs, and upper-tail concentration in $G(N, p)$ (Lemma A.5).
- `AppendixRegularityDefs.lean`: Bad tripartite configurations of Types I and II (Definition A.1), the $(\gamma, \alpha, \varepsilon', \varepsilon, \mu, \eta, p)$-denseness property $\mathscr{D}^\Delta_{N,p}$ (Definition A.2), and isomorphism/induced-subgraph transport.
- `HypergeometricTrimming.lean`: Averaging, maximum-degree trimming, and Chebyshev hypergeometric concentration for bipartite neighborhoods.
- `AppendixRegularityReduction.lean`: Hypergeometric reduction of large bad tripartite configurations to uniform sub-triples (Claim 18 of Kohayakawa–Rödl–Schacht–Szemerédi, `main.tex:676–714`).
- `AppendixRegularityInheritance.lean`: $(\Delta' + 1)$-step sparse regularity inheritance in $G(N, p)$ and induced subgraphs (Lemma A.3).
- `KrssEmbedding.lean`: Deterministic and random-graph blow-up embedding into $T \boxtimes K_s$ via closed-ball congestion and multi-level regularity inheritance (Lemma 3.7).
- `MainTheorems.lean`: Proof of Lemma 3.6 ($\hat{r}_k(H) = O(\tau s^2 (\log s / s)^{1/\Delta})$ for $s = \Omega(e^{\sqrt{\log n}})$, including non-asymptotic $s = 1$ boundary analysis), Theorem 1.1 (Parts 1 and 2), Theorem 1.2 (proper minor-closed classes), and the planar graph corollary.

## Source-to-Lean Mapping Table (`main.tex`, `arXiv:2307.12028v2`)

| Paper Item & Label (`main.tex` lines) | Lean Declaration(s) in `Papers.arxiv_2307_12028` | Notes |
|:--- |:--- |:--- |
| **Theorem 1.1 (Part 1)** `\label{thm:main-treewidth}` (`306–309, 578–580`) | `diagSizeRamseyNumber_le_mul_treewidth_mul_log` | $\hat{r}_k(H) \le C n t \log n$ for all finite graphs $H$ with $\Delta(H) \le \Delta$ and $\mathrm{tw}(H) \le t$. |
| **Theorem 1.1 (Part 2)** `\label{thm:main-treewidth}` (`310–312, 582–583`) | `diagSizeRamseyNumber_le_treewidth_subexponential`, `diagSizeRamseyNumber_tildeO_treewidth` | Sharp $C n t^{1 - 1/\Delta} \log n$ bound and existential $\tilde{O}(n t^{1 - 1/\Delta})$ polylog formulation when $t \ge c_t e^{\sqrt{\log n}}$. |
| **Theorem 1.2** `\label{thm:main}` (`327–329`) | `diagSizeRamseyNumber_le_minorClosed_sharp`, `diagSizeRamseyNumber_tildeO_minorClosed` | Sharp $C n^{3/2 - 1/(2\Delta)} (\log n)^{1/\Delta}$ bound and $\tilde{O}(n^{3/2 - 1/(2\Delta)})$ form for any proper minor-closed class. |
| **Planar Corollary** (`331`) | `diagSizeRamseyNumber_le_planar_sharp`, `diagSizeRamseyNumber_tildeO_planar`, `exists_main_planar_bound_cycleGraph_four` | Specialization of Theorem 1.2 to `SimpleGraph.IsWagnerPlanar` plus concrete witness on $C_4$. |
| **Lemma 2.1(i)** `\label{lem:embedintoproduct}`, `\label{i:first}` (`411–414`) | `exists_tree_strongProd_of_treewidth_le`, `exists_tree_strongProd_of_treewidth_le_unclamped`, `not_exists_embed_into_product_le_card_part_one` | Clamped $s = \Theta_\Delta(\min(n, \max(1, t \log n)))$ with $s \le n$, unclamped form, and counterexample when $t \log n \gg n$ (see `## Formalization Notes`). |
| **Lemma 2.1(ii)** `\label{lem:embedintoproduct}` (`415–417`) | `exists_tree_strongProd_of_hereditary`, `exists_tree_strongProd_of_hereditary_all_pos`, `exists_tree_strongProd_of_hereditary_unclamped`, `not_exists_embed_into_product_le_card_part_two` | Clamped $s = \Theta_{\Delta,\alpha,c_{\log}}(\min(n, \max(1, t(n))))$, unclamped form, and counterexample without $c_{\log}$ / clamping (see `## Formalization Notes`). |
| **Corollary 2.2** `\label{cor:planarandminorclosed}` (`425–430`) | `exists_tree_strongProd_of_isMinorClosedPred`, `exists_tree_strongProd_of_isMinorClosedPred_maxDegree`, `exists_tree_strongProd_of_isWagnerPlanar` | Embedding bounded-degree proper minor-closed and planar graphs into $T \boxtimes K_s$ with $s, |V(T)| \le c \sqrt{n}$ and $\Delta(T) \le d$. |
| **Lemma 2.3** `\label{lem:balancedseps}` (`433–435`) | `exists_balanced_separation_of_treewidth_le` | Robertson–Seymour $\frac{2}{3}$-balanced vertex separator of size $\le t + 1$. |
| **Theorem 2.4** `\label{thm:neclacesplitting}` (`438–441`) | `exists_interval_partition_necklace_splitting`, `exists_interval_partition_necklace_splitting_fin` | Goldberg–West $k$-cut interval partition halving all $k$ partial color classes within $\lceil |c^{-1}(i)| / 2 \rceil$. |
| **Lemma 2.5** `\label{lem:ordering}` (`443–454`) | `exists_separator_ordering_of_induce`, `exists_separator_ordering` | Linear vertex ordering with right-separating sets $S(v_i)$ of size $\le \sum_{j=0}^{\lceil \log_{3/2} n \rceil} (t((2/3)^j n) + 1)$. |
| **Corollary 2.6** `\label{cor:coloredseparation}` (`457–464`) | `exists_colored_balanced_separation_disjoint_of_induce`, `exists_colored_balanced_separation_disjoint`, `exists_colored_balanced_separation_of_induce`, `exists_colored_balanced_separation`, `exists_colored_balanced_separation_cycleGraph_five` | Colored separator of size $\le k \sum_{j=0}^{\lceil \log_{3/2} n \rceil} (t((2/3)^j n) + 1)$ halving all $k$ color fibers. |
| **Lemma 2.7** `\label{lem:poweroftree}` (`467–509`) | `graphPower`, `exists_binary_tree_partition_power_of_induce`, `exists_binary_tree_partition_power`, `exists_tree_strongProd_of_graphPower_binary_tree`, `exists_tree_strongProd_of_induce_treewidth_bound` | Recursive partition into bags of size $\Theta(s)$ embedding $G$ into $T^r \boxtimes K_s$ for a binary tree $T$, composed with $T^r \subseteq T' \boxtimes K_w$ ($\Delta(T') \le 1 + 8\Delta$). |
| **Theorem 3.1** `\label{cor:host-graph-bounded-treewidth}` (`538–541`) | `exists_host_graph_bounded_treewidth`, `exists_host_graph_bounded_treewidth_fintype` | Wrapper around `SimpleGraph.berger_boundedTreewidth_universal_host` valid for all $n \ge 1$. |
| **Definition 3.2** `\label{def:densepair}` (`546–550`) | `SimpleGraph.IsLowerDensePair` (re-exported via `ColoredBlowupRegularity`) | $(\varepsilon, \alpha, p)$-dense bipartite pair $(X, Y)$ via `SimpleGraph.edgeDensity G X' Y' ≥ α * p`. |
| **Definition 3.3** (`553–555`) | `SimpleGraph.IsBipartiteSparseUniform` (re-exported via `ColoredBlowupRegularity`) | Two-sided $(\lambda, p)$-uniformity $|d_G(U, W) - p| \le \lambda p$ for $|U| \ge \lambda |X|$, $|W| \ge \lambda |Y|$. |
| **Lemma 3.4** `\label{lem:get-regularity}` (`558–561`) | `exists_regularity_in_colored_blowup`, `exists_regularity_in_colored_blowup_mul`, `exists_regularity_in_colored_blowup_lam` | Multicolored blow-up regularity extraction producing monochromatic $(\varepsilon, \rho, p)$-dense sub-clusters. |
| **Lemma 3.5** `\label{lem:smallblowupsizeramsey}` (`571–573, 584–599`) | `SmallBlowupSizeRamsey.diagSizeRamseyNumber_le_of_isContained_tree_strongProd`, `SmallBlowupSizeRamsey.diagSizeRamseyNumber_le_of_isContained_tree_strongProd_degree` | $\hat{r}_k(H) \le C_e \tau s^2$ for every $H \subseteq T \boxtimes K_s$ with $\Delta(H) \le \Delta$, $\Delta(T) \le d$, $|V(T)| = \tau$. |
| **Lemma 3.6** `\label{lem:blowupsizeramsey}` (`574–576, 612–631`) | `diagSizeRamseyNumber_le_blowup`, `diagSizeRamseyNumber_le_blowup_large_n`, `diagSizeRamseyNumber_le_blowup_max_one_log`, `not_exists_blowup_log_bound_at_s_eq_one` | $\hat{r}_k(H) \le C_b \tau s^2 (\log s / s)^{1/\Delta}$ for $s \ge 2$ (automatic for $n \ge n_0(c_s)$ in `diagSizeRamseyNumber_le_blowup_large_n`; clamped $\max(1, \log s)$ for $s \ge 1$; non-asymptotic $s = 1$ sharpness witnessed on $P_2$). |
| **Lemma 3.7** `\label{lem:KRSS_generalization}` (`604–608, 743–858`) | `isContained_of_krss_regular_blowup`, `exists_krss_generalization_prob_ge` | Deterministic and $G(N, p)$ high-probability blow-up embedding of $H \subseteq T^3 \boxtimes K_s$ via congestion and regularity inheritance. |
| **Definition A.1** `\label{def:bad}` (`642–660`) | `IsBadTripartiteI`, `IsBadTripartiteII` | Bad tripartite configurations of Types I (one-sided) and II (two-sided). |
| **Definition A.2** (`662–668`) | `HasDensenessProperty`, `HasDensenessPropertyFin` | $(\gamma, \alpha, \varepsilon', \varepsilon, \mu, \eta, p)$-denseness property $\mathscr{D}^\Delta_{N,p}$. |
| **Lemma A.3** `\label{lem:regularity-inheritance}` (`672–714`) | `exists_badGen_size_reduction`, `exists_eta_eps_regularity_inheritance_induce`, `exists_eta_regularity_inheritance`, `exists_regularity_inheritance_prob_ge`, `exists_regularity_inheritance_prob_ge_induce` | $(\Delta' + 1)$-level regularity inheritance in $G(N, p)$ with failure probability $\le N^{-c_{\mathrm{exp}} N p^{\Delta - 2}}$. |
| **Definition A.4** (`719–727`) | `auxCommonGraph`, `auxCommonEdgeCount`, `HasCongestionProperty`, `HasCongestionPropertyFin` | Auxiliary common-neighbor graph $\Gamma(k, G)$ and $(\xi, p)$-congestion property $\mathscr{C}^k_{N,p}(\xi)$. |
| **Lemma A.5** `\label{lem:auxiliary-graph-not-too-dense}` (`730–741`) | `exists_congestion_fail_prob_le`, `exists_congestion_prob_ge`, `exists_congestion_prob_ge_induce`, `not_forall_congestion_prob_eq`, `not_exists_congestion_prob_eq` | $\Pr[G(N, p) \in \bigcap_{k=1}^\Delta \mathscr{C}^k_{N,p}(\xi)] \ge 1 - e^{-100 \log^2 N}$ above $C (\log N / N)^{1/\Delta}$, plus $p = 1$ disproof of literal `=` (see `## Formalization Notes`). |

## Formalization Context

See `## Formalization Notes` for details on the two minor boundary adjustments in Lemma 2.1(i)–(ii) (`main.tex:411–417`) and Lemma A.5 (`main.tex:730–733`), together with their Lean counterexample theorems and amended formulations.
