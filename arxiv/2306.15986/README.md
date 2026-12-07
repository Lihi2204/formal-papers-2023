# Some New Results Concerning the Valences of (Super) Edge-Magic Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms of Yukio Takahashi, Francesc A. Muntaner-Batle, and Rikio Ichishima, *Some new results concerning the valences of (super) edge-magic graphs* (`arXiv:2306.15986v1`, June 28, 2023).

## Formalization Notes

The notes below record six localized statement and intermediate-formula discrepancies encountered while formalizing `valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`, Yukio Takahashi, Francesc A. Muntaner-Batle, and Rikio Ichishima, June 28, 2023). Each item below cites the exact compiled source location in `arXiv:2306.15986v1`, gives a machine-checked counterexample on `SimpleGraph` carriers satisfying all standing assumptions of the paper, and points to the sharp amended theorem proved in Lean 4 under standard Lean axioms.

---

### 1. Small-Order Boundary in the Section 1 Triangle Theorem (lines 221–226)

- **Source location (`arXiv:2306.15986v1`)**: `valence_6_28_2023-arxiv.tex`, Section 1, second theorem (citing Ichishima, Muntaner-Batle, and Rius-Font), lines 221–226.
- **Compiled statement**: "If $G$ is a super edge-magic graph with $|E(G)| = 2|V(G)| - 3$ or $2|V(G)| - 4$, then $G$ contains a triangle."
- **Mathematical note**: Containing a triangle requires at least $3$ vertices and $3$ edges, whereas the extremal size formulas $|E(G)| = 2|V(G)| - 3$ and $|E(G)| = 2|V(G)| - 4$ yield positive edge counts on $|V(G)| = 2$ and $|V(G)| = 3$, respectively:
  1. On $|V(G)| = 2$, $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is connected and super edge-magic with $|E(K_2)| = 1 = 2|V(K_2)| - 3$, yet is triangle-free (`CliqueFree 3`).
  2. On $|V(G)| = 3$, $K_{1, 2} \cong P_3$ (`completeBipartiteGraph Unit (Fin 2)`) is connected and super edge-magic with $|E(P_3)| = 2 = 2|V(P_3)| - 4$, yet is triangle-free (`CliqueFree 3`).
  Requiring $|V(G)| \ge 3$ when $|E(G)| = 2|V(G)| - 3$ and $|V(G)| \ge 4$ when $|E(G)| = 2|V(G)| - 4$ forces $|E(G)| \ge 3$ and yields the sharp triangle-existence result.
- **Lean counterexample**: `Papers.arxiv_2306_15986.counterexample_extremal_size_small_card` (`Papers/arxiv_2306_15986/ExtremalValences.lean`).
- **Lean amended theorems**: `Papers.arxiv_2306_15986.not_cliqueFree_three_of_extremal_size` (`Papers/arxiv_2306_15986/ExtremalValences.lean`), wrapping `SimpleGraph.IsSuperEdgeMagic.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_three` and `SimpleGraph.IsSuperEdgeMagic.not_cliqueFree_three_of_ncard_edgeSet_eq_two_mul_sub_four` (`PaperLib/Combinatorics/SimpleGraph/EdgeMagic/Extremal.lean`).

---

### 2. Small Acyclic Boundary under Extended Girth in Section 2 (lines 348–351)

- **Source location (`arXiv:2306.15986v1`)**: `valence_6_28_2023-arxiv.tex`, Section 2, fourth theorem, lines 348–351 (proof on lines 353–379).
- **Compiled statement**: "Let $G$ be a super edge-magic graph with $|E(G)| = 2|V(G)| - 5$ and girth $g(G) \ge 5$. Then $|\sigma_G| = 1$."
- **Mathematical note**: Under the standard graph-theoretic convention (Chartrand and Lesniak) that acyclic graphs have infinite girth $g(G) = +\infty \ge 5$ (`5 ≤ G.egirth`), the proof on lines 372–375 constructs edges $\{1, 2\}, \{1, 3\}, \dots, \{1, |V(G)|\}$ with sums $3, \dots, |V(G)| + 1$ and then seeks one further edge with induced sum $|V(G)| + 2$. That step requires $2|V(G)| - 3 \ge |V(G)| + 2$, i.e., $|V(G)| \ge 5$. On $|V(G)| = 4$, the star $K_{1, 3}$ has $|E(K_{1, 3})| = 3 = 2|V(K_{1, 3})| - 5$, is acyclic ($g(K_{1, 3}) = +\infty \ge 5$), and is super edge-magic with two distinct valences $\sigma_{K_{1, 3}} = \{10, 12\}$ ($|\sigma_{K_{1, 3}}| = 2$). (Similarly, $P_2 \cup K_1 \cong K_{1, 1} \cup K_1$ on $|V| = 3$ has $|E| = 1 = 2|V| - 5$ and $\sigma = \{7, 8, 9\}$ of cardinality $3$.) If one instead requires a finite cycle of length at least $5$ (`5 ≤ G.girth`), then $|V(G)| \ge 5$ holds automatically.
- **Lean counterexample**: `Papers.arxiv_2306_15986.counterexample_size_two_mul_sub_five_egirth_ge_five` (`Papers/arxiv_2306_15986/ExtremalValences.lean`).
- **Lean amended theorems**:
  - `Papers.arxiv_2306_15986.superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_card_ge_five` (`Papers/arxiv_2306_15986/ExtremalValences.lean`, requiring `5 ≤ Fintype.card V` and `5 ≤ G.egirth`, covering both cyclic and acyclic graphs of order $\ge 5$), and
  - `Papers.arxiv_2306_15986.superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_girth_ge_five` (`Papers/arxiv_2306_15986/ExtremalValences.lean`, requiring finite cycle girth `5 ≤ G.girth`, with no extra vertex-count hypothesis).

---

### 3. Center–Leaf Symmetry at $n = 1$ on $K_{1, 1} \cup lK_1$ in Section 3 (lines 471–473)

- **Source location (`arXiv:2306.15986v1`)**: `valence_6_28_2023-arxiv.tex`, Section 3, first theorem, lines 471–473 (proof on lines 475–491).
- **Compiled statement**: "For every two positive integers $n$ and $l$, there exist exactly $(l + 1)(l + 2)$ non-isomorphic super edge-magic labelings of $K_{1, n} \cup lK_1$."
- **Mathematical note**: The proof distinguishes the center $x$ from the leaves $y_1, \dots, y_n$ when forming the ordered adjacency matrix $A(G_f)$, giving $(l + 2)$ choices for the consecutive leaf-label block and $(l + 1)$ choices for $f(x)$. When $n \ge 2$, $x$ is the unique vertex of degree $n \ge 2$, so every isomorphism of labeled graphs fixes $x$ and the count $(l + 1)(l + 2)$ holds for all $l \ge 0$ (including $l = 0$). When $n = 1$, however, $K_{1, 1} \cong K_2$ has two vertices of degree $1$, and swapping $x$ and $y_1$ preserves the vertex-label set $\{f(x), f(y_1)\} \cup \{f(z_j)\}$ and the ordered adjacency matrix $A(G_f)$. Consequently, $K_{1, 1} \cup lK_1$ has $(l + 1)(l + 2) / 2$ isomorphism classes rather than $(l + 1)(l + 2)$: for $n = 1, l = 1$ ($K_{1, 1} \cup K_1$), the $3$ unordered endpoint-label pairs $\{1, 2\}, \{1, 3\}, \{2, 3\}$ yield $3$ isomorphism classes rather than $(1 + 1)(1 + 2) = 6$.
- **Lean counterexample**: `Papers.arxiv_2306_15986.counterexample_starUnion_one_one_iso_classes` (`Papers/arxiv_2306_15986/StarsIsomorphic.lean`).
- **Lean amended theorem**: `Papers.arxiv_2306_15986.card_nonIsomorphicSuperEdgeMagic_starUnion` (`Papers/arxiv_2306_15986/StarsIsomorphic.lean`, proving cardinality $(l + 1)(l + 2)$ for all $n \ge 2$ and $l \ge 0$).

---

### 4. Leaf-Maximum Valence Formula and Set Bounds $S_1^f, S_3^f$ in Section 3 (lines 517, 548–549)

- **Source location (`arXiv:2306.15986v1`)**: `valence_6_28_2023-arxiv.tex`, Section 3, displayed equations on line 517 and lines 548–549.
- **Compiled formulas**:
  1. Lines 516–517 write $\mathrm{val}(f) = f(x) + f(y_1) + 2n + l + 1 = f(x) + f(y_n) + n + 2$.
  2. Lines 548–549 write $S_1^f = [1, f(y_1)]$ and $S_3^f = [1, n + l + 1] \setminus (S_1^f \cup S_1^f)$.
- **Mathematical note**:
  1. Because the $n$ leaf labels form a consecutive interval ($f(y_n) = f(y_1) + n - 1$), substituting $f(y_1) = f(y_n) - (n - 1)$ into $f(x) + f(y_1) + 2n + l + 1$ yields $\mathrm{val}(f) = f(x) + f(y_n) + l + n + 2$, retaining the $+ l$ term. On $K_{1, 1} \cup K_1$ ($n = 1, l = 1$, so $|V| = 3$ and $|E| = 1$) with $f(x) = 1$, $f(y_1) = 2$, and isolated-vertex label $3$, the unique edge receives label $4$ so $\mathrm{val}(f) = 1 + 2 + 4 = 7 = 1 + 2 + 1 + 1 + 2$, whereas $f(x) + f(y_1) + n + 2 = 1 + 2 + 1 + 2 = 6$. Note that Fact 2 (lines 525–540) compares $\mathrm{val}(f_1) + 1 = \mathrm{val}(f_2)$ on the same graph $K_{1, n} \cup lK_1$, so $+ l$ cancels on both sides and Fact 2 holds as stated.
  2. In lines 548–549, $f(y_1) \in S_2^f$; as used immediately in the proof of the bijection $T_1 \to T_2$ on line 572 ($f(x) < f(y_1)$ for $f \in T_1$) and in Fact 3 ($T_1 \cup T_2$ partitions all super edge-magic labelings of $G$), the intended disjoint intervals around the leaf block $S_2^f = [f(y_1), f(y_n)]$ are $S_1^f = [1, f(y_1) - 1]$ and $S_3^f = [1, n + l + 1] \setminus (S_1^f \cup S_2^f) = [f(y_n) + 1, n + l + 1]$.
- **Lean counterexample**: `Papers.arxiv_2306_15986.counterexample_starUnion_one_one_valence_leafMax` (`Papers/arxiv_2306_15986/StarsIsomorphic.lean`).
- **Lean repaired declarations**: `Papers.arxiv_2306_15986.valence_eq_center_add_leafMax`, `Papers.arxiv_2306_15986.valence_consecutive_iff_center_add_leafMax` (`Papers/arxiv_2306_15986/StarsIsomorphic.lean`), and `Papers.arxiv_2306_15986.starSetOne`, `Papers.arxiv_2306_15986.starSetThree`, `Papers.arxiv_2306_15986.typeOne_typeTwo_partition` (`Papers/arxiv_2306_15986/StarsSuper.lean`).

---

### 5. Adjacent-Interval Criterion for Perfect Super Edge-Magicness of $K_{1, n} \cup lK_1$ in Section 3 (line 720)

- **Source location (`arXiv:2306.15986v1`)**: `valence_6_28_2023-arxiv.tex`, Section 3, line 720.
- **Compiled statement**: "Therefore, the only requirement needed for $K_{1, n} \cup lK_1$ to be perfect super edge-magic is $2l + 3 \ge n + 2$."
- **Mathematical note**: Lines 714–719 compute $\gamma(T_1) = [3, 2l + 3]$ and $\min \gamma(T_2) = n + 2$ (so $\gamma(T_2) = [n + 2, n + 2l + 2]$, corresponding to $S(T_1) = [2n + l + 4, 2n + 3l + 4]$ and $S(T_2) = [3n + l + 3, 3n + 3l + 3]$). Because these are sets of integers, $[3, 2l + 3] \cup [n + 2, n + 2l + 2]$ covers the full integer interval $[3, n + 2l + 2]$ not only when the two intervals overlap ($2l + 3 \ge n + 2$), but also when they are immediately adjacent ($n + 2 = (2l + 3) + 1$, i.e., $n = 2l + 2$). Thus $K_{1, n} \cup lK_1$ is perfect super edge-magic if and only if $n \le 2l + 2$ ($2l + 4 \ge n + 2$), giving $\mu_p^s(K_{1, n}) = \widetilde{\mu}_p^s(K_{1, n}) = \lfloor (n - 1) / 2 \rfloor$. For example, at $n = 2, l = 0$ ($K_{1, 2} \cong P_3$), $I_{K_{1, 2}} = \sigma_{K_{1, 2}} = [8, 9]$ is perfect super edge-magic while $2l + 3 = 3 < 4 = n + 2$; and at $n = 4, l = 1$ ($K_{1, 4} \cup K_1$), $S(T_1) = [13, 15]$ and $S(T_2) = [16, 18]$ meet consecutively to cover $I_G = \sigma_G = [13, 18]$ while $2l + 3 = 5 < 6 = n + 2$.
- **Lean counterexample**: `Papers.arxiv_2306_15986.counterexample_starUnion_two_zero_perfectSuperEdgeMagic` (`Papers/arxiv_2306_15986/StarsSuper.lean`, covering both $(n, l) = (2, 0)$ and $(n, l) = (4, 1)$).
- **Lean amended theorems**: `Papers.arxiv_2306_15986.isPerfectSuperEdgeMagic_starUnion_iff`, `Papers.arxiv_2306_15986.perfectSuperEdgeMagicDeficiency_star_eq`, and `Papers.arxiv_2306_15986.strongPerfectSuperEdgeMagicDeficiency_star_eq` (`Papers/arxiv_2306_15986/StarsSuper.lean`).

---

### 6. Intermediate Valence Bounds in the Proof of $\mu_p(K_{1, n}) < +\infty$ in Section 3 (lines 746–752, 777)

- **Source location (`arXiv:2306.15986v1`)**: `valence_6_28_2023-arxiv.tex`, Section 3, final theorem proof, lines 746–752 and line 777.
- **Mathematical note**: The theorem statement $\mu_p(K_{1, n}) < +\infty$ (lines 722–727) holds for every integer $n \ge 1$. Within the proof on lines 746–752 and 777, however, $\mathrm{val}_{\max}(G)$ is written as $3n + 3l + 3$ (which is $\max I_G$, the maximum *super* edge-magic valence) rather than $\max \lambda_G = 4n + 3l + 2$ (which lines 765 and 778 then explicitly realize via the edge-magic labelings $f_0, \dots, f_l$ with valences $4n + 2l + 2, \dots, 4n + 3l + 2$), and lines 751–752 and 777 state that super edge-magic labelings cover $[2n + 4, 3n + 3l + 3]$ (whereas $\min I_G = 2n + l + 4$, leaving $[2n + 4, 2n + l + 3]$ outside $I_G$ whenever $l \ge 1$). For instance, on $K_{1, 1} \cup K_1$ ($n = 1, l = 1$), $\sigma_G = I_G = [7, 9]$ omits $6 = 2n + 4 \in \lambda_G = [6, 9]$, and on $K_{1, 2} \cup K_1$ ($n = 2, l = 1$), $\lambda_G = [8, 13]$ exceeds $3n + 3l + 3 = 12$. Taking the edge-magic complements $\overline{f_0}, \dots, \overline{f_l}$ of the paper's family $f_0, \dots, f_l$ realizes every valence in $[2n + 4, 2n + l + 4]$, so together with $\sigma_G = [2n + l + 4, 3n + 3l + 3]$ and $[4n + 2l + 2, 4n + 3l + 2]$, every valence in $\lambda_G = [2n + 4, 4n + 3l + 2]$ is realized for all $l \ge n - 1$, establishing $\mu_p(K_{1, n}) \le n - 1 < +\infty$.
- **Lean counterexample**: `Papers.arxiv_2306_15986.counterexample_starUnion_one_one_max_valence` (`Papers/arxiv_2306_15986/StarsPerfect.lean`).
- **Lean theorems**: `Papers.arxiv_2306_15986.edgeMagicInterval_starUnion_eq_Icc`, `Papers.arxiv_2306_15986.low_valence_edgeMagicLabeling_starUnion`, `Papers.arxiv_2306_15986.high_valence_edgeMagicLabeling_starUnion`, `Papers.arxiv_2306_15986.isPerfectEdgeMagic_starUnion_of_le`, `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency_star_le`, and `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency_star_lt_top` (`Papers/arxiv_2306_15986/StarsPerfect.lean`).

## Source & Attribution

- **Title**: *Some new results concerning the valences of (super) edge-magic graphs* (arXiv metadata / running title: *Some results concerning the valences of (super) edge-magic graphs*)
- **Author(s)**: Yukio Takahashi, Francesc A. Muntaner-Batle, and Rikio Ichishima
- **Copyright**: Copyright © 2023 Yukio Takahashi, Francesc A. Muntaner-Batle, and Rikio Ichishima (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2306.15986 (`arXiv:2306.15986v1`, `arXiv math.CO`, submitted June 28, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed as-is without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2306_15986/` and the accompanying `README.md` are an AI-generated formalization adapted from `arXiv:2306.15986v1`, translating the paper's definitions, statements, examples, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, proposition, corollary, fact, theorem, and concrete figure construction from Sections 1–4 of `arXiv:2306.15986v1` is formalized on `SimpleGraph V` inside `namespace Papers.arxiv_2306_15986` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.

Problems 1 and 2 at the end of Section 4 (lines 822–827) ask open research questions ("For which real numbers $x$ ($0 < x < 1$) does there exist a sequence of graphs whose edge-magic or super edge-magic valence-density ratio $|\tau_{G_n^x}| / |\lambda_{G_n^x}|$ or $|\sigma_{H_n^x}| / |I_{H_n^x}|$ converges to $x$?") without claiming or assuming an answer; these open problem prompts are noted for context and are not theorem claims.

Six localized statement and intermediate-formula discrepancies in `arXiv:2306.15986v1` — each accompanied by a machine-checked counterexample on `SimpleGraph` carriers and a sharp amended theorem — are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2306.15986v1`) | Mathematical content | Lean module(s) |
|:--- |:--- |:--- |
| Section 1 (lines 100–209) | Edge-magic and super edge-magic labelings, consecutive edge-sum characterization, low/high characteristics $\gamma, \Gamma$, valence intervals $I_G, \lambda_G$, valence sets $\sigma_G, \tau_G$, perfect (super) edge-magic graphs, deficiencies $\mu, \mu_s, \mu_p, \mu_p^s$, and valence families $\mathfrak{F}^n, \mathfrak{E}^n$ (including $(K_{1, 2}, K_{1, 3}, \dots) \in \mathfrak{F}^2 \cap \mathfrak{E}^3$) | `PaperLib.Combinatorics.SimpleGraph.EdgeMagic.{Basic,Intervals,Perfect,Deficiency}`, `Papers.arxiv_2306_15986.Defs`, `Papers.arxiv_2306_15986.ExtremalValences`, `Papers.arxiv_2306_15986.StarsPerfect` |
| Section 1 (lines 210–226) | Enomoto–Lladó–Nakamigawa–Ringel bound $|E(G)| \le 2|V(G)| - 3$ and Ichishima–Muntaner-Batle–Rius-Font triangle existence for $|E(G)| \in \{2|V(G)| - 3, 2|V(G)| - 4\}$ | `PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Extremal`, `Papers.arxiv_2306_15986.ExtremalValences` |
| Section 2 (lines 228–420, Figures 1–3) | $|\sigma_G| = 1$ for $|E(G)| = 2|V(G)| - 3$, complementary labelings $\overline{f}$, paw-graph valence-$11$/$12$ example, $|\sigma_G| = 2$ for $|E(G)| = 2|V(G)| - 4$, infinite girth-$5$ family with $|E(G)| = 2|V(G)| - 5$, girth-$\ge 5$ valence uniqueness (and $K_{1, 3}$ extended-girth boundary), and exclusion of valence $3 + |E(G)| + |V(G)|$ for $|E(G)| \ge |V(G)|$ with girth $\ge 4$ | `Papers.arxiv_2306_15986.ExtremalValences`, `Papers.arxiv_2306_15986.GirthFiveFamily` |
| Section 3 (lines 424–543, Figures 4–5) | Sorted vertex-label sequences, bordered adjacency matrices $A(G_f)$, isomorphic labelings $f \cong g$, the $C_4 \cup K_1$ bordered-matrix example, star unions $K_{1, n} \cup lK_1$, consecutiveness of leaf labels, valence and characteristic formulas, and $(l + 1)(l + 2)$ enumeration of non-isomorphic super edge-magic labelings for $n \ge 2$ (plus the $n = 1$ symmetry boundary) | `Papers.arxiv_2306_15986.IsomorphicLabelings`, `Papers.arxiv_2306_15986.StarsIsomorphic` |
| Section 3 (lines 544–721) | Label sets $S_1^f, S_2^f, S_3^f$, partition $T_1 \sqcup T_2$, complementation bijection $T_1 \simeq T_2$, preservation of consecutive valences under complementation, consecutiveness of $S(T_1)$ and $S(T_2)$, exact interval $I_{K_{1, n} \cup lK_1} = [2n + l + 4, 3n + 3l + 3]$, perfection criterion $n \le 2l + 2$, and $\mu_p^s(K_{1, n}) = \widetilde{\mu}_p^s(K_{1, n}) = \lfloor (n - 1) / 2 \rfloor$ | `Papers.arxiv_2306_15986.StarsSuper` |
| Section 3 (lines 722–781, Figure 6) | Exact edge-magic interval $\lambda_{K_{1, n} \cup lK_1} = [2n + 4, 4n + 3l + 2]$, explicit high- and low-valence families $f_k$ and $\overline{f_k}$, perfect edge-magicness for $l \ge n - 1$, and $\mu_p(K_{1, n}) \le n - 1 < +\infty$ | `Papers.arxiv_2306_15986.StarsPerfect` |
| Section 4 (lines 783–818, Figure 7) | Strong perfect super edge-magic deficiency $\widetilde{\mu}_p^s(G)$ and the $C_3$ vs. $C_3 \cup K_1$ separation witness ($\mu_p^s(C_3) = 0$ while $11 \notin \sigma_{C_3 \cup K_1}$ and $2 \le \widetilde{\mu}_p^s(C_3)$) | `Papers.arxiv_2306_15986.Defs`, `Papers.arxiv_2306_15986.StarsPerfect` |

## Highlighted Declarations

- `Papers.arxiv_2306_15986.isSuperEdgeMagic_iff_exists_consecutive_sums` — characterization of super edge-magic graphs via consecutive induced edge sums.
- `Papers.arxiv_2306_15986.superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_three` and `Papers.arxiv_2306_15986.superEdgeMagicValences_ncard_eq_two_of_size_two_mul_sub_four` — exact cardinalities $|\sigma_G| = 1$ and $|\sigma_G| = 2$ for extremal sizes $2|V(G)| - 3$ and $2|V(G)| - 4$.
- `Papers.arxiv_2306_15986.infinite_family_girth_five_size_two_mul_sub_five` — infinite family of super edge-magic graphs of size $2|V(G)| - 5$ and girth $5$.
- `Papers.arxiv_2306_15986.superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_card_ge_five` and `Papers.arxiv_2306_15986.superEdgeMagicValences_ncard_eq_one_of_size_two_mul_sub_five_girth_ge_five` — unique super edge-magic valence when $|E(G)| = 2|V(G)| - 5$ and $g(G) \ge 5$ (for $|V(G)| \ge 5$ or finite cycle girth $\ge 5$).
- `Papers.arxiv_2306_15986.not_mem_superEdgeMagicValences_three_add_edge_add_vertex` — non-realizability of valence $3 + |E(G)| + |V(G)|$ when $|E(G)| \ge |V(G)|$ and $g(G) \ge 4$.
- `Papers.arxiv_2306_15986.card_nonIsomorphicSuperEdgeMagic_starUnion` — exact count $(l + 1)(l + 2)$ of non-isomorphic super edge-magic labelings of $K_{1, n} \cup lK_1$ for $n \ge 2$.
- `Papers.arxiv_2306_15986.typeOneEquivTypeTwo`, `Papers.arxiv_2306_15986.typeOneValences_eq_Icc`, `Papers.arxiv_2306_15986.typeTwoValences_eq_Icc`, and `Papers.arxiv_2306_15986.isPerfectSuperEdgeMagic_starUnion_iff` — complementation bijection $T_1 \simeq T_2$, consecutive valence intervals $S(T_1)$ and $S(T_2)$, and perfection criterion $n \le 2l + 2$ on $K_{1, n} \cup lK_1$.
- `Papers.arxiv_2306_15986.perfectSuperEdgeMagicDeficiency_star_eq` and `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency_star_lt_top` — exact evaluation $\mu_p^s(K_{1, n}) = \lfloor (n - 1) / 2 \rfloor$ and finiteness $\mu_p(K_{1, n}) < +\infty$.
- `Papers.arxiv_2306_15986.star_isSuperEdgeMagicValenceFamily_two` and `Papers.arxiv_2306_15986.star_isEdgeMagicValenceFamily_three` — $(K_{1, 2}, K_{1, 3}, \dots) \in \mathfrak{F}^2$ and $\mathfrak{E}^3$.
- `Papers.arxiv_2306_15986.cycleThree_union_isolated_not_perfectSuperEdgeMagic` — separation $\mu_p^s(C_3) = 0 < 2 \le \widetilde{\mu}_p^s(C_3)$ via $C_3 \cup K_1$.
