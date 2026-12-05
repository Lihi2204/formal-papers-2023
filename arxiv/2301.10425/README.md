# $k$-Power Graphs of Finite Groups (`arXiv:2301.10425v1`)

Lean 4 formalization of Swathi V V and M S Sunitha, *"$k$-Power Graphs of Finite Groups"*
(`arXiv:2301.10425v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Fifteen of the seventeen numbered statements hold verbatim as printed, while two
statements in Section 3 (`Theorem 10` on vertex degrees and `Theorem 15` on component
classification) are formally refuted under the paper's standing assumptions and proved in sharp
repaired form (see `## Formalization Notes`), with all downstream results in Sections 3–4
unconditionally proved.

## Source & Attribution

- **Title**: *$k$-Power Graphs of Finite Groups*
- **Author(s)**: Swathi V, M S Sunitha (published in the manuscript as Swathi V V, M S Sunitha)
- **Copyright**: Copyright © 2023 Swathi V, M S Sunitha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.10425 (`arXiv:2301.10425v1`); arXiv math.GR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, examples, remarks, and all 17 numbered theorems, propositions, and corollaries in
Sections 1–4 of `arXiv:2301.10425v1` (including Figures 1–5 on $S_3$ and $\mathbb{Z}_4$, the
$P(\mathbb{Z}_{31}, 2) \cong K_1 \sqcup 6 C_5$ decomposition, and the Shifting Chair Problem) are
formalized and proved under standard Lean axioms, with zero unformalized sections, zero
open-conjecture hypotheses, and zero external axiom pillars. Fifteen of the seventeen numbered
statements hold verbatim as printed, while two statements in Section 3—Theorem 10 (`main.tex`,
lines 425–445) on vertex degrees in $P(\mathbb{Z}_n, k)$ and Theorem 15 (`main.tex`,
lines 482–488) on the component classification of $P(\mathbb{Z}_n, k)$—have counterexamples under
the paper's standing assumptions ($n \ge 2$, $2 \le k \le n$) and are formally refuted and proved in
sharp repaired form (see `## Formalization Notes` below). Zero downstream results depend on the
false branches (all subsequent theorems in Sections 3–4 hold unconditionally and are proved).

## Formalization Notes

Two compiled statements in Section 3 of `arXiv:2301.10425v1` (`main.tex`) admit counterexamples under the paper's standing assumptions ($n \ge 2$ and $2 \le k \le n$). Each is accompanied by a concrete Lean 4 counterexample on `ZMod n`, a formal universal refutation theorem under standard Lean axioms, and a sharp repaired characterization:

- **Section 3, Theorem 10** (`main.tex`:425–445, `arXiv:2301.10425v1`): `Papers.arxiv_2301_10425.not_degree_cyclicKPowerGraph_fourth_branch`, `Papers.arxiv_2301_10425.counterexample_degree_cyclicKPowerGraph_three_two`, and `Papers.arxiv_2301_10425.not_and_nsmul_ne_addOrderOf_dvd` (sharp repaired theorem: `Papers.arxiv_2301_10425.degree_cyclicKPowerGraph`).
- **Section 3, Theorem 15** (`main.tex`:482–488, `arXiv:2301.10425v1`): `Papers.arxiv_2301_10425.not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime` and `Papers.arxiv_2301_10425.counterexample_connectedComponent_cyclicKPowerGraph_six_four` (sharp repaired theorem: `Papers.arxiv_2301_10425.forall_connectedComponent_cyclicKPowerGraph_iff`).

**Downstream coverage:** Zero results in Sections 3–4 are omitted; all subsequent claims (including Theorem 16 and Theorem 17) hold unconditionally and are proved in `Papers.arxiv_2301_10425`.

### 1. Vertex Degree Formula for $P(\mathbb{Z}_n, k)$ (Section 3, Theorem 10, `main.tex` lines 425–445, `arXiv:2301.10425v1`)

- **Compiled source statement**: For $\mathbb{Z}_n = \{0, 1, \dots, n - 1\}$, $d = \gcd(n, k)$,
  and $a \in \mathbb{Z}_n$ with $d \mid a$, Theorem 10 states:
  $\deg(a) = d - 1$ if $k a \equiv a \pmod n$ and $o(a) \mid k - 1$;
  $\deg(a) = d$ if $k a \not\equiv a \pmod n$ and $o(a) \mid k - 1$;
  $\deg(a) = d$ if $k a \equiv a \pmod n$ and $o(a) \nmid k - 1$;
  and $\deg(a) = d + 1$ if $k a \not\equiv a \pmod n$ and $o(a) \nmid k - 1$.
- **Analysis**: In $\mathbb{Z}_n$ with $k \ge 1$, the condition $k a \equiv a \pmod n$ is
  equivalent to $(k - 1) a \equiv 0 \pmod n$, i.e. $o(a) \mid k - 1$
  (`Papers.arxiv_2301_10425.not_and_nsmul_ne_addOrderOf_dvd`). Thus the second and third branches
  have mutually inconsistent conditions, while the fourth branch ($k a \not\equiv a \pmod n$ and
  $o(a) \nmid k - 1$) overlooks the case where the outgoing neighbor $b = k a \neq a$ is also one
  of the $d$ solutions to $k x \equiv a \pmod n$, which occurs precisely when
  $k^2 a \equiv a \pmod n$ (equivalently $o(a) \mid k^2 - 1$). In that overlap case the undirected
  edge $\{a, k a\}$ is already counted among the $d$ preimages of $a$, giving $\deg(a) = d$ rather
  than $d + 1$.
- **Counterexample under standing assumptions**: Take $n = 3$, $k = 2$ ($2 \le k \le n$), and
  $a = 1 \in \mathbb{Z}_3$. Then $d = \gcd(3, 2) = 1 \mid 1$, $2 \cdot 1 = 2 \not\equiv 1 \pmod 3$,
  and $o(1) = 3 \nmid 1$, yet $P(\mathbb{Z}_3, 2)$ has the single undirected edge $\{1, 2\}$ (with
  $0$ isolated), so $\deg(1) = 1 \neq d + 1 = 2$.
- **Lean refutation & counterexample**:
  `Papers.arxiv_2301_10425.not_degree_cyclicKPowerGraph_fourth_branch`,
  `Papers.arxiv_2301_10425.counterexample_degree_cyclicKPowerGraph_three_two`, and
  `Papers.arxiv_2301_10425.not_and_nsmul_ne_addOrderOf_dvd`
  (`Papers/arxiv_2301_10425/Cyclic.lean`).
- **Sharp repaired theorem**: For `[NeZero n]`, $1 \le k$, and $a \in \mathbb{Z}_n$ with
  $d = \gcd(n, k)$: when $d \nmid a$, $\deg(a) = 0$ if $o(a) \mid k - 1$ and $1$ otherwise; when
  $d \mid a$, $\deg(a) = d - 1$ if $o(a) \mid k - 1$, $\deg(a) = d$ if $o(a) \nmid k - 1$ and
  $o(a) \mid k^2 - 1$, and $\deg(a) = d + 1$ if $o(a) \nmid k^2 - 1$
  (`Papers.arxiv_2301_10425.degree_cyclicKPowerGraph`, with split forms
  `degree_cyclicKPowerGraph_of_not_dvd` and `degree_cyclicKPowerGraph_of_dvd`).

### 2. Component Classification of $P(\mathbb{Z}_n, k)$ (Section 3, Theorem 15, `main.tex` lines 482–488, `arXiv:2301.10425v1`)

- **Compiled source statement**: Theorem 15 states that every connected component of
  $P(\mathbb{Z}_n, k)$ is an isolated vertex ($K_1$), the complete graph $K_2$, or a cycle of
  length at least $3$ if and only if $\gcd(n, k) = 1$.
- **Analysis**: In the necessity argument (`main.tex`, line 487), assuming $\gcd(n, k) = d > 1$,
  the text counts the $d$ solutions to $k x \equiv k \pmod n$ and concludes $\deg(k) \ge 2$.
  However, when $k^2 \equiv k \pmod n$, $x = k$ itself is one of those $d$ solutions (producing no
  self-loop in the simple graph $P(\mathbb{Z}_n, k)$) and the outgoing image of $k$ is $k$, so
  $\deg(k) = d - 1$. In particular, whenever $d = 2$ and $k^2 \equiv k \pmod n$, every connected
  component of $P(\mathbb{Z}_n, k)$ is isomorphic to $K_2$ (matching the $k = n/2 + 1$ case of
  Theorem 16 when $n$ is even and $n/2$ is odd).
- **Counterexample under standing assumptions**: Take $n = 6$ and $k = 4$ ($2 \le k \le n$). Then
  $\gcd(6, 4) = 2 \neq 1$ (with $4^2 \equiv 4 \pmod 6$), yet $P(\mathbb{Z}_6, 4)$ consists of three
  disjoint $K_2$ components $\{0, 3\}$, $\{1, 4\}$, and $\{2, 5\}$.
- **Lean refutation & counterexample**:
  `Papers.arxiv_2301_10425.not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime` and
  `Papers.arxiv_2301_10425.counterexample_connectedComponent_cyclicKPowerGraph_six_four`
  (`Papers/arxiv_2301_10425/CyclicStructure.lean`).
- **Sharp repaired theorem**: For `[NeZero n]` and $k \in \mathbb{N}$, every connected component of
  $P(\mathbb{Z}_n, k)$ is isomorphic to $K_1$, $K_2$, or $C_m$ ($m \ge 3$) if and only if
  $\gcd(n, k) = 1$ or ($\gcd(n, k) = 2 \;\wedge\; k^2 \equiv k \pmod n$)
  (`Papers.arxiv_2301_10425.forall_connectedComponent_cyclicKPowerGraph_iff`).

- **Downstream results omitted**: None (all subsequent results in Sections 3–4, including Theorem 16
  and Theorem 17, hold unconditionally and are proved).

All paper-specific declarations live inside `namespace Papers.arxiv_2301_10425` and are exported
by [`Papers/arxiv_2301_10425.lean`](Papers/arxiv_2301_10425/).

## Module Layout

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2301_10425/Basic.lean`](Papers/arxiv_2301_10425/Basic.lean) | Section 1 & Section 2 (first half): undirected and directed $k$-power graphs (`kPowerGraph`, `cyclicKPowerGraph`, `dirKPowerGraph`, `cyclicDirKPowerGraph`), multiplicative order and primitive roots modulo $m$ (`mulOrderMod`, `IsPrimitiveRootMod`), modular invariance, exact edge-count formulas (Theorem 1 & Corollary 2), $S_3$ and $\mathbb{Z}_4$ examples (Examples 1–2, Figures 1–5), tree property of connected $k$-power graphs (Proposition 3), and connectedness & diameter bounds (Theorem 4). |
| [`Papers/arxiv_2301_10425/Structure.lean`](Papers/arxiv_2301_10425/Structure.lean) | Section 2 (second half): $K_4$-freeness and clique-number characterization $\omega(P(G, k)) \le 3$ with equality iff $\exists x \in G,\; o(x) > 3,\; o(x) \mid k^3 - 1,\; o(x) \nmid k - 1$ (Theorem 5), $3$-colorability $\chi(P(G, k)) \le 3$ (Theorem 6), $P(\mathbb{Z}_{31}, 2) \cong K_1 \sqcup 6 C_5$ decomposition and non-perfection (Remark 1), star $k$-power graph classification via $\mathbb{Z}_4$ and $Q_8$ (Theorem 7), empty $k$-power graphs with Klein four-group witness (Theorem 8), and forest $k$-power graphs (Theorem 9). |
| [`Papers/arxiv_2301_10425/Cyclic.lean`](Papers/arxiv_2301_10425/Cyclic.lean) | Section 3 (first half): linear congruences and vertex degrees in $P(\mathbb{Z}_n, k)$ (Theorem 10, refuted & repaired), prime-divisor connectedness $\pi(n) \setminus \pi(k) = \emptyset$ (Theorem 11), isolated identity and order preservation in the coprime case (Proposition 12), and connected-component lower bound and $\tau(n)$ equality via primitive roots (Theorem 13). |
| [`Papers/arxiv_2301_10425/CyclicStructure.lean`](Papers/arxiv_2301_10425/CyclicStructure.lean) | Section 3 (second half): component classification into $K_1$, $K_2$, or $C_m$ (Proposition 14 & Theorem 15, refuted & repaired), and explicit $2 K_{1, n/2 - 1}$ and $(n/2) P_2$ decompositions for even $n$ with odd $n/2$ (Theorem 16). |
| [`Papers/arxiv_2301_10425/Application.lean`](Papers/arxiv_2301_10425/Application.lean) | Section 4: directed cyclic $k$-power graphs (`cyclicDirKPowerGraph`) and the Shifting Chair Problem (Theorem 17). |
| [`Papers/arxiv_2301_10425.lean`](Papers/arxiv_2301_10425/) | Top-level umbrella re-exporting `Basic`, `Structure`, `Cyclic`, `CyclicStructure`, and `Application`. |

## Main Results Summary

| Paper Item | Lean Declaration(s) (`Papers.arxiv_2301_10425`) |
| :--- | :--- |
| Section 1: $P(G, k) \subseteq P(G)$, $\overrightarrow{P}(G, k)$, $\mathrm{ord}_m(a)$, primitive roots | `kPowerGraph`, `kPowerGraph_le_powerGraph`, `cyclicKPowerGraph`, `dirKPowerGraph`, `cyclicDirKPowerGraph`, `mulOrderMod`, `IsPrimitiveRootMod`, `isPrimitiveRootMod_iff_isPrimitiveRootUnit` |
| Section 2, Theorem 1: Edge count of $P(G, k)$ | `card_edgeFinset_kPowerGraph`, `card_edgeFinset_kPowerGraph_rat` |
| Section 2, Corollary 2: Edge count of $P(\mathbb{Z}_n, k)$ | `card_edgeFinset_cyclicKPowerGraph`, `card_edgeFinset_cyclicKPowerGraph_rat` |
| Section 2, Examples 1–2 (Figures 1–5): $P(S_3, k)$ ($k = 2, 3, 4, 5$) and $P(\mathbb{Z}_4, 2)$ | `kPowerGraph_perm_fin_three_{two,three,four,five}_adj_iff`, `cyclicKPowerGraph_four_two_eq_starGraph`, `isTree_cyclicKPowerGraph_four_two` |
| Section 2, Proposition 3: Connected $P(\mathbb{Z}_n, k)$ (and $P(G, k)$) is a tree | `isTree_kPowerGraph_of_connected`, `isTree_cyclicKPowerGraph_of_connected`, `connected_cyclicKPowerGraph_iff_exists_dvd_pow` |
| Section 2, Theorem 4: Connectedness and diameter bound $\mathrm{diam}(P(G, k)) \le 2 \max_{x \in G} n_x$ | `connected_kPowerGraph_iff`, `minPowOrderDiv`, `diam_kPowerGraph_le_two_mul_sup`, `ediam_kPowerGraph_le_two_mul_sup`, `kPowerGraph_zmod_eight_two_benchmark` |
| Section 2, Theorem 5: $\omega(P(G, k)) \le 3$ and characterization of $\omega(P(G, k)) = 3$ | `cliqueFree_kPowerGraph_four`, `cliqueNum_kPowerGraph_le_three`, `cliqueNum_kPowerGraph_eq_three_iff` |
| Section 2, Theorem 6: $\chi(P(G, k)) \le 3$ | `colorable_kPowerGraph_three`, `chromaticNumber_kPowerGraph_le_three` |
| Section 2, Remark 1: $P(\mathbb{Z}_{31}, 2) \cong K_1 \sqcup 6 C_5$ has $\omega = 2$, $\chi = 3$, and is not perfect | `cyclicKPowerGraph31TwoIso`, `cliqueNum_cyclicKPowerGraph_31_2`, `chromaticNumber_cyclicKPowerGraph_31_2`, `not_isPerfect_cyclicKPowerGraph_31_2` |
| Section 2, Theorem 7: Star $k$-power graph classification | `isStar_kPowerGraph_iff`, `isStar_kPowerGraph_iff_of_le_natCard`, `kPowerGraph_quaternion_two_eq_starGraph` |
| Section 2, Theorem 8: Empty $k$-power graph characterization | `kPowerGraph_eq_bot_iff`, `kPowerGraph_kleinFour_three_eq_bot`, `kPowerGraph_kleinFour_three_witness` |
| Section 2, Theorem 9: Forest $k$-power graph characterization | `isAcyclic_kPowerGraph_iff`, `kPowerGraph_structure_benchmark` |
| Section 3, Theorem 10: Vertex degree in $P(\mathbb{Z}_n, k)$ (refuted & repaired; see `## Formalization Notes`) | `degree_cyclicKPowerGraph_le`, `degree_cyclicKPowerGraph`, `counterexample_degree_cyclicKPowerGraph_three_two`, `not_degree_cyclicKPowerGraph_fourth_branch`, `not_and_nsmul_ne_addOrderOf_dvd` |
| Section 3, Theorem 11: Connectedness of $P(\mathbb{Z}_n, k)$ via $\pi(n) \setminus \pi(k) = \emptyset$ | `connected_cyclicKPowerGraph_iff_primeFactors_sdiff_eq_empty`, `connected_cyclicKPowerGraph_iff_primeFactors_subset` |
| Section 3, Proposition 12: Equal element orders across edges when $\gcd(n, k) = 1$ | `not_adj_zero_cyclicKPowerGraph_of_coprime`, `addOrderOf_eq_of_cyclicKPowerGraph_adj` |
| Section 3, Theorem 13: $c(P(\mathbb{Z}_n, k)) \ge \tau(n)$ and primitive-root equality condition | `card_divisors_le_card_connectedComponent_cyclicKPowerGraph`, `card_connectedComponent_cyclicKPowerGraph_eq_card_divisors_iff` |
| Section 3, Proposition 14 & Theorem 15: $K_1 / K_2 / C_m$ component classification (refuted & repaired; see `## Formalization Notes`) | `connectedComponent_cyclicKPowerGraph_of_coprime`, `forall_connectedComponent_cyclicKPowerGraph_iff`, `counterexample_connectedComponent_cyclicKPowerGraph_six_four`, `not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime` |
| Section 3, Theorem 16: $P(\mathbb{Z}_n, n/2) \cong 2 K_{1, n/2 - 1}$ and $P(\mathbb{Z}_n, n/2 + 1) \cong (n/2) P_2$ | `cyclicKPowerGraphHalfIso`, `cyclicKPowerGraphHalfIsoStar`, `cyclicKPowerGraphHalfAddOneIso` |
| Section 4, Theorem 17 & Shifting Chair Problem: $\mathrm{id}(a) = \mathrm{od}(a) = 1 \iff \gcd(n, k) = 1$ | `forall_inDegree_and_outDegree_eq_one_cyclicDirKPowerGraph_iff`, `shiftingChairPos`, `shiftingChairPos_natCast_succ`, `bijective_shiftingChairPos_iff`, `minShiftingChairWhistles_isLeast` |
