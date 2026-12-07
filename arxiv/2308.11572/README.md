# Neumaier Cayley Graphs (`arXiv:2308.11572v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Neumaier Cayley graphs* (`arXiv:2308.11572v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
or unproven conjecture hypotheses.

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing Mojtaba Jazaeri,
*Neumaier Cayley graphs*, `arXiv:2308.11572v1` (`Neumaier_Cayley_graphs-22-08-2023.tex`), together
with the amended statements proved in `Papers/arxiv-2308.11572/` and the machine-checked
counterexamples in `Papers/arxiv-2308.11572/ErrataCounterexamples.lean`. All items refer to
`arXiv:2308.11572v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 4.1, Equation (4.2) & Theorem 4.5 (`Neumaier_Cayley_graphs-22-08-2023.tex`, lines 252–268)

- **Source statement (`arXiv:2308.11572v1`)**: With $e \in C$ and $e \notin S$, line 253 writes
  $\overline{S}^2 - \overline{S}\,\overline{C} = \overline{S}(\overline{S} - \overline{C}) = \overline{S}\,\overline{S \setminus C}$
  and deduces Equation (4.2) and Theorem 4.5 with coefficients $(\lambda - a)$ on
  $\overline{S \setminus C}$ and $(\lambda - |C| + 1)$ on $\overline{C \setminus \{e\}}$.
- **Note**: Because $e \in C$ and $e \notin S$, one has
  $\overline{S} - \overline{C} = \overline{S \setminus C} - e$ rather than $\overline{S \setminus C}$.
  Hence $\overline{S}\,\overline{S \setminus C} = \overline{S}^2 - \overline{S}\,\overline{C} + \overline{S}$,
  increasing the coefficients on $\overline{S \setminus C}$ and $\overline{C \setminus \{e\}}$ by $1$
  to $(\lambda + 1 - a)$ and $(\lambda + 2 - |C|)$, respectively.
- **Lean repair & counterexample**: Amended in `subsetSum_sub_clique_eq`,
  `subsetSum_mul_sdiff_clique_eq`, `eq_4_2_repaired`, and `theorem_4_5_repaired`
  (`SchurRing.lean`), and refuted on $L_2(3)$ over $\mathbb{Z}_3 \times \mathbb{Z}_3$ in
  `counterexample_eq_4_2_and_theorem_4_5` (`ErrataCounterexamples.lean`).

### 2. Section 4.1, Example 4.6 (`Neumaier_Cayley_graphs-22-08-2023.tex`, lines 269–271)

- **Source statement (`arXiv:2308.11572v1`)**: States that $K_{m,\ldots,m}$ ($n$ parts of size $m$)
  has parameters $(nm, (n-1)m, (n-2)m, (n-1)m; n, n-1)$ and is a Cayley graph over
  $G = \mathbb{Z}_m^n$, and writes $(n^2, 2(n-1), n-2, 2; n, 1)$ for $L_2(n, n)$.
- **Note**: First, $|\mathbb{Z}_m^n| = m^n \ne nm$ in general (e.g. for $n = 3, m = 2$,
  $|\mathbb{Z}_2^3| = 8 \ne 6$); a natural abelian group of order $nm$ with an order-$m$ subgroup
  $H$ realizing $K_{m,\ldots,m} \cong \operatorname{Cay}(G, G \setminus H)$ is
  $\mathbb{Z}_n \times \mathbb{Z}_m$ with $H = \{0\} \times \mathbb{Z}_m$. Second, relative to the
  Section 2 parameter convention $(n, k, \lambda; a, c)$ ($a < c$, where $a$ is the nexus and $c$ is
  the clique size), both tuples swap $(a, c)$: $K_{m,\ldots,m}$ has nexus $a = n - 1$ and clique
  size $c = n$, while $L_2(n)$ has nexus $a = 1$ and clique size $c = n$.
- **Lean repair & counterexample**: Amended in `example_4_6_completeEquipartite` and
  `example_4_6_lattice` (`SchurRing.lean`), and witnessed for $(n, m) = (3, 2)$ in
  `counterexample_example_4_6_group_order` (`ErrataCounterexamples.lean`).

### 3. Section 4.1, Display Equation for $\overline{S \setminus C}^2$ (`Neumaier_Cayley_graphs-22-08-2023.tex`, lines 273–279)

- **Source statement (`arXiv:2308.11572v1`)**: For an abelian group $G$ and subgroup regular clique
  $C$, expands $\overline{S \setminus C}\,\overline{S \setminus C}$ with coefficients $(\lambda - 2a)$
  on $\overline{S \setminus C}$ and $(\lambda - |C| + 1)$ on $\overline{C \setminus \{e\}}$.
- **Note**: Propagating the missing $+\overline{S}$ from Equation (4.2) together with
  $\overline{S \setminus C} = \overline{S} - \overline{C \setminus \{e\}}$ and
  $\overline{C \setminus \{e\}}\,\overline{S \setminus C} = (a - 1)\overline{S \setminus C} + a\overline{G \setminus (S \cup \{e\})}$
  gives coefficients $(\lambda + 2 - 2a)$ on $\overline{S \setminus C}$ and $(\lambda + 2 - |C|)$ on
  $\overline{C \setminus \{e\}}$.
- **Lean repair & counterexample**: Amended in `sdiff_clique_sq_repaired` (`SchurRing.lean`), and
  refuted on $L_2(3)$ in `counterexample_sdiff_clique_sq` (`ErrataCounterexamples.lean`).

### 4. Section 4.1, Proposition 4.7 (`Neumaier_Cayley_graphs-22-08-2023.tex`, lines 300–302)

- **Source statement (`arXiv:2308.11572v1`)**: Writes the generating partition of $G$ as
  $\{\{e\}, C \setminus \{e\}, S \setminus C, G \setminus S\}$.
- **Note**: Because $e \notin S$, both $\{e\}$ and $G \setminus S$ contain $e$, so the four
  sets are not disjoint; the fourth cell (matching lines 280–298) is
  $G \setminus (S \cup \{e\})$.
- **Lean repair & counterexample**: Amended in `proposition_4_7_repaired` (`SchurRing.lean`), and
  refuted for the literal cell $G \setminus S$ on $L_2(3)$ in
  `counterexample_proposition_4_7_literal_compl` (`ErrataCounterexamples.lean`).

### 5. Section 4.3, Parameter Order Typo at $k = 6$ and $k = 10$ (`Neumaier_Cayley_graphs-22-08-2023.tex`, lines 317, 349, 370)

- **Source statement (`arXiv:2308.11572v1`)**: Writes $(15, 6, 1; 3, 1)$ at line 317,
  $(15, 10, 5; 1, 3)$ (with $a = 2, c = 3$) at line 349, $n = 18$ for $K_{10, 10}$ at line 349, and
  $(21, 10, 5, 4; 6, 2)$ for $T(7)$ at line 370.
- **Note**: Under $(n, k, \lambda; a, c)$ ($a < c$), the tuples are $(15, 6, 1; 1, 3)$,
  $(15, 10, 5; 2, 3)$, $(20, 10, 0; 1, 2)$ ($|V(K_{10, 10})| = 20$), and $(21, 10, 5, 4; 2, 6)$.
- **Lean repair & counterexample**: Amended in `valency_six_feasible` (`SmallValencyTwoToSeven.lean`)
  and `valency_ten_feasible` / `witness_johnson_fin7` (`SmallValencyTen.lean`); note `IsNeumaierWith.a_lt_c`
  rules out $a \ge c$ on any Neumaier graph (see `counterexample_example_4_6_group_order`).

### 6. Section 4.3, Valency $k = 8$ Counting and $c = 5$ Realizations (`Neumaier_Cayley_graphs-22-08-2023.tex`, lines 322, 344–345)

- **Source statement (`arXiv:2308.11572v1`)**:
  1. At $c = 3, a = 1$ (line 322), states $n = 18$ and rules it out by Equation (3.2).
  2. At $c = 5$ (line 344), lists only $(n = 25, a = 1)$ and $(n = 15, a = 2)$ and claims both are
     "impossible by Equation 3.2".
  3. At $c = 6$ (line 345), writes $n = 25$ for $a = 1$ and omits $a = 3, n = 12$.
- **Note**:
  1. For $k = 8, c = 3, a = 1$, Lemma 2.1 gives $3 \cdot 6 = (n - 3) \cdot 1$, so $n = 21$, and
     $(21, 8, 1; 1, 3)$ satisfies both Equations (3.1) and (3.2); it is instead ruled out because a
     $(3, 1)$-clique forces SRG $(21, 8, 1, 4)$, whose eigenvalue multiplicity formula fails
     integrality ($5 \nmid 72$).
  2. At $c = 5$, $5 \cdot 4 = (n - 5)a$ has three divisors $a \in \{1, 2, 4\}$ giving
     $(25, 8, 3; 1, 5)$, $(15, 8, 4; 2, 5)$, and $(10, 8, 6; 4, 5)$. All three satisfy Equation (3.2),
     and all three exist as strongly regular Neumaier graphs: $(25, 8, 3; 1, 5)$ is the Cayley
     lattice graph $L_2(5)$ over $\mathbb{Z}_5 \times \mathbb{Z}_5$, $(15, 8, 4; 2, 5)$ is the
     non-Cayley triangular graph $T(6)$, and $(10, 8, 6; 4, 5)$ is the Cayley complete equipartite
     graph $K_{2, 2, 2, 2, 2}$.
  3. At $c = 6$, $6 \cdot 3 = (n - 6)a$ gives $n = 24$ for $a = 1$ (eliminated by Remark 3.1,
     $2c \le k + 2$) and $n = 12$ for $a = 3$ (eliminated by Equation 3.1).
- **Lean repair & counterexample**: Amended in `not_isNeumaierWith_twentyone_eight_one_three`
  (`SmallValencyEliminations.lean`) and `valency_eight_feasible`, `valency_eight_cayley_feasible`,
  `valency_eight_twentyfive_iso_lattice`, `valency_eight_ten_iso_equipartite`, `witness_johnson_fin6`,
  and `no_neumaier_cayley_fifteen_eight` (`SmallValencyEight.lean`), with counterexample bundle
  `counterexample_valency_eight_c_five` (`ErrataCounterexamples.lean`).

### 7. Section 4.3, Valency $k = 9$ Case Analysis and $(16, 9, 4; 2, 4)$ (`Neumaier_Cayley_graphs-22-08-2023.tex`, line 347)

- **Source statement (`arXiv:2308.11572v1`)**: Omits $c = 6, a = 3, n = 14$; claims $c = 7, a = 3,
  n = 14$ (`(14, 9, 6; 3, 7)`) fails Equation (3.2); writes $n = 25$ (for $a = 1$) and $n = 18$
  (for $a = 2$) at $c = 8$ while omitting $a = 4, n = 12$; and discusses only the strictly Neumaier
  Cayley realization of $(16, 9, 4; 2, 4)$.
- **Note**: $(14, 9, 6; 3, 7)$ satisfies Equation (3.2) ($6 \cdot 2 = 4 \cdot 3$) and is
  eliminated instead by the complement-clique identity $l = (a - 1) + (k - c)$ when
  $n - c - 1 = k - a$ ($6 \ne 2 + 2$). At $c = 8$, $8 \cdot 2 = (n - 8)a$ gives $n = 24$ ($a = 1$,
  eliminated by Remark 3.1), $n = 16$ ($a = 2$, fails Eq. 3.1), and $n = 12$ ($a = 4$, fails
  Eq. 3.1). Moreover, $(16, 9, 4; 2, 4)$ is also realized by the strongly regular Neumaier Cayley
  graph $H(2, 4)^c$ with $\mu = 6$.
- **Lean repair & counterexample**: Amended in `l_eq_of_compl_clique_of_isNeumaierWith`
  (`SmallValencyCommon.lean`), `valency_nine_feasible`, and `witness_hamming24_compl_srg_neumaier`
  (`SmallValencyNine.lean`), with counterexample `counterexample_valency_nine_fourteen_and_sixteen`
  (`ErrataCounterexamples.lean`).

### 8. Section 4.3, Valency $k = 10$ Existence of $(27, 10, 1; 1, 3)$ and Eliminations at $(15, 10, 6; 3, 5)$ & $(14, 10, 7; 4, 7)$ (`Neumaier_Cayley_graphs-22-08-2023.tex`, lines 349, 351, 375–377)

- **Source statement (`arXiv:2308.11572v1`)**:
  1. At $c = 3, a = 1, n = 27$ (line 349), claims $n = 27, a = 1$ is "impossible by Equation 3.1".
  2. At $c = 5, a = 3, n = 15$ (line 351, `(15, 10, 6; 3, 5)`), claims impossibility by Theorem 3.3
     (the edge lower bound).
  3. At $c = 7, a = 4, n = 14$ (line 375, `(14, 10, 7; 4, 7)`), claims impossibility by
     Equation (3.2), and omits several $a$-divisors at $c = 8, 9$.
- **Note**:
  1. For $(27, 10, 1; 1, 3)$, Equation (3.1) reads $8 \cdot 0 = 2 \cdot 0$ and Equation (3.2) reads
     $2 \cdot 8 = 16 \cdot 1$, both of which hold. In fact, $(27, 10, 1; 1, 3)$ is realized by the
     complement of the Schläfli graph ($\operatorname{SRG}(27, 10, 1, 5)$) and admits explicit
     strongly regular Neumaier Cayley realizations over both non-abelian groups of order $27$:
     $\operatorname{Heis}_3 = (\mathbb{Z}_3 \times \mathbb{Z}_3) \rtimes \mathbb{Z}_3$ and
     $\mathbb{Z}_9 \rtimes \mathbb{Z}_3$.
  2. For $(15, 10, 6; 3, 5)$, Theorem 3.3 gives $40 + 12 + 12 + 6 = 70 \le 75 = |E|$, which holds;
     non-existence is proved instead via a complement $2$-factor / $2$-subset design analysis.
  3. For $(14, 10, 7; 4, 7)$, Equation (3.2) holds ($6 \cdot 2 = 3 \cdot 4$); it is eliminated by
     triangle handshaking ($6 \nmid 14 \cdot 10 \cdot 7 = 980$) as well as the complement-clique
     identity.
- **Lean repair & counterexample**: Proved in `valency_ten_feasible`,
  `isSRGWith_twentyseven_ten_one`, `witness_heis3_twentyseven_ten_one`, and
  `witness_zmod9_semidirect_twentyseven_ten_one` (`SmallValencyTen.lean`),
  `not_isNeumaierWith_fifteen_ten_six` (`SmallValencyElimFifteen.lean`), and
  `counterexample_valency_ten_twentyseven` and `counterexample_valency_ten_fifteen_and_fourteen`
  (`ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *Neumaier Cayley graphs*
- **Author(s)**: Mojtaba Jazaeri
- **Copyright**: Copyright © 2023 Mojtaba Jazaeri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11572 (`arXiv:2308.11572v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized arXiv version**: `arXiv:2308.11572v1` (2023-08-22).
- **External census context**: Where Section 4.3 mentions computer enumerations or R. J. Evans's
  2020 Queen Mary University of London Ph.D. thesis (*On regular induced subgraphs of edge-regular
  graphs*, `[Evans]`) for small-order vertex-transitive strictly Neumaier graphs on `16`, `24`, and
  `28` vertices, `[Evans]` is never axiomatized; instead, all parameter-tuple classifications,
  non-existence results, and every explicit Cayley and non-Cayley graph construction in the paper
  (plus the missed `(25, 8, 3; 1, 5)`, `(10, 8, 6; 4, 5)`, `(16, 9, 4, 6; 2, 4)`, and
  `(27, 10, 1; 1, 3)` realizations) are proved from first principles under standard Lean axioms.
- **Repaired source statements**: Mathematical discrepancies in `arXiv:2308.11572v1` (notably in
  Section 4.1 group-ring expansions and Section 4.3 small-valency case analyses) are amended in
  Lean and paired with machine-checked counterexamples in `## Formalization Notes` and
  `Papers/arxiv-2308.11572/ErrataCounterexamples.lean`.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2308_11572` and state theorems on shared
canonical carriers from `Mathlib` and `PaperLib` (`SimpleGraph`, `SimpleGraph.rightCayley`,
`SimpleGraph.IsEdgeRegularWith`, `SimpleGraph.IsRegularCliqueWith`, `SimpleGraph.IsSRGWith`,
`SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.squareGridGraph`,
`SimpleGraph.uniformHammingGraph`, `SimpleGraph.johnsonGraph`, `SimpleGraph.petersenGraph`,
`SimpleGraph.circulantGraph`, `Configuration.SymplecticTwoPoint`, `MonoidAlgebra`,
`SemidirectProduct`, `DihedralGroup`, `alternatingGroup`, and `Finset.IsRegularMulPDS`).

- `Papers/arxiv-2308.11572.lean`: Root export module and master classification theorems
  `small_valency_neumaier_cayley_classification` and `small_valency_neumaier_cayley_iff` covering
  all valencies `k ≤ 10`.
- `Papers/arxiv-2308.11572/Prelims.lean`: Section 2 preliminaries — `IsNeumaierWith` and
  `IsNeumaier`, regular-clique parameter uniqueness, diameter `{2, 3}` dichotomy, Remark 2.1
  (`eq_top_of_isRegularCliqueWith_eq`), Remark 2.2 equitable partition and quotient eigenvalues
  `k` and `c - a - 1` (`isEquitablePartition_cliquePartition`, `IsNeumaierWith.isRoot_charpoly_deg`,
  `IsNeumaierWith.isRoot_charpoly_clique_eig`), Remark 2.3 (`of_c_eq_two`, `of_l_eq_zero`,
  `card_le_of_ediam_le_two`), Lemma 2.1 (`lemma_2_1`), and right-translation Cayley graph lemmas on
  `SimpleGraph.rightCayley` (`ab⁻¹ ∈ S`, `exists_regularClique_one_mem`).
- `Papers/arxiv-2308.11572/DiameterTwo.lean`: Section 3 — double-counting equations `eq_3_1` and
  `eq_3_2`, Theorem 3.1 (`theorem_3_1`, `theorem_3_1_isSRGWith`), Corollary 3.2 (`corollary_3_2`),
  Remark 3.1 (`remark_3_1`), Theorem 3.3 edge lower bound and equality characterization
  (`theorem_3_3_bound`, `theorem_3_3_eq`), Remark 3.2 (`remark_3_2`), Lemma 3.4 (`lemma_3_4`), and
  Proposition 3.5 Hoffman clique bound and integer eigenvalues (`proposition_3_5`).
- `Papers/arxiv-2308.11572/Circulant.lean`: Section 4.2 — circulant/`rightCayley` isomorphism,
  partial difference set equivalences, and non-existence of non-trivial strongly regular Neumaier
  circulant and cyclic Cayley graphs (`no_nontrivial_srg_neumaier_circulant_zmod`,
  `no_nontrivial_srg_neumaier_cayley_isCyclic`), using Ma's Type II cyclic PDS triviality theorem
  (`PaperLib.Combinatorics.DifferenceSet.CyclicPDS`).
- `Papers/arxiv-2308.11572/SchurRing.lean`: Section 4 preamble, Section 4.1, and Section 5 —
  `subsetSum`, `invElem`, `IsSchurPartition`, `IsSchurRing`, Eq. (4.1) (`eq_4_1`), Observation 4.1
  (`observation_4_1`), Section 5 diameter-`3` non-existence (`no_diam_three_neumaier_cayley`),
  Proposition 4.2 (`proposition_4_2`), Lemma 4.3 (`lemma_4_3`), Remark 4.1 (`remark_4_1`),
  Proposition 4.4 (`proposition_4_4`), repaired Eq. (4.2) and Theorem 4.5 (`eq_4_2_repaired`,
  `theorem_4_5_repaired`), Example 4.6 (`example_4_6_completeEquipartite`, `example_4_6_lattice`),
  complement identities (`sdiff_clique_sq_repaired`, `compl_srg_groupRing`, `compl_mul_clique`,
  `compl_mul_sdiff_clique`), and amended Proposition 4.7 (`proposition_4_7_repaired`).
- `Papers/arxiv-2308.11572/SmallValencyCommon.lean`, `SmallValencyEliminations.lean`,
  `SmallValencyElimFifteen.lean`: Reusable handshaking divisibilities (`2 ∣ n * k`, `6 ∣ n * k * l`,
  `2 ∣ (k + 1 - c) * l`), complement-clique identity (`l_eq_of_compl_clique_of_isNeumaierWith`),
  graph uniqueness for `completeEquipartiteGraph` and `squareGridGraph`, group classifications of
  orders `10`, `15`, and `35`, and parameter eliminations (`isSRGWith_ten_six_three_four`,
  `not_isNeumaierWith_fifteen_ten_six`, `not_isNeumaierWith_sixteen_ten_six`,
  `not_isNeumaierWith_twentyone_eight_one_three`, `not_isNeumaierWith_thirty_nine_three`,
  `not_isSRGWith_twentyfour_eight_two`, `not_isSRGWith_twentyeight_nine_two`).
- `Papers/arxiv-2308.11572/SmallValencyTwoToSeven.lean`: Section 4.3 for `2 ≤ k ≤ 7`, including
  `W(2)` (`symplecticTwoGraph`), `H(2, 4)` vs. `shrikhandeGraph`, and `(petersenGraph)ᶜ`.
- `Papers/arxiv-2308.11572/SmallValencyEight.lean`: Section 4.3 for `k = 8`, including `L_2(5)`,
  `K_{2,2,2,2,2}`, `T(6)` (`johnsonGraph (Fin 6) 2`) and `no_neumaier_cayley_fifteen_eight`, and all
  four `(24, 8, 2; 1, 4)` strictly Neumaier Cayley graphs over `S_4` and `Z_2 × A_4`.
- `Papers/arxiv-2308.11572/SmallValencyNine.lean`: Section 4.3 for `k = 9`, including the two
  non-isomorphic `(28, 9, 2; 1, 4)` strictly Neumaier Cayley graphs over `Z_{28}` and
  `Z_2 × Z_{14}` (`not_iso_twentyEight_cayley`), `D_{16} ≃g Z_8 × Z_2`, and `(H(2, 4))ᶜ`.
- `Papers/arxiv-2308.11572/SmallValencyTen.lean`: Section 4.3 for `k = 10`, including Lemma 4.8
  (`lemma_4_8_thirtyfive_ten_three`), `T(7) ≃g Cay(Z_7 ⋊ Z_3, S)` (`t7CayleyIsoJohnson`), Clebsch
  complement (`clebschComplGraph`), and `(27, 10, 1; 1, 3)` strongly regular Neumaier Cayley
  realizations over `Heis_3` and `Z_9 ⋊ Z_3`.
- `Papers/arxiv-2308.11572/ErrataCounterexamples.lean`: Machine-checked counterexamples for
  `## Formalization Notes`.

### New Reusable Prerequisite Added to `PaperLib/`

- `PaperLib/Combinatorics/DifferenceSet/CyclicPDS.lean`: Leung–Ma / Ma triviality theorem for
  Type II regular partial difference sets in finite cyclic groups (`0 < m < k < v - 1` rules out
  square discriminants and forces `pdsDiscriminant k l m = v`), proved from cyclotomic character
  sums under standard Lean axioms.
