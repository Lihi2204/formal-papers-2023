# Formalization of `arXiv:2309.00991v1`

**Authors**: Darío García, Melissa Robles  
**Title**: *Pseudofiniteness and measurability of the everywhere infinite forest*  
**Venue**: *Journal of Symbolic Logic* (published 2025-12-10), DOI [`10.1017/jsl.2025.10172`](https://doi.org/10.1017/jsl.2025.10172)  
**Preprint**: [`arXiv:2309.00991v1`](https://arxiv.org/abs/2309.00991) (`main.tex`)

## Source & Attribution

- **Title**: *PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST*
- **Author(s)**: DARÍO GARCÍA, MELISSA ROBLES
- **Copyright**: Copyright © 2023 DARÍO GARCÍA, MELISSA ROBLES (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.00991 (`arXiv:2309.00991v1`); DOI: https://doi.org/10.1017/jsl.2025.10172; Journal of Symbolic Logic
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

This formalization covers all definitions, constructions, lemmas, propositions, theorems, and
corollaries across Sections 1–6 of `main.tex` (`arXiv:2309.00991v1`),
expressed on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers in
`namespace Papers.arxiv_2309_00991`:
- All sound claims and upstream results are formalized directly under standard Lean axioms.
- For five statements requiring sharper hypotheses (Lemma 2.6(2), Proposition 2.7, Definition 3.2
  and §§3.1 properties for $r \in \{0, 1\}$, Remark 4.11, and Definition 5.4 / Theorem 5.6(2)),
  both concrete domain counterexamples and the repaired theorems are proved in
  `Papers.arxiv_2309_00991`.
- For the two irreparably false key results over disconnected components — Lemma 3.12 / Theorem 3.13
  and Theorem 6.2 — compiling disproof theorems under all standing paper hypotheses, exact
  `exactTupleRank` / general-$k$ sandwich theorems, and validated exact subcases are formalized
  (see `## Refuted Key Results` and `## Formalization Notes` below).
- Expository literature remarks in Section 1 (Cherlin's open questions on the generic triangle-free
  graph and Urysohn sphere) and Section 5 (Dahan's Cayley constructions) are not independent results
  of the paper; Remark 5.9 (failure of one-basedness) and the existence of high-girth regular
  families realizing polynomial exact classes (Remark 5.10) are formalized directly via
  `not_isOneBased_T_infty` and `exists_highGirth_polynomialExactClass_witness`.

## Refuted Key Results

Two key multi-coordinate rank results in `arXiv:2309.00991v1` fail as stated when tuples intersect
connected components disjoint from the base parameter set:

- **Lemma 3.12 (`main.tex:886`) and Theorem 3.13 (`main.tex:917`, `arXiv:2309.00991v1`)**:
  `Papers.arxiv_2309_00991.counterexample_lemma_3_12_and_thm_3_13`
  proves under all standing hypotheses that in an $\aleph_1$-saturated model $V \models \mathcal{T}_\infty$
  with $A = \emptyset$ and adjacent vertices $b, c \in V$, we have $D(b/\emptyset) = \omega$,
  $D(c/\{b\}) = 1$, and $\operatorname{RM}(b/\emptyset) = \omega$, yet
  $\operatorname{SU}(b, c / \emptyset) = \operatorname{RM}(b, c / \emptyset) = \omega \neq \omega + 1 = \omega \oplus 1$.
  Exact rank equality holds globally using `exactTupleRank`
  (`Papers.arxiv_2309_00991.hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty`), and the
  paper's additive formula is proved in `lemma_3_12_of_c_mem_connClosure`,
  `lemma_3_12_of_mem_connClosure`, `thm_3_13_of_mem_connClosure`, and
  `thm_3_13_of_distinct_nonConnComponents`.
  - Downstream results not formalized (depend on refuted Lemma 3.12 and
    Theorem 3.13): only the unrestricted multi-variable equality
    $\operatorname{RM}(X) = (\omega \cdot m) \oplus n$ for $k \ge 2$ at `main.tex:1256` (which is
    itself refuted by `Papers.arxiv_2309_00991.counterexample_thm_6_2_literal`). All other
    downstream claims using these results (including Proposition 3.14 on forking independence,
    which relies solely on the $n = 1$ rank formula, and all $k = 1$ and valid $k \ge 2$ cases in §6)
    are proved in full.
- **Theorem 6.2 (`main.tex:1256`, `arXiv:2309.00991v1`)**: `Papers.arxiv_2309_00991.counterexample_thm_6_2_literal`
  proves under all standing hypotheses in a concrete $(k + 2)$-regular high-girth forest
  ultraproduct that $R(x_0, x_1) \subseteq \mathcal{M}^2$ and $R(x_1, a) \subseteq \mathcal{M}^2$
  are nonempty definable sets sharing the exact same counting polynomial $t_1 t_2$ ($\omega \oplus 1 = \omega + 1$),
  yet $\operatorname{RM}(R(x_0, x_1)) = \omega \neq \omega + 1 = \operatorname{RM}(R(x_1, a))$.
  - Downstream results not formalized (depend on refuted Theorem 6.2 at `main.tex:1256` and Theorem 3.13):
    no further paper results depend on this claim; only the unrestricted multi-variable equality
    $\operatorname{RM}(X) = (\omega \cdot m) \oplus n$ for general $k \ge 2$ (`main.tex:1256`,
    which relies directly on literal Theorem 3.13 at `main.tex:1277-1284`) is omitted. In its
    place, the formalization proves the exact $k = 1$ theorem (`OneVarDimension.lean`), the tight
    general-$k$ sandwich $\omega \cdot m \le \operatorname{RM}(X) \le (\omega \cdot m) \oplus n < \omega \cdot (m + 1)$
    (`thm_6_2_sandwich_graph`), and all exact-equality regimes (`thm_6_2_of_fst_eq_zero_graph`,
    `thm_6_2_of_distinct_nonConnComponents_graph`, `thm_6_2_of_k_le_one_graph`).

## Module Map

| Module | Paper Section(s) | Key Formalized Content & Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2309_00991`](Papers/arxiv_2309_00991/) | All | Public root module re-exporting all 20 submodules |
| [`Defs`](Papers/arxiv_2309_00991/Defs.lean) | §§1–6 | `IsPseudofiniteStructure`, `IsPseudofiniteTheory`, `sigmaRT3`, `pathSet`, `connClosure`, `convClosure`, `convDeg`, `distLang`, `T_infty`, `T_reg`, `T_reg_inf`, `SURankGe`, `ordinalDist`, `IsForestUltraproduct`, `nonstdCardGraph`, `leadingPairDeg`, `leadingCoeffLex` |
| [`AcyclicGraphs`](Papers/arxiv_2309_00991/AcyclicGraphs.lean) | §§1–2 | `RT3Graph`, `not_isPseudofiniteStructure_rt3Graph`, `GammaInftyGraph`, `GammaRegGraph`, Proposition 2.4 (`existsUnique_edist_eq_edistToSet_of_convClosure_eq`), Lemma 2.6 / Proposition 2.7 repairs & counterexamples, Proposition 2.9 (`exists_injective_index_tuple_of_two_le_convDeg`) |
| [`DistLangBridge`](Papers/arxiv_2309_00991/DistLangBridge.lean) | §§2–3 | Equivalence between `Language.graph` and `distLang` definable sets, `acl`, `dcl`, and strong minimality |
| [`QuantifierElimination`](Papers/arxiv_2309_00991/QuantifierElimination.lean) | §3.1 | `qe_T_infty_dist`, `qe_T_reg_inf_dist`, `qe_T_reg_dist` (`r ≥ 2`), graph-to-distance QE reduction |
| [`TreeStability`](Papers/arxiv_2309_00991/TreeStability.lean) | §3.1 | `isComplete_T_infty`, `isComplete_T_reg_inf`, `isComplete_T_reg` (`r ≥ 2`), prime models `GammaInftyGraph`/`GammaRegGraph`, $r = 0, 1$ counterexamples |
| [`StrongMinimality`](Papers/arxiv_2309_00991/StrongMinimality.lean) | §3.1 | `isStronglyMinimal_T_reg_inf`, `isStronglyMinimal_T_reg` (`r ≥ 2`), `acl = connClosure`, `isTrivialPregeometry_acl_T_reg_inf` |
| [`OmegaStability`](Papers/arxiv_2309_00991/OmegaStability.lean) | §3.1 | `isOmegaStable_T_infty`, `isOmegaStable_T_infty_dist`, `acl_eq_convClosure_T_infty`, `dcl_eq_convClosure_T_infty` |
| [`StabilityRanks`](Papers/arxiv_2309_00991/StabilityRanks.lean) | §§3.2, 6 | `ordMorleyRankGeIn_succ_of_forksOver`, `suRank_le_ordMorleyRank` (Fact 3.8), type compactness, $\aleph_1$-saturation of `ℕ`-ultraproducts, `pairDegToOrdinal` |
| [`SteinerInvariants`](Papers/arxiv_2309_00991/SteinerInvariants.lean) | §3.2 | `nonConnComponentCount`, `connSteinerRank`, `exactTupleRank`, sphere rank lower bounds via `AvoidBranchSphere` |
| [`MorleyRank`](Papers/arxiv_2309_00991/MorleyRank.lean) | §3.2 | Proposition 3.10 (`hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty`), `exactTupleRank` equality (`hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty`), `counterexample_lemma_3_12_and_thm_3_13`, subcase repairs |
| [`ForkingIndependence`](Papers/arxiv_2309_00991/ForkingIndependence.lean) | §§3.2, 5 | `nonForkingSets_T_infty_iff`, `nonForkingSets_T_infty_dist_iff`, `IsOneBasedTheory`, `IsOneBasedStructure`, `not_isOneBased_T_infty` (Remark 5.9 via Morley-sequence independence) |
| [`ForestUltraproducts`](Papers/arxiv_2309_00991/ForestUltraproducts.lean) | §§4.1–4.2 | No acyclic finite ultraproduct models $\mathcal{T}_\infty$, `edgeLift` girth/regularity (Propositions 4.2–4.4), `isPseudofiniteTheory_T_infty`, `isPseudofiniteTheory_T_reg`, algebraic independence (`evalNonstdPoly_injective`) |
| [`FiniteGraphCounting`](Papers/arxiv_2309_00991/FiniteGraphCounting.lean) | §4.2 | Uniform finite-graph $1$-variable definable partition and polynomial fiber counting (`exists_uniform_counting_partition_graph`) |
| [`DefinableCounting`](Papers/arxiv_2309_00991/DefinableCounting.lean) | §4.2 | Theorem 4.9, Theorem 4.10 (`exists_partition_polynomials_oneVar_graph`), Remark 4.11 (`two_dist_conj_counting_sharp`, `counterexample_remark_4_10_literal`) |
| [`AsymptoticClasses`](Papers/arxiv_2309_00991/AsymptoticClasses.lean) | §5 | `IsNDimAsymptoticClass`, bounded-degree $1$-dim asymptoticity, `not_isNDimAsymptoticClass_of_unbounded_deg` |
| [`Measurability`](Papers/arxiv_2309_00991/Measurability.lean) | §5 | Wolf `Projection Lemma`, `TinftyMAC_all_k`, `TinftyMAC_eventually_iff`, `polynomialMEC`, `Tinfty_measurable_n_variables`, `counterexample_def_5_4_and_thm_5_6_crossing`, `exists_highGirth_polynomialExactClass_witness` |
| [`PseudofiniteCountingNVar`](Papers/arxiv_2309_00991/PseudofiniteCountingNVar.lean) | §§5–6 | Uniform $n$-variable finite counting, `existsUnique_poly_nonstdCardGraph`, `nonstdCardGraph_succ_eq_sum_partition` |
| [`OneVarDimension`](Papers/arxiv_2309_00991/OneVarDimension.lean) | §6 | `hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_graph` and generic realization ($k = 1$ case of Theorem 6.2, including $\ell = 0$) |
| [`PseudofiniteDimensionBounds`](Papers/arxiv_2309_00991/PseudofiniteDimensionBounds.lean) | §6 | `exactTupleRank_sandwich_dist`, lower bounds for $m = 0$ and disconnected free components |
| [`PseudofiniteDimension`](Papers/arxiv_2309_00991/PseudofiniteDimension.lean) | §6 | `thm_6_2_sandwich_graph`, `thm_6_2_of_fst_eq_zero_graph`, `thm_6_2_of_distinct_nonConnComponents_graph`, `thm_6_2_of_k_le_one_graph`, `counterexample_thm_6_2_literal`, `thm_6_2_joint_nonvacuity_witness` |

## Formalization Notes

Seven compiled statements in `main.tex` (`arXiv:2309.00991v1`)
exhibit mathematical nuances when formalized literally under the standing hypotheses; every item
below includes both a compiling Lean counterexample under standard axioms and the corresponding
exact or repaired theorems in `namespace Papers.arxiv_2309_00991`.

### 1. Lemma 2.6(2) (`main.tex:519`)

- **Compiled statement**: Given vertices $a_1, a_2$ at distance $d$ in an acyclic graph $G$ and
  non-negative integers $k_1, k_2$ with $k_1 \le k_2 + d$ such that
  $\ell = \tfrac{1}{2}(k_1 + k_2 - d) \in \mathbb{N}$, there exists a unique $c \in P(a_1, a_2)$
  such that for all $b \in G$,
  $G \models D_{k_1}(b, a_1) \wedge D_{k_2}(b, a_2) \iff \operatorname{dist}(b, c) = \ell \text{ and } P(b, c) \cap P(a_1, a_2) = \{c\}$.
- **Observation**:
  1. The symmetric upper bound $k_2 \le k_1 + d$ is omitted: taking $d = 1, k_1 = 0, k_2 = 3, \ell = 1$
     satisfies $k_1 \le k_2 + d$ and $2\ell + d = k_1 + k_2$, while $k_2 - \ell = 2 > d$, and no
     vertex $c \in P(a_1, a_2)$ satisfies the equivalence on either `pathGraph 4` or `GammaInftyGraph`.
  2. When the conjunction is empty (e.g., on `pathGraph 2` with $a_1 = 0, a_2 = 1, d = 1, k_1 = 1, k_2 = 2, \ell = 1$),
     both $k_1 \le k_2 + d$ and $k_2 \le k_1 + d$ hold, yet the equivalence holds vacuously for both
     distinct vertices $c = 0$ and $c = 1$.
- **Lean declarations (`AcyclicGraphs.lean`)**:
  - Counterexamples: `counterexample_lemma_2_6_missing_upper_bound`, `counterexample_lemma_2_6_vacuous_uniqueness`
  - Repaired theorems: `exists_center_in_pathSet_of_bounds` (requiring both $k_1 \le k_2 + d$ and
    $k_2 \le k_1 + d$), `existsUnique_center_in_pathSet_of_bounds` (under witness separation or nonemptiness)

### 2. Proposition 2.7 (`main.tex:553`)

- **Compiled statement**: Assumes $\ell_{ij} = \tfrac{1}{2}(k_i + k_j - d_{ij}) \in \mathbb{Z}$
  alongside conditions (i) and (ii), without requiring $\ell_{ij} \ge 0$ (i.e. $d_{ij} \le k_i + k_j$).
- **Observation**: Taking $n = 2$, $d_{01} = 2$, and $k_0 = k_1 = 0$ gives $\ell = -1 \in \mathbb{Z}$
  while satisfying parity and (i)–(ii); every vertex $c \in \operatorname{conv}(\{a_0, a_1\})$
  then satisfies the equivalence vacuously across all three vertices of $\operatorname{conv}(\{a_0, a_1\})$.
- **Lean declarations (`AcyclicGraphs.lean`)**:
  - Counterexample: `counterexample_prop_2_7_negative_ell` (verified on both `GammaInftyGraph` and `pathGraph 3`)
  - Repaired theorems: `exists_center_in_convClosure_of_conds` (with $d_{ij} \le k_i + k_j$),
    `existsUnique_center_in_convClosure_of_conds` (adding nonemptiness/uniqueness hypotheses)

### 3. Definition 3.2 and §§3.1 Properties for $r \in \{0, 1\}$ (`main.tex:745`)

- **Compiled statement**: Definition 3.2 (`main.tex:745–751`) defines $\mathcal{T}_r$
  via the degree-$r$ axiom and acyclicity scheme while commenting out the infinity axiom scheme at
  `main.tex:747`. Proposition 3.3, Corollary 3.4, and Proposition 3.5 then state quantifier
  elimination in $\mathcal{L}'$, completeness, and strong minimality for $\mathcal{T}_r$.
- **Observation**: For $r \ge 2$, every nonempty acyclic $r$-regular graph is automatically infinite
  (`infinite_of_model_T_reg`), so `T_reg r` agrees with its infinite-model version. For $r = 0$
  and $r = 1$, finite models exist (`Unit` and `Bool` for $r = 0$; $K_2$ and $K_2 \sqcup K_2$ for
  $r = 1$), so literal `T_reg r` and `T_reg_dist r` fail completeness, quantifier elimination in
  $\mathcal{L}'$, and strong minimality.
- **Lean declarations**:
  - Counterexamples (`TreeStability.lean`): `counterexample_T_reg_zero_not_complete`,
    `counterexample_T_reg_zero_not_qe_dist`, `counterexample_T_reg_zero_not_stronglyMinimal`,
    `counterexample_T_reg_one_not_complete`, `counterexample_T_reg_one_not_qe_dist`,
    `counterexample_T_reg_one_not_stronglyMinimal`
  - Repaired theorems: `qe_T_reg_dist` (`QuantifierElimination.lean`), `isComplete_T_reg` /
    `isComplete_T_reg_dist` (`TreeStability.lean`), `isStronglyMinimal_T_reg` /
    `isStronglyMinimal_T_reg_dist` (`StrongMinimality.lean`) for $r \ge 2$; and `qe_T_reg_inf_dist`,
    `isComplete_T_reg_inf`, `isComplete_T_reg_inf_dist`, `isStronglyMinimal_T_reg_inf`,
    `isStronglyMinimal_T_reg_inf_dist` for all $r \in \mathbb{N}$ under `T_reg_inf r`

### 4. Lemma 3.12 and Theorem 3.13 (`main.tex:886`)

- **Compiled statement**: Lemma 3.12 states that for $\mathcal{M} \models \mathcal{T}_\infty$ and
  $D(c / A\bar{b}) = 1$, $\operatorname{RM}(\bar{b}, c / A) = \operatorname{RM}(\bar{b} / A) \oplus 1$.
  Theorem 3.13 iterates this to conclude
  $\operatorname{SU}(\bar{b} / A) = \operatorname{RM}(\bar{b} / A) = \bigoplus_{i=1}^n D(b_i / A\bar{b}_{<i})$.
- **Observation**: The proof at `main.tex:892` assumes the closest vertex $e \in \operatorname{conv}(A\bar{b})$
  lies on a path $P(b_1, a)$ with $a \in A$, overlooking the case where $c$ attaches to a connected
  component of $\bar{b}$ outside $\operatorname{conn}(A)$. Over $A = \emptyset$ in an $\aleph_1$-saturated
  model $V \models \mathcal{T}_\infty$ with adjacent $b, c \in V$, we have $D(b / \emptyset) = \omega$,
  $D(c / \{b\}) = 1$, and $\operatorname{RM}(b / \emptyset) = \omega$, while
  $\operatorname{SU}(b, c / \emptyset) = \operatorname{RM}(b, c / \emptyset) = \omega \neq \omega + 1 = \omega \oplus 1$.
- **Lean declarations (`SteinerInvariants.lean`, `MorleyRank.lean`)**:
  - Disproof: `counterexample_lemma_3_12_and_thm_3_13`
  - Exact general theorem using `exactTupleRank` ($(\omega \cdot m_{\mathrm{nc}}) + k_A$):
    `hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty`,
    `hasSURank_and_hasTypeOrdMorleyRank_tuple_T_infty_dist`
  - Validated subcases where the additive formula holds verbatim: `lemma_3_12_of_c_mem_connClosure`,
    `lemma_3_12_of_mem_connClosure`, `thm_3_13_of_mem_connClosure`,
    `thm_3_13_of_distinct_nonConnComponents`

### 5. Remark 4.11 (`main.tex:1141`)

- **Compiled statement**: Lists parameter-space partition formulas $\psi_1, \psi_2, \psi_{3,\ell}, \psi_4$
  and polynomials $p_1^\varphi, p_2^\varphi, p_3^\varphi$ for $D_{k_1}(x, y_1) \wedge D_{k_2}(x, y_2)$.
- **Observation**:
  1. $p_2^\varphi(t_1, t_2) = (t_1 - 1)^{\min\{k_1, k_2\}}$ and
     $p_3^\varphi(t_1, t_2) = (t_1 - 2)(t_1 - 1)^{\ell - 1}$ substitute $t_1$ ($\alpha = |M|$) instead
     of $t_2$ ($\beta = [d(k)]_{\mathcal{U}}$).
  2. $\psi_{3,\ell}$ ranges over $\ell \le \min\{k_1, k_2\}$, including $\ell = 0$ (overlapping
     $\psi_1$ with negative exponent $0 - 1 = -1$) and $\ell = \min\{k_1, k_2\}$ (overlapping $\psi_2$).
  3. When $k_1 = k_2 \ge 1$ and $y_1 = y_2$, $\psi_2$ holds ($\operatorname{dist}(y_1, y_2) = 0$) yet
     the fiber cardinality is $\beta(\beta - 1)^{k_1 - 1}$ rather than $(\beta - 1)^{k_1}$ (and row 4
     writes $p_3^\varphi = 0$ rather than $p_4^\varphi = 0$).
- **Lean declarations (`DefinableCounting.lean`)**:
  - Counterexample: `counterexample_remark_4_10_literal`
  - Repaired five-case theorem: `two_dist_conj_counting_sharp`

### 6. Definition 5.4 and Theorem 5.6(2) (`main.tex:1174`)

- **Compiled statement**: Definition 5.4 (`main.tex:1174–1178`) replaces Wolf's one-way implication in
  Definition 5.3 with the biconditional $|\varphi(\mathcal{M}; \bar{a})| = h_i(\mathcal{M}) \iff \mathcal{M} \models \psi_i(\bar{a})$
  simultaneously across all $\mathcal{M} \in \mathcal{C}$, and Theorem 5.6(2) (`main.tex:1189–1193`)
  asserts this biconditional for every class $\mathcal{C}_{d,g}$ with non-decreasing unbounded $d, g$.
- **Observation**: Distinct counting polynomials $p_i(|H_k|, d(k))$ can cross at small $k$. With
  $d(k) = k + 2$ and `crossingCounterexampleFormula`
  $(y_1 = y_2 \wedge x R y_1) \vee (y_1 \neq y_2 \wedge (x = y_1 \vee x = y_2))$, the fiber size is
  $k + 2$ when $y_1 = y_2$ and $2$ when $y_1 \neq y_2$; at $k = 0$ both polynomials equal $2$,
  preventing any disjoint parameter partition from satisfying the two-way biconditional at $k = 0$.
- **Lean declarations (`Measurability.lean`)**:
  - Counterexample: `counterexample_def_5_4_and_thm_5_6_crossing`
  - Repaired theorems: `TinftyMAC_all_k`, `isExactClassForAt_of_TinftyMAC_all_k` (implicational
    partition for all $k$), `TinftyMAC_eventually_iff` (cofinite biconditional for $k \ge N$),
    `polynomialMEC`, and `Tinfty_measurable_n_variables`

### 7. Theorem 6.2 (`main.tex:1256`)

- **Compiled statement**: Asserts that every nonempty definable $X \subseteq \mathcal{M}^k$ in a
  forest ultraproduct with counting polynomial $p_X(t_1, t_2)$ having leading monomial $A t_1^m t_2^n$
  satisfies $\operatorname{RM}(X) = (\omega \cdot m) \oplus n$.
- **Observation**:
  1. For $k \ge 2$, the proof at `main.tex:1278` relies on the literal Theorem 3.13 equality. In a
     concrete $(k + 2)$-regular high-girth forest ultraproduct, $D_1(x_0, x_1)$ and $D_1(x_1, a)$
     in $\mathcal{M}^2$ share counting polynomial $t_1 t_2$ ($\omega \oplus 1 = \omega + 1$), yet
     $\operatorname{RM}(D_1(x_0, x_1)) = \omega \neq \omega + 1 = \operatorname{RM}(D_1(x_1, a))$.
  2. For $k = 1$, the cardinality formula at `main.tex:1264` omits the boundary case $\ell = 0$, where
     the sphere reduces to the singleton $\{c\}$ of size $1$ and Morley rank $0$.
- **Lean declarations**:
  - Disproof (`PseudofiniteDimension.lean`): `counterexample_thm_6_2_literal`
  - Exact $k = 1$ theorem including $\ell = 0$ (`OneVarDimension.lean`):
    `hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_dist`,
    `hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_graph`
  - General-$k$ tight bounds and exact subcases (`PseudofiniteDimensionBounds.lean`,
    `PseudofiniteDimension.lean`): `thm_6_2_sandwich_dist`, `thm_6_2_sandwich_graph`,
    `thm_6_2_of_fst_eq_zero_graph`, `thm_6_2_of_distinct_nonConnComponents_graph`,
    `thm_6_2_of_k_le_one_graph`, and `thm_6_2_joint_nonvacuity_witness`
