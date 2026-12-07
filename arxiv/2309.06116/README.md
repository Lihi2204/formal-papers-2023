# Distinguishing Colorings, Proper Colorings, and Covering Properties without AC

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the set-theoretic graph results in Amitayu Banerjee,
Zalán Molnár, and Alexa Gopaulsingh, *"Distinguishing colorings, proper colorings, and covering
properties without the Axiom of Choice"* (`arXiv:2309.06116`), parameterized over an arbitrary
transitive $\mathsf{ZF}$ model `M : ZFClass.{u}` (`M.IsZFModel`) and proved entirely under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distinguishing colorings, proper colorings, and covering properties without the
  Axiom of Choice*
- **Author(s)**: Amitayu Banerjee, Zalán Molnár, Alexa Gopaulsingh
- **Copyright**: Copyright © 2024 Amitayu Banerjee, Zalán Molnár, Alexa Gopaulsingh (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06116 (`arXiv:2309.06116v3`; the local staging metadata
  records arXiv ID `2309.06116` without an explicit `vN` revision suffix); DOI:
  https://doi.org/10.26493/1855-3974.3233.185; *Ars Math. Contemp.* 24(4): 4 (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Formalization Notes

- **Axiom profile**: Every declaration across all modules uses only **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven assumptions.
- **Compiled theorem coverage (Sections 2–6)**: Every formalizable definition, graph construction
  ($G$, $G_1$, $H_1$, $H_1^1$, $G_2$, $G_2^1$, $G_3$, $G_4$, $G_5$, $G_6$, $G_7$), claim,
  proposition, theorem, and remark in `main.tex` (Sections 2–6) is
  formalized in `namespace Papers.arxiv_2309_06116` inside an arbitrary transitive $\mathsf{ZF}$
  model `M`.
- **Abstract `(a)` vs. Theorem 4.2 minimum-degree parameter**: Abstract item `(a)` (`main.tex:65`)
  considers $k \ge 2$ while Theorem 4.2 (`main.tex:324`) fixes $k \ge 3$ with $\delta(G) \ge k$.
  Our `theorem_4_2` and `theorem_4_2_iff` prove the 7-way equivalence for every `k : ℕ` with
  `2 ≤ k`, covering both formulations without weakening.
- **Section 7 open problems (`Question 7.1`, `main.tex:1255–1264`)**: Section 7 asks three open
  questions on whether general chromatic index, distinguishing number, or distinguishing index
  (excluding components isomorphic to $K_1$ or $K_2$) imply $\mathsf{AC}$ without well-orderable
  color sets. As open questions without proofs in the source, they are outside the proved theorem
  scope, though Question 7.1(3) matches the sharp hypothesis in our repair for Fact 3.1(4).
- **Discrepancies and sharp repairs ([Formalization Notes](#formalization-notes))**: Three minor discrepancies in the
  compiled text are accompanied by compiling counterexamples and sharp repairs:
  1. **Fact 3.1(4) (`main.tex:229`)**: The distinguishing index statement fails on $K_2$
     (`not_hasDistinguishingIndex_k2`) and graphs with $\ge 2$ isolated vertices;
     `wellOrderable_hasDistinguishingIndex` proves the sharp characterization excluding isolated
     edges and multiple isolated vertices, and
     `wellOrderable_infinite_connected_hasDistinguishingIndex` keeps Theorem 4.2(7) unaffected.
  2. **Proof of Theorem 5.1, `(5) ⇒ (1)` (`main.tex:909–910`)**: For $G_4$ with singleton parts
     $|A_i| = 1$, a maximal matching need not contain $\{r_i, x\}$
     (`g4_maximalMatching_counterexample_of_card_one`); `g4_maximalMatching_unique_of_two_le_card`
     proves the uniqueness claim for $2 \le |A_i|$, yielding an unconditional proof of
     `theorem_5_1`.
  3. **Theorem 6.4(4) (`main.tex:1234`) & Remark 6.5(3) (`main.tex:1251`)**: The one-vertex graph
     $K_1$ refutes the literal minimal-edge-cover statement in Theorem 6.4(4)
     (`not_theorem_6_4_item_4`) and refutes the antecedent of Remark 6.5(3)
     (`not_remark_6_5_three`, rendering the literal unqualified implication vacuous);
     `theorem_6_4_one_to_three` proves Theorem 6.4(1)–(3) verbatim, while
     `remark_6_2_repaired`, `remark_6_5_three_repaired`, `theorem_6_4_repaired`, and `remark_6_5`
     prove the intended equivalences under `Nontrivial ↥V`.
- **Fact 3.1(2) (`main.tex:225–226`) nonemptiness guard**: `exists_ne_inter_nonempty_of_no_surjection`
  and `exists_ne_inter_nonempty_of_no_surjection_of_isFunc` in `WellOrderedGraphs.lean` require
  `(hAne : A.Nonempty)` to exclude the degenerate case $A = \emptyset$, $X \neq \emptyset$ (see
  item 6 in [Formalization Notes](#formalization-notes)).
- **Internalized vs. ambient Lebesgue measure (Fact 3.1(3) & Prop 3.2(2), `main.tex:228, 242`)**:
  In addition to the ambient `MeasureTheory.volume` trace theorems on `{x : ℝ | realToZFSet x ∈ S}`
  (which coincide with the internal measure when `M = Set.univ` via `zfLebesgueMeasure_univ` and
  `isZFLebesgueMeasurable_univ_iff`, but become trivially `volume = 0` for models whose reals are
  ambient-null), `LebesgueZF.lean`, `HerrlichRhineghostZF.lean`, and `ShelahSoiferZF.lean`
  formalize choice-free Carathéodory measurability (`IsZFLebesgueMeasurable M`) and $\sigma$-finite
  Lebesgue measure (`zfLebesgueMeasure M`) directly inside every transitive $\mathsf{ZF}$ model
  `M`, proving `shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_measure_zero` (and
  `..._outerMeasure_zero_of_lt_top`). See item 5 in [Formalization Notes](#formalization-notes).

## Module Map (`namespace Papers.arxiv_2309_06116`)

- [`Papers/arxiv_2309_06116/`](Papers/arxiv_2309_06116/) — Package directory containing all 15
  Lean 4 modules.
- [`Defs.lean`](Papers/arxiv_2309_06116/Defs.lean) — Section 2 definitions: `CardLE`, `Equipotent`, `scottCard`,
  `IsZFGraph`, `zfSimpleGraph`, coloring/covering/automorphism/ray predicates, choice forms
  (`SatisfiesAC2`, `SatisfiesACFin`, `SatisfiesCountableACFin`, `SatisfiesCountableACKMulFin`,
  `SatisfiesPartialCountableACKMulFin`, `SatisfiesKonigRayChoice`), and
  `realize_graph_formula_iff_of_iso`.
- [`CardinalAndFinite.lean`](Papers/arxiv_2309_06116/CardinalAndFinite.lean) — Section 2 cardinal arithmetic:
  `equipotent_iff_cardLE_and_cardLE`, `IsZFFinite`, `IsZFDedekindFinite`, `hartogsNoSurjOrd`, and
  `exists_disjoint_wellOrdered_no_surjection_family`.
- [`WellOrderedGraphs.lean`](Papers/arxiv_2309_06116/WellOrderedGraphs.lean) — Section 3 (Fact 3.1, Prop 3.3):
  `wellOrderable_hasChromaticNumber`, `wellOrderable_hasChromaticIndex`,
  `wellOrderable_hasDistinguishingNumber`, `not_hasDistinguishingIndex_k2`,
  `wellOrderable_hasDistinguishingIndex`, `wellOrderable_hasMinimalVertexCover`,
  `wellOrderable_hasMinimalDominatingSet`, `wellOrderable_hasMaximalMatching`, and
  `wellOrderable_hasMinimalEdgeCover`.
- [`ShelahSoifer.lean`](Papers/arxiv_2309_06116/ShelahSoifer.lean) — Sections 2–3 Shelah–Soifer graph:
  `IsShelahSoiferDiff`, `shelahSoiferGraph`, `shelahSoiferGraph_isBipartite`,
  `exists_sub_mem_rat_add_sqrt_two_of_volume_pos`, `realsZF`, and `shelahSoiferEdgesZF`.
- [`LebesgueZF.lean`](Papers/arxiv_2309_06116/LebesgueZF.lean) — Section 3 choice-free $\mathsf{ZF}$
  Lebesgue outer measure and Carathéodory measurability inside `M`: `zfToReal`, `IsZFIntervalSeq`,
  `IsZFIntervalCover`, `zfLebesgueOuterMeasure`, `IsZFLebesgueMeasurable`, `zfOpenInterval`,
  `zfClosedInterval`, `zfLebesgueMeasure`, `zfLebesgueOuterMeasure_union_le`,
  `zfLebesgueOuterMeasure_zfTranslate`, and `zfOpenInterval_isZFLebesgueMeasurable`.
- [`HerrlichRhineghostZF.lean`](Papers/arxiv_2309_06116/HerrlichRhineghostZF.lean) — Section 3
  (Fact 3.1(3) inside `M` and `Set.univ` agreement): `le_zfIntervalSeqLength_of_cover_closedInterval`,
  `zfLebesgueOuterMeasure_zfOpenInterval`, `zfLebesgueMeasure_zfOpenInterval`,
  `isZFLebesgueMeasurable_zfOpenInterval_zero_one`, `zfLebesgueMeasure_zfOpenInterval_zero_one`,
  `exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueMeasure_pos`,
  `exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueOuterMeasure_pos_of_lt_top`,
  `zfLebesgueOuterMeasure_univ`, `zfLebesgueMeasure_univ`, and `isZFLebesgueMeasurable_univ_iff`.
- [`ShelahSoiferZF.lean`](Papers/arxiv_2309_06116/ShelahSoiferZF.lean) — Section 3 (Prop 3.2 in $\mathsf{ZF}$):
  `shelahSoiferZF_two_colorable_of_ac2`, `shelahSoiferZF_hasMinimalDominatingSet`,
  `shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_measure_zero`,
  `shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_outerMeasure_zero_of_lt_top`,
  `shelahSoiferZF_indepSet_not_nullMeasurable_or_volume_zero`, and
  `shelahSoiferZF_indepSet_not_measurableSet_or_volume_zero`.
- [`ChoicePrinciples.lean`](Papers/arxiv_2309_06116/ChoicePrinciples.lean) — Sections 2 & 4 choice equivalences:
  `satisfiesCountableACFin_iff_satisfiesPartialCountableACFin`,
  `satisfiesCountableACKMulFin_iff_satisfiesCountableACFin`,
  `satisfiesCountableACFin_iff_countableUnionFinite`, and
  `isZFDedekindFinite_sUnion_of_not_hasPartialChoiceFunc`.
- [`KonigLemma.lean`](Papers/arxiv_2309_06116/KonigLemma.lean) — Sections 2–4 König's lemma: `bfsLayer`,
  `infinite_locallyFinite_connected_equipotent_omega_and_wellOrderable`, and
  `satisfiesKonigRayChoice_iff_satisfiesCountableACFin`.
- [`ColorDrop.lean`](Papers/arxiv_2309_06116/ColorDrop.lean) — Section 4 ($G_1$, $H_1$): `fiberwise_inj_image_infinite`,
  `fiberwise_inj_image_dedekindFinite`, `fiberwise_inj_drop_one`, `fiberwise_inj_drop_three`,
  `g1Verts`, `g1Edges`, `h1Edges`, and `crossEdgesFam_not_hasPartialChoiceFunc`.
- [`ProperColorings.lean`](Papers/arxiv_2309_06116/ProperColorings.lean) — Section 4 (Claims 4.3–4.6, Thm 4.2 (1)–(5)):
  `g1_colorImage_infinite`, `g1_colorImage_dedekindFinite`, `g1_not_hasChromaticNumber`,
  `h1_not_hasChromaticIndex`, `satisfiesKonigRayChoice_iff_satisfiesG1ChromaticNumber`,
  `satisfiesKonigRayChoice_iff_satisfiesMinDegChromaticNumber`,
  `satisfiesKonigRayChoice_iff_satisfiesILFCChromaticNumber`, and
  `satisfiesKonigRayChoice_iff_satisfiesILFCChromaticIndex`.
- [`DistinguishingColorings.lean`](Papers/arxiv_2309_06116/DistinguishingColorings.lean) — Section 4 ($H_1^1$, Claims
  4.7–4.10, Thm 4.2): `h11Verts`, `h11Edges`, `h11_aut_fixes_spine`, `h11_zfAutOrbit_eq`,
  `h11_not_hasDistinguishingNumber`, `h11_not_hasDistinguishingIndex`, `theorem_4_2`,
  `theorem_4_2_iff`, and `exists_isZFModel_satisfiesKonigRayChoice_and_coloring_principles`.
- [`IrreducibleAndCoveringGraphs.lean`](Papers/arxiv_2309_06116/IrreducibleAndCoveringGraphs.lean) — Section 5 graph
  constructions ($G_2, G_2^1, G_3, G_4$): `g2_props`, `g21_props`, `g3_props`, and `g4_props`.
- [`IrreducibleAndCovering.lean`](Papers/arxiv_2309_06116/IrreducibleAndCovering.lean) — Section 5 (Claims 5.2–5.3,
  Thm 5.1): `g2_not_hasIrreducibleProperColoring`, `g21_not_hasMinimalDominatingSet`,
  `g3_minimalEdgeCover_pair_inter_subsingleton`, `g4_maximalMatching_counterexample_of_card_one`,
  `g4_maximalMatching_unique_of_two_le_card`, `theorem_5_1`, `theorem_5_1_iff`,
  `exists_isZFModel_satisfiesKonigRayChoice_and_ilfc_principles`,
  `not_satisfiesAC2_vonNeumann_four`, and
  `not_satisfiesKonigRayChoice_vonNeumann_omega_succ_five`.
- [`ACEquivalents.lean`](Papers/arxiv_2309_06116/ACEquivalents.lean) — Section 6 (Remarks 6.1–6.5, Thm 6.4): `k1Verts`,
  `not_theorem_6_4_item_4`, `not_remark_6_5_three`, `remark_6_1`, `remark_6_2_repaired`,
  `remark_6_3`, `theorem_6_4_repaired`, `theorem_6_4_one_to_three`, `remark_6_5_one`,
  `remark_6_5_two`, `remark_6_5_three_repaired`, `remark_6_5`, `satisfiesChoice_univ`, and
  `exists_isZFModel_satisfiesChoice_and_covering_principles`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2309_06116'
lake exe axioms --root 'Papers'
```

## Formalization Notes

<!-- Source paper attribution (adapted work):
     Adapted (AI-generated Lean 4 formalization notes) from: Amitayu Banerjee, Zalán Molnár, Alexa
     Gopaulsingh, "Distinguishing colorings, proper colorings, and covering properties without the
     Axiom of Choice", arXiv:2309.06116, https://arxiv.org/abs/2309.06116, DOI:
     https://doi.org/10.26493/1855-3974.3233.185. Original paper copyright (c) 2024 the author(s),
     licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
     warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
     mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
     original authors is implied. See Papers/arxiv_2309_06116/README.md.
-->

### Formalization Notes and Statement Discrepancies (`arXiv:2309.06116`)

This note records minor discrepancies encountered when formalizing Amitayu Banerjee, Zalán Molnár,
and Alexa Gopaulsingh, *"Distinguishing colorings, proper colorings, and covering properties
without the Axiom of Choice"* (`arXiv:2309.06116`, *Ars Math. Contemp.* 24(4): 4 (2024), DOI:
`10.26493/1855-3974.3233.185`, licensed under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), against `main.tex`
inside an arbitrary transitive $\mathsf{ZF}$ model under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Fact 3.1(4) (`main.tex:229`): Distinguishing index on well-ordered graphs

- **Compiled source statement**: *"Any graph based on a well-ordered set of vertices has a
  chromatic index, a distinguishing number, and a distinguishing index"* (citing Stawiski, *Ars
  Math. Contemp.* 23 (2023), proof of Theorem 3.8).
- **Discrepancy**: The distinguishing-index assertion omits the edge cases of a connected component
  isomorphic to $K_2$ and of two or more isolated vertices:
  - In $K_2$, the unique non-identity automorphism swaps the two endpoints and fixes the sole edge,
    so every edge coloring is preserved by a non-identity automorphism.
  - Similarly, a graph with at least two isolated vertices has an automorphism swapping two
    isolated vertices while fixing every edge.
- **Counterexample & sharp repair in [`WellOrderedGraphs.lean`](Papers/arxiv_2309_06116/WellOrderedGraphs.lean)**:
  - `k2Verts`, `k2Edges`, `isZFGraph_k2`, `isZFConnected_k2`, and `isZFWellOrderable_k2Verts`
    formalize $K_2$ on the well-orderable vertex set $\{\emptyset, \{\emptyset\}\}$ inside any
    transitive $\mathsf{ZF}$ model `M`.
  - `not_isZFDistinguishingEdgeColoring_k2` and `not_hasDistinguishingIndex_k2` prove in `M` that
    $K_2$ admits no distinguishing edge coloring and no distinguishing index.
  - `wellOrderable_hasDistinguishingIndex` proves the sharp repair assuming
    `¬ HasIsolatedEdge (zfSimpleGraph V E)` and
    `Subsingleton {v : ↥V // (zfSimpleGraph V E).neighborSet v = ∅}` (matching the exclusion in
    Question 7.1(3) at `main.tex:1260` for components isomorphic to $K_1$ or $K_2$).
  - `wellOrderable_infinite_connected_hasDistinguishingIndex` verifies both conditions for every
    infinite connected graph on a well-orderable vertex set, so Theorem 4.2(7) holds unaffected.

---

### 2. Proof of Theorem 5.1, `(5) ⇒ (1)` (`main.tex:909–910`): $G_4$ when $|A_i| = 1$

- **Compiled source step**: *"Let $M$ be a maximal matching of $G_{4}$. For all $i\in \omega$,
  there is at most one $x\in A_{i}$ such that $\{r_{i},x\}\in M$ since $M$ is a matching and there
  is at least one $x\in A_{i}$ such that $\{r_{i},x\}\in M$ since $M$ is maximal."*
- **Discrepancy**: The existence clause does not hold when $|A_i| = 1$. If $A_i = \{x_i\}$ is a
  singleton, then $\{t_i, x_i\}$ can belong to a maximal matching $M$, leaving $r_i$ unmatched and
  preventing $\{r_i, x_i\}$ from being added to $M$ because $x_i$ is already covered by $M$.
- **Counterexample, sharp lemma, and unconditional proof in
  [`IrreducibleAndCovering.lean`](Papers/arxiv_2309_06116/IrreducibleAndCovering.lean)**:
  - `g4_maximalMatching_counterexample_of_card_one` constructs in every transitive $\mathsf{ZF}$
    model `M` a disjoint countable family of singletons and a maximal matching $M_0$ of $G_4$
    containing no edge $\{r_i, x\}$ for any $i \in \omega$ and $x \in A_i$.
  - `g4_maximalMatching_unique_of_two_le_card` proves that for every $i \in \omega$ with
    $2 \le |A_i|$, every maximal matching $M_0$ of $G_4$ does match $r_i$ to a unique vertex
    $x \in A_i$.
  - `konig_of_satisfiesILFCMaximalMatching` recovers the choice function on arbitrary families of
    nonempty finite sets without modifying the theorem statement: when $|A_i| = 1$, the unique
    element of $A_i$ is definable without choice, and when $2 \le |A_i|$,
    `g4_maximalMatching_unique_of_two_le_card` selects the unique $x \in A_i$ matched to $r_i$.
    Consequently, `theorem_5_1` and `theorem_5_1_iff` hold unconditionally as stated.

---

### 3. Theorem 6.4(4) (`main.tex:1234`) and Remark 6.5(3) (`main.tex:1251`): $K_1$

- **Compiled source statements**:
  - Theorem 6.4(4) (`main.tex:1234`) lists *"Any connected bipartite graph has a minimal edge
    cover"* as equivalent to $\mathsf{AC}$.
  - Remark 6.5(3) (`main.tex:1251`) states *"The statement ``Every connected rayless graph has a
    minimal edge cover'' implies $\mathsf{AC_{fin}}$."*
- **Discrepancy**: Both statements omit the requirement that the connected graph has no isolated
  vertices (i.e., at least two vertices, `Nontrivial ↥V`), which the authors included in
  Proposition 3.3(4) (`main.tex:275`). The one-vertex edgeless graph $K_1$ is connected, bipartite,
  and rayless, yet has $E_{K_1} = \emptyset$ and therefore admits no edge cover even under
  $\mathsf{AC}$. (In the proof sketch of Remark 6.2 at `main.tex:1069–1157`, the graph $G_6$
  automatically has at least two vertices whenever the index set $I$ is nonempty, while the empty
  family trivially admits the empty choice function.)
- **Counterexamples & sharp repairs in [`ACEquivalents.lean`](Papers/arxiv_2309_06116/ACEquivalents.lean)**:
  - `k1Verts`, `k1Edges`, and `k1_isZFConnected_isZFBipartite_isZFRayless_not_hasMinimalEdgeCover`
    verify in every transitive $\mathsf{ZF}$ model `M` that $K_1$ is connected, bipartite, and
    rayless, yet has no minimal edge cover in `M`.
  - `not_theorem_6_4_item_4` and `not_remark_6_5_three` prove the negations of the literal
    unqualified statements `SatisfiesConnectedBipartiteMinimalEdgeCover M` (refuting Theorem 6.4(4))
    and `SatisfiesRaylessMinimalEdgeCover M` (refuting the antecedent of Remark 6.5(3), which
    would otherwise render the literal implication vacuously true) in every transitive $\mathsf{ZF}$
    model `M`.
  - `theorem_6_4_one_to_three` proves items (1)–(3) of Theorem 6.4 verbatim, while
    `remark_6_2_repaired`, `remark_6_5_three_repaired`, `theorem_6_4_repaired`, and `remark_6_5`
    prove the intended equivalences under the sharp assumption `Nontrivial ↥V` (equivalently, no
    isolated vertices for connected graphs).

---

### 4. Minimum-Degree Bound: Abstract `(a)` (`main.tex:65`) vs. Theorem 4.2 (`main.tex:324`)

- Abstract `(a)` (`main.tex:65`) states *"the minimum degree of $G$ is greater than $k$ ... for any
  fixed integer $k$ greater than or equal to 2"*, whereas Theorem 4.2 (`main.tex:322, 324`) defines
  $\mathcal{C}_k$ using $\delta(G) \ge k$ and fixes $k \ge 3$ (matching footnote 1 at `main.tex:88`,
  which cites Stawiski for $k = 2$ with $\delta(G) = 2$).
- In [`ProperColorings.lean`](Papers/arxiv_2309_06116/ProperColorings.lean) and
  [`DistinguishingColorings.lean`](Papers/arxiv_2309_06116/DistinguishingColorings.lean),
  `SatisfiesMinDegChromaticNumber M k` uses $\delta(G) \ge k$, and `theorem_4_2` /
  `theorem_4_2_iff` hold for every `2 ≤ k`, uniformly encompassing both `k ≥ 2` and `k ≥ 3`.

---

### 5. Fact 3.1(3) & Proposition 3.2(2) (`main.tex:228, 242`): Internalized Lebesgue Measure in `M`

- **Background nuance**: For an arbitrary transitive $\mathsf{ZF}$ model `M`, the subset of real
  numbers realized inside `M` is `realsZF M` ($\mathbb{R}^M$). Evaluating Mathlib's ambient
  `MeasureTheory.volume` externally on the trace `{x : ℝ | realToZFSet x ∈ S}` (as in
  `shelahSoiferZF_indepSet_not_nullMeasurable_or_volume_zero` and
  `shelahSoiferZF_indepSet_not_measurableSet_or_volume_zero`) matches Lebesgue measure inside `M`
  when `M = Set.univ` ($\mathbb{R}^M = \mathbb{R}$), but vanishes identically whenever
  $\mathbb{R}^M$ has ambient Lebesgue measure zero (for example, in any countable transitive
  model).
- **Internalized $\mathsf{ZF}$ Lebesgue measure in [`LebesgueZF.lean`](Papers/arxiv_2309_06116/LebesgueZF.lean),
  [`HerrlichRhineghostZF.lean`](Papers/arxiv_2309_06116/HerrlichRhineghostZF.lean), and
  [`ShelahSoiferZF.lean`](Papers/arxiv_2309_06116/ShelahSoiferZF.lean)**:
  - `zfLebesgueOuterMeasure M S` is defined choice-free via `M`-internal countable sequences of
    open intervals `(aₙ, bₙ)` with endpoints in `realsZF M`; `IsZFLebesgueMeasurable M S` is the
    Carathéodory condition tested against sets `T ∈ M` with `T ⊆ realsZF M`; and
    `zfLebesgueMeasure M S := ⨆ N : ℕ, zfLebesgueOuterMeasure M (S ∩ zfOpenInterval M (-N) N)`
    gives the $\sigma$-finite Lebesgue measure inside `M` without requiring countable choice
    ($\mathsf{AC}_\omega$).
  - `le_zfIntervalSeqLength_of_cover_closedInterval` proves the internal Heine–Borel lower bound
    (any `M`-internal cover of `[p, q] ∩ realsZF M` has length `≥ q - p`), yielding exact measure
    `ENNReal.ofReal (b - a)` on open intervals (`zfLebesgueMeasure_zfOpenInterval`) and non-vacuity
    (`isZFLebesgueMeasurable_zfOpenInterval_zero_one`, `zfLebesgueMeasure_zfOpenInterval_zero_one`)
    in every transitive $\mathsf{ZF}$ model `M`.
  - `exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueMeasure_pos` (and
    `exists_sub_mem_rat_add_sqrt_two_of_zfLebesgueOuterMeasure_pos_of_lt_top`) proves Fact 3.1(3)
    inside `M` via a choice-free finite-union Steinhaus argument, yielding the fully internalized
    Proposition 3.2(2) theorems `shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_measure_zero`
    and `shelahSoiferZF_indepSet_not_zfLebesgueMeasurable_or_outerMeasure_zero_of_lt_top`.
  - `zfLebesgueOuterMeasure_univ`, `zfLebesgueMeasure_univ`, and `isZFLebesgueMeasurable_univ_iff`
    prove that for `M = Set.univ` ($\mathbb{R}^M = \mathbb{R}$), these internal notions coincide
    identically with Mathlib's `MeasureTheory.volume` and `MeasureTheory.NullMeasurableSet`.

---

### 6. Fact 3.1(2) (`main.tex:225–226`): Domain-Nonemptiness Guard in Delhommé–Morillon

- **Compiled source statement**: *"Given a set $X$ and a set $A$ which is the range of no mapping
  with domain $X$, consider a mapping $f: A \rightarrow \mathcal{P}(X)\backslash \{\emptyset\}$ (with
  values non-empty subsets of $X$). Then there are distinct $a$ and $b$ in $A$ such that
  $f(a)\cap f(b) \neq \emptyset$."*
- **Nuance**: When $A = \emptyset$ and $X \neq \emptyset$, there is no mapping $g : X \to A$ (so
  $A$ is the range of no mapping with domain $X$), and $f = \emptyset$ vacuously maps $A$ into
  $\mathcal{P}(X) \setminus \{\emptyset\}$, yet $A$ contains no two distinct elements $a, b$.
- **Formalization in [`WellOrderedGraphs.lean`](Papers/arxiv_2309_06116/WellOrderedGraphs.lean)**:
  `exists_ne_inter_nonempty_of_no_surjection_of_isFunc` and
  `exists_ne_inter_nonempty_of_no_surjection` include the sharp guard `(hAne : A.Nonempty)` (and
  in `IrreducibleAndCovering.lean`, every application takes $A = B_i$ with $|B_i| = |A_i| + k \ge 1$).

