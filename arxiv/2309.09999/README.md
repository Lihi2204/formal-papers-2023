# Lean 4 Formalization of `arXiv:2309.09999v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shu-Chung Liu's preprint *"A renewal approach to prove the Four Color
Theorem unplugged, Part II: R/G/B Kempe chains in an extremum non-4-colorable MPG"*
(`arXiv:2309.09999v1`, Sections 9–14 of `RGB2_nolineno.tex`).

## Formalization Notes

### Formalization notes in `arXiv:2309.09999v1`

This document records claims in the compiled preprint `RGB2_nolineno.tex`
(`arXiv:2309.09999v1`, Shu-Chung Liu, *"A renewal approach to prove the Four Color Theorem unplugged,
Part II: R/G/B Kempe chains in an extremum non-4-colorable MPG"*) that do not hold as literally stated
under the paper's standing assumptions, together with formalized counterexamples and adjusted formulations
inside `namespace Papers.arxiv_2309_09999`.

---

### 1. Theorem `thm:EPediamond2` (`RGB2_nolineno.tex:465-470`, `arXiv:2309.09999v1`)

### Statement in Source
On `RGB2_nolineno.tex:468`, Theorem `thm:EPediamond2` states:
$$
\#\{T_{rgb}(EP - \{e\})\text{ of Type A}\} = \#\{T_{rgb}(EP - \{e\})\text{ of Type B}\}.
$$

### Mathematical Analysis
Both Type A and Type B `RGBTiling` sets on `Q = EP - {e}` are indeed nonempty
(`exists_typeA_of_ep`, `exists_typeB_of_ep`), and fixing an avoided outer edge color `c : EdgeColor`
yields an explicit `1 : 1` bijection `typeAAvoidsOuterEquivTypeBAvoidsOuter` implemented by
north-component Kempe switching `IsSemiMPG.switchComponent` (which is congruent via
`IsSemiMPG.isCongruent_switchComponent`, establishing both directions of congruence partnership in
`forall_typeA_exists_typeB_switch_of_ep` and `forall_typeB_exists_typeA_switch_of_ep`).

However, when counting **all** `RGBTiling`s without quotienting by outer color choices (i.e., the
set `{T : RGBTiling Q d_out | T.IsTypeA}` vs. `{T : RGBTiling Q d_out | T.IsTypeB}`):
- Every Type A tiling uses one color `c_out` on all four outer quad edges, so it avoids **two**
  non-outer colors (`c ≠ c_out`), each producing a distinct Type B switch.
- Every Type B tiling uses two distinct colors `c_N ≠ c_S` on opposite pairs of outer quad edges,
  so it avoids only **one** outer color (`c ∉ {c_N, c_S}`).

Double-counting the bijection `typeAAvoidsOuterEquivTypeBAvoidsOuter` over `c ∈ {.red, .green, .blue}`
therefore yields `2 * #Type A = #Type B` with `0 < #Type A`, so `#Type A ≠ #Type B` unconditionally
for every `EP ∈ eMPGN4` and every edge `e` (the `1 : 1` equality holds per avoided outer color `c`,
whereas `S₃` color-synonym permutations act freely and preserve the `1 : 2` ratio).

### Formal Counterexample & Adjusted formulation
- **Disproof (`Papers/arxiv_2309_09999/EDiamond.lean`)**: `ncard_typeA_ne_ncard_typeB_of_ep` proves
  `{T | T.IsTypeA}.ncard ≠ {T | T.IsTypeB}.ncard` for every `EP ∈ eMPGN4` and every dart `d₀`.
- **Concrete Finite Witness (`Papers/arxiv_2309_09999/FalseConjecture.lean`)**:
  `m1_exists_two_distinct_typeB_switches` and `m1_ncard_typeA_ne_ncard_typeB` exhibit the explicit
  `6`-vertex `4`-semi-MPG `Q₁ = M₁ - {01}` on which `0 < #Type A`, `2 * #Type A ≤ #Type B`, and
  `#Type A ≠ #Type B`.
- **Adjusted formulation (`Papers/arxiv_2309_09999/EDiamond.lean`)**: `two_mul_ncard_typeA_eq_ncard_typeB_of_ep`
  proves `0 < #Type A ∧ 2 * #Type A = #Type B`, paired with the per-color bijection
  `typeAAvoidsOuterEquivTypeBAvoidsOuter` and congruence switch theorems
  `forall_typeA_exists_typeB_switch_of_ep` and `forall_typeB_exists_typeA_switch_of_ep`.

---

### 2. Corollary `thm:R0_OneOddCycle`(b) (`RGB2_nolineno.tex:737-745`, `arXiv:2309.09999v1`)

### Statement in Source
On `RGB2_nolineno.tex:742`, Corollary `thm:R0_OneOddCycle`(b) states:
> *"Based on (a), $M \in e\mathcal{MPGN}4$ if and only if there [is] an R-tiling on $M$ who has
> exactly one red odd-cycle (or $oc(T_r) = 1$)."*

### Mathematical Analysis
- **Forward direction (`⇒`) holds**: every `EP ∈ eMPGN4` is non-`4`-colorable and admits an MPG
  R-tiling `T_r` with `oc(T_r) = 1` (formalized in `not_colorable_four_and_exists_oc_one_of_ep`).
- **Converse (`⇐`) fails**, both for `4`-colorable MPGs and for non-extremal non-`4`-colorable MPGs:
  1. **4-colorable MPG counterexample (`K₅ - {e}`)**: the `5`-vertex triangular bipyramid MPG
     `k5MinusEdgePlanarMap` is `4`-colorable (`colorable_four_k5MinusEdge`), hence not in `eMPGN4`,
     yet admits the MPG R-tiling `T_r = {s(0, 1), s(1, 2), s(0, 2)}` with `oddCycleNumber k5MinusEdge T_r = 1`.
  2. **Non-`4`-colorable non-extremal counterexample (`EP + v`)**: subdividing a triangular face of any
     `EP ∈ eMPGN4` by adding a degree-`3` vertex `v` yields an MPG `EP + v` of order `|V| + 1` that is
     non-`4`-colorable and not in `eMPGN4` (`subdivideFacePlanarMap_not_ep`), yet still admits an MPG
     R-tiling with `oc(T_r') = 1` (`subdivideFace_exists_mpgRTiling_oddCycleNumber_one`).

### Formal Counterexamples & Adjusted formulation
- **Disproofs (`Papers/arxiv_2309_09999/OddCycleR0Thm.lean`)**:
  - `not_thmR0_oneOddCycle_b` provides a counterexample to the literal converse via `k5MinusEdgePlanarMap`
    (`k5MinusEdge_not_ep`, `k5MinusEdge_rtiling_oddCycleNumber_one`).
  - `not_thmR0_oneOddCycle_b_non4col` refutes even the restriction to non-`4`-colorable MPGs via
    `subdivideFacePlanarMap` (`EP + v`).
- **Adjusted formulation (`Papers/arxiv_2309_09999/OddCycleR0Thm.lean`)**:
  - `not_colorable_four_iff_forall_mpgRTiling_oddCycleNumber_pos`: an MPG `M` (admitting an R-tiling)
    is non-`4`-colorable iff every MPG R-tiling satisfies `1 ≤ oddCycleNumber G T_r` (with `oc(T_r) = 1`
    attainable on `EP ∈ eMPGN4`, `not_colorable_four_and_exists_oc_one_of_ep`; adding order minimality
    among non-`4`-colorable MPGs restores equivalence to `EP ∈ eMPGN4`).

---

### 3. Definition `def:TanglingProperty` (`RGB2_nolineno.tex:164-166`, `arXiv:2309.09999v1`)

### Statement in Source
On `RGB2_nolineno.tex:165`, Definition `def:TanglingProperty` states that after vertex-color-switching
on `v₂` along `K_r|_{v_1}^{v_3}`:
> *"(A) $K_g|_{v_1}^{v_4}$ ... will be destroyed and (B) a new Kempe chain $K_g|_{v_2}^{v_3}$ ...
> will be created."*

(In the preceding discussion on `RGB2_nolineno.tex:150`, the same created chain is written as
$K_g|_{v_3}^{v_5}$.)

### Mathematical Analysis
Under the standard vertex coloring `(v₁, v₂, v₃, v₄, v₅) = (1, 2, 3, 4, 2)` around a degree-`5` vertex
`v₀`, vertex-color-switching on the `2`-`4` component `rC(v₂)` swaps colors `2 ↔ 4`, assigning `v₂`
color `4` while `v₃` keeps color `3`. Consequently, the boundary edge `v₂v₃` receives Klein color
`4 - 3`, which corresponds to `.blue` rather than `.green`, so `v₂` and `v₃` cannot be connected by a
green Kempe chain (`1`-`4` or `2`-`3`) in the switched coloring; the created green Kempe chain instead
connects `v₃` and `v₅` ($K_g|_{v_3}^{v_5}$), matching `RGB2_nolineno.tex:150`.

### Formal Counterexample & Repair
- **Unconditional Refutation (`Papers/arxiv_2309_09999/KempeOrbitsAndExtensions.lean`)**:
  `not_reachable_green_v2_v3_after_vcs_v2` proves unconditionally for **every** finite MPG `M`
  (`4 ≤ Nat.card V`), every dart `d₁` with `G.degree d₁.fst = 5`, and every `Deg5StandardColoring`
  (without assuming `IsExtremumNon4ColorableMPG`) that after VCS on `v₂`'s `2`-`4` component, `v₂`
  has color `4`, `v₃` has color `3`, `T_rgb'.color s(v₂, v₃) = .blue`, and
  `¬ (T_rgb'.colorGraph .green).Reachable v₂ v₃`.
- **Concrete Finite Witness (`Papers/arxiv_2309_09999/FalseConjecture.lean`)**:
  `m1_not_reachable_green_v2_v3_after_vcs_v2` instantiates this refutation on the explicit
  `6`-vertex MPG `m1PlanarMap` at degree-`5` vertex `0`.
- **Amended Statement (`Papers/arxiv_2309_09999/BlockTreeAndSwitching.lean`)**:
  `deg5_tanglingProperty_of_ep` establishes `TanglingProperty`, proving that VCS on
  `majorRedBlockV2` destroys `K_g|_{v_1}^{v_4}` and creates the green Kempe chain `K_g|_{v_3}^{v_5}`
  together with the red Kempe chain `K_r|_{v_2}^{v_4}`.

---

### 4. Explicit Domain and Extremum-Order Guards (`SecondFundamentalV1.lean`, `NecSufConditions.lean`)

In `thm:4ColorableIfandOnlyIf`, `thm:4ColorableIfandOnlyIf2`, and `thm:R0suf`
(`RGB2_nolineno.tex:588-598, 681-688`), the formalization makes two implicit standing hypotheses
of the source paper explicit:
1. **`4 ≤ Nat.card V` (`|M| ≥ 4`, excluding `K₃`)**: `IsMPG` (`MapBasic.lean`) includes `K₃`
   (`3 ≤ Nat.card V`), for which `K₃ - {e} ≅ P₃` is not `2`-connected and does not form a
   `4`-semi-MPG. Requiring `4 ≤ Nat.card V` ensures `Q := M - {e}` is a `4`-semi-MPG (`IsSemiMPG`).
2. **Explicit extremum witness `M₀` for `ω = |V₀|`**: Following `RGB2_nolineno.tex:721-722`
   (*"If we assume $e\mathcal{MPGN}4$ non-empty, then $\omega$ is well-defined"*), theorems involving
   `|M| ≤ ω` take an explicit witness `M₀ : PlanarMap G₀` with `IsExtremumNon4ColorableMPG M₀`
   and assume `Nat.card V ≤ Nat.card V₀`, without assuming that the Four Color Theorem fails.

## Source & Attribution

- **Title**: *A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B Kempe chains in an extremum non-4-colorable MPG*
- **Author(s)**: Shu-Chung Liu
- **Copyright**: Copyright © 2023 Shu-Chung Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.09999 (`arXiv:2309.09999v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with Shu-Chung Liu is implied.

## Scope & Verification

- **Axioms**: Every theorem in all 26 modules under `Papers/arxiv_2309_09999/` is proved from
  **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
  zero custom axioms.
- **Canonical carriers**: Planar graphs and maximal/semi-maximal planar maps are built directly
  on `SimpleGraph.PlanarMap` (`PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap`),
  `SimpleGraph.PlanarRotation`, `IsWagnerPlanar`/`IsMinor`, `PlanarMapSurgery`
  (`addEdgeGraph`/`addChord`/`addLeaf`), `PlanarMapChord` (`ChordSplit`/`splitAlongChord`),
  `NearTriangulation.onOuter`, and `SimpleGraph.IsVertexConnected`
  (`TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`).
- **Scope & formalization notes**:
  - The formalization covers Sections 9–14 of `arXiv:2309.09999v1` (`RGB2_nolineno.tex`), including
    both explicit counterexamples **Example 13.2 `M₁`** (Figure 32) and **`M₂`** (Figure 33,
    `EP_e_diamond_TypeA3.pdf` and `EP_e_diamond_TypeA4.pdf`) in `FalseConjecture.lean`.
  - Three compiled source claims do not hold as stated: `thm:EPediamond2`
    (`#Type A = #Type B`), `thm:R0_OneOddCycle`(b) (`M ∈ eMPGN4 ↔ ∃ T_r, oc(T_r) = 1`), and the
    chain-endpoint index `K_g|_{v₂}^{v₃}` in `def:TanglingProperty`. Each has an unconditional
    finite counterexample (`M₁ - {01}`, `K₅ - {e}`, and `M₁ - {0}`) and a verified adjusted formulation
    documented in `## Formalization Notes`.
  - The author's own *False Conjecture* `thm:4bsufnes` (Section 13) is formalized and disproved for
    all `ω ≥ 6` in `FalseConjecture.lean` via `M₁` (`M1Graph`, `6` vertices, degree sequence
    `(5, 5, 3, 3, 4, 4)`), together with the second `8`-vertex counterexample `M₂` (`M2Graph`,
    `18` edges, `12` faces).
  - Prose-only remarks and incomplete source fragments (`re:LastAttempt`, `re:KnotAsSimpleAs`,
    lines `804–817`, and the general `EP ⊕ M` (`|M| ≥ 5`) prose comparison) are not formalized
    as standalone Lean theorems; `evenCycleNumber` supplies the definition and `_def` lemma
    matching the source remark.

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2309_09999`:

| Module | Sections / Topics (`RGB2_nolineno.tex`) | Key Declarations |
|---|---|---|
| `MapBasic.lean` | Planar maps, MPGs, `n`-semi-MPGs, face rotation & dual cycles | `IsMPG`, `IsSemiMPG`, `sameFace_iff_exists_lt_minimalPeriod` |
| `Exactness.lean` | Discrete `1`-cochain exactness `H^1(M; A) = 0` & dual `H_1(M; ZMod 2) = 0` | `exact_of_faceSum_eq_zero`, `dualExact_of_vertexSum_eq_zero` |
| `CycleSeparation.lean` | Planar cycle Jordan face bipartition, alternating face quads, deg-5 chains | `cycle_face_bipartition`, `not_disjoint_alternating_face_quad`, `inter_nonempty_of_degree_five_chains` |
| `Tilings.lean` | R-tilings, R-tilings*, grand R-tilings, RGB-tilings, synonyms & Klein-4 duality | `EdgeColor`, `IsRTiling`, `IsRTilingStar`, `RGBTiling`, `RGBTiling.IsSynonym`, `colorable_four_iff_nonempty_rgbTiling` |
| `EdgeDeletion.lean` | `e`-diamond edge deletion `M - {e}`, MPG extension & minimal counterexamples | `deleteEdge`, `isSemiMPG_deleteEdge`, `exists_mpg_extending`, `colorable_four_of_planarMap_lt` |
| `ExtremumMPG.lean` | `EP ∈ eMPGN4` structural prerequisites (`Part I` lemmas used in `Part II`) | `IsExtremumNon4ColorableMPG`, `no_separating_triangle_of_ep`, `twelve_le_card_deg_five_of_ep` |
| `BlockTree.lean` | Sec 10.1 (`Def 10.3`, `Lem 10.5`, `Exs 10.7, 10.10`): `rBG`, `2^N`, VCS–ECS & `≅` | `redBlockGraph`, `canalEdgeGraph`, `CanalLine`, `redBlockGraph_isTree`, `mpg_redBlockGraph_isTree`, `RGBTiling.ecsSet`, `RGBTiling.IsCongruent`, `vcsColoring`, `ecs_two_sides_eq`, `ncard_rgbTiling_with_colorSet_eq` |
| `BlockTreeAndSwitching.lean` | Secs 9–10.1 (`Defs 10.1–10.2`, `Lem 10.4`): dual Kempe chains & tangling | `Deg5StandardColoring`, `TanglingProperty`, `deg5_tanglingProperty_of_ep`, `deg5_dual_kempe_chains_intersect` |
| `EDiamond.lean` | Sec 11: Types A/B/C/D, `thm:EPediamond`, `thm:EPediamond2` repair, `thm:EPNScolorable` | `ep_ediamond_typeA_or_typeB`, `IsSemiMPG.isCongruent_switchComponent`, `forall_typeA_exists_typeB_switch_of_ep`, `two_mul_ncard_typeA_eq_ncard_typeB_of_ep`, `ncard_epFlippedGraphSet_eq_of_ep` |
| `KempeEquivalence.lean` | Sec 10 (10.2–10.4): skeleton `≡`, `Σ`-extension equiv, `Lem 10.8` (`thm:rCijrCLk`) | `IsSkeletonEquivalent`, `Deg5IsSkeletonEquivalentModSyn`, `Deg5SigmaExtensionEquiv`, `rCijrCLk_preserves_skeleton` |
| `KempeOrbitsAndExtensions.lean` | Secs 10.2–10.4 (`Exs 10.7, 10.9`): orbits, `Co[v₀:1..4]`, `def:TanglingProperty` `L165` | `ecs_rCL12`, `ecs_rCL34`, `deg5_two_orbits_of_fixed_redSet`, `deg5_extend_color2_double_abandoned`, `not_reachable_green_v2_v3_after_vcs_v2` |
| `TilingCollections.lean` | Sec 12 setup: `RT_0r`, `GT_2g^x`, `BT_4b`, `RGBT_ky`, boundary counting | `RT0r`, `GT2g`, `GT2gDir`, `BT4b`, `RGBT0`, `RGBT2Dir`, `RGBT4`, `rgbT0_red_eq_union` |
| `SecondFundamentalV1.lean` | Sec 12: `thm:4ColorableIfandOnlyIf`, `thm:4ColorableIfandOnlyIf2` | `colorable_four_iff_gt2g_east_or_slash_nonempty`, `isExtremumNon4ColorableMPG_iff_gt2g_east_slash_empty` |
| `SecondFundamentalV2Pre.lean` | Sec 12: `thm:twoChainsEven` and insertion/edge-deletion RGB-tiling bridges | `two_chains_even_length`, `mpgRTiling_insert_deleteEdge` |
| `SecondFundamentalV2.lean` | Sec 12: `thm:R0G2B4` (Second Fundamental Theorem v2) | `second_fundamental_v2` |
| `NecSufConditions.lean` | Sec 12.1: `thm:R0suf` (v3 iff conditions across exists/forall variants) & `K_r\|_S^N` | `isExtremumNon4ColorableMPG_iff_necsuf_i_forall`, `isExtremumNon4ColorableMPG_iff_necsuf_ii'_forall`, `empty_east_slash_implies_not_reachable_NS_and_reachable_ab` |
| `NecSufExist.lean` | Sec 12–12.1: `thm:R0exist`, `ex:BT4bempty` (`K_4 - {ab}`) | `rt0r_and_gt2g_nonempty_of_le_ep`, `k4_deleteEdge_bt4b_empty` |
| `OddCycleCondition.lean` | Sec 12.2: independent cycles, `oc(T_r)`, `ec(T_r)`, Fig. 31 (`9`-edge) witness | `IsIndependentCycle`, `oddCycleNumber`, `evenCycleNumber`, `fig31_oddCycleNumber` |
| `OddCycleR0Thm.lean` | Sec 12.2 & Sec 14: `thm:R0_OneOddCycle` (a)/(c), `oc(T_r)=1` disproofs (`K_5-e`, `EP+v`) | `not_colorable_four_iff_forall_mpgRTiling_oddCycleNumber_pos`, `not_thmR0_oneOddCycle_b`, `not_thmR0_oneOddCycle_b_non4col` |
| `FalseConjecture.lean` | Sec 13: False Conjecture `thm:4bsufnes` disproof (`M₁`, `M₂`), `1:2` & `v₂-v₃` witnesses | `TypeASyndromeConjecture`, `not_typeASyndromeConjecture`, `hasTypeASyndrome_m2PlanarMap`, `m1_ncard_typeA_ne_ncard_typeB`, `m1_not_reachable_green_v2_v3_after_vcs_v2` |
| `FourCyclePre.lean` | Sec 14: combinatorial Jordan side construction for chordless `4`-cycles | `FourCyclePreSide`, `build_four_cycle_pre` |
| `FourCycleSplit.lean` | Sec 14: splitting along a separating `4`-cycle into `4`-semi-MPG sides | `FourCycleSplitMaps`, `build_four_cycle_sides` |
| `FourCycles.lean` | Sec 14: `thm:trivial4cycle` (every `4`-cycle in `EP` induces a single diamond) | `four_cycle_diamond_of_adj_diag`, `trivial_four_cycle_of_ep` |
| `RightBankDecomposition.lean` | Sec 12.2: `NrCL_e^r ∪ SrCL_e^r` partition into `rNS`, `rDJV`, `(3a)`/`(3b)`/`(3c)` cycles | `rightBankEdges_partition`, `rightBankRest_cycle_decomposition` |
| `RightBankSwitching.lean` | Sec 12.2 remarks `(1)` (`re:eToAnothere`) and `(3)` (interior canal rings) | `switch_edge_of_mem_rightBankNS`, `rightBankRest_cycles_enclose_interior_canal_rings`, `interior_ecs_preserves_skeleton` |
| `RightBankDejaVu.lean` | Sec 12.2 remark `(2)` (déjà-vu shortcut switching & two simultaneous `e`-diamonds) | `dejaVu_arc_cochain`, `dejaVu_bridge_and_double_ediamond`, `switch_cross_dejaVu_two_ediamonds` |
