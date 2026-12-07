# On Graphs Without Cycles of Length $0$ Modulo $4$ (`arXiv:2312.09999v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *On graphs without cycles of length $0$ modulo $4$* by Ervin
Győri, Binlong Li, Nika Salia, Casey Tompkins, Kitti Varga, and Manran Zhu (`arXiv:2312.09999v1`).

## Formalization Notes

Formalization of Ervin Győri, Binlong Li, Nika Salia, Casey Tompkins, Kitti Varga, and Manran Zhu,
*On graphs without cycles of length $0$ modulo $4$*, `arXiv:2312.09999v1`
(DOI `10.1016/j.jctb.2025.07.008`, CC BY 4.0).

### Formalization notes

None.

### Routine Formalization Hypotheses

- **Nonempty vertex set in Theorem 1**: For $n = 0$, $\lfloor \frac{19}{12}(0 - 1) \rfloor = -2 < 0$
  while the empty graph contains no cycles. Under the standard graph-theoretic convention of a
  nonempty vertex set (`[Nonempty V]`, i.e. $n \ge 1$), the bound holds unconditionally for all
  finite orders $n \ge 1$.

## Source & Attribution

- **Title**: *On graphs without cycles of length 0 modulo 4*
- **Author(s)**: Ervin Győri, Binlong Li, Nika Salia, Casey Tompkins, Kitti Varga, Manran Zhu
- **Copyright**: Copyright © 2026 Ervin Győri, Binlong Li, Nika Salia, Casey Tompkins, Kitti Varga, Manran Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.09999 (`arXiv:2312.09999v1`); DOI: https://doi.org/10.1016/j.jctb.2025.07.008; *Journal of Combinatorial Theory, Series B*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, claim, subclaim, and extremal construction in `arXiv:2312.09999v1`
(Sections 1–4) is formalized inside `namespace Papers.arxiv_2312_09999` on Mathlib's canonical
`SimpleGraph` carrier under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms and zero `sorry`s.

- **Theorem 1 (`thMain`, `card_edgeFinset_le_of_not_hasCycleDivFour`, `card_edgeFinset_le_nat_of_not_hasCycleDivFour`)**:
  every nonempty finite simple graph $G$ without cycles of length $0 \pmod 4$ satisfies
  $e(G) \le \lfloor \frac{19}{12}(|V(G)| - 1) \rfloor$.
- **Extremal constructions and exact Turán-type formula (`extremal_bound_sharp`, `ex_cycleDivFour_eq`)**:
  for every $n \ge 1$, the connected $n$-vertex cactus-block graph `extremalCycleModFourGraph n`
  ($G_n$, built from copies of $K_2$, $K_3$, $L_8$, and $L_{13}$) avoids cycles of length
  $0 \pmod 4$ and has $\lfloor \frac{19}{12}(n - 1) \rfloor$ edges, establishing
  $\mathrm{ex}(n, \mathcal{C}_{0 \bmod 4}) = \lfloor \frac{19}{12}(n - 1) \rfloor$.

## Section-to-Module Mapping

| Paper section / item (`arXiv:2312.09999v1`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1–2, Lemma 1: $(0 \bmod 4)$-cycles, adjustable paths, $\Theta^e$, $N^o$, $H_3^e$, $H_4^o$, $H_4^e$ | `Prelim.lean` | `HasCycleDivFour`, `IsAdjustablePath`, `hasCycleDivFour_of_thetaEven`, `hasCycleDivFour_of_oddNecklace`, `hasCycleDivFour_of_h3Even`, `hasCycleDivFour_of_h4Odd`, `hasCycleDivFour_of_h4Even` |
| Section 2, Lemma 2, Claims 1–2, & Lemma 10 | `KuratowskiSwitch.lean`, `PlanarRotBridge.lean`, `PlanarFaces.lean` | `exists_monochromatic_cycle_K5`, `exists_monochromatic_or_bicolored_cycle_K33`, `isKuratowskiPlanar_of_not_hasCycleDivFour`, `exists_isPlanarMap_of_not_hasCycleDivFour_of_isVertexConnected_two`, `euler_formula_twoConnected`, `twoCutSwitch`, `hasCycleDivFour_twoCutSwitch_iff` |
| Section 2: Cycle lists, spans, cyclic order, bridges | `CycleArcs.lean` | `IsCycleList`, `cycleArc`, `cycleSpan`, `CyclicOrder4`, `IsCycleBridge`, `IsAdjustableBridge`, `AreCrossedBridges` |
| Section 2, Lemmas 3–8 | `Bridges.lean` | `leBridge_even_span`, `leBridge_adjustable_even_span`, `leBridge_crossed`, `leBridge_adjustable_crossed`, `leBridge_three_disjoint`, `leBridgeCrossed`, `leBridgeAdjustablePath`, `leTwoCycleBridge_disjoint`, `leTwoCycleBridge_one_vertex`, `leTwoCycleBridge_three_paths`, `leThreeCycleBridge`, `leThreeCyclePath` |
| Section 2, Lemma 9 | `BipartiteBound.lean` | `leBipartite`, `leBipartite_nat`, `leBipartite_sharp_cycleGraph_six` |
| Section 3: Small-order base cases $1 \le n \le 7$ | `SmallOrder.lean` | `card_edgeFinset_le_of_card_le_seven`, `card_edgeFinset_le_nat_of_card_le_seven`, `threeTriangleWindmill` |
| Section 3, Claims 1–4, good $2$-cuts & $T_1, T_2$ | `MinCounterexample.lean` | `IsMinCounterexample`, `clTwoConnected`, `clSubsetU`, `two_le_degree`, `not_adj_of_degree_two`, `clOddCycle`, `clTwoComponent`, `IsGoodCut`, `IsT1Construction`, `IsT2Construction`, `IsT2UpToSwitch` |
| Section 3, Claim 5 & Subclaims 5.1–5.6 | `GoodCutCycle.lean`, `GoodCutHelpers.lean`, `GoodCutCaseALeft.lean`, `GoodCutCaseA.lean`, `GoodCutComponents.lean`, `GoodCutCaseBChord.lean`, `GoodCutOneComp.lean`, `GoodCutChords.lean`, `GoodCutOneNeighbor.lean`, `GoodCutCycle6.lean`, `GoodCutChordNeighbor.lean`, `GoodCut.lean` | `clOneComponent`, `clOneChord_even_span`, `clOneChord_unique`, `clTwoNeighbor`, `clOneNeighbor`, `clCycle6`, `clOneChordOneNeighbor`, `clGoodCut` |
| Section 3, Claim 6 & Subclaims 6.1–6.3 | `NoGoodCutPaths.lean`, `NoGoodCut.lean` | `clEquiv`, `clNoComponent`, `clTwoEdge`, `clNoGoodCut` |
| Section 3, Claims 7–9, Subclaims 9.1–9.2, & Euler contradiction | `FaceBounds.lean`, `FiveFaceBound.lean` | `not_adj_neighbors_of_degree_two`, `faceWalk_no_chord`, `clFaceJoint`, `clOneTriangle`, `card_threeFaces_le_one`, `fiveFaces_intersect_vertex_or_p3`, `clCommonP3`, `clCommonVertex`, `card_fiveFaces_le_five`, `not_isMinCounterexample` |
| Section 4: Extremal blocks $L_8, L_{13}$ & cactus-block graphs $G_n$ | `ExtremalBlocks.lean`, `ExtremalGraphDef.lean`, `ExtremalCycleModFour.lean` | `l8Graph`, `l13Graph`, `extremalCycleModFourGraph`, `card_edgeFinset_extremalCycleModFourGraph`, `not_dvd_four_length_isCycle_extremalCycleModFourGraph` |
| Section 1 & Section 4: Theorem 1 & exact extremal formula | `Main.lean` | `thMain`, `card_edgeFinset_le_of_not_hasCycleDivFour`, `card_edgeFinset_le_nat_of_not_hasCycleDivFour`, `extremal_bound_sharp`, `ex_cycleDivFour_eq` |
