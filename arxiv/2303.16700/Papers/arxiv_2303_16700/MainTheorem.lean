module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v1), https://arxiv.org/abs/2303.16700v1.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.NonHamiltonianCases
public import Papers.arxiv_2303_16700.SmallCardFive
public import Papers.arxiv_2303_16700.SmallEight
public import Papers.arxiv_2303_16700.SmallSixSeven

/-!
# Complete Characterization of Hamiltonian Segment Disjointness Graphs in the Plane

Complete characterization of Hamiltonicity for edge disjointness graphs $D(P)$
(`segmentDisjointnessGraph P`) of finite planar point sets $P \subset \mathbb{R}^2$ in general
position, together with the exact enumeration of the $8$ non-Hamiltonian planar order types,
adapted from J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs of
segments in $\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v1`).

Synthesizing the Chvátal–Erdős / thrackle-and-connectivity regime $|P| \geq 9$
(`Thrackles`, `GridInequality`, `ConnectivityAndLargeN`), the orientation-sign certificate trees
for $|P| \in \{6, 7, 8\}$ with $P \not\sim C_6$ (`SignTreeEval`, `SignTreeSoundness`,
`SmallSixSeven`, `SmallEightOuterA1`, `SmallEightPartA`, `SmallEight`), the non-Hamiltonian
obstructions for $|P| \leq 5$ and convex $|P| = 6$ (`CycleSubgraphObstructions`,
`NonHamiltonianCases`), and the order-type quotient classifications for $|P| \leq 5$
(`OrderTypeQuotients`, `SmallCardFour`, `SmallCardFive`), this module establishes:

- Universal existence of a spanning cycle in $D(P)$ for every general-position planar point set $P$
  with $|P| \in \{6, 7, 8\}$ and $P \not\sim C_6$.
- Necessary and sufficient conditions for $D(P)$ to admit a spanning cycle (and to be Hamiltonian):
  $|P| \geq 6$ and $P \not\sim C_6$ (equivalently, $|P| \geq 6$ and $P$ is not a $6$-point set in
  convex position).
- Exact finiteness, classification, and cardinality $8$ of the non-Hamiltonian planar order types
  (both unoriented and oriented), witnessed by an explicit bijection from `Fin 8`.
- Concrete non-convex $6$-point general-position witness `interiorHexagon` demonstrating that $D(P)$
  admits a spanning cycle as soon as $|P| = 6$ leaves convex position.

## Main declarations

- **Intermediate regime $|P| \in \{6, 7, 8\}$ outside $C_6$**:
  - `hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight`,
    `hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight_not_oriented`,
    `isHamiltonian_segmentDisjointnessGraph_of_six_seven_eight`.
- **Complete characterization of Hamiltonian segment disjointness graphs**:
  - `hasSpanningCycle_segmentDisjointnessGraph_iff_not_convex_six`,
    `hasSpanningCycle_segmentDisjointnessGraph_iff`,
    `hasSpanningCycle_segmentDisjointnessGraph_iff_not_sameOrientedOrderType`,
    `isHamiltonian_segmentDisjointnessGraph_iff`.
- **Exact enumeration of the $8$ non-Hamiltonian planar order types**:
  - `convexHexagonPointSet`, `convexHexagonOrderType`, `convexHexagonOrientedOrderType`.
  - `PlanarOrderType.hasSpanningCycle_iff`, `PlanarOrientedOrderType.hasSpanningCycle_iff`.
  - `nonHamiltonianRepresentative`, `nonHamiltonianOrderTypeEquiv`,
    `nonHamiltonianOrientedOrderTypeEquiv`.
  - `instFiniteNonHamiltonianPlanarOrderType`,
    `instFiniteNonHamiltonianPlanarOrientedOrderType`,
    `natCard_nonHamiltonianPlanarOrderTypes`,
    `natCard_nonHamiltonianPlanarOrientedOrderTypes`.
  - `not_hasSpanningCycle_iff_existsUnique_nonHamiltonianRepresentative`,
    `not_hasSpanningCycle_iff_existsUnique_oriented_nonHamiltonianRepresentative`.
- **Concrete positive $6$-point witness**:
  - `interiorHexagon`, `isInGeneralPosition_interiorHexagon`, `card_interiorHexagon`,
    `not_isInConvexPosition_interiorHexagon`, `not_sameOrderType_interiorHexagon_convexHexagon`,
    `hasSpanningCycle_segmentDisjointnessGraph_interiorHexagon`.

## Source correspondence

- Section 2.3 (`Hamiltonicity.tex`, lines 434–450):
  `hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight`,
  `hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight_not_oriented`,
  `isHamiltonian_segmentDisjointnessGraph_of_six_seven_eight`.
- Section 1 & Section 2.3 (`Hamiltonicity.tex`, lines 275–278 & line 452):
  `hasSpanningCycle_segmentDisjointnessGraph_iff`,
  `hasSpanningCycle_segmentDisjointnessGraph_iff_not_sameOrientedOrderType`,
  `hasSpanningCycle_segmentDisjointnessGraph_iff_not_convex_six`,
  `isHamiltonian_segmentDisjointnessGraph_iff`.
- Section 1 (`Hamiltonicity.tex`, lines 298–301):
  `PlanarOrderType.hasSpanningCycle_iff`, `PlanarOrientedOrderType.hasSpanningCycle_iff`,
  `nonHamiltonianRepresentative`, `nonHamiltonianOrderTypeEquiv`,
  `nonHamiltonianOrientedOrderTypeEquiv`, `natCard_nonHamiltonianPlanarOrderTypes`,
  `natCard_nonHamiltonianPlanarOrientedOrderTypes`,
  `not_hasSpanningCycle_iff_existsUnique_nonHamiltonianRepresentative`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_16700

/-! ### 1. Intermediate Regime $|P| \in \{6, 7, 8\}$ Outside $C_6$ -/

section SixSevenEight

/-- For every planar point set `P` in general position with `P.card ∈ ({6, 7, 8} : Set ℕ)` and
`¬ SameOrderType P convexHexagon`, the edge disjointness graph `segmentDisjointnessGraph P`
contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card ∈ ({6, 7, 8} : Set ℕ)) (hnotC6 : ¬ SameOrderType P convexHexagon) :
    HasSpanningCycle (segmentDisjointnessGraph P) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcard
  rcases hcard with h6 | h7 | h8
  · exact hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six hP h6 hnotC6
  · exact hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_seven hP h7
  · exact hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_eight hP h8

/-- For every planar point set `P` in general position with `P.card ∈ ({6, 7, 8} : Set ℕ)` and
`¬ SameOrientedOrderType P convexHexagon`, the edge disjointness graph `segmentDisjointnessGraph P`
contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight_not_oriented
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card ∈ ({6, 7, 8} : Set ℕ)) (hnotC6 : ¬ SameOrientedOrderType P convexHexagon) :
    HasSpanningCycle (segmentDisjointnessGraph P) :=
  hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight hP hcard
    (fun h ↦ hnotC6 (sameOrderType_convexHexagon_iff_sameOrientedOrderType.mp h))

/-- For every planar point set `P` in general position with `P.card ∈ ({6, 7, 8} : Set ℕ)` and
`¬ SameOrderType P convexHexagon`, the edge disjointness graph `segmentDisjointnessGraph P` is
Hamiltonian. -/
theorem isHamiltonian_segmentDisjointnessGraph_of_six_seven_eight
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card ∈ ({6, 7, 8} : Set ℕ)) (hnotC6 : ¬ SameOrderType P convexHexagon) :
    (segmentDisjointnessGraph P).IsHamiltonian :=
  (hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight hP hcard hnotC6).isHamiltonian

end SixSevenEight

/-! ### 2. Complete Characterization of Hamiltonian Segment Disjointness Graphs -/

section MainCharacterization

/-- For any finite planar point set `P` in general position, `segmentDisjointnessGraph P` contains a
spanning cycle if and only if `6 ≤ P.card` and `P` is not a `6`-point set in convex position. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_iff_not_convex_six
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) :
    HasSpanningCycle (segmentDisjointnessGraph P) ↔
      6 ≤ P.card ∧ ¬ (P.card = 6 ∧ IsInConvexPosition P) := by
  constructor
  · intro hCyc
    refine ⟨?_, fun ⟨h6, hconv⟩ ↦
      not_hasSpanningCycle_segmentDisjointnessGraph_of_le_five_or_convex_six
        hP (Or.inr ⟨h6, hconv⟩) hCyc⟩
    by_contra hlt
    exact not_hasSpanningCycle_segmentDisjointnessGraph_of_le_five_or_convex_six
      hP (Or.inl (by omega)) hCyc
  · rintro ⟨hge6, hnot6⟩
    by_cases hge9 : 9 ≤ P.card
    · exact hasSpanningCycle_segmentDisjointnessGraph_of_nine_le hP hge9
    · have hmem : P.card ∈ ({6, 7, 8} : Set ℕ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      refine hasSpanningCycle_segmentDisjointnessGraph_of_six_seven_eight hP hmem ?_
      rwa [sameOrderType_convexHexagon_iff hP]

/-- For any planar point set `P` in general position with `2 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` contains a spanning cycle if and only if `6 ≤ P.card` and
`¬ SameOrderType P convexHexagon`. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card) :
    HasSpanningCycle (segmentDisjointnessGraph P) ↔
      6 ≤ P.card ∧ ¬ SameOrderType P convexHexagon := by
  by_cases hge6 : 6 ≤ P.card
  · rw [hasSpanningCycle_segmentDisjointnessGraph_iff_not_convex_six hP,
      sameOrderType_convexHexagon_iff hP]
  · refine ⟨fun hCyc ↦ False.elim ?_, fun ⟨h6, _⟩ ↦ False.elim (hge6 h6)⟩
    rcases (show P.card = 2 ∨ 3 ≤ P.card by omega) with h2 | h3
    · exact not_hasSpanningCycle_of_card_lt_three
        (by rw [card_segmentOf, h2]; decide) hCyc
    · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five hP
        (by omega) hCyc

/-- For any planar point set `P` in general position with `2 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` contains a spanning cycle if and only if `6 ≤ P.card` and
`¬ SameOrientedOrderType P convexHexagon`. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_iff_not_sameOrientedOrderType
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card) :
    HasSpanningCycle (segmentDisjointnessGraph P) ↔
      6 ≤ P.card ∧ ¬ SameOrientedOrderType P convexHexagon := by
  rw [hasSpanningCycle_segmentDisjointnessGraph_iff hP hcard,
    sameOrderType_convexHexagon_iff_sameOrientedOrderType]

/-- For any planar point set `P` in general position with `3 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` is Hamiltonian if and only if `6 ≤ P.card` and
`¬ SameOrderType P convexHexagon`. -/
theorem isHamiltonian_segmentDisjointnessGraph_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : 3 ≤ P.card) :
    (segmentDisjointnessGraph P).IsHamiltonian ↔
      6 ≤ P.card ∧ ¬ SameOrderType P convexHexagon := by
  have hseg : 3 ≤ Fintype.card (SegmentOf P) := by
    rw [card_segmentOf]
    have h3 : (3 : ℕ).choose 2 ≤ P.card.choose 2 := Nat.choose_le_choose 2 hcard
    have hc3 : (3 : ℕ).choose 2 = 3 := by decide
    omega
  rw [← hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega),
    hasSpanningCycle_segmentDisjointnessGraph_iff hP (by omega)]

end MainCharacterization

/-! ### 3. Exact Enumeration of the Eight Non-Hamiltonian Planar Order Types -/

section EightNonHamiltonianOrderTypes

/-- Canonical bundled `GeneralPositionPointSet` representing the convex hexagon `convexHexagon`
($C_6$). -/
noncomputable def convexHexagonPointSet : GeneralPositionPointSet :=
  ⟨convexHexagon, isInGeneralPosition_convexHexagon, by rw [card_convexHexagon]; decide⟩

/-- Definitional unfolding of `convexHexagonPointSet`. -/
theorem convexHexagonPointSet_def :
    convexHexagonPointSet =
      ⟨convexHexagon, isInGeneralPosition_convexHexagon, by rw [card_convexHexagon]; decide⟩ := rfl

@[simp, grind =]
theorem convexHexagonPointSet_val : convexHexagonPointSet.1 = convexHexagon := rfl

/-- Unoriented planar order type $C_6$ of six points in convex position in `ℝ²`. -/
noncomputable def convexHexagonOrderType : PlanarOrderType :=
  Quotient.mk orderTypeSetoid convexHexagonPointSet

/-- Definitional unfolding of `convexHexagonOrderType`. -/
theorem convexHexagonOrderType_def :
    convexHexagonOrderType = Quotient.mk orderTypeSetoid convexHexagonPointSet := rfl

@[simp, grind =]
theorem card_convexHexagonOrderType : convexHexagonOrderType.card = 6 := by
  rw [convexHexagonOrderType_def, PlanarOrderType.card_mk, convexHexagonPointSet_val,
    card_convexHexagon]

/-- Oriented planar order type of six points in convex position in `ℝ²`. -/
noncomputable def convexHexagonOrientedOrderType : PlanarOrientedOrderType :=
  Quotient.mk orientedOrderTypeSetoid convexHexagonPointSet

/-- Definitional unfolding of `convexHexagonOrientedOrderType`. -/
theorem convexHexagonOrientedOrderType_def :
    convexHexagonOrientedOrderType =
      Quotient.mk orientedOrderTypeSetoid convexHexagonPointSet := rfl

@[simp, grind =]
theorem card_convexHexagonOrientedOrderType : convexHexagonOrientedOrderType.card = 6 := by
  rw [convexHexagonOrientedOrderType_def, PlanarOrientedOrderType.card_mk,
    convexHexagonPointSet_val, card_convexHexagon]

@[simp, grind =]
theorem toOrderType_convexHexagonOrientedOrderType :
    convexHexagonOrientedOrderType.toOrderType = convexHexagonOrderType := rfl

/-- An unoriented planar order type `ot` admits a spanning cycle in its edge disjointness graph if
and only if `6 ≤ ot.card` and `ot ≠ convexHexagonOrderType`. -/
theorem PlanarOrderType.hasSpanningCycle_iff (ot : PlanarOrderType) :
    ot.HasSpanningCycle ↔ 6 ≤ ot.card ∧ ot ≠ convexHexagonOrderType := by
  induction ot using Quotient.ind with
  | _ P =>
    have hnot :
        (Quotient.mk orderTypeSetoid P ≠ convexHexagonOrderType) ↔
          ¬ SameOrderType P.1 convexHexagon :=
      not_congr ((by rw [convexHexagonOrderType_def]; exact Quotient.eq :
        Quotient.mk orderTypeSetoid P = convexHexagonOrderType ↔ SameOrderType P.1 convexHexagon))
    exact (hasSpanningCycle_segmentDisjointnessGraph_iff P.2.1 P.2.2).trans
      (and_congr_right fun _ ↦ hnot.symm)

/-- An oriented planar order type `ot` admits a spanning cycle in its edge disjointness graph if and
only if `6 ≤ ot.card` and `ot ≠ convexHexagonOrientedOrderType`. -/
theorem PlanarOrientedOrderType.hasSpanningCycle_iff (ot : PlanarOrientedOrderType) :
    ot.HasSpanningCycle ↔ 6 ≤ ot.card ∧ ot ≠ convexHexagonOrientedOrderType := by
  induction ot using Quotient.ind with
  | _ P =>
    have hnot :
        (Quotient.mk orientedOrderTypeSetoid P ≠ convexHexagonOrientedOrderType) ↔
          ¬ SameOrientedOrderType P.1 convexHexagon :=
      not_congr ((by rw [convexHexagonOrientedOrderType_def]; exact Quotient.eq :
        Quotient.mk orientedOrderTypeSetoid P = convexHexagonOrientedOrderType ↔
          SameOrientedOrderType P.1 convexHexagon))
    exact
      (hasSpanningCycle_segmentDisjointnessGraph_iff_not_sameOrientedOrderType P.2.1 P.2.2).trans
        (and_congr_right fun _ ↦ hnot.symm)

/-- Explicit `8`-element catalog of general-position planar point sets representing the `8`
non-Hamiltonian planar order types: `1` of size `2`, `1` of size `3`, `2` of size `4`, `3` of size
`5`, and `convexHexagon` ($C_6$) of size `6`. -/
noncomputable def nonHamiltonianRepresentative : Fin 8 → GeneralPositionPointSet
  | 0 => ⟨unitPairPointSet, isInGeneralPosition_unitPairPointSet,
      by rw [card_unitPairPointSet]⟩
  | 1 => ⟨trianglePointSet, isInGeneralPosition_trianglePointSet,
      by rw [card_trianglePointSet]; decide⟩
  | 2 => ⟨convexQuadSet, isInGeneralPosition_convexQuadSet,
      by rw [card_convexQuadSet]; decide⟩
  | 3 => ⟨interiorQuadSet, isInGeneralPosition_interiorQuadSet,
      by rw [card_interiorQuadSet]; decide⟩
  | 4 => ⟨convexPentagon, isInGeneralPosition_convexPentagon,
      by rw [card_convexPentagon]; decide⟩
  | 5 => ⟨quadInteriorFive, isInGeneralPosition_quadInteriorFive,
      by rw [card_quadInteriorFive]; decide⟩
  | 6 => ⟨triInteriorFive, isInGeneralPosition_triInteriorFive,
      by rw [card_triInteriorFive]; decide⟩
  | 7 => convexHexagonPointSet

@[simp]
theorem card_nonHamiltonianRepresentative :
    ∀ i : Fin 8, (nonHamiltonianRepresentative i).1.card =
      ![2, 3, 4, 4, 5, 5, 5, 6] i
  | 0 => card_unitPairPointSet
  | 1 => card_trianglePointSet
  | 2 => card_convexQuadSet
  | 3 => card_interiorQuadSet
  | 4 => card_convexPentagon
  | 5 => card_quadInteriorFive
  | 6 => card_triInteriorFive
  | 7 => card_convexHexagon

/-- None of the `8` point sets `nonHamiltonianRepresentative i` has a spanning cycle in its edge
disjointness graph. -/
theorem not_hasSpanningCycle_nonHamiltonianRepresentative (i : Fin 8) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph (nonHamiltonianRepresentative i).1) := by
  fin_cases i
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
      (nonHamiltonianRepresentative 0).2.1 (by simp)
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
      (nonHamiltonianRepresentative 1).2.1 (by simp)
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
      (nonHamiltonianRepresentative 2).2.1 (by simp)
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
      (nonHamiltonianRepresentative 3).2.1 (by simp)
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
      (nonHamiltonianRepresentative 4).2.1 (by simp)
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
      (nonHamiltonianRepresentative 5).2.1 (by simp)
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
      (nonHamiltonianRepresentative 6).2.1 (by simp)
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_convexHexagon

/-- The `8` point sets `nonHamiltonianRepresentative i` represent pairwise distinct unoriented
planar order types. -/
theorem pairwise_not_sameOrderType_nonHamiltonianRepresentative :
    Pairwise fun i j : Fin 8 ↦
      ¬ SameOrderType (nonHamiltonianRepresentative i).1 (nonHamiltonianRepresentative j).1 := by
  have hdiff : ∀ {i j : Fin 8}, ![2, 3, 4, 4, 5, 5, 5, 6] i ≠ ![2, 3, 4, 4, 5, 5, 5, 6] j →
      ¬ SameOrderType (nonHamiltonianRepresentative i).1 (nonHamiltonianRepresentative j).1 := by
    intro i j hne_c hrel
    have hc := hrel.card_eq
    rw [card_nonHamiltonianRepresentative, card_nonHamiltonianRepresentative] at hc
    exact hne_c hc
  intro i j hne
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (hne rfl)
    | exact hdiff (by decide)
    | exact not_sameOrderType_convexQuadSet_interiorQuadSet
    | exact fun h ↦ not_sameOrderType_convexQuadSet_interiorQuadSet h.symm
    | exact not_sameOrderType_convexPentagon_quadInteriorFive
    | exact fun h ↦ not_sameOrderType_convexPentagon_quadInteriorFive h.symm
    | exact not_sameOrderType_convexPentagon_triInteriorFive
    | exact fun h ↦ not_sameOrderType_convexPentagon_triInteriorFive h.symm
    | exact not_sameOrderType_quadInteriorFive_triInteriorFive
    | exact fun h ↦ not_sameOrderType_quadInteriorFive_triInteriorFive h.symm

/-- The `8` point sets `nonHamiltonianRepresentative i` represent pairwise distinct oriented planar
order types. -/
theorem pairwise_not_sameOrientedOrderType_nonHamiltonianRepresentative :
    Pairwise fun i j : Fin 8 ↦
      ¬ SameOrientedOrderType (nonHamiltonianRepresentative i).1
        (nonHamiltonianRepresentative j).1 :=
  fun _ _ hne hrel ↦
    pairwise_not_sameOrderType_nonHamiltonianRepresentative hne hrel.sameOrderType

private lemma sameOrientedOrderType_of_card_eq_two {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.card = 2) (hQ : Q.card = 2) :
    SameOrientedOrderType P Q := by
  let γ : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simp [hP, hQ])
  refine ⟨γ, fun a b c ↦ ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _),
      tripleOrientation_eq_zero_iff.mpr (orientDet_self_left _ _)]
  · by_cases hbc : b = c
    · subst hbc
      rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _),
        tripleOrientation_eq_zero_iff.mpr (orientDet_self_right _ _)]
    · by_cases hac : a = c
      · subst hac
        rw [tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _),
          tripleOrientation_eq_zero_iff.mpr (orientDet_self_mid _ _)]
      · exfalso
        classical
        have hle : ({a, b, c} : Finset ↥P).card ≤ Fintype.card ↥P := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]),
          Finset.card_singleton, Fintype.card_coe, hP] at hle
        omega

private lemma exists_sameOrientedOrderType_nonHamiltonianRepresentative
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card)
    (hnot : ¬ HasSpanningCycle (segmentDisjointnessGraph P)) :
    ∃ i : Fin 8, SameOrientedOrderType P (nonHamiltonianRepresentative i).1 := by
  rw [hasSpanningCycle_segmentDisjointnessGraph_iff_not_sameOrientedOrderType hP hcard] at hnot
  by_cases hge6 : 6 ≤ P.card
  · have hC6 : SameOrientedOrderType P convexHexagon :=
      Classical.not_not.mp fun hn ↦ hnot ⟨hge6, hn⟩
    exact ⟨7, hC6⟩
  · interval_cases hn : P.card
    · exact ⟨0, sameOrientedOrderType_of_card_eq_two hn card_unitPairPointSet⟩
    · exact ⟨1, sameOrientedOrderType_of_card_eq_three hP
        isInGeneralPosition_trianglePointSet hn card_trianglePointSet⟩
    · rcases sameOrientedOrderType_card_eq_four hP hn with h0 | h1
      · exact ⟨2, h0⟩
      · exact ⟨3, h1⟩
    · rcases sameOrientedOrderType_card_eq_five hP hn with h0 | h1 | h2
      · exact ⟨4, h0⟩
      · exact ⟨5, h1⟩
      · exact ⟨6, h2⟩

/-- Explicit equivalence between `Fin 8` and the subtype of unoriented planar order types whose edge
disjointness graph has no spanning cycle. -/
noncomputable def nonHamiltonianOrderTypeEquiv :
    Fin 8 ≃ {ot : PlanarOrderType // ¬ ot.HasSpanningCycle} :=
  Equiv.ofBijective
    (fun i ↦ ⟨Quotient.mk orderTypeSetoid (nonHamiltonianRepresentative i),
      not_hasSpanningCycle_nonHamiltonianRepresentative i⟩)
    ⟨fun i j hij ↦ by_contra fun hne ↦
        pairwise_not_sameOrderType_nonHamiltonianRepresentative hne
          (Quotient.exact (congrArg Subtype.val hij)),
      fun ⟨ot, hot⟩ ↦ by
        induction ot using Quotient.ind with
        | _ P =>
          obtain ⟨i, hi⟩ :=
            exists_sameOrientedOrderType_nonHamiltonianRepresentative P.2.1 P.2.2 hot
          exact ⟨i, Subtype.ext (Quotient.sound hi.sameOrderType).symm⟩⟩

@[simp]
theorem nonHamiltonianOrderTypeEquiv_val (i : Fin 8) :
    (nonHamiltonianOrderTypeEquiv i).1 =
      Quotient.mk orderTypeSetoid (nonHamiltonianRepresentative i) :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ i)

/-- Explicit equivalence between `Fin 8` and the subtype of oriented planar order types whose edge
disjointness graph has no spanning cycle. -/
noncomputable def nonHamiltonianOrientedOrderTypeEquiv :
    Fin 8 ≃ {ot : PlanarOrientedOrderType // ¬ ot.HasSpanningCycle} :=
  Equiv.ofBijective
    (fun i ↦ ⟨Quotient.mk orientedOrderTypeSetoid (nonHamiltonianRepresentative i),
      not_hasSpanningCycle_nonHamiltonianRepresentative i⟩)
    ⟨fun i j hij ↦ by_contra fun hne ↦
        pairwise_not_sameOrientedOrderType_nonHamiltonianRepresentative hne
          (Quotient.exact (congrArg Subtype.val hij)),
      fun ⟨ot, hot⟩ ↦ by
        induction ot using Quotient.ind with
        | _ P =>
          obtain ⟨i, hi⟩ :=
            exists_sameOrientedOrderType_nonHamiltonianRepresentative P.2.1 P.2.2 hot
          exact ⟨i, Subtype.ext (Quotient.sound hi).symm⟩⟩

@[simp]
theorem nonHamiltonianOrientedOrderTypeEquiv_val (i : Fin 8) :
    (nonHamiltonianOrientedOrderTypeEquiv i).1 =
      Quotient.mk orientedOrderTypeSetoid (nonHamiltonianRepresentative i) :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ i)

/-- There are finitely many unoriented planar order types whose edge disjointness graph admits no
spanning cycle. -/
instance instFiniteNonHamiltonianPlanarOrderType :
    Finite {ot : PlanarOrderType // ¬ ot.HasSpanningCycle} :=
  Finite.of_equiv (Fin 8) nonHamiltonianOrderTypeEquiv

/-- There are finitely many oriented planar order types whose edge disjointness graph admits no
spanning cycle. -/
instance instFiniteNonHamiltonianPlanarOrientedOrderType :
    Finite {ot : PlanarOrientedOrderType // ¬ ot.HasSpanningCycle} :=
  Finite.of_equiv (Fin 8) nonHamiltonianOrientedOrderTypeEquiv

/-- There are `8` unoriented planar order types on `n ≥ 2` general-position points whose edge
disjointness graph admits no spanning cycle (`1 + 1 + 2 + 3 + 1 = 8`). -/
theorem natCard_nonHamiltonianPlanarOrderTypes :
    Nat.card {ot : PlanarOrderType // ¬ ot.HasSpanningCycle} = 8 := by
  simpa only [Nat.card_fin] using (Nat.card_congr nonHamiltonianOrderTypeEquiv).symm

/-- There are `8` oriented planar order types on `n ≥ 2` general-position points whose edge
disjointness graph admits no spanning cycle (`1 + 1 + 2 + 3 + 1 = 8`). -/
theorem natCard_nonHamiltonianPlanarOrientedOrderTypes :
    Nat.card {ot : PlanarOrientedOrderType // ¬ ot.HasSpanningCycle} = 8 := by
  simpa only [Nat.card_fin] using (Nat.card_congr nonHamiltonianOrientedOrderTypeEquiv).symm

/-- For any planar point set `P` in general position with `2 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` has no spanning cycle if and only if `P` has the same unoriented order
type as a unique member of `nonHamiltonianRepresentative`. -/
theorem not_hasSpanningCycle_iff_existsUnique_nonHamiltonianRepresentative
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) ↔
      ∃! i : Fin 8, SameOrderType P (nonHamiltonianRepresentative i).1 := by
  constructor
  · intro hnot
    obtain ⟨i, hi⟩ := exists_sameOrientedOrderType_nonHamiltonianRepresentative hP hcard hnot
    refine ⟨i, hi.sameOrderType, fun j hj ↦ by_contra fun hji ↦ ?_⟩
    exact pairwise_not_sameOrderType_nonHamiltonianRepresentative hji
      (hj.symm.trans hi.sameOrderType)
  · rintro ⟨i, hi, _⟩
    rw [hi.hasSpanningCycle_iff hP (nonHamiltonianRepresentative i).2.1]
    exact not_hasSpanningCycle_nonHamiltonianRepresentative i

/-- For any planar point set `P` in general position with `2 ≤ P.card`, the edge disjointness graph
`segmentDisjointnessGraph P` has no spanning cycle if and only if `P` has the same oriented order
type as a unique member of `nonHamiltonianRepresentative`. -/
theorem not_hasSpanningCycle_iff_existsUnique_oriented_nonHamiltonianRepresentative
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : 2 ≤ P.card) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) ↔
      ∃! i : Fin 8, SameOrientedOrderType P (nonHamiltonianRepresentative i).1 := by
  constructor
  · intro hnot
    obtain ⟨i, hi⟩ := exists_sameOrientedOrderType_nonHamiltonianRepresentative hP hcard hnot
    refine ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ ?_⟩
    exact pairwise_not_sameOrientedOrderType_nonHamiltonianRepresentative hji (hj.symm.trans hi)
  · rintro ⟨i, hi, _⟩
    rw [hi.hasSpanningCycle_iff hP (nonHamiltonianRepresentative i).2.1]
    exact not_hasSpanningCycle_nonHamiltonianRepresentative i

end EightNonHamiltonianOrderTypes

/-! ### 4. Concrete Positive Six-Point Witness (`interiorHexagon`) -/

section PositiveWitness

/-- Integer coordinates `(0, 0), (6, 0), (6, 6), (0, 6), (2, 1), (1, 3)` of a non-convex `6`-point
set in general position (`4` square corners plus `2` interior points). -/
def interiorHexagonInt : Fin 6 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (6, 0)
  | 2 => (6, 6)
  | 3 => (0, 6)
  | 4 => (2, 1)
  | 5 => (1, 3)

/-- Explicit planar vertices `(0, 0), (6, 0), (6, 6), (0, 6), (2, 1), (1, 3)` of `interiorHexagon`.
-/
def interiorHexagonPt (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  mkPlanePoint ((interiorHexagonInt i).1 : ℝ) ((interiorHexagonInt i).2 : ℝ)

private lemma interiorHexagonInt_injective : Function.Injective interiorHexagonInt := by
  intro i j heq
  revert i j heq
  decide

private lemma interiorHexagonPt_injective : Function.Injective interiorHexagonPt := by
  intro i j hij
  have h0 : (interiorHexagonInt i).1 = (interiorHexagonInt j).1 :=
    Int.cast_injective (α := ℝ) (congrArg (· 0) hij)
  have h1 : (interiorHexagonInt i).2 = (interiorHexagonInt j).2 :=
    Int.cast_injective (α := ℝ) (congrArg (· 1) hij)
  exact interiorHexagonInt_injective (Prod.ext h0 h1)

/-- Concrete `6`-element planar point set in general position that is not in convex position,
witnessing a `6`-point configuration whose edge disjointness graph contains a spanning cycle. -/
noncomputable def interiorHexagon : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
  Finset.univ.image interiorHexagonPt

/-- Definitional unfolding of `interiorHexagon`. -/
theorem interiorHexagon_def :
    interiorHexagon =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
       Finset.univ.image interiorHexagonPt) := rfl

@[simp, grind =]
theorem mem_interiorHexagon_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interiorHexagon ↔ ∃ i : Fin 6, interiorHexagonPt i = x := by
  classical
  change x ∈ @Finset.image _ _ (Classical.decEq _) interiorHexagonPt Finset.univ ↔ _
  simp

@[simp]
theorem card_interiorHexagon : interiorHexagon.card = 6 :=
  (@Finset.card_image_of_injective (Fin 6) (EuclideanSpace ℝ (Fin 2)) interiorHexagonPt
    (Classical.decEq _) Finset.univ interiorHexagonPt_injective).trans (Finset.card_fin 6)

private def intHexDet (i j k : Fin 6) : ℤ :=
  let a := interiorHexagonInt i
  let b := interiorHexagonInt j
  let c := interiorHexagonInt k
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma intHexDet_ne_zero (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
    intHexDet i j k ≠ 0 := by
  revert i j k hij hjk
  decide

private lemma orientDet_interiorHexagonPt (i j k : Fin 6) :
    orientDet (interiorHexagonPt i) (interiorHexagonPt j) (interiorHexagonPt k) =
      (intHexDet i j k : ℝ) := by
  simp only [interiorHexagonPt, intHexDet, orientDet_eq,
    mkPlanePoint_apply_zero, mkPlanePoint_apply_one]
  push_cast
  ring

/-- The `6`-point configuration `interiorHexagon` is in general position. -/
theorem isInGeneralPosition_interiorHexagon : IsInGeneralPosition interiorHexagon := by
  rw [isInGeneralPosition_iff_orientDet_ne_zero]
  intro a b c ha hb hc hab hbc hac
  rcases mem_interiorHexagon_iff.mp ha with ⟨i, rfl⟩
  rcases mem_interiorHexagon_iff.mp hb with ⟨j, rfl⟩
  rcases mem_interiorHexagon_iff.mp hc with ⟨k, rfl⟩
  have hlt : ∀ {u v w : Fin 6}, u < v → v < w →
      orientDet (interiorHexagonPt u) (interiorHexagonPt v) (interiorHexagonPt w) ≠ 0 :=
    fun {u v w} huv hvw ↦ by
      rw [orientDet_interiorHexagonPt]
      exact_mod_cast intHexDet_ne_zero u v w huv hvw
  have hij : i ≠ j := fun h ↦ hab (congrArg interiorHexagonPt h)
  have hjk : j ≠ k := fun h ↦ hbc (congrArg interiorHexagonPt h)
  have hik : i ≠ k := fun h ↦ hac (congrArg interiorHexagonPt h)
  rcases lt_or_gt_of_ne hij with hij' | hij' <;>
    rcases lt_or_gt_of_ne hjk with hjk' | hjk' <;>
    rcases lt_or_gt_of_ne hik with hik' | hik'
  · exact hlt hij' hjk'
  · omega
  · rw [orientDet_swap_right]; exact neg_ne_zero.mpr (hlt hik' hjk')
  · rw [orientDet_cycle (interiorHexagonPt k)]; exact hlt hik' hij'
  · rw [orientDet_swap_left]; exact neg_ne_zero.mpr (hlt hij' hik')
  · rw [← orientDet_cycle]; exact hlt hjk' hik'
  · omega
  · rw [orientDet_swap_left, orientDet_cycle (interiorHexagonPt k)]
    exact neg_ne_zero.mpr (hlt hjk' hij')

/-- The `6`-point set `interiorHexagon` is not in convex position because `(2, 1)` lies in the
convex hull of `(0, 0)`, `(6, 0)`, and `(0, 6)`. -/
theorem not_isInConvexPosition_interiorHexagon : ¬ IsInConvexPosition interiorHexagon := by
  intro hconv
  have hnot := convexIndependent_set_iff_notMem_convexHull_sdiff.mp hconv
    (interiorHexagonPt 4) (mem_interiorHexagon_iff.mpr ⟨4, rfl⟩)
  refine hnot ?_
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    (interiorHexagon : Set (EuclideanSpace ℝ (Fin 2))) \ {interiorHexagonPt 4}
  have hmemS : ∀ i : Fin 6, i ≠ 4 → interiorHexagonPt i ∈ convexHull ℝ S := fun i hi ↦
    subset_convexHull ℝ S ⟨mem_interiorHexagon_iff.mpr ⟨i, rfl⟩,
      fun h ↦ hi (interiorHexagonPt_injective (Set.mem_singleton_iff.mp h))⟩
  have hmid : mkPlanePoint (12 / 5) 0 ∈ convexHull ℝ S := by
    have hcomb := (convex_convexHull ℝ S) (hmemS 0 (by decide)) (hmemS 1 (by decide))
      (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)
    suffices heq : (3 / 5 : ℝ) • interiorHexagonPt 0 + (2 / 5 : ℝ) • interiorHexagonPt 1 =
        mkPlanePoint (12 / 5) 0 by rwa [heq] at hcomb
    refine planePoint_ext ?_ ?_ <;>
      (simp only [interiorHexagonPt, interiorHexagonInt, PiLp.add_apply, PiLp.smul_apply,
         smul_eq_mul, mkPlanePoint_apply_zero, mkPlanePoint_apply_one];
       norm_num)
  have hcomb := (convex_convexHull ℝ S) hmid (hmemS 3 (by decide))
    (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num)
  suffices heq : (5 / 6 : ℝ) • mkPlanePoint (12 / 5) 0 + (1 / 6 : ℝ) • interiorHexagonPt 3 =
      interiorHexagonPt 4 by rwa [heq] at hcomb
  refine planePoint_ext ?_ ?_ <;>
    (simp only [interiorHexagonPt, interiorHexagonInt, PiLp.add_apply, PiLp.smul_apply,
       smul_eq_mul, mkPlanePoint_apply_zero, mkPlanePoint_apply_one];
     norm_num)

/-- `interiorHexagon` does not have the same unoriented order type as `convexHexagon`. -/
theorem not_sameOrderType_interiorHexagon_convexHexagon :
    ¬ SameOrderType interiorHexagon convexHexagon := by
  rw [sameOrderType_convexHexagon_iff isInGeneralPosition_interiorHexagon]
  exact fun ⟨_, hconv⟩ ↦ not_isInConvexPosition_interiorHexagon hconv

/-- The edge disjointness graph of `interiorHexagon` contains a spanning cycle. -/
theorem hasSpanningCycle_segmentDisjointnessGraph_interiorHexagon :
    HasSpanningCycle (segmentDisjointnessGraph interiorHexagon) :=
  (hasSpanningCycle_segmentDisjointnessGraph_iff isInGeneralPosition_interiorHexagon
    (by rw [card_interiorHexagon]; decide)).mpr
    ⟨by rw [card_interiorHexagon], not_sameOrderType_interiorHexagon_convexHexagon⟩

end PositiveWitness

end Papers.arxiv_2303_16700
