module
/- Source paper attribution (adapted work):
   Adapted from: J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   "Disjointness graphs of segments in R^2 are almost all hamiltonian",
   arXiv:2303.16700 (v2), https://arxiv.org/abs/2303.16700v2.
   Copyright (c) 2023 J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2303_16700.ConnectivityAndLargeN
public import Papers.arxiv_2303_16700.ConvexOrderType
public import Papers.arxiv_2303_16700.CycleSubgraphObstructions

/-!
# Non-Hamiltonian Segment Disjointness Graphs in the Plane

Complete formalization of the negative cases in Section 2.2 (`Hamiltonicity.tex`, lines 369–419)
of J. Leaños, Christophe Ndjatchi, and L. M. Ríos-Castro, *Disjointness graphs
of segments in $\mathbb{R}^2$ are almost all hamiltonian* (`arXiv:2303.16700v2`).

For a finite planar point set $P \subset \mathbb{R}^2$ in general position, this module proves that
the edge disjointness graph $D(P)$ (`segmentDisjointnessGraph P`) contains no spanning cycle
whenever:

- $|P| \leq 4$ (and in particular $|P| \in \{2, 3, 4\}$, where $|P| = 2$ gives a $1$-vertex graph
  and $|P| \in \{3, 4\}$ gives a disconnected graph),
- $|P| = 5$ (every $5$-point set in general position contains four points in convex cyclic order
  whose crossing diagonals force two degree-at-most-$2$ vertices in $D(P)$ and preclude any
  $10$-cycle via the obstruction lemmas in `CycleSubgraphObstructions`), or
- $|P| = 6$ and $P$ is in convex position (equivalently, $P \sim C_6$, where the $15$-vertex chord
  disjointness graph of the convex hexagon admits no spanning cycle).

## Main declarations

- **Small cardinalities $|P| \leq 4$**:
  - `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_four`,
    `not_isHamiltonian_segmentDisjointnessGraph_of_three_le_of_card_le_four`.
  - `not_hasSpanningCycle_segmentDisjointnessGraph_twoPointSet`,
    `isHamiltonian_segmentDisjointnessGraph_twoPointSet`.
- **Five-point configurations $|P| = 5$**:
  - `exists_segmentsCrossProperly_of_card_eq_five`.
  - `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_five`,
    `not_isHamiltonian_segmentDisjointnessGraph_of_card_eq_five`.
  - `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five`,
    `not_isHamiltonian_segmentDisjointnessGraph_of_three_le_of_card_le_five`.
- **Convex six-point configurations ($C_6$) and combined non-Hamiltonicity**:
  - `not_hasSpanningCycle_segmentDisjointnessGraph_convexHexagon`,
    `not_isHamiltonian_segmentDisjointnessGraph_convexHexagon`.
  - `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_of_isInConvexPosition`,
    `not_isHamiltonian_segmentDisjointnessGraph_of_card_eq_six_of_isInConvexPosition`.
  - `not_hasSpanningCycle_segmentDisjointnessGraph_of_sameOrientedOrderType_convexHexagon`,
    `not_hasSpanningCycle_segmentDisjointnessGraph_of_sameOrderType_convexHexagon`.
  - `not_hasSpanningCycle_segmentDisjointnessGraph_of_le_five_or_convex_six`,
    `not_isHamiltonian_segmentDisjointnessGraph_of_three_le_of_le_five_or_convex_six`.

## Source correspondence

- Section 2.2 (`Hamiltonicity.tex`, lines 369–419):
  - Condition `(C1)` for $n \in \{2, 3, 4\}$ (line 382):
    `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_four`.
  - Condition `(C1)` for $n = 5$, convex $4$-point subconfiguration and non-existence of a spanning
    cycle in $D(P)$ (lines 383–397):
    `exists_segmentsCrossProperly_of_card_eq_five`,
    `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_five`,
    `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five`.
  - Condition `(C2)` for $n = 6$ in convex position / $C_6$ (lines 399–419):
    `not_hasSpanningCycle_segmentDisjointnessGraph_convexHexagon`,
    `not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_of_isInConvexPosition`,
    `not_hasSpanningCycle_segmentDisjointnessGraph_of_sameOrderType_convexHexagon`.
  - Combined `\label{l:negative}` statement (lines 374–380):
    `not_hasSpanningCycle_segmentDisjointnessGraph_of_le_five_or_convex_six`,
    `not_isHamiltonian_segmentDisjointnessGraph_of_three_le_of_le_five_or_convex_six`.

## Formalization Notes

- On line 382 of `arXiv:2303.16700v2`, the proof of `(C1)` invokes `\label{p:ge5}` to treat
  $n \in \{2, 3, 4\}$ uniformly via disconnectedness of $D(P)$. When $n = 2$, $D(P)$ has
  $\binom{2}{2} = 1$ vertex and is connected (`twoPointSet` and
  `connected_segmentDisjointnessGraph_twoPointSet` in `ConnectivityAndLargeN.lean`), whereas the
  conclusion of `\label{l:negative}` holds unchanged at $n = 2$ because a singleton graph admits
  no spanning cycle (`not_hasSpanningCycle_segmentDisjointnessGraph_twoPointSet`; in Mathlib's
  `SimpleGraph.IsHamiltonian` convention, singleton graphs are vacuously Hamiltonian, as witnessed
  by `isHamiltonian_segmentDisjointnessGraph_twoPointSet`, so the `IsHamiltonian` formulation
  explicitly assumes $3 \leq |P|$).
-/

public section

namespace Papers.arxiv_2303_16700

open SimpleGraph

/-! ### 1. Disconnected and Degenerate Small Point Sets ($|P| \leq 4$) -/

section CardLeFour

private lemma three_le_card_segmentOf_of_three_le {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : 3 ≤ P.card) : 3 ≤ Fintype.card (SegmentOf P) := by
  rw [card_segmentOf]
  have h3 : (3 : ℕ).choose 2 ≤ P.card.choose 2 := Nat.choose_le_choose 2 hcard
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  omega

/-- For every planar point set `P` in general position with `P.card ≤ 4`, the edge disjointness
graph `segmentDisjointnessGraph P` contains no spanning cycle. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_four
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card ≤ 4) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) := by
  by_cases hle2 : P.card ≤ 2
  · apply not_hasSpanningCycle_of_card_lt_three
    rw [card_segmentOf]
    rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega) with h0 | h1 | h2
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
  · intro hCyc
    have hconn := (connected_segmentDisjointnessGraph_iff hP (by omega)).mp hCyc.connected
    omega

/-- For every planar point set `P` in general position with `3 ≤ P.card` and `P.card ≤ 4`, the edge
disjointness graph `segmentDisjointnessGraph P` is not Hamiltonian. -/
theorem not_isHamiltonian_segmentDisjointnessGraph_of_three_le_of_card_le_four
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (h3 : 3 ≤ P.card)
    (hcard : P.card ≤ 4) :
    ¬ (segmentDisjointnessGraph P).IsHamiltonian := by
  have hcard_seg := three_le_card_segmentOf_of_three_le h3
  rw [← hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)]
  exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_four hP hcard

/-- The $1$-vertex edge disjointness graph of `twoPointSet` admits no spanning cycle. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_twoPointSet :
    ¬ HasSpanningCycle (segmentDisjointnessGraph twoPointSet) :=
  not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_four
    isInGeneralPosition_twoPointSet (by rw [card_twoPointSet]; decide)

/-- Under Mathlib's singleton convention, `segmentDisjointnessGraph twoPointSet` is vacuously
`IsHamiltonian`, witnessing that `3 ≤ P.card` is required when translating non-existence of spanning
cycles into `¬ IsHamiltonian`. -/
theorem isHamiltonian_segmentDisjointnessGraph_twoPointSet :
    (segmentDisjointnessGraph twoPointSet).IsHamiltonian :=
  SimpleGraph.IsHamiltonian.of_card_eq_one (by rw [card_segmentOf, card_twoPointSet]; rfl)

end CardLeFour

/-! ### 2. Convex Four-Gons and Non-Hamiltonicity for Five-Point Sets ($|P| = 5$) -/

section CardEqFive

private lemma segmentsCrossProperly_of_convexQuad
    {q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2)}
    (h012 : 0 < orientDet q₀ q₁ q₂) (h013 : 0 < orientDet q₀ q₁ q₃)
    (h023 : 0 < orientDet q₀ q₂ q₃) (h123 : 0 < orientDet q₁ q₂ q₃) :
    SegmentsCrossProperly q₀ q₂ q₁ q₃ := by
  apply segmentsCrossProperly_of_orientDet_mul_neg
  · rw [orientDet_swap_right q₀ q₁ q₂]
    nlinarith
  · have hcyc : orientDet q₁ q₃ q₀ = orientDet q₀ q₁ q₃ := by
      rw [← orientDet_cycle q₀ q₁ q₃]
    rw [hcyc, orientDet_swap_right q₁ q₂ q₃]
    nlinarith

private lemma exists_cross_of_radial_pos {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 5 ≃ ↥P}
    (h0 : ∀ ⦃i j : Fin 5⦄, (0 : Fin 5) < i → i < j → 0 < orientDet (p 0).1 (p i).1 (p j).1)
    {i j k : Fin 5} (hi : (0 : Fin 5) < i) (hij : i < j) (hjk : j < k)
    (hijk : 0 < orientDet (p i).1 (p j).1 (p k).1) :
    ∃ q₀ ∈ P, ∃ q₁ ∈ P, ∃ q₂ ∈ P, ∃ q₃ ∈ P,
      0 < orientDet q₀ q₁ q₂ ∧ 0 < orientDet q₀ q₁ q₃ ∧
      0 < orientDet q₀ q₂ q₃ ∧ 0 < orientDet q₁ q₂ q₃ ∧
      SegmentsCrossProperly q₀ q₂ q₁ q₃ := by
  have h0ij := h0 hi hij
  have h0ik := h0 hi (lt_trans hij hjk)
  have h0jk := h0 (lt_trans hi hij) hjk
  exact ⟨(p 0).1, (p 0).2, (p i).1, (p i).2, (p j).1, (p j).2, (p k).1, (p k).2,
    h0ij, h0ik, h0jk, hijk, segmentsCrossProperly_of_convexQuad h0ij h0ik h0jk hijk⟩

private lemma orientDet_radial_neg_of_not_pos {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : IsInGeneralPosition P) {p : Fin 5 ≃ ↥P} {i j k : Fin 5}
    (hij : i < j) (hjk : j < k) (hnot : ¬ 0 < orientDet (p i).1 (p j).1 (p k).1) :
    orientDet (p i).1 (p j).1 (p k).1 < 0 := by
  have hij_ne : (p i).1 ≠ (p j).1 := fun h ↦ hij.ne (p.injective (Subtype.ext h))
  have hjk_ne : (p j).1 ≠ (p k).1 := fun h ↦ hjk.ne (p.injective (Subtype.ext h))
  have hik_ne : (p i).1 ≠ (p k).1 :=
    fun h ↦ (lt_trans hij hjk).ne (p.injective (Subtype.ext h))
  exact lt_of_le_of_ne (not_lt.mp hnot)
    (isInGeneralPosition_iff_orientDet_ne_zero.mp hP (p i).2 (p j).2 (p k).2 hij_ne hjk_ne hik_ne)

/-- Every `5`-element planar point set `P` in general position contains four pairwise distinct
points `q₀, q₁, q₂, q₃ ∈ P` in counterclockwise convex cyclic order whose diagonals
`segment ℝ q₀ q₂` and `segment ℝ q₁ q₃` cross properly. -/
theorem exists_segmentsCrossProperly_of_card_eq_five
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card = 5) :
    ∃ q₀ ∈ P, ∃ q₁ ∈ P, ∃ q₂ ∈ P, ∃ q₃ ∈ P,
      0 < orientDet q₀ q₁ q₂ ∧ 0 < orientDet q₀ q₁ q₃ ∧
      0 < orientDet q₀ q₂ q₃ ∧ 0 < orientDet q₁ q₂ q₃ ∧
      SegmentsCrossProperly q₀ q₂ q₁ q₃ := by
  let p : Fin 5 ≃ ↥P := radialOrderEquiv hP hcard (by omega)
  have h0 : ∀ ⦃i j : Fin 5⦄, (0 : Fin 5) < i → i < j →
      0 < orientDet (p 0).1 (p i).1 (p j).1 :=
    orientDet_radialOrderEquiv_zero_pos hP hcard (by omega)
  by_cases h123 : 0 < orientDet (p 1).1 (p 2).1 (p 3).1
  · exact exists_cross_of_radial_pos h0 (by decide) (by decide) (by decide) h123
  · by_cases h124 : 0 < orientDet (p 1).1 (p 2).1 (p 4).1
    · exact exists_cross_of_radial_pos h0 (by decide) (by decide) (by decide) h124
    · by_cases h134 : 0 < orientDet (p 1).1 (p 3).1 (p 4).1
      · exact exists_cross_of_radial_pos h0 (by decide) (by decide) (by decide) h134
      · by_cases h234 : 0 < orientDet (p 2).1 (p 3).1 (p 4).1
        · exact exists_cross_of_radial_pos h0 (by decide) (by decide) (by decide) h234
        · have hn123 := orientDet_radial_neg_of_not_pos hP (by decide) (by decide) h123
          have hn124 := orientDet_radial_neg_of_not_pos hP (by decide) (by decide) h124
          have hn134 := orientDet_radial_neg_of_not_pos hP (by decide) (by decide) h134
          have hn234 := orientDet_radial_neg_of_not_pos hP (by decide) (by decide) h234
          have hp143 : 0 < orientDet (p 1).1 (p 4).1 (p 3).1 := by
            rw [orientDet_swap_right (p 1).1 (p 3).1 (p 4).1]; linarith
          have hp142 : 0 < orientDet (p 1).1 (p 4).1 (p 2).1 := by
            rw [orientDet_swap_right (p 1).1 (p 2).1 (p 4).1]; linarith
          have hp132 : 0 < orientDet (p 1).1 (p 3).1 (p 2).1 := by
            rw [orientDet_swap_right (p 1).1 (p 2).1 (p 3).1]; linarith
          have hp432 : 0 < orientDet (p 4).1 (p 3).1 (p 2).1 := by
            rw [orientDet_cycle (p 2).1 (p 4).1 (p 3).1,
              orientDet_swap_right (p 2).1 (p 3).1 (p 4).1]
            linarith
          exact ⟨(p 1).1, (p 1).2, (p 4).1, (p 4).2, (p 3).1, (p 3).2, (p 2).1, (p 2).2,
            hp143, hp142, hp132, hp432,
            segmentsCrossProperly_of_convexQuad hp143 hp142 hp132 hp432⟩

private def fiveSupGraph : SimpleGraph {c : Fin 5 × Fin 5 // c.1 < c.2} where
  Adj c₁ c₂ :=
    c₁.1.1 ≠ c₂.1.1 ∧ c₁.1.1 ≠ c₂.1.2 ∧ c₁.1.2 ≠ c₂.1.1 ∧ c₁.1.2 ≠ c₂.1.2 ∧
      ¬ ((c₁.1 = (0, 2) ∧ c₂.1 = (1, 3)) ∨ (c₁.1 = (1, 3) ∧ c₂.1 = (0, 2)))
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨h1.symm, h3.symm, h2.symm, h4.symm,
      fun h ↦ h5 (h.elim (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelFiveSupGraphAdj : DecidableRel fiveSupGraph.Adj :=
  fun c₁ c₂ ↦ inferInstanceAs (Decidable (
    c₁.1.1 ≠ c₂.1.1 ∧ c₁.1.1 ≠ c₂.1.2 ∧ c₁.1.2 ≠ c₂.1.1 ∧ c₁.1.2 ≠ c₂.1.2 ∧
      ¬ ((c₁.1 = (0, 2) ∧ c₂.1 = (1, 3)) ∨ (c₁.1 = (1, 3) ∧ c₂.1 = (0, 2)))))

private def v5_01 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(0, 1), by decide⟩
private def v5_02 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(0, 2), by decide⟩
private def v5_03 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(0, 3), by decide⟩
private def v5_04 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(0, 4), by decide⟩
private def v5_12 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(1, 2), by decide⟩
private def v5_13 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(1, 3), by decide⟩
private def v5_14 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(1, 4), by decide⟩
private def v5_23 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(2, 3), by decide⟩
private def v5_24 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(2, 4), by decide⟩
private def v5_34 : {c : Fin 5 × Fin 5 // c.1 < c.2} := ⟨(3, 4), by decide⟩

private lemma not_hasSpanningCycle_fiveSupGraph : ¬ HasSpanningCycle fiveSupGraph := by
  intro hCyc
  obtain ⟨C, hC_le, hC_conn, hC_deg2⟩ := exists_spanningCycleSubgraph hCyc
  obtain ⟨h02_14, h02_34⟩ :=
    cAdj_of_gAdj_two hC_le hC_deg2 (u := v5_02) (a := v5_14) (b := v5_34) (by decide)
  obtain ⟨h13_04, h13_24⟩ :=
    cAdj_of_gAdj_two hC_le hC_deg2 (u := v5_13) (a := v5_04) (b := v5_24) (by decide)
  have h01_23 : C.Adj v5_01 v5_23 := by
    by_contra hnot
    obtain ⟨h01_24, h01_34⟩ := cAdj_of_gAdj_three_not_first hC_le hC_deg2
      (u := v5_01) (a := v5_23) (b := v5_24) (c := v5_34) (by decide) hnot
    obtain ⟨h23_04, h23_14⟩ := cAdj_of_gAdj_three_not_first hC_le hC_deg2
      (u := v5_23) (a := v5_01) (b := v5_04) (c := v5_14) (by decide) (fun h ↦ hnot h.symm)
    exact false_of_cCycle8 hC_conn hC_deg2 v5_12 (by decide)
      h01_34 h02_34.symm h02_14 h23_14.symm h23_04 h13_04.symm h13_24 h01_24.symm
  by_cases h01_24 : C.Adj v5_01 v5_24
  · obtain ⟨_, h03_14⟩ := cAdj_hop hC_le hC_deg2
      (m := v5_24) (u := v5_13) (x := v5_01) (y := v5_03) (z₁ := v5_12) (z₂ := v5_14)
      (by decide) (by decide) (by decide) h13_24.symm h01_24.symm (by decide)
    obtain ⟨_, h23_04⟩ := cAdj_hop hC_le hC_deg2
      (m := v5_14) (u := v5_02) (x := v5_03) (y := v5_23) (z₁ := v5_01) (z₂ := v5_04)
      (by decide) (by decide) (by decide) h02_14.symm h03_14.symm (by decide)
    exact false_of_cCycle5 hC_conn hC_deg2 v5_02 (by decide)
      h01_24 h13_24.symm h13_04 h23_04.symm h01_23.symm
  · obtain ⟨_, h01_34⟩ := cAdj_of_gAdj_three_not_first hC_le hC_deg2
      (u := v5_01) (a := v5_24) (b := v5_23) (c := v5_34) (by decide) h01_24
    obtain ⟨_, h12_04⟩ := cAdj_hop hC_le hC_deg2
      (m := v5_34) (u := v5_02) (x := v5_01) (y := v5_12) (z₁ := v5_03) (z₂ := v5_04)
      (by decide) (by decide) (by decide) h02_34.symm h01_34.symm (by decide)
    obtain ⟨_, h23_14⟩ := cAdj_hop hC_le hC_deg2
      (m := v5_04) (u := v5_13) (x := v5_12) (y := v5_23) (z₁ := v5_01) (z₂ := v5_14)
      (by decide) (by decide) (by decide) h13_04.symm h12_04.symm (by decide)
    exact false_of_cCycle5 hC_conn hC_deg2 v5_13 (by decide)
      h01_34 h02_34.symm h02_14 h23_14.symm h01_23.symm

/-- For every planar point set `P` in general position with `P.card = 5`, the edge disjointness
graph `segmentDisjointnessGraph P` contains no spanning cycle. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_five
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card = 5) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) := by
  classical
  obtain ⟨q₀, hq₀, q₁, hq₁, q₂, hq₂, q₃, hq₃, _, _, _, _, hcross⟩ :=
    exists_segmentsCrossProperly_of_card_eq_five hP hcard
  rcases segmentsCrossProperly_def q₀ q₂ q₁ q₃ ▸ hcross with
    ⟨h02, h13, h01, h03, h21, h23, _⟩
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁, q₂, q₃}
  have hQ_sub : Q ⊆ P := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hQ_card : Q.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h21.symm, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  obtain ⟨q₄, hq₄P, hq₄Q⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show Q.card < P.card by omega)
  simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or] at hq₄Q
  rcases hq₄Q with ⟨h40, h41, h42, h43⟩
  let pt : Fin 5 → ↥P
    | 0 => ⟨q₀, hq₀⟩
    | 1 => ⟨q₁, hq₁⟩
    | 2 => ⟨q₂, hq₂⟩
    | 3 => ⟨q₃, hq₃⟩
    | 4 => ⟨q₄, hq₄P⟩
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have hval : (pt i).1 = (pt j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> dsimp only [pt] at hval <;>
      first
      | rfl
      | exact False.elim (h01 hval) | exact False.elim (h01 hval.symm)
      | exact False.elim (h02 hval) | exact False.elim (h02 hval.symm)
      | exact False.elim (h03 hval) | exact False.elim (h03 hval.symm)
      | exact False.elim (h21 hval) | exact False.elim (h21 hval.symm)
      | exact False.elim (h13 hval) | exact False.elim (h13 hval.symm)
      | exact False.elim (h23 hval) | exact False.elim (h23 hval.symm)
      | exact False.elim (h40 hval) | exact False.elim (h40 hval.symm)
      | exact False.elim (h41 hval) | exact False.elim (h41 hval.symm)
      | exact False.elim (h42 hval) | exact False.elim (h42 hval.symm)
      | exact False.elim (h43 hval) | exact False.elim (h43 hval.symm)
  let chordToSeg : {c : Fin 5 × Fin 5 // c.1 < c.2} → SegmentOf P := fun c ↦
    mkSegmentOf (pt c.1.1).2 (pt c.1.2).2 fun h ↦ c.2.ne (hpt_inj (Subtype.ext h))
  have hseg_inj : Function.Injective chordToSeg := by
    intro c₁ c₂ heq
    dsimp only [chordToSeg] at heq
    rw [mkSegmentOf_eq_iff] at heq
    have hm1 : (pt c₁.1.1).1 ∈
        ({(pt c₂.1.1).1, (pt c₂.1.2).1} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert _ _
    have hm2 : (pt c₁.1.2).1 ∈
        ({(pt c₂.1.1).1, (pt c₂.1.2).1} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← Subtype.ext_iff, hpt_inj.eq_iff]
      at hm1 hm2
    have hlt1 := c₁.2
    have hlt2 := c₂.2
    apply Subtype.ext
    ext <;> (rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> omega)
  have hseg_bij : Function.Bijective chordToSeg :=
    ⟨hseg_inj, hseg_inj.surjective_of_finite (Fintype.equivOfCardEq (by
      rw [card_segmentOf, hcard]
      decide))⟩
  let eSeg : {c : Fin 5 × Fin 5 // c.1 < c.2} ≃ SegmentOf P :=
    Equiv.ofBijective chordToSeg hseg_bij
  let G₀ : SimpleGraph {c : Fin 5 × Fin 5 // c.1 < c.2} := {
    Adj := fun c₁ c₂ ↦ (segmentDisjointnessGraph P).Adj (eSeg c₁) (eSeg c₂)
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun c h ↦ (segmentDisjointnessGraph P).loopless.irrefl (eSeg c) h⟩
  }
  let eIso : G₀ ≃g segmentDisjointnessGraph P := {
    toEquiv := eSeg
    map_rel_iff' := Iff.rfl
  }
  have hG₀_le : G₀ ≤ fiveSupGraph := by
    intro c₁ c₂ hadj
    change (segmentDisjointnessGraph P).Adj (eSeg c₁) (eSeg c₂) at hadj
    have hv1 : (eSeg c₁).1 = segment ℝ (pt c₁.1.1).1 (pt c₁.1.2).1 :=
      congrArg Subtype.val (Equiv.ofBijective_apply chordToSeg hseg_bij c₁)
    have hv2 : (eSeg c₂).1 = segment ℝ (pt c₂.1.1).1 (pt c₂.1.2).1 :=
      congrArg Subtype.val (Equiv.ofBijective_apply chordToSeg hseg_bij c₂)
    rw [segmentDisjointnessGraph_adj, hv1, hv2] at hadj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun h ↦ Set.disjoint_left.mp hadj
        (left_mem_segment ℝ _ _) (h ▸ left_mem_segment ℝ _ _)
    · exact fun h ↦ Set.disjoint_left.mp hadj
        (left_mem_segment ℝ _ _) (h ▸ right_mem_segment ℝ _ _)
    · exact fun h ↦ Set.disjoint_left.mp hadj
        (right_mem_segment ℝ _ _) (h ▸ left_mem_segment ℝ _ _)
    · exact fun h ↦ Set.disjoint_left.mp hadj
        (right_mem_segment ℝ _ _) (h ▸ right_mem_segment ℝ _ _)
    · rintro (⟨hc1, hc2⟩ | ⟨hc1, hc2⟩)
      · rw [show c₁.1.1 = 0 from congrArg Prod.fst hc1,
          show c₁.1.2 = 2 from congrArg Prod.snd hc1,
          show c₂.1.1 = 1 from congrArg Prod.fst hc2,
          show c₂.1.2 = 3 from congrArg Prod.snd hc2] at hadj
        exact hcross.not_disjoint_segment hadj
      · rw [show c₁.1.1 = 1 from congrArg Prod.fst hc1,
          show c₁.1.2 = 3 from congrArg Prod.snd hc1,
          show c₂.1.1 = 0 from congrArg Prod.fst hc2,
          show c₂.1.2 = 2 from congrArg Prod.snd hc2] at hadj
        exact hcross.comm.not_disjoint_segment hadj
  intro hCyc
  exact not_hasSpanningCycle_fiveSupGraph
    (((hasSpanningCycle_iff_of_iso eIso).mpr hCyc).mono hG₀_le)

/-- For every planar point set `P` in general position with `P.card = 5`, the edge disjointness
graph `segmentDisjointnessGraph P` is not Hamiltonian. -/
theorem not_isHamiltonian_segmentDisjointnessGraph_of_card_eq_five
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card = 5) :
    ¬ (segmentDisjointnessGraph P).IsHamiltonian := by
  have hcard_seg := three_le_card_segmentOf_of_three_le (by omega : 3 ≤ P.card)
  rw [← hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)]
  exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_five hP hcard

/-- For every planar point set `P` in general position with `P.card ≤ 5`, the edge disjointness
graph `segmentDisjointnessGraph P` contains no spanning cycle. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (hcard : P.card ≤ 5) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) := by
  rcases eq_or_lt_of_le hcard with h5 | hlt
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_five hP h5
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_four hP (by omega)

/-- For every planar point set `P` in general position with `3 ≤ P.card` and `P.card ≤ 5`, the edge
disjointness graph `segmentDisjointnessGraph P` is not Hamiltonian. -/
theorem not_isHamiltonian_segmentDisjointnessGraph_of_three_le_of_card_le_five
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (h3 : 3 ≤ P.card)
    (hcard : P.card ≤ 5) :
    ¬ (segmentDisjointnessGraph P).IsHamiltonian := by
  have hcard_seg := three_le_card_segmentOf_of_three_le h3
  rw [← hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)]
  exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five hP hcard

end CardEqFive

/-! ### 3. Convex Hexagon ($C_6$) and Combined Non-Hamiltonicity Theorem -/

section ConvexSixAndCombined

private def hexChordGraph : SimpleGraph {c : Fin 6 × Fin 6 // c.1 < c.2} where
  Adj c₁ c₂ :=
    c₁.1.1 ≠ c₂.1.1 ∧ c₁.1.1 ≠ c₂.1.2 ∧ c₁.1.2 ≠ c₂.1.1 ∧ c₁.1.2 ≠ c₂.1.2 ∧
      ¬ ((c₁.1.1 < c₂.1.1 ∧ c₂.1.1 < c₁.1.2 ∧ c₁.1.2 < c₂.1.2) ∨
        (c₂.1.1 < c₁.1.1 ∧ c₁.1.1 < c₂.1.2 ∧ c₂.1.2 < c₁.1.2))
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ ↦
    ⟨h1.symm, h3.symm, h2.symm, h4.symm, fun h ↦ h5 h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelHexChordGraphAdj : DecidableRel hexChordGraph.Adj :=
  fun c₁ c₂ ↦ inferInstanceAs (Decidable (
    c₁.1.1 ≠ c₂.1.1 ∧ c₁.1.1 ≠ c₂.1.2 ∧ c₁.1.2 ≠ c₂.1.1 ∧ c₁.1.2 ≠ c₂.1.2 ∧
      ¬ ((c₁.1.1 < c₂.1.1 ∧ c₂.1.1 < c₁.1.2 ∧ c₁.1.2 < c₂.1.2) ∨
        (c₂.1.1 < c₁.1.1 ∧ c₁.1.1 < c₂.1.2 ∧ c₂.1.2 < c₁.1.2))))

private lemma tripleOrientation_convexHexagonPt_of_lt {a b x : Fin 6}
    (hab : a < b) (hxa : x ≠ a) (hxb : x ≠ b) :
    tripleOrientation (convexHexagonPt a) (convexHexagonPt b) (convexHexagonPt x) =
      if a < x ∧ x < b then -1 else 1 := by
  split_ifs with hbetween
  · rw [tripleOrientation_eq_neg_one_iff,
      orientDet_swap_right (convexHexagonPt a) (convexHexagonPt x) (convexHexagonPt b)]
    linarith [orientDet_convexHexagonPt_pos hbetween.1 hbetween.2]
  · rw [tripleOrientation_eq_one_iff]
    rcases lt_trichotomy x a with hlt_xa | rfl | hgt_ax
    · rw [orientDet_cycle (convexHexagonPt x) (convexHexagonPt a) (convexHexagonPt b)]
      exact orientDet_convexHexagonPt_pos hlt_xa hab
    · exact False.elim (hxa rfl)
    · rcases lt_trichotomy x b with hlt_xb | rfl | hgt_bx
      · exact False.elim (hbetween ⟨hgt_ax, hlt_xb⟩)
      · exact False.elim (hxb rfl)
      · exact orientDet_convexHexagonPt_pos hab hgt_bx

private noncomputable def hexChordToSegment (c : {c : Fin 6 × Fin 6 // c.1 < c.2}) :
    SegmentOf convexHexagon :=
  mkSegmentOf (mem_convexHexagon_iff.mpr ⟨c.1.1, rfl⟩) (mem_convexHexagon_iff.mpr ⟨c.1.2, rfl⟩)
    (convexHexagonPt_injective.ne c.2.ne)

private lemma hexChordToSegment_bijective : Function.Bijective hexChordToSegment := by
  have hinj : Function.Injective hexChordToSegment := by
    intro c₁ c₂ heq
    dsimp only [hexChordToSegment] at heq
    rw [mkSegmentOf_eq_iff] at heq
    have hm1 : convexHexagonPt c₁.1.1 ∈
        ({convexHexagonPt c₂.1.1, convexHexagonPt c₂.1.2} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert _ _
    have hm2 : convexHexagonPt c₁.1.2 ∈
        ({convexHexagonPt c₂.1.1, convexHexagonPt c₂.1.2} : Set (EuclideanSpace ℝ (Fin 2))) :=
      heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, convexHexagonPt_injective.eq_iff]
      at hm1 hm2
    have hlt1 := c₁.2
    have hlt2 := c₂.2
    apply Subtype.ext
    ext <;> (rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> omega)
  exact ⟨hinj, hinj.surjective_of_finite (Fintype.equivOfCardEq
    (by rw [card_segmentOf, card_convexHexagon]; decide))⟩

private noncomputable def hexChordGraphIso :
    hexChordGraph ≃g segmentDisjointnessGraph convexHexagon where
  toEquiv := Equiv.ofBijective hexChordToSegment hexChordToSegment_bijective
  map_rel_iff' := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩
    dsimp only at hij hkl
    have hi : convexHexagonPt i ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨i, rfl⟩
    have hj : convexHexagonPt j ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨j, rfl⟩
    have hk : convexHexagonPt k ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨k, rfl⟩
    have hl : convexHexagonPt l ∈ convexHexagon := mem_convexHexagon_iff.mpr ⟨l, rfl⟩
    have hij_pt : convexHexagonPt i ≠ convexHexagonPt j := convexHexagonPt_injective.ne hij.ne
    have hkl_pt : convexHexagonPt k ≠ convexHexagonPt l := convexHexagonPt_injective.ne hkl.ne
    have hv1 : (Equiv.ofBijective hexChordToSegment hexChordToSegment_bijective ⟨(i, j), hij⟩).1 =
        segment ℝ (convexHexagonPt i) (convexHexagonPt j) :=
      congrArg Subtype.val (Equiv.ofBijective_apply _ _ _)
    have hv2 : (Equiv.ofBijective hexChordToSegment hexChordToSegment_bijective ⟨(k, l), hkl⟩).1 =
        segment ℝ (convexHexagonPt k) (convexHexagonPt l) :=
      congrArg Subtype.val (Equiv.ofBijective_apply _ _ _)
    rw [segmentDisjointnessGraph_adj, hv1, hv2,
      disjoint_segment_iff_tripleOrientation isInGeneralPosition_convexHexagon
        hi hj hij_pt hk hl hkl_pt]
    change (Disjoint _ _ ∧ _) ↔
      (i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧
        ¬ ((i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)))
    have hdisj_iff :
        Disjoint ({convexHexagonPt i, convexHexagonPt j} : Set (EuclideanSpace ℝ (Fin 2)))
            {convexHexagonPt k, convexHexagonPt l} ↔
          (i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) := by
      simp only [Set.disjoint_insert_left, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.disjoint_singleton_left, convexHexagonPt_injective.eq_iff, not_or]
      tauto
    by_cases hsep : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
    · rcases hsep with ⟨hik, hil, hjk, hjl⟩
      have hdisj := hdisj_iff.mpr ⟨hik, hil, hjk, hjl⟩
      have hok := tripleOrientation_convexHexagonPt_of_lt hij hik.symm hjk.symm
      have hol := tripleOrientation_convexHexagonPt_of_lt hij hil.symm hjl.symm
      have hoi := tripleOrientation_convexHexagonPt_of_lt hkl hik hil
      have hoj := tripleOrientation_convexHexagonPt_of_lt hkl hjk hjl
      have hsign_iff : ∀ (A B : Prop) [Decidable A] [Decidable B],
          ((if A then (-1 : SignType) else 1) = -(if B then (-1 : SignType) else 1)) ↔
            (A ↔ ¬ B) := by
        intro A B _ _
        by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
      rw [hok, hol, hoi, hoj, hsign_iff, hsign_iff]
      exact ⟨fun ⟨_, hnc⟩ ↦ ⟨hik, hil, hjk, hjl, fun hcr ↦ hnc (by omega)⟩,
        fun ⟨_, _, _, _, hnc⟩ ↦ ⟨hdisj, fun ⟨_, _⟩ ↦ hnc (by omega)⟩⟩
    · exact ⟨fun ⟨hd, _⟩ ↦ False.elim (hsep (hdisj_iff.mp hd)),
        fun h ↦ False.elim (hsep ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)⟩

private def v6_01 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(0, 1), by decide⟩
private def v6_02 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(0, 2), by decide⟩
private def v6_03 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(0, 3), by decide⟩
private def v6_04 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(0, 4), by decide⟩
private def v6_05 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(0, 5), by decide⟩
private def v6_12 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(1, 2), by decide⟩
private def v6_13 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(1, 3), by decide⟩
private def v6_14 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(1, 4), by decide⟩
private def v6_15 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(1, 5), by decide⟩
private def v6_23 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(2, 3), by decide⟩
private def v6_24 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(2, 4), by decide⟩
private def v6_25 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(2, 5), by decide⟩
private def v6_34 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(3, 4), by decide⟩
private def v6_35 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(3, 5), by decide⟩
private def v6_45 : {c : Fin 6 × Fin 6 // c.1 < c.2} := ⟨(4, 5), by decide⟩

private lemma not_hasSpanningCycle_hexChordGraph : ¬ HasSpanningCycle hexChordGraph := by
  intro hCyc
  obtain ⟨C, hC_le, hC_conn, hC_deg2⟩ := exists_spanningCycleSubgraph hCyc
  obtain ⟨h03_45, h03_12⟩ :=
    cAdj_of_gAdj_two hC_le hC_deg2 (u := v6_03) (a := v6_45) (b := v6_12) (by decide)
  obtain ⟨h14_05, h14_23⟩ :=
    cAdj_of_gAdj_two hC_le hC_deg2 (u := v6_14) (a := v6_05) (b := v6_23) (by decide)
  obtain ⟨h25_01, h25_34⟩ :=
    cAdj_of_gAdj_two hC_le hC_deg2 (u := v6_25) (a := v6_01) (b := v6_34) (by decide)
  have h02_35 : C.Adj v6_02 v6_35 := by
    by_contra hnot
    obtain ⟨h02_34, h02_45⟩ := cAdj_of_gAdj_three_not_first hC_le hC_deg2
      (u := v6_02) (a := v6_35) (b := v6_34) (c := v6_45) (by decide) hnot
    obtain ⟨h35_01, h35_12⟩ := cAdj_of_gAdj_three_not_first hC_le hC_deg2
      (u := v6_35) (a := v6_02) (b := v6_01) (c := v6_12) (by decide) (fun h ↦ hnot h.symm)
    exact false_of_cCycle8 hC_conn hC_deg2 v6_14 (by decide)
      h02_45 h03_45.symm h03_12 h35_12.symm h35_01 h25_01.symm h25_34 h02_34.symm
  by_cases h02_45 : C.Adj v6_02 v6_45
  · obtain ⟨_, h13_05⟩ := cAdj_hop hC_le hC_deg2
      (m := v6_45) (u := v6_03) (x := v6_02) (y := v6_13) (z₁ := v6_04) (z₂ := v6_05)
      (by decide) (by decide) (by decide) h03_45.symm h02_45.symm (by decide)
    obtain ⟨_, h24_01⟩ := cAdj_hop hC_le hC_deg2
      (m := v6_05) (u := v6_14) (x := v6_13) (y := v6_24) (z₁ := v6_15) (z₂ := v6_01)
      (by decide) (by decide) (by decide) h14_05.symm h13_05.symm (by decide)
    obtain ⟨_, h35_12⟩ := cAdj_hop hC_le hC_deg2
      (m := v6_01) (u := v6_25) (x := v6_24) (y := v6_35) (z₁ := v6_02) (z₂ := v6_12)
      (by decide) (by decide) (by decide) h25_01.symm h24_01.symm (by decide)
    exact false_of_cCycle5 hC_conn hC_deg2 v6_14 (by decide)
      h02_45 h03_45.symm h03_12 h35_12.symm h02_35.symm
  · obtain ⟨_, h02_34⟩ := cAdj_of_gAdj_three_not_first hC_le hC_deg2
      (u := v6_02) (a := v6_45) (b := v6_35) (c := v6_34) (by decide) h02_45
    obtain ⟨_, h15_23⟩ := cAdj_hop hC_le hC_deg2
      (m := v6_34) (u := v6_25) (x := v6_02) (y := v6_15) (z₁ := v6_24) (z₂ := v6_23)
      (by decide) (by decide) (by decide) h25_34.symm h02_34.symm (by decide)
    obtain ⟨_, h04_12⟩ := cAdj_hop hC_le hC_deg2
      (m := v6_23) (u := v6_14) (x := v6_15) (y := v6_04) (z₁ := v6_13) (z₂ := v6_12)
      (by decide) (by decide) (by decide) h14_23.symm h15_23.symm (by decide)
    obtain ⟨_, h35_01⟩ := cAdj_hop hC_le hC_deg2
      (m := v6_12) (u := v6_03) (x := v6_04) (y := v6_35) (z₁ := v6_02) (z₂ := v6_01)
      (by decide) (by decide) (by decide) h03_12.symm h04_12.symm (by decide)
    exact false_of_cCycle5 hC_conn hC_deg2 v6_14 (by decide)
      h02_34 h25_34.symm h25_01 h35_01.symm h02_35.symm

/-- The edge disjointness graph of the canonical convex hexagon `convexHexagon` ($C_6$) contains no
spanning cycle. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_convexHexagon :
    ¬ HasSpanningCycle (segmentDisjointnessGraph convexHexagon) := by
  rw [← hasSpanningCycle_iff_of_iso hexChordGraphIso]
  exact not_hasSpanningCycle_hexChordGraph

/-- The edge disjointness graph of `convexHexagon` ($C_6$) is not Hamiltonian. -/
theorem not_isHamiltonian_segmentDisjointnessGraph_convexHexagon :
    ¬ (segmentDisjointnessGraph convexHexagon).IsHamiltonian := by
  have hcard_seg :=
    three_le_card_segmentOf_of_three_le (by rw [card_convexHexagon]; decide)
  rw [← hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)]
  exact not_hasSpanningCycle_segmentDisjointnessGraph_convexHexagon

/-- Any general-position planar point set `P` with the same unoriented order type as
`convexHexagon` has no spanning cycle in `segmentDisjointnessGraph P`. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_of_sameOrderType_convexHexagon
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hC6 : SameOrderType P convexHexagon) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) := by
  rw [hC6.hasSpanningCycle_iff hP isInGeneralPosition_convexHexagon]
  exact not_hasSpanningCycle_segmentDisjointnessGraph_convexHexagon

/-- Any general-position planar point set `P` with the same oriented order type as `convexHexagon`
has no spanning cycle in `segmentDisjointnessGraph P`. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_of_sameOrientedOrderType_convexHexagon
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hC6 : SameOrientedOrderType P convexHexagon) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) :=
  not_hasSpanningCycle_segmentDisjointnessGraph_of_sameOrderType_convexHexagon
    hP hC6.sameOrderType

/-- For every `6`-element planar point set `P` in general and convex position, the edge disjointness
graph `segmentDisjointnessGraph P` contains no spanning cycle. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_of_isInConvexPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hconv : IsInConvexPosition P) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) :=
  not_hasSpanningCycle_segmentDisjointnessGraph_of_sameOrderType_convexHexagon hP
    ((sameOrderType_convexHexagon_iff hP).mpr ⟨hcard, hconv⟩)

/-- For every `6`-element planar point set `P` in general and convex position, the edge disjointness
graph `segmentDisjointnessGraph P` is not Hamiltonian. -/
theorem not_isHamiltonian_segmentDisjointnessGraph_of_card_eq_six_of_isInConvexPosition
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcard : P.card = 6) (hconv : IsInConvexPosition P) :
    ¬ (segmentDisjointnessGraph P).IsHamiltonian := by
  have hcard_seg := three_le_card_segmentOf_of_three_le (by omega : 3 ≤ P.card)
  rw [← hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)]
  exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_of_isInConvexPosition
    hP hcard hconv

/-- For any finite planar point set `P` in general position satisfying either `P.card ≤ 5` or
`P.card = 6 ∧ IsInConvexPosition P`, the edge disjointness graph `segmentDisjointnessGraph P`
contains no spanning cycle. -/
theorem not_hasSpanningCycle_segmentDisjointnessGraph_of_le_five_or_convex_six
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P)
    (hcases : P.card ≤ 5 ∨ (P.card = 6 ∧ IsInConvexPosition P)) :
    ¬ HasSpanningCycle (segmentDisjointnessGraph P) := by
  rcases hcases with hle5 | ⟨h6, hconv⟩
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_le_five hP hle5
  · exact not_hasSpanningCycle_segmentDisjointnessGraph_of_card_eq_six_of_isInConvexPosition
      hP h6 hconv

/-- For any finite planar point set `P` in general position with `3 ≤ P.card` satisfying either
`P.card ≤ 5` or `P.card = 6 ∧ IsInConvexPosition P`, the edge disjointness graph
`segmentDisjointnessGraph P` is not Hamiltonian. -/
theorem not_isHamiltonian_segmentDisjointnessGraph_of_three_le_of_le_five_or_convex_six
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsInGeneralPosition P) (h3 : 3 ≤ P.card)
    (hcases : P.card ≤ 5 ∨ (P.card = 6 ∧ IsInConvexPosition P)) :
    ¬ (segmentDisjointnessGraph P).IsHamiltonian := by
  have hcard_seg := three_le_card_segmentOf_of_three_le h3
  rw [← hasSpanningCycle_iff_isHamiltonian_of_two_le_card (by omega)]
  exact not_hasSpanningCycle_segmentDisjointnessGraph_of_le_five_or_convex_six hP hcases

end ConvexSixAndCombined

end Papers.arxiv_2303_16700
