module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v2), https://arxiv.org/abs/2305.05860v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.Multiplex
public import Papers.arxiv_2305_05860.CrossKitesCones

import Mathlib.Tactic.FinCases

/-!
# Concrete Kites, Cones, and `(0, 0)`-Cross-Betti Vector for Figure 6

Explicit verification of every kite, sub-kite, closed cone, open cone, and the `(0, 0)`-cross-Betti
vector `\beta_{0,0} = (3, 1)` of the 12-node crossimplicial bicomplex `fig6Bicomplex` from
Figure 6 (`tikz/SI_kites_cones.tex:68`).

## Main declarations

- `Papers.arxiv_2305_05860.isTopKite_fig6_012`,
  `Papers.arxiv_2305_05860.kiteBoundaryTop_fig6_012`,
  `Papers.arxiv_2305_05860.isBotKite_fig6_1234`,
  `Papers.arxiv_2305_05860.kiteBoundaryBot_fig6_1234`,
  `Papers.arxiv_2305_05860.isBotKite_fig6_123`,
  `Papers.arxiv_2305_05860.isBotKite_fig6_12`,
  `Papers.arxiv_2305_05860.isBotKite_fig6_234`.
- `Papers.arxiv_2305_05860.isClosedTopCone_fig6_2_4_1`,
  `Papers.arxiv_2305_05860.isOpenTopCone_fig6_4_6_1`,
  `Papers.arxiv_2305_05860.isOpenTopCone_fig6_4_6_4`,
  `Papers.arxiv_2305_05860.isClosedBotCone_fig6_1_4_4`.
- `Papers.arxiv_2305_05860.bettiTop_fig6Bicomplex_zero_zero`,
  `Papers.arxiv_2305_05860.bettiBot_fig6Bicomplex_zero_zero`,
  `Papers.arxiv_2305_05860.crossBettiVector_fig6Bicomplex_zero_zero`.

## Source correspondence

- `tikz/SI_kites_cones.tex:68`: kites `[v^1_0, v^1_1, v^1_2]` to `v^2_1` and
  `[v^2_1, v^2_2, v^2_3, v^2_4]` to `v^1_6`, sub-kites `[v^2_1, v^2_2, v^2_3]`, `[v^2_1, v^2_2]`,
  `[v^2_2, v^2_3, v^2_4]`, closed/open cones `(v^1_2, v^1_4, v^2_1)`, `(v^1_4, v^1_6, v^2_1)`,
  `(v^1_4, v^1_6, v^2_4)`, `(v^2_1, v^2_4, v^1_4)`, and `\beta_{0,0} = (3, 1)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05860

/-! ### 1. Kites and sub-kites in `fig6Bicomplex` -/

section Fig6Kites

/-- `[v^1_0, v^1_1, v^1_2]` is a top kite from `V₁` to `v^2_1` (`tikz/SI_kites_cones.tex:68`). -/
theorem isTopKite_fig6_012 : IsTopKite fig6Bicomplex 1 [0, 1, 2] := by
  rw [isTopKite_iff]
  refine ⟨by simp, fun v hv ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      rw [mem_fig6Bicomplex_zero_zero_iff] <;> decide
  · have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi01 with rfl | rfl
    · refine ⟨by simp, ?_⟩
      exact (mem_fig6Bicomplex_cell_one_zero_iff.mpr (Or.inl rfl)).1
    · refine ⟨by simp, ?_⟩
      exact (mem_fig6Bicomplex_cell_one_zero_iff.mpr (Or.inr rfl)).1

/-- The boundary of the top kite `[v^1_0, v^1_1, v^1_2]` to `v^2_1` is `(v^1_0, v^1_2, v^2_1)`. -/
theorem kiteBoundaryTop_fig6_012 :
    kiteBoundaryTop isTopKite_fig6_012 = (0, 2, 1) := rfl

/-- `[v^2_1, v^2_2, v^2_3, v^2_4]` is a bottom kite from `V₂` to `v^1_6`
(`tikz/SI_kites_cones.tex:68`). -/
theorem isBotKite_fig6_1234 : IsBotKite fig6Bicomplex 6 [1, 2, 3, 4] := by
  rw [isBotKite_iff]
  refine ⟨by simp, fun v hv ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      rw [mem_fig6Bicomplex_zero_zero_iff] <;> decide
  · have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi012 with rfl | rfl | rfl
    · refine ⟨by simp, ?_⟩
      exact (mem_fig6Bicomplex_cell_zero_one_iff.mpr (Or.inl rfl)).1
    · refine ⟨by simp, ?_⟩
      exact (mem_fig6Bicomplex_cell_zero_one_iff.mpr (Or.inr (Or.inl rfl))).1
    · refine ⟨by simp, ?_⟩
      exact (mem_fig6Bicomplex_cell_zero_one_iff.mpr (Or.inr (Or.inr rfl))).1

/-- The boundary of the bottom kite `[v^2_1, v^2_2, v^2_3, v^2_4]` to `v^1_6` is
`(v^2_1, v^2_4, v^1_6)`. -/
theorem kiteBoundaryBot_fig6_1234 :
    kiteBoundaryBot isBotKite_fig6_1234 = (1, 4, 6) := rfl

/-- `[v^2_1, v^2_2, v^2_3]` is a bottom sub-kite to `v^1_6` (`tikz/SI_kites_cones.tex:68`). -/
theorem isBotKite_fig6_123 : IsBotKite fig6Bicomplex 6 [1, 2, 3] :=
  (isBotKite_fig6_1234.slice (r := 0) (q := 2) (by decide)).1

/-- `[v^2_1, v^2_2]` is a bottom sub-kite to `v^1_6` (`tikz/SI_kites_cones.tex:68`). -/
theorem isBotKite_fig6_12 : IsBotKite fig6Bicomplex 6 [1, 2] :=
  (isBotKite_fig6_1234.slice (r := 0) (q := 1) (by decide)).1

/-- `[v^2_2, v^2_3, v^2_4]` is a bottom sub-kite to `v^1_6` (`tikz/SI_kites_cones.tex:68`). -/
theorem isBotKite_fig6_234 : IsBotKite fig6Bicomplex 6 [2, 3, 4] :=
  (isBotKite_fig6_1234.slice (r := 1) (q := 2) (by decide)).1

end Fig6Kites

/-! ### 2. Closed and open cones in `fig6Bicomplex` -/

section Fig6Cones

private theorem fig6_topFiber1_adj_iff (x y : fig6Bicomplex.topNeighborSet 1) :
    (fig6Bicomplex.topFiberComplex 1).oneSkeleton.Adj x y ↔
      (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) ∨
        (x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
  constructor
  · rintro ⟨hne, _, hmem⟩
    have hmem' : ({x.1, y.1}, ({1} : Finset (Fin 5))) ∈ fig6Bicomplex := by
      simpa [Finset.map_insert] using hmem
    have hcard : ({x.1, y.1} : Finset (Fin 7)).card = 2 :=
      Finset.card_pair fun h ↦ hne (Subtype.ext h)
    have hcell := mem_fig6Bicomplex_cell_one_zero_iff.mp
      ⟨hmem', by simp [hcard], by simp⟩
    rcases hcell with h01 | h12
    · have h01' := congrArg Prod.fst h01
      dsimp only at h01'
      have hx : x.1 ∈ ({0, 1} : Finset (Fin 7)) := by rw [← h01']; simp
      have hy : y.1 ∈ ({0, 1} : Finset (Fin 7)) := by rw [← h01']; simp
      have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      rcases x with ⟨x, hx_mem⟩; rcases y with ⟨y, hy_mem⟩
      fin_cases x <;> fin_cases y <;> simp_all
    · have h12' := congrArg Prod.fst h12
      dsimp only at h12'
      have hx : x.1 ∈ ({1, 2} : Finset (Fin 7)) := by rw [← h12']; simp
      have hy : y.1 ∈ ({1, 2} : Finset (Fin 7)) := by rw [← h12']; simp
      have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      rcases x with ⟨x, hx_mem⟩; rcases y with ⟨y, hy_mem⟩
      fin_cases x <;> fin_cases y <;> simp_all
  · intro hcases
    have hne' : x.1 ≠ y.1 := by
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rw [hx, hy] <;> decide
    refine ⟨fun h ↦ hne' (congrArg Subtype.val h), Finset.insert_nonempty _ _, ?_⟩
    have hmem' : ({x.1, y.1}, ({1} : Finset (Fin 5))) ∈ fig6Bicomplex := by
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
        exact (mem_fig6Bicomplex_cell_one_zero_iff.mpr (Or.inl rfl)).1
      · rw [hx, hy, Finset.pair_comm]
        exact (mem_fig6Bicomplex_cell_one_zero_iff.mpr (Or.inl rfl)).1
      · rw [hx, hy]
        exact (mem_fig6Bicomplex_cell_one_zero_iff.mpr (Or.inr rfl)).1
      · rw [hx, hy, Finset.pair_comm]
        exact (mem_fig6Bicomplex_cell_one_zero_iff.mpr (Or.inr rfl)).1
    simpa [Finset.map_insert] using hmem'

private theorem fig6_topFiber4_not_adj (x y : fig6Bicomplex.topNeighborSet 4) :
    ¬ (fig6Bicomplex.topFiberComplex 4).oneSkeleton.Adj x y := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
  rintro ⟨hne, _, hmem⟩
  have hmem' : ({x.1, y.1}, ({4} : Finset (Fin 5))) ∈ fig6Bicomplex := by
    simpa [Finset.map_insert] using hmem
  have hcard : ({x.1, y.1} : Finset (Fin 7)).card = 2 :=
    Finset.card_pair fun h ↦ hne (Subtype.ext h)
  rcases mem_fig6Bicomplex_cell_one_zero_iff.mp ⟨hmem', by simp [hcard], by simp⟩ with h | h
  · exact absurd (Finset.singleton_injective (congrArg Prod.snd h)) (by decide)
  · exact absurd (Finset.singleton_injective (congrArg Prod.snd h)) (by decide)

private theorem fig6_botFiber4_not_adj (x y : fig6Bicomplex.botNeighborSet 4) :
    ¬ (fig6Bicomplex.botFiberComplex 4).oneSkeleton.Adj x y := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_botFiberComplex_iff]
  rintro ⟨hne, _, hmem⟩
  have hmem' : (({4} : Finset (Fin 7)), {x.1, y.1}) ∈ fig6Bicomplex := by
    simpa [Finset.map_insert] using hmem
  have hcard : ({x.1, y.1} : Finset (Fin 5)).card = 2 :=
    Finset.card_pair fun h ↦ hne (Subtype.ext h)
  rcases mem_fig6Bicomplex_cell_zero_one_iff.mp ⟨hmem', by simp, by simp [hcard]⟩ with h | h | h
  · exact absurd (Finset.singleton_injective (congrArg Prod.fst h)) (by decide)
  · exact absurd (Finset.singleton_injective (congrArg Prod.fst h)) (by decide)
  · exact absurd (Finset.singleton_injective (congrArg Prod.fst h)) (by decide)

private def fig6TopFiber1Class (x : fig6Bicomplex.topNeighborSet 1) : Fin 3 :=
  if x.1.1 ≤ 2 then 0 else if x.1 = 4 then 1 else 2

private theorem fig6TopFiber1Class_inv :
    ∀ x y : fig6Bicomplex.topNeighborSet 1,
      (fig6Bicomplex.topFiberComplex 1).oneSkeleton.Adj x y →
        fig6TopFiber1Class x = fig6TopFiber1Class y := by
  intro x y hadj
  rw [fig6_topFiber1_adj_iff] at hadj
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp [fig6TopFiber1Class, hx, hy]

private theorem fig6TopFiber1Class_walk {x y : fig6Bicomplex.topNeighborSet 1}
    (p : (fig6Bicomplex.topFiberComplex 1).oneSkeleton.Walk x y) :
    fig6TopFiber1Class x = fig6TopFiber1Class y := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (fig6TopFiber1Class_inv _ _ hadj).trans ih

/-- `(v^1_2, v^1_4, v^2_1)` is a closed top cone in `fig6Bicomplex`
(`tikz/SI_kites_cones.tex:68`). -/
theorem isClosedTopCone_fig6_2_4_1 : IsClosedTopCone fig6Bicomplex 2 4 1 := by
  refine ⟨?_, ?_⟩
  · rw [isTopCone_iff_not_reachable
      ((mem_fig6Bicomplex_zero_zero_iff 2 1).mpr (by decide))
      ((mem_fig6Bicomplex_zero_zero_iff 4 1).mpr (by decide))]
    intro ⟨p⟩
    have hcl := fig6TopFiber1Class_walk p
    simp [fig6TopFiber1Class] at hcl
  · have h23 : fig6Bicomplex.topGraph.Adj 2 3 := by rw [topGraph_fig6Bicomplex]; decide
    have h34 : fig6Bicomplex.topGraph.Adj 3 4 := by rw [topGraph_fig6Bicomplex]; decide
    exact h23.reachable.trans h34.reachable

private theorem fig6TopGraph_not_reachable_4_6 : ¬ fig6Bicomplex.topGraph.Reachable 4 6 := by
  intro ⟨p⟩
  have hcomp : ∀ {u v : Fin 7}, fig6Bicomplex.topGraph.Walk u v →
      (if u.1 ≤ 4 then (0 : Fin 2) else 1) = (if v.1 ≤ 4 then 0 else 1) := by
    intro u v q
    induction q with
    | nil => rfl
    | cons hadj _ ih =>
      rw [topGraph_fig6Bicomplex] at hadj
      have hstep : ∀ a b : Fin 7, fig6TopGraph.Adj a b →
          (if a.1 ≤ 4 then (0 : Fin 2) else 1) = (if b.1 ≤ 4 then 0 else 1) := by decide
      exact (hstep _ _ hadj).trans ih
  have h := hcomp p
  simp at h

/-- `(v^1_4, v^1_6, v^2_1)` is an open top cone in `fig6Bicomplex`
(`tikz/SI_kites_cones.tex:68`). -/
theorem isOpenTopCone_fig6_4_6_1 : IsOpenTopCone fig6Bicomplex 4 6 1 := by
  refine ⟨?_, fig6TopGraph_not_reachable_4_6⟩
  rw [isTopCone_iff_not_reachable
    ((mem_fig6Bicomplex_zero_zero_iff 4 1).mpr (by decide))
    ((mem_fig6Bicomplex_zero_zero_iff 6 1).mpr (by decide))]
  intro ⟨p⟩
  have hcl := fig6TopFiber1Class_walk p
  simp [fig6TopFiber1Class] at hcl

/-- `(v^1_4, v^1_6, v^2_4)` is an open top cone in `fig6Bicomplex`
(`tikz/SI_kites_cones.tex:68`). -/
theorem isOpenTopCone_fig6_4_6_4 : IsOpenTopCone fig6Bicomplex 4 6 4 := by
  refine ⟨?_, fig6TopGraph_not_reachable_4_6⟩
  rw [isTopCone_iff_not_reachable
    ((mem_fig6Bicomplex_zero_zero_iff 4 4).mpr (by decide))
    ((mem_fig6Bicomplex_zero_zero_iff 6 4).mpr (by decide))]
  intro ⟨p⟩
  cases p with
  | cons hadj _ => exact fig6_topFiber4_not_adj _ _ hadj

/-- `(v^2_1, v^2_4, v^1_4)` is a closed bottom cone in `fig6Bicomplex`
(`tikz/SI_kites_cones.tex:68`). -/
theorem isClosedBotCone_fig6_1_4_4 : IsClosedBotCone fig6Bicomplex 1 4 4 := by
  refine ⟨?_, ?_⟩
  · rw [isBotCone_iff_not_reachable
      ((mem_fig6Bicomplex_zero_zero_iff 4 1).mpr (by decide))
      ((mem_fig6Bicomplex_zero_zero_iff 4 4).mpr (by decide))]
    intro ⟨p⟩
    cases p with
    | cons hadj _ => exact fig6_botFiber4_not_adj _ _ hadj
  · have h12 : fig6Bicomplex.botGraph.Adj 1 2 := by rw [botGraph_fig6Bicomplex]; decide
    have h23 : fig6Bicomplex.botGraph.Adj 2 3 := by rw [botGraph_fig6Bicomplex]; decide
    have h34 : fig6Bicomplex.botGraph.Adj 3 4 := by rw [botGraph_fig6Bicomplex]; decide
    exact h12.reachable.trans (h23.reachable.trans h34.reachable)

end Fig6Cones

/-! ### 3. Exact `(0, 0)`-cross-Betti vector of `fig6Bicomplex` -/

section Fig6CrossBetti

private theorem subsingleton_of_eq_singleton {α : Type*} (P : α → Prop) (a : α)
    (h : ∀ x, P x → x = a) : Subsingleton {x : α // P x} :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ((h x hx).trans (h y hy).symm)⟩

private theorem fig6_topFiber0_isEmpty : IsEmpty (fig6Bicomplex.topNeighborSet 0) :=
  ⟨fun ⟨u, hu⟩ ↦ by
    have hm := (mem_fig6Bicomplex_zero_zero_iff u 0).mp (fig6Bicomplex.mem_topNeighborSet_iff.mp hu)
    have hdec : ∀ u : Fin 7, (u, 0) ∈ fig6CrossEdges → False := by decide
    exact hdec u hm⟩

private theorem fig6_topFiber2_subsingleton : Subsingleton (fig6Bicomplex.topNeighborSet 2) :=
  subsingleton_of_eq_singleton _ 6 fun u hu ↦ by
    have hx := (mem_fig6Bicomplex_zero_zero_iff u 2).mp (fig6Bicomplex.mem_topNeighborSet_iff.mp hu)
    have hdec : ∀ u : Fin 7, (u, 2) ∈ fig6CrossEdges → u = 6 := by decide
    exact hdec u hx

private theorem fig6_topFiber3_subsingleton : Subsingleton (fig6Bicomplex.topNeighborSet 3) :=
  subsingleton_of_eq_singleton _ 6 fun u hu ↦ by
    have hx := (mem_fig6Bicomplex_zero_zero_iff u 3).mp (fig6Bicomplex.mem_topNeighborSet_iff.mp hu)
    have hdec : ∀ u : Fin 7, (u, 3) ∈ fig6CrossEdges → u = 6 := by decide
    exact hdec u hx

private def fig6TopFiber1CompEquiv :
    (fig6Bicomplex.topFiberComplex 1).oneSkeleton.ConnectedComponent ≃ Fin 3 where
  toFun := SimpleGraph.ConnectedComponent.lift fig6TopFiber1Class
    (fun _ _ p _ ↦ fig6TopFiber1Class_walk p)
  invFun i :=
    let mk (u : Fin 7) (hu : (u, (1 : Fin 5)) ∈ fig6CrossEdges) :=
      (fig6Bicomplex.topFiberComplex 1).oneSkeleton.connectedComponentMk
        ⟨u, fig6Bicomplex.mem_topNeighborSet_iff.mpr ((mem_fig6Bicomplex_zero_zero_iff u 1).mpr hu)⟩
    if i = 0 then mk 0 (by decide) else if i = 1 then mk 4 (by decide) else mk 6 (by decide)
  left_inv := SimpleGraph.ConnectedComponent.ind fun ⟨u, hu⟩ ↦ by
    have hx := (mem_fig6Bicomplex_zero_zero_iff u 1).mp (fig6Bicomplex.mem_topNeighborSet_iff.mp hu)
    have h01 : (fig6Bicomplex.topFiberComplex 1).oneSkeleton.Adj
        ⟨0, fig6Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 0 1).mpr (by decide))⟩
        ⟨1, fig6Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 1 1).mpr (by decide))⟩ :=
      (fig6_topFiber1_adj_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    have h12 : (fig6Bicomplex.topFiberComplex 1).oneSkeleton.Adj
        ⟨1, fig6Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 1 1).mpr (by decide))⟩
        ⟨2, fig6Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 2 1).mpr (by decide))⟩ :=
      (fig6_topFiber1_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have mk01 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h01
    have mk12 := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h12
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases u <;> revert hx <;> intro hx <;>
      first | contradiction | simp [fig6TopFiber1Class, ← mk01, ← mk12]
  right_inv i := by
    fin_cases i <;> simp [fig6TopFiber1Class]

private def fig6TopFiber4CompEquiv :
    (fig6Bicomplex.topFiberComplex 4).oneSkeleton.ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun x : fig6Bicomplex.topNeighborSet 4 ↦ if x.1 = 4 then (0 : Fin 2) else 1)
    (fun _ _ p _ ↦ by
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (fig6_topFiber4_not_adj _ _))
  invFun i :=
    let mk (u : Fin 7) (hu : (u, (4 : Fin 5)) ∈ fig6CrossEdges) :=
      (fig6Bicomplex.topFiberComplex 4).oneSkeleton.connectedComponentMk
        ⟨u, fig6Bicomplex.mem_topNeighborSet_iff.mpr ((mem_fig6Bicomplex_zero_zero_iff u 4).mpr hu)⟩
    if i = 0 then mk 4 (by decide) else mk 6 (by decide)
  left_inv := SimpleGraph.ConnectedComponent.ind fun ⟨u, hu⟩ ↦ by
    have hx := (mem_fig6Bicomplex_zero_zero_iff u 4).mp (fig6Bicomplex.mem_topNeighborSet_iff.mp hu)
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases u <;> revert hx <;> intro hx <;>
      first | contradiction | simp
  right_inv i := by
    fin_cases i <;> simp

private theorem card_topFiber_comp_fig6 (v₂ : Fin 5) :
    Nat.card (fig6Bicomplex.topFiberComplex v₂).oneSkeleton.ConnectedComponent =
      if v₂ = 0 then 0 else if v₂ = 1 then 3 else if v₂ = 4 then 2 else 1 := by
  fin_cases v₂
  · have : IsEmpty (fig6Bicomplex.topNeighborSet 0) := fig6_topFiber0_isEmpty
    have : IsEmpty (fig6Bicomplex.topFiberComplex 0).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp
  · simpa using (Nat.card_congr fig6TopFiber1CompEquiv).trans (Nat.card_fin 3)
  · have : Subsingleton (fig6Bicomplex.topNeighborSet 2) := fig6_topFiber2_subsingleton
    have : Unique (fig6Bicomplex.topNeighborSet 2) :=
      { default := ⟨6, fig6Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 6 2).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig6Bicomplex.topFiberComplex 2).oneSkeleton.ConnectedComponent :=
      { default := (fig6Bicomplex.topFiberComplex 2).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by
          rw [Subsingleton.elim x default] }
    simp
  · have : Subsingleton (fig6Bicomplex.topNeighborSet 3) := fig6_topFiber3_subsingleton
    have : Unique (fig6Bicomplex.topNeighborSet 3) :=
      { default := ⟨6, fig6Bicomplex.mem_topNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 6 3).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig6Bicomplex.topFiberComplex 3).oneSkeleton.ConnectedComponent :=
      { default := (fig6Bicomplex.topFiberComplex 3).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by
          rw [Subsingleton.elim x default] }
    simp
  · simpa using (Nat.card_congr fig6TopFiber4CompEquiv).trans (Nat.card_fin 2)

private def fig6BotFiber4CompEquiv :
    (fig6Bicomplex.botFiberComplex 4).oneSkeleton.ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun x : fig6Bicomplex.botNeighborSet 4 ↦ if x.1 = 1 then (0 : Fin 2) else 1)
    (fun _ _ p _ ↦ by
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (fig6_botFiber4_not_adj _ _))
  invFun i :=
    let mk (v : Fin 5) (hv : ((4 : Fin 7), v) ∈ fig6CrossEdges) :=
      (fig6Bicomplex.botFiberComplex 4).oneSkeleton.connectedComponentMk
        ⟨v, fig6Bicomplex.mem_botNeighborSet_iff.mpr ((mem_fig6Bicomplex_zero_zero_iff 4 v).mpr hv)⟩
    if i = 0 then mk 1 (by decide) else mk 4 (by decide)
  left_inv := SimpleGraph.ConnectedComponent.ind fun ⟨v, hv⟩ ↦ by
    have hx := (mem_fig6Bicomplex_zero_zero_iff 4 v).mp (fig6Bicomplex.mem_botNeighborSet_iff.mp hv)
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    fin_cases v <;> revert hx <;> intro hx <;>
      first | contradiction | simp
  right_inv i := by
    fin_cases i <;> simp

private theorem card_botFiber_comp_fig6 (v₁ : Fin 7) :
    Nat.card (fig6Bicomplex.botFiberComplex v₁).oneSkeleton.ConnectedComponent =
      if v₁ = 3 ∨ v₁ = 5 then 0 else if v₁ = 4 then 2 else 1 := by
  fin_cases v₁
  · have : Subsingleton (fig6Bicomplex.botNeighborSet 0) :=
      subsingleton_of_eq_singleton _ 1 fun u hu ↦ by
        have hx := (mem_fig6Bicomplex_zero_zero_iff 0 u).mp
          (fig6Bicomplex.mem_botNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 5, (0, u) ∈ fig6CrossEdges → u = 1 := by decide
        exact hdec u hx
    have : Unique (fig6Bicomplex.botNeighborSet 0) :=
      { default := ⟨1, fig6Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 0 1).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig6Bicomplex.botFiberComplex 0).oneSkeleton.ConnectedComponent :=
      { default := (fig6Bicomplex.botFiberComplex 0).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp
  · have : Subsingleton (fig6Bicomplex.botNeighborSet 1) :=
      subsingleton_of_eq_singleton _ 1 fun u hu ↦ by
        have hx := (mem_fig6Bicomplex_zero_zero_iff 1 u).mp
          (fig6Bicomplex.mem_botNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 5, (1, u) ∈ fig6CrossEdges → u = 1 := by decide
        exact hdec u hx
    have : Unique (fig6Bicomplex.botNeighborSet 1) :=
      { default := ⟨1, fig6Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 1 1).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig6Bicomplex.botFiberComplex 1).oneSkeleton.ConnectedComponent :=
      { default := (fig6Bicomplex.botFiberComplex 1).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp
  · have : Subsingleton (fig6Bicomplex.botNeighborSet 2) :=
      subsingleton_of_eq_singleton _ 1 fun u hu ↦ by
        have hx := (mem_fig6Bicomplex_zero_zero_iff 2 u).mp
          (fig6Bicomplex.mem_botNeighborSet_iff.mp hu)
        have hdec : ∀ u : Fin 5, (2, u) ∈ fig6CrossEdges → u = 1 := by decide
        exact hdec u hx
    have : Unique (fig6Bicomplex.botNeighborSet 2) :=
      { default := ⟨1, fig6Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 2 1).mpr (by decide))⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have : Unique (fig6Bicomplex.botFiberComplex 2).oneSkeleton.ConnectedComponent :=
      { default := (fig6Bicomplex.botFiberComplex 2).oneSkeleton.connectedComponentMk default
        uniq := SimpleGraph.ConnectedComponent.ind fun x ↦ by rw [Subsingleton.elim x default] }
    simp
  · have : IsEmpty (fig6Bicomplex.botNeighborSet 3) := ⟨fun ⟨v, hv⟩ ↦ by
      have hm := (mem_fig6Bicomplex_zero_zero_iff 3 v).mp
        (fig6Bicomplex.mem_botNeighborSet_iff.mp hv)
      have hdec : ∀ v : Fin 5, (3, v) ∈ fig6CrossEdges → False := by decide
      exact hdec v hm⟩
    have : IsEmpty (fig6Bicomplex.botFiberComplex 3).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp
  · simpa using (Nat.card_congr fig6BotFiber4CompEquiv).trans (Nat.card_fin 2)
  · have : IsEmpty (fig6Bicomplex.botNeighborSet 5) := ⟨fun ⟨v, hv⟩ ↦ by
      have hm := (mem_fig6Bicomplex_zero_zero_iff 5 v).mp
        (fig6Bicomplex.mem_botNeighborSet_iff.mp hv)
      have hdec : ∀ v : Fin 5, (5, v) ∈ fig6CrossEdges → False := by decide
      exact hdec v hm⟩
    have : IsEmpty (fig6Bicomplex.botFiberComplex 5).oneSkeleton.ConnectedComponent :=
      ⟨SimpleGraph.ConnectedComponent.ind fun x ↦ IsEmpty.false x⟩
    simp
  · have hconn : (fig6Bicomplex.botFiberComplex 6).oneSkeleton.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      let x1 : fig6Bicomplex.botNeighborSet 6 :=
        ⟨1, fig6Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 6 1).mpr (by decide))⟩
      let x2 : fig6Bicomplex.botNeighborSet 6 :=
        ⟨2, fig6Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 6 2).mpr (by decide))⟩
      let x3 : fig6Bicomplex.botNeighborSet 6 :=
        ⟨3, fig6Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 6 3).mpr (by decide))⟩
      let x4 : fig6Bicomplex.botNeighborSet 6 :=
        ⟨4, fig6Bicomplex.mem_botNeighborSet_iff.mpr
          ((mem_fig6Bicomplex_zero_zero_iff 6 4).mpr (by decide))⟩
      have hadj12 : (fig6Bicomplex.botFiberComplex 6).oneSkeleton.Adj x1 x2 := by
        rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_botFiberComplex_iff]
        refine ⟨by decide, Finset.insert_nonempty _ _, ?_⟩
        simpa [Finset.map_insert] using (mem_fig6Bicomplex_cell_zero_one_iff.mpr (Or.inl rfl)).1
      have hadj23 : (fig6Bicomplex.botFiberComplex 6).oneSkeleton.Adj x2 x3 := by
        rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_botFiberComplex_iff]
        refine ⟨by decide, Finset.insert_nonempty _ _, ?_⟩
        simpa [Finset.map_insert] using
          (mem_fig6Bicomplex_cell_zero_one_iff.mpr (Or.inr (Or.inl rfl))).1
      have hadj34 : (fig6Bicomplex.botFiberComplex 6).oneSkeleton.Adj x3 x4 := by
        rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_botFiberComplex_iff]
        refine ⟨by decide, Finset.insert_nonempty _ _, ?_⟩
        simpa [Finset.map_insert] using
          (mem_fig6Bicomplex_cell_zero_one_iff.mpr (Or.inr (Or.inr rfl))).1
      refine ⟨x1, fun ⟨v, hv⟩ ↦ ?_⟩
      have hy := (mem_fig6Bicomplex_zero_zero_iff 6 v).mp
        (fig6Bicomplex.mem_botNeighborSet_iff.mp hv)
      fin_cases v <;> revert hy <;> intro hy
      · contradiction
      · exact SimpleGraph.Reachable.refl _
      · exact hadj12.reachable
      · exact hadj12.reachable.trans hadj23.reachable
      · exact hadj12.reachable.trans (hadj23.reachable.trans hadj34.reachable)
    have h1 := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
    simpa using h1

/-- Top `(0, 0)`-cross-Betti number of `fig6Bicomplex` is `3`. -/
theorem bettiTop_fig6Bicomplex_zero_zero : bettiTop fig6Bicomplex ℝ 0 0 = 3 := by
  rw [bettiTop_zero_zero_eq_sum_fiber, Fin.sum_univ_five]
  simp only [card_topFiber_comp_fig6]
  decide

/-- Bottom `(0, 0)`-cross-Betti number of `fig6Bicomplex` is `1`. -/
theorem bettiBot_fig6Bicomplex_zero_zero : bettiBot fig6Bicomplex ℝ 0 0 = 1 := by
  rw [bettiBot_zero_zero_eq_sum_fiber, Fin.sum_univ_seven]
  simp only [card_botFiber_comp_fig6]
  decide

/-- The `(0, 0)`-cross-Betti vector of `fig6Bicomplex` is `(3, 1)`
(`tikz/SI_kites_cones.tex:68`). -/
theorem crossBettiVector_fig6Bicomplex_zero_zero :
    crossBettiVector fig6Bicomplex ℝ 0 0 = (3, 1) := by
  rw [crossBettiVector_def, bettiTop_fig6Bicomplex_zero_zero, bettiBot_fig6Bicomplex_zero_zero]

end Fig6CrossBetti

end Papers.arxiv_2305_05860

end
