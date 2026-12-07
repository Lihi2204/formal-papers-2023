module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Kostitsyna, Tim Ophelders, Irene
   Parada, Tom Peters, Willem Sonke, Bettina Speckmann, "Optimal In-Place Compaction of Sliding
   Cubes", arXiv:2312.15096, https://arxiv.org/abs/2312.15096. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15096.LowHighComponents

import Mathlib.Tactic

/-!
# Counterexample to Literal Operation (h) (`enum:pillar_i`, `main.tex:517-519`)

This module formalizes:
1. Reusable path-cut (`not_isConnected_of_rank_gap`) and list-connectivity helpers shared with
   `Refutations.lean` and `RefuteLemma12.lean`.
2. Operation (h) (`enum:pillar_i`, `main.tex:517-519`):
   * `opHCounterexample`: 7-cube minimal clear-low witness configuration.
   * `opHStrictCounterexample`: an 83-cube valid configuration admitting none of operations (a)–(g)
     under either `configPotential` or `repairedConfigPotential` where the literal disjunctive
     choice rule $e_x < x \lor e_y < y$ selects $e = (4, 9, 0)$, strictly increasing both
     potentials (`counterexample_operationH_literal_increases_potential`).

## Main definitions

* `opHCounterexample`: 7-cube minimal clear-low witness configuration.
* `opHStrictCounterexample`: 83-cube valid configuration admitting none of operations (a)–(g) and
  witnessing that literal Operation (h) strictly increases both $\Pi_\C$ and $\widetilde{\Pi}_\C$.

## Main results

* `isConnected_of_list_decide`, `simpleGraph_dist_pos_of_ne`, `simpleGraph_dist_ne_one_of_not_adj`,
  `not_isConnected_of_rank_gap`: reusable graph connectivity and path-cut lemmas.
* `counterexample_operationH_literal_increases_potential`: literal $e_x < x \lor e_y < y$ choice in
  Operation (h) increases both potentials even when no operations (a)–(g) apply.
-/

namespace Papers.arxiv_2312_15096

public section

/-! ### Reusable path-cut and horizontal-slide helpers -/

/-- Decidable connectivity check for a concrete nonempty path list of grid-adjacent cubes. -/
theorem isConnected_of_list_decide {L : List Coord} (hne : L ≠ [])
    (hadj : (List.finRange (L.length - 1)).all fun i ↦
      let a := L[i.1]'(by omega)
      let b := L[i.1 + 1]'(by omega)
      decide (|a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2| = 1)) :
    IsConnected L.toFinset := by
  refine isConnected_of_list_adj hne fun i hi ↦ ?_
  rw [gridAdj_iff]
  exact of_decide_eq_true (List.all_eq_true.mp hadj ⟨i, by omega⟩ (List.mem_finRange _))

/-- Distinct vertices in a connected `SimpleGraph` have positive shortest-path distance. -/
theorem simpleGraph_dist_pos_of_ne {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hne : u ≠ v) : 0 < G.dist u v := by
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u v
  cases w with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hw; omega

/-- Non-adjacent vertices in a connected `SimpleGraph` cannot have distance `1`. -/
theorem simpleGraph_dist_ne_one_of_not_adj {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hnadj : ¬ G.Adj u v) : G.dist u v ≠ 1 := by
  intro h1
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u v
  rw [h1] at hw
  cases w with
  | nil => simp at hw
  | cons hadj w' =>
    cases w' with
    | nil => exact hnadj hadj
    | cons _ _ => simp at hw

/-- If `idx : Coord → ℕ` changes by at most `1` along every grid edge in `S`, and `k` separates
`idx a < k < idx b` with no element of `S` having `idx = k`, then `S` is disconnected. -/
theorem not_isConnected_of_rank_gap {S : Finset Coord} (idx : Coord → ℕ) {k : ℕ}
    {a b : Coord} (ha : a ∈ S) (hb : b ∈ S) (hak : idx a < k) (hkb : k < idx b)
    (hgap : ∀ c ∈ S, idx c ≠ k)
    (hstep : ∀ u ∈ S, ∀ v ∈ S, gridAdj u v → idx u ≤ idx v + 1 ∧ idx v ≤ idx u + 1) :
    ¬ IsConnected S := by
  let A := S.filter fun c ↦ idx c < k
  let B := S.filter fun c ↦ k < idx c
  refine not_isConnected_of_partition (A := A) (B := B) ?_ ⟨a, Finset.mem_filter.mpr ⟨ha, hak⟩⟩
    ⟨b, Finset.mem_filter.mpr ⟨hb, hkb⟩⟩ ?_ ?_
  · ext c
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hc
      rcases lt_or_gt_of_ne (hgap c hc) with hlt | hgt
      · exact Or.inl ⟨hc, hlt⟩
      · exact Or.inr ⟨hc, hgt⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  · rw [Finset.disjoint_left]
    intro c hcA hcB
    have h1 := (Finset.mem_filter.mp hcA).2
    have h2 := (Finset.mem_filter.mp hcB).2
    omega
  · rw [setsAdj_iff]
    rintro ⟨u, huA, v, hvB, huv⟩
    obtain ⟨huS, huLt⟩ := Finset.mem_filter.mp huA
    obtain ⟨hvS, hvGt⟩ := Finset.mem_filter.mp hvB
    have hs := hstep u huS v hvS huv
    omega

/-! ### Minimal 7-cube witness and 83-cube strict counterexample for Operation (h) -/

/-- A 7-cube valid configuration serving as a minimal joint-hypothesis witness for
`operationH_repaired_move` (`enum:pillar_i`, `main.tex:517-519`). -/
def opHCounterexample : Finset Coord :=
  {(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (2, 1, 1), (2, 0, 1), (2, 0, 0)}

/-- Cardinality, origin membership, and non-cutness of `(2, 0, 0)` in `opHCounterexample`. -/
theorem opHCounterexample_card_origin_erase :
    opHCounterexample.card = 7 ∧ (0, 0, 0) ∈ opHCounterexample ∧
    IsConnected (opHCounterexample.erase (2, 0, 0)) := by
  refine ⟨by decide, by decide, ?_⟩
  have heq : opHCounterexample.erase (2, 0, 0) =
      ([(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (2, 1, 1), (2, 0, 1)] : List Coord).toFinset
    := by decide
  rw [heq]
  exact isConnected_of_list_decide (by decide) (by decide)

/-- Clear-low and full-neighborhood witness properties on `opHCounterexample`. -/
theorem opHCounterexample_clear_low_props :
    let C := opHCounterexample
    let P : Subpillar := ⟨2, 0, 1, 1, le_rfl⟩
    IsValidConfig C ∧
    ∃ (R L : LowComp C), IsRoot C R ∧ IsClearLow C R L ∧ IsClearingSubpillar C L P ∧
      (2, 0, 0) ∈ lowCompCubes C L ∧
      (∀ q : Coord, InClearingNeighborhood C P q → q ∈ C) := by
  dsimp only
  let C := opHCounterexample
  let P : Subpillar := ⟨2, 0, 1, 1, le_rfl⟩
  have hC_list : C = ([(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (2, 1, 1), (2, 0, 1),
      (2, 0, 0)] : List Coord).toFinset := by decide
  have hconn : IsConnected C := by
    rw [hC_list]; exact isConnected_of_list_decide (by decide) (by decide)
  have hval : IsValidConfig C :=
    isValidConfig_iff.mpr ⟨hconn, by decide, isNonneg_iff.mpr (by decide)⟩
  have hlow_eq : lowCubes C = {(0, 0, 0), (2, 0, 0)} := by
    ext c; rw [mem_lowCubes]; constructor
    · rintro ⟨hc, hz⟩
      exact (by decide : ∀ x ∈ C, x.2.2 = 0 →
        x ∈ ({(0, 0, 0), (2, 0, 0)} : Finset Coord)) c hc hz
    · intro hc
      exact (by decide : ∀ x ∈ ({(0, 0, 0), (2, 0, 0)} : Finset Coord),
        x ∈ C ∧ x.2.2 = 0) c hc
  have h000_low : (0, 0, 0) ∈ lowCubes C := by rw [hlow_eq]; decide
  have h200_low : (2, 0, 0) ∈ lowCubes C := by rw [hlow_eq]; decide
  let R : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(0, 0, 0), h000_low⟩
  let L : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(2, 0, 0), h200_low⟩
  have hR_ne_L : L ≠ R := by
    intro heq
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases w with
    | @cons _ v _ hadj _ =>
      have hv : v.1 ∈ ({(0, 0, 0), (2, 0, 0)} : Finset Coord) := hlow_eq ▸ v.2
      have hga := (gridAdj_iff _ _).mp ((configGraph_adj _ _).mp hadj)
      exact (by decide : ∀ x ∈ ({(0, 0, 0), (2, 0, 0)} : Finset Coord),
        |(2 : ℤ) - x.1| + |(0 : ℤ) - x.2.1| + |(0 : ℤ) - x.2.2| ≠ 1) v.1 hv hga
  have hL_cubes : lowCompCubes C L = {(2, 0, 0)} := by
    ext c; rw [mem_lowCompCubes_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hcomp⟩
      have hc' : c ∈ ({(0, 0, 0), (2, 0, 0)} : Finset Coord) := hlow_eq ▸ hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exfalso; exact hR_ne_L hcomp.symm
      · rfl
    · rintro rfl; exact ⟨h200_low, rfl⟩
  have hCL_eq : C \ lowCompCubes C L =
      ([(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (2, 1, 1), (2, 0, 1)] : List Coord).toFinset :=
    by rw [hL_cubes]; decide
  have hCL_conn : IsConnected (C \ lowCompCubes C L) := by
    rw [hCL_eq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hP_cubes : P.cubes = {(2, 0, 1)} := by
    ext ⟨cx, cy, cz⟩; rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
    simp only [Prod.mk.injEq]
    change cx = 2 ∧ cy = 0 ∧ 1 ≤ cz ∧ cz ≤ 1 ↔ _
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by omega⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega, by omega⟩⟩
  have hCLP_eq : (C \ lowCompCubes C L) \ P.cubes =
      ([(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (2, 1, 1)] : List Coord).toFinset := by
    rw [hCL_eq, hP_cubes]; decide
  have hCLP_conn : IsConnected ((C \ lowCompCubes C L) \ P.cubes) := by
    rw [hCLP_eq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hP_clear : IsClearingSubpillar C L P := by
    refine isClearingPillar_iff.mpr ⟨isPillar_iff.mpr ⟨?_, ?_, ?_⟩,
      isNonCutSet_iff.mpr (Or.inr hCLP_conn), setsAdj_iff.mpr ⟨(2, 0, 0),
        by rw [hL_cubes]; simp, (2, 0, 1), by rw [hP_cubes]; simp,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
    · rw [hP_cubes, hCL_eq]; decide
    · rw [hCL_eq]; dsimp [P]; decide
    · rw [hCL_eq]; dsimp [P]; decide
  have hC_box : ∀ a ∈ C, 0 ≤ a.1 ∧ a.1 ≤ 2 ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 1 ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 1 := by
    decide
  have hbb_le : ∀ q : Coord, InBoundingBox C q →
      0 ≤ q.1 ∧ q.1 ≤ 2 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := by
    intro q hbb
    obtain ⟨⟨a₁, ha₁, h1⟩, ⟨a₂, ha₂, h2⟩, ⟨a₃, ha₃, h3⟩, ⟨a₄, ha₄, h4⟩,
      ⟨a₅, ha₅, h5⟩, ⟨a₆, ha₆, h6⟩⟩ := inBoundingBox_iff.mp hbb
    have b₁ := hC_box a₁ ha₁; have b₂ := hC_box a₂ ha₂; have b₃ := hC_box a₃ ha₃
    have b₄ := hC_box a₄ ha₄; have b₅ := hC_box a₅ ha₅; have b₆ := hC_box a₆ ha₆
    omega
  have hallN : ∀ q : Coord, InClearingNeighborhood C P q → q ∈ C := by
    intro ⟨qx, qy, qz⟩ hN
    obtain ⟨hqz, _, ⟨p, hpP, hqp⟩, hbb⟩ := inClearingNeighborhood_iff.mp hN
    rw [hP_cubes, Finset.mem_singleton] at hpP; subst hpP
    have hbounds := hbb_le (qx, qy, qz) hbb
    dsimp only at hqz hbounds
    rcases gridAdj_cases (gridAdj_symm hqp) with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> try omega
    · have : (qx, qy, qz) = (1, 0, 1) := by ext <;> dsimp <;> omega
      rw [this]; decide
    · have : (qx, qy, qz) = (2, 1, 1) := by ext <;> dsimp <;> omega
      rw [this]; decide
  exact ⟨hval, R, L, isRoot_iff.mpr (fun _ ↦ mem_lowCompCubes_iff.mpr ⟨h000_low, rfl⟩),
    isClearLow_iff.mpr ⟨hCL_conn, hR_ne_L, P, hP_clear⟩, hP_clear,
    by rw [hL_cubes]; simp, hallN⟩

private def opHS_R_list : List Coord :=
  [(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0), (0, 5, 0), (0, 6, 0), (0, 7, 0),
   (1, 7, 0), (2, 7, 0), (3, 7, 0), (4, 7, 0), (5, 7, 0), (6, 7, 0), (6, 6, 0), (6, 5, 0),
   (6, 4, 0), (6, 3, 0)]

private def opHS_L_list : List Coord :=
  [(2, 1, 0), (2, 2, 0), (3, 2, 0), (4, 0, 0), (4, 2, 0), (5, 0, 0), (5, 1, 0), (5, 2, 0),
   (6, 0, 0), (6, 1, 0), (7, 0, 0)]

private def opHS_H_base_list : List Coord :=
  [(5, 0, 1), (4, 0, 1), (4, 1, 1), (5, 1, 1), (6, 0, 1), (6, 1, 1), (6, 2, 1), (6, 3, 1)]

private def opHS_601_list : List Coord :=
  [(8, 2, 0), (8, 1, 0), (8, 1, 1), (8, 1, 2), (8, 0, 2), (7, 0, 2), (6, 0, 2)]

private def opHS_411_list : List Coord :=
  [(3, 5, 0), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 3, 2), (3, 2, 2), (3, 1, 2), (3, 1, 1)]

private def opHS_401_list : List Coord :=
  [(9, 5, 0), (9, 4, 0), (9, 4, 1), (9, 4, 2), (9, 4, 3), (9, 4, 4), (9, 3, 4), (9, 2, 4),
   (9, 1, 4), (9, 0, 4), (8, 0, 4), (7, 0, 4), (6, 0, 4), (5, 0, 4), (4, 0, 4), (4, 0, 3),
   (4, 0, 2)]

private def opHS_511_list : List Coord :=
  [(6, 9, 0), (5, 9, 0), (5, 9, 1), (5, 9, 2), (5, 9, 3), (5, 8, 3), (5, 7, 3), (5, 6, 3),
   (5, 5, 3), (5, 4, 3), (5, 3, 3), (5, 2, 3), (5, 1, 3), (5, 1, 2)]

private def opHS_list : List Coord :=
  opHS_R_list ++ opHS_L_list ++ opHS_H_base_list ++ opHS_601_list ++
    opHS_411_list ++ opHS_401_list ++ opHS_511_list

/-- An 83-cube valid configuration admitting none of operations (a)–(g) where the literal
disjunctive condition $e_x < x \lor e_y < y$ in Operation (h) (`enum:pillar_i`, `main.tex:517-519`)
selects $e = (4, 9, 0)$ for $(x, y, 0) = (5, 0, 0)$, strictly increasing both `configPotential` and
`repairedConfigPotential`. -/
def opHStrictCounterexample : Finset Coord := opHS_list.toFinset

private theorem mem_opHS_iff (c : Coord) :
    c ∈ opHStrictCounterexample ↔ opHS_list.contains c = true := by
  rw [opHStrictCounterexample, List.mem_toFinset, List.contains_iff_mem]

private theorem forall_mem_opHS (p : Coord → Bool)
    (h : opHS_list.all p = true) : ∀ c ∈ opHStrictCounterexample, p c = true := by
  intro c hc
  exact List.all_eq_true.mp h c ((List.contains_iff_mem).mp ((mem_opHS_iff c).mp hc))

/-- Rank-gap cut criterion along an injective arm list `lst` inside `C`. -/
private theorem arm_cut_of_rank_list {C S : Finset Coord} (lst : List Coord) (_hnodup : lst.Nodup)
    {a b c : Coord} (haC : a ∈ C) (hbC : b ∈ C) (haS : a ∉ S) (hbS : b ∉ S)
    (hcS : c ∈ S) (hcLst : c ∈ lst) (haLst : a ∈ lst) (ha0 : lst.idxOf a = 0)
    (hbNot : b ∉ lst) (hcNe : c ≠ a)
    (hstep : ∀ u ∈ C, ∀ v ∈ C, |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1 →
      lst.idxOf u ≤ lst.idxOf v + 1 ∧ lst.idxOf v ≤ lst.idxOf u + 1) :
    ¬ IsConnected (C \ S) := by
  have hk_lt : lst.idxOf c < lst.length := List.idxOf_lt_length_iff.mpr hcLst
  have hk_pos : 0 < lst.idxOf c := by
    by_contra h0
    have heq : lst.idxOf c = 0 := by omega
    have hget := List.getElem_idxOf hk_lt
    have ha_lt : lst.idxOf a < lst.length := List.idxOf_lt_length_iff.mpr haLst
    have hgeta := List.getElem_idxOf ha_lt
    have hget0 : lst[0]'(heq ▸ hk_lt) = c := by simpa [heq] using hget
    have hgeta0 : lst[0]'(ha0 ▸ ha_lt) = a := by simpa [ha0] using hgeta
    exact hcNe (hget0.symm.trans hgeta0)
  have hidx_b : lst.idxOf b = lst.length := List.idxOf_eq_length_iff.mpr hbNot
  refine not_isConnected_of_rank_gap lst.idxOf (k := lst.idxOf c)
    (Finset.mem_sdiff.mpr ⟨haC, haS⟩) (Finset.mem_sdiff.mpr ⟨hbC, hbS⟩)
    (ha0 ▸ hk_pos) (hidx_b ▸ hk_lt) ?_ ?_
  · intro x hx heq
    obtain ⟨_, hxS⟩ := Finset.mem_sdiff.mp hx
    have hx_lt : lst.idxOf x < lst.length := heq ▸ hk_lt
    have h1 : lst[lst.idxOf c]'hk_lt = c := List.getElem_idxOf hk_lt
    have h2 : lst[lst.idxOf x]'hx_lt = x := List.getElem_idxOf hx_lt
    have heq' : x = c := h2.symm.trans (by simp only [heq]; exact h1)
    exact hxS (heq' ▸ hcS)
  · intro u hu v hv huv
    exact hstep u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 ((gridAdj_iff u v).mp huv)

private def gridAdjBool (u v : Coord) : Bool :=
  (|u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| == (1 : ℤ))

private theorem gridAdjBool_eq_true (u v : Coord) :
    gridAdjBool u v = true ↔ gridAdj u v := by
  simp [gridAdjBool, gridAdj_iff]

private def wEval (c : Coord) : ℤ :=
  if 1 < c.2.2 then 5 else if c.2.2 = 1 then 4 else if 1 < c.2.1 then 3 else
    if c.2.1 = 1 then 2 else 1

private def pot1Eval (c : Coord) : ℤ := wEval c * (c.1 + 2 * c.2.1 + 4 * c.2.2)

private def pot2Eval (c : Coord) : ℤ := wEval c * (c.1 + 3 * c.2.1 + 9 * c.2.2)

private theorem cubePotential_eq_pot1Eval (c : Coord) : cubePotential c = pot1Eval c := by
  rw [cubePotential_eq, cubeWeight_eval]; rfl

private theorem repairedCubePotential_eq_pot2Eval (c : Coord) :
    repairedCubePotential c = pot2Eval c := by
  rw [repairedCubePotential_eq, cubeWeight_eval]; rfl

private def dirs6 : List Coord :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

private def addCoord (c d : Coord) : Coord :=
  (c.1 + d.1, c.2.1 + d.2.1, c.2.2 + d.2.2)

private theorem exists_dirs6_of_gridAdj {c a : Coord} (h : gridAdj c a) :
    ∃ d ∈ dirs6, addCoord c d = a := by
  rcases gridAdj_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1, 0, 0), by simp [dirs6], by ext <;> dsimp [addCoord] <;> omega⟩
  · exact ⟨(-1, 0, 0), by simp [dirs6], by ext <;> dsimp [addCoord] <;> omega⟩
  · exact ⟨(0, 1, 0), by simp [dirs6], by ext <;> dsimp [addCoord] <;> omega⟩
  · exact ⟨(0, -1, 0), by simp [dirs6], by ext <;> dsimp [addCoord] <;> omega⟩
  · exact ⟨(0, 0, 1), by simp [dirs6], by ext <;> dsimp [addCoord] <;> omega⟩
  · exact ⟨(0, 0, -1), by simp [dirs6], by ext <;> dsimp [addCoord] <;> omega⟩

/-- Decidable `Bool` necessary geometric condition for a valid nonnegative move on `lst`. -/
private def canMoveBool (lst : List Coord) (c c' : Coord) : Bool :=
  lst.contains c && !lst.contains c' &&
  (0 ≤ c'.1 && 0 ≤ c'.2.1 && 0 ≤ c'.2.2) &&
  (|c'.1 - c.1| ≤ 1 && |c'.2.1 - c.2.1| ≤ 1 && |c'.2.2 - c.2.2| ≤ 1) &&
  ((gridAdjBool c c' &&
      dirs6.any fun d1 ↦
        let a := addCoord c d1
        lst.contains a &&
          dirs6.any fun d2 ↦
            let b := addCoord c' d2
            lst.contains b && b != c && gridAdjBool a b) ||
    (dirs6.any fun d1 ↦
      let a := addCoord c d1
      lst.contains a && gridAdjBool a c'))

private theorem canMoveBool_of_isMove {c c' : Coord}
    (hm : IsMove opHStrictCounterexample c c')
    (hnn' : IsNonneg (applyMove opHStrictCounterexample c c')) :
    canMoveBool opHS_list c c' = true := by
  obtain ⟨hcC, hc'C⟩ := hm.mem_and_notMem
  have hc'nn := hnn'.mem (mem_applyMove.mpr (Or.inl rfl))
  have hdiff := hm.coord_diff_le_one
  have hcL : opHS_list.contains c = true := (mem_opHS_iff c).mp hcC
  have hc'L : opHS_list.contains c' = false := Bool.eq_false_iff.mpr fun h ↦
    hc'C ((mem_opHS_iff c').mpr h)
  have hgeom :
      ((gridAdjBool c c' &&
        dirs6.any fun d1 ↦
          let a := addCoord c d1
          opHS_list.contains a &&
            dirs6.any fun d2 ↦
              let b := addCoord c' d2
              opHS_list.contains b && b != c && gridAdjBool a b) ||
      (dirs6.any fun d1 ↦
        let a := addCoord c d1
        opHS_list.contains a && gridAdjBool a c')) = true := by
    rcases (isMove_iff.mp hm).1 with hs | hc
    · obtain ⟨_, _, a, b, hcyc, haC, hbC⟩ := isSlide_iff.mp hs
      obtain ⟨hnecb, _, hcc', hc'b, hba, hac⟩ := (isFourCycle_iff _ _ _ _).mp hcyc
      obtain ⟨d1, hd1, rfl⟩ := exists_dirs6_of_gridAdj (gridAdj_symm hac)
      obtain ⟨d2, hd2, rfl⟩ := exists_dirs6_of_gridAdj hc'b
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, bne_iff_ne]
      left
      refine ⟨(gridAdjBool_eq_true _ _).mpr hcc', d1, hd1, (mem_opHS_iff _).mp haC,
        d2, hd2, ⟨(mem_opHS_iff _).mp hbC, hnecb.symm⟩,
        (gridAdjBool_eq_true _ _).mpr (gridAdj_symm hba)⟩
    · obtain ⟨_, _, a, b, hcyc, haC, _⟩ := isConvexTransition_iff.mp hc
      obtain ⟨_, _, hca, hac', _, _⟩ := (isFourCycle_iff _ _ _ _).mp hcyc
      obtain ⟨d1, hd1, rfl⟩ := exists_dirs6_of_gridAdj hca
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      right
      exact ⟨d1, hd1, (mem_opHS_iff _).mp haC, (gridAdjBool_eq_true _ _).mpr hac'⟩
  simp only [canMoveBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨⟨⟨hcL, hc'L⟩, ⟨hc'nn.1, hc'nn.2.1⟩, hc'nn.2.2⟩,
    ⟨hdiff.1, hdiff.2.1⟩, hdiff.2.2⟩, hgeom⟩

private theorem canMoveBool_spec {c c' : Coord}
    (h : canMoveBool opHS_list c c' = true) :
    c' ∉ opHStrictCounterexample ∧
    |c'.1 - c.1| ≤ 1 ∧ |c'.2.1 - c.2.1| ≤ 1 ∧ |c'.2.2 - c.2.2| ≤ 1 := by
  simp only [canMoveBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨_, hc'L⟩, _⟩, ⟨h1, h2⟩, h3⟩, _⟩
  refine ⟨fun hm ↦ ?_, h1, h2, h3⟩
  have hmem := (mem_opHS_iff c').mp hm
  rw [hc'L] at hmem
  cases hmem

private theorem opHS_501_no_drop_bool :
    (([-1, 0, 1] : List ℤ).all (fun dx ↦
      ([-1, 0, 1] : List ℤ).all fun dy ↦
      ([-1, 0, 1] : List ℤ).all fun dz ↦
        !canMoveBool opHS_list (5, 0, 1) (5 + dx, 0 + dy, 1 + dz) ||
        decide (pot1Eval (5, 0, 1) ≤ pot1Eval (5 + dx, 0 + dy, 1 + dz) ∧
          pot2Eval (5, 0, 1) ≤ pot2Eval (5 + dx, 0 + dy, 1 + dz)))) = true := rfl

private theorem opHS_L_no_drop_bool :
    (([(2, 1, 0), (4, 0, 0), (5, 0, 0), (6, 1, 0), (7, 0, 0)] : List Coord).all
      (fun q ↦ ([-1, 0, 1] : List ℤ).all fun dx ↦
        ([-1, 0, 1] : List ℤ).all fun dy ↦
        ([-1, 0, 1] : List ℤ).all fun dz ↦
          !canMoveBool opHS_list q (q.1 + dx, q.2.1 + dy, q.2.2 + dz) ||
          decide (pot1Eval q ≤ pot1Eval (q.1 + dx, q.2.1 + dy, q.2.2 + dz) ∧
            pot2Eval q ≤ pot2Eval (q.1 + dx, q.2.1 + dy, q.2.2 + dz)))) = true := rfl

private theorem opHS_R_noadj_bool :
    (opHS_R_list.all fun x ↦ opHS_list.all fun y ↦
      !decide (y.2.2 = 0) || opHS_R_list.contains y || !gridAdjBool x y) = true := rfl

private theorem opHS_L_noadj_bool :
    (opHS_L_list.all fun x ↦ opHS_list.all fun y ↦
      !decide (y.2.2 = 0) || opHS_L_list.contains y || !gridAdjBool x y) = true := rfl

/-- Counterexample to the literal disjunctive choice rule of Operation (h) (`enum:pillar_i`,
`main.tex:517-519`): on `opHStrictCounterexample`, no operations (a)–(e) apply, no operation (f)
applies under either `configPotential` or `repairedConfigPotential`, $L \in \mathcal{U}$ lies at
distance $2$ from root $R \ni (0, 0, 0)$ in $\mathcal{LH}_\C$ with clearing pillar
$P = \pillar{5}{0}{1}{1}$ and full clearing neighborhood $N \subseteq \C$, no operation (g) applies
to $L$ under either potential, yet the unique empty cell $e = (e_x, e_y, 0)$ in the bounding box
with $e_x < 5 \lor e_y < 0$ maximizing $(e_y, e_x)$ is $e = (4, 9, 0)$, which strictly increases
both `configPotential` and `repairedConfigPotential` when replacing $(5, 0, 0)$. -/
theorem counterexample_operationH_literal_increases_potential :
    let C := opHStrictCounterexample
    let P : Subpillar := ⟨5, 0, 1, 1, le_rfl⟩
    IsValidConfig C ∧ (0, 0, 0) ∈ C ∧ ¬ IsFinished C ∧ ¬ AdmitsAtoE C ∧
    ¬ AppliesF C ∧ ¬ AppliesFWith repairedConfigPotential C ∧
    (∃ (R L : LowComp C), IsRoot C R ∧ IsLocallyFurthest C R (.inl L) ∧
      (lowHighGraph C).dist (.inl R) (.inl L) = 2 ∧
      IsClearLow C R L ∧ IsClearingSubpillar C L P ∧
      (5, 0, 0) ∈ lowCompCubes C L ∧
      ¬ AppliesG C (lowCompCubes C L) ∧
      ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) ∧
      (∀ q : Coord, InClearingNeighborhood C P q → q ∈ C)) ∧
    let e : Coord := (4, 9, 0)
    e ∉ C ∧ InBoundingBox C e ∧ (e.1 < P.x ∨ e.2.1 < P.y) ∧
    (∀ e' : Coord, e'.2.2 = 0 → e' ∉ C → InBoundingBox C e' → (e'.1 < P.x ∨ e'.2.1 < P.y) →
      e'.2.1 < e.2.1 ∨ (e'.2.1 = e.2.1 ∧ e'.1 ≤ e.1)) ∧
    configPotential C < configPotential (applyMove C (5, 0, 0) e) ∧
    repairedConfigPotential C < repairedConfigPotential (applyMove C (5, 0, 0) e) := by
  dsimp only
  let C := opHStrictCounterexample
  let P : Subpillar := ⟨5, 0, 1, 1, le_rfl⟩
  let Rset : Finset Coord := opHS_R_list.toFinset
  let Lset : Finset Coord := opHS_L_list.toFinset
  let Hset : Finset Coord := C.filter fun c ↦ 0 < c.2.2
  have hmemC : ∀ c : Coord, c ∈ C ↔ opHS_list.contains c = true := mem_opHS_iff
  have hR_sub : Rset ⊆ C := fun c hc ↦ (hmemC c).mpr
    (List.all_eq_true.mp (rfl : opHS_R_list.all opHS_list.contains = true) c
      (List.mem_toFinset.mp hc))
  have hL_sub : Lset ⊆ C := fun c hc ↦ (hmemC c).mpr
    (List.all_eq_true.mp (rfl : opHS_L_list.all opHS_list.contains = true) c
      (List.mem_toFinset.mp hc))
  -- Connectivity of components and `C`
  have hR_conn : IsConnected Rset := isConnected_of_list_decide (by decide) (by decide)
  have hL_conn : IsConnected Lset := by
    have hLeq : Lset = ([(5, 0, 0), (4, 0, 0), (5, 0, 0), (5, 1, 0), (5, 2, 0), (4, 2, 0),
        (3, 2, 0), (2, 2, 0), (2, 1, 0), (2, 2, 0), (3, 2, 0), (4, 2, 0), (5, 2, 0),
        (5, 1, 0), (6, 1, 0), (6, 0, 0), (7, 0, 0)] : List Coord).toFinset := by decide
    rw [hLeq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hHmP_conn : IsConnected ((opHS_H_base_list.erase (5, 0, 1)).toFinset) := by
    have heq : (opHS_H_base_list.erase (5, 0, 1)).toFinset =
        ([(6, 3, 1), (6, 2, 1), (6, 1, 1), (6, 0, 1), (6, 1, 1), (5, 1, 1),
          (4, 1, 1), (4, 0, 1)] : List Coord).toFinset := by decide
    rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
  have h601_conn : IsConnected opHS_601_list.toFinset :=
    isConnected_of_list_decide (by decide) (by decide)
  have h411_conn : IsConnected opHS_411_list.toFinset :=
    isConnected_of_list_decide (by decide) (by decide)
  have h401_conn : IsConnected opHS_401_list.toFinset :=
    isConnected_of_list_decide (by decide) (by decide)
  have h511_conn : IsConnected opHS_511_list.toFinset :=
    isConnected_of_list_decide (by decide) (by decide)
  have hP_cubes : P.cubes = {(5, 0, 1)} := by
    ext ⟨cx, cy, cz⟩; rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
    simp only [Prod.mk.injEq]
    change cx = 5 ∧ cy = 0 ∧ 1 ≤ cz ∧ cz ≤ 1 ↔ _
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by omega⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega, by omega⟩⟩
  have hCLP_eq : (C \ Lset) \ P.cubes =
      Rset ∪ (opHS_H_base_list.erase (5, 0, 1)).toFinset ∪ opHS_601_list.toFinset ∪
      opHS_411_list.toFinset ∪ opHS_401_list.toFinset ∪ opHS_511_list.toFinset := by
    rw [hP_cubes]; ext c
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, hmemC,
      Rset, Lset, List.mem_toFinset, ← List.contains_iff_mem]
    constructor
    · rintro ⟨⟨hcC, hcL⟩, hc501⟩
      have hcnot : c ≠ (5, 0, 1) := hc501
      have h1 : opHS_list.all (fun x ↦
          opHS_L_list.contains x || (x == (5, 0, 1)) ||
          (opHS_R_list.contains x || (opHS_H_base_list.erase (5, 0, 1)).contains x ||
            opHS_601_list.contains x || opHS_411_list.contains x ||
            opHS_401_list.contains x || opHS_511_list.contains x)) = true := rfl
      have h2 := List.all_eq_true.mp h1 c (List.contains_iff_mem.mp hcC)
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (h | h) | h
      · exact absurd h hcL
      · exact absurd h hcnot
      · exact h
    · intro h
      have hdisj :
          (opHS_R_list ++ opHS_H_base_list.erase (5, 0, 1) ++ opHS_601_list ++
            opHS_411_list ++ opHS_401_list ++ opHS_511_list).all
            (fun x ↦ opHS_list.contains x && !opHS_L_list.contains x &&
              (x != (5, 0, 1))) = true := rfl
      have hmem : c ∈ opHS_R_list ++ opHS_H_base_list.erase (5, 0, 1) ++ opHS_601_list ++
          opHS_411_list ++ opHS_401_list ++ opHS_511_list := by
        simp only [List.mem_append]
        simp only [← List.contains_iff_mem]
        exact h
      have hok := List.all_eq_true.mp hdisj c hmem
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
      exact ⟨⟨hok.1.1, Bool.eq_false_iff.mp hok.1.2⟩, hok.2⟩
  have hCLP_conn : IsConnected ((C \ Lset) \ P.cubes) := by
    rw [hCLP_eq]
    have h1 := isConnected_union hR_conn hHmP_conn
      (Or.inr (setsAdj_iff.mpr ⟨(6, 3, 0), by decide, (6, 3, 1), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩))
    have h2 := isConnected_union h1 h601_conn
      (Or.inr (setsAdj_iff.mpr ⟨(6, 0, 1), by decide, (6, 0, 2), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩))
    have h3 := isConnected_union h2 h411_conn
      (Or.inr (setsAdj_iff.mpr ⟨(4, 1, 1), by decide, (3, 1, 1), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩))
    have h4 := isConnected_union h3 h401_conn
      (Or.inr (setsAdj_iff.mpr ⟨(4, 0, 1), by decide, (4, 0, 2), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩))
    exact isConnected_union h4 h511_conn
      (Or.inr (setsAdj_iff.mpr ⟨(5, 1, 1), by decide, (5, 1, 2), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩))
  have hCL_eq : C \ Lset = insert (5, 0, 1) ((C \ Lset) \ P.cubes) := by
    rw [hP_cubes]; ext c; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hc : c = (5, 0, 1)
    · subst hc
      have h1 : (5, 0, 1) ∈ C := (hmemC _).mpr rfl
      have h2 : (5, 0, 1) ∉ Lset := by decide
      simp [h1, h2]
    · simp [hc]
  have hCL_conn : IsConnected (C \ Lset) := by
    rw [hCL_eq]
    exact isConnected_insert_of_adj hCLP_conn (c := (5, 0, 1))
      (by rw [hCLP_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (by decide : (4, 0, 1) ∈ (opHS_H_base_list.erase (5, 0, 1)).toFinset))))))
      (by rw [gridAdj_iff]; dsimp; norm_num)
  have hC_eq_union : C = (C \ Lset) ∪ Lset := by
    ext c; simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hc : c ∈ Lset
    · exact ⟨fun _ ↦ Or.inr hc, fun _ ↦ hL_sub hc⟩
    · simp [hc]
  have hconn : IsConnected C := by
    rw [hC_eq_union]
    exact isConnected_union hCL_conn hL_conn (Or.inr (setsAdj_iff.mpr
      ⟨(5, 0, 1), by rw [hCL_eq]; exact Finset.mem_insert_self _ _,
       (5, 0, 0), by decide, by rw [gridAdj_iff]; dsimp; norm_num⟩))
  have hnn : IsNonneg C := isNonneg_iff.mpr (fun c hc ↦ by
    have h1 := forall_mem_opHS (fun x ↦ decide (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2)) rfl c hc
    exact of_decide_eq_true h1)
  have hcard2 : 2 ≤ C.card := by
    have hsub : ({(0, 0, 0), (7, 0, 0)} : Finset Coord) ⊆ C :=
      Finset.insert_subset_iff.mpr ⟨(hmemC (0, 0, 0)).mpr rfl,
        Finset.singleton_subset_iff.mpr ((hmemC (7, 0, 0)).mpr rfl)⟩
    have hc2 : ({(0, 0, 0), (7, 0, 0)} : Finset Coord).card = 2 := by decide
    exact hc2 ▸ Finset.card_le_card hsub
  have hval : IsValidConfig C := isValidConfig_iff.mpr ⟨hconn, hcard2, hnn⟩
  have hunfin : ¬ IsFinished C := by
    intro hf
    have h700 : (7, 0, 0) ∈ C := (hmemC _).mpr rfl
    have h1 := (isFinishedCube_iff.mp (isFinished_iff.mp hf (7, 0, 0) h700)) 1 0 0
      (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl
    have hbad : opHS_list.contains (1, 0, 0) = true := (hmemC (1, 0, 0)).mp h1
    have hf0 : opHS_list.contains (1, 0, 0) = false := rfl
    rw [hf0] at hbad
    cases hbad
  -- Cutness via the 7 arm rank-gap lists
  have hstep_of_all : ∀ lst : List Coord,
      (lst.all fun u ↦ ([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1),
          (0, 0, -1)] : List Coord).all fun d ↦
        let v := (u.1 + d.1, u.2.1 + d.2.1, u.2.2 + d.2.2)
        !opHS_list.contains v ||
          decide (lst.idxOf u ≤ lst.idxOf v + 1 ∧ lst.idxOf v ≤ lst.idxOf u + 1)) = true →
      ∀ u ∈ C, ∀ v ∈ C, |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1 →
        lst.idxOf u ≤ lst.idxOf v + 1 ∧ lst.idxOf v ≤ lst.idxOf u + 1 := by
    intro lst hall u hu v hv hadj
    have hdir : ∀ (a b : Coord), |a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2| = 1 →
        (b.1 - a.1, b.2.1 - a.2.1, b.2.2 - a.2.2) ∈
          ([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1),
            (0, 0, -1)] : List Coord) := by
      intro a b hab
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases abs_cases (a.1 - b.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (a.2.1 - b.2.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (a.2.2 - b.2.2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hnb : ∀ x ∈ lst, ∀ y ∈ C,
        |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| = 1 →
        lst.idxOf x ≤ lst.idxOf y + 1 ∧ lst.idxOf y ≤ lst.idxOf x + 1 := by
      intro x hx y hy hxy
      have hd := hdir x y hxy
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall x hx)
        (y.1 - x.1, y.2.1 - x.2.1, y.2.2 - x.2.2) hd
      have hy_eq : (x.1 + (y.1 - x.1), x.2.1 + (y.2.1 - x.2.1), x.2.2 + (y.2.2 - x.2.2)) = y := by
        ext <;> dsimp <;> omega
      rw [hy_eq] at h1
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
      rcases h1 with hnot | hok
      · rw [(hmemC y).mp hy] at hnot; cases hnot
      · exact hok
    by_cases huL : u ∈ lst
    · exact hnb u huL v hv hadj
    · by_cases hvL : v ∈ lst
      · have hsym : |v.1 - u.1| + |v.2.1 - u.2.1| + |v.2.2 - u.2.2| = 1 := by
          rcases abs_cases (u.1 - v.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases (u.2.1 - v.2.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases (u.2.2 - v.2.2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases (v.1 - u.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases (v.2.1 - u.2.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases (v.2.2 - u.2.2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hs := hnb v hvL u hu hsym
        exact ⟨hs.2, hs.1⟩
      · have h1 := List.idxOf_eq_length_iff.mpr huL
        have h2 := List.idxOf_eq_length_iff.mpr hvL
        omega
  have harm_bridge : ∀ {S : Finset Coord} {c : Coord}, S ⊆ C → (0, 0, 0) ∉ S → (2, 1, 0) ∉ S →
      c ∈ S → c ∈ opHS_R_list ++ [(6, 3, 1), (6, 2, 1), (6, 1, 1)] →
      ¬ IsConnected (C \ S) := by
    intro S c _ h0 h2 hcS hcl
    exact arm_cut_of_rank_list (opHS_R_list ++ [(6, 3, 1), (6, 2, 1), (6, 1, 1)]) (by decide)
      ((hmemC _).mpr rfl) ((hmemC _).mpr rfl) h0 h2 hcS hcl (by decide) (by decide) (by decide)
      (fun h ↦ h0 (h ▸ hcS)) (hstep_of_all _ rfl)
  have harm_601 : ∀ {S : Finset Coord} {c : Coord}, S ⊆ C → (8, 2, 0) ∉ S → (0, 0, 0) ∉ S →
      c ∈ S → c ∈ opHS_601_list ++ [(6, 0, 1)] → ¬ IsConnected (C \ S) := by
    intro S c _ h8 h0 hcS hcl
    exact arm_cut_of_rank_list (opHS_601_list ++ [(6, 0, 1)]) (by decide)
      ((hmemC _).mpr rfl) ((hmemC _).mpr rfl) h8 h0 hcS hcl (by decide) (by decide) (by decide)
      (fun h ↦ h8 (h ▸ hcS)) (hstep_of_all _ rfl)
  have harm_411 : ∀ {S : Finset Coord} {c : Coord}, S ⊆ C → (3, 5, 0) ∉ S → (0, 0, 0) ∉ S →
      c ∈ S → c ∈ opHS_411_list ++ [(4, 1, 1)] → ¬ IsConnected (C \ S) := by
    intro S c _ h3 h0 hcS hcl
    exact arm_cut_of_rank_list (opHS_411_list ++ [(4, 1, 1)]) (by decide)
      ((hmemC _).mpr rfl) ((hmemC _).mpr rfl) h3 h0 hcS hcl (by decide) (by decide) (by decide)
      (fun h ↦ h3 (h ▸ hcS)) (hstep_of_all _ rfl)
  have harm_401 : ∀ {S : Finset Coord} {c : Coord}, S ⊆ C → (9, 5, 0) ∉ S → (0, 0, 0) ∉ S →
      c ∈ S → c ∈ opHS_401_list ++ [(4, 0, 1)] → ¬ IsConnected (C \ S) := by
    intro S c _ h9 h0 hcS hcl
    exact arm_cut_of_rank_list (opHS_401_list ++ [(4, 0, 1)]) (by decide)
      ((hmemC _).mpr rfl) ((hmemC _).mpr rfl) h9 h0 hcS hcl (by decide) (by decide) (by decide)
      (fun h ↦ h9 (h ▸ hcS)) (hstep_of_all _ rfl)
  have harm_511 : ∀ {S : Finset Coord} {c : Coord}, S ⊆ C → (6, 9, 0) ∉ S → (0, 0, 0) ∉ S →
      c ∈ S → c ∈ opHS_511_list ++ [(5, 1, 1)] → ¬ IsConnected (C \ S) := by
    intro S c _ h6 h0 hcS hcl
    exact arm_cut_of_rank_list (opHS_511_list ++ [(5, 1, 1)]) (by decide)
      ((hmemC _).mpr rfl) ((hmemC _).mpr rfl) h6 h0 hcS hcl (by decide) (by decide) (by decide)
      (fun h ↦ h6 (h ▸ hcS)) (hstep_of_all _ rfl)
  have harm_210 : ∀ {c : Coord}, c ∈ [(2, 1, 0), (2, 2, 0), (3, 2, 0), (4, 2, 0), (5, 2, 0),
      (5, 1, 0)] → c ≠ (2, 1, 0) → ¬ IsConnected (C.erase c) := by
    intro c hcl hcne
    have hc000 : c ≠ (0, 0, 0) := by rintro rfl; simp at hcl
    rw [show C.erase c = C \ {c} by ext x; simp [and_comm]]
    exact arm_cut_of_rank_list [(2, 1, 0), (2, 2, 0), (3, 2, 0), (4, 2, 0), (5, 2, 0), (5, 1, 0)]
      (by decide) ((hmemC (2, 1, 0)).mpr rfl) ((hmemC (0, 0, 0)).mpr rfl)
      (by simpa using hcne.symm) (by simpa using hc000.symm) (Finset.mem_singleton_self c) hcl
      (by decide) (by decide) (by decide) hcne (hstep_of_all _ rfl)
  have harm_600 : ¬ IsConnected (C.erase (6, 0, 0)) := by
    rw [show C.erase (6, 0, 0) = C \ {(6, 0, 0)} by ext x; simp [and_comm]]
    exact arm_cut_of_rank_list [(7, 0, 0), (6, 0, 0)] (by decide)
      ((hmemC (7, 0, 0)).mpr rfl) ((hmemC (0, 0, 0)).mpr rfl)
      (by decide) (by decide) (Finset.mem_singleton_self _) (by decide) (by decide) (by decide)
      (by decide) (by decide) (hstep_of_all _ rfl)
  -- Every cube in `C` with `z ≥ 1` and `c ≠ (5, 0, 1)` is a cut cube
  have hcut_hi : ∀ {S : Finset Coord} (hS : S ⊆ C) (hxy : ∃ x y, ∀ c ∈ S, c.1 = x ∧ c.2.1 = y),
      IsNonCutSet C S → ∀ c ∈ S, 0 < c.2.2 → c = (5, 0, 1) := by
    intro S hS ⟨sx, sy, hSxy⟩ hSnc c hcS hcz
    by_contra hcne
    have hnot_ep : ∀ p ∈ ([(0, 0, 0), (2, 1, 0), (8, 2, 0), (3, 5, 0), (9, 5, 0),
        (6, 9, 0)] : List Coord), p ∉ S := by
      intro p hp hpS
      have hpc := hSxy p hpS
      have hcc := hSxy c hcS
      have hdisj := forall_mem_opHS (fun q ↦
        !decide (0 < q.2.2) || (q == (5, 0, 1)) ||
        ([(0, 0, 0), (2, 1, 0), (8, 2, 0), (3, 5, 0), (9, 5, 0), (6, 9, 0)] : List Coord).all
          fun r ↦ (q.1 != r.1) || (q.2.1 != r.2.1)) (by decide) c (hS hcS)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
        List.all_eq_true, bne_iff_ne] at hdisj
      rcases hdisj with (hbad | hbad) | hok
      · exact hbad hcz
      · exact hcne hbad
      · rcases hok p hp with h | h
        · exact h (hcc.1.trans hpc.1.symm)
        · exact h (hcc.2.trans hpc.2.symm)
    have hconnS := hSnc.connected_of_nonempty ⟨(0, 0, 0), Finset.mem_sdiff.mpr
      ⟨(hmemC _).mpr rfl, hnot_ep (0, 0, 0) (by decide)⟩⟩
    have hcov_bool := forall_mem_opHS (fun q ↦
      !decide (0 < q.2.2) || (q == (5, 0, 1)) ||
      ([(6, 3, 1), (6, 2, 1), (6, 1, 1)] : List Coord).contains q ||
      (opHS_601_list ++ [(6, 0, 1)]).contains q ||
      (opHS_411_list ++ [(4, 1, 1)]).contains q ||
      (opHS_401_list ++ [(4, 0, 1)]).contains q ||
      (opHS_511_list ++ [(5, 1, 1)]).contains q) (by decide) c (hS hcS)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      List.contains_iff_mem] at hcov_bool
    rcases hcov_bool with ((((((h | h) | h) | h) | h) | h) | h)
    · exact absurd hcz h
    · exact absurd h hcne
    · exact harm_bridge hS (hnot_ep _ (by decide)) (hnot_ep _ (by decide)) hcS
        (List.mem_append_right _ h) hconnS
    · exact harm_601 hS (hnot_ep _ (by decide)) (hnot_ep _ (by decide)) hcS h hconnS
    · exact harm_411 hS (hnot_ep _ (by decide)) (hnot_ep _ (by decide)) hcS h hconnS
    · exact harm_401 hS (hnot_ep _ (by decide)) (hnot_ep _ (by decide)) hcS h hconnS
    · exact harm_511 hS (hnot_ep _ (by decide)) (hnot_ep _ (by decide)) hcS h hconnS
  -- Bounding box of `C`
  have hC_box : ∀ a ∈ C, 0 ≤ a.1 ∧ a.1 ≤ 9 ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 9 ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 4 :=
    fun a ha ↦ of_decide_eq_true (forall_mem_opHS
      (fun x ↦ decide (0 ≤ x.1 ∧ x.1 ≤ 9 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 9 ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ 4))
      rfl a ha)
  -- `¬ AdmitsAtoE C`
  have hnoAE : ¬ AdmitsAtoE C := by
    rw [admitsAtoE_iff]
    rintro ⟨Q, hQsub, hQnc, hop⟩
    have hQ501 : (5, 0, 1) ∈ Q.cubes ∨ Q.zt = 0 := by
      by_cases hzt : Q.zt = 0
      · exact Or.inr hzt
      · left
        have htop_nn := (hnn.mem (hQsub.subset Q.top_mem_cubes)).2.2
        have hpos : 0 < Q.zt := by dsimp at htop_nn; omega
        have heq := hcut_hi hQsub.subset ⟨Q.x, Q.y, fun c hc ↦
            ⟨((Subpillar.mem_cubes_iff Q c).mp hc).1, ((Subpillar.mem_cubes_iff Q c).mp hc).2.1⟩⟩
          hQnc _ Q.top_mem_cubes hpos
        have hQx : Q.x = 5 := congrArg (fun q : Coord ↦ q.1) heq
        have hQy : Q.y = 0 := congrArg (fun q : Coord ↦ q.2.1) heq
        have hQzt : Q.zt = 1 := congrArg (fun q : Coord ↦ q.2.2) heq
        exact (Subpillar.mem_cubes_iff Q (5, 0, 1)).mpr
          ⟨hQx.symm, hQy.symm, by dsimp only; have := Q.hle; omega, by dsimp only; omega⟩
    rcases hQ501 with h501 | hzt0
    · have h501' := (Subpillar.mem_cubes_iff Q (5, 0, 1)).mp h501
      dsimp only at h501'
      have hQzt1 : Q.zt = 1 := by
        by_contra hne
        have hlt : 1 < Q.zt := by omega
        have h502 : (5, 0, 2) ∈ C := hQsub.subset ((Subpillar.mem_cubes_iff Q (5, 0, 2)).mpr
          ⟨h501'.1, h501'.2.1, by dsimp only; omega, by dsimp only; omega⟩)
        have hbad := (hmemC (5, 0, 2)).mp h502
        have hf0 : opHS_list.contains (5, 0, 2) = false := rfl
        rw [hf0] at hbad; cases hbad
      have hQzb_nn : 0 ≤ Q.zb := (hnn.mem (hQsub.subset Q.bottom_mem_cubes)).2.2
      have hP'zt : ∀ P' : Subpillar, IsSideAdjSubpillar C Q P' → 1 ≤ P'.zt ∧ P'.zb = 0 := by
        intro P' hP'
        obtain ⟨hP'p, hside, hov⟩ := isSideAdjPillar_iff_overlap.mp hP'
        have hP'nn := (hnn.mem (hP'p.subset P'.bottom_mem_cubes)).2.2
        have hside50 : |5 - P'.x| + |0 - P'.y| = 1 := by
          rw [← h501'.1, ← h501'.2.1] at hside; exact (isSide_iff _ _ _ _).mp hside
        have hxy_rng : P'.x ∈ Finset.Icc (4 : ℤ) 6 ∧ P'.y ∈ Finset.Icc (-1 : ℤ) 1 := by
          rcases abs_cases (5 - P'.x) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            rcases abs_cases (0 - P'.y) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                   Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hP'zt1 : 1 ≤ P'.zt := by
          by_contra hlt
          have hzt0' : P'.zt = 0 := by dsimp at hP'nn; omega
          have h0 := hP'p.subset ((Subpillar.mem_cubes_iff P' (P'.x, P'.y, 0)).mpr
            ⟨rfl, rfl, by dsimp at hP'nn ⊢; omega, by dsimp only; omega⟩)
          have hnot : (P'.x, P'.y, 1) ∉ C := by
            have hn := hP'p.notMem_above; rw [hzt0'] at hn; exact hn
          have hcheck : ∀ x ∈ Finset.Icc (4 : ℤ) 6, ∀ y ∈ Finset.Icc (-1 : ℤ) 1,
              |5 - x| + |0 - y| = 1 → opHS_list.contains (x, y, 0) →
              opHS_list.contains (x, y, 1) := by decide
          exact hnot ((hmemC _).mpr (hcheck P'.x hxy_rng.1 P'.y hxy_rng.2 hside50
            ((hmemC _).mp h0)))
        have hP'zb0 : P'.zb = 0 := by
          have hmem : (P'.x, P'.y, P'.zb) ∈ C := hP'p.subset P'.bottom_mem_cubes
          by_contra hne0
          have hzb1 : P'.zb = 1 := by dsimp at hP'nn; omega
          have h1mem : (P'.x, P'.y, 1) ∈ C := hzb1 ▸ hmem
          have hcheck : ∀ x ∈ Finset.Icc (4 : ℤ) 6, ∀ y ∈ Finset.Icc (-1 : ℤ) 1,
              |5 - x| + |0 - y| = 1 →
              opHS_list.contains (x, y, 1) → opHS_list.contains (x, y, 0) := by decide
          exact hP'p.notMem_below (by
            rw [hzb1]; exact (hmemC _).mpr (hcheck P'.x hxy_rng.1 P'.y hxy_rng.2 hside50
              ((hmemC _).mp h1mem)))
        exact ⟨hP'zt1, hP'zb0⟩
      rcases hop with hA | hB | hC | hD | hE
      · obtain ⟨P', htop, hle⟩ := appliesA_iff.mp hA
        have := (hP'zt P' (isTopmostAdjPillar_iff.mp htop).1).1; omega
      · obtain ⟨P', hadj, hlt, _⟩ := appliesB_iff.mp hB
        have := (hP'zt P' hadj).2; omega
      · obtain ⟨hnot_below, P', hadj, hlt⟩ := appliesC_iff.mp hC
        have hzb0 := (hP'zt P' hadj).2
        have hQ1 : Q.zb = 1 := by omega
        exact hnot_below (by
          rw [hQ1, ← h501'.1, ← h501'.2.1]
          exact (hmemC (5, 0, 0)).mpr rfl)
      · obtain ⟨hnot_below, _, _, _, hpos⟩ := appliesD_iff.mp hD
        have : Q.zb = 1 := by omega
        exact hnot_below (by
          rw [this, ← h501'.1, ← h501'.2.1]
          exact (hmemC (5, 0, 0)).mpr rfl)
      · obtain ⟨_, P', hadj, hlt, _⟩ := appliesE_iff.mp hE
        have := (hP'zt P' hadj).2; omega
    · have hQzb0 : Q.zb = 0 := by
        have h1 := (hnn.mem (hQsub.subset Q.bottom_mem_cubes)).2.2
        have h2 := Q.hle
        dsimp only at h1; omega
      rcases hop with hA | hB | hC | hD | hE
      · obtain ⟨P', htop, hle⟩ := appliesA_iff.mp hA
        have h1 := (hnn.mem ((isSideAdjPillar_iff_overlap.mp
          (isTopmostAdjPillar_iff.mp htop).1).1.subset P'.bottom_mem_cubes)).2.2
        have h2 := P'.hle
        dsimp only at h1; omega
      · obtain ⟨P', hadj, hlt, _⟩ := appliesB_iff.mp hB
        have hov := (isSideAdjPillar_iff_overlap.mp hadj).2.2; omega
      · obtain ⟨_, P', hadj, hlt⟩ := appliesC_iff.mp hC
        have h1 := (hnn.mem ((isSideAdjPillar_iff_overlap.mp hadj).1.subset
          P'.bottom_mem_cubes)).2.2
        dsimp only at h1; omega
      · obtain ⟨_, _, _, _, hpos⟩ := appliesD_iff.mp hD; omega
      · obtain ⟨_, P', hadj, hlt, _⟩ := appliesE_iff.mp hE
        have hov := (isSideAdjPillar_iff_overlap.mp hadj).2.2; omega
  -- `¬ AppliesF C` and `¬ AppliesFWith repairedConfigPotential C`
  have h501_no_drop : ∀ c' : Coord, canMoveBool opHS_list (5, 0, 1) c' = true →
      cubePotential (5, 0, 1) ≤ cubePotential c' ∧
      repairedCubePotential (5, 0, 1) ≤ repairedCubePotential c' := by
    intro ⟨cx, cy, cz⟩ hstep
    obtain ⟨_, hd1, hd2, hd3⟩ := canMoveBool_spec hstep
    dsimp only at hd1 hd2 hd3
    rw [cubePotential_eq_pot1Eval, cubePotential_eq_pot1Eval,
      repairedCubePotential_eq_pot2Eval, repairedCubePotential_eq_pot2Eval]
    have hdx : cx - 5 ∈ ([-1, 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases abs_cases (cx - 5) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hdy : cy - 0 ∈ ([-1, 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases abs_cases (cy - 0) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hdz : cz - 1 ∈ ([-1, 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases abs_cases (cz - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      opHS_501_no_drop_bool (cx - 5) hdx) (cy - 0) hdy) (cz - 1) hdz
    have hxy_eq : (5 + (cx - 5), 0 + (cy - 0), 1 + (cz - 1)) = (cx, cy, cz) := by
      ext <;> dsimp <;> omega
    rw [hxy_eq] at h1
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    rcases h1 with hf | hok
    · rw [hstep] at hf; cases hf
    · exact hok
  have hnoF_both : ¬ AppliesF C ∧ ¬ AppliesFWith repairedConfigPotential C := by
    have haux : ∀ pot : Finset Coord → ℤ,
        (∀ c' : Coord, canMoveBool opHS_list (5, 0, 1) c' = true →
          pot C ≤ pot (applyMove C (5, 0, 1) c')) →
        ¬ AppliesFWith pot C := by
      intro pot hle hF
      obtain ⟨c, hcH, c', hm, hnn', hpot⟩ := appliesFWith_iff.mp hF
      obtain ⟨hcC, hcz⟩ := mem_highCubes.mp hcH
      have hc_eq : c = (5, 0, 1) := hcut_hi (Finset.singleton_subset_iff.mpr hcC)
        ⟨c.1, c.2.1, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ⟨rfl, rfl⟩⟩
        (isNonCutSet_iff.mpr (Or.inr (by
          rw [show C \ {c} = C.erase c by ext x; simp [and_comm]]; exact (isMove_iff.mp hm).2)))
        c (Finset.mem_singleton_self c) hcz
      subst hc_eq
      exact absurd hpot (not_lt.mpr (hle c' (canMoveBool_of_isMove hm hnn')))
    refine ⟨fun hF ↦ haux configPotential (fun c' hs ↦ ?_) (appliesF_iff.mp hF),
        haux repairedConfigPotential (fun c' hs ↦ ?_)⟩
    · have h501C : (5, 0, 1) ∈ C := (hmemC _).mpr rfl
      have hc'not : c' ∉ C := (canMoveBool_spec hs).1
      have hd := configPotential_applyMove h501C hc'not
      have hle := (h501_no_drop c' hs).1; omega
    · have h501C : (5, 0, 1) ∈ C := (hmemC _).mpr rfl
      have hc'not : c' ∉ C := (canMoveBool_spec hs).1
      have hd := repairedConfigPotential_applyMove h501C hc'not
      have hle := (h501_no_drop c' hs).2; omega
  -- Components `R`, `L`, `H`
  have hlow_sub_R : Rset ⊆ lowCubes C := fun c hc ↦ mem_lowCubes.mpr ⟨hR_sub hc,
    of_decide_eq_true (List.all_eq_true.mp (rfl : opHS_R_list.all (fun x ↦ decide (x.2.2 = 0))
      = true) c (List.mem_toFinset.mp hc))⟩
  have hlow_sub_L : Lset ⊆ lowCubes C := fun c hc ↦ mem_lowCubes.mpr ⟨hL_sub hc,
    of_decide_eq_true (List.all_eq_true.mp (rfl : opHS_L_list.all (fun x ↦ decide (x.2.2 = 0))
      = true) c (List.mem_toFinset.mp hc))⟩
  have hR_noadj : ∀ u ∈ Rset, ∀ v ∈ lowCubes C \ Rset, ¬ gridAdj u v := by
    intro u hu v hv
    obtain ⟨hvlow, hvR⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvC, hvz⟩ := mem_lowCubes.mp hvlow
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp opHS_R_noadj_bool u
      (List.mem_toFinset.mp hu)) v (List.contains_iff_mem.mp ((hmemC v).mp hvC))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.contains_iff_mem] at h1
    rcases h1 with (h | h) | h
    · exact absurd hvz h
    · exact absurd (List.mem_toFinset.mpr h) hvR
    · exact fun hadj ↦ by
        have ht := (gridAdjBool_eq_true u v).mpr hadj
        rw [ht] at h; cases h
  have hL_noadj : ∀ u ∈ Lset, ∀ v ∈ lowCubes C \ Lset, ¬ gridAdj u v := by
    intro u hu v hv
    obtain ⟨hvlow, hvL⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvC, hvz⟩ := mem_lowCubes.mp hvlow
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp opHS_L_noadj_bool u
      (List.mem_toFinset.mp hu)) v (List.contains_iff_mem.mp ((hmemC v).mp hvC))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.contains_iff_mem] at h1
    rcases h1 with (h | h) | h
    · exact absurd hvz h
    · exact absurd (List.mem_toFinset.mpr h) hvL
    · exact fun hadj ↦ by
        have ht := (gridAdjBool_eq_true u v).mpr hadj
        rw [ht] at h; cases h
  have h000_low : (0, 0, 0) ∈ lowCubes C := hlow_sub_R (by decide)
  have h500_low : (5, 0, 0) ∈ lowCubes C := hlow_sub_L (by decide)
  let R : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(0, 0, 0), h000_low⟩
  let L : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(5, 0, 0), h500_low⟩
  have hno_walk_sep : ∀ (A : Finset Coord), A ⊆ lowCubes C →
      (∀ u ∈ A, ∀ v ∈ lowCubes C \ A, ¬ gridAdj u v) →
      ∀ (a b : ↥(lowCubes C)), (configGraph (lowCubes C)).Walk a b →
        a.1 ∈ A → b.1 ∈ A := by
    intro A hA hnoadj a b w
    induction w with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxA
      by_cases hyA : y.1 ∈ A
      · exact ih hyA
      · exact (hnoadj x.1 hxA y.1 (Finset.mem_sdiff.mpr ⟨y.2, hyA⟩)
          ((configGraph_adj _ _).mp hxy)).elim
  have hR_cubes : lowCompCubes C R = Rset := by
    ext c; rw [mem_lowCompCubes_iff]
    constructor
    · rintro ⟨hc, hcomp⟩
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hcomp.symm
      exact hno_walk_sep Rset hlow_sub_R hR_noadj _ _ w (by decide : (0, 0, 0) ∈ Rset)
    · intro hcR
      exact ⟨hlow_sub_R hcR, SimpleGraph.ConnectedComponent.eq.mpr
        (configGraph_reachable_of_subset hlow_sub_R hcR (by decide)
          (hR_conn.preconnected ⟨c, hcR⟩ ⟨(0, 0, 0), by decide⟩))⟩
  have hL_cubes : lowCompCubes C L = Lset := by
    ext c; rw [mem_lowCompCubes_iff]
    constructor
    · rintro ⟨hc, hcomp⟩
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hcomp.symm
      exact hno_walk_sep Lset hlow_sub_L hL_noadj _ _ w (by decide : (5, 0, 0) ∈ Lset)
    · intro hcL
      exact ⟨hlow_sub_L hcL, SimpleGraph.ConnectedComponent.eq.mpr
        (configGraph_reachable_of_subset hlow_sub_L hcL (by decide)
          (hL_conn.preconnected ⟨c, hcL⟩ ⟨(5, 0, 0), by decide⟩))⟩
  have hL_ne_R : L ≠ R := fun heq ↦ by
    have : (5, 0, 0) ∈ Rset := by rw [← hR_cubes, ← heq, hL_cubes]; decide
    exact (by decide : (5, 0, 0) ∉ Rset) this
  -- Unique high component `H`
  have hhigh_eq : highCubes C = Hset := by ext c; rw [mem_highCubes, Finset.mem_filter]
  have hH_conn : IsConnected (highCubes C) := by
    rw [hhigh_eq]
    have hH_split : Hset =
        insert (5, 0, 1) (opHS_H_base_list.erase (5, 0, 1)).toFinset ∪
        (opHS_601_list.filter fun c ↦ 0 < c.2.2).toFinset ∪
        (opHS_411_list.filter fun c ↦ 0 < c.2.2).toFinset ∪
        (opHS_401_list.filter fun c ↦ 0 < c.2.2).toFinset ∪
        (opHS_511_list.filter fun c ↦ 0 < c.2.2).toFinset := by
      ext c
      simp only [Hset, Finset.mem_filter, Finset.mem_union, Finset.mem_insert, hmemC,
        List.mem_toFinset, ← List.contains_iff_mem]
      constructor
      · rintro ⟨hcC, hcz⟩
        have h1 : opHS_list.all (fun x ↦ !decide (0 < x.2.2) ||
            ((x == (5, 0, 1)) || (opHS_H_base_list.erase (5, 0, 1)).contains x ||
              (opHS_601_list.filter fun d : Coord ↦ decide (0 < d.2.2)).contains x ||
              (opHS_411_list.filter fun d : Coord ↦ decide (0 < d.2.2)).contains x ||
              (opHS_401_list.filter fun d : Coord ↦ decide (0 < d.2.2)).contains x ||
              (opHS_511_list.filter fun d : Coord ↦ decide (0 < d.2.2)).contains x)) = true := by
          decide
        have h2 := List.all_eq_true.mp h1 c (List.contains_iff_mem.mp hcC)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h2
        rcases h2 with hbad | hok
        · exact absurd hcz hbad
        · exact hok
      · intro h
        have hsub : ([(5, 0, 1)] ++ opHS_H_base_list.erase (5, 0, 1) ++
            (opHS_601_list.filter fun d : Coord ↦ decide (0 < d.2.2)) ++
            (opHS_411_list.filter fun d : Coord ↦ decide (0 < d.2.2)) ++
            (opHS_401_list.filter fun d : Coord ↦ decide (0 < d.2.2)) ++
            (opHS_511_list.filter fun d : Coord ↦ decide (0 < d.2.2))).all
              (fun x ↦ opHS_list.contains x && decide (0 < x.2.2)) = true := by decide
        have hmem : c ∈ [(5, 0, 1)] ++ opHS_H_base_list.erase (5, 0, 1) ++
            (opHS_601_list.filter fun d : Coord ↦ decide (0 < d.2.2)) ++
            (opHS_411_list.filter fun d : Coord ↦ decide (0 < d.2.2)) ++
            (opHS_401_list.filter fun d : Coord ↦ decide (0 < d.2.2)) ++
            (opHS_511_list.filter fun d : Coord ↦ decide (0 < d.2.2)) := by
          simp only [List.mem_append, List.mem_singleton]
          simp only [← List.contains_iff_mem]
          exact h
        have hok := List.all_eq_true.mp hsub c hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok
    rw [hH_split]
    have h0 := isConnected_insert_of_adj hHmP_conn (c := (5, 0, 1))
      (by decide : (4, 0, 1) ∈ (opHS_H_base_list.erase (5, 0, 1)).toFinset)
      (by rw [gridAdj_iff]; dsimp; norm_num)
    have h6c : IsConnected (opHS_601_list.filter fun c ↦ 0 < c.2.2).toFinset := by
      have heq : (opHS_601_list.filter fun c ↦ 0 < c.2.2).toFinset =
          ([(8, 1, 1), (8, 1, 2), (8, 0, 2), (7, 0, 2), (6, 0, 2)] : List Coord).toFinset := by
        decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have h41c : IsConnected (opHS_411_list.filter fun c ↦ 0 < c.2.2).toFinset := by
      have heq : (opHS_411_list.filter fun c ↦ 0 < c.2.2).toFinset =
          ([(3, 4, 1), (3, 4, 2), (3, 3, 2), (3, 2, 2), (3, 1, 2),
            (3, 1, 1)] : List Coord).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have h40c : IsConnected (opHS_401_list.filter fun c ↦ 0 < c.2.2).toFinset := by
      have heq : (opHS_401_list.filter fun c ↦ 0 < c.2.2).toFinset =
          (opHS_401_list.drop 2).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have h51c : IsConnected (opHS_511_list.filter fun c ↦ 0 < c.2.2).toFinset := by
      have heq : (opHS_511_list.filter fun c ↦ 0 < c.2.2).toFinset =
          (opHS_511_list.drop 2).toFinset := by decide
      rw [heq]; exact isConnected_of_list_decide (by decide) (by decide)
    have ha := isConnected_union h0 h6c (Or.inr (setsAdj_iff.mpr ⟨(6, 0, 1), by decide, (6, 0, 2),
      by decide, by rw [gridAdj_iff]; dsimp; norm_num⟩))
    have hb := isConnected_union ha h41c (Or.inr (setsAdj_iff.mpr ⟨(4, 1, 1), by decide, (3, 1, 1),
      by decide, by rw [gridAdj_iff]; dsimp; norm_num⟩))
    have hc := isConnected_union hb h40c (Or.inr (setsAdj_iff.mpr ⟨(4, 0, 1), by decide, (4, 0, 2),
      by decide, by rw [gridAdj_iff]; dsimp; norm_num⟩))
    exact isConnected_union hc h51c (Or.inr (setsAdj_iff.mpr ⟨(5, 1, 1), by decide, (5, 1, 2),
      by decide, by rw [gridAdj_iff]; dsimp; norm_num⟩))
  have h501_high : (5, 0, 1) ∈ highCubes C :=
    mem_highCubes.mpr ⟨(hmemC _).mpr rfl, by norm_num⟩
  let H : HighComp C := (configGraph (highCubes C)).connectedComponentMk ⟨(5, 0, 1), h501_high⟩
  have hH_unique : ∀ H' : HighComp C, H' = H := by
    intro H'
    obtain ⟨c, hcH'⟩ := (isConnected_lhCubes (.inr H')).nonempty
    rw [lhCubes_inr] at hcH'
    obtain ⟨hc, hcomp⟩ := mem_highCompCubes_iff.mp hcH'
    exact hcomp.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr
      (hH_conn.preconnected ⟨c, hc⟩ ⟨(5, 0, 1), h501_high⟩))
  have hH_cubes : highCompCubes C H = Hset := by
    ext c; rw [mem_highCompCubes_iff]
    constructor
    · rintro ⟨hc, _⟩; exact hhigh_eq ▸ hc
    · intro hcH
      have hc' : c ∈ highCubes C := hhigh_eq ▸ hcH
      exact ⟨hc', SimpleGraph.ConnectedComponent.eq.mpr
        (hH_conn.preconnected ⟨c, hc'⟩ ⟨(5, 0, 1), h501_high⟩)⟩
  have hG := lowHighGraph_connected hval.connected hval.nonneg
  have hadj_RH : (lowHighGraph C).Adj (.inl R) (.inr H) :=
    (lowHighGraph_adj _ _).mpr ⟨by simp, by
      rw [lhCubes_inl, lhCubes_inr, hR_cubes, hH_cubes]
      exact setsAdj_iff.mpr ⟨(6, 3, 0), by decide, (6, 3, 1),
        Finset.mem_filter.mpr ⟨(hmemC _).mpr rfl, by norm_num⟩,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
  have hadj_HL : (lowHighGraph C).Adj (.inr H) (.inl L) :=
    (lowHighGraph_adj _ _).mpr ⟨by simp, by
      rw [lhCubes_inr, lhCubes_inl, hH_cubes, hL_cubes]
      exact setsAdj_iff.mpr ⟨(5, 0, 1),
        Finset.mem_filter.mpr ⟨(hmemC _).mpr rfl, by norm_num⟩,
        (5, 0, 0), by decide, by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
  have hdist_RH : (lowHighGraph C).dist (.inl R) (.inr H) = 1 := by
    have hle : (lowHighGraph C).dist (.inl R) (.inr H) ≤ 1 := by
      simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj_RH SimpleGraph.Walk.nil)
    have hpos := simpleGraph_dist_pos_of_ne hG (by simp : (.inl R : LowHighVertex C) ≠ .inr H)
    omega
  have hdist_RL : (lowHighGraph C).dist (.inl R) (.inl L) = 2 := by
    have hle : (lowHighGraph C).dist (.inl R) (.inl L) ≤ 2 := by
      simpa using SimpleGraph.dist_le
        (SimpleGraph.Walk.cons hadj_RH (SimpleGraph.Walk.cons hadj_HL SimpleGraph.Walk.nil))
    have hpos := simpleGraph_dist_pos_of_ne hG
      (by simp [hL_ne_R.symm] : (.inl R : LowHighVertex C) ≠ .inl L)
    have hne1 := simpleGraph_dist_ne_one_of_not_adj hG (not_lowHighGraph_adj_inl R L)
    omega
  have hfurL : IsLocallyFurthest C R (.inl L) := by
    rw [isLocallyFurthest_iff]; intro v hadj
    cases v with
    | inl L' => exact (not_lowHighGraph_adj_inl L L' hadj).elim
    | inr H' => rw [hH_unique H', hdist_RH, hdist_RL]; omega
  -- Clearing pillar `P = ⟨5, 0, 1, 1⟩`
  have hCL_conn' : IsConnected (C \ lowCompCubes C L) := hL_cubes.symm ▸ hCL_conn
  have hCLP_conn' : IsConnected ((C \ lowCompCubes C L) \ P.cubes) := hL_cubes.symm ▸ hCLP_conn
  have h501_notL : (5, 0, 1) ∉ lowCompCubes C L := by rw [hL_cubes]; decide
  have h502_notC : (5, 0, 2) ∉ C := fun h ↦ by
    have hbad := (hmemC _).mp h
    have hf0 : opHS_list.contains (5, 0, 2) = false := rfl
    rw [hf0] at hbad; cases hbad
  have h500_inL : (5, 0, 0) ∈ lowCompCubes C L := by rw [hL_cubes]; decide
  have hP_clear : IsClearingSubpillar C L P := by
    refine isClearingPillar_iff.mpr ⟨isPillar_iff.mpr ⟨?_, ?_, ?_⟩,
      isNonCutSet_iff.mpr (Or.inr hCLP_conn'), setsAdj_iff.mpr ⟨(5, 0, 0),
        h500_inL, (5, 0, 1), by rw [hP_cubes]; simp,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
    · rw [hP_cubes, Finset.singleton_subset_iff]
      exact Finset.mem_sdiff.mpr ⟨(hmemC _).mpr rfl, h501_notL⟩
    · dsimp [P]; exact fun h ↦ (Finset.mem_sdiff.mp h).2 h500_inL
    · dsimp [P]; exact fun h ↦ h502_notC (Finset.mem_sdiff.mp h).1
  -- `¬ AppliesG` and `¬ AppliesGWith repairedConfigPotential` on `L`
  have hL_no_drop : ∀ c ∈ ([(2, 1, 0), (4, 0, 0), (5, 0, 0), (6, 1, 0), (7, 0, 0)] : List Coord),
      ∀ c' : Coord, canMoveBool opHS_list c c' = true →
      cubePotential c ≤ cubePotential c' ∧
      repairedCubePotential c ≤ repairedCubePotential c' := by
    intro c hcnc ⟨cx, cy, cz⟩ hstep
    obtain ⟨_, hd1, hd2, hd3⟩ := canMoveBool_spec hstep
    dsimp only at hd1 hd2 hd3
    rw [cubePotential_eq_pot1Eval, cubePotential_eq_pot1Eval,
      repairedCubePotential_eq_pot2Eval, repairedCubePotential_eq_pot2Eval]
    have hdx : cx - c.1 ∈ ([-1, 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases abs_cases (cx - c.1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hdy : cy - c.2.1 ∈ ([-1, 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases abs_cases (cy - c.2.1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hdz : cz - c.2.2 ∈ ([-1, 0, 1] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases abs_cases (cz - c.2.2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp opHS_L_no_drop_bool c hcnc) (cx - c.1) hdx) (cy - c.2.1) hdy)
      (cz - c.2.2) hdz
    have hxy_eq : (c.1 + (cx - c.1), c.2.1 + (cy - c.2.1), c.2.2 + (cz - c.2.2)) =
        (cx, cy, cz) := by ext <;> dsimp <;> omega
    rw [hxy_eq] at h1
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
    rcases h1 with hf | hok
    · rw [hstep] at hf; cases hf
    · exact hok
  have hnoG_both : ¬ AppliesG C (lowCompCubes C L) ∧
      ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) := by
    have haux : ∀ pot : Finset Coord → ℤ,
        (∀ c ∈ ([(2, 1, 0), (4, 0, 0), (5, 0, 0), (6, 1, 0), (7, 0, 0)] : List Coord),
          ∀ c' : Coord, canMoveBool opHS_list c c' = true → pot C ≤ pot (applyMove C c c')) →
        ¬ AppliesGWith pot C (lowCompCubes C L) := by
      intro pot hle hG
      obtain ⟨c, hcL, c', hm, hnn', hpot⟩ := appliesGWith_iff.mp hG
      rw [hL_cubes] at hcL
      have hc_nc : c ∈ ([(2, 1, 0), (4, 0, 0), (5, 0, 0), (6, 1, 0), (7, 0, 0)] : List Coord) := by
        by_contra hnot
        have hcut := (by decide : ∀ x ∈ opHS_L_list,
          x ∉ ([(2, 1, 0), (4, 0, 0), (5, 0, 0), (6, 1, 0), (7, 0, 0)] : List Coord) →
          (x ∈ [(2, 1, 0), (2, 2, 0), (3, 2, 0), (4, 2, 0), (5, 2, 0), (5, 1, 0)] ∧ x ≠ (2, 1, 0)) ∨
          x = (6, 0, 0)) c (List.mem_toFinset.mp hcL) hnot
        rcases hcut with ⟨hl, hne⟩ | rfl
        · exact harm_210 hl hne (isMove_iff.mp hm).2
        · exact harm_600 (isMove_iff.mp hm).2
      exact absurd hpot (not_lt.mpr (hle c hc_nc c' (canMoveBool_of_isMove hm hnn')))
    refine ⟨fun hG ↦ haux configPotential (fun c hc c' hs ↦ ?_) (appliesG_iff.mp hG),
        haux repairedConfigPotential (fun c hc c' hs ↦ ?_)⟩
    · have hcC : c ∈ C := hL_sub (by
        have hchk : ([(2, 1, 0), (4, 0, 0), (5, 0, 0), (6, 1, 0), (7, 0, 0)] : List Coord).all
            (fun q ↦ opHS_L_list.contains q) = true := rfl
        exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hchk c hc)))
      have hc'not : c' ∉ C := (canMoveBool_spec hs).1
      have hd := configPotential_applyMove hcC hc'not
      have hle := (hL_no_drop c hc c' hs).1; omega
    · have hcC : c ∈ C := hL_sub (by
        have hchk : ([(2, 1, 0), (4, 0, 0), (5, 0, 0), (6, 1, 0), (7, 0, 0)] : List Coord).all
            (fun q ↦ opHS_L_list.contains q) = true := rfl
        exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hchk c hc)))
      have hc'not : c' ∉ C := (canMoveBool_spec hs).1
      have hd := repairedConfigPotential_applyMove hcC hc'not
      have hle := (hL_no_drop c hc c' hs).2; omega
  -- Bounding box, full clearing neighborhood `N`, maximizing `e = (4, 9, 0)`, potential increase
  have hbb_le : ∀ q : Coord, InBoundingBox C q →
      0 ≤ q.1 ∧ q.1 ≤ 9 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 9 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 4 := by
    intro q hbb
    obtain ⟨⟨a₁, ha₁, h1⟩, ⟨a₂, ha₂, h2⟩, ⟨a₃, ha₃, h3⟩, ⟨a₄, ha₄, h4⟩,
      ⟨a₅, ha₅, h5⟩, ⟨a₆, ha₆, h6⟩⟩ := inBoundingBox_iff.mp hbb
    have b₁ := hC_box a₁ ha₁; have b₂ := hC_box a₂ ha₂; have b₃ := hC_box a₃ ha₃
    have b₄ := hC_box a₄ ha₄; have b₅ := hC_box a₅ ha₅; have b₆ := hC_box a₆ ha₆
    omega
  have hallN : ∀ q : Coord, InClearingNeighborhood C P q → q ∈ C := by
    intro ⟨qx, qy, qz⟩ hN
    obtain ⟨hqz, _, ⟨p, hpP, hqp⟩, hbb⟩ := inClearingNeighborhood_iff.mp hN
    rw [hP_cubes, Finset.mem_singleton] at hpP; subst hpP
    have hbounds := hbb_le (qx, qy, qz) hbb
    dsimp only at hqz hbounds
    rcases gridAdj_cases (gridAdj_symm hqp) with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> try omega
    · have : (qx, qy, qz) = (6, 0, 1) := by ext <;> dsimp <;> omega
      rw [this]; exact (hmemC _).mpr rfl
    · have : (qx, qy, qz) = (4, 0, 1) := by ext <;> dsimp <;> omega
      rw [this]; exact (hmemC _).mpr rfl
    · have : (qx, qy, qz) = (5, 1, 1) := by ext <;> dsimp <;> omega
      rw [this]; exact (hmemC _).mpr rfl
  have h490_notC : (4, 9, 0) ∉ C := fun h ↦ by
    have hbad := (hmemC _).mp h
    have hf0 : opHS_list.contains (4, 9, 0) = false := rfl
    rw [hf0] at hbad; cases hbad
  refine ⟨hval, (hmemC _).mpr rfl, hunfin, hnoAE, hnoF_both.1, hnoF_both.2,
    ⟨R, L, isRoot_iff.mpr (fun _ ↦ mem_lowCompCubes_iff.mpr ⟨h000_low, rfl⟩), hfurL, hdist_RL,
      isClearLow_iff.mpr ⟨hCL_conn', hL_ne_R, P, hP_clear⟩, hP_clear,
      h500_inL, hnoG_both.1, hnoG_both.2, hallN⟩,
    h490_notC, ?_, Or.inl (by omega), ?_, ?_, ?_⟩
  · rw [inBoundingBox_iff]
    exact ⟨⟨(0, 0, 0), (hmemC _).mpr rfl, by norm_num⟩,
      ⟨(9, 5, 0), (hmemC _).mpr rfl, by norm_num⟩,
      ⟨(0, 0, 0), (hmemC _).mpr rfl, by norm_num⟩,
      ⟨(6, 9, 0), (hmemC _).mpr rfl, by norm_num⟩,
      ⟨(0, 0, 0), (hmemC _).mpr rfl, by norm_num⟩,
      ⟨(4, 0, 4), (hmemC _).mpr rfl, by norm_num⟩⟩
  · intro ⟨ex', ey', ez'⟩ _ _ hbb hor
    have hb := hbb_le (ex', ey', ez') hbb
    dsimp only at hb hor ⊢
    rcases lt_or_eq_of_le hb.2.2.2.1 with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by omega⟩
  · have hdiff := configPotential_applyMove (C := opHStrictCounterexample) (c := (5, 0, 0))
      (c' := (4, 9, 0)) ((hmemC _).mpr rfl) h490_notC
    have hp1 : cubePotential (5, 0, 0) = 5 := by
      rw [cubePotential_eq, cubeWeight_eval]; norm_num
    have hp2 : cubePotential (4, 9, 0) = 66 := by
      rw [cubePotential_eq, cubeWeight_eval]; norm_num
    omega
  · have hdiff := repairedConfigPotential_applyMove (C := opHStrictCounterexample) (c := (5, 0, 0))
      (c' := (4, 9, 0)) ((hmemC _).mpr rfl) h490_notC
    have hp1 : repairedCubePotential (5, 0, 0) = 5 := by
      rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
    have hp2 : repairedCubePotential (4, 9, 0) = 93 := by
      rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
    omega

end

end Papers.arxiv_2312_15096
