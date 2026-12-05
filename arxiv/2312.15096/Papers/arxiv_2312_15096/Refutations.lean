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
# Case-1 Repair of Operation (h) and Case-2 Refutation of Lemma 11

This module formalizes:
1. Operation (h) (`enum:pillar_i`, `main.tex:517-519`): a 7-cube counterexample to the literal
   disjunctive choice rule $e_x < x \lor e_y < y$
   (`counterexample_operationH_literal_increases_potential`) together with a sharp repair
   restricting $e$ to the rectangle $[0, x] \times [0, y] \setminus \{(x, y)\}$
   (`operationH_repaired_move`).
2. Height-1 clearing pillar obstruction (`height_one_clearing_pillar_neighborhood_nonempty`,
   `main.tex:548`) and the Case-2 disproof of **Lemma 11** (`lem:pillar_surrounded`,
   `main.tex:506-514`) via the 12-cube configuration `counterexample12`
   (`disproof_lemma_pillar_surrounded`).

## Main definitions

* `opHCounterexample`: 7-cube valid configuration witnessing that literal Operation (h) can increase
  both $\Pi_\C$ and $\widetilde{\Pi}_\C$.
* `counterexample12`: 12-cube valid configuration refuting Lemma 11 (`lem:pillar_surrounded`).

## Main results

* `not_isConnected_of_rank_gap`: rank-gap disconnection criterion for induced paths.
* `counterexample_operationH_literal_increases_potential`: literal $e_x < x \lor e_y < y$ choice in
  Operation (h) increases both `configPotential` and `repairedConfigPotential`.
* `operationH_repaired_move`: sharp repair of Operation (h) on $[0, x] \times [0, y] \setminus
  \{(x, y)\}$, moving $(x, y, 0)$ to $e$ via $z = -1$ (or a single slide) in
  $m = (x - e_x) + (y - e_y)$ valid moves with $m \le \Pi_\C - \Pi_{\C'}$ and
  $m \le \widetilde{\Pi}_\C - \widetilde{\Pi}_{\C'}$.
* `height_one_clearing_pillar_neighborhood_nonempty`: any height-1 clearing pillar has at least one
  occupied cell in its clearing neighborhood $N$.
* `disproof_lemma_pillar_surrounded`: Case-2 disproof of Lemma 11 under all standing and local
  hypotheses (under both $\Pi_\C$ and $\widetilde{\Pi}_\C$).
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

/-- Horizontal slide of a moving cube along `z = -1` in decreasing `x` underneath `z = 0`. -/
private theorem slide_neg_z_x_down {E : Finset Coord} (hE : IsConnected E)
    (hnnE : IsNonneg E) {y x₀ : ℤ} :
    ∀ (n : ℕ),
      (∀ i : ℤ, x₀ - n ≤ i → i ≤ x₀ → (i, y, 0) ∈ E) →
      IsMoveSeq n (insert (x₀, y, -1) E) (insert (x₀ - n, y, -1) E) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.cast_zero, sub_zero]
    exact IsMoveSeq.refl _
  | succ k ih =>
    intro hrow
    have hprev := ih (fun i h1 h2 ↦ hrow i (by omega) h2)
    have hnot1 : (x₀ - k, y, -1) ∉ E := fun hm ↦ by have := (hnnE.mem hm).2.2; dsimp at this; omega
    have hnot2 : (x₀ - (k + 1 : ℕ), y, -1) ∉ insert (x₀ - k, y, -1) E := by
      rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, fun hm ↦ ?_⟩
      have := (hnnE.mem hm).2.2; dsimp at this; omega
    have hside : IsSide (x₀ - k) y (x₀ - (k + 1 : ℕ)) y := by
      rw [isSide_iff]; push_cast; ring_nf; norm_num
    have hm : IsMove (insert (x₀ - k, y, -1) E) (x₀ - k, y, -1) (x₀ - (k + 1 : ℕ), y, -1) :=
      isMove_horiz_slide hside (Or.inl (by ring)) (Finset.mem_insert_self _ _) hnot2
        (Finset.mem_insert_of_mem (hrow (x₀ - k) (by omega) (by omega)))
        (Finset.mem_insert_of_mem (hrow (x₀ - (k + 1 : ℕ)) (by omega) (by omega)))
        (by rwa [Finset.erase_insert hnot1])
    have h1 := hm.toSeq
    rw [applyMove_insert hnot1] at h1
    exact hprev.trans h1

/-- Horizontal slide of a moving cube along `z = -1` in decreasing `y` underneath `z = 0`. -/
private theorem slide_neg_z_y_down {E : Finset Coord} (hE : IsConnected E)
    (hnnE : IsNonneg E) {x y₀ : ℤ} :
    ∀ (n : ℕ),
      (∀ j : ℤ, y₀ - n ≤ j → j ≤ y₀ → (x, j, 0) ∈ E) →
      IsMoveSeq n (insert (x, y₀, -1) E) (insert (x, y₀ - n, -1) E) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.cast_zero, sub_zero]
    exact IsMoveSeq.refl _
  | succ k ih =>
    intro hcol
    have hprev := ih (fun j h1 h2 ↦ hcol j (by omega) h2)
    have hnot1 : (x, y₀ - k, -1) ∉ E := fun hm ↦ by have := (hnnE.mem hm).2.2; dsimp at this; omega
    have hnot2 : (x, y₀ - (k + 1 : ℕ), -1) ∉ insert (x, y₀ - k, -1) E := by
      rw [Finset.mem_insert]; push Not
      refine ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, fun hm ↦ ?_⟩
      have := (hnnE.mem hm).2.2; dsimp at this; omega
    have hside : IsSide x (y₀ - k) x (y₀ - (k + 1 : ℕ)) := by
      rw [isSide_iff]; push_cast; ring_nf; norm_num
    have hm : IsMove (insert (x, y₀ - k, -1) E) (x, y₀ - k, -1) (x, y₀ - (k + 1 : ℕ), -1) :=
      isMove_horiz_slide hside (Or.inl (by ring)) (Finset.mem_insert_self _ _) hnot2
        (Finset.mem_insert_of_mem (hcol (y₀ - k) (by omega) (by omega)))
        (Finset.mem_insert_of_mem (hcol (y₀ - (k + 1 : ℕ)) (by omega) (by omega)))
        (by rwa [Finset.erase_insert hnot1])
    have h1 := hm.toSeq
    rw [applyMove_insert hnot1] at h1
    exact hprev.trans h1

/-- Convex transition from `(x, y, 0)` down to `(x', y', -1)` around `(x', y', 0) ∈ E`. -/
private theorem convex_zero_to_neg_one {E : Finset Coord} (hE : IsConnected E)
    (hnnE : IsNonneg E) {x y x' y' : ℤ} (hside : IsSide x y x' y')
    (hnot0 : (x, y, 0) ∉ E) (hpiv : (x', y', 0) ∈ E) :
    IsMove (insert (x, y, 0) E) (x, y, 0) (x', y', -1) := by
  have hnot_t : (x', y', -1) ∉ insert (x, y, 0) E := by
    rw [Finset.mem_insert]; push Not
    exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
      fun hm ↦ by have := (hnnE.mem hm).2.2; dsimp at this; omega⟩
  have hnot_b : (x, y, -1) ∉ insert (x, y, 0) E := by
    rw [Finset.mem_insert]; push Not
    exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
      fun hm ↦ by have := (hnnE.mem hm).2.2; dsimp at this; omega⟩
  rw [isMove_iff]
  refine ⟨Or.inr (isConvexTransition_iff.mpr ⟨Finset.mem_insert_self _ _, hnot_t,
    (x', y', 0), (x, y, -1), (isFourCycle_iff _ _ _ _).mpr ⟨by
        intro h; simp only [Prod.mk.injEq] at h; omega,
      by intro h; simp only [Prod.mk.injEq] at h; omega,
      gridAdj_horiz hside, gridAdj_vert_pred, gridAdj_horiz (isSide_symm hside),
      gridAdj_vert_succ⟩,
    Finset.mem_insert_of_mem hpiv, hnot_b⟩), by rwa [Finset.erase_insert hnot0]⟩

/-- Convex transition from `(x', y', -1)` up to `(x, y, 0) ∉ E` around `(x', y', 0) ∈ E`. -/
private theorem convex_neg_one_to_zero {E : Finset Coord} (hE : IsConnected E)
    (hnnE : IsNonneg E) {x y x' y' : ℤ} (hside : IsSide x' y' x y)
    (hnot_target : (x, y, 0) ∉ E) (hpiv : (x', y', 0) ∈ E) :
    IsMove (insert (x', y', -1) E) (x', y', -1) (x, y, 0) := by
  have hnot_src : (x', y', -1) ∉ E := fun hm ↦ by
    have := (hnnE.mem hm).2.2; dsimp at this; omega
  have hnot_t : (x, y, 0) ∉ insert (x', y', -1) E := by
    rw [Finset.mem_insert]; push Not
    exact ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, hnot_target⟩
  have hnot_b : (x, y, -1) ∉ insert (x', y', -1) E := by
    rw [Finset.mem_insert]; push Not
    refine ⟨fun h ↦ by
        simp only [Prod.mk.injEq] at h
        exact isSide_ne hside (Prod.ext h.1.symm h.2.1.symm),
      fun hm ↦ by have := (hnnE.mem hm).2.2; dsimp at this; omega⟩
  rw [isMove_iff]
  refine ⟨Or.inr (isConvexTransition_iff.mpr ⟨Finset.mem_insert_self _ _, hnot_t,
    (x', y', 0), (x, y, -1), (isFourCycle_iff _ _ _ _).mpr ⟨by
        intro h; simp only [Prod.mk.injEq] at h; omega,
      by intro h; simp only [Prod.mk.injEq] at h; omega,
      gridAdj_vert_succ, gridAdj_horiz hside, gridAdj_vert_pred,
      gridAdj_horiz (isSide_symm hside)⟩,
    Finset.mem_insert_of_mem hpiv, hnot_b⟩), by rwa [Finset.erase_insert hnot_src]⟩

/-! ### Section 1: Operation (h) (`enum:pillar_i`, `main.tex:517-519`) — Case-1 Witness & Repair -/

/-- A 7-cube valid configuration where the literal disjunctive condition $e_x < x \lor e_y < y$
in Operation (h) (`enum:pillar_i`, `main.tex:517-519`) selects $e = (1, 1, 0)$ for $(x, y, 0) =
(2, 0, 0)$, strictly increasing both `configPotential` and `repairedConfigPotential`. -/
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

/-- Case-1 witness for Operation (h) (`enum:pillar_i`, `main.tex:517-519`): on
`opHCounterexample`, all cells of $N$ around the clearing pillar $P = \pillar{2}{0}{1}{1}$ are
present, and the unique empty cell $e = (e_x, e_y, 0)$ in the bounding box with
$e_x < 2 \lor e_y < 0$ maximizing $(e_y, e_x)$ is $e = (1, 1, 0)$, which strictly increases both
`configPotential` and `repairedConfigPotential` when replacing $(2, 0, 0)$. -/
theorem counterexample_operationH_literal_increases_potential :
    let C := opHCounterexample
    let P : Subpillar := ⟨2, 0, 1, 1, le_rfl⟩
    IsValidConfig C ∧
    (∃ (R L : LowComp C), IsRoot C R ∧ IsClearLow C R L ∧ IsClearingSubpillar C L P ∧
      (2, 0, 0) ∈ lowCompCubes C L ∧
      (∀ q : Coord, InClearingNeighborhood C P q → q ∈ C)) ∧
    let e : Coord := (1, 1, 0)
    e ∉ C ∧ InBoundingBox C e ∧ (e.1 < P.x ∨ e.2.1 < P.y) ∧
    (∀ e' : Coord, e'.2.2 = 0 → e' ∉ C → InBoundingBox C e' → (e'.1 < P.x ∨ e'.2.1 < P.y) →
      e'.2.1 < e.2.1 ∨ (e'.2.1 = e.2.1 ∧ e'.1 ≤ e.1)) ∧
    configPotential C < configPotential (applyMove C (2, 0, 0) e) ∧
    repairedConfigPotential C < repairedConfigPotential (applyMove C (2, 0, 0) e) := by
  dsimp only
  let C := opHCounterexample
  let P : Subpillar := ⟨2, 0, 1, 1, le_rfl⟩
  have hC_list : C = ([(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (2, 1, 1), (2, 0, 1),
      (2, 0, 0)] : List Coord).toFinset := by decide
  have hconn : IsConnected C := by
    rw [hC_list]; exact isConnected_of_list_decide (by decide) (by decide)
  have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
  have hval : IsValidConfig C := isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩
  have hlow_eq : lowCubes C = {(0, 0, 0), (2, 0, 0)} := by
    ext c; rw [mem_lowCubes]; constructor
    · rintro ⟨hc, hz⟩
      exact (by decide : ∀ x ∈ C, x.2.2 = 0 → x ∈ ({(0, 0, 0), (2, 0, 0)} : Finset Coord)) c hc hz
    · intro hc
      exact (by decide : ∀ x ∈ ({(0, 0, 0), (2, 0, 0)} : Finset Coord), x ∈ C ∧ x.2.2 = 0) c hc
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
    ext c
    rw [mem_lowCompCubes_iff, Finset.mem_singleton]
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
    ext ⟨cx, cy, cz⟩
    rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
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
      simp only [Prod.mk.injEq] at h
    · omega
    · have : (qx, qy, qz) = (1, 0, 1) := by ext <;> dsimp <;> omega
      rw [this]; decide
    · have : (qx, qy, qz) = (2, 1, 1) := by ext <;> dsimp <;> omega
      rw [this]; decide
    · omega
    · omega
    · omega
  refine ⟨hval, ⟨R, L, isRoot_iff.mpr (fun _ ↦ mem_lowCompCubes_iff.mpr ⟨h000_low, rfl⟩),
    isClearLow_iff.mpr ⟨hCL_conn, hR_ne_L, P, hP_clear⟩, hP_clear,
    by rw [hL_cubes]; simp, hallN⟩, by decide, ?_, Or.inl (by omega), ?_, ?_, ?_⟩
  · rw [inBoundingBox_iff]
    exact ⟨⟨(0, 0, 0), by decide, by norm_num⟩, ⟨(2, 0, 0), by decide, by norm_num⟩,
      ⟨(0, 0, 0), by decide, by norm_num⟩, ⟨(1, 1, 1), by decide, by norm_num⟩,
      ⟨(0, 0, 0), by decide, by norm_num⟩, ⟨(0, 0, 1), by decide, by norm_num⟩⟩
  · intro e' _ _ hbb hor
    have hb := hbb_le e' hbb
    omega
  · have hdiff := configPotential_applyMove (C := opHCounterexample) (c := (2, 0, 0))
      (c' := (1, 1, 0)) (by decide) (by decide)
    have hp1 : cubePotential (2, 0, 0) = 2 := by
      rw [cubePotential_eq, cubeWeight_eval]; norm_num
    have hp2 : cubePotential (1, 1, 0) = 6 := by
      rw [cubePotential_eq, cubeWeight_eval]; norm_num
    omega
  · have hdiff := repairedConfigPotential_applyMove (C := opHCounterexample) (c := (2, 0, 0))
      (c' := (1, 1, 0)) (by decide) (by decide)
    have hp1 : repairedCubePotential (2, 0, 0) = 2 := by
      rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
    have hp2 : repairedCubePotential (1, 1, 0) = 8 := by
      rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
    omega

/-- **Sharp repair of Operation (h)** (`enum:pillar_i`, `main.tex:517-519`): under the standing
hypotheses of Operation (h) with $(0, 0, 0) \in \C$, a non-cut cube $(x, y, 0) \in L$ (automatic
when $L = \{(x, y, 0)\}$), and all cells of $N$ around the clearing pillar
$P = \pillar{x}{y}{1}{z_t}$ present in $\C$, restricting the empty target $e = (e_x, e_y, 0) \notin
\C$ to the rectangle $[0, x] \times [0, y] \setminus \{(x, y)\}$ guarantees existence of a
lexicographically maximal empty cell $e$ and a valid move sequence via $z = -1$ (or a single slide)
from $\C$ to $\mathrm{applyMove}(\C, (x, y, 0), e)$ of length $m = (x - e_x) + (y - e_y) \ge 1$
that preserves nonnegativity and strictly reduces both $\Pi_\C$ and $\widetilde{\Pi}_\C$ by at
least $m$. -/
theorem operationH_repaired_move {C : Finset Coord} (hval : IsValidConfig C)
    (h000 : (0, 0, 0) ∈ C)
    {R L : LowComp C} (hR : IsRoot C R) (hclear : IsClearLow C R L)
    {P : Subpillar} (hP : IsClearingSubpillar C L P) (hPzb : P.zb = 1)
    (hallN : ∀ q : Coord, InClearingNeighborhood C P q → q ∈ C)
    (hxyL : (P.x, P.y, 0) ∈ lowCompCubes C L)
    (hnc : IsConnected (C.erase (P.x, P.y, 0))) :
    ∃ (ex ey : ℤ) (m : ℕ),
      0 ≤ ex ∧ ex ≤ P.x ∧ 0 ≤ ey ∧ ey ≤ P.y ∧ (ex, ey) ≠ (P.x, P.y) ∧
      (ex, ey, 0) ∉ C ∧
      IsMoveSeq m C (applyMove C (P.x, P.y, 0) (ex, ey, 0)) ∧
      IsNonneg (applyMove C (P.x, P.y, 0) (ex, ey, 0)) ∧
      (m : ℤ) = (P.x - ex) + (P.y - ey) ∧
      (m : ℤ) ≤ configPotential C - configPotential (applyMove C (P.x, P.y, 0) (ex, ey, 0)) ∧
      (m : ℤ) ≤ repairedConfigPotential C -
        repairedConfigPotential (applyMove C (P.x, P.y, 0) (ex, ey, 0)) := by
  have hxyC : (P.x, P.y, 0) ∈ C := lowCompCubes_subset_C L hxyL
  have hxy_nn := hval.nonneg.mem hxyC
  dsimp only at hxy_nn
  have hL_ne_R : L ≠ R := (isClearLow_iff.mp hclear).2.1
  let rect : Finset Coord :=
    (Finset.Icc (0 : ℤ) P.x ×ˢ Finset.Icc (0 : ℤ) P.y).image fun p ↦ (p.1, p.2, 0)
  let empties : Finset Coord := rect.filter fun q ↦ q ∉ C
  have mem_rect_iff : ∀ q : Coord, q ∈ rect ↔
      0 ≤ q.1 ∧ q.1 ≤ P.x ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ P.y ∧ q.2.2 = 0 := by
    intro ⟨qx, qy, qz⟩
    simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl, rfl⟩; exact ⟨h1, h2, h3, h4, rfl⟩
    · rintro ⟨h1, h2, h3, h4, rfl⟩; exact ⟨(qx, qy), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl, rfl⟩
  have hemp_ne : empties.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i j : ℤ, 0 ≤ i → i ≤ P.x → 0 ≤ j → j ≤ P.y → (i, j, 0) ∈ C := by
      intro i j h1 h2 h3 h4
      by_contra hnot
      have hm : (i, j, 0) ∈ empties :=
        Finset.mem_filter.mpr ⟨(mem_rect_iff _).mpr ⟨h1, h2, h3, h4, rfl⟩, hnot⟩
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    have h000R : (0, 0, 0) ∈ lowCompCubes C R := isRoot_iff.mp hR h000
    have hwalk_x : ∀ (n : ℕ), (n : ℤ) ≤ P.x → ((n : ℤ), 0, 0) ∈ lowCompCubes C R := by
      intro n
      induction n with
      | zero => intro _; simpa using h000R
      | succ k ih =>
        intro hk
        refine mem_lowCompCubes_of_adj (ih (by omega))
          (hall (k + 1 : ℕ) 0 (by omega) hk le_rfl hxy_nn.2.1) rfl ?_
        rw [gridAdj_iff]; dsimp; ring_nf; norm_num
    have hx0R : (P.x, 0, 0) ∈ lowCompCubes C R := by
      have h := hwalk_x P.x.toNat (by omega)
      rwa [show (P.x.toNat : ℤ) = P.x by omega] at h
    have hwalk_y : ∀ (n : ℕ), (n : ℤ) ≤ P.y → (P.x, (n : ℤ), 0) ∈ lowCompCubes C R := by
      intro n
      induction n with
      | zero => intro _; simpa using hx0R
      | succ k ih =>
        intro hk
        refine mem_lowCompCubes_of_adj (ih (by omega))
          (hall P.x (k + 1 : ℕ) hxy_nn.1 le_rfl (by omega) hk) rfl ?_
        rw [gridAdj_iff]; dsimp; ring_nf; norm_num
    have hxyR : (P.x, P.y, 0) ∈ lowCompCubes C R := by
      have h := hwalk_y P.y.toNat (by omega)
      rwa [show (P.y.toNat : ℤ) = P.y by omega] at h
    exact hL_ne_R ((mem_lowCompCubes_iff.mp hxyL).2.symm.trans (mem_lowCompCubes_iff.mp hxyR).2)
  obtain ⟨e_y, he_y, hmax_y⟩ := Finset.exists_max_image empties (fun q ↦ q.2.1) hemp_ne
  let empY := empties.filter fun q ↦ q.2.1 = e_y.2.1
  have hempY_ne : empY.Nonempty := ⟨e_y, Finset.mem_filter.mpr ⟨he_y, rfl⟩⟩
  obtain ⟨e, heY, hmax_x⟩ := Finset.exists_max_image empY (fun q ↦ q.1) hempY_ne
  obtain ⟨he_emp, he_yeq⟩ := Finset.mem_filter.mp heY
  obtain ⟨he_rect, he_notC⟩ := Finset.mem_filter.mp he_emp
  rcases e with ⟨ex, ey, ez⟩
  obtain ⟨hex0, hexle, hey0, heyle, hez0⟩ := (mem_rect_iff (ex, ey, ez)).mp he_rect
  dsimp only at hex0 hexle hey0 heyle hez0 he_yeq
  subst hez0
  have hne_xy : (ex, ey) ≠ (P.x, P.y) := fun h ↦ by
    simp only [Prod.mk.injEq] at h
    exact he_notC (h.1 ▸ h.2 ▸ hxyC)
  have hcol_full : ∀ j : ℤ, ey < j → j ≤ P.y → (P.x, j, 0) ∈ C := by
    intro j hj1 hj2
    by_contra hnot
    have hm : (P.x, j, 0) ∈ empties :=
      Finset.mem_filter.mpr ⟨(mem_rect_iff _).mpr ⟨hxy_nn.1, le_rfl, by dsimp; omega, hj2, rfl⟩,
        hnot⟩
    have := hmax_y _ hm; dsimp at this; omega
  have hrow_full : ∀ i : ℤ, ex < i → i ≤ P.x → (i, ey, 0) ∈ C := by
    intro i hi1 hi2
    by_contra hnot
    have hm : (i, ey, 0) ∈ empY := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(mem_rect_iff _).mpr ⟨by dsimp; omega, hi2, hey0, heyle, rfl⟩, hnot⟩,
        he_yeq⟩
    have := hmax_x _ hm; dsimp at this; omega
  let E := C.erase (P.x, P.y, 0)
  have hnnE : IsNonneg E :=
    isNonneg_iff.mpr fun q hq ↦ hval.nonneg.mem (Finset.mem_of_mem_erase hq)
  have hnot0E : (P.x, P.y, 0) ∉ E := Finset.notMem_erase _ _
  have hC_eq : C = insert (P.x, P.y, 0) E := (Finset.insert_erase hxyC).symm
  have htarget_eq : applyMove C (P.x, P.y, 0) (ex, ey, 0) = insert (ex, ey, 0) E := by
    ext q; simp only [E, mem_applyMove, Finset.mem_insert, Finset.mem_erase]
  have hP1P : (P.x, P.y, 1) ∈ P.cubes := by
    rw [Subpillar.mem_cubes_iff]; dsimp; have := P.hle; omega
  have hP1C : (P.x, P.y, 1) ∈ C :=
    (Finset.mem_sdiff.mp ((isClearingPillar_iff.mp hP).1.subset hP1P)).1
  have hbb_rect : ∀ q : Coord, 0 ≤ q.1 → q.1 ≤ P.x → 0 ≤ q.2.1 → q.2.1 ≤ P.y →
      0 ≤ q.2.2 → q.2.2 ≤ 1 → InBoundingBox C q := fun q h1 h2 h3 h4 h5 h6 ↦
    inBoundingBox_iff.mpr ⟨⟨(0, 0, 0), h000, h1⟩, ⟨(P.x, P.y, 0), hxyC, h2⟩,
      ⟨(0, 0, 0), h000, h3⟩, ⟨(P.x, P.y, 0), hxyC, h4⟩,
      ⟨(0, 0, 0), h000, h5⟩, ⟨(P.x, P.y, 1), hP1C, h6⟩⟩
  have hnot_exE : (ex, ey, 0) ∉ E := fun hm ↦ he_notC (Finset.mem_of_mem_erase hm)
  let m : ℕ := ((P.x - ex) + (P.y - ey)).toNat
  have hm_eq : (m : ℤ) = (P.x - ex) + (P.y - ey) := by omega
  have hseq : IsMoveSeq m C (applyMove C (P.x, P.y, 0) (ex, ey, 0)) := by
    rw [htarget_eq, hC_eq]
    by_cases hy_eq : ey = P.y
    · have hxlt : ex < P.x := by
        by_contra hge; exact hne_xy (Prod.ext (by omega) hy_eq)
      by_cases hx1 : ex = P.x - 1
      · have hm1 : m = 1 := by omega
        rw [hm1]
        have hN : InClearingNeighborhood C P (P.x - 1, P.y, 1) := by
          refine inClearingNeighborhood_iff.mpr ⟨rfl, ?_, ⟨(P.x, P.y, 1), hP1P, ?_⟩,
            hbb_rect _ (by omega) (by omega) hxy_nn.2.1 le_rfl (by norm_num) le_rfl⟩
          · intro hm; rw [Subpillar.mem_cubes_iff] at hm; dsimp at hm; omega
          · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
        have hsup2 : (P.x - 1, P.y, 1) ∈ C := hallN _ hN
        have hside : IsSide P.x P.y ex ey := by rw [isSide_iff, hx1, hy_eq]; ring_nf; norm_num
        have hmove : IsMove (insert (P.x, P.y, 0) E) (P.x, P.y, 0) (ex, ey, 0) :=
          isMove_horiz_slide hside (z' := 1) (Or.inl rfl) (Finset.mem_insert_self _ _)
            (by rw [← hC_eq]; exact he_notC)
            (by rw [← hC_eq]; exact hP1C)
            (by rw [← hC_eq, hx1, hy_eq]; exact hsup2)
            (by rwa [Finset.erase_insert hnot0E])
        have h1 := hmove.toSeq
        rwa [applyMove_insert hnot0E] at h1
      · have hside1 : IsSide P.x P.y (P.x - 1) P.y := by rw [isSide_iff]; ring_nf; norm_num
        have hpiv1 : (P.x - 1, P.y, 0) ∈ E := Finset.mem_erase.mpr
          ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
            by rw [← hy_eq]; exact hrow_full (P.x - 1) (by omega) (by omega)⟩
        have hstep1 := (convex_zero_to_neg_one hnc hnnE hside1 hnot0E hpiv1).toSeq
        rw [applyMove_insert hnot0E] at hstep1
        let k := (P.x - 1 - (ex + 1)).toNat
        have hk_eq : P.x - 1 - (k : ℤ) = ex + 1 := by omega
        have hstep2 := slide_neg_z_x_down hnc hnnE (y := P.y) (x₀ := P.x - 1) k
          (fun i hi1 hi2 ↦ Finset.mem_erase.mpr ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
            by rw [← hy_eq]; exact hrow_full i (by omega) (by omega)⟩)
        rw [hk_eq] at hstep2
        have hside2 : IsSide (ex + 1) P.y ex ey := by rw [isSide_iff, hy_eq]; ring_nf; norm_num
        have hpiv2 : (ex + 1, P.y, 0) ∈ E := Finset.mem_erase.mpr
          ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
            by rw [← hy_eq]; exact hrow_full (ex + 1) (by omega) (by omega)⟩
        have hnot_ex1 : (ex + 1, P.y, -1) ∉ E := fun hm ↦ by
          have := (hnnE.mem hm).2.2; dsimp at this; omega
        have hstep3 := (convex_neg_one_to_zero hnc hnnE hside2 hnot_exE hpiv2).toSeq
        rw [applyMove_insert hnot_ex1] at hstep3
        have htot := (hstep1.trans hstep2).trans hstep3
        rwa [show 1 + k + 1 = m by omega] at htot
    · by_cases hx_eq : ex = P.x
      · have hylt : ey < P.y := lt_of_le_of_ne heyle hy_eq
        by_cases hy1 : ey = P.y - 1
        · have hm1 : m = 1 := by omega
          rw [hm1]
          have hN : InClearingNeighborhood C P (P.x, P.y - 1, 1) := by
            refine inClearingNeighborhood_iff.mpr ⟨rfl, ?_, ⟨(P.x, P.y, 1), hP1P, ?_⟩,
              hbb_rect _ hxy_nn.1 le_rfl (by dsimp; omega) (by dsimp; omega) (by norm_num) le_rfl⟩
            · intro hm; rw [Subpillar.mem_cubes_iff] at hm; dsimp at hm; omega
            · rw [gridAdj_iff]; dsimp; ring_nf; norm_num
          have hsup2 : (P.x, P.y - 1, 1) ∈ C := hallN _ hN
          have hside : IsSide P.x P.y ex ey := by rw [isSide_iff, hx_eq, hy1]; ring_nf; norm_num
          have hmove : IsMove (insert (P.x, P.y, 0) E) (P.x, P.y, 0) (ex, ey, 0) :=
            isMove_horiz_slide hside (z' := 1) (Or.inl rfl) (Finset.mem_insert_self _ _)
              (by rw [← hC_eq]; exact he_notC)
              (by rw [← hC_eq]; exact hP1C)
              (by rw [← hC_eq, hx_eq, hy1]; exact hsup2)
              (by rwa [Finset.erase_insert hnot0E])
          have h1 := hmove.toSeq
          rwa [applyMove_insert hnot0E] at h1
        · have hside1 : IsSide P.x P.y P.x (P.y - 1) := by rw [isSide_iff]; ring_nf; norm_num
          have hpiv1 : (P.x, P.y - 1, 0) ∈ E := Finset.mem_erase.mpr
            ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
              hcol_full (P.y - 1) (by omega) (by omega)⟩
          have hstep1 := (convex_zero_to_neg_one hnc hnnE hside1 hnot0E hpiv1).toSeq
          rw [applyMove_insert hnot0E] at hstep1
          let k := (P.y - 1 - (ey + 1)).toNat
          have hk_eq : P.y - 1 - (k : ℤ) = ey + 1 := by omega
          have hstep2 := slide_neg_z_y_down hnc hnnE (x := P.x) (y₀ := P.y - 1) k
            (fun j hj1 hj2 ↦ Finset.mem_erase.mpr
              ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
                hcol_full j (by omega) (by omega)⟩)
          rw [hk_eq] at hstep2
          have hside2 : IsSide P.x (ey + 1) ex ey := by rw [isSide_iff, hx_eq]; ring_nf; norm_num
          have hpiv2 : (P.x, ey + 1, 0) ∈ E := Finset.mem_erase.mpr
            ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
              hcol_full (ey + 1) (by omega) (by omega)⟩
          have hnot_ey1 : (P.x, ey + 1, -1) ∉ E := fun hm ↦ by
            have := (hnnE.mem hm).2.2; dsimp at this; omega
          have hstep3 := (convex_neg_one_to_zero hnc hnnE hside2 hnot_exE hpiv2).toSeq
          rw [applyMove_insert hnot_ey1] at hstep3
          have htot := (hstep1.trans hstep2).trans hstep3
          rwa [show 1 + k + 1 = m by omega] at htot
      · have hxlt : ex < P.x := lt_of_le_of_ne hexle hx_eq
        have hylt : ey < P.y := lt_of_le_of_ne heyle hy_eq
        have hcolE : ∀ j : ℤ, ey ≤ j → j ≤ P.y - 1 → (P.x, j, 0) ∈ E := by
          intro j hj1 hj2
          refine Finset.mem_erase.mpr ⟨by intro h; simp only [Prod.mk.injEq] at h; omega, ?_⟩
          by_cases hje : j = ey
          · rw [hje]; exact hrow_full P.x hxlt le_rfl
          · exact hcol_full j (by omega) (by omega)
        have hrowE : ∀ i : ℤ, ex + 1 ≤ i → i ≤ P.x → (i, ey, 0) ∈ E := fun i hi1 hi2 ↦
          Finset.mem_erase.mpr ⟨by intro h; simp only [Prod.mk.injEq] at h; omega,
            hrow_full i (by omega) hi2⟩
        have hside1 : IsSide P.x P.y P.x (P.y - 1) := by rw [isSide_iff]; ring_nf; norm_num
        have hstep1 :=
          (convex_zero_to_neg_one hnc hnnE hside1 hnot0E (hcolE (P.y - 1) (by omega) le_rfl)).toSeq
        rw [applyMove_insert hnot0E] at hstep1
        let ky := (P.y - 1 - ey).toNat
        have hky_eq : P.y - 1 - (ky : ℤ) = ey := by omega
        have hstep2 := slide_neg_z_y_down hnc hnnE (x := P.x) (y₀ := P.y - 1) ky
          (fun j hj1 hj2 ↦ hcolE j (by omega) hj2)
        rw [hky_eq] at hstep2
        let kx := (P.x - (ex + 1)).toNat
        have hkx_eq : P.x - (kx : ℤ) = ex + 1 := by omega
        have hstep3 := slide_neg_z_x_down hnc hnnE (y := ey) (x₀ := P.x) kx
          (fun i hi1 hi2 ↦ hrowE i (by omega) hi2)
        rw [hkx_eq] at hstep3
        have hside2 : IsSide (ex + 1) ey ex ey := by rw [isSide_iff]; ring_nf; norm_num
        have hnot_ex1 : (ex + 1, ey, -1) ∉ E := fun hm ↦ by
          have := (hnnE.mem hm).2.2; dsimp at this; omega
        have hstep4 :=
          (convex_neg_one_to_zero hnc hnnE hside2 hnot_exE (hrowE (ex + 1) le_rfl (by omega))).toSeq
        rw [applyMove_insert hnot_ex1] at hstep4
        have htot := ((hstep1.trans hstep2).trans hstep3).trans hstep4
        rwa [show 1 + ky + kx + 1 = m by omega] at htot
  have hnn' : IsNonneg (applyMove C (P.x, P.y, 0) (ex, ey, 0)) := by
    rw [isNonneg_iff]; intro q hq
    rcases mem_applyMove.mp hq with rfl | ⟨_, hqC⟩
    · exact ⟨hex0, hey0, le_rfl⟩
    · exact hval.nonneg.mem hqC
  have hw_le : cubeWeight (ex, ey, 0) ≤ cubeWeight (P.x, P.y, 0) :=
    cubeWeight_mono le_rfl le_rfl (Or.inr heyle)
  have hw_pos : 1 ≤ cubeWeight (ex, ey, 0) := by
    rw [cubeWeight_eval]; split_ifs <;> omega
  have hpot1 : (m : ℤ) ≤
      configPotential C - configPotential (applyMove C (P.x, P.y, 0) (ex, ey, 0)) := by
    have hd := configPotential_applyMove hxyC he_notC
    have hp1 : cubePotential (P.x, P.y, 0) = cubeWeight (P.x, P.y, 0) * (P.x + 2 * P.y) := by
      rw [cubePotential_eq]; ring
    have hp2 : cubePotential (ex, ey, 0) = cubeWeight (ex, ey, 0) * (ex + 2 * ey) := by
      rw [cubePotential_eq]; ring
    nlinarith
  have hpot2 : (m : ℤ) ≤ repairedConfigPotential C -
      repairedConfigPotential (applyMove C (P.x, P.y, 0) (ex, ey, 0)) := by
    have hd := repairedConfigPotential_applyMove hxyC he_notC
    have hp1 : repairedCubePotential (P.x, P.y, 0) =
        cubeWeight (P.x, P.y, 0) * (P.x + 3 * P.y) := by
      rw [repairedCubePotential_eq]; ring
    have hp2 : repairedCubePotential (ex, ey, 0) =
        cubeWeight (ex, ey, 0) * (ex + 3 * ey) := by
      rw [repairedCubePotential_eq]; ring
    nlinarith
  exact ⟨ex, ey, m, hex0, hexle, hey0, heyle, hne_xy, he_notC, hseq, hnn', hm_eq, hpot1, hpot2⟩

/-! ### Section 2: Height-1 Obstruction and Case-2 Disproof of Lemma 11 (`lem:pillar_surrounded`) -/

/-- Any height-1 clearing pillar $P = \pillar{x}{y}{1}{1}$ of a clear low component $L$ must have
at least one occupied cell in its clearing neighborhood $N$ (`main.tex:548`, Fig. 7 right). -/
theorem height_one_clearing_pillar_neighborhood_nonempty {C : Finset Coord}
    {R L : LowComp C} (hclear : IsClearLow C R L)
    {P : Subpillar} (hP : IsClearingSubpillar C L P) (hzb : P.zb = 1) (hzt : P.zt = 1) :
    ∃ q ∈ C, InClearingNeighborhood C P q := by
  obtain ⟨hCL_conn, hL_ne_R, _⟩ := isClearLow_iff.mp hclear
  obtain ⟨hP_CL, _, hL_adj_P⟩ := isClearingPillar_iff.mp hP
  have hP_sing : P.cubes = {(P.x, P.y, 1)} := by
    ext ⟨cx, cy, cz⟩
    rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
    simp only [Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by omega⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega, by omega⟩⟩
  obtain ⟨u, huL, p, hpP, hup⟩ := setsAdj_iff.mp hL_adj_P
  rw [hP_sing, Finset.mem_singleton] at hpP; subst hpP
  have huz : u.2.2 = 0 := (mem_lowCubes.mp (mem_lowCompCubes_iff.mp huL).1).2
  have hu_eq : u = (P.x, P.y, 0) := by
    rcases gridAdj_cases (gridAdj_symm hup) with h | h | h | h | h | h <;>
      (rcases u with ⟨ux, uy, uz⟩; simp only [Prod.mk.injEq] at h ⊢; dsimp at huz; omega)
  have h0L : (P.x, P.y, 0) ∈ lowCompCubes C L := hu_eq ▸ huL
  obtain ⟨r, hrR⟩ := (isConnected_lhCubes (.inl R)).nonempty
  rw [lhCubes_inl] at hrR
  have hrC : r ∈ C := lowCompCubes_subset_C R hrR
  have hrz : r.2.2 = 0 := (mem_lowCubes.mp (mem_lowCompCubes_iff.mp hrR).1).2
  have hrNotL : r ∉ lowCompCubes C L := fun hrL ↦
    hL_ne_R ((mem_lowCompCubes_iff.mp hrL).2.symm.trans (mem_lowCompCubes_iff.mp hrR).2)
  have hrNotP : r ∉ P.cubes := by
    rw [hP_sing, Finset.mem_singleton]; intro h; rw [h] at hrz; dsimp at hrz; omega
  have hrest_ne : ((C \ lowCompCubes C L) \ P.cubes).Nonempty :=
    ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hrC, hrNotL⟩, hrNotP⟩⟩
  have hadj := setsAdj_sdiff_of_connected hCL_conn hP_CL.subset
    ⟨(P.x, P.y, 1), by rw [hP_sing]; simp⟩ hrest_ne
  obtain ⟨p', hp'P, q, hq_sdiff, hp'q⟩ := setsAdj_iff.mp hadj
  rw [hP_sing, Finset.mem_singleton] at hp'P; subst hp'P
  obtain ⟨hqCL, hqNotP⟩ := Finset.mem_sdiff.mp hq_sdiff
  obtain ⟨hqC, hqNotL⟩ := Finset.mem_sdiff.mp hqCL
  have hqz1 : q.2.2 = 1 := by
    rcases gridAdj_cases hp'q with h | h | h | h | h | h
    · rw [h]
    · rw [h]
    · rw [h]
    · rw [h]
    · exfalso; have h2 := hP_CL.notMem_above; rw [hzt] at h2; exact h2 (h ▸ hqCL)
    · exfalso; exact hqNotL (h ▸ h0L)
  refine ⟨q, hqC, inClearingNeighborhood_iff.mpr ⟨hqz1, hqNotP,
    ⟨(P.x, P.y, 1), by rw [hP_sing]; simp, gridAdj_symm hp'q⟩,
    inBoundingBox_iff.mpr ⟨⟨q, hqC, le_rfl⟩, ⟨q, hqC, le_rfl⟩, ⟨q, hqC, le_rfl⟩,
      ⟨q, hqC, le_rfl⟩, ⟨q, hqC, le_rfl⟩, ⟨q, hqC, le_rfl⟩⟩⟩⟩

/-- The 12-cube simple-path configuration refuting Lemma 11 (`lem:pillar_surrounded`,
`main.tex:506-514`). -/
def counterexample12 : Finset Coord :=
  {(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 3, 0), (2, 3, 0),
   (2, 3, 1), (2, 2, 1), (2, 1, 1), (2, 1, 0), (2, 0, 0), (3, 0, 0)}

/-- `counterexample12` has exactly `12` cubes. -/
theorem counterexample12_card : counterexample12.card = 12 := by
  decide

/-- Path rank of every cube in `counterexample12`. -/
private def idx12 : Coord → ℕ
  | (0, 0, 0) => 0
  | (0, 1, 0) => 1
  | (0, 2, 0) => 2
  | (0, 3, 0) => 3
  | (1, 3, 0) => 4
  | (2, 3, 0) => 5
  | (2, 3, 1) => 6
  | (2, 2, 1) => 7
  | (2, 1, 1) => 8
  | (2, 1, 0) => 9
  | (2, 0, 0) => 10
  | (3, 0, 0) => 11
  | _ => 100

/-- Removing any set `S ⊆ counterexample12` that omits both endpoints `(0,0,0)` and `(3,0,0)`
but contains an interior cube disconnects `counterexample12`. -/
private theorem counterexample12_cut_of_interior {S : Finset Coord} {c : Coord}
    (hcC : c ∈ counterexample12) (hcS : c ∈ S)
    (hc0 : c ≠ (0, 0, 0)) (hc11 : c ≠ (3, 0, 0))
    (h0not : (0, 0, 0) ∉ S) (h11not : (3, 0, 0) ∉ S) :
    ¬ IsConnected (counterexample12 \ S) := by
  have hk_bounds : 0 < idx12 c ∧ idx12 c < 11 :=
    (by decide : ∀ x ∈ counterexample12, x ≠ (0, 0, 0) → x ≠ (3, 0, 0) →
      0 < idx12 x ∧ idx12 x < 11) c hcC hc0 hc11
  have hinj : ∀ u ∈ counterexample12, ∀ v ∈ counterexample12, idx12 u = idx12 v → u = v := by
    decide
  have hstep : ∀ u ∈ counterexample12, ∀ v ∈ counterexample12,
      |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1 →
      idx12 u ≤ idx12 v + 1 ∧ idx12 v ≤ idx12 u + 1 := by decide
  refine not_isConnected_of_rank_gap idx12 (k := idx12 c) (a := (0, 0, 0)) (b := (3, 0, 0))
    (Finset.mem_sdiff.mpr ⟨by decide, h0not⟩) (Finset.mem_sdiff.mpr ⟨by decide, h11not⟩)
    (show 0 < idx12 c from hk_bounds.1) (show idx12 c < 11 from hk_bounds.2) ?_ ?_
  · intro x hx heq
    obtain ⟨hxC, hxS⟩ := Finset.mem_sdiff.mp hx
    exact hxS (hinj x hxC c hcC heq ▸ hcS)
  · intro u hu v hv huv
    exact hstep u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 ((gridAdj_iff u v).mp huv)

/-- Helper: the unique neighbor of `(3, 0, 0)` in `counterexample12` is `(2, 0, 0)`. -/
private theorem counterexample12_adj_300 :
    ∀ x ∈ counterexample12, |(3 : ℤ) - x.1| + |(0 : ℤ) - x.2.1| + |(0 : ℤ) - x.2.2| = 1 →
      x = (2, 0, 0) := by decide

/-- Helper: the unique neighbor of `(2, 0, 0)` in `counterexample12` other than `(3, 0, 0)`. -/
private theorem counterexample12_adj_200 :
    ∀ x ∈ counterexample12, x ≠ (3, 0, 0) →
      |x.1 - 2| + |x.2.1 - 0| + |x.2.2 - 0| = 1 → x = (2, 1, 0) := by decide

/-- **Case-2 Disproof of Lemma 11** (`lem:pillar_surrounded`, `main.tex:506-514`):
The 12-cube configuration `counterexample12` satisfies every standing and local hypothesis of
Lemma 11 — it is valid, unfinished, admits none of operations (a)–(e), admits no operation (f)
under any potential function, has root $R \ni (0, 0, 0)$ and clear low component $L \in \mathcal{U}$
at distance $2$ from $R$ in $\mathcal{LH}_\C$ admitting no operation (g) under either
`configPotential` or `repairedConfigPotential`, and clearing pillar $P = \pillar{2}{1}{1}{1}$ —
yet its clearing neighborhood $N$ contains both an occupied cell $(2, 2, 1) \in \C$ and an empty
cell $(1, 1, 1) \notin \C$. -/
theorem disproof_lemma_pillar_surrounded :
    let C := counterexample12
    IsValidConfig C ∧ ¬ IsFinished C ∧ ¬ AdmitsAtoE C ∧
    (∀ pot : Finset Coord → ℤ, ¬ AppliesFWith pot C) ∧
    ∃ (R L : LowComp C) (P : Subpillar),
      IsRoot C R ∧
      IsLocallyFurthest C R (.inl L) ∧
      (lowHighGraph C).dist (.inl R) (.inl L) = 2 ∧
      IsClearLow C R L ∧
      IsClearingSubpillar C L P ∧
      ¬ AppliesG C (lowCompCubes C L) ∧
      ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) ∧
      (∃ c₁ ∈ C, InClearingNeighborhood C P c₁) ∧
      (∃ c₂ ∉ C, InClearingNeighborhood C P c₂) := by
  dsimp only
  let C := counterexample12
  have hC_list : C = ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 3, 0), (2, 3, 0),
      (2, 3, 1), (2, 2, 1), (2, 1, 1), (2, 1, 0), (2, 0, 0), (3, 0, 0)] : List Coord).toFinset := by
    decide
  have hconn : IsConnected C := by
    rw [hC_list]; exact isConnected_of_list_decide (by decide) (by decide)
  have hnn : IsNonneg C := isNonneg_iff.mpr (by decide)
  have hval : IsValidConfig C := isValidConfig_iff.mpr ⟨hconn, by decide, hnn⟩
  have hunfin : ¬ IsFinished C := by
    intro hf
    have h1 : (1, 0, 0) ∈ C :=
      (isFinishedCube_iff.mp (isFinished_iff.mp hf (3, 0, 0) (by decide))) 1 0 0
        (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl
    exact (by decide : (1, 0, 0) ∉ C) h1
  have hcut_cube : ∀ c ∈ C, c ≠ (0, 0, 0) → c ≠ (3, 0, 0) → ¬ IsConnected (C.erase c) := by
    intro c hc hc0 hc11
    have h1 : C.erase c = C \ {c} := by ext x; simp [and_comm]
    rw [h1]
    exact counterexample12_cut_of_interior hc (Finset.mem_singleton_self c) hc0 hc11
      (by simp [hc0.symm]) (by simp [hc11.symm])
  -- `¬ AdmitsAtoE C`
  have hnoAE : ¬ AdmitsAtoE C := by
    rw [admitsAtoE_iff]
    rintro ⟨Q, hQsub, hQnc, hop⟩
    have hQsubC : Q.cubes ⊆ C := hQsub.subset
    have hQ_end : Q.cubes = {(0, 0, 0)} ∨ Q.cubes = {(3, 0, 0)} := by
      by_cases h0 : (0, 0, 0) ∈ Q.cubes
      · left
        have h0c := (Subpillar.mem_cubes_iff Q (0, 0, 0)).mp h0
        dsimp only at h0c
        have hzt0 : Q.zt = 0 := by
          by_contra hne0
          exact (by decide : (0, 0, 1) ∉ C) (hQsubC ((Subpillar.mem_cubes_iff Q (0, 0, 1)).mpr
            ⟨h0c.1, h0c.2.1, by dsimp; omega, by dsimp; omega⟩))
        have hzb0 : Q.zb = 0 := by
          have := (hval.nonneg.mem (hQsubC Q.bottom_mem_cubes)).2.2; dsimp at this; omega
        ext ⟨cx, cy, cz⟩; rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
        simp only [Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, by omega, by omega⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, by omega, by omega⟩⟩
      · by_cases h11 : (3, 0, 0) ∈ Q.cubes
        · right
          have h11c := (Subpillar.mem_cubes_iff Q (3, 0, 0)).mp h11
          dsimp only at h11c
          have hzt0 : Q.zt = 0 := by
            by_contra hne0
            exact (by decide : (3, 0, 1) ∉ C) (hQsubC ((Subpillar.mem_cubes_iff Q (3, 0, 1)).mpr
              ⟨h11c.1, h11c.2.1, by dsimp; omega, by dsimp; omega⟩))
          have hzb0 : Q.zb = 0 := by
            have := (hval.nonneg.mem (hQsubC Q.bottom_mem_cubes)).2.2; dsimp at this; omega
          ext ⟨cx, cy, cz⟩; rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
          simp only [Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, by omega, by omega⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, by omega, by omega⟩⟩
        · exfalso
          obtain ⟨q, hqQ⟩ := Q.cubes_nonempty
          exact counterexample12_cut_of_interior (hQsubC hqQ) hqQ
            (fun h ↦ h0 (h ▸ hqQ)) (fun h ↦ h11 (h ▸ hqQ)) h0 h11
            (hQnc.connected_of_nonempty ⟨(0, 0, 0), Finset.mem_sdiff.mpr ⟨by decide, h0⟩⟩)
    have hQ_z0 : Q.zb = 0 ∧ Q.zt = 0 := by
      rcases hQ_end with h | h <;>
      · have h2 := Q.bottom_mem_cubes; rw [h, Finset.mem_singleton] at h2
        have h3 := Q.top_mem_cubes; rw [h, Finset.mem_singleton] at h3
        simp only [Prod.mk.injEq] at h2 h3; exact ⟨h2.2.2, h3.2.2⟩
    have hQ_adj_z0 : ∀ P' : Subpillar, IsSideAdjSubpillar C Q P' → P'.zb = 0 ∧ P'.zt = 0 := by
      intro P' hP'
      obtain ⟨hP'p, _, hsets⟩ := isSideAdjPillar_iff.mp hP'
      obtain ⟨p, hpQ, q, hqP', hpq⟩ := setsAdj_iff.mp hsets
      have hqC := hP'p.subset hqP'
      have hq_eq : q = (0, 1, 0) ∨ q = (2, 0, 0) := by
        rcases hQ_end with h | h <;> rw [h, Finset.mem_singleton] at hpQ <;> subst hpQ
        · left
          exact (by decide : ∀ x ∈ C, |(0 : ℤ) - x.1| + |(0 : ℤ) - x.2.1| + |(0 : ℤ) - x.2.2| = 1 →
            x = (0, 1, 0)) q hqC ((gridAdj_iff _ _).mp hpq)
        · right
          exact (by decide : ∀ x ∈ C, |(3 : ℤ) - x.1| + |(0 : ℤ) - x.2.1| + |(0 : ℤ) - x.2.2| = 1 →
            x = (2, 0, 0)) q hqC ((gridAdj_iff _ _).mp hpq)
      have hqc := (Subpillar.mem_cubes_iff P' q).mp hqP'
      have hzb0 : P'.zb = 0 := by
        have := (hval.nonneg.mem (hP'p.subset P'.bottom_mem_cubes)).2.2
        dsimp at this; rcases hq_eq with rfl | rfl <;> (dsimp at hqc; omega)
      have hzt0 : P'.zt = 0 := by
        rcases hq_eq with rfl | rfl
        · dsimp only at hqc
          by_contra hne
          exact (by decide : (0, 1, 1) ∉ C) (hP'p.subset ((Subpillar.mem_cubes_iff P' (0, 1, 1)).mpr
            ⟨hqc.1, hqc.2.1, by dsimp; omega, by dsimp; omega⟩))
        · dsimp only at hqc
          by_contra hne
          exact (by decide : (2, 0, 1) ∉ C) (hP'p.subset ((Subpillar.mem_cubes_iff P' (2, 0, 1)).mpr
            ⟨hqc.1, hqc.2.1, by dsimp; omega, by dsimp; omega⟩))
      exact ⟨hzb0, hzt0⟩
    rcases hop with hA | hB | hC | hD | hE
    · obtain ⟨P', htop, hle⟩ := appliesA_iff.mp hA
      have := hQ_adj_z0 P' (isTopmostAdjPillar_iff.mp htop).1; omega
    · obtain ⟨P', hadj, hlt, _⟩ := appliesB_iff.mp hB
      have := hQ_adj_z0 P' hadj; omega
    · obtain ⟨_, P', hadj, hlt⟩ := appliesC_iff.mp hC
      have := hQ_adj_z0 P' hadj; omega
    · obtain ⟨_, _, _, _, hpos⟩ := appliesD_iff.mp hD; omega
    · obtain ⟨_, P', hadj, hlt, _, _⟩ := appliesE_iff.mp hE
      have := hQ_adj_z0 P' hadj; omega
  -- `¬ AppliesFWith pot C` for every `pot`
  have hnoF : ∀ pot : Finset Coord → ℤ, ¬ AppliesFWith pot C := by
    intro pot hF
    obtain ⟨c, hcH, c', hm, _, _⟩ := appliesFWith_iff.mp hF
    obtain ⟨hcC, hcz⟩ := mem_highCubes.mp hcH
    exact hcut_cube c hcC (fun h ↦ by rw [h] at hcz; dsimp at hcz; omega)
      (fun h ↦ by rw [h] at hcz; dsimp at hcz; omega) (isMove_iff.mp hm).2
  -- Components `R`, `L`, `H`
  let Rset : Finset Coord := {(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 3, 0), (2, 3, 0)}
  let Lset : Finset Coord := {(2, 1, 0), (2, 0, 0), (3, 0, 0)}
  let Hset : Finset Coord := {(2, 3, 1), (2, 2, 1), (2, 1, 1)}
  have hlow_eq : lowCubes C = Rset ∪ Lset := by
    ext c; rw [mem_lowCubes]; constructor
    · rintro ⟨hc, hz⟩
      exact (by decide : ∀ x ∈ C, x.2.2 = 0 → x ∈ Rset ∪ Lset) c hc hz
    · intro hc
      exact (by decide : ∀ x ∈ Rset ∪ Lset, x ∈ C ∧ x.2.2 = 0) c hc
  have hhigh_eq : highCubes C = Hset := by
    ext c; rw [mem_highCubes]; constructor
    · rintro ⟨hc, hz⟩
      exact (by decide : ∀ x ∈ C, 0 < x.2.2 → x ∈ Hset) c hc hz
    · intro hc
      exact (by decide : ∀ x ∈ Hset, x ∈ C ∧ 0 < x.2.2) c hc
  have hR_conn : IsConnected Rset := by
    rw [show Rset = ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 3, 0),
      (2, 3, 0)] : List Coord).toFinset by decide]
    exact isConnected_of_list_decide (by decide) (by decide)
  have hL_conn : IsConnected Lset := by
    rw [show Lset = ([(2, 1, 0), (2, 0, 0), (3, 0, 0)] : List Coord).toFinset by decide]
    exact isConnected_of_list_decide (by decide) (by decide)
  have hH_conn : IsConnected Hset := by
    rw [show Hset = ([(2, 3, 1), (2, 2, 1), (2, 1, 1)] : List Coord).toFinset by decide]
    exact isConnected_of_list_decide (by decide) (by decide)
  have hRL_noadj : ¬ SetsAdj Rset Lset := by
    rw [setsAdj_iff]; rintro ⟨u, hu, v, hv, huv⟩
    exact (by decide : ∀ a ∈ Rset, ∀ b ∈ Lset,
      |a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2| ≠ 1) u hu v hv ((gridAdj_iff u v).mp huv)
  have h000_low : (0, 0, 0) ∈ lowCubes C := by rw [hlow_eq]; decide
  have h210_low : (2, 1, 0) ∈ lowCubes C := by rw [hlow_eq]; decide
  have h231_high : (2, 3, 1) ∈ highCubes C := by rw [hhigh_eq]; decide
  let R : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(0, 0, 0), h000_low⟩
  let L : LowComp C := (configGraph (lowCubes C)).connectedComponentMk ⟨(2, 1, 0), h210_low⟩
  let H : HighComp C := (configGraph (highCubes C)).connectedComponentMk ⟨(2, 3, 1), h231_high⟩
  have hRL_disj : Disjoint Rset Lset := by decide
  have hno_walk_RL : ∀ (a b : ↥(lowCubes C)) (p : (configGraph (lowCubes C)).Walk a b),
      a.1 ∈ Rset → b.1 ∉ Lset := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact Finset.disjoint_left.mp hRL_disj ha hb
    | @cons x y z hxy _ ih =>
      intro hx
      have hy : y.1 ∈ Rset ∪ Lset := hlow_eq ▸ y.2
      rcases Finset.mem_union.mp hy with hyR | hyL
      · exact ih hyR
      · exact (hRL_noadj (setsAdj_iff.mpr ⟨x.1, hx, y.1, hyL, (configGraph_adj _ _).mp hxy⟩)).elim
  have hR_cubes : lowCompCubes C R = Rset := by
    ext c; rw [mem_lowCompCubes_iff]
    constructor
    · rintro ⟨hc, hcomp⟩
      rcases Finset.mem_union.mp (hlow_eq ▸ hc) with hcR | hcL
      · exact hcR
      · exfalso
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hcomp.symm
        exact hno_walk_RL _ _ w (show (0, 0, 0) ∈ Rset by decide) hcL
    · intro hcR
      have hsub : Rset ⊆ lowCubes C := by rw [hlow_eq]; exact Finset.subset_union_left
      refine ⟨hsub hcR, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      exact configGraph_reachable_of_subset hsub hcR (by decide)
        (hR_conn.preconnected ⟨c, hcR⟩ ⟨(0, 0, 0), by decide⟩)
  have hL_cubes : lowCompCubes C L = Lset := by
    ext c; rw [mem_lowCompCubes_iff]
    constructor
    · rintro ⟨hc, hcomp⟩
      rcases Finset.mem_union.mp (hlow_eq ▸ hc) with hcR | hcL
      · exfalso
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hcomp
        exact hno_walk_RL _ _ w hcR (show (2, 1, 0) ∈ Lset by decide)
      · exact hcL
    · intro hcL
      have hsub : Lset ⊆ lowCubes C := by rw [hlow_eq]; exact Finset.subset_union_right
      refine ⟨hsub hcL, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      exact configGraph_reachable_of_subset hsub hcL (by decide)
        (hL_conn.preconnected ⟨c, hcL⟩ ⟨(2, 1, 0), by decide⟩)
  have hH_cubes : highCompCubes C H = Hset := by
    ext c; rw [mem_highCompCubes_iff]
    constructor
    · rintro ⟨hc, _⟩; exact hhigh_eq ▸ hc
    · intro hcH
      have hsub : Hset ⊆ highCubes C := by rw [hhigh_eq]
      refine ⟨hsub hcH, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
      exact configGraph_reachable_of_subset hsub hcH (by decide)
        (hH_conn.preconnected ⟨c, hcH⟩ ⟨(2, 3, 1), by decide⟩)
  have hL_ne_R : L ≠ R := fun heq ↦ by
    have : (2, 1, 0) ∈ Rset := by rw [← hR_cubes, ← heq, hL_cubes]; decide
    exact (by decide : (2, 1, 0) ∉ Rset) this
  have hV_cases : ∀ v : LowHighVertex C, v = .inl R ∨ v = .inl L ∨ v = .inr H := by
    intro v
    cases v with
    | inl L' =>
      obtain ⟨c, hcL'⟩ := (isConnected_lhCubes (.inl L')).nonempty
      rw [lhCubes_inl] at hcL'
      obtain ⟨hc, hcomp⟩ := mem_lowCompCubes_iff.mp hcL'
      rcases Finset.mem_union.mp (hlow_eq ▸ hc) with hcR | hcL
      · left; congr 1; exact hcomp.symm.trans (mem_lowCompCubes_iff.mp (hR_cubes.symm ▸ hcR)).2
      · right; left; congr 1
        exact hcomp.symm.trans (mem_lowCompCubes_iff.mp (hL_cubes.symm ▸ hcL)).2
    | inr H' =>
      obtain ⟨c, hcH'⟩ := (isConnected_lhCubes (.inr H')).nonempty
      rw [lhCubes_inr] at hcH'
      obtain ⟨hc, hcomp⟩ := mem_highCompCubes_iff.mp hcH'
      right; right; congr 1
      exact hcomp.symm.trans (mem_highCompCubes_iff.mp (hH_cubes.symm ▸ (hhigh_eq ▸ hc))).2
  have hadj_RH : (lowHighGraph C).Adj (.inl R) (.inr H) :=
    (lowHighGraph_adj _ _).mpr ⟨by simp, by
      rw [lhCubes_inl, lhCubes_inr, hR_cubes, hH_cubes]
      exact setsAdj_iff.mpr ⟨(2, 3, 0), by decide, (2, 3, 1), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
  have hadj_HL : (lowHighGraph C).Adj (.inr H) (.inl L) :=
    (lowHighGraph_adj _ _).mpr ⟨by simp, by
      rw [lhCubes_inr, lhCubes_inl, hH_cubes, hL_cubes]
      exact setsAdj_iff.mpr ⟨(2, 1, 1), by decide, (2, 1, 0), by decide,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
  have hG := lowHighGraph_connected hval.connected hval.nonneg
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
    rcases hV_cases v with rfl | rfl | rfl
    · exact (not_lowHighGraph_adj_inl L R hadj).elim
    · exact ((lowHighGraph C).ne_of_adj hadj rfl).elim
    · rw [hdist_RH, hdist_RL]; omega
  -- Clearing pillar `P = ⟨2, 1, 1, 1⟩`
  let P : Subpillar := ⟨2, 1, 1, 1, le_rfl⟩
  have hP_cubes : P.cubes = {(2, 1, 1)} := by
    ext ⟨cx, cy, cz⟩; rw [Subpillar.mem_cubes_iff, Finset.mem_singleton]
    simp only [Prod.mk.injEq]
    change cx = 2 ∧ cy = 1 ∧ 1 ≤ cz ∧ cz ≤ 1 ↔ _
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by omega⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega, by omega⟩⟩
  have hCL_eq : C \ lowCompCubes C L =
      ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 3, 0), (2, 3, 0),
        (2, 3, 1), (2, 2, 1), (2, 1, 1)] : List Coord).toFinset := by
    rw [hL_cubes]; decide
  have hCL_conn : IsConnected (C \ lowCompCubes C L) := by
    rw [hCL_eq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hCLP_eq : (C \ lowCompCubes C L) \ P.cubes =
      ([(0, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 3, 0), (2, 3, 0),
        (2, 3, 1), (2, 2, 1)] : List Coord).toFinset := by
    rw [hCL_eq, hP_cubes]; decide
  have hCLP_conn : IsConnected ((C \ lowCompCubes C L) \ P.cubes) := by
    rw [hCLP_eq]; exact isConnected_of_list_decide (by decide) (by decide)
  have hP_clear : IsClearingSubpillar C L P := by
    refine isClearingPillar_iff.mpr ⟨isPillar_iff.mpr ⟨?_, ?_, ?_⟩,
      isNonCutSet_iff.mpr (Or.inr hCLP_conn), setsAdj_iff.mpr ⟨(2, 1, 0),
        by rw [hL_cubes]; decide, (2, 1, 1), by rw [hP_cubes]; simp,
        by rw [gridAdj_iff]; dsimp; norm_num⟩⟩
    · rw [hP_cubes, hCL_eq]; decide
    · rw [hCL_eq]; dsimp [P]; decide
    · rw [hCL_eq]; dsimp [P]; decide
  -- Every valid nonnegative move of any cube in `L` moves `(3,0,0)` to `(3,1,0)` or `(2,0,1)`.
  have hmove_L_dest : ∀ c ∈ lowCompCubes C L, ∀ c' : Coord,
      IsMove C c c' → IsNonneg (applyMove C c c') →
      c = (3, 0, 0) ∧ (c' = (3, 1, 0) ∨ c' = (2, 0, 1)) := by
    intro c hcL c' hm hnn'
    rw [hL_cubes] at hcL
    have hc_eq : c = (3, 0, 0) := by
      simp only [Lset, Finset.mem_insert, Finset.mem_singleton] at hcL
      rcases hcL with rfl | rfl | rfl
      · exact (hcut_cube _ (by decide) (by decide) (by decide) (isMove_iff.mp hm).2).elim
      · exact (hcut_cube _ (by decide) (by decide) (by decide) (isMove_iff.mp hm).2).elim
      · rfl
    subst hc_eq
    refine ⟨rfl, ?_⟩
    have hc'nn := hnn'.mem (mem_applyMove.mpr (Or.inl rfl))
    have hc'notC := hm.mem_and_notMem.2
    rcases (isMove_iff.mp hm).1 with hslide | hconv
    · obtain ⟨_, _, a, b, hcyc, haC, hbC⟩ := isSlide_iff.mp hslide
      obtain ⟨hne02, _, hcc', hc'b, hba, hac⟩ := (isFourCycle_iff _ _ _ _).mp hcyc
      have ha_eq : a = (2, 0, 0) :=
        counterexample12_adj_300 a haC ((gridAdj_iff _ _).mp (gridAdj_symm hac))
      subst ha_eq
      have hb_eq : b = (2, 1, 0) :=
        counterexample12_adj_200 b hbC hne02.symm ((gridAdj_iff _ _).mp hba)
      subst hb_eq
      left
      rcases gridAdj_cases hcc' with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [gridAdj_iff] at hc'b; dsimp at hc'b; norm_num at hc'b
      · exfalso; exact hc'notC (show (2, 0, 0) ∈ counterexample12 by decide)
      · rfl
      · rw [gridAdj_iff] at hc'b; dsimp at hc'b; norm_num at hc'b
      · rw [gridAdj_iff] at hc'b; dsimp at hc'b; norm_num at hc'b
      · rw [gridAdj_iff] at hc'b; dsimp at hc'b; norm_num at hc'b
    · obtain ⟨_, _, a, b, hcyc, haC, hbnotC⟩ := isConvexTransition_iff.mp hconv
      obtain ⟨hne02, _, hca, hac', hc'b, hbc⟩ := (isFourCycle_iff _ _ _ _).mp hcyc
      have ha_eq : a = (2, 0, 0) :=
        counterexample12_adj_300 a haC ((gridAdj_iff _ _).mp hca)
      subst ha_eq
      rcases gridAdj_cases hac' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hne02 rfl).elim
      · exfalso
        rcases gridAdj_cases (gridAdj_symm hbc) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [gridAdj_iff] at hc'b; dsimp at hc'b; norm_num at hc'b)
        exact hbnotC (show (2, 0, 0) ∈ counterexample12 by decide)
      · exact (hc'notC (show (2, 1, 0) ∈ counterexample12 by decide)).elim
      · dsimp at hc'nn; omega
      · right; rfl
      · dsimp at hc'nn; omega
  have hnoG : ¬ AppliesG C (lowCompCubes C L) := by
    rw [appliesG_iff, appliesGWith_iff]
    rintro ⟨c, hcL, c', hm, hnn', hpot⟩
    obtain ⟨rfl, rfl | rfl⟩ := hmove_L_dest c hcL c' hm hnn'
    · have hd := configPotential_applyMove (C := C) (c := (3, 0, 0))
        (c' := (3, 1, 0)) (show (3, 0, 0) ∈ counterexample12 by decide)
        (show (3, 1, 0) ∉ counterexample12 by decide)
      have h1 : cubePotential (3, 0, 0) = 3 := by rw [cubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : cubePotential (3, 1, 0) = 10 := by rw [cubePotential_eq, cubeWeight_eval]; norm_num
      omega
    · have hd := configPotential_applyMove (C := C) (c := (3, 0, 0))
        (c' := (2, 0, 1)) (show (3, 0, 0) ∈ counterexample12 by decide)
        (show (2, 0, 1) ∉ counterexample12 by decide)
      have h1 : cubePotential (3, 0, 0) = 3 := by rw [cubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : cubePotential (2, 0, 1) = 24 := by rw [cubePotential_eq, cubeWeight_eval]; norm_num
      omega
  have hnoG_rep : ¬ AppliesGWith repairedConfigPotential C (lowCompCubes C L) := by
    rw [appliesGWith_iff]
    rintro ⟨c, hcL, c', hm, hnn', hpot⟩
    obtain ⟨rfl, rfl | rfl⟩ := hmove_L_dest c hcL c' hm hnn'
    · have hd := repairedConfigPotential_applyMove (C := C) (c := (3, 0, 0))
        (c' := (3, 1, 0)) (show (3, 0, 0) ∈ counterexample12 by decide)
        (show (3, 1, 0) ∉ counterexample12 by decide)
      have h1 : repairedCubePotential (3, 0, 0) = 3 := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : repairedCubePotential (3, 1, 0) = 12 := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
      omega
    · have hd := repairedConfigPotential_applyMove (C := C) (c := (3, 0, 0))
        (c' := (2, 0, 1)) (show (3, 0, 0) ∈ counterexample12 by decide)
        (show (2, 0, 1) ∉ counterexample12 by decide)
      have h1 : repairedCubePotential (3, 0, 0) = 3 := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
      have h2 : repairedCubePotential (2, 0, 1) = 44 := by
        rw [repairedCubePotential_eq, cubeWeight_eval]; norm_num
      omega
  refine ⟨hval, hunfin, hnoAE, hnoF, R, L, P,
    isRoot_iff.mpr (fun _ ↦ by rw [hR_cubes]; decide),
    hfurL, hdist_RL, isClearLow_iff.mpr ⟨hCL_conn, hL_ne_R, P, hP_clear⟩, hP_clear,
    hnoG, hnoG_rep, ?_, ?_⟩
  · refine ⟨(2, 2, 1), by decide, inClearingNeighborhood_iff.mpr ⟨rfl,
      by rw [hP_cubes]; decide, ⟨(2, 1, 1), by rw [hP_cubes]; simp,
        by rw [gridAdj_iff]; dsimp; norm_num⟩,
      inBoundingBox_iff.mpr ⟨⟨(0, 0, 0), by decide, by norm_num⟩,
        ⟨(3, 0, 0), by decide, by norm_num⟩, ⟨(0, 0, 0), by decide, by norm_num⟩,
        ⟨(0, 3, 0), by decide, by norm_num⟩, ⟨(0, 0, 0), by decide, by norm_num⟩,
        ⟨(2, 3, 1), by decide, by norm_num⟩⟩⟩⟩
  · refine ⟨(1, 1, 1), by decide, inClearingNeighborhood_iff.mpr ⟨rfl,
      by rw [hP_cubes]; decide, ⟨(2, 1, 1), by rw [hP_cubes]; simp,
        by rw [gridAdj_iff]; dsimp; norm_num⟩,
      inBoundingBox_iff.mpr ⟨⟨(0, 0, 0), by decide, by norm_num⟩,
        ⟨(3, 0, 0), by decide, by norm_num⟩, ⟨(0, 0, 0), by decide, by norm_num⟩,
        ⟨(0, 3, 0), by decide, by norm_num⟩, ⟨(0, 0, 0), by decide, by norm_num⟩,
        ⟨(2, 3, 1), by decide, by norm_num⟩⟩⟩⟩

end

end Papers.arxiv_2312_15096
