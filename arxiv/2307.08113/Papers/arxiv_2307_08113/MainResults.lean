module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harmony Morris, "On the singular pebbling
   number of a graph", arXiv:2307.08113 (v1), https://arxiv.org/abs/2307.08113v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08113.SingularPebbling
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

/-!
# Main Results on Singular Pebbling Numbers

Formalizes Section 3 of Harmony Morris, *On the singular pebbling number of a graph*
(`arXiv:2307.08113v1`):

1. **Theorem 3.1**: For every finite simple graph $G$ on at least $3$ vertices and for the
   disconnected graph on $2$ vertices, $\pi_s(G) = \pi(G)$
   (`singularPebblingNumber_eq_pebblingNumber`,
   `singularPebblingNumber_eq_pebblingNumber_of_three_le_card`,
   `singularPebblingNumber_eq_pebblingNumber_of_two_disconnected`), proved via the disconnected
   case (`singularPebblingNumber_eq_pebblingNumber_of_not_connected`), the minimum-valency `≥ 2`
   perturbation (`singularPebblingNumber_eq_pebblingNumber_of_two_le_minDegree`), and the
   degree-`1` distance-`2` perturbation (`exists_dist_two_of_degree_eq_one`).
2. **Example 3.2**: $\pi(K_1) = 1$ while $\pi_s(K_1) = \infty$
   (`pebblingNumber_complete_one_of_unique`, `singularPebblingNumber_complete_one_of_unique`,
   `pebblingNumber_complete_fin_one`, `singularPebblingNumber_complete_fin_one`).
3. **Example 3.3**: $\pi(K_2) = 2$ while $\pi_s(K_2) = 3$
   (`pebblingNumber_complete_two_of_card`, `singularPebblingNumber_complete_two_of_card`,
   `pebblingNumber_complete_fin_two`, `singularPebblingNumber_complete_fin_two`).
4. **Small-graph evaluations**: explicit computations and structural checks on
   $K_1$, $K_2$, $\overline{K}_2$, $K_3$, and the `3`-vertex path $P_3$ (`pathThreeGraph`).

## Main declarations

- `Papers.arxiv_2307_08113.singularPebblingNumber_eq_pebblingNumber_of_not_connected`
- `Papers.arxiv_2307_08113.singularPebblingNumber_eq_pebblingNumber_of_two_le_minDegree`
- `Papers.arxiv_2307_08113.singularPebblingNumber_eq_pebblingNumber_of_three_le_card`
- `Papers.arxiv_2307_08113.singularPebblingNumber_eq_pebblingNumber_of_two_disconnected`
- `Papers.arxiv_2307_08113.singularPebblingNumber_eq_pebblingNumber`
- `Papers.arxiv_2307_08113.pebblingNumber_complete_one_of_unique`
- `Papers.arxiv_2307_08113.singularPebblingNumber_complete_one_of_unique`
- `Papers.arxiv_2307_08113.pebblingNumber_complete_two_of_card`
- `Papers.arxiv_2307_08113.singularPebblingNumber_complete_two_of_card`
- `Papers.arxiv_2307_08113.pathThreeGraph`
- `Papers.arxiv_2307_08113.singularPebblingNumber_small_graphs`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08113v1`):
- Theorem  (`main.tex:117-134`):
  `singularPebblingNumber_eq_pebblingNumber_of_not_connected`,
  `singularPebblingNumber_eq_pebblingNumber_of_two_le_minDegree`,
  `exists_dist_two_of_degree_eq_one`,
  `singularPebblingNumber_eq_pebblingNumber_of_three_le_card`,
  `singularPebblingNumber_eq_pebblingNumber_of_two_disconnected`,
  `singularPebblingNumber_eq_pebblingNumber`.
- Example  (`main.tex:136-144`):
  `pebblingNumber_complete_one_of_unique`, `singularPebblingNumber_complete_one_of_unique`,
  `pebblingNumber_complete_fin_one`, `singularPebblingNumber_complete_fin_one`.
- Example  (`main.tex:146-154`):
  `pebblingNumber_complete_two_of_card`, `singularPebblingNumber_complete_two_of_card`,
  `pebblingNumber_complete_fin_two`, `singularPebblingNumber_complete_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08113

open SimpleGraph

/-! ### 1. Disconnected Graphs and Minimum-Degree `≥ 2` Case -/

section StructuralCases

variable {V : Type*}

/-- Every disconnected nonempty finite graph `G` satisfies $\pi_s(G) = \pi(G)$. -/
theorem singularPebblingNumber_eq_pebblingNumber_of_not_connected [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hdisc : ¬ G.Connected) :
    singularPebblingNumber G = G.pebblingNumber := by
  have htop : G.pebblingNumber = ⊤ := G.pebblingNumber_eq_top_iff_not_connected.mpr hdisc
  have hle : G.pebblingNumber ≤ singularPebblingNumber G :=
    pebblingNumber_le_singularPebblingNumber G
  rw [htop] at hle ⊢
  exact le_antisymm le_top hle

/-- If `v` has two distinct neighbors `w₁ ≠ w₂` and `D₀ + pebblingSingleStack v 2` is
singular-blocking for `v`, then `D₀ + pebblingSingleStack w₁ 1 + pebblingSingleStack w₂ 1`
is classical-blocking for `v` and has the same total pebble count. -/
private lemma exists_pebblingBlocking_of_two_neighbors {G : SimpleGraph V} [Fintype V]
    {D₀ : V → ℕ} {v w₁ w₂ : V} (hD₀v : D₀ v = 0) (hadj₁ : G.Adj v w₁) (hadj₂ : G.Adj v w₂)
    (hne : w₁ ≠ w₂) (hblk : IsSingularBlocking G (D₀ + pebblingSingleStack v 2) v) :
    ∃ D' : V → ℕ, pebblingSize D' = pebblingSize (D₀ + pebblingSingleStack v 2) ∧
      ¬ G.PebblingReachable D' v := by
  have hD₀adj : ∀ w : V, G.Adj v w → ¬ G.PebblingReachable D₀ w :=
    not_pebblingReachable_adj_of_isSingularBlocking_add_two hblk
  let E : V → ℕ := pebblingSingleStack w₁ 1 + pebblingSingleStack w₂ 1
  have hEv : E v = 0 := by
    simp only [E, Pi.add_apply, pebblingSingleStack_of_ne 1 hadj₁.ne,
      pebblingSingleStack_of_ne 1 hadj₂.ne, add_zero]
  have hEnonadj : ∀ z : V, ¬ G.Adj v z → E z = 0 := fun z hnz ↦ by
    have hzw₁ : z ≠ w₁ := fun h ↦ hnz (h ▸ hadj₁)
    have hzw₂ : z ≠ w₂ := fun h ↦ hnz (h ▸ hadj₂)
    simp only [E, Pi.add_apply, pebblingSingleStack_of_ne 1 hzw₁,
      pebblingSingleStack_of_ne 1 hzw₂, add_zero]
  have hEadj : ∀ w : V, G.Adj v w → E w ≤ 1 := fun w _ ↦ by
    classical
    simp only [E, Pi.add_apply, pebblingSingleStack_apply]
    split_ifs with hw₁ hw₂
    · exact absurd (hw₁.symm.trans hw₂) hne
    · simp
    · simp
    · simp
  refine ⟨D₀ + E, ?_, not_pebblingReachable_add_of_forall_adj hD₀v hD₀adj hEv hEnonadj hEadj⟩
  simp only [E, pebblingSize_add, pebblingSize_pebblingSingleStack]

/-- When every vertex of `G` has degree at least `2` ($\delta(G) \ge 2$), $\pi_s(G) = \pi(G)$. -/
theorem singularPebblingNumber_eq_pebblingNumber_of_two_le_minDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : 2 ≤ G.minDegree) :
    singularPebblingNumber G = G.pebblingNumber := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · simp
  · by_cases hconn : G.Connected
    · apply singularPebblingNumber_eq_pebblingNumber_of_forall_blocking_zero
      intro D v hsz hblk
      have hv2 : D v = 2 := by
        rcases eq_two_or_isIsolated_of_isSingularBlocking_of_pebblingNumber_le hblk hsz with
          hv | hiso
        · exact hv
        · have hdeg : 2 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
          rw [hiso.degree_eq_zero] at hdeg
          omega
      have hcard : 2 ≤ (G.neighborFinset v).card := by
        simpa [G.card_neighborFinset_eq_degree] using hmin.trans (G.minDegree_le_degree v)
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard)
      have hadj₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp hw₁
      have hadj₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp hw₂
      let D₀ : V → ℕ := Function.update D v 0
      have hD₀v : D₀ v = 0 := Function.update_self v 0 D
      have hD_eq : D = D₀ + pebblingSingleStack v 2 := funext fun z ↦ by
        obtain rfl | hzv := eq_or_ne z v
        · simp [D₀, hv2]
        · simp [D₀, Function.update_of_ne hzv, pebblingSingleStack_of_ne 2 hzv]
      have hblk' : IsSingularBlocking G (D₀ + pebblingSingleStack v 2) v := hD_eq ▸ hblk
      obtain ⟨D', hsz', hnot⟩ :=
        exists_pebblingBlocking_of_two_neighbors hD₀v hadj₁ hadj₂ hne hblk'
      have hD'v : D' v = 0 := by
        by_contra hne0
        exact hnot (canReachTarget_of_le (Nat.pos_of_ne_zero hne0))
      refine ⟨D', v, ?_, hD'v, isSingularBlocking_of_isPebblingBlocking hnot⟩
      rw [hsz', ← hD_eq]
    · exact singularPebblingNumber_eq_pebblingNumber_of_not_connected G hconn

end StructuralCases

/-! ### 2. Degree-`1` Distance-`2` Perturbation and Theorem 3.1 -/

section MainTheorem

variable {V : Type*}

/-- In any connected graph on `≥ 3` vertices, a vertex `v` of degree `1` has a unique neighbor
`w` and at least one vertex `u` at distance `2` from `v` (adjacent to `w`, with `u ≠ v` and
`u ≠ w`). -/
theorem exists_dist_two_of_degree_eq_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hV : 3 ≤ Fintype.card V) {v : V} (hdeg : G.degree v = 1) :
    ∃ w u : V, G.Adj v w ∧ (∀ z : V, G.Adj v z ↔ z = w) ∧
      G.Adj w u ∧ u ≠ v ∧ u ≠ w ∧ G.dist v u = 2 := by
  classical
  have hcard1 : (G.neighborFinset v).card = 1 := by
    simpa [G.card_neighborFinset_eq_degree] using hdeg
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
  have hadj_iff : ∀ z : V, G.Adj v z ↔ z = w := fun z ↦ by
    rw [← G.mem_neighborFinset, hw, Finset.mem_singleton]
  have hadj_vw : G.Adj v w := (hadj_iff w).mpr rfl
  have hex_x : ∃ x : V, x ≠ v ∧ x ≠ w := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset V) ⊆ {v, w} := fun x _ ↦ by
      by_cases hxv : x = v
      · simp [hxv]
      · simp [hno x hxv]
    have hcard_le : Fintype.card V ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  obtain ⟨x, hxv, hxw⟩ := hex_x
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v x
  cases p with
  | nil => exact absurd rfl hxv
  | @cons _ y _ hvy p₁ =>
    have hyw : y = w := (hadj_iff y).mp hvy
    rcases hyw.symm with rfl
    cases p₁ with
    | nil => exact absurd rfl hxw
    | @cons _ u _ hwu p₂ =>
      have huv : u ≠ v := fun heq ↦ by
        subst heq
        have hle := G.dist_le p₂
        simp only [Walk.length_cons] at hp
        omega
      have huw : u ≠ w := hwu.ne.symm
      have hdist_vu : G.dist v u = 2 := by
        have hp_le : G.dist v u ≤ 2 :=
          G.dist_le (Walk.cons hvy (Walk.cons hwu .nil))
        have hnot_adj : ¬ G.Adj v u := fun h ↦ huw ((hadj_iff u).mp h)
        have hpos : 0 < G.dist v u := (hconn v u).pos_dist_of_ne huv.symm
        have hne1 : G.dist v u ≠ 1 := fun h1 ↦ by
          have hadj1 : G.Adj v u := by
            rw [← G.edist_eq_one_iff_adj, ← (hconn v u).coe_dist_eq_edist, h1, Nat.cast_one]
          exact hnot_adj hadj1
        omega
      exact ⟨w, u, hadj_vw, hadj_iff, hwu, huv, huw, hdist_vu⟩

/-- If `D v = 0` and `w` is the unique neighbor of `v`, then any `1`-reachable sequence to `v`
from `D` must pass through a state with at least `2` pebbles on `w`. -/
private lemma canReachTarget_two_of_pebblingReachable_of_unique_adj {G : SimpleGraph V}
    {D D' : V → ℕ} {v w : V} (hsteps : G.PebblingSteps D D')
    (hadj_iff : ∀ z : V, G.Adj v z ↔ z = w) :
    D v = 0 → 1 ≤ D' v → G.CanReachTarget D w 2 := by
  induction hsteps using PebblingSteps.head_induction_on with
  | refl =>
    intro hv0 h1
    omega
  | @head D₁ D₂ hstep hrest ih =>
    intro hv0 h1
    rcases pebblingStep_iff.mp hstep with ⟨x, y, hadj_xy, hx2, hx', hy', hz'⟩
    obtain rfl | hyv := eq_or_ne y v
    · have hxw : x = w := (hadj_iff x).mp hadj_xy.symm
      subst hxw
      exact canReachTarget_of_le hx2
    · have hD₂v : D₂ v = 0 := by
        obtain rfl | hxv := eq_or_ne x v
        · omega
        · rw [hz' v hxv.symm hyv.symm, hv0]
      exact (PebblingSteps.single hstep).canReachTarget (ih hD₂v h1)

/-- Perturbation lemma for a target vertex `v` of degree `1` (with unique neighbor `w` and
non-neighbor `u ≠ v, w`): replacing `2` pebbles on `v` by `2` pebbles on `u` preserves total
pebble count and turns a singular-blocking configuration into a classical-blocking one. -/
private lemma exists_pebblingBlocking_of_unique_neighbor {G : SimpleGraph V} [Fintype V]
    {D₀ : V → ℕ} {v w u : V} (hD₀v : D₀ v = 0)
    (hadj_iff : ∀ z : V, G.Adj v z ↔ z = w) (huv : u ≠ v) (huw : u ≠ w)
    (hblk : IsSingularBlocking G (D₀ + pebblingSingleStack v 2) v) :
    ∃ D' : V → ℕ, pebblingSize D' = pebblingSize (D₀ + pebblingSingleStack v 2) ∧
      ¬ G.PebblingReachable D' v := by
  have hnw : ¬ G.PebblingReachable D₀ w :=
    not_pebblingReachable_adj_of_isSingularBlocking_add_two hblk w ((hadj_iff w).mpr rfl)
  let D' : V → ℕ := D₀ + pebblingSingleStack u 2
  have hD'v : D' v = 0 := by
    simp only [D', Pi.add_apply, hD₀v, pebblingSingleStack_of_ne 2 huv.symm, add_zero]
  have hnot_w2 : ¬ G.CanReachTarget D' w 2 :=
    not_canReachTarget_two_add_pebblingSingleStack_two hnw huw
  have hnot_v : ¬ G.PebblingReachable D' v := by
    rintro ⟨F', hsteps, hF'v⟩
    exact hnot_w2 (canReachTarget_two_of_pebblingReachable_of_unique_adj hsteps hadj_iff hD'v hF'v)
  refine ⟨D', ?_, hnot_v⟩
  simp only [D', pebblingSize_add, pebblingSize_pebblingSingleStack]

/-- For every finite simple graph `G` with at least `3` vertices, $\pi_s(G) = \pi(G)$. -/
theorem singularPebblingNumber_eq_pebblingNumber_of_three_le_card [Fintype V]
    (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V) :
    singularPebblingNumber G = G.pebblingNumber := by
  classical
  have hNonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hconn : G.Connected
  · apply singularPebblingNumber_eq_pebblingNumber_of_forall_blocking_zero
    intro D v hsz hblk
    have hv2 : D v = 2 := by
      rcases eq_two_or_isIsolated_of_isSingularBlocking_of_pebblingNumber_le hblk hsz with
        hv | hiso
      · exact hv
      · obtain ⟨u, huv⟩ := exists_ne v
        exact absurd (hconn v u) (by
          rintro ⟨w⟩
          cases w with
          | nil => exact huv rfl
          | cons hadj _ => exact hiso _ hadj)
    let D₀ : V → ℕ := Function.update D v 0
    have hD₀v : D₀ v = 0 := Function.update_self v 0 D
    have hD_eq : D = D₀ + pebblingSingleStack v 2 := funext fun z ↦ by
      obtain rfl | hzv := eq_or_ne z v
      · simp [D₀, hv2]
      · simp [D₀, Function.update_of_ne hzv, pebblingSingleStack_of_ne 2 hzv]
    have hblk' : IsSingularBlocking G (D₀ + pebblingSingleStack v 2) v := hD_eq ▸ hblk
    have hdeg_pos : 1 ≤ G.degree v := by
      obtain ⟨u, huv⟩ := exists_ne v
      cases (hconn v u).some with
      | nil => exact absurd rfl huv
      | cons hadj _ => exact hadj.degree_pos_left
    by_cases hdeg2 : 2 ≤ G.degree v
    · have hcard : 2 ≤ (G.neighborFinset v).card := by
        simpa [G.card_neighborFinset_eq_degree] using hdeg2
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ :=
        Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hcard)
      have hadj₁ : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp hw₁
      have hadj₂ : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp hw₂
      obtain ⟨D', hsz', hnot⟩ :=
        exists_pebblingBlocking_of_two_neighbors hD₀v hadj₁ hadj₂ hne hblk'
      have hD'v : D' v = 0 := by
        by_contra hne0
        exact hnot (canReachTarget_of_le (Nat.pos_of_ne_zero hne0))
      refine ⟨D', v, ?_, hD'v, isSingularBlocking_of_isPebblingBlocking hnot⟩
      rw [hsz', ← hD_eq]
    · have hdeg1 : G.degree v = 1 := by omega
      obtain ⟨w, u, _, hadj_iff, _, huv, huw, _⟩ :=
        exists_dist_two_of_degree_eq_one G hconn hV hdeg1
      obtain ⟨D', hsz', hnot⟩ :=
        exists_pebblingBlocking_of_unique_neighbor hD₀v hadj_iff huv huw hblk'
      have hD'v : D' v = 0 := by
        by_contra hne0
        exact hnot (canReachTarget_of_le (Nat.pos_of_ne_zero hne0))
      refine ⟨D', v, ?_, hD'v, isSingularBlocking_of_isPebblingBlocking hnot⟩
      rw [hsz', ← hD_eq]
  · exact singularPebblingNumber_eq_pebblingNumber_of_not_connected G hconn

/-- For any disconnected graph `G` on `2` vertices, $\pi_s(G) = \pi(G)$. -/
theorem singularPebblingNumber_eq_pebblingNumber_of_two_disconnected [Fintype V]
    (G : SimpleGraph V) (hV : Fintype.card V = 2) (hdisc : ¬ G.Connected) :
    singularPebblingNumber G = G.pebblingNumber := by
  have hNonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact singularPebblingNumber_eq_pebblingNumber_of_not_connected G hdisc

/-- For all finite simple graphs on three or more vertices and for any disconnected graph on two
vertices, $\pi_s(G) = \pi(G)$. -/
theorem singularPebblingNumber_eq_pebblingNumber [Fintype V] (G : SimpleGraph V)
    (h : 3 ≤ Fintype.card V ∨ (Fintype.card V = 2 ∧ ¬ G.Connected)) :
    singularPebblingNumber G = G.pebblingNumber := by
  rcases h with h3 | ⟨h2, hdisc⟩
  · exact singularPebblingNumber_eq_pebblingNumber_of_three_le_card G h3
  · exact singularPebblingNumber_eq_pebblingNumber_of_two_disconnected G h2 hdisc

end MainTheorem

/-! ### 3. Examples $K_1$ and $K_2$ and Small-Graph Evaluations -/

section ExamplesAndSmallGraphs

/-- For any single-vertex type `[Unique V]`, `(⊤ : SimpleGraph V).pebblingNumber = 1`. -/
theorem pebblingNumber_complete_one_of_unique {V : Type*} [Fintype V] [Unique V] :
    (⊤ : SimpleGraph V).pebblingNumber = 1 := by
  rw [pebblingNumber_top, Fintype.card_unique, Nat.cast_one]

/-- For any single-vertex type `[Unique V]`, `singularPebblingNumber (⊤ : SimpleGraph V) = ⊤`. -/
theorem singularPebblingNumber_complete_one_of_unique {V : Type*} [Fintype V] [Unique V] :
    singularPebblingNumber (⊤ : SimpleGraph V) = ⊤ := by
  rw [singularPebblingNumber_eq_top_iff]
  intro t ht
  let v₀ : V := default
  let D : V → ℕ := pebblingSingleStack v₀ (t + 2)
  have hsz : t ≤ pebblingSize D := by
    simp only [D, pebblingSize_pebblingSingleStack]
    omega
  obtain ⟨D', hsteps, h1⟩ :=
    singularReachable_iff.mp (isSingularUniversal_iff.mp ht D hsz v₀)
  have hlt2 : ∀ u : V, (⊤ : SimpleGraph V).IsIsolated u := fun u w hadj ↦
    hadj.ne (Subsingleton.elim u w)
  have hno : ∀ {A B : V → ℕ}, ¬ (⊤ : SimpleGraph V).PebblingStep A B := by
    rintro A B ⟨x, y, hadj, -⟩
    exact hlt2 x y hadj
  rcases PebblingSteps.cases_head_iff.mp hsteps with hEq | ⟨_, hstep, _⟩
  · rw [← hEq] at h1
    simp only [D, pebblingSingleStack_self] at h1
    omega
  · exact absurd hstep hno

/-- On `Fin 1`, the complete graph $K_1$ has classical pebbling number `1`. -/
theorem pebblingNumber_complete_fin_one :
    (⊤ : SimpleGraph (Fin 1)).pebblingNumber = 1 :=
  pebblingNumber_complete_one_of_unique

/-- On `Fin 1`, the complete graph $K_1$ has singular pebbling number `⊤`. -/
theorem singularPebblingNumber_complete_fin_one :
    singularPebblingNumber (⊤ : SimpleGraph (Fin 1)) = ⊤ :=
  singularPebblingNumber_complete_one_of_unique

/-- On any `2`-vertex type, `(⊤ : SimpleGraph V).pebblingNumber = 2`. -/
theorem pebblingNumber_complete_two_of_card {V : Type*} [Fintype V] (hV : Fintype.card V = 2) :
    (⊤ : SimpleGraph V).pebblingNumber = 2 := by
  rw [pebblingNumber_top, hV, Nat.cast_ofNat]

/-- On any `2`-vertex type, `singularPebblingNumber (⊤ : SimpleGraph V) = 3`. -/
theorem singularPebblingNumber_complete_two_of_card {V : Type*} [Fintype V]
    (hV : Fintype.card V = 2) :
    singularPebblingNumber (⊤ : SimpleGraph V) = 3 := by
  classical
  have hNonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply le_antisymm
  · exact (singularPebblingNumber_le_coe_iff (t := 3)).mpr
      (isSingularUniversal_iff.mpr fun D hsz v ↦ by
        obtain ⟨w, hwv⟩ := exists_ne v
        have hadj : (⊤ : SimpleGraph V).Adj v w := hwv.symm
        have hsum : pebblingSize D = D v + D w := by
          have hother : Finset.univ.erase v = {w} := by
            ext z
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
            constructor
            · intro hzv
              by_contra hzw
              have hsub : {v, w, z} ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
              have hcard3 : ({v, w, z} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hzw)]
                simp [Ne.symm hwv, Ne.symm hzv]
              have hle := Finset.card_le_card hsub
              rw [Finset.card_univ, hV, hcard3] at hle
              omega
            · rintro rfl
              exact hwv
          rw [pebblingSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hother,
            Finset.sum_singleton]
        rcases lt_trichotomy (D v) 1 with hv0 | hv1 | hv_ge2
        · have hvz : D v = 0 := by omega
          have hDw : 2 ≤ D w := by omega
          let D₁ : V → ℕ := pebblingMove D w v
          have hstep : (⊤ : SimpleGraph V).PebblingStep D D₁ :=
            pebblingStep_pebblingMove hadj.symm hDw
          exact singularReachable_iff.mpr ⟨D₁, PebblingSteps.single hstep,
            by simp only [D₁, pebblingMove_apply_target, hvz]⟩
        · exact singularReachable_of_eq_one hv1
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hv_ge2) with hv2 | hv_ge3
          · have hDw : 1 ≤ D w := by omega
            exact singularReachable_of_eq_two_of_adj_pos hv2.symm hadj hDw
          · exact singularReachable_of_three_le_of_adj hadj hv_ge3)
  · rw [← not_lt]
    intro hlt
    obtain ⟨v₀⟩ := hNonempty
    let D : V → ℕ := pebblingSingleStack v₀ 2
    have huniv2 : IsSingularUniversal (⊤ : SimpleGraph V) 2 :=
      singularPebblingNumber_le_coe_iff.mp (by
        cases hs : singularPebblingNumber (⊤ : SimpleGraph V) with
        | top => rw [hs] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe n =>
          rw [hs] at hlt
          have hn : n ≤ 2 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
          exact_mod_cast hn)
    have hreach : SingularReachable (⊤ : SimpleGraph V) D v₀ := by
      refine isSingularUniversal_iff.mp huniv2 D ?_ v₀
      simp [D]
    rcases singularReachable_iff.mp hreach with ⟨D', hsteps, hD'v₀⟩
    cases (PebblingSteps.cases_head_iff.mp hsteps) with
    | inl hEq =>
      rw [← hEq] at hD'v₀
      simp only [D, pebblingSingleStack_self] at hD'v₀
      omega
    | inr hstep_rest =>
      rcases hstep_rest with ⟨D₁, hstep, hrest⟩
      have hsz₁ : pebblingSize D₁ = 1 := by
        have hadd := hstep.pebblingSize_add_one
        simp only [D, pebblingSize_pebblingSingleStack] at hadd
        omega
      have hlt_two : ∀ u : V, D₁ u < 2 := fun u ↦ by
        have hle := le_pebblingSize D₁ u
        omega
      have hEq : D' = D₁ := hrest.eq_of_forall_lt_two hlt_two
      rw [hEq] at hD'v₀
      rcases pebblingStep_iff.mp hstep with ⟨x, y, hadj_xy, hx2, hx', hy', hz'⟩
      have hxv₀ : x = v₀ := by
        by_contra hne
        simp only [D, pebblingSingleStack_of_ne 2 hne] at hx2
        omega
      subst hxv₀
      simp only [D, pebblingSingleStack_self] at hx'
      omega

/-- On `Fin 2`, the complete graph $K_2$ has classical pebbling number `2`. -/
theorem pebblingNumber_complete_fin_two :
    (⊤ : SimpleGraph (Fin 2)).pebblingNumber = 2 :=
  pebblingNumber_complete_two_of_card (Fintype.card_fin 2)

/-- On `Fin 2`, the complete graph $K_2$ has singular pebbling number `3`. -/
theorem singularPebblingNumber_complete_fin_two :
    singularPebblingNumber (⊤ : SimpleGraph (Fin 2)) = 3 :=
  singularPebblingNumber_complete_two_of_card (Fintype.card_fin 2)

/-- The `3`-vertex path graph $P_3$ on `Fin 3` (`0 - 1 - 2`), a connected graph on `3` vertices
with minimum degree `1`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

@[simp]
lemma pathThreeGraph_adj (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

/-- Decidability of adjacency in `pathThreeGraph`. -/
instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj := fun u v ↦
  decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
    (pathThreeGraph_adj u v).symm

/-- Small-graph evaluations of classical and singular pebbling numbers across `K_1` ($\pi = 1$,
$\pi_s = \infty$, and non-monotonicity of `SingularReachable`), `K_2` ($\pi = 2$, $\pi_s = 3$),
disconnected `Fin 2` ($\pi_s = \pi = \infty$), `K_3` ($\pi_s = \pi = 3$), and `P_3` (connected,
$|V| = 3$, $\delta = 1$, $\pi_s = \pi$). -/
theorem singularPebblingNumber_small_graphs :
    ((⊤ : SimpleGraph (Fin 1)).pebblingNumber = 1 ∧
      singularPebblingNumber (⊤ : SimpleGraph (Fin 1)) = ⊤) ∧
    (SingularReachable (⊤ : SimpleGraph (Fin 1)) (pebblingSingleStack 0 1) 0 ∧
      ¬ SingularReachable (⊤ : SimpleGraph (Fin 1)) (pebblingSingleStack 0 2) 0) ∧
    ((⊤ : SimpleGraph (Fin 2)).pebblingNumber = 2 ∧
      singularPebblingNumber (⊤ : SimpleGraph (Fin 2)) = 3) ∧
    (singularPebblingNumber (⊥ : SimpleGraph (Fin 2)) = ⊤ ∧
      (⊥ : SimpleGraph (Fin 2)).pebblingNumber = ⊤) ∧
    (singularPebblingNumber (⊤ : SimpleGraph (Fin 3)) = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).pebblingNumber = 3) ∧
    (pathThreeGraph.Connected ∧ pathThreeGraph.minDegree = 1 ∧
      singularPebblingNumber pathThreeGraph = pathThreeGraph.pebblingNumber) := by
  refine ⟨⟨pebblingNumber_complete_fin_one, singularPebblingNumber_complete_fin_one⟩,
    ⟨singularReachable_of_eq_one (pebblingSingleStack_self 0 1), ?_⟩,
    ⟨pebblingNumber_complete_fin_two, singularPebblingNumber_complete_fin_two⟩,
    ⟨?_, pebblingNumber_bot_of_nontrivial⟩,
    ⟨?_, by rw [pebblingNumber_top, Fintype.card_fin, Nat.cast_ofNat]⟩,
    ⟨?_, by decide,
      singularPebblingNumber_eq_pebblingNumber_of_three_le_card pathThreeGraph (by simp)⟩⟩
  · intro hr
    obtain ⟨D', hsteps, h1⟩ := singularReachable_iff.mp hr
    have hno : ∀ {A B : Fin 1 → ℕ}, ¬ (⊤ : SimpleGraph (Fin 1)).PebblingStep A B := by
      rintro A B ⟨x, y, hadj, -⟩
      exact hadj.ne (Subsingleton.elim x y)
    rcases PebblingSteps.cases_head_iff.mp hsteps with hEq | ⟨_, hstep, _⟩
    · rw [← hEq, pebblingSingleStack_self] at h1
      omega
    · exact absurd hstep hno
  · have hdisc : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := fun h ↦ by
      obtain ⟨w⟩ := h 0 1
      have h01 : (0 : Fin 2) = 1 := reachable_bot.mp ⟨w⟩
      omega
    rw [singularPebblingNumber_eq_pebblingNumber_of_two_disconnected (⊥ : SimpleGraph (Fin 2))
      (Fintype.card_fin 2) hdisc, pebblingNumber_bot_of_nontrivial]
  · rw [singularPebblingNumber_eq_pebblingNumber_of_three_le_card (⊤ : SimpleGraph (Fin 3))
      (by simp), pebblingNumber_top, Fintype.card_fin, Nat.cast_ofNat]
  · refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨Walk.cons (by simp [pathThreeGraph]) .nil⟩
    · exact ⟨Walk.cons (v := (1 : Fin 3)) (by simp [pathThreeGraph])
        (Walk.cons (by simp [pathThreeGraph]) .nil)⟩
    · exact ⟨Walk.cons (by simp [pathThreeGraph]) .nil⟩
    · exact ⟨.nil⟩
    · exact ⟨Walk.cons (by simp [pathThreeGraph]) .nil⟩
    · exact ⟨Walk.cons (v := (1 : Fin 3)) (by simp [pathThreeGraph])
        (Walk.cons (by simp [pathThreeGraph]) .nil)⟩
    · exact ⟨Walk.cons (by simp [pathThreeGraph]) .nil⟩
    · exact ⟨.nil⟩

end ExamplesAndSmallGraphs

end Papers.arxiv_2307_08113
