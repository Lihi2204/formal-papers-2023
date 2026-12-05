module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseHPhase2

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Phase 3a: Degree Bounds in `Q_H` and Unsplit Spine Path `P_even`

This module proves the first half of Phase 3 for `lem:unique_fracture_caseH`:
1. General tree sector, degree, and dead-end leaf-chain depth lemmas.
2. Adjacency classification and exact degree bounds for `caseHQ k d juncs`.
3. `caseH_rainbow_spine_path`: in any rainbow `T`-copy `S` inside `quotientHost`, the unique
   path `P_even` in `S_even` between `a0` (colour `0`) and `aL` (colour `L`) is the exact unsplit
   spine `spineV 0, spineV 1, ..., spineV L` with `colE (spineV s) = s`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. General Tree Sector, Degree & Leaf-Chain Helpers -/

section TreeSectorHelpers

theorem mem_sector_of_adj_ne {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {x y a b : V} (hxy : G.Adj x y) (ha : a ∈ hG.sector x y)
    (hab : G.Adj a b) (hbx : b ≠ x) : b ∈ hG.sector x y := by
  rcases (hG.adj_iff_isChild_or_isChild (o := x)).mp hab with hc | hp
  · exact hG.isAncestor_trans ha hc.isAncestor
  · obtain ⟨c, ⟨hxc, hcb⟩, _⟩ := (hG.mem_sector_ne_iff_existsUnique_child
      (o := x) (u := x) (v := b)).mp ⟨hG.isAncestor_root x b, hbx⟩
    have hcy : c = y := by
      by_contra hne
      have ha_c : a ∈ hG.sector x c := hG.isAncestor_trans hcb hp.isAncestor
      exact Set.disjoint_left.mp
        (hG.disjoint_sector_of_isChild_ne hxc ⟨hxy, hG.isAncestor_root x y⟩ hne) ha_c ha
    rwa [← hcy]

theorem degree_pos_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) {a b : V} (hab : a ≠ b) (u : V) : 1 ≤ G.degree u := by
  have hex : ∃ v, v ≠ u := by
    by_cases hua : u = a
    · exact ⟨b, by rw [hua]; exact hab.symm⟩
    · exact ⟨a, Ne.symm hua⟩
  rcases hex with ⟨v, hvu⟩
  let q := hG.uniquePath u v
  have hpos : 0 < q.length := by
    rw [hG.uniquePath_length_eq_dist]; exact hG.1.pos_dist_of_ne hvu.symm
  have hadj : G.Adj u (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using q.adj_getVert_succ hpos
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨q.getVert 1, (SimpleGraph.mem_neighborFinset G u _).mpr hadj⟩

theorem uniquePath_internal_nbrs {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {a b u : V}
    (hu : u ∈ (hG.uniquePath a b).support) (hua : u ≠ a) (hub : u ≠ b) :
    ∃ v₁ v₂, v₁ ≠ v₂ ∧ G.Adj u v₁ ∧ G.Adj u v₂ ∧
      v₁ ∈ (hG.uniquePath a b).support ∧ v₂ ∈ (hG.uniquePath a b).support := by
  set P := hG.uniquePath a b
  have hP := hG.uniquePath_isPath a b
  obtain ⟨j, hj_eq, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
  have hj0 : 0 < j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this, SimpleGraph.Walk.getVert_zero] at hj_eq
    exact hua hj_eq.symm
  have hjL : j < P.length := by
    by_contra hL
    have : j = P.length := by omega
    rw [this, SimpleGraph.Walk.getVert_length] at hj_eq
    exact hub hj_eq.symm
  refine ⟨P.getVert (j - 1), P.getVert (j + 1), ?_, ?_, ?_,
    P.getVert_mem_support _, P.getVert_mem_support _⟩
  · intro heq
    rw [SimpleGraph.Walk.getVert_eq_support_getElem P (by omega),
      SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)] at heq
    have := hP.support_nodup.getElem_inj_iff.mp heq
    omega
  · have h := P.adj_getVert_succ (i := j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega, hj_eq] at h
    exact h.symm
  · have h := P.adj_getVert_succ (i := j) hjL
    rwa [hj_eq] at h

theorem degree_ge_two_of_mem_uniquePath_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {a b u : V}
    (hu : u ∈ (hG.uniquePath a b).support) (hua : u ≠ a) (hub : u ≠ b) :
    2 ≤ G.degree u := by
  classical
  obtain ⟨v₁, v₂, hne, h1, h2, _, _⟩ := uniquePath_internal_nbrs hG hu hua hub
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

theorem adj_mem_uniquePath_of_deg_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {a b u w : V}
    (hu : u ∈ (hG.uniquePath a b).support) (hua : u ≠ a) (hub : u ≠ b)
    (hdeg : G.degree u = 2) (huw : G.Adj u w) :
    w ∈ (hG.uniquePath a b).support := by
  classical
  obtain ⟨v₁, v₂, hne, h1, h2, hm1, hm2⟩ := uniquePath_internal_nbrs hG hu hua hub
  have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hcard : ({v₁, v₂} : Finset V).card = (G.neighborFinset u).card := by
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hw_mem : w ∈ ({v₁, v₂} : Finset V) := heq ▸ (SimpleGraph.mem_neighborFinset G u w).mpr huw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
  rcases hw_mem with rfl | rfl <;> assumption

theorem dist_triangle_tree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (a b c : V) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  let w := (hG.uniquePath a b).append (hG.uniquePath b c)
  have hle := SimpleGraph.dist_le w
  rw [SimpleGraph.Walk.length_append, hG.uniquePath_length_eq_dist,
    hG.uniquePath_length_eq_dist] at hle
  exact hle

/-- In a tree `G` whose branches off `P = hG.uniquePath a0 aL` all have depth `≤ d`, any simple
chain `x 0, x 1, ..., x m` (`m ≥ 1`) whose interior vertices `x 1, ..., x (m-1)` have degree `2`
and whose tip `x m` has degree `1`, with `x s ∉ {a0, aL}` for all `s > 0`, has length `m ≤ d`. -/
theorem leaf_chain_len_le_depth {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) {a0 aL : V} {d m : ℕ} (hm : 1 ≤ m)
    (hdepth : ∀ u w, u ∈ (hG.uniquePath a0 aL).support → G.Adj u w →
      w ∉ (hG.uniquePath a0 aL).support → ∀ z ∈ hG.sector u w, G.dist u z ≤ d)
    (x : Fin (m + 1) → V) (hx_inj : Function.Injective x)
    (hx_adj : ∀ s : Fin m, G.Adj (x s.castSucc) (x s.succ))
    (hnot_ends : ∀ s : Fin (m + 1), 0 < s.1 → x s ≠ a0 ∧ x s ≠ aL)
    (hint_deg2 : ∀ s : Fin (m + 1), 0 < s.1 → s.1 < m → G.degree (x s) = 2)
    (hleaf_deg1 : G.degree (x ⟨m, by omega⟩) = 1) :
    m ≤ d := by
  classical
  set P := hG.uniquePath a0 aL
  let leaf := x ⟨m, by omega⟩
  have hleaf_notP : leaf ∉ P.support := by
    intro hmem
    have hne := hnot_ends ⟨m, by omega⟩ (by dsimp only; omega)
    have hge2 := degree_ge_two_of_mem_uniquePath_ne hG hmem hne.1 hne.2
    dsimp only [leaf] at hge2; omega
  have hx_notP : ∀ s : Fin (m + 1), 0 < s.1 → x s ∉ P.support := by
    intro s hs0
    have hback : ∀ c, c < m → x ⟨m - c, by omega⟩ ∉ P.support := by
      intro c
      induction c with
      | zero => intro _; simpa [leaf] using hleaf_notP
      | succ c ih =>
        intro hc hmem
        have hne := hnot_ends ⟨m - (c + 1), by omega⟩ (by dsimp only; omega)
        have hdeg2 := hint_deg2 ⟨m - (c +
          1), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hadj_next : G.Adj (x ⟨m - (c + 1), by omega⟩) (x ⟨m - c, by omega⟩) := by
          have h := hx_adj ⟨m - (c + 1), by omega⟩
          have h1 : (⟨m - (c + 1), by omega⟩ : Fin m).succ = ⟨m - c, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rwa [h1] at h
        exact ih (by omega) (adj_mem_uniquePath_of_deg_eq_two hG hmem hne.1 hne.2 hdeg2 hadj_next)
    have h1 := hback (m - s.1) (by omega)
    have heq : (⟨m - (m - s.1), by omega⟩ : Fin (m + 1)) = s := Fin.ext (by dsimp only; omega)
    rwa [heq] at h1
  obtain ⟨u, huP, hu_min⟩ := Finset.exists_min_image P.support.toFinset
    (fun v => G.dist v leaf)
    ⟨a0, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support P)⟩
  rw [List.mem_toFinset] at huP
  have hu_ne : u ≠ leaf := fun h => hleaf_notP (h ▸ huP)
  set q := hG.uniquePath u leaf
  have hq_pos : 0 < q.length := by
    rw [hG.uniquePath_length_eq_dist]; exact hG.1.pos_dist_of_ne hu_ne
  set y := q.getVert 1
  have huy : G.Adj u y := by
    simpa [y, SimpleGraph.Walk.getVert_zero] using q.adj_getVert_succ hq_pos
  have hleaf_sec : leaf ∈ hG.sector u y := by
    rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
    exact q.getVert_mem_support 1
  have hy_notP : y ∉ P.support := by
    intro hyP
    have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hleaf_sec
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr huy] at h1
    have h2 := hu_min y (List.mem_toFinset.mpr hyP)
    omega
  have hdist_le : G.dist u leaf ≤ d := hdepth u y huP huy hy_notP leaf hleaf_sec
  -- Show `x 0 ∈ q.support` by considering the first vertex of `q` in `Lset = {x 1, ..., x m}`.
  have hx0_on_q : x 0 ∈ q.support := by
    let Lset : Set V := {v | ∃ s : Fin (m + 1), 0 < s.1 ∧ v = x s}
    have hu_notL : u ∉ Lset := by rintro ⟨s, hs0, rfl⟩; exact hx_notP s hs0 huP
    have hleaf_inL : leaf ∈ Lset := ⟨⟨m, by omega⟩, hm, rfl⟩
    let J : Finset (Fin (q.length + 1)) := Finset.univ.filter fun j => q.getVert j.1 ∈ Lset
    have hJ_ne : J.Nonempty := ⟨⟨q.length, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [SimpleGraph.Walk.getVert_length]; exact hleaf_inL⟩⟩
    let j := J.min' hJ_ne
    have hj_in : q.getVert j.1 ∈ Lset := (Finset.mem_filter.mp (Finset.min'_mem J hJ_ne)).2
    have hj_pos : 0 < j.1 := by
      by_contra h0
      have hje : j.1 = 0 := by omega
      rw [hje, SimpleGraph.Walk.getVert_zero] at hj_in
      exact hu_notL hj_in
    have hprev_notL : q.getVert (j.1 - 1) ∉ Lset := by
      intro hmem
      have hlt : (⟨j.1 - 1, by omega⟩ : Fin (q.length + 1)) ∈ J :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      have hle : j.1 ≤ j.1 - 1 := Finset.min'_le J ⟨j.1 - 1, by omega⟩ hlt
      omega
    have hadj_j : G.Adj (q.getVert j.1) (q.getVert (j.1 - 1)) := by
      have h := q.adj_getVert_succ (i := j.1 - 1) (by omega)
      rw [show j.1 - 1 + 1 = j.1 by omega] at h
      exact h.symm
    rcases hj_in with ⟨s, hs0, hs_eq⟩
    rw [hs_eq] at hadj_j
    have hprev_eq_x0 : q.getVert (j.1 - 1) = x 0 := by
      by_cases hsm : s.1 = m
      · have hs_eqm : s = ⟨m, by omega⟩ := Fin.ext hsm
        rw [hs_eqm] at hadj_j
        have hprev_adj : G.Adj (x ⟨m, by omega⟩) (x ⟨m - 1, by omega⟩) := by
          have h := (hx_adj ⟨m - 1, by omega⟩).symm
          have h1 : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rwa [h1] at h
        have hsub : ({x ⟨m - 1, by omega⟩} : Finset V) ⊆ G.neighborFinset (x ⟨m, by omega⟩) :=
          Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mpr hprev_adj)
        have hcard : ({x ⟨m - 1, by omega⟩} : Finset V).card =
            (G.neighborFinset (x ⟨m, by omega⟩)).card := by
          rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hleaf_deg1]
        have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
        have hmem : q.getVert (j.1 - 1) ∈ ({x ⟨m - 1, by omega⟩} : Finset V) :=
          heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_j
        rw [Finset.mem_singleton] at hmem
        by_cases hm1 : m = 1
        · rw [hmem]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
        · exact absurd ⟨⟨m - 1, by omega⟩, by dsimp only; omega, hmem⟩ hprev_notL
      · have hs_lt : s.1 < m := by omega
        have hprev_adj : G.Adj (x s) (x ⟨s.1 - 1, by omega⟩) := by
          have h := (hx_adj ⟨s.1 - 1, by omega⟩).symm
          have h1 : (⟨s.1 - 1, by omega⟩ : Fin m).succ = s :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rwa [h1] at h
        have hnext_adj : G.Adj (x s) (x ⟨s.1 + 1, by omega⟩) := hx_adj ⟨s.1, hs_lt⟩
        have hne_pn : x ⟨s.1 - 1, by omega⟩ ≠ x ⟨s.1 + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hx_inj h); dsimp only at this; omega
        have hsub : ({x ⟨s.1 - 1, by omega⟩, x ⟨s.1 + 1, by omega⟩} : Finset V) ⊆
            G.neighborFinset (x s) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl <;> assumption
        have hcard : ({x ⟨s.1 - 1, by omega⟩, x ⟨s.1 + 1, by omega⟩} : Finset V).card =
            (G.neighborFinset (x s)).card := by
          rw [Finset.card_pair hne_pn, SimpleGraph.card_neighborFinset_eq_degree,
            hint_deg2 s hs0 hs_lt]
        have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
        have hmem : q.getVert (j.1 - 1) ∈
            ({x ⟨s.1 - 1, by omega⟩, x ⟨s.1 + 1, by omega⟩} : Finset V) :=
          heq ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · by_cases hs1 : s.1 = 1
          · rw [h1]; congr 1; exact Fin.ext (by simp only [Fin.val_zero]; omega)
          · exact absurd ⟨⟨s.1 - 1, by omega⟩, by dsimp only; omega, h1⟩ hprev_notL
        · exact absurd ⟨⟨s.1 + 1, by omega⟩, by dsimp only; omega, h2⟩ hprev_notL
    rw [← hprev_eq_x0]
    exact q.getVert_mem_support (j.1 - 1)
  have hdist_x : G.dist (x 0) leaf = m := by
    have hup := hG.uniquePath_eq_of_isPath (walkOfPath_isPath x hx_inj hx_adj)
    rw [← hG.uniquePath_length_eq_dist, ← hup, walkOfPath_length]
  have hanc := hG.isAncestor_iff_dist_add_dist_eq.mp hx0_on_q
  omega

end TreeSectorHelpers

/-! ### 2. Adjacency Classification and Degree Bounds for `caseHQ k d juncs` -/

section CaseHQDegrees

theorem caseHQ_adj_cases {k d : ℕ} {juncs : List ℕ} {a b : ℕ}
    (hab : (caseHQ k d juncs).toSimpleGraph.Adj a b) :
    (∃ p < caseHCoreLen k juncs, (a = p ∧ b = p + 1) ∨ (b = p ∧ a = p + 1)) ∨
    (∃ r < 2 * k * (2 * k),
      (d ≤ 1 ∧ ((a = caseHJPos juncs r ∧ b = caseHMidVert k (caseHCoreLen k juncs) d r) ∨
                (b = caseHJPos juncs r ∧ a = caseHMidVert k (caseHCoreLen k juncs) d r))) ∨
      (2 ≤ d ∧ ((a = caseHJPos juncs r ∧ b = caseHRayVert (caseHCoreLen k juncs) d r 1) ∨
                (b = caseHJPos juncs r ∧ a = caseHRayVert (caseHCoreLen k juncs) d r 1))) ∨
      (2 ≤ d ∧ ∃ t, 1 ≤ t ∧ t + 1 < d ∧
        ((a = caseHRayVert (caseHCoreLen k juncs) d r t ∧
          b = caseHRayVert (caseHCoreLen k juncs) d r (t + 1)) ∨
         (b = caseHRayVert (caseHCoreLen k juncs) d r t ∧
          a = caseHRayVert (caseHCoreLen k juncs) d r (t + 1)))) ∨
      (2 ≤ d ∧ ((a = caseHRayVert (caseHCoreLen k juncs) d r (d - 1) ∧
                 b = caseHMidVert k (caseHCoreLen k juncs) d r) ∨
                (b = caseHRayVert (caseHCoreLen k juncs) d r (d - 1) ∧
                 a = caseHMidVert k (caseHCoreLen k juncs) d r)))) := by
  rw [Graph.toSimpleGraph_adj] at hab
  rcases hab.2 with h | h
  · rw [caseHQ_mem_edges_iff] at h
    rcases h with ⟨p, hp, ha, hb⟩ | ⟨r, hr, hre⟩
    · exact Or.inl ⟨p, hp, Or.inl ⟨ha, hb⟩⟩
    · right; refine ⟨r, hr, ?_⟩
      rcases hre with ⟨hd1, rfl, rfl⟩ | ⟨hd2, rfl, rfl⟩ | ⟨hd2, t, ht1, ht2, rfl, rfl⟩ |
        ⟨hd2, rfl, rfl⟩
      · exact Or.inl ⟨hd1, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨hd2, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hd2, t, ht1, ht2, Or.inl ⟨rfl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hd2, Or.inl ⟨rfl, rfl⟩⟩))
  · rw [caseHQ_mem_edges_iff] at h
    rcases h with ⟨p, hp, ha, hb⟩ | ⟨r, hr, hre⟩
    · exact Or.inl ⟨p, hp, Or.inr ⟨ha, hb⟩⟩
    · right; refine ⟨r, hr, ?_⟩
      rcases hre with ⟨hd1, rfl, rfl⟩ | ⟨hd2, rfl, rfl⟩ | ⟨hd2, t, ht1, ht2, rfl, rfl⟩ |
        ⟨hd2, rfl, rfl⟩
      · exact Or.inl ⟨hd1, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr (Or.inl ⟨hd2, Or.inr ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hd2, t, ht1, ht2, Or.inr ⟨rfl, rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hd2, Or.inr ⟨rfl, rfl⟩⟩))

theorem caseHQ_degree_bounds {k d : ℕ} {juncs : List ℕ} (hj : CaseHJuncSpec k d juncs) :
    let Q := caseHQ k d juncs
    let N := 2 * k * (2 * k)
    let L := caseHCoreLen k juncs
    have : Q.induced.LocallyFinite := by classical infer_instance
    (∀ q, 0 < q → ∀ hqL : q < L, (∀ r < N, q ≠ caseHJPos juncs r) →
      Q.induced.degree ⟨q, (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl (by omega))⟩ ≤ 2) ∧
    (Q.induced.degree ⟨0, (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl (Nat.zero_le _))⟩ ≤ 2) ∧
    (Q.induced.degree ⟨L, (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl le_rfl)⟩ ≤ 2) ∧
    (∀ r (hr : r < N),
      Q.induced.degree ⟨caseHJPos juncs r,
        (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inl (caseHJPos_le_coreLen hj hr))⟩ ≤ 3) ∧
    (∀ r (hr : r < N),
      Q.induced.degree ⟨caseHMidVert k L d r,
        (caseHQ_mem_vertices_iff hj.hk).mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩))⟩ ≤ 2) := by
  classical
  let Q := caseHQ k d juncs
  let N := 2 * k * (2 * k)
  let L := caseHCoreLen k juncs
  have hk := hj.hk
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hjPos_0 : caseHJPos juncs 0 = 0 := by simp only [caseHJPos_def]; omega
  have hjPos_last : caseHJPos juncs (N - 1) = L := rfl
  have hjPos_inj : ∀ r₁ r₂, r₁ < N → r₂ < N →
      caseHJPos juncs r₁ = caseHJPos juncs r₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := caseHJPos_strictMono hj hlt hr₂; omega
    · have := caseHJPos_strictMono hj hgt hr₁; omega
  have hQ_deg_le : ∀ {q : ℕ} (hq : q ∈ Q.vertices) (S_n : Finset ℕ),
      (∀ b, Q.toSimpleGraph.Adj q b → b ∈ S_n) → Q.induced.degree ⟨q, hq⟩ ≤ S_n.card := by
    intro q hq S_n hsub
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn (s := Q.induced.neighborFinset ⟨q, hq⟩) (t := S_n)
      Subtype.val (fun b hb => by
        rw [Finset.mem_coe] at hb ⊢
        rw [SimpleGraph.mem_neighborFinset] at hb
        exact hsub b.1 hb)
      (fun _ _ _ _ hab => Subtype.ext hab)
  have hL_def : caseHCoreLen k juncs = L := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq0 hqL hnj
    refine (hQ_deg_le ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega))) {q - 1, q + 1}
      fun b hab => ?_).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcab := caseHQ_adj_cases hab; rw [hL_def] at hcab
    rcases hcab with ⟨p, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨r, hr, hre⟩
    · right; rfl
    · left; omega
    · exfalso
      rcases hre with ⟨_, ⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨hd2, ⟨heq, _⟩ | ⟨_, heq⟩⟩ |
          ⟨hd2, t, ht1, ht2, ⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨hd2, ⟨heq, _⟩ | ⟨_, heq⟩⟩
      · exact hnj r hr heq
      · have := caseHMidVert_ge k L d r; omega
      · exact hnj r hr heq
      · have := (caseHRayVert_bounds (L := L) hr le_rfl (by omega : 1 < d)).1; omega
      · have := (caseHRayVert_bounds (L := L) hr ht1 (by omega : t < d)).1; omega
      · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ t + 1) ht2).1; omega
      · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ d - 1) (by omega : d - 1 < d)).1
        omega
      · have := caseHMidVert_ge k L d r; omega
  · let c0 := if d ≤ 1 then caseHMidVert k L d 0 else caseHRayVert L d 0 1
    refine (hQ_deg_le ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (Nat.zero_le _))) {1, c0}
      fun b hab => ?_).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcab := caseHQ_adj_cases hab; rw [hL_def] at hcab
    rcases hcab with ⟨p, _, ⟨h0, rfl⟩ | ⟨rfl, h0⟩⟩ | ⟨r, hr, hre⟩
    · left; omega
    · omega
    · rcases hre with ⟨hd1, ⟨h0, rfl⟩ | ⟨_, h0⟩⟩ | ⟨hd2, ⟨h0, rfl⟩ | ⟨_, h0⟩⟩ |
          ⟨hd2, t, ht1, ht2, ⟨h0, _⟩ | ⟨_, h0⟩⟩ | ⟨hd2, ⟨h0, _⟩ | ⟨_, h0⟩⟩
      · have hr0 : r = 0 := (hjPos_inj 0 r (by omega) hr (hjPos_0.trans h0)).symm
        subst hr0; right; simp [c0, hd1]
      · have := caseHMidVert_ge k L d r; omega
      · have hr0 : r = 0 := (hjPos_inj 0 r (by omega) hr (hjPos_0.trans h0)).symm
        subst hr0; right; simp [c0, show ¬d ≤ 1 by omega]
      · have := (caseHRayVert_bounds (L := L) hr le_rfl (by omega : 1 < d)).1; omega
      · have := (caseHRayVert_bounds (L := L) hr ht1 (by omega : t < d)).1; omega
      · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ t + 1) ht2).1; omega
      · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ d - 1) (by omega : d - 1 < d)).1
        omega
      · have := caseHMidVert_ge k L d r; omega
  · let cL := if d ≤ 1 then caseHMidVert k L d (N - 1) else caseHRayVert L d (N - 1) 1
    refine (hQ_deg_le ((caseHQ_mem_vertices_iff hk).mpr (Or.inl le_rfl)) {L - 1, cL}
      fun b hab => ?_).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcab := caseHQ_adj_cases hab; rw [hL_def] at hcab
    rcases hcab with ⟨p, hp, ⟨hL', rfl⟩ | ⟨rfl, hL'⟩⟩ | ⟨r, hr, hre⟩
    · omega
    · left; omega
    · rcases hre with ⟨hd1, ⟨hL', rfl⟩ | ⟨_, hL'⟩⟩ | ⟨hd2, ⟨hL', rfl⟩ | ⟨_, hL'⟩⟩ |
          ⟨hd2, t, ht1, ht2, ⟨hL', _⟩ | ⟨_, hL'⟩⟩ | ⟨hd2, ⟨hL', _⟩ | ⟨_, hL'⟩⟩
      · have hrN : r = N - 1 :=
          (hjPos_inj (N - 1) r (by omega) hr (hjPos_last.trans hL')).symm
        subst hrN; right; simp [cL, hd1]
      · have := caseHMidVert_ge k L d r; omega
      · have hrN : r = N - 1 :=
          (hjPos_inj (N - 1) r (by omega) hr (hjPos_last.trans hL')).symm
        subst hrN; right; simp [cL, show ¬d ≤ 1 by omega]
      · have := (caseHRayVert_bounds (L := L) hr le_rfl (by omega : 1 < d)).1; omega
      · have := (caseHRayVert_bounds (L := L) hr ht1 (by omega : t < d)).1; omega
      · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ t + 1) ht2).1; omega
      · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ d - 1) (by omega : d - 1 < d)).1
        omega
      · have := caseHMidVert_ge k L d r; omega
  · intro r hr
    let cr := if d ≤ 1 then caseHMidVert k L d r else caseHRayVert L d r 1
    refine (hQ_deg_le
      ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (caseHJPos_le_coreLen hj hr)))
      {caseHJPos juncs r - 1, caseHJPos juncs r + 1, cr}
      fun b hab => ?_).trans Finset.card_le_three
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcab := caseHQ_adj_cases hab; rw [hL_def] at hcab
    rcases hcab with ⟨p, _, ⟨hp, rfl⟩ | ⟨rfl, hp⟩⟩ | ⟨r', hr', hre⟩
    · right; left; omega
    · left; omega
    · rcases hre with ⟨hd1, ⟨heq, rfl⟩ | ⟨_, heq⟩⟩ | ⟨hd2, ⟨heq, rfl⟩ | ⟨_, heq⟩⟩ |
          ⟨hd2, t, ht1, ht2, ⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨hd2, ⟨heq, _⟩ | ⟨_, heq⟩⟩
      · have hrr := hjPos_inj r r' hr hr' heq; subst hrr; right; right; simp [cr, hd1]
      · have := caseHJPos_le_coreLen hj hr; rw [hL_def] at this
        have := caseHMidVert_ge k L d r'; omega
      · have hrr := hjPos_inj r r' hr hr' heq; subst hrr
        right; right; simp [cr, show ¬d ≤ 1 by omega]
      · have := caseHJPos_le_coreLen hj hr; rw [hL_def] at this
        have := (caseHRayVert_bounds (L := L) hr' le_rfl (by omega : 1 < d)).1; omega
      · have := caseHJPos_le_coreLen hj hr; rw [hL_def] at this
        have := (caseHRayVert_bounds (L := L) hr' ht1 (by omega : t < d)).1; omega
      · have := caseHJPos_le_coreLen hj hr; rw [hL_def] at this
        have := (caseHRayVert_bounds (L := L) hr' (by omega : 1 ≤ t + 1) ht2).1; omega
      · have := caseHJPos_le_coreLen hj hr; rw [hL_def] at this
        have := (caseHRayVert_bounds (L := L) hr' (by omega : 1 ≤ d - 1) (by omega : d - 1 < d)).1
        omega
      · have := caseHJPos_le_coreLen hj hr; rw [hL_def] at this
        have := caseHMidVert_ge k L d r'; omega
  · intro r hr
    let r' := chordPartner k r
    let lastV (s : ℕ) := if d ≤ 1 then caseHJPos juncs s else caseHRayVert L d s (d - 1)
    refine (hQ_deg_le
      ((caseHQ_mem_vertices_iff hk).mpr (Or.inr (Or.inr ⟨r, hr, rfl⟩))) {lastV r, lastV r'}
      fun b hab => ?_).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcab := caseHQ_adj_cases hab; rw [hL_def] at hcab
    rcases hcab with ⟨p, _, ⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨s, hs, hre⟩
    · have := caseHMidVert_ge k L d r; omega
    · have := caseHMidVert_ge k L d r; omega
    · rcases hre with ⟨hd1, ⟨heq, _⟩ | ⟨rfl, heq⟩⟩ | ⟨hd2, ⟨heq, _⟩ | ⟨_, heq⟩⟩ |
          ⟨hd2, t, ht1, ht2, ⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨hd2, ⟨heq, _⟩ | ⟨rfl, heq⟩⟩
      · have := caseHMidVert_ge k L d r
        have := caseHJPos_le_coreLen hj hs; rw [hL_def] at this; omega
      · rcases (caseHMidVert_eq_iff hk hr hs).mp heq with rfl | hsr
        · left; simp [lastV, hd1]
        · right; simp [lastV, hd1, r', hsr, chordPartner_invol hk hs]
      · have := caseHMidVert_ge k L d r
        have := caseHJPos_le_coreLen hj hs; rw [hL_def] at this; omega
      · have := caseHMidVert_ge k L d r
        have := (caseHRayVert_bounds (L := L) hs le_rfl (by omega : 1 < d)).2; omega
      · have := caseHMidVert_ge k L d r
        have := (caseHRayVert_bounds (L := L) hs ht1 (by omega : t < d)).2; omega
      · have := caseHMidVert_ge k L d r
        have := (caseHRayVert_bounds (L := L) hs (by omega : 1 ≤ t + 1) ht2).2; omega
      · have := caseHMidVert_ge k L d r
        have := (caseHRayVert_bounds (L := L) hs (by omega : 1 ≤ d - 1) (by omega : d - 1 < d)).2
        omega
      · rcases (caseHMidVert_eq_iff hk hr hs).mp heq with rfl | hsr
        · left; simp [lastV, show ¬d ≤ 1 by omega]
        · right; simp [lastV, show ¬d ≤ 1 by omega, r', hsr, chordPartner_invol hk hs]

end CaseHQDegrees

/-! ### 3. Phase 3a: Exact Unsplit Spine Path `P_even` in `S_even` -/

section CaseHSpinePath

private theorem caseH_seg_unsplit_and_on_P_aux {EvenV : Type*} [Finite EvenV]
    {S_even : SimpleGraph EvenV} [S_even.LocallyFinite] (hSev : S_even.IsTree)
    {k d : ℕ} {juncs : List ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hjunc : CaseHJuncSpec k d juncs)
    {a0 aL : EvenV} {colE : EvenV → ℕ}
    (hcol_a0 : colE a0 = 0) (hcol_aL : colE aL = caseHCoreLen k juncs)
    (hdepth_le_d : ∀ (u w : EvenV), u ∈ (hSev.uniquePath a0 aL).support →
      S_even.Adj u w → w ∉ (hSev.uniquePath a0 aL).support →
      ∀ z ∈ hSev.sector u w, S_even.dist u z ≤ d)
    (spL spR : ∀ p, p < caseHCoreLen k juncs → EvenV)
    (hsp_adj : ∀ p (hp : p < caseHCoreLen k juncs), S_even.Adj (spL p hp) (spR p hp))
    (hsp_colL : ∀ p (hp : p < caseHCoreLen k juncs), colE (spL p hp) = p)
    (hsp_colR : ∀ p (hp : p < caseHCoreLen k juncs), colE (spR p hp) = p + 1)
    (hnonJunc_nbrs : ∀ q (_ : 0 < q) (hqL : q < caseHCoreLen k juncs),
      (∀ r < 2 * k * (2 * k), q ≠ caseHJPos juncs r) →
      ∀ u w : EvenV, colE u = q → S_even.Adj u w →
        (u = spR (q - 1) (by omega) ∧ w = spL (q - 1) (by omega)) ∨
        (u = spL q hqL ∧ w = spR q hqL))
    (hdeg2_of_two_nbrs : ∀ (q : ℕ), 0 < q → q < caseHCoreLen k juncs →
      (∀ r < 2 * k * (2 * k), q ≠ caseHJPos juncs r) → ∀ (u v₁ v₂ : EvenV), colE u = q →
      v₁ ≠ v₂ → S_even.Adj u v₁ → S_even.Adj u v₂ → S_even.degree u = 2)
    (hsplit_deg1 : ∀ (q : ℕ), 0 < q → q < caseHCoreLen k juncs →
      (∀ r < 2 * k * (2 * k), q ≠ caseHJPos juncs r) →
      ∀ u₁ u₂ : EvenV, colE u₁ = q → colE u₂ = q → u₁ ≠ u₂ →
        S_even.degree u₁ = 1 ∧ S_even.degree u₂ = 1) :
    ∀ r (hr : r + 1 < 2 * k * (2 * k)),
      let p₀ := caseHJPos juncs r
      let p₁ := caseHJPos juncs (r + 1)
      have hp₁L : p₁ ≤ caseHCoreLen k juncs := caseHJPos_le_coreLen hjunc (by omega)
      (∀ t (ht0 : 0 < t) (ht1 : t < p₁ - p₀),
        spR (p₀ + t - 1) (by omega) = spL (p₀ + t) (by omega)) ∧
      (∀ t (ht : t < p₁ - p₀),
        spL (p₀ + t) (by omega) ∈ (hSev.uniquePath a0 aL).support ∧
        spR (p₀ + t) (by omega) ∈ (hSev.uniquePath a0 aL).support) := by
  classical
  let _ : Fintype EvenV := Fintype.ofFinite EvenV
  have hdeg_irrel : ∀ (v : EvenV) (i₁ i₂ : Fintype (S_even.neighborSet v)),
      @SimpleGraph.degree EvenV S_even v i₁ = @SimpleGraph.degree EvenV S_even v i₂ :=
    fun v i₁ i₂ => by congr 1; exact Subsingleton.elim i₁ i₂
  have hdeg2_of_two_nbrs : ∀ (q : ℕ), 0 < q → q < caseHCoreLen k juncs →
      (∀ r < 2 * k * (2 * k), q ≠ caseHJPos juncs r) → ∀ (u v₁ v₂ : EvenV), colE u = q →
      v₁ ≠ v₂ → S_even.Adj u v₁ → S_even.Adj u v₂ →
      @SimpleGraph.degree EvenV S_even u (Subtype.fintype _) = 2 :=
    fun q hq0 hqL hnj u v₁ v₂ hcu hne h1 h2 =>
      (hdeg_irrel u _ _).trans (hdeg2_of_two_nbrs q hq0 hqL hnj u v₁ v₂ hcu hne h1 h2)
  have hsplit_deg1 : ∀ (q : ℕ), 0 < q → q < caseHCoreLen k juncs →
      (∀ r < 2 * k * (2 * k), q ≠ caseHJPos juncs r) →
      ∀ u₁ u₂ : EvenV, colE u₁ = q → colE u₂ = q → u₁ ≠ u₂ →
        @SimpleGraph.degree EvenV S_even u₁ (Subtype.fintype _) = 1 ∧
        @SimpleGraph.degree EvenV S_even u₂ (Subtype.fintype _) = 1 :=
    fun q hq0 hqL hnj u₁ u₂ h1 h2 hne =>
      let h := hsplit_deg1 q hq0 hqL hnj u₁ u₂ h1 h2 hne
      ⟨(hdeg_irrel u₁ _ _).trans h.1, (hdeg_irrel u₂ _ _).trans h.2⟩
  let N := 2 * k * (2 * k)
  let L := caseHCoreLen k juncs
  let i0 := juncs.getD 0 0
  set P_even := hSev.uniquePath a0 aL
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hi_le : ∀ r, r < N → i0 ≤ juncs.getD r 0 := fun r hr => by
    by_cases hr0 : r = 0
    · subst hr0; exact le_rfl
    · have := caseHJPos_strictMono hjunc (by omega : 0 < r) hr
      simp only [caseHJPos_def] at this; dsimp only [i0]; omega
  have hspL_congr : ∀ {x y} (hx : x < L) (hy : y < L), x = y → spL x hx = spL y hy := by
    rintro x _ hx hy rfl; rfl
  have hspR_congr : ∀ {x y} (hx : x < L) (hy : y < L), x = y → spR x hx = spR y hy := by
    rintro x _ hx hy rfl; rfl
  intro r hr
  set p₀ := caseHJPos juncs r
  set p₁ := caseHJPos juncs (r + 1)
  have hp₁L : p₁ ≤ L := caseHJPos_le_coreLen hjunc (by omega)
  have hlen_gt : 2 * d < p₁ - p₀ := by
    have hst := hjunc.hstep r (by omega)
    have h0 := hi_le r (by omega); have h1 := hi_le (r + 1) (by omega)
    dsimp only [p₀, p₁, i0] at *; simp only [caseHJPos_def]; omega
  set ℓ := p₁ - p₀
  have hnj_seg : ∀ t, 0 < t → t < ℓ → ∀ r' < N, p₀ + t ≠ caseHJPos juncs r' := by
    intro t ht0 ht1 r' hr' heq
    by_cases hle : r' ≤ r
    · by_cases heqr : r' = r
      · subst heqr; omega
      · have := caseHJPos_strictMono hjunc (by omega : r' < r) (by omega); omega
    · by_cases heq1 : r' = r + 1
      · subst heq1; omega
      · have := caseHJPos_strictMono hjunc (by omega : r + 1 < r') hr'; omega
  have hno_two_splits : ∀ a b (ha0 : 0 < a) (hab : a < b) (hb1 : b < ℓ),
      spR (p₀ + a - 1) (by omega) ≠ spL (p₀ + a) (by omega) →
      spR (p₀ + b - 1) (by omega) ≠ spL (p₀ + b) (by omega) → False := by
    intro a b ha0 hab hb1 hspA hspB
    let Sp : Finset ℕ := (Finset.Icc (a + 1) b).filter fun t =>
      ∃ (ht : t < ℓ), spR (p₀ + t - 1) (by omega) ≠ spL (p₀ + t) (by omega)
    have hSp_ne : Sp.Nonempty := ⟨b, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hb1, hspB⟩⟩
    let b' := Sp.min' hSp_ne
    have hb'_mem := Finset.mem_filter.mp (Finset.min'_mem Sp hSp_ne)
    have hb'_ge : a + 1 ≤ b' := (Finset.mem_Icc.mp hb'_mem.1).1
    have hb'_le : b' ≤ b := (Finset.mem_Icc.mp hb'_mem.1).2
    have hb'_sp : spR (p₀ + b' - 1) (by omega) ≠ spL (p₀ + b') (by omega) := hb'_mem.2.2
    have hmid_eq : ∀ t (ht1 : a < t) (ht2 : t < b'),
        spR (p₀ + t - 1) (by omega) = spL (p₀ + t) (by omega) := by
      intro t ht1 ht2
      by_contra hne
      have hmem : t ∈ Sp := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hne⟩
      have := Finset.min'_le Sp t hmem; omega
    let K : Set EvenV :=
      {v | (∃ (t : ℕ) (_ : a ≤ t) (_ : t < b'), v = spL (p₀ + t) (by omega)) ∨
           v = spR (p₀ + b' - 1) (by omega)}
    have hK_closed : ∀ u ∈ K, ∀ w, S_even.Adj u w → w ∈ K := by
      intro u hu w huw
      rcases hu with ⟨t, hta, htb, hu_eq⟩ | hu_eq
      · rw [hu_eq] at huw
        rcases hnonJunc_nbrs (p₀ + t) (by omega) (by omega)
            (hnj_seg t (by omega) (by omega)) (spL (p₀ + t) (by omega)) w
            (hsp_colL (p₀ + t) (by omega)) huw with
            ⟨h1, hw_eq⟩ | ⟨_, hw_eq⟩
        · by_cases hta' : t = a
          · subst hta'; exact absurd h1.symm hspA
          · left
            refine ⟨t - 1, by omega, by omega,
              hw_eq.trans (hspL_congr (by omega) (by omega) (by omega))⟩
        · by_cases htb' : t + 1 = b'
          · right; exact hw_eq.trans (hspR_congr (by omega) (by omega) (by omega))
          · left; refine ⟨t + 1, by omega, by omega, ?_⟩
            have heq := hmid_eq (t + 1) (by omega) (by omega)
            exact hw_eq.trans ((hspR_congr (by omega) (by omega) (by omega)).trans heq)
      · rw [hu_eq] at huw
        rcases hnonJunc_nbrs (p₀ + b') (by omega) (by omega)
            (hnj_seg b' (by omega) (by omega)) (spR (p₀ + b' - 1) (by omega)) w
            (by rw [hsp_colR (p₀ + b' - 1) (by omega)]; omega) huw with
            ⟨_, hw_eq⟩ | ⟨h1, _⟩
        · left
          refine ⟨b' - 1, by omega, by omega,
            hw_eq.trans (hspL_congr (by omega) (by omega) (by omega))⟩
        · exact absurd h1 hb'_sp
    have ha0_notK : a0 ∉ K := by
      rintro (⟨t, hta, htb, heq⟩ | heq)
      · have := congrArg colE heq; rw [hcol_a0, hsp_colL (p₀ + t) (by omega)] at this; omega
      · have := congrArg colE heq
        rw [hcol_a0, hsp_colR (p₀ + b' - 1) (by omega)] at this; omega
    have hwalkK : ∀ {u z : EvenV} (W : S_even.Walk u z), u ∈ K → z ∈ K := by
      intro u z W hu
      induction W with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hK_closed _ hu _ hadj)
    exact ha0_notK (hwalkK (hSev.uniquePath (spL (p₀ + a) (by omega)) a0)
      (Or.inl ⟨a, le_rfl, by omega, rfl⟩))
  have hunsplit : ∀ t (ht0 : 0 < t) (ht1 : t < ℓ),
      spR (p₀ + t - 1) (by omega) = spL (p₀ + t) (by omega) := by
    intro t₀ ht0 ht1
    by_contra hsplit
    have hother : ∀ t (ha : 0 < t) (hb : t < ℓ), t ≠ t₀ →
        spR (p₀ + t - 1) (by omega) = spL (p₀ + t) (by omega) := by
      intro t ha hb hne
      by_contra hsp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno_two_splits t t₀ ha hlt ht1 hsp hsplit
      · exact hno_two_splits t₀ t ht0 hgt hb hsplit hsp
    have hdeg1_pair := hsplit_deg1 (p₀ + t₀) (by omega) (by omega) (hnj_seg t₀ ht0 ht1)
      (spR (p₀ + t₀ - 1) (by omega)) (spL (p₀ + t₀) (by omega))
      (by rw [hsp_colR (p₀ + t₀ - 1) (by omega)]; omega)
      (hsp_colL (p₀ + t₀) (by omega)) hsplit
    have ht0_le_d : t₀ ≤ d := by
      let xL : Fin (t₀ + 1) → EvenV := fun s =>
        if hs : s.1 < t₀ then spL (p₀ + s.1) (by omega) else spR (p₀ + t₀ - 1) (by omega)
      have hxL_col : ∀ s : Fin (t₀ + 1), colE (xL s) = p₀ + s.1 := by
        intro s
        dsimp only [xL]; split_ifs with hs
        · exact hsp_colL (p₀ + s.1) (by omega)
        · rw [hsp_colR (p₀ + t₀ - 1) (by omega)]; omega
      have hxL_inj : Function.Injective xL := fun s₁ s₂ h =>
        Fin.ext (by have := congrArg colE h; rw [hxL_col, hxL_col] at this; omega)
      have hxL_adj : ∀ s : Fin t₀, S_even.Adj (xL s.castSucc) (xL s.succ) := by
        intro s
        dsimp only [xL]; simp only [Fin.val_castSucc, s.2, ↓reduceDIte, Fin.val_succ]
        split_ifs with hs1
        · have heq := hother (s.1 + 1) (by omega) (by omega) (by omega)
          have h2 : spR (p₀ + s.1) (by omega) = spL (p₀ + (s.1 + 1)) (by omega) :=
            (hspR_congr (by omega) (by omega) (by omega)).trans heq
          rw [← h2]; exact hsp_adj (p₀ + s.1) (by omega)
        · have h1 : spR (p₀ + s.1) (by omega) = spR (p₀ + t₀ - 1) (by omega) :=
            hspR_congr (by omega) (by omega) (by omega)
          rw [← h1]; exact hsp_adj (p₀ + s.1) (by omega)
      refine leaf_chain_len_le_depth hSev ht0 hdepth_le_d xL hxL_inj hxL_adj
        (fun s hs0 => ⟨fun h => by have := congrArg colE h; rw [hxL_col, hcol_a0] at this; omega,
          fun h => by have := congrArg colE h; rw [hxL_col, hcol_aL] at this; omega⟩)
        (fun s hs0 hs1 => hdeg2_of_two_nbrs (p₀ + s.1) (by omega) (by omega)
          (hnj_seg s.1 hs0 (by omega)) (xL s) (xL ⟨s.1 - 1, by omega⟩) (xL ⟨s.1 + 1, by omega⟩)
          (hxL_col s)
          (fun h => by have := congrArg Fin.val (hxL_inj h); dsimp only at this; omega)
          (by have h := (hxL_adj ⟨s.1 - 1, by omega⟩).symm
              have h1 : (⟨s.1 - 1, by omega⟩ : Fin t₀).succ = s :=
                Fin.ext (by simp only [Fin.val_succ]; omega)
              rwa [h1] at h)
          (hxL_adj ⟨s.1, hs1⟩))
        (by
          have hlast : xL ⟨t₀, by omega⟩ = spR (p₀ + t₀ - 1) (by omega) := by
            dsimp only [xL]; exact dite_eq_right_of_eq_false (eq_false (lt_irrefl t₀))
          rw [hlast]; exact hdeg1_pair.1)
    have hrt_le_d : ℓ - t₀ ≤ d := by
      set m := ℓ - t₀
      let xR : Fin (m + 1) → EvenV := fun s =>
        if hs : s.1 = 0 then spR (p₁ - 1) (by omega) else spL (p₁ - s.1) (by omega)
      have hxR_col : ∀ s : Fin (m + 1), colE (xR s) = p₁ - s.1 := by
        intro s
        dsimp only [xR]; split_ifs with hs
        · rw [hs, hsp_colR (p₁ - 1) (by omega)]; omega
        · exact hsp_colL (p₁ - s.1) (by omega)
      have hxR_inj : Function.Injective xR := fun s₁ s₂ h =>
        Fin.ext (by have := congrArg colE h; rw [hxR_col, hxR_col] at this; omega)
      have hxR_adj : ∀ s : Fin m, S_even.Adj (xR s.castSucc) (xR s.succ) := by
        intro s
        dsimp only [xR]
        simp only [Fin.val_castSucc, Fin.val_succ, show s.1 + 1 ≠ 0 by omega, ↓reduceDIte]
        split_ifs with hs0
        · have h1 : spL (p₁ - (s.1 + 1)) (by omega) = spL (p₁ - 1) (by omega) :=
            hspL_congr (by omega) (by omega) (by omega)
          rw [h1]; exact (hsp_adj (p₁ - 1) (by omega)).symm
        · have heq := hother (ℓ - s.1) (by omega) (by omega) (by omega)
          have h1 : spR (p₁ - (s.1 + 1)) (by omega) = spL (p₁ - s.1) (by omega) :=
            (hspR_congr (by omega) (by omega) (by omega)).trans
              (heq.trans (hspL_congr (by omega) (by omega) (by omega)))
          rw [← h1]; exact (hsp_adj (p₁ - (s.1 + 1)) (by omega)).symm
      refine leaf_chain_len_le_depth hSev (by omega : 1 ≤ m) hdepth_le_d xR hxR_inj hxR_adj
        (fun s hs0 => ⟨fun h => by have := congrArg colE h; rw [hxR_col, hcol_a0] at this; omega,
          fun h => by have := congrArg colE h; rw [hxR_col, hcol_aL] at this; omega⟩)
        (fun s hs0 hs1 => by
          have hidx : p₁ - s.1 = p₀ + (ℓ - s.1) := by omega
          exact hdeg2_of_two_nbrs (p₁ - s.1) (by omega) (by omega)
            (by rw [hidx]; exact hnj_seg (ℓ - s.1) (by omega) (by omega))
            (xR s) (xR ⟨s.1 - 1, by omega⟩) (xR ⟨s.1 + 1, by omega⟩) (hxR_col s)
            (fun h => by have := congrArg Fin.val (hxR_inj h); dsimp only at this; omega)
            (by have h := (hxR_adj ⟨s.1 - 1, by omega⟩).symm
                have h1 : (⟨s.1 - 1, by omega⟩ : Fin m).succ = s :=
                  Fin.ext (by simp only [Fin.val_succ]; omega)
                rwa [h1] at h)
            (hxR_adj ⟨s.1, hs1⟩))
        (by
          have hm_ne : m ≠ 0 := by omega
          have hlast : xR ⟨m, by omega⟩ = spL (p₀ + t₀) (by omega) := by
            dsimp only [xR]; simp only [hm_ne, ↓reduceDIte]
            exact hspL_congr (by omega) (by omega) (by omega)
          rw [hlast]; exact hdeg1_pair.2)
    omega
  let segV : Fin (ℓ + 1) → EvenV := fun s =>
    if hs : s.1 < ℓ then spL (p₀ + s.1) (by omega) else spR (p₁ - 1) (by omega)
  have hseg_col : ∀ s : Fin (ℓ + 1), colE (segV s) = p₀ + s.1 := by
    intro s
    dsimp only [segV]; split_ifs with hs
    · exact hsp_colL (p₀ + s.1) (by omega)
    · rw [hsp_colR (p₁ - 1) (by omega)]; omega
  have hseg_inj : Function.Injective segV := fun s₁ s₂ h =>
    Fin.ext (by have := congrArg colE h; rw [hseg_col, hseg_col] at this; omega)
  have hseg_adj : ∀ s : Fin ℓ, S_even.Adj (segV s.castSucc) (segV s.succ) := by
    intro s
    dsimp only [segV]; simp only [Fin.val_castSucc, s.2, ↓reduceDIte, Fin.val_succ]
    split_ifs with hs1
    · have heq := hunsplit (s.1 + 1) (by omega) hs1
      have h1 : spR (p₀ + s.1) (by omega) = spL (p₀ + (s.1 + 1)) (by omega) :=
        (hspR_congr (by omega) (by omega) (by omega)).trans heq
      rw [← h1]; exact hsp_adj (p₀ + s.1) (by omega)
    · have h1 : spR (p₀ + s.1) (by omega) = spR (p₁ - 1) (by omega) :=
        hspR_congr (by omega) (by omega) (by omega)
      rw [← h1]; exact hsp_adj (p₀ + s.1) (by omega)
  have hseg_int_deg2 : ∀ s : Fin (ℓ + 1), 0 < s.1 → s.1 < ℓ →
      @SimpleGraph.degree EvenV S_even (segV s) (Subtype.fintype _) = 2 :=
    fun s hs0 hs1 => hdeg2_of_two_nbrs (p₀ + s.1) (by omega) (by omega) (hnj_seg s.1 hs0 hs1)
      (segV s) (segV ⟨s.1 - 1, by omega⟩) (segV ⟨s.1 + 1, by omega⟩) (hseg_col s)
      (fun h => by have := congrArg Fin.val (hseg_inj h); dsimp only at this; omega)
      (by have h := (hseg_adj ⟨s.1 - 1, by omega⟩).symm
          have h1 : (⟨s.1 - 1, by omega⟩ : Fin ℓ).succ = s :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rwa [h1] at h)
      (hseg_adj ⟨s.1, hs1⟩)
  have hseg_all_on_P : ∀ s : Fin (ℓ + 1), segV s ∈ P_even.support := by
    have hex_on_P : ∃ s : Fin (ℓ + 1), 0 < s.1 ∧ s.1 < ℓ ∧ segV s ∈ P_even.support := by
      by_contra hnone
      push Not at hnone
      have hs1_notP : segV ⟨1, by omega⟩ ∉ P_even.support :=
        hnone ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      obtain ⟨u, huP, hu_min⟩ := Finset.exists_min_image P_even.support.toFinset
        (fun v => S_even.dist v (segV ⟨1, by omega⟩))
        ⟨a0, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support P_even)⟩
      rw [List.mem_toFinset] at huP
      have hu_ne : u ≠ segV ⟨1, by omega⟩ := fun h => hs1_notP (h ▸ huP)
      set q := hSev.uniquePath u (segV ⟨1, by omega⟩)
      have hq_pos : 0 < q.length := by
        rw [hSev.uniquePath_length_eq_dist]; exact hSev.1.pos_dist_of_ne hu_ne
      set y := q.getVert 1
      have huy : S_even.Adj u y := by
        have h := q.adj_getVert_succ hq_pos
        rwa [SimpleGraph.Walk.getVert_zero] at h
      have hs1_sec : segV ⟨1, by omega⟩ ∈ hSev.sector u y := by
        rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def]
        exact q.getVert_mem_support 1
      have hy_notP : y ∉ P_even.support := by
        intro hyP
        have h1 := hSev.isAncestor_iff_dist_add_dist_eq.mp hs1_sec
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr huy] at h1
        have h2 := hu_min y (List.mem_toFinset.mpr hyP)
        omega
      have hdist_0L : S_even.dist (segV 0) (segV ⟨ℓ, by omega⟩) = ℓ := by
        have hup := hSev.uniquePath_eq_of_isPath (walkOfPath_isPath segV hseg_inj hseg_adj)
        rw [← hSev.uniquePath_length_eq_dist, ← hup, walkOfPath_length]
      have hu_not_int : ∀ s : Fin (ℓ + 1), 0 < s.1 → s.1 < ℓ → u ≠ segV s :=
        fun s hs0 hs1 heq => hnone s hs0 hs1 (heq ▸ huP)
      have hint_sec : ∀ s (hs1 : 1 ≤ s) (hsL : s < ℓ),
          segV ⟨s, by omega⟩ ∈ hSev.sector u y := by
        intro s hs1 hsL
        induction s with
        | zero => omega
        | succ s ih =>
          by_cases hs0 : s = 0
          · subst hs0; exact hs1_sec
          · exact mem_sector_of_adj_ne hSev huy (ih (by omega) (by omega))
              (hseg_adj ⟨s, by omega⟩)
              (Ne.symm (hu_not_int ⟨s +
                1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)))
      by_cases hu0 : u = segV 0
      · have hL_sec : segV ⟨ℓ, by omega⟩ ∈ hSev.sector u y :=
          mem_sector_of_adj_ne hSev huy (hint_sec (ℓ - 1) (by omega) (by omega))
            (by
              have h := hseg_adj ⟨ℓ - 1, by omega⟩
              have h1 : (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ = ⟨ℓ, by omega⟩ :=
                Fin.ext (by simp only [Fin.val_succ]; omega)
              rwa [h1] at h)
            (fun h => by
              have := congrArg Fin.val (hseg_inj (hu0.symm.trans h.symm))
              simp only [Fin.val_zero] at this; omega)
        have hle := hdepth_le_d u y huP huy hy_notP _ hL_sec
        rw [hu0, hdist_0L] at hle; omega
      · by_cases huL : u = segV ⟨ℓ, by omega⟩
        · have h0_sec : segV 0 ∈ hSev.sector u y :=
            mem_sector_of_adj_ne hSev huy hs1_sec
              (by
                have h := (hseg_adj ⟨0, by omega⟩).symm
                have h0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = 0 := Fin.ext rfl
                have h1 : (⟨0, by omega⟩ : Fin ℓ).succ = ⟨1, by omega⟩ := Fin.ext rfl
                rwa [h0, h1] at h)
              (Ne.symm hu0)
          have hle := hdepth_le_d u y huP huy hy_notP _ h0_sec
          rw [huL, SimpleGraph.dist_comm, hdist_0L] at hle; omega
        · have h0_sec : segV 0 ∈ hSev.sector u y :=
            mem_sector_of_adj_ne hSev huy hs1_sec
              (by
                have h := (hseg_adj ⟨0, by omega⟩).symm
                have h0 : (⟨0, by omega⟩ : Fin ℓ).castSucc = 0 := Fin.ext rfl
                have h1 : (⟨0, by omega⟩ : Fin ℓ).succ = ⟨1, by omega⟩ := Fin.ext rfl
                rwa [h0, h1] at h)
              (Ne.symm hu0)
          have hL_sec : segV ⟨ℓ, by omega⟩ ∈ hSev.sector u y :=
            mem_sector_of_adj_ne hSev huy (hint_sec (ℓ - 1) (by omega) (by omega))
              (by
                have h := hseg_adj ⟨ℓ - 1, by omega⟩
                have h1 : (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ = ⟨ℓ, by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_succ]; omega)
                rwa [h1] at h)
              (Ne.symm huL)
          have hd0 := hdepth_le_d u y huP huy hy_notP _ h0_sec
          have hdL := hdepth_le_d u y huP huy hy_notP _ hL_sec
          have htri := dist_triangle_tree hSev (segV 0) u (segV ⟨ℓ, by omega⟩)
          rw [SimpleGraph.dist_comm (u := segV 0) (v := u), hdist_0L] at htri
          omega
    rcases hex_on_P with ⟨s₀, hs₀0, hs₀L, hs₀P⟩
    have hprop_right : ∀ m (hm : s₀.1 + m ≤ ℓ), segV ⟨s₀.1 + m, by omega⟩ ∈ P_even.support := by
      intro m
      induction m with
      | zero => intro _; simpa using hs₀P
      | succ m ih =>
        intro hm
        have hcur := ih (by omega)
        have hne0 : segV ⟨s₀.1 + m, by omega⟩ ≠ a0 := fun h => by
          have := congrArg colE h; rw [hcol_a0, hseg_col] at this; dsimp only at this; omega
        have hneL : segV ⟨s₀.1 + m, by omega⟩ ≠ aL := fun h => by
          have := congrArg colE h; rw [hcol_aL, hseg_col] at this; dsimp only at this; omega
        exact adj_mem_uniquePath_of_deg_eq_two hSev hcur hne0 hneL
          (hseg_int_deg2 ⟨s₀.1 + m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
          (hseg_adj ⟨s₀.1 + m, by omega⟩)
    have hprop_left : ∀ m, m ≤ s₀.1 → segV ⟨s₀.1 - m, by omega⟩ ∈ P_even.support := by
      intro m
      induction m with
      | zero => intro _; simpa using hs₀P
      | succ m ih =>
        intro hm
        have hcur := ih (by omega)
        have hne0 : segV ⟨s₀.1 - m, by omega⟩ ≠ a0 := fun h => by
          have := congrArg colE h; rw [hcol_a0, hseg_col] at this; dsimp only at this; omega
        have hneL : segV ⟨s₀.1 - m, by omega⟩ ≠ aL := fun h => by
          have := congrArg colE h; rw [hcol_aL, hseg_col] at this; dsimp only at this; omega
        have hadj_prev : S_even.Adj (segV ⟨s₀.1 - m, by omega⟩)
            (segV ⟨s₀.1 - (m + 1), by omega⟩) := by
          have h := (hseg_adj ⟨s₀.1 - (m + 1), by omega⟩).symm
          have h1 : (⟨s₀.1 - (m + 1), by omega⟩ : Fin ℓ).succ = ⟨s₀.1 - m, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rwa [h1] at h
        exact adj_mem_uniquePath_of_deg_eq_two hSev hcur hne0 hneL
          (hseg_int_deg2 ⟨s₀.1 - m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
          hadj_prev
    intro s
    by_cases hle : s₀.1 ≤ s.1
    · have h := hprop_right (s.1 - s₀.1) (by omega)
      have heq : (⟨s₀.1 + (s.1 - s₀.1), by omega⟩ : Fin (ℓ + 1)) = s :=
        Fin.ext (by dsimp only; omega)
      rwa [heq] at h
    · have h := hprop_left (s₀.1 - s.1) (by omega)
      have heq : (⟨s₀.1 - (s₀.1 - s.1), by omega⟩ : Fin (ℓ + 1)) = s :=
        Fin.ext (by dsimp only; omega)
      rwa [heq] at h
  refine ⟨hunsplit, fun t ht => ⟨?_, ?_⟩⟩
  · have := hseg_all_on_P ⟨t, by omega⟩
    dsimp only [segV] at this
    split_ifs at this
    · exact this
    · omega
  · by_cases ht1 : t + 1 < ℓ
    · have := hseg_all_on_P ⟨t + 1, by omega⟩
      dsimp only [segV] at this; simp only [ht1, ↓reduceDIte] at this
      have heq := hunsplit (t + 1) (by omega) ht1
      have h1 : spR (p₀ + t) (by omega) = spL (p₀ + (t + 1)) (by omega) :=
        (hspR_congr (by omega) (by omega) (by omega)).trans heq
      rwa [h1]
    · have := hseg_all_on_P ⟨ℓ, by omega⟩
      dsimp only [segV] at this; simp only [lt_irrefl, ↓reduceDIte] at this
      have h1 : spR (p₀ + t) (by omega) = spR (p₁ - 1) (by omega) :=
        hspR_congr (by omega) (by omega) (by omega)
      rwa [h1]

/-- Phase 3a structural theorem: in any rainbow `T`-copy `S` inside `quotientHost`, the even
subtree `S_even` satisfies the exact edge-uniqueness and degree-sum identities against `caseHQ`,
and the unique path `P_even = hSev.uniquePath a0 aL` is the exact unsplit spine
`spineV 0, ..., spineV L` with `colE (spineV s) = s`. -/
theorem caseH_rainbow_spine_path {T : Graph} (hT : T.induced.IsTree)
    {k d : ℕ} {path juncs : List ℕ} {rays : List (List ℕ)}
    (hw : CaseHWitness T k d path juncs rays)
    (hspec : QuotientCoreSpec T (caseHQ k d juncs) (caseHCoreMap k d path juncs rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = caseHQ k d juncs)
    {S : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, caseHCoreMap k d path juncs rays), x)).2.IsRainbow S) :
    let EvenV := {u : S.verts // u.1.1 % 2 = 0}
    let S_even : SimpleGraph EvenV := S.coe.induce {u : S.verts | u.1.1 % 2 = 0}
    let colE : EvenV → ℕ := fun u => lookupCol x.host x.colList (u.1.1.1 / 2)
    let Q := caseHQ k d juncs
    let L := caseHCoreLen k juncs
    have : Fintype EvenV := by classical infer_instance
    have : S_even.LocallyFinite := by classical infer_instance
    have : Q.induced.LocallyFinite := by classical infer_instance
    ∃ (hSev : S_even.IsTree) (a0 aL : EvenV) (spineV : Fin (L + 1) → EvenV),
      (∀ u : EvenV, colE u ∈ Q.vertices) ∧
      (∀ {q₁ q₂ : ℕ}, q₁ ∈ Q.vertices → q₂ ∈ Q.vertices → Q.toSimpleGraph.Adj q₁ q₂ →
        ∃! p : EvenV × EvenV, S_even.Adj p.1 p.2 ∧ colE p.1 = q₁ ∧ colE p.2 = q₂) ∧
      (∀ q (hq : q ∈ Q.vertices),
        (∑ u ∈ (Finset.univ.filter fun u : EvenV => colE u = q), S_even.degree u) =
          Q.induced.degree ⟨q, hq⟩) ∧
      (∀ u : EvenV, 1 ≤ S_even.degree u) ∧
      (∀ s : Fin (L + 1), colE (spineV s) = s.1) ∧
      (∀ s : Fin L, S_even.Adj (spineV s.castSucc) (spineV s.succ)) ∧
      (∀ u : EvenV, u ∈ (hSev.uniquePath a0 aL).support ↔ ∃ s : Fin (L + 1), u = spineV s) ∧
      (∀ (u w : EvenV), u ∈ (hSev.uniquePath a0 aL).support →
        S_even.Adj u w → w ∉ (hSev.uniquePath a0 aL).support →
        ∀ z ∈ hSev.sector u w, S_even.dist u z ≤ d) := by
  classical
  let N := 2 * k * (2 * k)
  let L := caseHCoreLen k juncs
  let i0 := juncs.getD 0 0
  let iN := juncs.getD (N - 1) 0
  let coreMap := caseHCoreMap k d path juncs rays
  let C := coreVerts coreMap
  let Q := caseHQ k d juncs
  have hk := hw.hk
  have hd := hw.hd
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hi_le : ∀ r, r < N → i0 ≤ juncs.getD r 0 := fun r hr => by
    by_cases hr0 : r = 0
    · subst hr0; exact le_rfl
    · have := caseHJPos_strictMono hw.hjunc (by omega : 0 < r) hr
      simp only [caseHJPos_def] at this; dsimp only [i0]; omega
  have h0_lt_N : i0 + 2 * d < iN := by
    have := caseHJPos_strictMono hw.hjunc (by omega : 0 < N - 1) (by omega)
    have h0 := hi_le (N - 1) (by omega)
    simp only [caseHJPos_def] at this; dsimp only [i0, iN] at *; omega
  have hL_eq : L = iN - i0 := rfl
  have hL_pos : 0 < L := by omega
  have hjPos_0 : caseHJPos juncs 0 = 0 := by simp only [caseHJPos_def]; omega
  have hjPos_last : caseHJPos juncs (N - 1) = L := rfl
  let EvenV := {u : S.verts // u.1.1 % 2 = 0}
  let S_even : SimpleGraph EvenV := S.coe.induce {u : S.verts | u.1.1 % 2 = 0}
  obtain ⟨hSev, a0, aL, hcol_a0', hcol_aL', hdepth_le_d⟩ :=
    caseH_rainbow_even_tree_and_depth hT hw hspec hx hpat hIso hRain
  let colE : EvenV → ℕ := fun u => lookupCol x.host x.colList (u.1.1.1 / 2)
  have hcol_a0 : colE a0 = 0 := hcol_a0'
  have hcol_aL : colE aL = L := hcol_aL'
  set P_even := hSev.uniquePath a0 aL
  have ha0_ne_aL : a0 ≠ aL := fun h => by
    have : colE a0 = colE aL := congrArg colE h
    rw [hcol_a0, hcol_aL] at this; omega
  have hdeg_pos : ∀ u : EvenV, 1 ≤ S_even.degree u := degree_pos_of_ne hSev ha0_ne_aL
  have hEven_div_mem : ∀ u : EvenV, u.1.1.1 / 2 ∈ x.host.vertices := fun u => by
    rcases (quotientHost_mem_vertices_iff u.1.1.1).mp u.1.1.2 with ⟨g, hg, hge⟩ | ⟨_, _, _, hte⟩
    · have : u.1.1.1 / 2 = g := by omega
      rwa [this]
    · have := u.2; omega
  have hcolE_mem_Q : ∀ u : EvenV, colE u ∈ Q.vertices := fun u => by
    have hmem := hx.1 (u.1.1.1 / 2) (hEven_div_mem u)
    rwa [hpat] at hmem
  have hEven_eq_of_div : ∀ u₁ u₂ : EvenV, u₁.1.1.1 / 2 = u₂.1.1.1 / 2 → u₁ = u₂ := fun u₁ u₂ h =>
    Subtype.ext (Subtype.ext (Subtype.ext (by have := u₁.2; have := u₂.2; omega)))
  have hSev_adj_core : ∀ {u w : EvenV}, S_even.Adj u w →
      Q.toSimpleGraph.Adj (colE u) (colE w) ∧
      ∃ a b, a ∈ C ∧ b ∈ C ∧ T.toSimpleGraph.Adj a b ∧
        coreVal coreMap a = colE u ∧ coreVal coreMap b = colE w ∧
        x.host.toSimpleGraph.Adj (u.1.1.1 / 2) (w.1.1.1 / 2) := by
    intro u w huw
    have hSadj : S.Adj u.1.1 w.1.1 := huw
    obtain ⟨col, _, hcol_h⟩ := quotientRainbow_edge_has_color hSadj
    rw [quotientHost_hasEdgeColor_iff] at hcol_h
    rcases hcol_h with ⟨e', he', _, hcase⟩
    rcases hcase with ⟨h1c, h2c, g₁, g₂, _, _, hadjG, hordc, hu_eq, hw_eq⟩ |
        ⟨_, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · have hg1 : u.1.1.1 / 2 = g₁ := by have := u.2; omega
      have hg2 : w.1.1.1 / 2 = g₂ := by have := w.2; omega
      have hadjT : T.toSimpleGraph.Adj e'.1 e'.2 := ((mem_canonicalEdges_iff T e').mp he').2.2.2
      have hGadj : x.host.toSimpleGraph.Adj (u.1.1.1 / 2) (w.1.1.1 / 2) := by
        rw [hg1, hg2]; exact hadjG
      rcases ordPair_eq_iff.mp hordc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · have hcu : coreVal coreMap e'.1 = colE u := by
          dsimp only [colE]; rw [hg1]; exact hc1.symm
        have hcw : coreVal coreMap e'.2 = colE w := by
          dsimp only [colE]; rw [hg2]; exact hc2.symm
        exact ⟨hcu ▸ hcw ▸ hspec.edge_maps e'.1 e'.2 h1c h2c hadjT,
          e'.1, e'.2, h1c, h2c, hadjT, hcu, hcw, hGadj⟩
      · have hcu : coreVal coreMap e'.2 = colE u := by
          dsimp only [colE]; rw [hg1]; exact hc1.symm
        have hcw : coreVal coreMap e'.1 = colE w := by
          dsimp only [colE]; rw [hg2]; exact hc2.symm
        exact ⟨hcu ▸ hcw ▸ hspec.edge_maps e'.2 e'.1 h2c h1c hadjT.symm,
          e'.2, e'.1, h2c, h1c, hadjT.symm, hcu, hcw, hGadj⟩
    · have := u.2; have := w.2; omega
    · have := u.2; have := w.2; omega
    · have := u.2; have := w.2; omega
    · have := u.2; have := w.2; omega
    · have := u.2; have := w.2; omega
    · have := u.2; have := w.2; omega
  have hunique_Sev_edge : ∀ {q₁ q₂ : ℕ}, q₁ ∈ Q.vertices → q₂ ∈ Q.vertices →
      Q.toSimpleGraph.Adj q₁ q₂ →
      ∃! p : EvenV × EvenV, S_even.Adj p.1 p.2 ∧ colE p.1 = q₁ ∧ colE p.2 = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hqadj
    obtain ⟨a, b, haC, hbC, hab, hca, hcb⟩ := hspec.edge_surj q₁ q₂ hq₁ hq₂ hqadj
    have hsp := rainbow_coreEndpt_spec hspec hIso hRain haC hbC hab
    rcases hsp.2.2 with ⟨hp1, hp2, hSadj⟩
    let g₁ := rainbow_coreEndpt hspec hIso hRain haC hbC hab
    let g₂ := rainbow_coreEndpt hspec hIso hRain hbC haC hab.symm
    let u₀ : EvenV := ⟨⟨⟨2 * g₁.1, hp1⟩, S.edge_vert hSadj⟩, Nat.mul_mod_right 2 g₁.1⟩
    let w₀ : EvenV := ⟨⟨⟨2 * g₂.1, hp2⟩, S.edge_vert hSadj.symm⟩, Nat.mul_mod_right 2 g₂.1⟩
    have hcu₀ : colE u₀ = q₁ := by
      dsimp only [colE, u₀]; rw [Nat.mul_div_right _ (by omega), hsp.1, hca]
    have hcw₀ : colE w₀ = q₂ := by
      dsimp only [colE, w₀]
      rw [Nat.mul_div_right _ (by omega),
        (rainbow_coreEndpt_spec hspec hIso hRain hbC haC hab.symm).1, hcb]
    refine ⟨(u₀, w₀), ⟨hSadj, hcu₀, hcw₀⟩, ?_⟩
    rintro ⟨u, w⟩ ⟨huw, hcu, hcw⟩
    obtain ⟨_, a', b', ha'C, hb'C, hab', hca', hcb', hGadj⟩ := hSev_adj_core huw
    have hord_c : ordPair (coreVal coreMap a') (coreVal coreMap b') =
        ordPair (coreVal coreMap a) (coreVal coreMap b) := by
      rw [hca', hcb', hcu, hcw, hca, hcb]
    have hord_ab := hspec.edge_inj a' b' a b ha'C hb'C haC hbC hab' hab hord_c
    have hqne : q₁ ≠ q₂ := Q.toSimpleGraph.ne_of_adj hqadj
    have hab_eq : a' = a ∧ b' = b := by
      rcases ordPair_eq_iff.mp hord_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exfalso; exact hqne (by rw [← hcu, ← hca', h1, hcb])
    have hu_2 : 2 * (u.1.1.1 / 2) = u.1.1.1 := by have := u.2; omega
    have hw_2 : 2 * (w.1.1.1 / 2) = w.1.1.1 := by have := w.2; omega
    have hS' : S.Adj ⟨2 * (u.1.1.1 / 2), hu_2.symm ▸ u.1.1.2⟩
        ⟨2 * (w.1.1.1 / 2), hw_2.symm ▸ w.1.1.2⟩ := by
      have h1 : (⟨2 * (u.1.1.1 / 2), hu_2.symm ▸ u.1.1.2⟩ :
          {v // v ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) = u.1.1 :=
        Subtype.ext hu_2
      have h2 : (⟨2 * (w.1.1.1 / 2), hw_2.symm ▸ w.1.1.2⟩ :
          {v // v ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) = w.1.1 :=
        Subtype.ext hw_2
      rw [h1, h2]; exact huw
    have hreq := rainbow_coreEndpt_eq_of_adj hspec hIso hRain haC hbC hab
      (g₁ := ⟨u.1.1.1 / 2, hEven_div_mem u⟩) (g₂ := ⟨w.1.1.1 / 2, hEven_div_mem w⟩)
      (by dsimp only; exact hcu.trans hca.symm) (by dsimp only; exact hcw.trans hcb.symm)
      hGadj hS'
    have hu_eq : u = u₀ := hEven_eq_of_div u u₀ (by
      have := congrArg Subtype.val hreq.1
      dsimp only [u₀]; rw [Nat.mul_div_right _ (by omega)]; exact this)
    have hw_eq : w = w₀ := hEven_eq_of_div w w₀ (by
      have := congrArg Subtype.val hreq.2
      dsimp only [w₀]; rw [Nat.mul_div_right _ (by omega)]; exact this)
    exact Prod.ext hu_eq hw_eq
  let F : ℕ → Finset EvenV := fun q => Finset.univ.filter fun u : EvenV => colE u = q
  have hdeg_sum : ∀ q (hq : q ∈ Q.vertices),
      ∑ u ∈ F q, S_even.degree u = Q.induced.degree ⟨q, hq⟩ := by
    intro q hq
    let S_lhs : Finset (EvenV × EvenV) :=
      (F q).biUnion fun u => (S_even.neighborFinset u).map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩
    have hcard_lhs : S_lhs.card = ∑ u ∈ F q, S_even.degree u := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨w₁, _, rfl⟩; rcases hp2 with ⟨w₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [← hcard_lhs, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun p _ => (⟨colE p.2, hcolE_mem_Q p.2⟩ : {v // v ∈ Q.vertices})) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_biUnion] at hp; rcases hp with ⟨u, huF, hp'⟩
      rw [Finset.mem_map] at hp'; rcases hp' with ⟨w, hwN, rfl⟩
      rw [Finset.mem_filter] at huF; rw [SimpleGraph.mem_neighborFinset] at hwN ⊢
      change Q.toSimpleGraph.Adj q (colE w); rw [← huF.2]; exact (hSev_adj_core hwN).1
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_biUnion] at hp₁ hp₂
      rcases hp₁ with ⟨u₁, hu₁F, hp₁'⟩; rcases hp₂ with ⟨u₂, hu₂F, hp₂'⟩
      rw [Finset.mem_map] at hp₁' hp₂'
      rcases hp₁' with ⟨w₁, hw₁N, rfl⟩; rcases hp₂' with ⟨w₂, hw₂N, rfl⟩
      rw [Finset.mem_filter] at hu₁F hu₂F; rw [SimpleGraph.mem_neighborFinset] at hw₁N hw₂N
      have hcol2 : colE w₁ = colE w₂ := congrArg Subtype.val heq
      have hqadj : Q.toSimpleGraph.Adj q (colE w₁) := by
        rw [← hu₁F.2]; exact (hSev_adj_core hw₁N).1
      obtain ⟨_, _, hp₀_uniq⟩ := hunique_Sev_edge hq (hcolE_mem_Q w₁) hqadj
      exact (hp₀_uniq (u₁, w₁) ⟨hw₁N, hu₁F.2, rfl⟩).trans
        (hp₀_uniq (u₂, w₂) ⟨hw₂N, hu₂F.2, hcol2.symm⟩).symm
    · intro q' hq'
      rw [SimpleGraph.mem_neighborFinset] at hq'
      obtain ⟨⟨u, w⟩, ⟨huw, hcu, hcw⟩, _⟩ := hunique_Sev_edge hq q'.2 hq'
      refine ⟨(u, w), ?_, Subtype.ext hcw⟩
      rw [Finset.mem_biUnion]
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩, ?_⟩
      rw [Finset.mem_map]
      exact ⟨w, (SimpleGraph.mem_neighborFinset S_even u w).mpr huw, rfl⟩
  obtain ⟨hQ_deg_nonJunc, hQ_deg_0, hQ_deg_L, hQ_deg_junc, _⟩ := caseHQ_degree_bounds hw.hjunc
  have hF_le2_of_deg2 : ∀ {q : ℕ} (hq : q ∈ Q.vertices), Q.induced.degree ⟨q, hq⟩ ≤ 2 →
      ∀ u₁ u₂, u₁ ∈ F q → u₂ ∈ F q → u₁ ≠ u₂ → S_even.degree u₁ = 1 ∧ S_even.degree u₂ = 1 := by
    intro q hq hdeg2 u₁ u₂ hu₁ hu₂ hne
    have hsum := hdeg_sum q hq
    have hsub : ({u₁, u₂} : Finset EvenV) ⊆ F q := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun u => S_even.degree u) hsub
    rw [Finset.sum_pair hne] at hle
    have hd1 := hdeg_pos u₁; have hd2 := hdeg_pos u₂
    exact ⟨by omega, by omega⟩
  have hspineEdge : ∀ p (hp : p < L),
      ∃ u w : EvenV, S_even.Adj u w ∧ colE u = p ∧ colE w = p + 1 := fun p hp => by
    obtain ⟨⟨u, w⟩, hsp, _⟩ := hunique_Sev_edge
      ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega)))
      ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega))) (caseHQ_adj_spine hk hp)
    exact ⟨u, w, hsp⟩
  let spL (p : ℕ) (hp : p < L) : EvenV := (hspineEdge p hp).choose
  let spR (p : ℕ) (hp : p < L) : EvenV := (hspineEdge p hp).choose_spec.choose
  have hsp_adj : ∀ p (hp : p < L), S_even.Adj (spL p hp) (spR p hp) :=
    fun p hp => (hspineEdge p hp).choose_spec.choose_spec.1
  have hsp_colL : ∀ p (hp : p < L), colE (spL p hp) = p :=
    fun p hp => (hspineEdge p hp).choose_spec.choose_spec.2.1
  have hsp_colR : ∀ p (hp : p < L), colE (spR p hp) = p + 1 :=
    fun p hp => (hspineEdge p hp).choose_spec.choose_spec.2.2
  have hspL_congr : ∀ {x y} (hx : x < L) (hy : y < L), x = y → spL x hx = spL y hy := by
    rintro x _ hx hy rfl; rfl
  have hspR_congr : ∀ {x y} (hx : x < L) (hy : y < L), x = y → spR x hx = spR y hy := by
    rintro x _ hx hy rfl; rfl
  have hnonJunc_nbrs : ∀ q (hq0 : 0 < q) (hqL : q < L),
      (∀ r < N, q ≠ caseHJPos juncs r) →
      ∀ u w : EvenV, colE u = q → S_even.Adj u w →
        (u = spR (q - 1) (by omega) ∧ w = spL (q - 1) (by omega)) ∨
        (u = spL q hqL ∧ w = spR q hqL) := by
    intro q hq0 hqL hnj u w hcu huw
    have hqadj : Q.toSimpleGraph.Adj q (colE w) := hcu ▸ (hSev_adj_core huw).1
    have hcolw : colE w = q - 1 ∨ colE w = q + 1 := by
      have hcab := caseHQ_adj_cases hqadj
      rw [show caseHCoreLen k juncs = L from rfl] at hcab
      rcases hcab with ⟨p, _, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩ | ⟨r, hr, hre⟩
      · right; omega
      · left; omega
      · exfalso
        rcases hre with ⟨_, ⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨hd2, ⟨heq, _⟩ | ⟨_, heq⟩⟩ |
            ⟨hd2, t, ht1, ht2, ⟨heq, _⟩ | ⟨_, heq⟩⟩ | ⟨hd2, ⟨heq, _⟩ | ⟨_, heq⟩⟩
        · exact hnj r hr heq
        · have := caseHMidVert_ge k L d r; omega
        · exact hnj r hr heq
        · have := (caseHRayVert_bounds (L := L) hr le_rfl (by omega : 1 < d)).1; omega
        · have := (caseHRayVert_bounds (L := L) hr ht1 (by omega : t < d)).1; omega
        · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ t + 1) ht2).1; omega
        · have := (caseHRayVert_bounds (L := L) hr (by omega : 1 ≤ d - 1) (by omega : d - 1 < d)).1
          omega
        · have := caseHMidVert_ge k L d r; omega
    rcases hcolw with hleft | hright
    · left
      have hadj_q : Q.toSimpleGraph.Adj q (q - 1) := by
        simpa [show q - 1 + 1 = q by omega] using
          (caseHQ_adj_spine (juncs := juncs) (d := d) hk (by omega : q - 1 < L)).symm
      obtain ⟨_, _, huniq⟩ := hunique_Sev_edge
        ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega : q ≤ L)))
        ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega : q - 1 ≤ L))) hadj_q
      exact Prod.mk.inj ((huniq (u, w) ⟨huw, hcu, hleft⟩).trans
        (huniq (spR (q - 1) (by omega), spL (q - 1) (by omega))
          ⟨(hsp_adj (q - 1) (by omega)).symm, by rw [hsp_colR (q - 1) (by omega)]; omega,
            hsp_colL (q - 1) (by omega)⟩).symm)
    · right
      obtain ⟨_, _, huniq⟩ := hunique_Sev_edge
        ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega : q ≤ L)))
        ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega : q + 1 ≤ L)))
        (caseHQ_adj_spine hk hqL)
      exact Prod.mk.inj ((huniq (u, w) ⟨huw, hcu, hright⟩).trans
        (huniq (spL q hqL, spR q hqL) ⟨hsp_adj q hqL, hsp_colL q hqL, hsp_colR q hqL⟩).symm)
  -- Helper: any vertex `u` with colour `q` (non-junction spine) that has two distinct `S_even`-nbrs
  -- has `S_even.degree u = 2`.
  have hdeg2_of_two_nbrs : ∀ (q : ℕ) (hq0 : 0 < q) (hqL : q < L),
      (∀ r < N, q ≠ caseHJPos juncs r) → ∀ (u v₁ v₂ : EvenV), colE u = q →
      v₁ ≠ v₂ → S_even.Adj u v₁ → S_even.Adj u v₂ → S_even.degree u = 2 := by
    intro q hq0 hqL hnj u v₁ v₂ hcu hne h1 h2
    have hq : q ∈ Q.vertices := (caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega : q ≤ L))
    have hle2 := hQ_deg_nonJunc q hq0 hqL hnj
    have hsum := hdeg_sum q hq
    dsimp only [Q] at hsum
    have hle_sum := Finset.single_le_sum (s := F q) (f := fun z => S_even.degree z)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩)
    have hsub : ({v₁, v₂} : Finset EvenV) ⊆ S_even.neighborFinset u := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
    have hge2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hge2
    omega
  -- STEP 1: Every spine segment `r < N - 1` is UNSPLIT and lies entirely on `P_even`!
  have hseg_unsplit_and_on_P : ∀ r (hr : r + 1 < N),
      let p₀ := caseHJPos juncs r
      let p₁ := caseHJPos juncs (r + 1)
      have hp₁L : p₁ ≤ L := caseHJPos_le_coreLen hw.hjunc (by omega)
      (∀ t (ht0 : 0 < t) (ht1 : t < p₁ - p₀),
        spR (p₀ + t - 1) (by omega) = spL (p₀ + t) (by omega)) ∧
      (∀ t (ht : t < p₁ - p₀),
        spL (p₀ + t) (by omega) ∈ P_even.support ∧ spR (p₀ + t) (by omega) ∈ P_even.support) :=
    caseH_seg_unsplit_and_on_P_aux hSev hk hd hw.hjunc hcol_a0 hcol_aL hdepth_le_d
      spL spR hsp_adj hsp_colL hsp_colR hnonJunc_nbrs hdeg2_of_two_nbrs
      (fun q hq0 hqL hnj u₁ u₂ hu₁ hu₂ hne =>
        hF_le2_of_deg2 ((caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega)))
          (hQ_deg_nonJunc q hq0 hqL hnj) u₁ u₂
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩) hne)
  -- STEP 2: Glue all segments across every junction!
  have hall_spine_unsplit : ∀ p (hp0 : 0 < p) (hpL : p < L),
      spR (p - 1) (by omega) = spL p hpL := by
    intro p hp0 hpL
    let Rs : Finset ℕ := (Finset.range N).filter fun r => caseHJPos juncs r ≤ p
    have hRs_ne : Rs.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [hjPos_0]; omega⟩⟩
    let r := Rs.max' hRs_ne
    have hr_mem := Finset.mem_filter.mp (Finset.max'_mem Rs hRs_ne)
    have hr_lt : r < N := Finset.mem_range.mp hr_mem.1
    have hr_le : caseHJPos juncs r ≤ p := hr_mem.2
    have hr1_lt : r + 1 < N := by
      by_contra hge
      have hre : r = N - 1 := by omega
      rw [hre, hjPos_last] at hr_le; omega
    have hp_lt_next : p < caseHJPos juncs (r + 1) := by
      by_contra hge
      have hm : r + 1 ∈ Rs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, by omega⟩
      have := Finset.le_max' Rs (r + 1) hm; omega
    by_cases heq : p = caseHJPos juncs r
    · have hr_pos : 0 < r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0, hjPos_0] at heq; omega
      have hleftP : spR (p - 1) (by omega) ∈ P_even.support := by
        have hst := hw.hjunc.hstep (r - 1) (by omega)
        rw [show r - 1 + 1 = r by omega] at hst
        have h0 := hi_le (r - 1) (by omega); have h1 := hi_le r hr_lt
        have hlen : 0 < caseHJPos juncs r - caseHJPos juncs (r - 1) := by
          dsimp only [i0] at h0 h1; simp only [caseHJPos_def]; omega
        have hseg := (hseg_unsplit_and_on_P (r - 1) (by omega)).2
          (caseHJPos juncs r - caseHJPos juncs (r - 1) - 1)
          (by rw [show r - 1 + 1 = r by omega]; omega)
        have h2 := hseg.2
        have heq_sp : spR (caseHJPos juncs (r - 1) +
            (caseHJPos juncs r - caseHJPos juncs (r - 1) - 1))
            (by have := caseHJPos_le_coreLen hw.hjunc hr_lt; omega) =
            spR (p - 1) (by omega) :=
          hspR_congr (by have := caseHJPos_le_coreLen hw.hjunc hr_lt; omega) (by omega) (by omega)
        rwa [heq_sp] at h2
      have hrightP : spL p hpL ∈ P_even.support := by
        have hst := hw.hjunc.hstep r (by omega)
        have h0 := hi_le r hr_lt; have h1 := hi_le (r + 1) hr1_lt
        have hlen : 0 < caseHJPos juncs (r + 1) - caseHJPos juncs r := by
          dsimp only [i0] at h0 h1; simp only [caseHJPos_def]; omega
        have h1' := ((hseg_unsplit_and_on_P r hr1_lt).2 0 hlen).1
        have heq_sp : spL (caseHJPos juncs r + 0) (by omega) = spL p hpL :=
          hspL_congr (by omega) hpL (by omega)
        rwa [heq_sp] at h1'
      by_contra hne
      have hdL : 2 ≤ S_even.degree (spR (p - 1) (by omega)) :=
        degree_ge_two_of_mem_uniquePath_ne hSev hleftP
          (fun h => by
            have hc := congrArg colE h
            rw [hcol_a0, hsp_colR (p - 1) (by omega)] at hc; omega)
          (fun h => by
            have hc := congrArg colE h
            rw [hcol_aL, hsp_colR (p - 1) (by omega)] at hc; omega)
      have hdR : 2 ≤ S_even.degree (spL p hpL) :=
        degree_ge_two_of_mem_uniquePath_ne hSev hrightP
          (fun h => by
            have hc := congrArg colE h
            rw [hcol_a0, hsp_colL p hpL] at hc; omega)
          (fun h => by
            have hc := congrArg colE h
            rw [hcol_aL, hsp_colL p hpL] at hc; omega)
      have hsub : ({spR (p - 1) (by omega), spL p hpL} : Finset EvenV) ⊆ F p := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]
        rcases hz with rfl | rfl
        · exact ⟨Finset.mem_univ _, by rw [hsp_colR (p - 1) (by omega)]; omega⟩
        · exact ⟨Finset.mem_univ _, hsp_colL p hpL⟩
      have hsum_ge := Finset.sum_le_sum_of_subset (f := fun u => S_even.degree u) hsub
      rw [Finset.sum_pair hne] at hsum_ge
      have hq : p ∈ Q.vertices :=
        (caseHQ_mem_vertices_iff hk).mpr (Or.inl (by omega : p ≤ L))
      have hsum := hdeg_sum p hq
      have hdeg3 : Q.induced.degree ⟨p, hq⟩ ≤ 3 := by
        have h3 := hQ_deg_junc r hr_lt
        have heqQ : (⟨caseHJPos juncs r,
            (caseHQ_mem_vertices_iff hk).mpr (Or.inl (caseHJPos_le_coreLen hw.hjunc hr_lt))⟩ :
            {v // v ∈ Q.vertices}) = ⟨p, hq⟩ := Subtype.ext heq.symm
        rwa [heqQ] at h3
      omega
    · have ht := (hseg_unsplit_and_on_P r hr1_lt).1 (p - caseHJPos juncs r) (by omega) (by omega)
      have hL_eq' : spR (caseHJPos juncs r + (p - caseHJPos juncs r) - 1) (by omega) =
          spR (p - 1) (by omega) := hspR_congr (by omega) (by omega) (by omega)
      have hR_eq' : spL (caseHJPos juncs r + (p - caseHJPos juncs r)) (by omega) =
          spL p hpL := hspL_congr (by omega) hpL (by omega)
      rw [← hL_eq', ← hR_eq']; exact ht
  have hspL0_eq : spL 0 hL_pos = a0 := by
    by_contra hne
    have hmemP : spL 0 hL_pos ∈ P_even.support := by
      have hlen : 0 < caseHJPos juncs 1 - caseHJPos juncs 0 := by
        have := caseHJPos_strictMono hw.hjunc (by omega : 0 < 1) (by omega); omega
      have h1 := ((hseg_unsplit_and_on_P 0 (by omega)).2 0 hlen).1
      have heq : spL (caseHJPos juncs 0 + 0) (by omega) = spL 0 hL_pos :=
        hspL_congr (by omega) hL_pos (by rw [hjPos_0])
      rwa [heq] at h1
    have hd2 : 2 ≤ S_even.degree (spL 0 hL_pos) :=
      degree_ge_two_of_mem_uniquePath_ne hSev hmemP hne
        (fun h => by
          have hc := congrArg colE h
          rw [hcol_aL, hsp_colL 0 hL_pos] at hc; omega)
    have hq : 0 ∈ Q.vertices := (caseHQ_mem_vertices_iff hk).mpr (Or.inl (Nat.zero_le _))
    have hdeg1 := (hF_le2_of_deg2 hq hQ_deg_0 (spL 0 hL_pos) a0
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_colL 0 hL_pos⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_a0⟩) hne).1
    omega
  have hspRL_eq : spR (L - 1) (by omega) = aL := by
    by_contra hne
    have hmemP : spR (L - 1) (by omega) ∈ P_even.support := by
      have hlen : 0 < caseHJPos juncs (N - 1) - caseHJPos juncs (N - 2) := by
        have := caseHJPos_strictMono hw.hjunc (by omega : N - 2 < N - 1) (by omega); omega
      have h1 := ((hseg_unsplit_and_on_P (N - 2) (by omega)).2
        (caseHJPos juncs (N - 1) - caseHJPos juncs (N - 2) - 1)
        (by rw [show N - 2 + 1 = N - 1 by omega]; omega)).2
      have heq : spR (caseHJPos juncs (N - 2) +
          (caseHJPos juncs (N - 1) - caseHJPos juncs (N - 2) - 1)) (by omega) =
          spR (L - 1) (by omega) :=
        hspR_congr (by omega) (by omega) (by rw [hjPos_last]; omega)
      rwa [heq] at h1
    have hd2 : 2 ≤ S_even.degree (spR (L - 1) (by omega)) :=
      degree_ge_two_of_mem_uniquePath_ne hSev hmemP
        (fun h => by
          have hc := congrArg colE h
          rw [hcol_a0, hsp_colR (L - 1) (by omega)] at hc; omega)
        hne
    have hq : L ∈ Q.vertices := (caseHQ_mem_vertices_iff hk).mpr (Or.inl le_rfl)
    have hdeg1 := (hF_le2_of_deg2 hq hQ_deg_L (spR (L - 1) (by omega)) aL
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsp_colR (L - 1) (by omega)]; omega⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_aL⟩) hne).1
    omega
  let spineV : Fin (L + 1) → EvenV := fun s => if hs : s.1 < L then spL s.1 hs else aL
  have hspineV_col : ∀ s : Fin (L + 1), colE (spineV s) = s.1 := by
    intro s
    dsimp only [spineV]; split_ifs with hs
    · exact hsp_colL s.1 hs
    · have : s.1 = L := by omega
      rw [this]; exact hcol_aL
  have hspineV_inj : Function.Injective spineV := fun s₁ s₂ h =>
    Fin.ext (by have := congrArg colE h; rw [hspineV_col, hspineV_col] at this; exact this)
  have hspineV_adj : ∀ s : Fin L, S_even.Adj (spineV s.castSucc) (spineV s.succ) := by
    intro s
    dsimp only [spineV]; simp only [Fin.val_castSucc, s.2, ↓reduceDIte, Fin.val_succ]
    split_ifs with hs1
    · have heq := hall_spine_unsplit (s.1 + 1) (by omega) hs1
      have h1 : spR s.1 s.2 = spL (s.1 + 1) hs1 :=
        (hspR_congr (by omega) (by omega) (by omega)).trans heq
      rw [← h1]; exact hsp_adj s.1 s.2
    · have h1 : spR s.1 s.2 = aL :=
        (hspR_congr (by omega) (by omega) (by omega)).trans hspRL_eq
      rw [← h1]; exact hsp_adj s.1 s.2
  have hPeven_eq : P_even = (walkOfPath spineV hspineV_adj).copy
      (by dsimp only [spineV]; simp [hL_pos, hspL0_eq])
      (by dsimp only [spineV]; simp) := by
    have hcp : ∀ {u u' v v' : EvenV} (h1 : u = u') (h2 : v = v') (w : S_even.Walk u v),
        w.IsPath → (w.copy h1 h2).IsPath := by intros; subst_vars; assumption
    exact (hSev.uniquePath_eq_of_isPath
      (hcp _ _ _ (walkOfPath_isPath spineV hspineV_inj hspineV_adj))).symm
  refine ⟨hSev, a0, aL, spineV, hcolE_mem_Q, hunique_Sev_edge, hdeg_sum, hdeg_pos,
    hspineV_col, hspineV_adj, ?_, hdepth_le_d⟩
  intro u
  change u ∈ P_even.support ↔ ∃ s : Fin (L + 1), u = spineV s
  rw [hPeven_eq, SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
  simp only [List.mem_finRange, true_and, eq_comm]

end CaseHSpinePath

end Papers.arxiv_2301_01696
