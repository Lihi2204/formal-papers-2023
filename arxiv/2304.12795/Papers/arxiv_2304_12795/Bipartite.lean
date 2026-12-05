/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Carme Alvarez, Arnau Messegué,
   "The Diameter of Sum Basic Equilibria Games", arXiv:2304.12795,
   https://arxiv.org/abs/2304.12795v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2304_12795.Basic
public import Papers.arxiv_2304_12795.BipartiteDiamH

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Bipartite

/-!
# Section 2 (Part 3): Branch Uniqueness and Characterization of Bipartite Equilibria

Completes Section 2 of Aida Abiad, Carme Alvarez, and Arnau Messegué,
*The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795`):

- **Uniqueness of nontrivial branch attachment**:
  `IsSumBasicEquilibrium.subsingleton_branchComponent_ne_singleton`.
- **Main bipartite characterization corollary**:
  `isBipartite_and_isSumBasicEquilibrium_iff_exists_iso_completeBipartiteGraph`
  (every nontrivial bipartite sum basic equilibrium is isomorphic to `K_{r,s}` with `r, s ≥ 1`,
  and conversely) and `IsSumBasicEquilibrium.diam_le_two_of_isBipartite` (`diam ≤ 2`).
- **Concrete witnesses**: `completeBipartiteGraph_two_three_witness` and
  `not_isSumBasicEquilibrium_cycleGraph_six`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
Lemma  and the unlabelled bipartite characterization corollary.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph PaperLib.SimpleGraph Set

section PelsAndBipartiteCorollary

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private lemma degree_eq_one_and_adj_of_mem_branchComponent_ne
    (hG : IsSumBasicEquilibrium G) {H : Set V} (hH : IsTwoEdgeComp G H) (hnt : H.Nontrivial)
    {u x : V} (hu : u ∈ H) (hx : x ∈ branchComponent G H u) (hxu : x ≠ u) :
    G.Adj u x ∧ ∀ z, G.Adj x z → z = u := by
  classical
  obtain ⟨p, hp, _⟩ := (connected_induce_branchComponent G H u).exists_path_of_dist
    ⟨u, self_mem_branchComponent G H u⟩ ⟨x, hx⟩
  cases p with
  | nil => exact (hxu rfl).elim
  | @cons _ v _ huv q =>
    have hv_ne : v.1 ≠ u := fun h ↦ by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hv_eq : v = ⟨u, self_mem_branchComponent G H u⟩ := Subtype.ext h
      exact hnd.1 (hv_eq ▸ q.start_mem_support)
    have hv_notH : v.1 ∉ H := fun hvH ↦
      hv_ne (mem_of_mem_branchComponent_of_mem hu v.2 hvH)
    have hbr : G.IsBridge s(u, v.1) := by
      by_contra hnot
      obtain ⟨u₀, hHu₀⟩ := (isTwoEdgeComp_def G H).mp hH
      have hadj_bd : (bridgeDeletedGraph G).Adj u v.1 := bridgeDeletedGraph_adj.mpr ⟨huv, hnot⟩
      exact hv_notH (hHu₀ ▸ ConnectedComponent.mem_supp_of_adj_mem_supp _ (hHu₀ ▸ hu) hadj_bd)
    have huniq_v : ∀ z, G.Adj v.1 z → z = u := by
      rcases hG.degree_eq_one_or_of_isBridge hbr with hdeg | hdeg
      · exfalso
        rw [degree_eq_one_iff_existsUnique_adj] at hdeg
        obtain ⟨w, -, hw⟩ := hdeg
        have hw_eq : w = v.1 := (hw v.1 huv).symm
        obtain ⟨y, hyH, hyu⟩ := hnt.exists_ne u
        obtain ⟨r⟩ := hH.connected_induce ⟨u, hu⟩ ⟨y, hyH⟩
        cases r with
        | nil => exact hyu rfl
        | @cons _ y' _ huy' _ =>
          have hy'_eq : y'.1 = v.1 := (hw y'.1 huy').trans hw_eq
          exact hv_notH (hy'_eq ▸ y'.2)
      · rw [degree_eq_one_iff_existsUnique_adj] at hdeg
        obtain ⟨w, -, hw⟩ := hdeg
        have hw_eq : w = u := (hw u huv.symm).symm
        exact fun z hz ↦ (hw z hz).trans hw_eq
    cases q with
    | nil => exact ⟨huv, huniq_v⟩
    | @cons _ w _ hvw r =>
      exfalso
      have hw_eq : w = ⟨u, self_mem_branchComponent G H u⟩ := Subtype.ext (huniq_v w.1 hvw)
      have hnd := hp.support_nodup
      rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr (hw_eq ▸ r.start_mem_support))

/-- **Lemma.** For any `2`-edge-connected component `H` of a sum basic
equilibrium graph `G`, there exists at most one vertex `u ∈ H` with `W_H(u) ≠ {u}`. -/
theorem IsSumBasicEquilibrium.subsingleton_branchComponent_ne_singleton
    (hG : IsSumBasicEquilibrium G) {H : Set V} (hH : IsTwoEdgeComp G H) :
    {u ∈ H | branchComponent G H u ≠ {u}}.Subsingleton := by
  classical
  intro u₁ hu₁ u₂ hu₂
  obtain ⟨hu₁H, hw₁_ne⟩ := hu₁
  obtain ⟨hu₂H, hw₂_ne⟩ := hu₂
  by_contra hne
  have hnt : H.Nontrivial := ⟨u₁, hu₁H, u₂, hu₂H, hne⟩
  have key (a b : V) (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
      (hba_ne : branchComponent G H b ≠ {b})
      (hle_sum : totalDist G a ≤ totalDist G b) : False := by
    have hnt_b : ∃ v₂ ∈ branchComponent G H b, v₂ ≠ b := by
      by_contra! hall
      apply hba_ne
      ext x
      exact ⟨fun hx ↦ Set.mem_singleton_iff.mpr (hall x hx),
        fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ self_mem_branchComponent G H b⟩
    obtain ⟨v₂, hv₂_mem, hv₂_ne⟩ := hnt_b
    obtain ⟨hbv₂, huniq⟩ :=
      degree_eq_one_and_adj_of_mem_branchComponent_ne hG hH hnt hb hv₂_mem hv₂_ne
    have hv₂a : v₂ ≠ a := fun h ↦ by
      have ha_mem : a ∈ branchComponent G H b := h ▸ hv₂_mem
      exact hab (mem_of_mem_branchComponent_of_mem hb ha_mem ha)
    let G' := swapEdge G v₂ b a
    have hconn' : G'.Connected := connected_swapEdge_of_unique_adj hG.connected huniq hv₂a.symm
    have hdist_orig (z : V) (hz : z ≠ v₂) : G.dist v₂ z = 1 + G.dist b z := by
      have hle1 : G.dist v₂ z ≤ 1 + G.dist b z := by
        have := hG.connected.dist_triangle (u := v₂) (v := b) (w := z)
        rw [dist_eq_one_iff_adj.mpr hbv₂.symm] at this
        exact this
      have hle2 : 1 + G.dist b z ≤ G.dist v₂ z := by
        obtain ⟨p, _, hlen⟩ := hG.connected.exists_path_of_dist v₂ z
        cases p with
        | nil => exact (hz rfl).elim
        | @cons _ y _ hv₂y q =>
          have hy_eq : y = b := huniq y hv₂y
          subst hy_eq
          have := dist_le q
          simp only [Walk.length_cons] at hlen
          omega
      omega
    have hdist_new (z : V) (hz : z ≠ v₂) : G'.dist v₂ z ≤ 1 + G.dist a z := by
      obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist a z
      have hv₂_not : v₂ ∉ p.support := by
        intro hmem
        have hz' : z ≠ v₂ := hz
        have h1 : G.Adj v₂ (p.takeUntil v₂ hmem).penultimate := by
          have hp1_nil : ¬(p.takeUntil v₂ hmem).Nil :=
            Walk.not_nil_of_ne (by simpa using hv₂a.symm)
          exact ((p.takeUntil v₂ hmem).adj_penultimate hp1_nil).symm
        have h2 : G.Adj v₂ (p.dropUntil v₂ hmem).snd := by
          have hp2_nil : ¬(p.dropUntil v₂ hmem).Nil :=
            Walk.not_nil_of_ne (by simpa using hz'.symm)
          exact (p.dropUntil v₂ hmem).adj_snd hp2_nil
        have heq1 := huniq _ h1
        have heq2 := huniq _ h2
        have hmem1 : b ∈ (p.takeUntil v₂ hmem).support := by
          have hp1_nil : ¬(p.takeUntil v₂ hmem).Nil :=
            Walk.not_nil_of_ne (by simpa using hv₂a.symm)
          exact heq1 ▸ (p.takeUntil v₂ hmem).getVert_mem_support
            ((p.takeUntil v₂ hmem).length - 1)
        have hmem2 : b ∈ (p.dropUntil v₂ hmem).support :=
          heq2 ▸ (p.dropUntil v₂ hmem).getVert_mem_support 1
        have hbv₂' : b ≠ v₂ := hv₂_ne.symm
        exact (p.take_spec hmem ▸ hp).ne_of_mem_support_of_append hbv₂' hmem1 hmem2 rfl
      have hp_avoid : s(v₂, b) ∉ p.edges := fun he ↦
        hv₂_not (p.fst_mem_support_of_mem_edges he)
      have hv₂a' : G'.Adj v₂ a := ⟨hv₂a, Or.inr rfl⟩
      have hd := dist_le (Walk.cons hv₂a' (walkToSwapEdge p hp_avoid))
      simp only [Walk.length_cons, length_walkToSwapEdge] at hd
      omega
    have h2_av₂ : 2 ≤ G.dist a v₂ := by
      have hadd := hH.hasNoExternalBypass.dist_eq_add_of_mem hG.connected hb hv₂_mem ha
      have hda_pos : 0 < G.dist a b := hG.connected.pos_dist_of_ne hab
      rw [SimpleGraph.dist_comm (G := G) (u := v₂) (v := a),
        SimpleGraph.dist_comm (G := G) (u := v₂) (v := b),
        dist_eq_one_iff_adj.mpr hbv₂, SimpleGraph.dist_comm (G := G) (u := b) (v := a)] at hadd
      omega
    have htot_lt : totalDist G' v₂ < totalDist G v₂ := by
      rw [totalDist_eq_sum_erase G' v₂, totalDist_eq_sum_erase G v₂]
      have hs₁ : (∑ z ∈ Finset.univ.erase v₂, G'.dist v₂ z) ≤
          ∑ z ∈ Finset.univ.erase v₂, (1 + G.dist a z) :=
        Finset.sum_le_sum fun z hz ↦ hdist_new z (Finset.mem_erase.mp hz).1
      have hs₂ : (∑ z ∈ Finset.univ.erase v₂, G.dist v₂ z) =
          ∑ z ∈ Finset.univ.erase v₂, (1 + G.dist b z) :=
        Finset.sum_congr rfl fun z hz ↦ hdist_orig z (Finset.mem_erase.mp hz).1
      have ha_sum : (∑ z ∈ Finset.univ.erase v₂, (1 + G.dist a z)) + G.dist a v₂ =
          (Finset.univ.erase v₂).card + totalDist G a := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_assoc,
          Finset.sum_erase_add _ _ (Finset.mem_univ v₂), totalDist_def]
      have hb_sum : (∑ z ∈ Finset.univ.erase v₂, (1 + G.dist b z)) + G.dist b v₂ =
          (Finset.univ.erase v₂).card + totalDist G b := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_assoc,
          Finset.sum_erase_add _ _ (Finset.mem_univ v₂), totalDist_def]
      have hbv₂_dist : G.dist b v₂ = 1 := dist_eq_one_iff_adj.mpr hbv₂
      omega
    have hle_eq := hG.totalDist_le_swapEdge hbv₂.symm hv₂a.symm hab hconn'
    dsimp only [G'] at htot_lt
    omega
  rcases le_total (totalDist G u₁) (totalDist G u₂) with hle | hle
  · exact key u₁ u₂ hu₁H hu₂H hne hw₂_ne hle
  · exact key u₂ u₁ hu₂H hu₁H (fun h ↦ hne h.symm) hw₁_ne hle

private lemma no_pendant_on_complete_bipartite_comp (hG : IsSumBasicEquilibrium G)
    {H : Set V} (hH : IsTwoEdgeComp G H) (c : G.Coloring Bool)
    (b₀ : Bool) (x₀ : V) (hx₀H : x₀ ∈ H) (hcx₀ : c x₀ = b₀)
    (hsame : 2 ≤ ({x ∈ H | c x = b₀}).ncard) (hopp : 2 ≤ ({x ∈ H | c x = !b₀}).ncard)
    (hadj_all : ∀ ⦃x y : V⦄, x ∈ H → y ∈ H → c x ≠ c y → G.Adj x y)
    (honly : ∀ ⦃y : V⦄, y ∈ H → y ≠ x₀ → branchComponent G H y = {y}) :
    branchComponent G H x₀ = {x₀} := by
  classical
  by_contra hne_sing
  have hw_ex : ∃ w ∈ branchComponent G H x₀, w ≠ x₀ := by
    by_contra! hall
    apply hne_sing
    ext x
    exact ⟨fun hx ↦ Set.mem_singleton_iff.mpr (hall x hx),
      fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ self_mem_branchComponent G H x₀⟩
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hw_ex
  have hx₂_ex : ∃ x₂ ∈ H, c x₂ = b₀ ∧ x₂ ≠ x₀ := by
    have hnt : ({x ∈ H | c x = b₀}).Nontrivial :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega)
    obtain ⟨x₂, hx₂, hx₂_ne⟩ := hnt.exists_ne x₀
    exact ⟨x₂, hx₂.1, hx₂.2, hx₂_ne⟩
  obtain ⟨x₂, hx₂H, hcx₂, hx₂₀⟩ := hx₂_ex
  have hopp_nt : ({x ∈ H | c x = !b₀}).Nontrivial :=
    Set.one_lt_ncard_iff_nontrivial.mp (by omega)
  obtain ⟨x₁, hx₁_mem, x₁', hx₁'_mem, hx₁_ne⟩ := hopp_nt
  obtain ⟨hx₁H, hcx₁⟩ := hx₁_mem
  obtain ⟨hx₁'H, hcx₁'⟩ := hx₁'_mem
  have hbb : b₀ ≠ !b₀ := by cases b₀ <;> decide
  have hadj₀₁ : G.Adj x₀ x₁ := hadj_all hx₀H hx₁H (by rw [hcx₀, hcx₁]; exact hbb)
  have hadj₂₁ : G.Adj x₂ x₁ := hadj_all hx₂H hx₁H (by rw [hcx₂, hcx₁]; exact hbb)
  have hadj₂₁' : G.Adj x₂ x₁' := hadj_all hx₂H hx₁'H (by rw [hcx₂, hcx₁']; exact hbb)
  let G' := swapEdge G x₂ x₁ x₀
  have hnadj₂₀ : ¬G.Adj x₂ x₀ := fun h ↦ by
    have := c.valid h
    rw [hcx₂, hcx₀] at this
    exact this rfl
  have hconn' : G'.Connected := connected_swapEdge_of_adj_of_ne hG.connected hadj₀₁.symm hx₂₀.symm
  have hx₂x₀' : G'.Adj x₂ x₀ := ⟨hx₂₀, Or.inr rfl⟩
  have hx₀x₁' : G'.Adj x₀ x₁ := by
    refine ⟨hadj₀₁.ne, Or.inl ⟨hadj₀₁, fun heq ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hx₂₀.symm h
    · exact hadj₀₁.ne h
  have hdist_diff_le (z : V) : (G'.dist x₂ z : ℤ) ≤ (G.dist x₂ z : ℤ) +
      (if z ∈ branchComponent G H x₀ \ {x₀} then -1
       else if z = x₀ then -1
       else if z = x₁ then 1
       else 0) := by
    obtain ⟨y, hyH, hzy⟩ := exists_mem_branchComponent_of_connected hG.connected hH.nonempty z
    by_cases hy₀ : y = x₀
    · subst y
      by_cases hzx₀ : z = x₀
      · subst z
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false, ↓reduceIte]
        have hd' : G'.dist x₂ x₀ = 1 := dist_eq_one_iff_adj.mpr hx₂x₀'
        have hd : G.dist x₂ x₀ = 2 := by
          have hle : G.dist x₂ x₀ ≤ 2 := by
            have := dist_le (Walk.cons hadj₂₁ (Walk.cons hadj₀₁.symm Walk.nil))
            simpa using this
          have hge : 2 ≤ G.dist x₂ x₀ := by
            by_contra! hlt
            have : G.dist x₂ x₀ = 0 ∨ G.dist x₂ x₀ = 1 := by omega
            rcases this with h0 | h1
            · exact hx₂₀ ((hG.connected.dist_eq_zero_iff).mp h0)
            · exact hnadj₂₀ (dist_eq_one_iff_adj.mp h1)
          omega
        omega
      · have hz_diff : z ∈ branchComponent G H x₀ \ {x₀} := ⟨hzy, hzx₀⟩
        simp only [hz_diff, ↓reduceIte]
        have hG_eq : G.dist x₂ z = 2 + G.dist x₀ z := by
          have hadd := hH.hasNoExternalBypass.dist_eq_add_of_mem hG.connected hx₀H hzy hx₂H
          have hd₂₀ : G.dist x₀ x₂ = 2 := by
            rw [SimpleGraph.dist_comm (G := G) (u := x₀) (v := x₂)]
            have hle : G.dist x₂ x₀ ≤ 2 := by
              have := dist_le (Walk.cons hadj₂₁ (Walk.cons hadj₀₁.symm Walk.nil))
              simpa using this
            have hge : 2 ≤ G.dist x₂ x₀ := by
              by_contra! hlt
              have : G.dist x₂ x₀ = 0 ∨ G.dist x₂ x₀ = 1 := by omega
              rcases this with h0 | h1
              · exact hx₂₀ ((hG.connected.dist_eq_zero_iff).mp h0)
              · exact hnadj₂₀ (dist_eq_one_iff_adj.mp h1)
            omega
          rw [SimpleGraph.dist_comm (G := G) (u := x₂) (v := z), hadd,
            SimpleGraph.dist_comm (G := G) (u := z) (v := x₀), hd₂₀]
          omega
        have hG'_le : G'.dist x₂ z ≤ 1 + G.dist x₀ z := by
          obtain ⟨q, -, hq_len⟩ := (connected_induce_branchComponent G H x₀).exists_path_of_dist
            ⟨x₀, self_mem_branchComponent G H x₀⟩ ⟨z, hzy⟩
          let q' : G.Walk x₀ z := q.map (Embedding.induce (branchComponent G H x₀)).toHom
          have hq'_len : q'.length = G.dist x₀ z := by
            change (q.map (Embedding.induce (branchComponent G H x₀)).toHom).length = G.dist x₀ z
            rw [Walk.length_map, hq_len,
              hH.hasNoExternalBypass.dist_induce_branchComponent hx₀H]
          have hx₂_not : x₂ ∉ q'.support := fun hmem ↦ by
            change x₂ ∈ (q.map (Embedding.induce (branchComponent G H x₀)).toHom).support at hmem
            rw [Walk.support_map, List.mem_map] at hmem
            obtain ⟨u, _, hu_eq⟩ := hmem
            have hu_val : u.1 = x₂ := hu_eq
            exact hx₂₀ (mem_of_mem_branchComponent_of_mem hx₀H (hu_val ▸ u.2) hx₂H)
          have hq'_avoid : s(x₂, x₁) ∉ q'.edges := fun he ↦
            hx₂_not (q'.fst_mem_support_of_mem_edges he)
          have hd := dist_le (Walk.cons hx₂x₀' (walkToSwapEdge q' hq'_avoid))
          simp only [Walk.length_cons, length_walkToSwapEdge] at hd
          omega
        omega
    · have hz_eq : z = y := by
        have := honly hyH hy₀
        rw [this] at hzy
        exact Set.mem_singleton_iff.mp hzy
      subst z
      have hy_not_diff : y ∉ branchComponent G H x₀ \ {x₀} := fun hmem ↦
        hy₀ (mem_of_mem_branchComponent_of_mem hx₀H hmem.1 hyH)
      simp only [hy_not_diff, ↓reduceIte, hy₀]
      by_cases hy₁ : y = x₁
      · subst y
        simp only [↓reduceIte]
        have hd : G'.dist x₂ x₁ ≤ 2 := by
          have := dist_le (Walk.cons hx₂x₀' (Walk.cons hx₀x₁' Walk.nil))
          simpa using this
        have hG1 : G.dist x₂ x₁ = 1 := dist_eq_one_iff_adj.mpr hadj₂₁
        omega
      · simp only [hy₁, ↓reduceIte]
        by_cases hcy : c y = b₀
        · by_cases hy₂ : y = x₂
          · subst y; simp
          · have hy_adj₁' : G.Adj x₁' y :=
              hadj_all hx₁'H hyH (by rw [hcx₁', hcy]; exact hbb.symm)
            have hbb' : c x₂ ≠ c x₁' := by rw [hcx₂, hcx₁']; exact hbb
            have hG'_le : G'.dist x₂ y ≤ 2 := by
              have h21' : G'.Adj x₂ x₁' := by
                refine ⟨hadj₂₁'.ne, Or.inl ⟨hadj₂₁', fun heq ↦ ?_⟩⟩
                rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hx₁_ne.symm h2
                · exact hbb' (congrArg c h2.symm)
              have h1'y : G'.Adj x₁' y := by
                refine ⟨hy_adj₁'.ne, Or.inl ⟨hy_adj₁', fun heq ↦ ?_⟩⟩
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hbb' (congrArg c h1.symm)
                · exact hy₂ h2
              have := dist_le (Walk.cons h21' (Walk.cons h1'y Walk.nil))
              simpa using this
            have hG_ge : 2 ≤ G.dist x₂ y := by
              by_contra! hlt
              have : G.dist x₂ y = 0 ∨ G.dist x₂ y = 1 := by omega
              rcases this with h0 | h1
              · exact hy₂ ((hG.connected.dist_eq_zero_iff).mp h0).symm
              · have := c.valid (dist_eq_one_iff_adj.mp h1)
                rw [hcx₂, hcy] at this; exact this rfl
            omega
        · have hcy' : c y ≠ c x₂ := by rw [hcx₂]; exact hcy
          have hadj₂y : G.Adj x₂ y := hadj_all hx₂H hyH hcy'.symm
          have hadj₂y' : G'.Adj x₂ y := by
            refine ⟨hadj₂y.ne, Or.inl ⟨hadj₂y, fun heq ↦ ?_⟩⟩
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hy₁ h2
            · exact hadj₂₁.ne h1
          have h1 : G'.dist x₂ y = 1 := dist_eq_one_iff_adj.mpr hadj₂y'
          have h2 : G.dist x₂ y = 1 := dist_eq_one_iff_adj.mpr hadj₂y
          omega
  have hx₀_not_diff : x₀ ∉ branchComponent G H x₀ \ {x₀} := by simp
  have hx₁_notW : x₁ ∉ branchComponent G H x₀ := fun hmem ↦
    hadj₀₁.ne' (mem_of_mem_branchComponent_of_mem hx₀H hmem hx₁H)
  have hx₁_not_diff : x₁ ∉ branchComponent G H x₀ \ {x₀} := fun hmem ↦
    hx₁_notW hmem.1
  have hx₁_ne_x₀ : x₁ ≠ x₀ := hadj₀₁.ne'
  have hw₀_diff : w₀ ∈ branchComponent G H x₀ \ {x₀} := ⟨hw₀_mem, hw₀_ne⟩
  have hsum_le : ∑ z : V, (G'.dist x₂ z : ℤ) ≤ ∑ z : V, (G.dist x₂ z : ℤ) - 1 := by
    let f : V → ℤ := fun z ↦
      if z ∈ branchComponent G H x₀ \ {x₀} then -1
      else if z = x₀ then -1
      else if z = x₁ then 1
      else 0
    have hs1 : ∑ z : V, (G'.dist x₂ z : ℤ) ≤ ∑ z : V, ((G.dist x₂ z : ℤ) + f z) :=
      Finset.sum_le_sum fun z _ ↦ hdist_diff_le z
    rw [Finset.sum_add_distrib] at hs1
    have hf_sum : ∑ z : V, f z ≤ -1 := by
      let S : Finset V := (Finset.univ.filter (· ∈ branchComponent G H x₀ \ {x₀})) ∪ {x₀, x₁}
      have hdisj : Disjoint (Finset.univ.filter (· ∈ branchComponent G H x₀ \ {x₀})) {x₀, x₁} := by
        rw [Finset.disjoint_right]
        intro z hz
        rw [Finset.mem_filter]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [hx₀_not_diff]
        · simp [hx₁_not_diff]
      have hpart : ∑ z : V, f z = ∑ z ∈ S, f z := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun z _ hzS ↦ ?_
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or] at hzS
        dsimp only [f]
        split_ifs with h1 h2 h3
        · exact (hzS.1 h1).elim
        · exact (hzS.2.1 h2).elim
        · exact (hzS.2.2 h3).elim
        · rfl
      rw [hpart, Finset.sum_union hdisj, Finset.sum_pair hx₁_ne_x₀.symm]
      have hW_sum : ∑ z ∈ Finset.univ.filter (· ∈ branchComponent G H x₀ \ {x₀}), f z =
          -((Finset.univ.filter (· ∈ branchComponent G H x₀ \ {x₀})).card : ℤ) := by
        have : ∀ z ∈ Finset.univ.filter (· ∈ branchComponent G H x₀ \ {x₀}), f z = -1 :=
          fun z hz ↦ by
            have hz' := (Finset.mem_filter.mp hz).2
            dsimp only [f]
            split_ifs
            rfl
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      have hfx₀ : f x₀ = -1 := by simp [f]
      have hfx₁ : f x₁ = 1 := by simp [f, hx₁_notW, hx₁_ne_x₀]
      have hW_pos : 1 ≤ (Finset.univ.filter (· ∈ branchComponent G H x₀ \ {x₀})).card :=
        Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀_diff⟩⟩
      omega
    linarith
  have hle_eq := hG.sum_dist_le_swapEdge hadj₂₁ hx₂₀.symm hadj₀₁.ne hconn'
  dsimp only [G'] at hsum_le
  omega

private lemma exists_iso_completeBipartiteGraph_of_isTree_nontrivial [Nontrivial V]
    (hG : IsSumBasicEquilibrium G) (hT : G.IsTree) :
    ∃ (r s : ℕ), 1 ≤ r ∧ 1 ≤ s ∧ Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s)) := by
  classical
  obtain ⟨_, r, rfl⟩ := hG.diam_le_two_and_exists_eq_starGraph_of_isTree hT
  let Rest := {v : V // v ≠ r}
  have hRest_ne : Nonempty Rest := by
    obtain ⟨x, hxr⟩ := exists_ne r
    exact ⟨⟨x, hxr⟩⟩
  let s := Fintype.card Rest
  have hs : 1 ≤ s := Fintype.card_pos
  let e_rest : Rest ≃ Fin s := Fintype.equivFin Rest
  let e : starGraph r ≃g completeBipartiteGraph (Fin 1) (Fin s) :=
    { toFun := fun v ↦ if hv : v = r then Sum.inl 0 else Sum.inr (e_rest ⟨v, hv⟩)
      invFun := Sum.elim (fun _ ↦ r) (fun j ↦ (e_rest.symm j).1)
      left_inv := fun v ↦ by
        by_cases hv : v = r
        · simp [hv]
        · simp [hv]
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i; simp
        · have hne : (e_rest.symm j).1 ≠ r := (e_rest.symm j).2
          simp [hne]
      map_rel_iff' := fun {x y} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        by_cases hx : x = r <;> by_cases hy : y = r
        · subst hx hy; simp
        · simp [hx, hy, starGraph_adj, Ne.symm hy]
        · simp [hx, hy, starGraph_adj]
        · simp [hx, hy, starGraph_adj] }
  exact ⟨1, s, le_rfl, hs, ⟨e⟩⟩

/-- **Main Bipartite Characterization Corollary.** For any finite nontrivial graph `G`,
`G` is a bipartite sum basic equilibrium if and only if `G ≃g K_{r,s}` for some `r, s ≥ 1`. -/
theorem isBipartite_and_isSumBasicEquilibrium_iff_exists_iso_completeBipartiteGraph
    [Nontrivial V] :
    (G.IsBipartite ∧ IsSumBasicEquilibrium G) ↔
      ∃ (r s : ℕ), 1 ≤ r ∧ 1 ≤ s ∧ Nonempty (G ≃g completeBipartiteGraph (Fin r) (Fin s)) := by
  classical
  constructor
  · rintro ⟨hbip, hG⟩
    by_cases hT : G.IsTree
    · exact exists_iso_completeBipartiteGraph_of_isTree_nontrivial hG hT
    · have hna : ¬G.IsAcyclic := fun ha ↦ hT ⟨hG.connected, ha⟩
      obtain ⟨H, hH, hHnt⟩ := exists_isTwoEdgeComp_nontrivial_of_not_isAcyclic hna
      have hdiamH := hG.diam_induce_le_two_of_isBipartite_of_isTwoEdgeComp hbip hH
      obtain ⟨c0⟩ := hbip
      have hfin2 : ∀ a b : Fin 2, a ≠ b → decide (a = 0) ≠ decide (b = 0) := by decide
      let c : G.Coloring Bool :=
        Coloring.mk (fun v ↦ decide (c0 v = 0)) fun h ↦ hfin2 _ _ (c0.valid h)
      have hadj_all : ∀ ⦃x y : V⦄, x ∈ H → y ∈ H → c x ≠ c y → G.Adj x y := by
        intro x y hx hy hcxy
        have : Nonempty H := ⟨⟨x, hx⟩⟩
        have hconnH := hH.connected_induce
        have hne_top : (G.induce H).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconnH
        have hd_le : (G.induce H).dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ 2 :=
          ((G.induce H).dist_le_diam hne_top).trans hdiamH
        have hne : x ≠ y := fun h ↦ hcxy (congrArg c h)
        have hd_pos : 0 < (G.induce H).dist ⟨x, hx⟩ ⟨y, hy⟩ :=
          hconnH.pos_dist_of_ne (fun h ↦ hne (congrArg Subtype.val h))
        obtain ⟨p, hlen⟩ := hconnH.exists_walk_length_eq_dist ⟨x, hx⟩ ⟨y, hy⟩
        have hnot_even : ¬Even (p.map (Embedding.induce H).toHom).length := by
          intro he
          have hiff := (c.even_length_iff_congr (p.map (Embedding.induce H).toHom)).mp he
          apply hcxy
          cases hx' : c x <;> cases hy' : c y <;> simp_all
        rw [Walk.length_map, hlen] at hnot_even
        have hd1 : (G.induce H).dist ⟨x, hx⟩ ⟨y, hy⟩ = 1 := by
          have : (G.induce H).dist ⟨x, hx⟩ ⟨y, hy⟩ = 1 ∨
              (G.induce H).dist ⟨x, hx⟩ ⟨y, hy⟩ = 2 := by omega
          rcases this with h1 | h2
          · exact h1
          · exact (hnot_even (h2 ▸ ⟨1, rfl⟩)).elim
        exact induce_adj.mp (dist_eq_one_iff_adj.mp hd1)
      have hside_two (b₀ : Bool) : 2 ≤ ({x ∈ H | c x = b₀}).ncard := by
        have ⟨a₀, ha₀, b₁, hb₁, hab⟩ := hHnt
        obtain ⟨p⟩ := hH.connected_induce ⟨a₀, ha₀⟩ ⟨b₁, hb₁⟩
        have hex_u : ∃ u ∈ H, c u = !b₀ := by
          cases p with
          | nil => exact (hab rfl).elim
          | @cons _ z _ hadj _ =>
            have hdiff := c.valid (induce_adj.mp hadj)
            by_cases hca : c a₀ = !b₀
            · exact ⟨a₀, ha₀, hca⟩
            · refine ⟨z.1, z.2, ?_⟩
              cases hb₀ : b₀ <;> cases hca' : c a₀ <;> cases hcz : c z.1 <;> simp_all
        obtain ⟨u, huH, hcu⟩ := hex_u
        have hdeg := hH.two_le_degree_induce_of_nontrivial hHnt ⟨u, huH⟩
        rw [← card_neighborFinset_eq_degree] at hdeg
        have hsub :
            ((G.induce H).neighborFinset ⟨u, huH⟩).image Subtype.val ⊆
              Finset.univ.filter (fun x ↦ x ∈ H ∧ c x = b₀) := by
          intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨w, hw, rfl⟩ := hv
          rw [mem_neighborFinset, induce_adj] at hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, ?_⟩
          have hcw := c.valid hw
          rw [hcu] at hcw
          cases hb₀ : b₀ <;> cases hcw' : c w.1 <;> simp_all
        have himg_card :
            (((G.induce H).neighborFinset ⟨u, huH⟩).image Subtype.val).card =
              ((G.induce H).neighborFinset ⟨u, huH⟩).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hfin_card := Finset.card_le_card hsub
        have hset : (↑(Finset.univ.filter (fun x ↦ x ∈ H ∧ c x = b₀)) : Set V) =
            {x ∈ H | c x = b₀} := by
          ext x; simp
        rw [← hset, Set.ncard_coe_finset]
        omega
      have hH_univ : H = Set.univ := by
        by_contra hne_univ
        have hex : ∃ w : V, w ∉ H := by
          by_contra! hall
          exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
        obtain ⟨w, hwH⟩ := hex
        obtain ⟨x₀, hx₀H, hwx₀⟩ :=
          exists_mem_branchComponent_of_connected hG.connected hH.nonempty w
        have hne_sing : branchComponent G H x₀ ≠ {x₀} := fun heq ↦ by
          rw [heq, Set.mem_singleton_iff] at hwx₀
          exact hwH (hwx₀ ▸ hx₀H)
        have honly : ∀ ⦃y : V⦄, y ∈ H → y ≠ x₀ → branchComponent G H y = {y} := by
          intro y hyH hyx₀
          by_contra hy_ne
          exact hyx₀ (hG.subsingleton_branchComponent_ne_singleton hH
            ⟨hyH, hy_ne⟩ ⟨hx₀H, hne_sing⟩)
        exact hne_sing (no_pendant_on_complete_bipartite_comp hG hH c (c x₀) x₀ hx₀H rfl
          (hside_two (c x₀)) (hside_two !(c x₀)) hadj_all honly)
      let L := Finset.univ.filter (fun x : V ↦ c x = false)
      let R := Finset.univ.filter (fun x : V ↦ c x = true)
      have hL_card : 2 ≤ L.card := by
        have h := hside_two false
        have heq : (↑L : Set V) = {x ∈ H | c x = false} := by
          ext x; simp [L, hH_univ]
        rwa [← Set.ncard_coe_finset, heq]
      have hR_card : 2 ≤ R.card := by
        have h := hside_two true
        have heq : (↑R : Set V) = {x ∈ H | c x = true} := by
          ext x; simp [R, hH_univ]
        rwa [← Set.ncard_coe_finset, heq]
      let eL : L ≃ Fin L.card := Fintype.equivFinOfCardEq (Fintype.card_coe L)
      let eR : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
      let e : G ≃g completeBipartiteGraph (Fin L.card) (Fin R.card) :=
        { toFun := fun v ↦ if hv : c v = false then Sum.inl (eL ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hv⟩⟩) else Sum.inr (eR ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hv⟩⟩)
          invFun := Sum.elim (fun i ↦ (eL.symm i).1) (fun j ↦ (eR.symm j).1)
          left_inv := fun v ↦ by
            by_cases hv : c v = false <;> simp [hv]
          right_inv := fun x ↦ by
            rcases x with i | j
            · have hci : c (eL.symm i).1 = false := (Finset.mem_filter.mp (eL.symm i).2).2
              simp [hci]
            · have hcj : c (eR.symm j).1 = true := (Finset.mem_filter.mp (eR.symm j).2).2
              simp [hcj]
          map_rel_iff' := fun {x y} ↦ by
            dsimp only [Equiv.coe_fn_mk]
            by_cases hx : c x = false <;> by_cases hy : c y = false
            · constructor
              · intro h; simp [hx, hy] at h
              · intro h; exact (c.valid h (hx.trans hy.symm)).elim
            · have hxH : x ∈ H := hH_univ ▸ Set.mem_univ x
              have hyH : y ∈ H := hH_univ ▸ Set.mem_univ y
              have hne : c x ≠ c y := by
                rw [hx, Bool.eq_true_of_not_eq_false hy]; decide
              simp [hx, hy, hadj_all hxH hyH hne]
            · have hxH : x ∈ H := hH_univ ▸ Set.mem_univ x
              have hyH : y ∈ H := hH_univ ▸ Set.mem_univ y
              have hne : c x ≠ c y := by
                rw [Bool.eq_true_of_not_eq_false hx, hy]; decide
              simp [hx, hy, hadj_all hxH hyH hne]
            · have hx' : c x = true := Bool.eq_true_of_not_eq_false hx
              have hy' : c y = true := Bool.eq_true_of_not_eq_false hy
              constructor
              · intro h; simp [hx, hy] at h
              · intro h; exact (c.valid h (hx'.trans hy'.symm)).elim }
      exact ⟨L.card, R.card, by omega, by omega, ⟨e⟩⟩
  · rintro ⟨r, s, hr, hs, ⟨e⟩⟩
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
    refine ⟨?_, (isSumBasicEquilibrium_iso_iff e).mp isSumBasicEquilibrium_completeBipartiteGraph⟩
    obtain ⟨c⟩ := IsBipartite.completeBipartiteGraph (Fin r) (Fin s)
    exact ⟨c.comp e.toHom⟩

/-- Every bipartite sum basic equilibrium has diameter at most `2`. -/
theorem IsSumBasicEquilibrium.diam_le_two_of_isBipartite (hG : IsSumBasicEquilibrium G)
    (hbip : G.IsBipartite) : G.diam ≤ 2 := by
  by_cases hnt : Nontrivial V
  · obtain ⟨r, s, hr, hs, ⟨e⟩⟩ :=
      isBipartite_and_isSumBasicEquilibrium_iff_exists_iso_completeBipartiteGraph.mp ⟨hbip, hG⟩
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp hs
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (Fin r))
    obtain ⟨b₀⟩ := (inferInstance : Nonempty (Fin s))
    have hediam : (completeBipartiteGraph (Fin r) (Fin s)).ediam ≤ 2 := by
      refine ediam_le_of_edist_le fun x y ↦ ?_
      rcases x with a | b <;> rcases y with a' | b'
      · exact (Walk.edist_le (Walk.cons
          (by simp : (completeBipartiteGraph (Fin r) (Fin s)).Adj (Sum.inl a) (Sum.inr b₀))
          (Walk.cons
            (by simp : (completeBipartiteGraph (Fin r) (Fin s)).Adj (Sum.inr b₀) (Sum.inl a'))
            Walk.nil))).trans_eq (by simp)
      · exact (Walk.edist_le (Walk.cons (by simp : (completeBipartiteGraph (Fin r) (Fin s)).Adj
          (Sum.inl a) (Sum.inr b')) Walk.nil)).trans (by simp)
      · exact (Walk.edist_le (Walk.cons (by simp : (completeBipartiteGraph (Fin r) (Fin s)).Adj
          (Sum.inr b) (Sum.inl a')) Walk.nil)).trans (by simp)
      · exact (Walk.edist_le (Walk.cons
          (by simp : (completeBipartiteGraph (Fin r) (Fin s)).Adj (Sum.inr b) (Sum.inl a₀))
          (Walk.cons
            (by simp : (completeBipartiteGraph (Fin r) (Fin s)).Adj (Sum.inl a₀) (Sum.inr b'))
            Walk.nil))).trans_eq (by simp)
    have hGd : G.ediam ≤ 2 := by
      rw [ediam_le_iff]
      intro u v
      have h1 : G.edist u v = (completeBipartiteGraph (Fin r) (Fin s)).edist (e u) (e v) :=
        (e.edist_eq u v).symm
      exact h1 ▸ edist_le_ediam.trans hediam
    rw [diam]
    exact ENat.toNat_le_of_le_natCast hGd
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [diam, ediam_eq_zero_of_subsingleton]
    simp

end PelsAndBipartiteCorollary

section ConcreteWitnesses

/-- `completeBipartiteGraph (Fin 2) (Fin 3)` is a non-tree bipartite sum basic equilibrium with
diameter `2`. -/
theorem completeBipartiteGraph_two_three_witness :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsBipartite ∧
      IsSumBasicEquilibrium (completeBipartiteGraph (Fin 2) (Fin 3)) ∧
        (completeBipartiteGraph (Fin 2) (Fin 3)).diam = 2 := by
  refine ⟨IsBipartite.completeBipartiteGraph _ _, isSumBasicEquilibrium_completeBipartiteGraph, ?_⟩
  have hle : (completeBipartiteGraph (Fin 2) (Fin 3)).diam ≤ 2 :=
    IsSumBasicEquilibrium.diam_le_two_of_isBipartite isSumBasicEquilibrium_completeBipartiteGraph
      (IsBipartite.completeBipartiteGraph _ _)
  have hge : 2 ≤ (completeBipartiteGraph (Fin 2) (Fin 3)).diam := by
    have h2 : (completeBipartiteGraph (Fin 2) (Fin 3)).dist (Sum.inl 0) (Sum.inl 1) = 2 := by
      have h1 :
          (completeBipartiteGraph (Fin 2) (Fin 3)).dist (Sum.inl 0) (Sum.inl 1) ≤ 2 := by
        have := dist_le (Walk.cons
          (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0))
          (Walk.cons
            (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr 0) (Sum.inl 1))
            Walk.nil))
        simpa using this
      have h0 :
          (completeBipartiteGraph (Fin 2) (Fin 3)).dist (Sum.inl 0) (Sum.inl 1) ≠ 0 := by
        intro h
        have hc :=
          (isSumBasicEquilibrium_completeBipartiteGraph (α := Fin 2) (β := Fin 3)).connected
        have := (hc.dist_eq_zero_iff).mp h
        simp at this
      have hne1 : (completeBipartiteGraph (Fin 2) (Fin 3)).dist (Sum.inl 0) (Sum.inl 1) ≠ 1 := by
        intro h
        have := dist_eq_one_iff_adj.mp h
        simp at this
      omega
    have hne_top : (completeBipartiteGraph (Fin 2) (Fin 3)).ediam ≠ ⊤ :=
      connected_iff_ediam_ne_top.mp
        (isSumBasicEquilibrium_completeBipartiteGraph (α := Fin 2) (β := Fin 3) |>.connected)
    have hle' := (completeBipartiteGraph (Fin 2) (Fin 3)).dist_le_diam hne_top
      (u := Sum.inl 0) (v := Sum.inl 1)
    omega
  omega

/-- `cycleGraph 6` is bipartite (with diameter `3`) and is not a sum basic equilibrium. -/
theorem not_isSumBasicEquilibrium_cycleGraph_six :
    (cycleGraph 6).IsBipartite ∧ ¬IsSumBasicEquilibrium (cycleGraph 6) := by
  have hbip : (cycleGraph 6).IsBipartite := by
    have hvalid : ∀ v w : Fin 6, (cycleGraph 6).Adj v w →
        (⟨v.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
          ⟨w.val % 2, Nat.mod_lt _ (by decide)⟩ := by decide
    exact ⟨Coloring.mk (fun i : Fin 6 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
      fun {v w} hvw ↦ hvalid v w hvw⟩
  refine ⟨hbip, fun hEq ↦ ?_⟩
  have hdiam := hEq.diam_le_two_of_isBipartite hbip
  have hconn6 : (cycleGraph 6).Connected := connected_cycleGraph_add_one (n := 5)
  have hne_top : (cycleGraph 6).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn6
  have hdist3 : 3 ≤ (cycleGraph 6).dist 0 3 := by
    by_contra! hlt
    obtain ⟨p, -, hlen⟩ := hconn6.exists_path_of_dist 0 3
    cases p with
    | @cons _ y _ h0y q =>
      cases q with
      | nil => exact (by decide : ¬(cycleGraph 6).Adj 0 3) h0y
      | @cons _ z _ hyz r =>
        cases r with
        | nil =>
          revert h0y hyz
          fin_cases y <;> decide
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega
  have hle : (cycleGraph 6).dist 0 3 ≤ (cycleGraph 6).diam :=
    (cycleGraph 6).dist_le_diam hne_top
  omega

end ConcreteWitnesses

end Papers.arxiv_2304_12795
