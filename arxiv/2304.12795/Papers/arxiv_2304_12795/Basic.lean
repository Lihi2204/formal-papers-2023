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

public import Papers.arxiv_2304_12795.Defs
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Bridge, Tree, and Complete Bipartite Sum Basic Equilibria

Structural results for Aida Abiad, Carme Alvarez, and Arnau Messegué,
*The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795`), together with the tree theorem
of Alon–Demaine–Hajiaghayi–Leighton, the bridge-degree lemma, and equilibrium stability of
complete bipartite graphs:

- **Bridge and tree results**: `IsSumBasicEquilibrium.degree_eq_one_or_of_isBridge`,
  `IsSumBasicEquilibrium.diam_le_two_and_exists_eq_starGraph_of_isTree`.
- **Complete bipartite equilibrium**: `isSumBasicEquilibrium_completeBipartiteGraph`.
- **Concrete witnesses**: `isSumBasicEquilibrium_starGraph_fin_three`,
  `not_isSumBasicEquilibrium_pathGraph_four`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (Theorem )
and Section 2 (Lemma ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12795

open SimpleGraph

section BridgeAndTree

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_unique_adj_or_of_isBridge [Fintype V]
    (hG : IsSumBasicEquilibrium G) {u₁ u₂ : V} (hbr : G.IsBridge s(u₁, u₂)) :
    (∀ z, G.Adj u₁ z → z = u₂) ∨ (∀ z, G.Adj u₂ z → z = u₁) := by
  classical
  have hadj : G.Adj u₁ u₂ := hG.connected.preconnected.adj_of_isBridge hbr
  have key {a b : V} (hab : G.Adj a b) (hbra : G.IsBridge s(a, b))
      (hcard : (G.edgeSide a b).card ≤ (G.edgeSide b a).card) :
      ∀ z, G.Adj a z → z = b := by
    intro v hav
    by_contra hvb
    have hva : v ≠ a := hav.ne'
    let S₁ := G.bridgeReachSet a b
    let S₂ := G.bridgeReachSet b a
    have hvS₁ : v ∈ S₁ := by
      rw [mem_bridgeReachSet]
      refine Adj.reachable (deleteEdges_adj.mpr ⟨hav, fun he ↦ ?_⟩)
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨_, h⟩ | ⟨h, _⟩
      · exact hvb h
      · exact hab.ne h
    let G' := swapEdge G v a b
    have hconn' : G'.Connected :=
      connected_swapEdge_of_adj_of_ne hG.connected hab (fun h ↦ hvb h.symm)
    have hS₁_bound (z : V) (hz : z ∈ S₁) : (G'.dist v z : ℤ) ≤ (G.dist v z : ℤ) + 1 := by
      obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist v z
      have hp_edges : s(a, b) ∉ p.edges :=
        hbra.notMem_edges_of_isPath_of_mem_bridgeReachSet hp hvS₁ hz
      by_cases hpa : s(v, a) ∈ p.edges
      · cases p with
        | nil => simp at hpa
        | @cons _ y _ hvy q =>
          have hv_notMem_q : v ∉ q.support := by
            have hnd := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hq_avoid : s(v, a) ∉ q.edges := fun he ↦
            hv_notMem_q (q.fst_mem_support_of_mem_edges he)
          have hya : y = a := by
            rw [Walk.edges_cons, List.mem_cons] at hpa
            rcases hpa with he | he
            · rcases Sym2.eq_iff.mp he with ⟨_, hy⟩ | ⟨h1, _⟩
              · exact hy.symm
              · exact (hvy.ne h1).elim
            · exact (hq_avoid he).elim
          subst y
          have hv_b : G'.Adj v b := ⟨fun h ↦ hvb h, Or.inr rfl⟩
          have hb_a : G'.Adj b a := by
            refine ⟨hab.ne', Or.inl ⟨hab.symm, fun heq ↦ ?_⟩⟩
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hvb h.symm
            · exact hab.ne' h
          have hle := dist_le (Walk.cons hv_b (Walk.cons hb_a (walkToSwapEdge q hq_avoid)))
          simp only [Walk.length_cons, length_walkToSwapEdge] at hle
          simp only [Walk.length_cons] at hlen
          omega
      · have hle : G'.dist v z ≤ p.length :=
          (dist_le (walkToSwapEdge (v' := b) p hpa)).trans_eq (length_walkToSwapEdge p hpa)
        omega
    have hS₂_bound (z : V) (hz : z ∈ S₂) : (G'.dist v z : ℤ) ≤ (G.dist v z : ℤ) - 1 := by
      have hbra' : G.IsBridge s(b, a) := by rwa [Sym2.eq_swap]
      have hdist_G := hG.connected.dist_eq_add_one_add_of_isBridge hbra hvS₁ hz
      have hva_dist : G.dist v a = 1 := dist_eq_one_iff_adj.mpr hav.symm
      obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist b z
      have hp_supp : ∀ w ∈ p.support, w ∈ S₂ := fun w hw ↦
        hbra'.mem_bridgeReachSet_of_mem_support_of_isPath hp (G.self_mem_bridgeReachSet b a) hz hw
      have hv_notMem_p : v ∉ p.support := fun hmem ↦
        Set.disjoint_left.mp hbra.disjoint_bridgeReachSet hvS₁ (hp_supp v hmem)
      have hp_avoid : s(v, a) ∉ p.edges := fun he ↦
        hv_notMem_p (p.fst_mem_support_of_mem_edges he)
      have hv_b : G'.Adj v b := ⟨fun h ↦ hvb h, Or.inr rfl⟩
      have hle := dist_le (Walk.cons hv_b (walkToSwapEdge p hp_avoid))
      simp only [Walk.length_cons, length_walkToSwapEdge] at hle
      omega
    have hsum_le := hG.sum_dist_le_swapEdge hav.symm (fun h ↦ hvb h.symm) hab.ne' hconn'
    have hdiff_nonneg :
        ∑ z : V, ((G'.dist v z : ℤ) - (G.dist v z : ℤ)) ≥ 0 := by
      change ∑ z : V, (G.dist v z : ℤ) ≤ ∑ z : V, (G'.dist v z : ℤ) at hsum_le
      rw [Finset.sum_sub_distrib]
      omega
    have hv_side : v ∈ G.edgeSide a b := by
      rw [← Finset.mem_coe, G.coe_edgeSide_eq_bridgeReachSet]
      exact hvS₁
    have hupper (z : V) :
        ((G'.dist v z : ℤ) - (G.dist v z : ℤ)) ≤
          if z = v then 0 else if z ∈ G.edgeSide a b then 1 else -1 := by
      split_ifs with hzv hzS₁
      · subst hzv; simp
      · have hz' : z ∈ S₁ := by
          dsimp only [S₁]
          rw [← G.coe_edgeSide_eq_bridgeReachSet a b]
          exact hzS₁
        have hb := hS₁_bound z hz'
        omega
      · have hz' : z ∈ S₂ :=
          (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbra z).mpr
            (by rwa [← G.coe_edgeSide_eq_bridgeReachSet a b])
        have hb := hS₂_bound z hz'
        omega
    have hsum_upper :
        ∑ z : V, ((G'.dist v z : ℤ) - (G.dist v z : ℤ)) ≤
          ((G.edgeSide a b).card : ℤ) - 1 - ((G.edgeSide b a).card : ℤ) := by
      calc ∑ z : V, ((G'.dist v z : ℤ) - (G.dist v z : ℤ))
          ≤ ∑ z : V, (if z = v then (0 : ℤ) else if z ∈ G.edgeSide a b then 1 else -1) :=
            Finset.sum_le_sum fun z _ ↦ hupper z
        _ = (∑ z ∈ (G.edgeSide a b).erase v, (1 : ℤ)) +
              (∑ z ∈ (G.edgeSide a b)ᶜ, (-1 : ℤ)) := by
            have hpart : (Finset.univ : Finset V) = G.edgeSide a b ∪ (G.edgeSide a b)ᶜ :=
              (Finset.union_compl (G.edgeSide a b)).symm
            rw [hpart, Finset.sum_union disjoint_compl_right]
            congr 1
            · rw [← Finset.add_sum_erase (G.edgeSide a b) _ hv_side]
              simp only [↓reduceIte, zero_add]
              refine Finset.sum_congr rfl fun z hz ↦ ?_
              have hne : z ≠ v := (Finset.mem_erase.mp hz).1
              have hmem : z ∈ G.edgeSide a b := (Finset.mem_erase.mp hz).2
              simp [hne, hmem]
            · refine Finset.sum_congr rfl fun z hz ↦ ?_
              have hnot : z ∉ G.edgeSide a b := Finset.mem_compl.mp hz
              have hne : z ≠ v := fun heq ↦ hnot (heq ▸ hv_side)
              simp [hne, hnot]
        _ = ((G.edgeSide a b).card : ℤ) - 1 - ((G.edgeSide b a).card : ℤ) := by
            have hcompl : (G.edgeSide a b)ᶜ = G.edgeSide b a :=
              hbra.compl_edgeSide hG.connected.preconnected
            rw [Finset.sum_const, Finset.sum_const, Finset.card_erase_of_mem hv_side, hcompl,
              nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one]
            have hpos : 1 ≤ (G.edgeSide a b).card := Finset.card_pos.mpr ⟨v, hv_side⟩
            omega
    omega
  rcases le_total (G.edgeSide u₁ u₂).card (G.edgeSide u₂ u₁).card with hle | hle
  · exact Or.inl (key hadj hbr hle)
  · exact Or.inr (key hadj.symm (by rwa [Sym2.eq_swap]) hle)

/-- **Lemma.** If `s(u₁, u₂)` is a bridge of a sum basic equilibrium graph
`G`, then `G.degree u₁ = 1` or `G.degree u₂ = 1`. -/
theorem IsSumBasicEquilibrium.degree_eq_one_or_of_isBridge [Fintype V] [DecidableRel G.Adj]
    (hG : IsSumBasicEquilibrium G) {u₁ u₂ : V} (hbr : G.IsBridge s(u₁, u₂)) :
    G.degree u₁ = 1 ∨ G.degree u₂ = 1 := by
  have hadj : G.Adj u₁ u₂ := hG.connected.preconnected.adj_of_isBridge hbr
  rcases exists_unique_adj_or_of_isBridge hG hbr with h | h
  · exact Or.inl (degree_eq_one_iff_existsUnique_adj.mpr ⟨u₂, hadj, h⟩)
  · exact Or.inr (degree_eq_one_iff_existsUnique_adj.mpr ⟨u₁, hadj.symm, h⟩)

/-- **Theorem (, Alon–Demaine–Hajiaghayi–Leighton 2013).** Every tree that is
a sum basic equilibrium has diameter at most `2` and is a star graph. -/
theorem IsSumBasicEquilibrium.diam_le_two_and_exists_eq_starGraph_of_isTree [Fintype V]
    (hG : IsSumBasicEquilibrium G) (hT : G.IsTree) :
    G.diam ≤ 2 ∧ ∃ r : V, G = starGraph r := by
  classical
  have : Nonempty V := hG.connected.nonempty
  have hbr_all : ∀ ⦃u v : V⦄, G.Adj u v → G.degree u = 1 ∨ G.degree v = 1 := fun u v huv ↦
    hG.degree_eq_one_or_of_isBridge (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
  have hdiam : G.diam ≤ 2 := by
    by_contra hlt
    obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
    have h2 : 2 < G.dist x y := by omega
    obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist x y
    cases p with
    | nil => simp only [Walk.length_nil] at hlen; omega
    | @cons _ v₁ _ h₀₁ p₁ =>
      cases p₁ with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
      | @cons _ v₂ _ h₁₂ p₂ =>
        cases p₂ with
        | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
        | @cons _ v₃ _ h₂₃ p₃ =>
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, Walk.support_cons,
            List.nodup_cons, List.nodup_cons] at hnd
          have hx_ne_v₂ : x ≠ v₂ := fun heq ↦ hnd.1 (by simp [heq])
          have hv₁_ne_v₃ : v₁ ≠ v₃ := fun heq ↦ hnd.2.1 (by simp [heq])
          have hdeg1 : 2 ≤ G.degree v₁ := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.one_lt_card.mpr ⟨x, (G.mem_neighborFinset v₁ x).mpr h₀₁.symm,
              v₂, (G.mem_neighborFinset v₁ v₂).mpr h₁₂, hx_ne_v₂⟩
          have hdeg2 : 2 ≤ G.degree v₂ := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.one_lt_card.mpr ⟨v₁, (G.mem_neighborFinset v₂ v₁).mpr h₁₂.symm,
              v₃, (G.mem_neighborFinset v₂ v₃).mpr h₂₃, hv₁_ne_v₃⟩
          rcases hbr_all h₁₂ with h1 | h2 <;> omega
  refine ⟨hdiam, ?_⟩
  by_cases hnt : Nontrivial V
  · have hne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG.connected
    by_cases hex : ∃ r : V, 2 ≤ G.degree r
    · obtain ⟨r, hr⟩ := hex
      have huniv : G.IsUniversal r := by
        intro x hxr
        by_contra hnadj
        have hdist_le : G.dist r x ≤ 2 := (G.dist_le_diam hne_top).trans hdiam
        have hdist_pos : 0 < G.dist r x := hG.connected.pos_dist_of_ne hxr
        have hdist_ne1 : G.dist r x ≠ 1 := fun h1 ↦ hnadj (dist_eq_one_iff_adj.mp h1)
        obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist r x
        cases p with
        | nil => simp only [Walk.length_nil] at hlen; omega
        | @cons _ y _ hry p₁ =>
          cases p₁ with
          | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
          | @cons _ z _ hyz p₂ =>
            cases p₂ with
            | nil =>
              have hdegy : 2 ≤ G.degree y := by
                rw [← card_neighborFinset_eq_degree]
                exact Finset.one_lt_card.mpr ⟨r, (G.mem_neighborFinset y r).mpr hry.symm,
                  x, (G.mem_neighborFinset y x).mpr hyz, hxr⟩
              rcases hbr_all hry with hr1 | hy1 <;> omega
            | cons _ _ => simp only [Walk.length_cons] at hlen; omega
      exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three⟩
    · push Not at hex
      obtain ⟨r⟩ := (inferInstance : Nonempty V)
      have huniv : G.IsUniversal r := by
        intro x hxr
        by_contra hnadj
        have hdist_le : G.dist r x ≤ 2 := (G.dist_le_diam hne_top).trans hdiam
        have hdist_pos : 0 < G.dist r x := hG.connected.pos_dist_of_ne hxr
        have hdist_ne1 : G.dist r x ≠ 1 := fun h1 ↦ hnadj (dist_eq_one_iff_adj.mp h1)
        obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist r x
        cases p with
        | nil => simp only [Walk.length_nil] at hlen; omega
        | @cons _ y _ hry p₁ =>
          cases p₁ with
          | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
          | @cons _ z _ hyz p₂ =>
            cases p₂ with
            | nil =>
              have hdegy : 2 ≤ G.degree y := by
                rw [← card_neighborFinset_eq_degree]
                exact Finset.one_lt_card.mpr ⟨r, (G.mem_neighborFinset y r).mpr hry.symm,
                  x, (G.mem_neighborFinset y x).mpr hyz, hxr⟩
              have hy_lt : G.degree y < 2 := hex y
              omega
            | cons _ _ => simp only [Walk.length_cons] at hlen; omega
      exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨r⟩ := (inferInstance : Nonempty V)
    exact ⟨r, Subsingleton.elim _ _⟩

end BridgeAndTree

section CompleteBipartite

private lemma completeBipartiteGraph_half_le {γ δ : Type*} [Fintype γ] [Fintype δ]
    (a₀ : γ) (b₀ : δ) (v' : γ ⊕ δ)
    (hv'u : v' ≠ Sum.inl a₀) (hv'v : v' ≠ Sum.inr b₀) :
    totalEDist (completeBipartiteGraph γ δ) (Sum.inl a₀) ≤
      totalEDist (swapEdge (completeBipartiteGraph γ δ) (Sum.inl a₀) (Sum.inr b₀) v')
        (Sum.inl a₀) := by
  classical
  let G := completeBipartiteGraph γ δ
  let G' := swapEdge G (Sum.inl a₀) (Sum.inr b₀) v'
  have one_le_edist_of_ne' {a b : γ ⊕ δ} (hne : a ≠ b) : (1 : ℕ∞) ≤ G'.edist a b := by
    by_contra! hlt
    cases h : G'.edist a b with
    | top => simp [h] at hlt
    | coe n =>
      have hn0 : n = 0 := by rw [h] at hlt; norm_cast at hlt; omega
      rw [hn0, Nat.cast_zero] at h
      exact hne (edist_eq_zero_iff.mp h)
  have two_le_edist_of_ne_not_adj' {a b : γ ⊕ δ} (hne : a ≠ b) (hnadj : ¬G'.Adj a b) :
      (2 : ℕ∞) ≤ G'.edist a b := by
    by_contra! hlt
    have hne_top : G'.edist a b ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨p, hp⟩ := (edist_ne_top_iff_reachable.mp hne_top).exists_walk_length_eq_edist
    cases p with
    | nil => exact hne rfl
    | cons hadj q =>
      cases q with
      | nil => exact hnadj hadj
      | cons _ _ =>
        simp only [Walk.length_cons] at hp
        have h2 : (2 : ℕ∞) ≤ G'.edist a b := by rw [← hp]; norm_cast; omega
        exact hlt.not_ge h2
  rcases v' with a₁ | b₁
  · have hed_le (z : γ ⊕ δ) (hz₁ : z ≠ Sum.inl a₁) (hz₀ : z ≠ Sum.inr b₀) :
        G.edist (Sum.inl a₀) z ≤ G'.edist (Sum.inl a₀) z := by
      rcases z with a | b
      · by_cases ha₀ : a = a₀
        · subst ha₀; simp
        · calc G.edist (Sum.inl a₀) (Sum.inl a)
              ≤ (Walk.cons (by simp [G] : G.Adj (Sum.inl a₀) (Sum.inr b₀))
                  (Walk.cons (by simp [G] : G.Adj (Sum.inr b₀) (Sum.inl a))
                    Walk.nil)).length := Walk.edist_le _
            _ = 2 := by simp
            _ ≤ G'.edist (Sum.inl a₀) (Sum.inl a) := by
                have hne : Sum.inl a₀ ≠ (Sum.inl a : γ ⊕ δ) := fun h ↦ ha₀ (Sum.inl.inj h).symm
                have hnadj : ¬G'.Adj (Sum.inl a₀) (Sum.inl a) := by
                  intro h
                  rcases (swapEdge_adj.mp h).2 with ⟨hG, _⟩ | heq
                  · simp [G] at hG
                  · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
                    · exact hz₁ h2
                    · exact ha₀ (Sum.inl.inj h2)
                exact two_le_edist_of_ne_not_adj' hne hnadj
      · calc G.edist (Sum.inl a₀) (Sum.inr b) = 1 :=
            edist_eq_one_iff_adj.mpr (by simp [G])
          _ ≤ G'.edist (Sum.inl a₀) (Sum.inr b) :=
            one_le_edist_of_ne' (by simp)
    have hpair :
        G.edist (Sum.inl a₀) (Sum.inl a₁) + G.edist (Sum.inl a₀) (Sum.inr b₀) ≤
          G'.edist (Sum.inl a₀) (Sum.inl a₁) + G'.edist (Sum.inl a₀) (Sum.inr b₀) := by
      have hg1 : G.edist (Sum.inl a₀) (Sum.inl a₁) ≤ 2 := by
        calc G.edist (Sum.inl a₀) (Sum.inl a₁)
            ≤ (Walk.cons (by simp [G] : G.Adj (Sum.inl a₀) (Sum.inr b₀))
                (Walk.cons (by simp [G] : G.Adj (Sum.inr b₀) (Sum.inl a₁))
                  Walk.nil)).length := Walk.edist_le _
          _ = 2 := by simp
      have hg2 : G.edist (Sum.inl a₀) (Sum.inr b₀) = 1 :=
        edist_eq_one_iff_adj.mpr (by simp [G])
      have hg'1 : 1 ≤ G'.edist (Sum.inl a₀) (Sum.inl a₁) :=
        one_le_edist_of_ne' hv'u.symm
      have hg'2 : 2 ≤ G'.edist (Sum.inl a₀) (Sum.inr b₀) :=
        two_le_edist_of_ne_not_adj' (by simp) (by simp [G', G])
      rw [hg2]
      calc G.edist (Sum.inl a₀) (Sum.inl a₁) + 1 ≤ 2 + 1 := add_le_add hg1 le_rfl
        _ = 1 + 2 := rfl
        _ ≤ G'.edist (Sum.inl a₀) (Sum.inl a₁) + G'.edist (Sum.inl a₀) (Sum.inr b₀) :=
          add_le_add hg'1 hg'2
    rw [totalEDist_def, totalEDist_def]
    let S : Finset (γ ⊕ δ) := {Sum.inl a₁, Sum.inr b₀}
    have hne_pair : (Sum.inl a₁ : γ ⊕ δ) ≠ Sum.inr b₀ := by simp
    rw [← Finset.sum_sdiff (Finset.subset_univ S),
      ← Finset.sum_sdiff (Finset.subset_univ S)]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun z hz ↦
        hed_le z (fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _))
          (fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_of_mem (by simp)))
    · simpa [S, Finset.sum_pair hne_pair] using hpair
  · have hb : (Sum.inr b₁ : γ ⊕ δ) ≠ Sum.inr b₀ := hv'v
    have hGadj : G.Adj (Sum.inl a₀) (Sum.inr b₁) := by simp [G]
    have hle : G' ≤ G :=
      le_of_eq_of_le (swapEdge_eq_deleteEdges_of_adj hGadj hb) (deleteEdges_le _)
    rw [totalEDist_def, totalEDist_def]
    exact Finset.sum_le_sum fun z _ ↦ edist_anti hle

/-- Every complete bipartite graph `K_{r,s}` (`r, s ≥ 1`, i.e., `[Nonempty α] [Nonempty β]`) is a
sum basic equilibrium. -/
theorem isSumBasicEquilibrium_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    IsSumBasicEquilibrium (completeBipartiteGraph α β) := by
  classical
  let K := completeBipartiteGraph α β
  have hconn : K.Connected := by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
    obtain ⟨b₀⟩ := (inferInstance : Nonempty β)
    refine (connected_iff_exists_forall_reachable K).mpr ⟨Sum.inl a₀, fun x ↦ ?_⟩
    rcases x with a | b
    · exact (Adj.reachable (by simp [K] : K.Adj (Sum.inl a₀) (Sum.inr b₀))).trans
        (Adj.reachable (by simp [K] : K.Adj (Sum.inr b₀) (Sum.inl a)))
    · exact Adj.reachable (by simp [K] : K.Adj (Sum.inl a₀) (Sum.inr b))
  refine ⟨hconn, fun u v v' huv hv'u hv'v ↦ ?_⟩
  rcases u with a | b <;> rcases v with a' | b'
  · simp [completeBipartiteGraph_adj] at huv
  · exact completeBipartiteGraph_half_le a b' v' hv'u hv'v
  · let e : completeBipartiteGraph β α ≃g completeBipartiteGraph α β :=
      { toEquiv := Equiv.sumComm β α
        map_rel_iff' := fun {x y} ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp }
    have hle := completeBipartiteGraph_half_le b a' (e.symm v')
      (fun h ↦ hv'u (by simpa [e] using congrArg e h))
      (fun h ↦ hv'v (by simpa [e] using congrArg e h))
    have h1 : totalEDist K (Sum.inr b) = totalEDist (completeBipartiteGraph β α) (Sum.inl b) :=
      totalEDist_iso_eq e (Sum.inl b)
    have he_b : e (Sum.inl b) = Sum.inr b := rfl
    have he_a : e (Sum.inr a') = Sum.inl a' := rfl
    have he_v' : e (e.symm v') = v' := e.apply_symm_apply v'
    have h2 : totalEDist (swapEdge K (Sum.inr b) (Sum.inl a') v') (Sum.inr b) =
        totalEDist (swapEdge (completeBipartiteGraph β α) (Sum.inl b) (Sum.inr a') (e.symm v'))
          (Sum.inl b) := by
      conv_lhs => rw [← he_b, ← he_a, ← he_v']
      exact totalEDist_iso_eq (swapEdgeIso e (Sum.inl b) (Sum.inr a') (e.symm v')) (Sum.inl b)
    rw [h1, h2]
    exact hle
  · simp [completeBipartiteGraph_adj] at huv

end CompleteBipartite

section ConcreteWitnesses

/-- `starGraph (0 : Fin 3)` is a sum basic equilibrium. -/
theorem isSumBasicEquilibrium_starGraph_fin_three :
    IsSumBasicEquilibrium (starGraph (0 : Fin 3)) := by
  let e : starGraph (0 : Fin 3) ≃g completeBipartiteGraph Unit (Fin 2) :=
    { toFun := fun x ↦ match x with
        | 0 => Sum.inl ()
        | 1 => Sum.inr 0
        | 2 => Sum.inr 1
      invFun := Sum.elim (fun _ ↦ 0) (fun i ↦ match i with | 0 => 1 | 1 => 2)
      left_inv x := by fin_cases x <;> rfl
      right_inv x := by
        rcases x with ⟨⟩ | i
        · rfl
        · fin_cases i <;> rfl
      map_rel_iff' {x y} := by
        fin_cases x <;> fin_cases y <;> simp [completeBipartiteGraph_adj, starGraph_adj] }
  exact (isSumBasicEquilibrium_iso_iff e).mp isSumBasicEquilibrium_completeBipartiteGraph

/-- `pathGraph 4` is not a sum basic equilibrium (its diameter is `3 > 2`). -/
theorem not_isSumBasicEquilibrium_pathGraph_four :
    ¬IsSumBasicEquilibrium (pathGraph 4) := by
  intro h
  have h12 : (pathGraph 4).IsBridge s(1, 2) :=
    isAcyclic_iff_forall_adj_isBridge.mp (isAcyclic_pathGraph 4) (by decide : (pathGraph 4).Adj 1 2)
  rcases h.degree_eq_one_or_of_isBridge h12 with hdeg | hdeg
  · revert hdeg; decide
  · revert hdeg; decide

end ConcreteWitnesses

end Papers.arxiv_2304_12795
