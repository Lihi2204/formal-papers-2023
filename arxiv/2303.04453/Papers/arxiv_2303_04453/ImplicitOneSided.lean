module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453,
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_04453.ImplicitFtp

import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_04453.PartialCovering

/-!
# Implicit Representations for One-Sided $F^1_{t,1}$-Free and $F_{t,1}$-Free Bipartite Classes

This module formalizes Subsection 4.2 (*One-sided forbidden induced bipartite subgraphs*) of Bogdan
Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, and Viktor Zamaraev, *Graph parameters,
implicit representations and factorial properties* (`arXiv:2303.04453`), together with reusable
BFS distance-layer locally $2$-bounded covering lemmas for connected bipartite graphs. All proofs
rely exclusively on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04453.bfsLayerSet`,
  `Papers.arxiv_2303_04453.isLocallyBoundedCovering_bfsLayerSet`,
  `Papers.arxiv_2303_04453.isChainGraph_bfsLayerSet_zero`: reusable BFS distance-layer locally
  $2$-bounded covering of a finite connected bipartite graph from a chosen root vertex.
- `Papers.arxiv_2303_04453.lem_oneSided_f1t1`,
  `Papers.arxiv_2303_04453.lem_oneSided_f1_1t`: Lemma `\label{lem:F1t1}` (`main.tex` lines
  885–906), implicit representation for bipartite graphs with no one-sided copy of $F^1_{t,1}$.
- `Papers.arxiv_2303_04453.thm_oneSided_ft1`,
  `Papers.arxiv_2303_04453.thm_oneSided_f1t`: Theorem `\label{thm:F1t1}` (`main.tex` lines
  909–926), implicit representation for bipartite graphs with no one-sided copy of $F_{t,1}$.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

/-! ### 1. Reusable BFS Distance-Layer Locally $2$-Bounded Coverings -/

section BfsLayerCovering

/-- The `i`-th consecutive BFS distance-layer pair `{z | G.dist v z = i ∨ G.dist v z = i + 1}` in
`G` rooted at `v`, indexed by `i : Fin (Nat.card V)`. -/
def bfsLayerSet {V : Type*} (G : SimpleGraph V) (v : V) (i : Fin (Nat.card V)) : Set V :=
  {z : V | G.dist v z = i.1 ∨ G.dist v z = i.1 + 1}

theorem bfsLayerSet_def {V : Type*} (G : SimpleGraph V) (v : V) (i : Fin (Nat.card V)) :
    bfsLayerSet G v i = {z : V | G.dist v z = i.1 ∨ G.dist v z = i.1 + 1} := by rfl

@[simp, grind =]
theorem mem_bfsLayerSet {V : Type*} {G : SimpleGraph V} {v : V} {i : Fin (Nat.card V)} {z : V} :
    z ∈ bfsLayerSet G v i ↔ G.dist v z = i.1 ∨ G.dist v z = i.1 + 1 := by rfl

/-- In a finite connected graph `G`, every vertex has distance strictly less than `Nat.card V`
from any root `v`. -/
theorem dist_lt_card_of_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (v z : V) : G.dist v z < Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
  have h1 := Walk.length_bypass_le_length pz
  have h2 := G.dist_le pz.bypass
  have h3 := (Walk.bypass_isPath pz).support_nodup.length_le_card
  rw [Walk.length_support, Fintype.card_eq_nat_card] at h3
  omega

/-- In a connected graph `G`, `G.dist v z = 0` holds if and only if `z = v`. -/
theorem dist_eq_zero_iff_eq_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v z : V) : G.dist v z = 0 ↔ z = v := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ G.dist_self⟩
  obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
  exact (Walk.eq_of_length_eq_zero (hpz.trans h0)).symm

/-- For any finite connected bipartite graph `G` and root `v`, the induced subgraphs on
`bfsLayerSet G v i` (`i : Fin (Nat.card V)`) form a locally $2$-bounded covering of `G`. -/
theorem isLocallyBoundedCovering_bfsLayerSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (v : V) :
    IsLocallyBoundedCovering G (bfsLayerSet G v) (fun i ↦ G.induce (bfsLayerSet G v i)) 2 := by
  rw [isLocallyBoundedCovering_def, isGraphCovering_def, isVertexBoundedFamily_iff_of_finite]
  refine ⟨⟨?_, fun x y ↦ ⟨fun hxy ↦ ?_, fun ⟨_, _, _, h⟩ ↦ h⟩⟩, fun z ↦ ?_⟩
  · ext z; simp only [Set.mem_iUnion, mem_bfsLayerSet, Set.mem_univ, iff_true]
    exact ⟨⟨G.dist v z, dist_lt_card_of_connected hconn v z⟩, Or.inl rfl⟩
  · obtain ⟨px, hpx⟩ := (hconn.preconnected v x).exists_walk_length_eq_dist
    obtain ⟨py, hpy⟩ := (hconn.preconnected v y).exists_walk_length_eq_dist
    have hxy_le : G.dist v y ≤ G.dist v x + 1 :=
      (G.dist_le (px.concat hxy)).trans (by simp [hpx])
    have hyx_le : G.dist v x ≤ G.dist v y + 1 :=
      (G.dist_le (py.concat hxy.symm)).trans (by simp [hpy])
    have hne_dist : G.dist v x ≠ G.dist v y := fun heq ↦
      not_adj_of_conn_bip_dist_mod hconn hbip (congrArg (· % 2) heq) hxy
    rcases (by omega : G.dist v y = G.dist v x + 1 ∨ G.dist v x = G.dist v y + 1) with h1 | h2
    · exact ⟨⟨G.dist v x, dist_lt_card_of_connected hconn v x⟩, Or.inl rfl, Or.inr h1, hxy⟩
    · exact ⟨⟨G.dist v y, dist_lt_card_of_connected hconn v y⟩, Or.inr h2, Or.inl rfl, hxy⟩
  · have hlt := dist_lt_card_of_connected hconn v z
    let i₀ : Fin (Nat.card V) := ⟨G.dist v z, hlt⟩
    let i₁ : Fin (Nat.card V) := ⟨G.dist v z - 1, by omega⟩
    have hsub : {i : Fin (Nat.card V) | z ∈ bfsLayerSet G v i} ⊆ {i₀, i₁} := by
      intro i hi
      simp only [Set.mem_ofPred_eq, mem_bfsLayerSet] at hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hi with h0 | h1
      · exact Or.inl (Fin.ext h0.symm)
      · exact Or.inr (Fin.ext (by dsimp [i₁]; omega))
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))

/-- The zeroth BFS layer `bfsLayerSet G v ⟨0, Nat.card_pos⟩` induces a star graph and hence a
chain graph in any connected bipartite graph `G`. -/
theorem isChainGraph_bfsLayerSet_zero {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (v : V) :
    (G.induce (bfsLayerSet G v ⟨0, Nat.card_pos⟩)).IsChainGraph := by
  have heq : bfsLayerSet G v ⟨0, Nat.card_pos⟩ = insert v {z : V | G.dist v z = 1} := by
    ext z; simp [bfsLayerSet, dist_eq_zero_iff_eq_of_connected hconn]
  have hS_ind : G.IsIndepSet {z : V | G.dist v z = 1} := fun x hx y hy _ ↦
    not_adj_of_conn_bip_dist_mod hconn hbip (by
      have h1 : G.dist v x = 1 := hx
      have h2 : G.dist v y = 1 := hy
      rw [h1, h2])
  have hc_not : v ∉ {z : V | G.dist v z = 1} := by simp
  exact heq ▸ isChainGraph_star_subset hS_ind hc_not

end BfsLayerCovering

/-! ### 2. One-Sided $F^1_{t,1}$-Free and $F_{t,1}$-Free Bipartite Graphs -/

section OneSidedFtp

private lemma lem_oneSided_f1t1_of_pos {t : ℕ} (ht : 1 ≤ t) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ IsOneSidedBipartiteFree G (f1tpBipartite t 1)) := by
  refine thm_partial_bip (isHereditaryGraphClass_oneSidedBipartiteFree (f1tpBipartite t 1))
    (fun _ _ _ h ↦ h.isBipartite)
    isHereditaryGraphClass_cliqueOrIndepClass.isGraphClass
    admitsImplicitRepresentation_cliqueOrIndepClass (t - 1)
    fun V _ _ G hG ↦ ?_
  classical
  obtain ⟨U, W, hbip, huniv, hdisj, hfree⟩ :=
    isOneSidedBipartiteFree_iff_exists_betweenParts_free.mp hG
  by_cases hex_edge : ∃ x ∈ U, (G.neighborSet x).Nonempty
  · obtain ⟨x₀, hx₀U, _⟩ := hex_edge
    obtain ⟨u, huF, hu_max⟩ := Finset.exists_max_image (Set.toFinite U).toFinset
      (fun x ↦ (G.neighborSet x).ncard) ⟨x₀, (Set.Finite.mem_toFinset _).mpr hx₀U⟩
    have huU : u ∈ U := (Set.Finite.mem_toFinset _).mp huF
    let V₁ : Set V := G.neighborSet u
    have hV₁_W : V₁ ⊆ W := fun _ hadj ↦ hbip.mem_of_mem_adj huU hadj
    let V₀ : Set V := W \ V₁
    let A : Set V := {x ∈ U | x = u ∨
      ((G.neighborSet x ∩ V₁).Nonempty ∧ (G.neighborSet x ∩ V₀).Nonempty) ∨
      G.neighborSet x = ∅}
    let B₁ : Set V := V₁ ∪ {x ∈ U | x ≠ u ∧ (G.neighborSet x ∩ V₁).Nonempty ∧
      G.neighborSet x ∩ V₀ = ∅}
    let B₂ : Set V := V₀ ∪ {x ∈ U | x ≠ u ∧ G.neighborSet x ∩ V₁ = ∅ ∧
      (G.neighborSet x ∩ V₀).Nonempty}
    have hUW_disj : ∀ {z : V}, z ∈ U → z ∈ W → False :=
      fun hzU hzW ↦ Set.disjoint_left.mp hdisj hzU hzW
    have hnb_U : ∀ {x : V}, x ∈ U → G.neighborSet x =
        (G.neighborSet x ∩ V₁) ∪ (G.neighborSet x ∩ V₀) := fun {x} hxU ↦ by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, mem_neighborSet, V₀, Set.mem_sdiff]
      exact ⟨fun hxz ↦ if hzu : z ∈ V₁ then Or.inl ⟨hxz, hzu⟩
        else Or.inr ⟨hxz, hbip.mem_of_mem_adj hxU hxz, hzu⟩,
        fun h ↦ h.elim And.left And.left⟩
    refine ⟨U, W, A, B₁, B₂, hbip, huniv, ⟨u, huU, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun x ⟨hxU, hxA⟩ hxB₁ ↦ ?_
      rcases hxB₁ with hxV₁ | ⟨_, hne_u, h1, h0⟩
      · exact hUW_disj hxU (hV₁_W hxV₁)
      · rcases hxA with rfl | ⟨_, h0'⟩ | hemp
        · exact hne_u rfl
        · obtain ⟨z, hz⟩ := h0'; rw [h0] at hz; exact hz
        · obtain ⟨z, hz⟩ := h1; rw [hemp] at hz; exact hz.1
    · refine Set.disjoint_left.mpr fun x ⟨hxU, hxA⟩ hxB₂ ↦ ?_
      rcases hxB₂ with hxV₀ | ⟨_, hne_u, h1, h0⟩
      · exact hUW_disj hxU hxV₀.1
      · rcases hxA with rfl | ⟨h1', _⟩ | hemp
        · exact hne_u rfl
        · obtain ⟨z, hz⟩ := h1'; rw [h1] at hz; exact hz
        · obtain ⟨z, hz⟩ := h0; rw [hemp] at hz; exact hz.1
    · refine Set.disjoint_left.mpr fun x hxB₁ hxB₂ ↦ ?_
      rcases hxB₁ with hxV₁ | ⟨hxU, _, h1, _⟩ <;> rcases hxB₂ with hxV₀ | ⟨hxU', _, h1', _⟩
      · exact hxV₀.2 hxV₁
      · exact hUW_disj hxU' (hV₁_W hxV₁)
      · exact hUW_disj hxU hxV₀.1
      · obtain ⟨z, hz⟩ := h1; rw [h1'] at hz; exact hz
    · ext z; simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases (Set.mem_union z U W).mp (huniv ▸ Set.mem_univ z) with hzU | hzW
      · by_cases hzu : z = u
        · exact Or.inl ⟨hzU, Or.inl hzu⟩
        · by_cases h1 : (G.neighborSet z ∩ V₁).Nonempty <;>
            by_cases h0 : (G.neighborSet z ∩ V₀).Nonempty
          · exact Or.inl ⟨hzU, Or.inr (Or.inl ⟨h1, h0⟩)⟩
          · rw [Set.not_nonempty_iff_eq_empty] at h0
            exact Or.inr (Or.inl (Or.inr ⟨hzU, hzu, h1, h0⟩))
          · rw [Set.not_nonempty_iff_eq_empty] at h1
            exact Or.inr (Or.inr (Or.inr ⟨hzU, hzu, h1, h0⟩))
          · rw [Set.not_nonempty_iff_eq_empty] at h1 h0
            have hemp : G.neighborSet z = ∅ := by rw [hnb_U hzU, h1, h0, Set.union_empty]
            exact Or.inl ⟨hzU, Or.inr (Or.inr hemp)⟩
      · by_cases hzV₁ : z ∈ V₁
        · exact Or.inr (Or.inl (Or.inl hzV₁))
        · exact Or.inr (Or.inr (Or.inl ⟨hzW, hzV₁⟩))
    · refine (GraphClass.cliqueOrIndepClass_apply _).mpr (Or.inr ?_)
      ext x y; simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      intro hadj
      rcases hbip.mem_of_adj hadj with ⟨_, hyW⟩ | ⟨hxW, _⟩
      exacts [hUW_disj y.2.1 hyW, hUW_disj x.2.1 hxW]
    · intro x hxB₁ y hyB₂ hadj
      rcases hxB₁ with hxV₁ | ⟨hxU, _, _, hx0⟩ <;> rcases hyB₂ with hyV₀ | ⟨hyU, _, hy1, _⟩
      · exact Set.disjoint_left.mp hbip.symm.disjoint (hV₁_W hxV₁)
          (hbip.symm.mem_of_mem_adj hyV₀.1 hadj.symm)
      · have hmem : x ∈ G.neighborSet y ∩ V₁ := ⟨hadj.symm, hxV₁⟩
        rw [hy1] at hmem; exact hmem
      · have hmem : y ∈ G.neighborSet x ∩ V₀ := ⟨hadj, hyV₀⟩
        rw [hx0] at hmem; exact hmem
      · exact hUW_disj hyU (hbip.mem_of_mem_adj hxU hadj)
    · intro x ⟨hxU, hxA⟩
      simp only [hxU, ↓reduceIte]
      have hB₁W : B₁ ∩ W = V₁ := by
        ext z; simp only [Set.mem_inter_iff, B₁, Set.mem_union]
        exact ⟨fun ⟨h, hzW⟩ ↦ h.elim id fun hU ↦ (hUW_disj hU.1 hzW).elim,
          fun hzV₁ ↦ ⟨Or.inl hzV₁, hV₁_W hzV₁⟩⟩
      have hB₂W : B₂ ∩ W = V₀ := by
        ext z; simp only [Set.mem_inter_iff, B₂, Set.mem_union]
        exact ⟨fun ⟨h, hzW⟩ ↦ h.elim id fun hU ↦ (hUW_disj hU.1 hzW).elim,
          fun hzV₀ ↦ ⟨Or.inl hzV₀, hzV₀.1⟩⟩
      rw [hB₁W, hB₂W]
      rcases hxA with rfl | ⟨⟨w_com, hw_com⟩, ⟨y₀, hy₀⟩⟩ | hemp
      · refine ⟨Or.inr (by simp [V₁]), Or.inl ?_⟩
        have h0 : G.neighborSet x ∩ V₀ = ∅ := by ext z; simp [V₀, V₁]
        simp [h0]
      · have hx_le_u : (G.neighborSet x).ncard ≤ V₁.ncard :=
          hu_max x ((Set.Finite.mem_toFinset _).mpr hxU)
        have hpart_x : (G.neighborSet x ∩ V₁).ncard + (G.neighborSet x ∩ V₀).ncard =
            (G.neighborSet x).ncard := by
          have hdisj_V : Disjoint (G.neighborSet x ∩ V₁) (G.neighborSet x ∩ V₀) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ (h2.2 : _ ∈ W \ V₁).2 h1.2
          conv_rhs => rw [hnb_U hxU]
          exact (Set.ncard_union_eq hdisj_V (Set.toFinite _) (Set.toFinite _)).symm
        have hpart_V₁ := Set.ncard_inter_add_ncard_sdiff_eq_ncard V₁ (G.neighborSet x)
        have hcomm : (V₁ ∩ G.neighborSet x).ncard = (G.neighborSet x ∩ V₁).ncard := by
          rw [Set.inter_comm]
        have hle_10 : (G.neighborSet x ∩ V₀).ncard ≤ (V₁ \ G.neighborSet x).ncard := by omega
        have h10_lt : (V₁ \ G.neighborSet x).ncard ≤ t - 1 := by
          by_contra! hgt
          let S₁₀ := V₁ \ G.neighborSet x
          let e₁₀ : Fin t ↪ S₁₀ :=
            (Fin.castLEEmb ((Nat.card_coe_set_eq S₁₀).symm ▸
              (by dsimp only [S₁₀]; omega : t ≤ S₁₀.ncard))).trans
              (Finite.equivFin S₁₀).symm.toEmbedding
          have hux_ne : u ≠ x := fun h ↦ by subst h; exact hy₀.2.2 hy₀.1
          let topF : Fin 2 → U := fun a ↦ if a = 0 then ⟨u, huU⟩ else ⟨x, hxU⟩
          have htop_inj : Function.Injective topF := fun a₁ a₂ h ↦ by
            have hv : (topF a₁).1 = (topF a₂).1 := congrArg Subtype.val h
            fin_cases a₁ <;> fin_cases a₂ <;> dsimp [topF] at hv <;>
              first | rfl | exact (hux_ne hv).elim | exact (hux_ne hv.symm).elim
          let botF : Fin t ⊕ Fin 1 ⊕ Unit → W := fun
            | .inl i => ⟨(e₁₀ i).1, hV₁_W (e₁₀ i).2.1⟩
            | .inr (.inl _) => ⟨y₀, hy₀.2.1⟩
            | .inr (.inr ()) => ⟨w_com, hV₁_W hw_com.2⟩
          have hbot_inj : Function.Injective botF := by
            rintro b₁ b₂ h
            have hv : (botF b₁).1 = (botF b₂).1 := congrArg Subtype.val h
            rcases b₁ with i₁ | j₁ | ⟨⟩ <;> rcases b₂ with i₂ | j₂ | ⟨⟩ <;> dsimp [botF] at hv
            · exact congrArg Sum.inl (e₁₀.injective (Subtype.ext hv))
            · exact (hy₀.2.2 (hv ▸ (e₁₀ i₁).2.1)).elim
            · exact ((e₁₀ i₁).2.2 (hv.symm ▸ hw_com.1)).elim
            · exact (hy₀.2.2 (hv.symm ▸ (e₁₀ i₂).2.1)).elim
            · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim j₁ j₂)
            · exact (hy₀.2.2 (hv ▸ hw_com.2)).elim
            · exact ((e₁₀ i₂).2.2 (hv ▸ hw_com.1)).elim
            · exact (hy₀.2.2 (hv.symm ▸ hw_com.2)).elim
            · rfl
          refine ((BipartiteGraph.isInducedSubgraphFree_iff _ _).mp hfree).false
            ⟨⟨topF, htop_inj⟩, ⟨botF, hbot_inj⟩, fun {a b} ↦ ?_⟩
          change G.Adj (topF a).1 (botF b).1 ↔ (f1tpBipartite t 1).Adj a b
          fin_cases a <;> rcases b with i | j | ⟨⟩ <;> dsimp [topF, botF]
          · simp only [f1tpBipartite_adj_inl, iff_true]; exact (e₁₀ i).2.1
          · simp only [f1tpBipartite_adj_inr_inl, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one,
              iff_false]; exact hy₀.2.2
          · simp only [f1tpBipartite_adj_inr_inr, iff_true]; exact hw_com.2
          · simp only [f1tpBipartite_adj_inl, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one,
              iff_false]; exact (e₁₀ i).2.2
          · simp only [f1tpBipartite_adj_inr_inl, iff_true]; exact hy₀.1
          · simp only [f1tpBipartite_adj_inr_inr, iff_true]; exact hw_com.1
        exact ⟨Or.inr h10_lt, Or.inl (hle_10.trans h10_lt)⟩
      · exact ⟨Or.inl (by simp [hemp]), Or.inl (by simp [hemp])⟩
  · push Not at hex_edge
    have hbot : G = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]
      intro hadj
      rcases hbip.mem_of_adj hadj with ⟨hxU, _⟩ | ⟨_, hyU⟩
      · exact Set.notMem_empty y (hex_edge x hxU ▸ hadj)
      · exact Set.notMem_empty x (hex_edge y hyU ▸ hadj.symm)
    refine ⟨U, W, Set.univ, ∅, ∅, hbip, huniv, Set.univ_nonempty, Set.disjoint_empty _,
      Set.disjoint_empty _, Set.disjoint_empty _, by simp,
      (GraphClass.cliqueOrIndepClass_apply _).mpr (Or.inr (by ext x y; subst hbot; simp)),
      fun _ hx ↦ hx.elim,
      fun v _ ↦ ⟨Or.inl (by by_cases hv : v ∈ U <;> simp [hv]),
        Or.inl (by by_cases hv : v ∈ U <;> simp [hv])⟩⟩

/-- **Lemma (`\label{lem:F1t1}`, `main.tex` lines 885–906)**: For every `t : ℕ`, the hereditary
class of bipartite graphs containing no one-sided copy of $F^1_{t,1}$ admits an implicit
representation. -/
theorem lem_oneSided_f1t1 (t : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ IsOneSidedBipartiteFree G (f1tpBipartite t 1)) := by
  by_cases ht : 1 ≤ t
  · exact lem_oneSided_f1t1_of_pos ht
  · have ht0 : t = 0 := by omega
    subst ht0
    exact (lem_oneSided_f1t1_of_pos le_rfl).mono fun _ _ hG ↦
      hG.mono_right (f1tpBipartiteEmbeddingOfLe (Nat.zero_le 1) le_rfl)

/-- Symmetric variant of `lem_oneSided_f1t1` for `f1tpBipartite 1 t`. -/
theorem lem_oneSided_f1_1t (t : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ IsOneSidedBipartiteFree G (f1tpBipartite 1 t)) :=
  (lem_oneSided_f1t1 t).mono fun _ _ hG ↦ hG.mono_right (f1tpBipartiteSymmIso 1 t).toEmbedding

private lemma isOneSidedBipartiteFree_toSimpleGraph {A B A₂ B₂ : Type*}
    {K : BipartiteGraph A B} {H : BipartiteGraph A₂ B₂} (hfree : K.IsInducedSubgraphFree H) :
    IsOneSidedBipartiteFree K.toSimpleGraph H := by
  rw [isOneSidedBipartiteFree_iff_exists_betweenParts_free]
  let L : Set (A ⊕ B) := Set.range Sum.inl
  let R : Set (A ⊕ B) := Set.range Sum.inr
  have hdisj : Disjoint L R :=
    Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; cases h)
  have huniv : L ∪ R = Set.univ := by ext x; cases x <;> simp [L, R]
  have hbip : K.toSimpleGraph.IsBipartiteWith L R :=
    ⟨hdisj, fun {x y} hadj ↦ by
      rcases x with a | b <;> rcases y with a' | b'
      · exact (BipartiteGraph.toSimpleGraph_adj_inl_inl K a a' hadj).elim
      · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
      · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
      · exact (BipartiteGraph.toSimpleGraph_adj_inr_inr K b b' hadj).elim⟩
  refine ⟨L, R, hbip, huniv, hdisj, (BipartiteGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  let topF : A₂ → A := fun a₂ ↦ (f.topEmbedding a₂).2.choose
  have htop : ∀ a₂, Sum.inl (topF a₂) = (f.topEmbedding a₂).1 :=
    fun a₂ ↦ (f.topEmbedding a₂).2.choose_spec
  let botF : B₂ → B := fun b₂ ↦ (f.botEmbedding b₂).2.choose
  have hbot : ∀ b₂, Sum.inr (botF b₂) = (f.botEmbedding b₂).1 :=
    fun b₂ ↦ (f.botEmbedding b₂).2.choose_spec
  have htop_inj : Function.Injective topF := fun a₁ a₂ h ↦
    f.topEmbedding.injective (Subtype.ext (by rw [← htop a₁, ← htop a₂, h]))
  have hbot_inj : Function.Injective botF := fun b₁ b₂ h ↦
    f.botEmbedding.injective (Subtype.ext (by rw [← hbot b₁, ← hbot b₂, h]))
  refine ((BipartiteGraph.isInducedSubgraphFree_iff _ _).mp hfree).false
    ⟨⟨topF, htop_inj⟩, ⟨botF, hbot_inj⟩, fun {a₂ b₂} ↦ ?_⟩
  have hm := f.map_rel_iff (a := a₂) (b := b₂)
  change K.toSimpleGraph.Adj (f.topEmbedding a₂).1 (f.botEmbedding b₂).1 ↔ H.Adj a₂ b₂ at hm
  rw [← htop a₂, ← hbot b₂, BipartiteGraph.toSimpleGraph_adj_inl_inr] at hm
  exact hm

private lemma thm_oneSided_ft1_of_pos {t : ℕ} (ht : 1 ≤ t) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ IsOneSidedBipartiteFree G (ftpBipartite t 1)) := by
  have _ := ht
  rw [(isHereditaryGraphClass_oneSidedBipartiteFree
    (ftpBipartite t 1)).admitsImplicitRepresentation_iff_connected]
  let OneF1 : GraphClass := fun ⦃_⦄ K ↦ IsOneSidedBipartiteFree K (f1tpBipartite t 1)
  have hOneF1 : IsGraphClass OneF1 :=
    (isHereditaryGraphClass_oneSidedBipartiteFree (f1tpBipartite t 1)).isGraphClass
  let ChainC : GraphClass := fun ⦃_⦄ H ↦ H.IsChainGraph
  let Z : GraphClass := (ChainC.union (bipartiteComplClass OneF1)).union OneF1
  have hZ : IsGraphClass Z :=
    (isHereditaryGraphClass_chainGraphClass.isGraphClass.union
      (isGraphClass_bipartiteComplClass hOneF1)).union hOneF1
  have hZ_imp : AdmitsImplicitRepresentation Z :=
    (admitsImplicitRepresentation_chainGraphClass.union
      (admitsImplicitRepresentation_bipartiteComplClass hOneF1 (lem_oneSided_f1t1 t))).union
      (lem_oneSided_f1t1 t)
  refine thm_local hZ hZ_imp 2 fun V _ _ G ⟨hG, hconn⟩ ↦ ?_
  classical
  obtain ⟨U, W, hbip, huniv, hdisj, hfree⟩ :=
    isOneSidedBipartiteFree_iff_exists_betweenParts_free.mp hG
  by_cases hW_ne : W.Nonempty
  · obtain ⟨v, hvW⟩ := hW_ne
    have memU_iff : ∀ z : V, z ∈ U ↔ z ∉ W := fun z ↦
      ⟨fun hz ↦ Set.disjoint_left.mp hdisj hz,
       fun hnW ↦ (Set.mem_union z U W |>.mp (huniv ▸ Set.mem_univ z)).resolve_right hnW⟩
    have walk_par : ∀ {a b : V} (p : G.Walk a b), (a ∈ W ↔ b ∈ W) ↔ Even p.length := by
      intro a b p; induction p with
      | nil => simp
      | @cons x y z hxy rest ih =>
        have hflip : x ∈ W ↔ y ∉ W := by
          rcases hbip.mem_of_adj hxy with ⟨hxU, hyW⟩ | ⟨hxW, hyU⟩
          · exact iff_of_false ((memU_iff x).mp hxU) (not_not.mpr hyW)
          · exact iff_of_true hxW ((memU_iff y).mp hyU)
        rw [Walk.length_cons, Nat.even_add_one, ← ih]
        by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases hz : z ∈ W <;> simp_all
    have hparW : ∀ z : V, z ∈ W ↔ G.dist v z % 2 = 0 := fun z ↦ by
      obtain ⟨pz, hpz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
      have h := walk_par pz
      rw [hpz, Nat.even_iff] at h
      exact (iff_true_left hvW).symm.trans h
    have hparU : ∀ z : V, z ∈ U ↔ G.dist v z % 2 = 1 := fun z ↦ by
      rw [memU_iff z, hparW z]; omega
    refine ⟨Fin (Nat.card V), inferInstance, bfsLayerSet G v,
      fun i ↦ G.induce (bfsLayerSet G v i),
      isLocallyBoundedCovering_bfsLayerSet hconn hbip.isBipartite v, fun i ↦ ?_⟩
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ 2 ≤ i.1) with hi0 | hi1 | hi2
    · have hi_eq : i = ⟨0, Nat.card_pos⟩ := Fin.ext hi0
      subst hi_eq
      exact (GraphClass.union_apply _ _ _).mpr
        (Or.inl ((GraphClass.union_apply _ _ _).mpr
          (Or.inl (isChainGraph_bfsLayerSet_zero hconn hbip.isBipartite v))))
    · refine (GraphClass.union_apply _ _ _).mpr
        (Or.inl ((GraphClass.union_apply _ _ _).mpr (Or.inr ?_)))
      let S₁ := bfsLayerSet G v i
      let U₁ : Set S₁ := {z | z.1 ∈ U}
      let W₁ : Set S₁ := {z | z.1 ∈ W}
      have hd₁ : Disjoint U₁ W₁ := hdisj.preimage Subtype.val
      have hbip₁ : (G.induce S₁).IsBipartiteWith U₁ W₁ :=
        ⟨hd₁, fun {_ _} hadj ↦ hbip.mem_of_adj hadj⟩
      have huniv₁ : U₁ ∪ W₁ = Set.univ := by
        rw [show U₁ = Subtype.val ⁻¹' U from rfl, show W₁ = Subtype.val ⁻¹' W from rfl,
          ← Set.preimage_union, huniv, Set.preimage_univ]
      rw [bipartiteComplClass_apply]
      refine ⟨U₁, W₁, hbip₁, huniv₁, isOneSidedBipartiteFree_toSimpleGraph ?_⟩
      rw [BipartiteGraph.isInducedSubgraphFree_iff]
      refine ⟨fun emb ↦ ?_⟩
      let x₀ := emb.topEmbedding 0
      let x₁ := emb.topEmbedding 1
      have hx₀_d1 : G.dist v x₀.1.1 = 1 := by
        rcases x₀.1.2 with h1 | h2
        · exact h1.trans hi1
        · have := (hparU x₀.1.1).mp x₀.2; omega
      have hx₁_d1 : G.dist v x₁.1.1 = 1 := by
        rcases x₁.1.2 with h1 | h2
        · exact h1.trans hi1
        · have := (hparU x₁.1.1).mp x₁.2; omega
      have hw_d2 : ∀ w : W₁, G.dist v w.1.1 = 2 := fun w ↦ by
        rcases w.1.2 with h1 | h2
        · have := (hparW w.1.1).mp w.2; omega
        · omega
      let topF : Fin 2 → U := fun a ↦ if a = 0 then ⟨x₁.1.1, x₁.2⟩ else ⟨x₀.1.1, x₀.2⟩
      have htop_inj : Function.Injective topF := fun a₁ a₂ h ↦ by
        have h01_ne : x₀.1.1 ≠ x₁.1.1 := fun heq ↦ by
          have : emb.topEmbedding 0 = emb.topEmbedding 1 :=
            Subtype.ext (Subtype.ext heq)
          exact absurd (emb.topEmbedding.injective this) (by decide)
        have hv : (topF a₁).1 = (topF a₂).1 := congrArg Subtype.val h
        fin_cases a₁ <;> fin_cases a₂ <;> dsimp [topF] at hv <;>
          first | rfl | exact (h01_ne hv.symm).elim | exact (h01_ne hv).elim
      let botF : Fin t ⊕ Fin 1 ⊕ Bool → W := fun
        | .inl j => ⟨(emb.botEmbedding (.inl j)).1.1, (emb.botEmbedding (.inl j)).2⟩
        | .inr (.inl k) =>
            ⟨(emb.botEmbedding (.inr (.inl k))).1.1, (emb.botEmbedding (.inr (.inl k))).2⟩
        | .inr (.inr true) => ⟨v, hvW⟩
        | .inr (.inr false) =>
            ⟨(emb.botEmbedding (.inr (.inr ()))).1.1, (emb.botEmbedding (.inr (.inr ()))).2⟩
      have hv_ne_w : ∀ w : W₁, w.1.1 ≠ v := fun w hwv ↦ by
        have h := hw_d2 w; rw [hwv, G.dist_self] at h; omega
      have hbot_inj : Function.Injective botF := by
        have lift_eq : ∀ {b₁ b₂ : Fin t ⊕ Fin 1 ⊕ Unit},
            (emb.botEmbedding b₁).1.1 = (emb.botEmbedding b₂).1.1 → b₁ = b₂ :=
          fun h ↦ emb.botEmbedding.injective (Subtype.ext (Subtype.ext h))
        rintro (j₁ | k₁ | (_ | _)) (j₂ | k₂ | (_ | _)) h <;>
          have hv := Subtype.ext_iff.mp h <;> dsimp [botF] at hv
        · exact congrArg Sum.inl (Sum.inl.inj (lift_eq hv))
        · exact absurd (lift_eq hv) (by simp)
        · exact absurd (lift_eq hv) (by simp)
        · exact (hv_ne_w _ hv).elim
        · exact absurd (lift_eq hv) (by simp)
        · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj (lift_eq hv)))
        · exact absurd (lift_eq hv) (by simp)
        · exact (hv_ne_w _ hv).elim
        · exact absurd (lift_eq hv) (by simp)
        · exact absurd (lift_eq hv) (by simp)
        · rfl
        · exact (hv_ne_w _ hv).elim
        · exact (hv_ne_w _ hv.symm).elim
        · exact (hv_ne_w _ hv.symm).elim
        · exact (hv_ne_w _ hv.symm).elim
        · rfl
      refine ((BipartiteGraph.isInducedSubgraphFree_iff _ _).mp hfree).false
        ⟨⟨topF, htop_inj⟩, ⟨botF, hbot_inj⟩, fun {a b} ↦ ?_⟩
      have hrel : ∀ (c : Fin 2) (d : Fin t ⊕ Fin 1 ⊕ Unit),
          ¬ G.Adj (emb.topEmbedding c).1.1 (emb.botEmbedding d).1.1 ↔
            (f1tpBipartite t 1).Adj c d :=
        fun c d ↦ emb.map_rel_iff (a := c) (b := d)
      change G.Adj (topF a).1 (botF b).1 ↔ (ftpBipartite t 1).Adj a b
      fin_cases a <;> rcases b with j | k | (_ | _) <;> dsimp [topF, botF]
      · simp only [ftpBipartite_adj_inl, iff_true]
        by_contra hn; exact absurd ((hrel 1 (.inl j)).mp hn) (by simp)
      · simp only [ftpBipartite_adj_inr_inl, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, iff_false]
        exact (hrel 1 (.inr (.inl k))).mpr (by simp)
      · simp only [ftpBipartite_adj_inr_inr, Bool.false_eq_true, iff_false]
        exact (hrel 1 (.inr (.inr ()))).mpr (by simp)
      · simp only [ftpBipartite_adj_inr_inr, iff_true]
        exact (G.dist_eq_one_iff_adj.mp hx₁_d1).symm
      · simp only [ftpBipartite_adj_inl, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, iff_false]
        exact (hrel 0 (.inl j)).mpr (by simp)
      · simp only [ftpBipartite_adj_inr_inl, iff_true]
        by_contra hn; exact absurd ((hrel 0 (.inr (.inl k))).mp hn) (by simp)
      · simp only [ftpBipartite_adj_inr_inr, Bool.false_eq_true, iff_false]
        exact (hrel 0 (.inr (.inr ()))).mpr (by simp)
      · simp only [ftpBipartite_adj_inr_inr, iff_true]
        exact (G.dist_eq_one_iff_adj.mp hx₀_d1).symm
    · refine (GraphClass.union_apply _ _ _).mpr (Or.inr ?_)
      change IsOneSidedBipartiteFree (G.induce (bfsLayerSet G v i)) (f1tpBipartite t 1)
      rw [isOneSidedBipartiteFree_iff_exists_betweenParts_free]
      let S_i := bfsLayerSet G v i
      let U_i : Set S_i := {z | z.1 ∈ U}
      let W_i : Set S_i := {z | z.1 ∈ W}
      have hd_i : Disjoint U_i W_i := hdisj.preimage Subtype.val
      have hbip_i : (G.induce S_i).IsBipartiteWith U_i W_i :=
        ⟨hd_i, fun {_ _} hadj ↦ hbip.mem_of_adj hadj⟩
      have huniv_i : U_i ∪ W_i = Set.univ := by
        rw [show U_i = Subtype.val ⁻¹' U from rfl, show W_i = Subtype.val ⁻¹' W from rfl,
          ← Set.preimage_union, huniv, Set.preimage_univ]
      refine ⟨U_i, W_i, hbip_i, huniv_i, hd_i,
        (BipartiteGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun emb ↦ ?_⟩⟩
      have hge2 : ∀ z : S_i, 2 ≤ G.dist v z.1 := fun z ↦ by
        rcases z.2 with h1 | h2 <;> omega
      let topF : Fin 2 → U := fun a ↦ ⟨(emb.topEmbedding a).1.1, (emb.topEmbedding a).2⟩
      have htop_inj : Function.Injective topF := fun a₁ a₂ h ↦ by
        have hv : (emb.topEmbedding a₁).1.1 = (emb.topEmbedding a₂).1.1 :=
          congrArg (Subtype.val : U → V) h
        exact emb.topEmbedding.injective (Subtype.ext (Subtype.ext hv))
      let botF : Fin t ⊕ Fin 1 ⊕ Bool → W := fun
        | .inl j => ⟨(emb.botEmbedding (.inl j)).1.1, (emb.botEmbedding (.inl j)).2⟩
        | .inr (.inl k) =>
            ⟨(emb.botEmbedding (.inr (.inl k))).1.1, (emb.botEmbedding (.inr (.inl k))).2⟩
        | .inr (.inr true) =>
            ⟨(emb.botEmbedding (.inr (.inr ()))).1.1, (emb.botEmbedding (.inr (.inr ()))).2⟩
        | .inr (.inr false) => ⟨v, hvW⟩
      have hv_ne_wi : ∀ w : W_i, w.1.1 ≠ v := fun w hwv ↦ by
        have h := hge2 w.1; rw [hwv, G.dist_self] at h; omega
      have hbot_inj : Function.Injective botF := by
        have lift_eq : ∀ {b₁ b₂ : Fin t ⊕ Fin 1 ⊕ Unit},
            (emb.botEmbedding b₁).1.1 = (emb.botEmbedding b₂).1.1 → b₁ = b₂ :=
          fun h ↦ emb.botEmbedding.injective (Subtype.ext (Subtype.ext h))
        rintro (j₁ | k₁ | (_ | _)) (j₂ | k₂ | (_ | _)) h <;>
          have hv := Subtype.ext_iff.mp h <;> dsimp [botF] at hv
        · exact congrArg Sum.inl (Sum.inl.inj (lift_eq hv))
        · exact absurd (lift_eq hv) (by simp)
        · exact (hv_ne_wi _ hv).elim
        · exact absurd (lift_eq hv) (by simp)
        · exact absurd (lift_eq hv) (by simp)
        · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj (lift_eq hv)))
        · exact (hv_ne_wi _ hv).elim
        · exact absurd (lift_eq hv) (by simp)
        · exact (hv_ne_wi _ hv.symm).elim
        · exact (hv_ne_wi _ hv.symm).elim
        · rfl
        · exact (hv_ne_wi _ hv.symm).elim
        · exact absurd (lift_eq hv) (by simp)
        · exact absurd (lift_eq hv) (by simp)
        · exact (hv_ne_wi _ hv).elim
        · rfl
      refine ((BipartiteGraph.isInducedSubgraphFree_iff _ _).mp hfree).false
        ⟨⟨topF, htop_inj⟩, ⟨botF, hbot_inj⟩, fun {a b} ↦ ?_⟩
      have hrel : ∀ (c : Fin 2) (d : Fin t ⊕ Fin 1 ⊕ Unit),
          G.Adj (emb.topEmbedding c).1.1 (emb.botEmbedding d).1.1 ↔
            (f1tpBipartite t 1).Adj c d :=
        fun c d ↦ emb.map_rel_iff (a := c) (b := d)
      change G.Adj (topF a).1 (botF b).1 ↔ (ftpBipartite t 1).Adj a b
      rcases b with j | k | (_ | _) <;> dsimp [topF, botF]
      · exact (hrel a (.inl j)).trans (by simp)
      · exact (hrel a (.inr (.inl k))).trans (by simp)
      · simp only [ftpBipartite_adj_inr_inr, Bool.false_eq_true, iff_false]
        intro hadj
        have hd1 : G.dist v (emb.topEmbedding a).1.1 = 1 := G.dist_eq_one_iff_adj.mpr hadj.symm
        have := hge2 (emb.topEmbedding a).1; omega
      · exact (hrel a (.inr (.inr ()))).trans (by simp)
  · have hbot : G = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]
      intro hadj
      rcases hbip.mem_of_adj hadj with ⟨_, hyW⟩ | ⟨hxW, _⟩
      exacts [hW_ne ⟨y, hyW⟩, hW_ne ⟨x, hxW⟩]
    refine ⟨Unit, inferInstance, fun _ ↦ Set.univ, fun _ ↦ G.induce Set.univ, ?_, fun _ ↦ ?_⟩
    · rw [isLocallyBoundedCovering_def, isGraphCovering_def, isVertexBoundedFamily_iff_of_finite]
      refine ⟨⟨by ext z; simp,
        fun u w ↦ ⟨fun h ↦ ⟨(), trivial, trivial, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩⟩, fun _ ↦ ?_⟩
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
    · refine (GraphClass.union_apply _ _ _).mpr
        (Or.inl ((GraphClass.union_apply _ _ _).mpr (Or.inl ?_)))
      change (G.induce Set.univ).IsChainGraph
      rw [isChainGraph_iff_exists_isNestedBipartition]
      refine ⟨Set.univ, ∅, isNestedBipartition_of_left
        ⟨Set.disjoint_empty _, fun {x y} hadj ↦ ?_⟩ (by simp) fun _ _ _ _ ↦ ?_⟩
      · subst hbot; exact False.elim hadj
      · refine Or.inl fun z hz ↦ ?_; subst hbot; exact hz.elim

/-- **Theorem (`\label{thm:F1t1}`, `main.tex` lines 909–926)**: For every `t : ℕ`, the hereditary
class of bipartite graphs containing no one-sided copy of $F_{t,1}$ admits an implicit
representation. -/
theorem thm_oneSided_ft1 (t : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ IsOneSidedBipartiteFree G (ftpBipartite t 1)) := by
  by_cases ht : 1 ≤ t
  · exact thm_oneSided_ft1_of_pos ht
  · have ht0 : t = 0 := by omega
    subst ht0
    exact (thm_oneSided_ft1_of_pos le_rfl).mono fun _ _ hG ↦
      hG.mono_right (ftpBipartiteEmbeddingOfLe (Nat.zero_le 1) le_rfl)

/-- Symmetric variant of `thm_oneSided_ft1` for `ftpBipartite 1 t`. -/
theorem thm_oneSided_f1t (t : ℕ) :
    AdmitsImplicitRepresentation
      (fun ⦃_⦄ G ↦ IsOneSidedBipartiteFree G (ftpBipartite 1 t)) :=
  (thm_oneSided_ft1 t).mono fun _ _ hG ↦ hG.mono_right (ftpBipartiteSymmIso 1 t).toEmbedding

end OneSidedFtp

end Papers.arxiv_2303_04453
