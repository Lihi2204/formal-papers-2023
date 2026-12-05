module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.CactusBackward
public import PaperLib.Combinatorics.CactusGraph.Recognition

import Mathlib.Tactic.FinCases

/-!
# Cactus Graph Characterization of Topological Non-Degenerateness (Propositions 17–19)

Formalization of the main topological classification from Section 3 (`sec:classes_of_nondeg_graphs`)
of Brandenberg and Stursberg, *Extremal solutions for Network Flow with Differential Constraints --
A Generalization of Spanning Trees* (`arXiv:2308.07396v1`), under standard Lean axioms:

- **Proposition 17 (`thm:cactus_alt_def`)**: equivalence between cactus graphs, graphs avoiding the
  diamond graph as a topological minor, graphs whose `2`-connected induced subgraphs are simple
  cycles, and graphs in which no edge belongs to more than one simple cycle.
- **Theorem 18 (`thm:chord-free_nondeg`)**: a connected loopless antisymmetric directed graph is
  topologically non-degenerate (every elasticity vector `b > 0` and extended-real bounds yield a
  non-degenerate network) if and only if its underlying undirected graph is a cactus.
- **Proposition 19**: linear-time DFS recognition of cactus topologies on finite networks in
  `O(|V| + |E|)` steps via `SimpleGraph.isCactusDFS` and `SimpleGraph.CactusAdjListGraph`, together
  with concrete witnesses on `c3Network` and `wheatstoneNetwork`.

## Main declarations

- `Papers.arxiv_2308_07396.underlyingSimpleGraph_isCactus_tfae`,
  `Papers.arxiv_2308_07396.Network.isCactus_tfae`: Proposition 17 (`thm:cactus_alt_def`).
- `Papers.arxiv_2308_07396.isTopologyNonDegenerate_of_isCactus`,
  `Papers.arxiv_2308_07396.isTopologyNonDegenerate_iff_isCactus`,
  `Papers.arxiv_2308_07396.Network.isTopologyNonDegenerate_iff_isCactus`,
  `Papers.arxiv_2308_07396.Network.isAlphaTreeNonDegenerate_of_isCactus`: Theorem 18
  (`thm:chord-free_nondeg`).
- `Papers.arxiv_2308_07396.c3Network_isCactus`,
  `Papers.arxiv_2308_07396.wheatstone_not_isCactus`: concrete `C_3` and Wheatstone checks.
- `Papers.arxiv_2308_07396.network_isCactus_iff_isCactusDFS_eq_true`,
  `Papers.arxiv_2308_07396.network_isCactusDFS_linear_time`,
  `Papers.arxiv_2308_07396.network_isTopologyNonDegenerate_iff_isCactusDFS_eq_true`:
  Proposition 19 linear-time recognition bridge.

## Source correspondence & formalization notes

Covers `thm:cactus_alt_def` (Prop 17), `thm:chord-free_nondeg` (Thm 18), and Prop 19 from
`Paper-Flows.tex`. None.
-/

public section

namespace Papers.arxiv_2308_07396

/-! ### 7. Alternative Characterizations of Cactus Graphs (Proposition 17, `thm:cactus_alt_def`) -/

section CactusAltDef

/-- Proposition 17 (`thm:cactus_alt_def`): on any finite connected directed graph, being a cactus,
forbidding the diamond graph as a topological minor, having every `2`-connected induced subgraph be
a simple cycle, and having no edge in two simple cycles are all equivalent. -/
theorem underlyingSimpleGraph_isCactus_tfae {V E : Type*} [Finite V] {src dst : E → V}
    (hconn : (underlyingSimpleGraph src dst).Connected) :
    List.TFAE
      [ (underlyingSimpleGraph src dst).IsCactus,
        ¬ SimpleGraph.diamondGraph.IsTopologicalMinor (underlyingSimpleGraph src dst),
        (underlyingSimpleGraph src dst).IsTwoConnectedCactus,
        (underlyingSimpleGraph src dst).HasUniqueEdgeCycles ] :=
  SimpleGraph.isCactus_tfae hconn

/-- Proposition 17 (`thm:cactus_alt_def`) specialized to a network `G : Network V E`. -/
theorem Network.isCactus_tfae {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) :
    List.TFAE
      [ (underlyingSimpleGraph G.src G.dst).IsCactus,
        ¬ SimpleGraph.diamondGraph.IsTopologicalMinor (underlyingSimpleGraph G.src G.dst),
        (underlyingSimpleGraph G.src G.dst).IsTwoConnectedCactus,
        (underlyingSimpleGraph G.src G.dst).HasUniqueEdgeCycles ] :=
  SimpleGraph.isCactus_tfae G.weaklyConnected

end CactusAltDef

/-! ### 8. Forward Direction and Complete Cactus Theorem (Theorem 18, `thm:chord-free_nondeg`) -/

section CactusTheorem

/-- Forward direction of `thm:chord-free_nondeg`: every directed graph whose underlying undirected
graph is a cactus is topologically non-degenerate (for every choice of positive elasticities
`b > 0` and extended-real bounds). -/
theorem isTopologyNonDegenerate_of_isCactus.{u, v} {V : Type u} {E : Type v}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hcac : (underlyingSimpleGraph src dst).IsCactus) :
    IsTopologyNonDegenerate src dst := by
  classical
  suffices h : ∀ (n : ℕ) {V' : Type u} {E' : Type v} [Fintype V'] [Fintype E']
      [DecidableEq V'] [DecidableEq E'] (src' dst' : E' → V'), Fintype.card V' = n →
      (underlyingSimpleGraph src' dst').IsCactus → IsTopologyNonDegenerate src' dst' from
    h (Fintype.card V) src dst rfl hcac
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V' E' _ _ _ _ src' dst' hcard hcac' G hsrc hdst
    let G₀ := underlyingSimpleGraph src' dst'
    have hconn₀ : G₀.Connected := (SimpleGraph.isCactus_iff.mp hcac').1
    by_cases hn : n ≤ 2
    · exact card_le_two_imp_isFixedBoundsNonDegenerate (hcard ▸ hn) G
    · push Not at hn
      by_cases hcut : ∃ vStar : V', G₀.IsCutVertex vStar
      · obtain ⟨vStar, hvStar⟩ := hcut
        obtain ⟨u, w, hu, hw, _, hsep⟩ :=
          SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hvStar
        let V₁ : Finset V' := Finset.univ.filter fun x ↦
          ∃ hx : x ≠ vStar, (G₀.induce ({vStar}ᶜ : Set V')).Reachable ⟨u, hu⟩ ⟨x, hx⟩
        let V₂ : Finset V' := (Finset.univ.erase vStar) \ V₁
        have hu_V₁ : u ∈ V₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, SimpleGraph.Reachable.rfl⟩
        have hw_not_V₁ : w ∉ V₁ := fun hm ↦ by
          obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp hm).2
          have hmem := hsep (p.map (SimpleGraph.Embedding.induce ({vStar}ᶜ : Set V')).toHom)
          have hsupp := SimpleGraph.Walk.support_map (G' := G₀)
            (SimpleGraph.Embedding.induce ({vStar}ᶜ : Set V')).toHom p
          have hmem' : vStar ∈ List.map
              (⇑(SimpleGraph.Embedding.induce ({vStar}ᶜ : Set V')).toHom) p.support :=
            hsupp ▸ hmem
          obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem'
          exact z.2 hz
        have hw_V₂ : w ∈ V₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, hw_not_V₁⟩
        have hv₁ : vStar ∉ V₁ := fun hm ↦ (Finset.mem_filter.mp hm).2.1 rfl
        have hv₂ : vStar ∉ V₂ := fun hm ↦ Finset.notMem_erase vStar _ (Finset.mem_sdiff.mp hm).1
        have hV_disj : Disjoint V₁ V₂ := disjoint_sdiff_self_right
        have hV_univ : insert vStar (V₁ ∪ V₂) = Finset.univ := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hx : x = vStar
          · exact Or.inl hx
          · right
            by_cases hx1 : x ∈ V₁
            · exact Or.inl hx1
            · exact Or.inr (Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, hx1⟩)
        let E₁ : Finset E' := Finset.univ.filter fun e ↦
          src' e ∈ insert vStar V₁ ∧ dst' e ∈ insert vStar V₁
        let E₂ : Finset E' := Finset.univ \ E₁
        have hE_disj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
        have hE_univ : E₁ ∪ E₂ = Finset.univ := by
          ext e
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true, E₂]
          exact em (e ∈ E₁)
        have hnoLoop' : ∀ e : E', src' e ≠ dst' e := fun e ↦ by
          rw [← hsrc, ← hdst]; exact G.noLoop e
        have hadj_V₁_iff : ∀ a b : V', G₀.Adj a b → a ∈ V₁ → b ≠ vStar → b ∈ V₁ :=
          fun a b hab ha hb ↦ by
            obtain ⟨ha', hreach⟩ := (Finset.mem_filter.mp ha).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, hreach.trans ?_⟩
            exact (show (G₀.induce ({vStar}ᶜ : Set V')).Adj ⟨a, ha'⟩ ⟨b, hb⟩ from hab).reachable
        have hE₁ : ∀ e ∈ E₁, src' e ∈ insert vStar V₁ ∧ dst' e ∈ insert vStar V₁ :=
          fun e he ↦ (Finset.mem_filter.mp he).2
        have hE₂ : ∀ e ∈ E₂, src' e ∈ insert vStar V₂ ∧ dst' e ∈ insert vStar V₂ :=
          fun e he ↦ by
            have he1 : e ∉ E₁ := (Finset.mem_sdiff.mp he).2
            have hadj_e : G₀.Adj (src' e) (dst' e) :=
              underlyingSimpleGraph_adj_of_edge (hnoLoop' e)
            have hmem_cov : ∀ z : V', z ∈ insert vStar (V₁ ∪ V₂) :=
              fun z ↦ hV_univ ▸ Finset.mem_univ z
            have hnot1 : ∀ x y : V', G₀.Adj x y → x ∉ insert vStar V₁ → y ∉ V₁ :=
              fun x y hxy hx hy ↦ by
                have hx_ne : x ≠ vStar := fun h ↦ hx (h ▸ Finset.mem_insert_self vStar V₁)
                exact hx (Finset.mem_insert_of_mem (hadj_V₁_iff y x hxy.symm hy hx_ne))
            have h_or : src' e ∉ insert vStar V₁ ∨ dst' e ∉ insert vStar V₁ := by
              by_contra hboth
              push Not at hboth
              exact he1 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hboth⟩)
            rcases h_or with hs_not | hd_not
            · have hs_V₂ : src' e ∈ V₂ := by
                rcases Finset.mem_insert.mp (hmem_cov (src' e)) with h | h
                · exact absurd (h ▸ Finset.mem_insert_self vStar V₁) hs_not
                · rcases Finset.mem_union.mp h with h1 | h2
                  · exact absurd (Finset.mem_insert_of_mem h1) hs_not
                  · exact h2
              have hd_not1 := hnot1 (src' e) (dst' e) hadj_e hs_not
              have hd_V₂ : dst' e ∈ insert vStar V₂ := by
                rcases Finset.mem_insert.mp (hmem_cov (dst' e)) with h | h
                · exact h ▸ Finset.mem_insert_self vStar V₂
                · rcases Finset.mem_union.mp h with h1 | h2
                  · exact absurd h1 hd_not1
                  · exact Finset.mem_insert_of_mem h2
              exact ⟨Finset.mem_insert_of_mem hs_V₂, hd_V₂⟩
            · have hd_V₂ : dst' e ∈ V₂ := by
                rcases Finset.mem_insert.mp (hmem_cov (dst' e)) with h | h
                · exact absurd (h ▸ Finset.mem_insert_self vStar V₁) hd_not
                · rcases Finset.mem_union.mp h with h1 | h2
                  · exact absurd (Finset.mem_insert_of_mem h1) hd_not
                  · exact h2
              have hs_not1 := hnot1 (dst' e) (src' e) hadj_e.symm hd_not
              have hs_V₂ : src' e ∈ insert vStar V₂ := by
                rcases Finset.mem_insert.mp (hmem_cov (src' e)) with h | h
                · exact h ▸ Finset.mem_insert_self vStar V₂
                · rcases Finset.mem_union.mp h with h1 | h2
                  · exact absurd h1 hs_not1
                  · exact Finset.mem_insert_of_mem h2
              exact ⟨hs_V₂, Finset.mem_insert_of_mem hd_V₂⟩
        let src₁ : ↥E₁ → ↥(insert vStar V₁) := fun e ↦ ⟨src' e.1, (hE₁ e.1 e.2).1⟩
        let dst₁ : ↥E₁ → ↥(insert vStar V₁) := fun e ↦ ⟨dst' e.1, (hE₁ e.1 e.2).2⟩
        let src₂ : ↥E₂ → ↥(insert vStar V₂) := fun e ↦ ⟨src' e.1, (hE₂ e.1 e.2).1⟩
        let dst₂ : ↥E₂ → ↥(insert vStar V₂) := fun e ↦ ⟨dst' e.1, (hE₂ e.1 e.2).2⟩
        let S₁ : Set V' := ((insert vStar V₁ : Finset V') : Set V')
        let S₂ : Set V' := ((insert vStar V₂ : Finset V') : Set V')
        have h_eq₁ : underlyingSimpleGraph src₁ dst₁ = G₀.induce S₁ := by
          ext x y
          simp only [underlyingSimpleGraph_adj, SimpleGraph.induce_adj]
          constructor
          · rintro ⟨hne, ⟨e, he⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact ⟨fun h ↦ hne (Subtype.ext h), e,
                Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
            · exact ⟨fun h ↦ hne (Subtype.ext h), e,
                Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
          · rintro ⟨hne, e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have he : e ∈ E₁ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ e, h1 ▸ x.2, h2 ▸ y.2⟩
              exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨e, he⟩,
                Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
            · have he : e ∈ E₁ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ e, h1 ▸ y.2, h2 ▸ x.2⟩
              exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨e, he⟩,
                Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
        have h_eq₂ : underlyingSimpleGraph src₂ dst₂ = G₀.induce S₂ := by
          ext x y
          simp only [underlyingSimpleGraph_adj, SimpleGraph.induce_adj]
          constructor
          · rintro ⟨hne, ⟨e, he⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact ⟨fun h ↦ hne (Subtype.ext h), e,
                Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
            · exact ⟨fun h ↦ hne (Subtype.ext h), e,
                Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
          · rintro ⟨hne, e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have he_not1 : e ∉ E₁ := fun hm ↦ by
                have ⟨hs1, hd1⟩ := hE₁ e hm
                have h_inter : ∀ z ∈ insert vStar V₁, z ∈ insert vStar V₂ → z = vStar :=
                  fun z hz1 hz2 ↦ by
                    rcases Finset.mem_insert.mp hz1 with rfl | hz1'
                    · rfl
                    · rcases Finset.mem_insert.mp hz2 with rfl | hz2'
                      · rfl
                      · exact absurd hz2' (Finset.disjoint_left.mp hV_disj hz1')
                exact hnoLoop' e
                  ((h_inter (src' e) hs1 (h1 ▸ x.2)).trans
                    (h_inter (dst' e) hd1 (h2 ▸ y.2)).symm)
              have he : e ∈ E₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he_not1⟩
              exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨e, he⟩,
                Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
            · have he_not1 : e ∉ E₁ := fun hm ↦ by
                have ⟨hs1, hd1⟩ := hE₁ e hm
                have h_inter : ∀ z ∈ insert vStar V₁, z ∈ insert vStar V₂ → z = vStar :=
                  fun z hz1 hz2 ↦ by
                    rcases Finset.mem_insert.mp hz1 with rfl | hz1'
                    · rfl
                    · rcases Finset.mem_insert.mp hz2 with rfl | hz2'
                      · rfl
                      · exact absurd hz2' (Finset.disjoint_left.mp hV_disj hz1')
                exact hnoLoop' e
                  ((h_inter (src' e) hs1 (h1 ▸ y.2)).trans
                    (h_inter (dst' e) hd1 (h2 ▸ x.2)).symm)
              have he : e ∈ E₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he_not1⟩
              exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨e, he⟩,
                Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
        have hreach_walk : ∀ {a b : V'} (p : G₀.Walk a b), b = vStar →
            (∀ ha₁ : a ∈ V₁, (G₀.induce S₁).Reachable
              ⟨a, Finset.mem_insert_of_mem ha₁⟩ ⟨vStar, Finset.mem_insert_self vStar V₁⟩) ∧
            (∀ ha₂ : a ∈ V₂, (G₀.induce S₂).Reachable
              ⟨a, Finset.mem_insert_of_mem ha₂⟩ ⟨vStar, Finset.mem_insert_self vStar V₂⟩) := by
          intro a b p
          induction p with
          | nil =>
            intro hb
            exact ⟨fun ha ↦ absurd (hb ▸ ha) hv₁, fun ha ↦ absurd (hb ▸ ha) hv₂⟩
          | @cons a m b hadj q ih =>
            intro hb
            obtain ⟨ih1, ih2⟩ := ih hb
            refine ⟨fun ha1 ↦ ?_, fun ha2 ↦ ?_⟩
            · by_cases hm : m = vStar
              · refine ⟨SimpleGraph.Walk.cons ?_ .nil⟩
                change G₀.Adj a vStar
                exact hm ▸ hadj
              · have hm1 : m ∈ V₁ := hadj_V₁_iff a m hadj ha1 hm
                exact (show (G₀.induce S₁).Adj
                    ⟨a, Finset.mem_insert_of_mem ha1⟩
                    ⟨m, Finset.mem_insert_of_mem hm1⟩ from hadj).reachable.trans (ih1 hm1)
            · by_cases hm : m = vStar
              · refine ⟨SimpleGraph.Walk.cons ?_ .nil⟩
                change G₀.Adj a vStar
                exact hm ▸ hadj
              · have ha_ne : a ≠ vStar := fun h ↦ hv₂ (h ▸ ha2)
                have ha_not1 : a ∉ V₁ := Finset.disjoint_right.mp hV_disj ha2
                have hm_not1 : m ∉ V₁ := fun hm1 ↦ ha_not1 (hadj_V₁_iff m a hadj.symm hm1 ha_ne)
                have hm2 : m ∈ V₂ := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩, hm_not1⟩
                exact (show (G₀.induce S₂).Adj
                    ⟨a, Finset.mem_insert_of_mem ha2⟩
                    ⟨m, Finset.mem_insert_of_mem hm2⟩ from hadj).reachable.trans (ih2 hm2)
        have hconn₁' : (G₀.induce S₁).Connected := by
          have : Nonempty ↥S₁ :=
            ⟨⟨vStar, Finset.mem_insert_self vStar V₁⟩⟩
          refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
            ⟨⟨vStar, Finset.mem_insert_self vStar V₁⟩, fun x ↦ ?_⟩
          rcases Finset.mem_insert.mp x.2 with hxv | hx1
          · have hx_eq : x = ⟨vStar, Finset.mem_insert_self vStar V₁⟩ := Subtype.ext hxv
            rw [hx_eq]
          · obtain ⟨p⟩ := hconn₀ x.1 vStar
            exact ((hreach_walk p rfl).1 hx1).symm
        have hconn₂' : (G₀.induce S₂).Connected := by
          have : Nonempty ↥S₂ :=
            ⟨⟨vStar, Finset.mem_insert_self vStar V₂⟩⟩
          refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
            ⟨⟨vStar, Finset.mem_insert_self vStar V₂⟩, fun x ↦ ?_⟩
          rcases Finset.mem_insert.mp x.2 with hxv | hx2
          · have hx_eq : x = ⟨vStar, Finset.mem_insert_self vStar V₂⟩ := Subtype.ext hxv
            rw [hx_eq]
          · obtain ⟨p⟩ := hconn₀ x.1 vStar
            exact ((hreach_walk p rfl).2 hx2).symm
        have hconn₁ : (underlyingSimpleGraph src₁ dst₁).Connected := h_eq₁ ▸ hconn₁'
        have hconn₂ : (underlyingSimpleGraph src₂ dst₂).Connected := h_eq₂ ▸ hconn₂'
        have hcac₁ : (underlyingSimpleGraph src₁ dst₁).IsCactus :=
          h_eq₁ ▸ hcac'.induce_of_connected hconn₁'
        have hcac₂ : (underlyingSimpleGraph src₂ dst₂).IsCactus :=
          h_eq₂ ▸ hcac'.induce_of_connected hconn₂'
        have hcard₁_lt : Fintype.card ↥(insert vStar V₁) < n := by
          rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun heq ↦ ?_⟩)
          have hw_in : w ∈ insert vStar V₁ := heq ▸ Finset.mem_univ w
          rcases Finset.mem_insert.mp hw_in with rfl | hw1
          · exact hw rfl
          · exact hw_not_V₁ hw1
        have hcard₂_lt : Fintype.card ↥(insert vStar V₂) < n := by
          rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun heq ↦ ?_⟩)
          have hu_in : u ∈ insert vStar V₂ := heq ▸ Finset.mem_univ u
          rcases Finset.mem_insert.mp hu_in with rfl | hu2
          · exact hu rfl
          · exact Finset.disjoint_left.mp hV_disj hu_V₁ hu2
        have hnd₁ := ih _ hcard₁_lt src₁ dst₁ rfl hcac₁
        have hnd₂ := ih _ hcard₂_lt src₂ dst₂ rfl hcac₂
        exact isTopologyNonDegenerate_cutVertex src' dst' vStar V₁ V₂ E₁ E₂
          hV_disj hv₁ hv₂ hV_univ hE_disj hE_univ hE₁ hE₂ hconn₁ hconn₂ hnd₁ hnd₂ G hsrc hdst
      · push Not at hcut
        have h3_enat : (3 : ℕ∞) ≤ ENat.card V' := by
          rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, hcard]
          exact Nat.cast_le.mpr hn
        have h2conn : G₀.IsVertexConnected 2 :=
          SimpleGraph.isVertexConnected_two_iff.mpr ⟨h3_enat, hconn₀, hcut⟩
        let isoUniv : G₀.induce Set.univ ≃g G₀ :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have h2conn_univ : (G₀.induce Set.univ).IsVertexConnected 2 :=
          (isoUniv.symm.isVertexConnected_iff).mpr h2conn
        have h2c : G₀.IsTwoConnectedCactus :=
          (SimpleGraph.isCactus_iff_isTwoConnectedCactus hconn₀).mp hcac'
        obtain ⟨m, hm, ⟨isoCyc⟩⟩ :=
          (SimpleGraph.isTwoConnectedCactus_iff G₀).mp h2c Set.univ h2conn_univ
        exact isTopologyNonDegenerate_of_isCycle ⟨m, hm, ⟨isoUniv.symm.trans isoCyc⟩⟩ G hsrc hdst

/-- Theorem 18 (`thm:chord-free_nondeg`): a connected loopless antisymmetric directed graph is
topologically non-degenerate if and only if its underlying simple graph is a cactus. -/
theorem isTopologyNonDegenerate_iff_isCactus {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hnl : ∀ e : E, src e ≠ dst e)
    (ha : ∀ e₁ e₂ : E, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨
      (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂)
    (hconn : (underlyingSimpleGraph src dst).Connected) :
    IsTopologyNonDegenerate src dst ↔ (underlyingSimpleGraph src dst).IsCactus :=
  ⟨fun htop ↦ by
    by_contra hnc
    exact not_isTopologyNonDegenerate_of_not_isCactus hnl ha hconn hnc htop,
   isTopologyNonDegenerate_of_isCactus⟩

/-- Theorem 18 (`thm:chord-free_nondeg`) specialized to the underlying directed graph of a
network `G : Network V E`. -/
theorem Network.isTopologyNonDegenerate_iff_isCactus {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E) :
    IsTopologyNonDegenerate G.src G.dst ↔ (underlyingSimpleGraph G.src G.dst).IsCactus :=
  Papers.arxiv_2308_07396.isTopologyNonDegenerate_iff_isCactus
    G.noLoop G.antiSymm G.weaklyConnected

/-- Any network whose underlying simple graph is a cactus is alpha-tree non-degenerate. -/
theorem Network.isAlphaTreeNonDegenerate_of_isCactus {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V E)
    (hcac : (underlyingSimpleGraph G.src G.dst).IsCactus) : G.IsAlphaTreeNonDegenerate :=
  (isTopologyNonDegenerate_iff_forall_isAlphaTreeNonDegenerate G.src G.dst).mp
    (isTopologyNonDegenerate_of_isCactus hcac) G rfl rfl

/-- Topological non-degenerateness holds iff `diamondGraph` is not a topological minor. -/
theorem isTopologyNonDegenerate_iff_not_isTopologicalMinor_diamondGraph
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hnl : ∀ e : E, src e ≠ dst e)
    (ha : ∀ e₁ e₂ : E, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨
      (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂)
    (hconn : (underlyingSimpleGraph src dst).Connected) :
    IsTopologyNonDegenerate src dst ↔
      ¬ SimpleGraph.diamondGraph.IsTopologicalMinor (underlyingSimpleGraph src dst) :=
  (isTopologyNonDegenerate_iff_isCactus hnl ha hconn).trans
    (SimpleGraph.isCactus_iff_not_isTopologicalMinor_diamondGraph hconn)

/-- Topological non-degenerateness holds iff every `2`-connected induced subgraph is a cycle. -/
theorem isTopologyNonDegenerate_iff_isTwoConnectedCactus
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hnl : ∀ e : E, src e ≠ dst e)
    (ha : ∀ e₁ e₂ : E, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨
      (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂)
    (hconn : (underlyingSimpleGraph src dst).Connected) :
    IsTopologyNonDegenerate src dst ↔ (underlyingSimpleGraph src dst).IsTwoConnectedCactus :=
  (isTopologyNonDegenerate_iff_isCactus hnl ha hconn).trans
    (SimpleGraph.isCactus_iff_isTwoConnectedCactus hconn)

/-- Topological non-degenerateness holds iff no edge belongs to more than one simple cycle. -/
theorem isTopologyNonDegenerate_iff_hasUniqueEdgeCycles
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {src dst : E → V}
    (hnl : ∀ e : E, src e ≠ dst e)
    (ha : ∀ e₁ e₂ : E, (src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨
      (src e₁ = dst e₂ ∧ dst e₁ = src e₂) → e₁ = e₂)
    (hconn : (underlyingSimpleGraph src dst).Connected) :
    IsTopologyNonDegenerate src dst ↔ (underlyingSimpleGraph src dst).HasUniqueEdgeCycles :=
  (isTopologyNonDegenerate_iff_isCactus hnl ha hconn).trans
    (SimpleGraph.isCactus_iff_hasUniqueEdgeCycles hconn)

/-- The `c3Network` topology is a cactus. -/
theorem c3Network_isCactus :
    (underlyingSimpleGraph c3Network.src c3Network.dst).IsCactus := by
  let iso : underlyingSimpleGraph c3Network.src c3Network.dst ≃g SimpleGraph.cycleGraph 3 :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  exact (iso.isCactus_iff).mp (SimpleGraph.isCactus_cycleGraph (by decide))

/-- The Wheatstone diamond topology is not a cactus. -/
theorem wheatstone_not_isCactus :
    ¬ (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).IsCactus := fun h ↦
  not_isTopologyNonDegenerate_wheatstone (isTopologyNonDegenerate_of_isCactus h)

end CactusTheorem

/-! ### 9. Linear-Time DFS Recognition Bridge (Proposition 19) -/

section CactusRecognition

/-- Proposition 19 (correctness): a network on `Fin n` has a cactus underlying graph iff the
linear-time DFS recognizer `SimpleGraph.isCactusDFS` returns `true` on its canonical adjacency-list
representation `SimpleGraph.toCactusAdjListGraph`. -/
theorem network_isCactus_iff_isCactusDFS_eq_true {n m : ℕ} (G : Network (Fin n) (Fin m)) :
    (underlyingSimpleGraph G.src G.dst).IsCactus ↔
      SimpleGraph.isCactusDFS
        (SimpleGraph.toCactusAdjListGraph (underlyingSimpleGraph G.src G.dst)).numVerts
        (SimpleGraph.toCactusAdjListGraph (underlyingSimpleGraph G.src G.dst)).adj = true := by
  let G_adj := SimpleGraph.toCactusAdjListGraph (underlyingSimpleGraph G.src G.dst)
  have hiff := G_adj.isCactusDFS_eq_true_iff
  rw [SimpleGraph.toCactusAdjListGraph_toSimpleGraph] at hiff
  exact hiff.symm

/-- Proposition 19 (direct adjacency-list form): cactus recognition for
`G : Network (Fin n) (Fin m)` agrees with
`SimpleGraph.isCactusDFS n (underlyingSimpleGraph G.src G.dst).toAdjList = true`. -/
theorem network_isCactus_iff_isCactusDFS_toAdjList {n m : ℕ} (G : Network (Fin n) (Fin m)) :
    (underlyingSimpleGraph G.src G.dst).IsCactus ↔
      SimpleGraph.isCactusDFS n (underlyingSimpleGraph G.src G.dst).toAdjList = true :=
  (SimpleGraph.isCactusDFS_eq_true_iff
    (SimpleGraph.isAdjList_toAdjList (underlyingSimpleGraph G.src G.dst))).symm

/-- Proposition 19 (linear-time complexity): `SimpleGraph.isCactusDFSSteps` runs in at most
`3 * (G_adj.inputSize + 1) = O(|V| + |E|)` steps on `toCactusAdjListGraph`. -/
theorem network_isCactusDFS_linear_time {n m : ℕ} (G : Network (Fin n) (Fin m)) :
    let G_adj := SimpleGraph.toCactusAdjListGraph (underlyingSimpleGraph G.src G.dst)
    SimpleGraph.isCactusDFSSteps G_adj.numVerts G_adj.adj ≤ 3 * (G_adj.inputSize + 1) :=
  (SimpleGraph.toCactusAdjListGraph
    (underlyingSimpleGraph G.src G.dst)).isCactusDFSSteps_le_inputSize

/-- Combined decision procedure for Theorem 18 + Proposition 19: topological non-degenerateness of
`G : Network (Fin n) (Fin m)` is decided in linear time by `SimpleGraph.isCactusDFS`. -/
theorem network_isTopologyNonDegenerate_iff_isCactusDFS_eq_true {n m : ℕ}
    (G : Network (Fin n) (Fin m)) :
    IsTopologyNonDegenerate G.src G.dst ↔
      SimpleGraph.isCactusDFS
        (SimpleGraph.toCactusAdjListGraph (underlyingSimpleGraph G.src G.dst)).numVerts
        (SimpleGraph.toCactusAdjListGraph (underlyingSimpleGraph G.src G.dst)).adj = true :=
  G.isTopologyNonDegenerate_iff_isCactus.trans (network_isCactus_iff_isCactusDFS_eq_true G)

/-- Concrete DFS recognition witness on `c3Network` (`true`) and `wheatstoneNetwork` (`false`). -/
theorem dfs_recognition_c3_and_wheatstone :
    SimpleGraph.isCactusDFS 3 (underlyingSimpleGraph c3Network.src c3Network.dst).toAdjList = true ∧
      SimpleGraph.isCactusDFS 4
        (underlyingSimpleGraph wheatstoneNetwork.src wheatstoneNetwork.dst).toAdjList = false := by
  refine ⟨(network_isCactus_iff_isCactusDFS_toAdjList c3Network).mp c3Network_isCactus, ?_⟩
  have hnot : ¬ (underlyingSimpleGraph wheatstoneNetwork.src wheatstoneNetwork.dst).IsCactus :=
    wheatstone_not_isCactus
  cases h : SimpleGraph.isCactusDFS 4
      (underlyingSimpleGraph wheatstoneNetwork.src wheatstoneNetwork.dst).toAdjList
  · rfl
  · exact absurd ((network_isCactus_iff_isCactusDFS_toAdjList wheatstoneNetwork).mpr h) hnot

end CactusRecognition

end Papers.arxiv_2308_07396
