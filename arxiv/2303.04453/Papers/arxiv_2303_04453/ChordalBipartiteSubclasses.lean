module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, "Graph
   parameters, implicit representations and factorial properties", arXiv:2303.04453 (v1),
   https://arxiv.org/abs/2303.04453v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_04453.FactorialProperties

import Mathlib.Tactic.FinCases

/-!
# Factorial Subclasses of Chordal Bipartite Graphs ($Y$-Free, $Z$-Free, and Subgraphs of $2C_4^+$)

This module completes Subsection 5.2 (*Subclasses of chordal bipartite graphs*) of Bogdan Alecu,
Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, and Viktor Zamaraev, *Graph parameters,
implicit representations and factorial properties* (`arXiv:2303.04453v1`), proving Theorem `thm_Y`,
the maximal-induced-tree `Claim*` (`main.tex` lines 1354–1396), Theorem `thm_Z`, and the
factoriality results for chordal bipartite subclasses excluding any proper induced subgraph of
$2C_4$ or $2C_4^+$.

`thm_Y` and `claim_maximal_tree_Z_free` rely exclusively on standard Lean axioms; `thm_Z` and the
proper-subgraph corollaries additionally use the allowlisted Lozin–Zamaraev forest-free chordal
bipartite speed pillar via `hasAtMostFactorialSpeed_pathFreeChordalBipartite` and `thm_X`.

## Main declarations

- `Papers.arxiv_2303_04453.thm_Y`: Theorem `\label{thm:Y}` (`main.tex` lines 1307–1333),
  factoriality of $Y$-free chordal bipartite graphs.
- `Papers.arxiv_2303_04453.claim_maximal_tree_Z_free`: `Claim*` (`main.tex` lines 1354–1396),
  structural characterization of neighborhoods into a maximal induced tree containing $P_{14}$ in a
  connected $Z$-free chordal bipartite graph.
- `Papers.arxiv_2303_04453.thm_Z`: Theorem `\label{thm:Z}` (`main.tex` lines 1335–1397),
  factoriality of $Z$-free chordal bipartite graphs.
- `Papers.arxiv_2303_04453.hasAtMostFactorialSpeed_proper_subgraph_twoC4_or_twoC4Plus`,
  `Papers.arxiv_2303_04453.isFactorialGraphClass_proper_subgraph_twoC4_or_twoC4Plus`:
  at-most-factorial and two-sided factorial speed for chordal bipartite graphs excluding a proper
  induced subgraph of $2C_4$ or $2C_4^+$ (`main.tex` lines 1196–1200).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04453

open SimpleGraph

/-! ### 1. Theorem `thm_Y` ($Y$-Free Chordal Bipartite Graphs) -/

section TheoremY

private lemma degree_or_symmDiff_of_connected_Y_free {W : Type*} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcb : H.IsChordalBipartite) (hY : H.IsInducedSubgraphFree graphY) :
    (∃ x : W, (H.neighborSet x).ncard ≤ 4) ∨ (∃ x y : W, x ≠ y ∧ H.symmDiffPair x y ≤ 6) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have : Nonempty W := hconn.nonempty
  obtain ⟨v, hv⟩ := hcb.exists_not_isP5Center
  let V₁ : Set W := H.neighborSet v
  by_cases hdeg4 : V₁.ncard ≤ 4
  · exact Or.inl ⟨v, hdeg4⟩
  · by_cases hsame : ∃ a₁ ∈ V₁, ∃ a₂ ∈ V₁, a₁ ≠ a₂ ∧ H.neighborSet a₁ = H.neighborSet a₂
    · obtain ⟨a₁, ha₁, a₂, ha₂, hne12, heqN⟩ := hsame
      have hnadj : ¬ H.Adj a₁ a₂ :=
        not_adj_of_reachable_dist_mod_eq hcb.isBipartite ha₁.reachable ha₂.reachable
          (by rw [H.dist_eq_one_iff_adj.mpr ha₁, H.dist_eq_one_iff_adj.mpr ha₂])
      refine Or.inr ⟨a₁, a₂, hne12, ?_⟩
      rw [H.symmDiffPair_eq_add_ncard_sdiff_of_not_adj hnadj, heqN]; simp
    · push Not at hsame
      have hnest := (IsBipartite.not_isP5Center_iff_nested_neighbors hcb.isBipartite).mp hv
      have hinj_deg : Function.Injective
          (fun x : V₁ ↦ OrderDual.toDual (H.neighborSet x.1).ncard) := fun x y h ↦ by
        have hnc : (H.neighborSet x.1).ncard = (H.neighborSet y.1).ncard := h
        apply Subtype.ext; by_contra hne
        refine hsame x.1 x.2 y.1 y.2 hne ?_
        rcases hnest x.2 y.2 with hsub | hsub
        · exact Set.eq_of_subset_of_ncard_le hsub (by omega)
        · exact (Set.eq_of_subset_of_ncard_le hsub (by omega)).symm
      let lo : LinearOrder V₁ := LinearOrder.lift' _ hinj_deg
      let k := Fintype.card V₁
      have hk_eq : k = V₁.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        exact Fintype.card_of_subtype _ fun _ ↦ Set.mem_toFinset
      have hk5 : 5 ≤ k := by omega
      let aIso : Fin k ≃o V₁ := @Fintype.orderIsoFinOfCardEq V₁ lo _ k rfl
      let a : Fin k → W := fun i ↦ (aIso i).1
      have ha_mem : ∀ i : Fin k, a i ∈ V₁ := fun i ↦ (aIso i).2
      have ha_inj : Function.Injective a := fun i j h ↦ aIso.injective (Subtype.ext h)
      have ha_ssub : ∀ {i j : Fin k}, i < j → H.neighborSet (a j) ⊂ H.neighborSet (a i) := by
        intro i j hij
        have hlt_nc : (H.neighborSet (a j)).ncard < (H.neighborSet (a i)).ncard :=
          aIso.strictMono hij
        rcases hnest (ha_mem i) (ha_mem j) with hsub | hsub
        · exfalso; have := Set.ncard_le_ncard hsub; omega
        · exact ⟨hsub, fun hsub2 ↦ by have := Set.ncard_le_ncard hsub2; omega⟩
      have ha_sub : ∀ {i j : Fin k}, i ≤ j → H.neighborSet (a j) ⊆ H.neighborSet (a i) :=
        fun hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ Set.Subset.rfl) fun h ↦ (ha_ssub h).1
      let i₀ : Fin k := ⟨k - 5, by omega⟩; let i₁ : Fin k := ⟨k - 4, by omega⟩
      let i₂ : Fin k := ⟨k - 3, by omega⟩; let i₃ : Fin k := ⟨k - 2, by omega⟩
      let i₄ : Fin k := ⟨k - 1, by omega⟩
      obtain ⟨b, hb_in, hb_out⟩ := Set.exists_of_ssubset
        (ha_ssub (show i₀ < i₁ by simp [i₀, i₁]; omega))
      obtain ⟨b', hb'_in, hb'_out⟩ := Set.exists_of_ssubset
        (ha_ssub (show i₂ < i₃ by simp [i₂, i₃]; omega))
      have hdist2 : ∀ {z : W} {i j : Fin k}, z ∈ H.neighborSet (a i) →
          z ∉ H.neighborSet (a j) → H.dist v z = 2 := fun {z i j} hzi hzj ↦ by
        have hai : H.Adj v (a i) := ha_mem i
        have haj : H.Adj v (a j) := ha_mem j
        have hza : H.Adj (a i) z := hzi
        have hzv : z ≠ v := fun heq ↦ hzj (heq ▸ haj.symm)
        have hzv_nadj : ¬ H.Adj v z := fun hadj ↦
          not_adj_of_reachable_dist_mod_eq hcb.isBipartite hai.reachable hadj.reachable
            (by rw [H.dist_eq_one_iff_adj.mpr hai, H.dist_eq_one_iff_adj.mpr hadj]) hzi
        have hle2 : H.dist v z ≤ 2 := (H.dist_le (.cons hai (.cons hza .nil))).trans (by simp)
        obtain ⟨wz, hwz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
        have hne0 : H.dist v z ≠ 0 := fun h0 ↦ hzv (Walk.eq_of_length_eq_zero (hwz.trans h0)).symm
        have hne1 : H.dist v z ≠ 1 := fun h1 ↦ hzv_nadj (H.dist_eq_one_iff_adj.mp h1)
        omega
      have hb_d2 : H.dist v b = 2 := hdist2 hb_in hb_out
      have hb'_d2 : H.dist v b' = 2 := hdist2 hb'_in hb'_out
      have hbb'_ne : b ≠ b' := fun heq ↦ hb_out (ha_sub (show i₁ ≤ i₂ by simp [i₁, i₂]; omega)
        (heq ▸ hb'_in))
      let V₃ : Set W := {z : W | H.dist v z = 3}
      have hV₃_le2 : (H.neighborSet b ∩ V₃).ncard ≤ 2 := by
        by_contra hgt
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (n := 3)
          (s := (H.neighborSet b ∩ V₃).toFinset) (by rw [← Set.ncard_eq_toFinset_card']; omega)
        obtain ⟨c₁, c₂, c₃, hc12, hc13, hc23, hTeq⟩ := Finset.card_eq_three.mp hT_card
        have hmemT : ∀ {x : W}, x ∈ ({c₁, c₂, c₃} : Finset W) → x ∈ H.neighborSet b ∩ V₃ :=
          fun hx ↦ Set.mem_toFinset.mp (hT_sub (hTeq ▸ hx))
        have hc₁ : c₁ ∈ H.neighborSet b ∩ V₃ := hmemT (by simp)
        have hc₂ : c₂ ∈ H.neighborSet b ∩ V₃ := hmemT (by simp)
        have hc₃ : c₃ ∈ H.neighborSet b ∩ V₃ := hmemT (by simp)
        let A : Set W := {z : W | H.dist v z % 2 = 0}
        let B : Set W := {z : W | H.dist v z % 2 = 1}
        have hA_ind : ∀ u ∈ A, ∀ w ∈ A, ¬ H.Adj u w :=
          fun u hu w hw ↦ not_adj_of_reachable_dist_mod_eq hcb.isBipartite
            (hconn.preconnected v u) (hconn.preconnected v w) (hu.trans hw.symm)
        have hB_ind : ∀ u ∈ B, ∀ w ∈ B, ¬ H.Adj u w :=
          fun u hu w hw ↦ not_adj_of_reachable_dist_mod_eq hcb.isBipartite
            (hconn.preconnected v u) (hconn.preconnected v w) (hu.trans hw.symm)
        have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hzA hzB ↦ by
          have := hzA.symm.trans hzB; omega
        have hnadj_v_V₃ : ∀ {c : W}, c ∈ V₃ → ¬ H.Adj v c := fun hc hadj ↦ by
          have := H.dist_eq_one_iff_adj.mpr hadj; dsimp [V₃] at hc; omega
        have hne_V₁_V₃ : ∀ (j : Fin k) {c : W}, c ∈ V₃ → a j ≠ c := fun j {c} hc heq ↦ by
          have := H.dist_eq_one_iff_adj.mpr (ha_mem j); subst heq; dsimp [V₃] at hc; omega
        have case_two_adj : ∀ {d₁ d₂ : W}, d₁ ∈ H.neighborSet b ∩ V₃ →
            d₂ ∈ H.neighborSet b ∩ V₃ → d₁ ≠ d₂ → H.Adj b' d₁ → H.Adj b' d₂ → False :=
          fun hd₁ hd₂ hd12 hb'1 hb'2 ↦
            not_isInducedSubgraphFree_graphY_of_bipartite hA_ind hB_ind hAB_disj
              (by dsimp [A]; rw [hb_d2]) (by dsimp [A]; rw [hb'_d2]) (by dsimp [A]; simp)
              (by dsimp [B]; rw [hd₁.2]) (by dsimp [B]; rw [hd₂.2])
              (by dsimp [B]; rw [H.dist_eq_one_iff_adj.mpr (ha_mem i₃)])
              (by dsimp [B]; rw [H.dist_eq_one_iff_adj.mpr (ha_mem i₄)])
              hbb'_ne (fun h ↦ by subst h; simp at hb_d2) (fun h ↦ by subst h; simp at hb'_d2)
              hd12 (hne_V₁_V₃ i₃ hd₁.2).symm (hne_V₁_V₃ i₄ hd₁.2).symm
              (hne_V₁_V₃ i₃ hd₂.2).symm (hne_V₁_V₃ i₄ hd₂.2).symm
              (fun h ↦ by have := ha_inj h; simp [i₃, i₄] at this; omega)
              hd₁.1 hb'1.symm hb'2 hd₂.1.symm (ha_mem i₃).symm (ha_mem i₄)
              (fun h ↦ hb_out (ha_sub (show i₁ ≤ i₃ by simp [i₁, i₃]; omega) h.symm))
              (fun h ↦ hb_out (ha_sub (show i₁ ≤ i₄ by simp [i₁, i₄]; omega) h.symm))
              (fun h ↦ hb'_out h.symm)
              (fun h ↦ hb'_out (ha_sub (show i₃ ≤ i₄ by simp [i₃, i₄]; omega) h.symm))
              (hnadj_v_V₃ hd₁.2) (hnadj_v_V₃ hd₂.2) hY
        have case_two_nadj : ∀ {d₁ d₂ : W}, d₁ ∈ H.neighborSet b ∩ V₃ →
            d₂ ∈ H.neighborSet b ∩ V₃ → d₁ ≠ d₂ → ¬ H.Adj b' d₁ → ¬ H.Adj b' d₂ → False :=
          fun hd₁ hd₂ hd12 hnb'1 hnb'2 ↦
            not_isInducedSubgraphFree_graphY_of_bipartite hA_ind hB_ind hAB_disj
              (by dsimp [A]; simp) (by dsimp [A]; rw [hb'_d2]) (by dsimp [A]; rw [hb_d2])
              (by dsimp [B]; rw [H.dist_eq_one_iff_adj.mpr (ha_mem i₁)])
              (by dsimp [B]; rw [H.dist_eq_one_iff_adj.mpr (ha_mem i₂)])
              (by dsimp [B]; rw [hd₁.2]) (by dsimp [B]; rw [hd₂.2])
              (fun h ↦ by subst h; simp at hb'_d2) (fun h ↦ by subst h; simp at hb_d2) hbb'_ne.symm
              (fun h ↦ by have := ha_inj h; simp [i₁, i₂] at this; omega)
              (hne_V₁_V₃ i₁ hd₁.2) (hne_V₁_V₃ i₁ hd₂.2)
              (hne_V₁_V₃ i₂ hd₁.2) (hne_V₁_V₃ i₂ hd₂.2) hd12
              (ha_mem i₁) (ha_sub (show i₁ ≤ i₂ by simp [i₁, i₂]; omega) hb'_in)
              hb'_in.symm (ha_mem i₂).symm hd₁.1.symm hd₂.1
              (hnadj_v_V₃ hd₁.2) (hnadj_v_V₃ hd₂.2) hnb'1 hnb'2
              (fun h ↦ hb_out h.symm)
              (fun h ↦ hb_out (ha_sub (show i₁ ≤ i₂ by simp [i₁, i₂]; omega) h.symm)) hY
        by_cases h1 : H.Adj b' c₁ <;> by_cases h2 : H.Adj b' c₂ <;> by_cases h3 : H.Adj b' c₃
        · exact case_two_adj hc₁ hc₂ hc12 h1 h2
        · exact case_two_adj hc₁ hc₂ hc12 h1 h2
        · exact case_two_adj hc₁ hc₃ hc13 h1 h3
        · exact case_two_nadj hc₂ hc₃ hc23 h2 h3
        · exact case_two_adj hc₂ hc₃ hc23 h2 h3
        · exact case_two_nadj hc₁ hc₃ hc13 h1 h3
        · exact case_two_nadj hc₁ hc₂ hc12 h1 h2
        · exact case_two_nadj hc₁ hc₂ hc12 h1 h2
      have hvb_ne : v ≠ b := fun h ↦ by subst h; simp at hb_d2
      have hvb_nadj : ¬ H.Adj v b := fun hadj ↦ by
        have := H.dist_eq_one_iff_adj.mpr hadj; omega
      refine Or.inr ⟨v, b, hvb_ne, ?_⟩
      rw [H.symmDiffPair_eq_add_ncard_sdiff_of_not_adj hvb_nadj]
      have hsdiff1 : (H.neighborSet v \ H.neighborSet b).ncard ≤ 4 := by
        have hsub1 : H.neighborSet v \ H.neighborSet b ⊆ ({a i₁, a i₂, a i₃, a i₄} : Set W) := by
          rintro z ⟨hzV₁, hzn⟩
          let idx : Fin k := aIso.symm ⟨z, hzV₁⟩
          have hz_eq : a idx = z := congrArg Subtype.val (aIso.apply_symm_apply ⟨z, hzV₁⟩)
          have hge : k - 4 ≤ idx.val := by
            by_contra hlt
            have hle_i₀ : idx ≤ i₀ := Fin.le_def.mpr (by dsimp [i₀]; omega)
            exact hzn (hz_eq ▸ (ha_sub hle_i₀ hb_in).symm)
          rcases (by have := idx.2; omega :
            idx.val = k - 4 ∨ idx.val = k - 3 ∨ idx.val = k - 2 ∨ idx.val = k - 1) with
            h | h | h | h
          · simp [← hz_eq, show idx = i₁ from Fin.ext h]
          · simp [← hz_eq, show idx = i₂ from Fin.ext h]
          · simp [← hz_eq, show idx = i₃ from Fin.ext h]
          · simp [← hz_eq, show idx = i₄ from Fin.ext h]
        exact (Set.ncard_le_ncard hsub1).trans <|
          (Set.ncard_insert_le _ _).trans <| Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans <| Nat.add_le_add_right
              ((Set.ncard_insert_le _ _).trans (by simp)) 1) 1
      have hsdiff2 : (H.neighborSet b \ H.neighborSet v).ncard ≤ 2 := by
        refine (Set.ncard_le_ncard ?_).trans hV₃_le2
        rintro z ⟨hbz, hnvz⟩
        have hbz' : H.Adj b z := hbz
        refine ⟨hbz', ?_⟩
        obtain ⟨wb, hwb⟩ := (hconn.preconnected v b).exists_walk_length_eq_dist
        have hle3 : H.dist v z ≤ 3 :=
          (H.dist_le (wb.concat hbz')).trans (by simp [hwb, hb_d2])
        have hge1 : 1 ≤ H.dist v z := by
          by_contra h0; obtain ⟨wz, hwz⟩ := (hconn.preconnected v z).exists_walk_length_eq_dist
          have heq := (Walk.eq_of_length_eq_zero (hwz.trans (by omega))).symm
          subst heq; exact hvb_nadj hbz'.symm
        have hne1 : H.dist v z ≠ 1 := fun h1 ↦ hnvz (H.dist_eq_one_iff_adj.mp h1)
        have hne2 : H.dist v z ≠ 2 := fun h2 ↦
          not_adj_of_reachable_dist_mod_eq hcb.isBipartite
            (hconn.preconnected v b) (hconn.preconnected v z) (by rw [hb_d2, h2]) hbz'
        dsimp [V₃]; omega
      omega

/-- **Factoriality of $Y$-free chordal bipartite graphs**: the class of $Y$-free chordal
bipartite graphs is a factorial graph class. -/
theorem thm_Y :
    IsFactorialGraphClass (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree graphY) := by
  classical
  rw [isFactorialGraphClass_iff]
  refine ⟨?_, hasAtLeastFactorialSpeed_chainGraphClass.mono fun _ _ hG ↦
    ⟨IsChainGraph.isChordalBipartite hG, IsChainGraph.isInducedSubgraphFree_graphY hG⟩⟩
  refine hasAtMostFactorialSpeed_of_degree_or_symmDiff_elimination
    isHereditaryGraphClass_cliqueOrIndepClass.isGraphClass
    hasAtMostFactorialSpeed_cliqueOrIndepClass 4 6 fun n G ⟨hcb, hY⟩ S hS2 ↦ ?_
  let H := G.induce S
  by_cases hiso : ∃ x : S, H.neighborSet x = ∅
  · obtain ⟨x, hx⟩ := hiso; exact Or.inr (Or.inl ⟨x, by rw [hx]; simp⟩)
  · push Not at hiso
    have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let x₀ : S := ⟨hS_ne.some, hS_ne.some_mem⟩
    let C₀ := H.connectedComponentMk x₀
    let C : Set S := C₀.supp
    let K := H.induce C
    rcases degree_or_symmDiff_of_connected_Y_free C₀.connected_toSimpleGraph
        ((hcb.induce S).induce C) ((hY.induce S).induce C) with
      ⟨u, hu_deg⟩ | ⟨u, w, huw_ne, huw_sd⟩
    · refine Or.inr (Or.inl ⟨u.1, ?_⟩)
      have himg : Subtype.val '' K.neighborSet u = H.neighborSet u.1 := by
        ext z; simp only [Set.mem_image]
        refine ⟨?_, fun h ↦ ?_⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
        · have hzC : z ∈ C := (C₀.mem_supp_iff z).mpr
            ((C₀.mem_supp_iff u.1).mp u.2 ▸
              ConnectedComponent.sound (Adj.reachable (G := H) h.symm))
          exact ⟨⟨z, hzC⟩, h, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]; exact hu_deg
    · refine Or.inr (Or.inr ⟨u.1, w.1, fun h ↦ huw_ne (Subtype.ext h), ?_⟩)
      rwa [← symmDiffPair_induce_connectedComponent C₀ u w]

end TheoremY

/-! ### 2. Maximal Induced Tree Claim and Theorem `thm_Z` ($Z$-Free Chordal Bipartite Graphs) -/

section TheoremZ

private lemma tree_path_length_eq_dist {α : Type*} {G : SimpleGraph α} (hT : G.IsTree)
    {u v : α} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hq_len⟩ := (hT.connected.preconnected u v).exists_path_of_dist
  exact ((hT.existsUnique_path u v).unique hp hq) ▸ hq_len

private lemma tree_path_adj_getVert_iff {α : Type*} {G : SimpleGraph α} (hT : G.IsTree)
    {u v : α} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  have hcl := isChordless_of_length_eq_dist (tree_path_length_eq_dist hT hp)
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk, heq⟩ := p.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj)
    have hinj : ∀ {a b : ℕ}, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b :=
      fun {a b} ha hb hab ↦ by
        rw [p.getVert_eq_support_getElem ha, p.getVert_eq_support_getElem hb] at hab
        exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp hab
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by have := hinj (by omega) hi h1; have := hinj (by omega) hj h2; omega)
    · exact Or.inr (by have := hinj (by omega) hj h1; have := hinj (by omega) hi h2; omega)
  · rcases h with rfl | rfl
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

private lemma tree_path_getVert_inj {α : Type*} {G : SimpleGraph α}
    {u v : α} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

private lemma walk_support_eq_cons {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α} (w : G.Walk a b), w.support = w.getVert 0 :: w.support.tail
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma tree_path_subwalk_isPath {α : Type*} {G : SimpleGraph α}
    {u v : α} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ s : G.Walk (p.getVert i) (p.getVert j),
      s.IsPath ∧ s.length = j - i ∧
      (∀ k : ℕ, k ≤ j - i → s.getVert k = p.getVert (i + k)) ∧
      (∀ z ∈ s.support, z ∈ p.support) := by
  let s : G.Walk (p.getVert i) (p.getVert j) :=
    ((p.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hij])
  have hs_len : s.length = j - i := by
    rw [Walk.length_copy, Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega)]
  have hs_get : ∀ k : ℕ, k ≤ j - i → s.getVert k = p.getVert (i + k) := fun k hk ↦ by
    simp only [s, Walk.getVert_copy]
    rw [(p.drop i).take_getVert (j - i) k, Nat.min_eq_right hk, Walk.drop_getVert]
  have hs_path : s.IsPath := by
    rw [Walk.isPath_def, List.nodup_iff_injective_get]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [List.get_eq_getElem] at hab
    rw [Walk.length_support, hs_len] at ha hb
    rw [← s.getVert_eq_support_getElem (by omega), ← s.getVert_eq_support_getElem (by omega),
      hs_get a (by omega), hs_get b (by omega)] at hab
    have := tree_path_getVert_inj hp (by omega) (by omega) hab
    exact Fin.ext (by dsimp; omega)
  exact ⟨s, hs_path, hs_len, hs_get, fun z hz ↦ by
    obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [hs_len] at hr; rw [hs_get r hr]
    exact p.getVert_mem_support (i + r)⟩

private lemma isTree_insert_pendant {W : Type*} {K : SimpleGraph W} {T : Set W}
    (hT : (K.induce T).IsTree) {x w₀ : W} (hxT : x ∉ T) (hw₀T : w₀ ∈ T)
    (hxw₀ : K.Adj x w₀) (huniq : ∀ z ∈ T, K.Adj x z → z = w₀) :
    (K.induce (insert x T)).IsTree := by
  classical
  let T' : Set W := insert x T
  let x' : T' := ⟨x, Or.inl rfl⟩
  let w₀' : T' := ⟨w₀, Or.inr hw₀T⟩
  let incl : K.induce T ↪g K.induce T' :=
    ⟨⟨fun z ↦ ⟨z.1, Or.inr z.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  have hconn : (K.induce T').Connected := by
    have hr : ∀ y : T', (K.induce T').Reachable y w₀' := by
      rintro ⟨y, rfl | hyT⟩
      · exact Adj.reachable (G := K.induce T') hxw₀
      · obtain ⟨p⟩ := hT.connected.preconnected ⟨y, hyT⟩ ⟨w₀, hw₀T⟩
        exact (p.map incl.toHom).reachable
    exact ⟨fun y₁ y₂ ↦ (hr y₁).trans (hr y₂).symm⟩
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  by_cases hx_mem : x' ∈ c.support
  · have hc' : (c.rotate x' hx_mem).IsCycle := hc.rotate hx_mem
    have hlen3 : 3 ≤ (c.rotate x' hx_mem).length := hc'.three_le_length
    rcases hc'_eq : c.rotate x' hx_mem with _ | @⟨_, b, _, hxb, rest⟩
    · rw [hc'_eq] at hlen3; simp at hlen3
    rw [hc'_eq] at hc' hlen3
    have hd_adj : (K.induce T').Adj (rest.getVert (rest.length - 1)) x' := by
      have h := rest.adj_getVert_succ (i := rest.length - 1) (by simp at hlen3; omega)
      rwa [show rest.length - 1 + 1 = rest.length by simp at hlen3; omega,
        Walk.getVert_length] at h
    have hbT : b.1 ∈ T := b.2.resolve_left (K.ne_of_adj hxb).symm
    have hdT : (rest.getVert (rest.length - 1)).1 ∈ T :=
      (rest.getVert (rest.length - 1)).2.resolve_left (K.ne_of_adj hd_adj)
    have hbw : b = w₀' := Subtype.ext (huniq b.1 hbT hxb)
    have hdw : rest.getVert (rest.length - 1) = w₀' := Subtype.ext (huniq _ hdT hd_adj.symm)
    have hbd : b = rest.getVert (rest.length - 1) := hbw.trans hdw.symm
    have hnd : rest.support.Nodup := by
      simpa [Walk.support_cons, List.tail_cons] using hc'.support_nodup
    have h0 : rest.getVert 0 = b := Walk.getVert_zero rest
    have h0d : rest.getVert 0 = rest.getVert (rest.length - 1) := h0.trans hbd
    rw [rest.getVert_eq_support_getElem (Nat.zero_le _),
      rest.getVert_eq_support_getElem (by omega)] at h0d
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp h0d
    simp at hlen3; omega
  · let embT' : K.induce T' ↪g K := Embedding.induce T'
    let cK := c.map embT'.toHom
    have hcK_cyc : cK.IsCycle := hc.map embT'.injective
    have hsub : ∀ z ∈ cK.support, z ∈ T := by
      intro z hz
      dsimp only [cK] at hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact y.2.resolve_left fun hyx ↦ hx_mem ((Subtype.ext hyx : y = x') ▸ hy)
    exact hT.isAcyclic (cK.induce T hsub)
      (Walk.IsCycle.of_map (by rw [Walk.map_induce]; exact hcK_cyc))

private lemma claim_white_side {W : Type*} [Finite W] {K : SimpleGraph W}
    (hcb : K.IsChordalBipartite) (hZ : K.IsInducedSubgraphFree graphZ)
    {U V_part T : Set W} (hbip : K.IsBipartiteWith U V_part) (huniv : U ∪ V_part = Set.univ)
    (hT_tree : (K.induce T).IsTree)
    (hT_max : ∀ w : W, w ∉ T → ¬ (K.induce (insert w T)).IsTree)
    (hT_P14 : ¬ (K.induce T).IsInducedSubgraphFree (pathGraph 14))
    {x : W} (hxT : x ∉ T) (hxV : x ∈ V_part) (hne : (K.neighborSet x ∩ T).Nonempty) :
    T ∩ U ⊆ K.neighborSet x ∩ T := by
  classical
  let KT := K.induce T
  let _ : Fintype T := Fintype.ofFinite T
  let D : Set W := K.neighborSet x ∩ T
  have hD_sub_U : D ⊆ U := fun z hz ↦ hbip.symm.mem_of_mem_adj hxV hz.1
  have hU_ind : ∀ u ∈ U, ∀ w ∈ U, ¬ K.Adj u w := fun u hu w hw hadj ↦
    Set.disjoint_left.mp hbip.disjoint hw (hbip.mem_of_mem_adj hu hadj)
  have hV_ind : ∀ u ∈ V_part, ∀ w ∈ V_part, ¬ K.Adj u w := fun u hu w hw hadj ↦
    Set.disjoint_left.mp hbip.symm.disjoint hw (hbip.symm.mem_of_mem_adj hu hadj)
  have memV_iff : ∀ z : W, z ∈ V_part ↔ z ∉ U := fun z ↦
    ⟨fun hz ↦ Set.disjoint_right.mp hbip.disjoint hz,
     fun hnU ↦ (Set.mem_union z U V_part |>.mp (huniv ▸ Set.mem_univ z)).resolve_left hnU⟩
  let tPath : ∀ a b : T, KT.Walk a b := fun a b ↦ (hT_tree.existsUnique_path a b).choose
  have htPath_isPath : ∀ a b : T, (tPath a b).IsPath :=
    fun a b ↦ (hT_tree.existsUnique_path a b).choose_spec.1
  have htPath_len : ∀ a b : T, (tPath a b).length = KT.dist a b :=
    fun a b ↦ tree_path_length_eq_dist hT_tree (htPath_isPath a b)
  have walk_parity : ∀ {a b : T} (p : KT.Walk a b), (a.1 ∈ U ↔ b.1 ∈ U) ↔ Even p.length := by
    intro a b p; induction p with
    | nil => simp
    | @cons u' v' w' hab rest ih =>
      have hflip : u'.1 ∈ U ↔ v'.1 ∉ U := by
        rcases hbip.mem_of_adj hab with ⟨huU, hvV⟩ | ⟨huV, hvU⟩
        · exact iff_of_true huU ((memV_iff v'.1).mp hvV)
        · exact iff_of_false ((memV_iff u'.1).mp huV) (not_not.mpr hvU)
      rw [Walk.length_cons, Nat.even_add_one, ← ih]; tauto
  have dist_parity : ∀ a b : T, (a.1 ∈ U ↔ b.1 ∈ U) ↔ Even (KT.dist a b) :=
    fun a b ↦ htPath_len a b ▸ walk_parity (tPath a b)
  -- Step i: |D| ≥ 2
  have hD_ge2 : 2 ≤ D.ncard := by
    by_contra hlt
    obtain ⟨w₀, hw₀D⟩ := hne
    have hD1 : D.ncard = 1 :=
      le_antisymm (by omega) ((Set.ncard_pos (Set.toFinite D)).mpr ⟨w₀, hw₀D⟩)
    obtain ⟨w₁, hw₁_eq⟩ := Set.ncard_eq_one.mp hD1
    have hw₁D : w₁ ∈ D := hw₁_eq ▸ Set.mem_singleton w₁
    exact hT_max x hxT (isTree_insert_pendant hT_tree hxT hw₁D.2 hw₁D.1
      fun z hzT hxz ↦ Set.mem_singleton_iff.mp (hw₁_eq ▸ (⟨hxz, hzT⟩ : z ∈ D)))
  -- Step ii: White convexity along paths in KT
  have step_ii : ∀ (a b : T), a.1 ∈ D → b.1 ∈ D →
      ∀ k : ℕ, k ≤ (tPath a b).length → ((tPath a b).getVert k).1 ∈ U →
        ((tPath a b).getVert k).1 ∈ D := by
    intro a b haD hbD k hk hkU
    by_contra hk_notD
    let p := tPath a b
    have hp : p.IsPath := htPath_isPath a b
    have hk_gt0 : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0, Walk.getVert_zero] at hk_notD; exact hk_notD haD
    have hk_ltm : k < p.length := by
      by_contra hge; have hkm : k = p.length := by dsimp only [p] at *; omega
      rw [hkm, Walk.getVert_length] at hk_notD; exact hk_notD hbD
    let Lset : Finset ℕ := (Finset.range k).filter fun i ↦ (p.getVert i).1 ∈ D
    have h0L : 0 ∈ Lset := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hk_gt0, by rw [Walk.getVert_zero]; exact haD⟩
    let i₁ : ℕ := Lset.max' ⟨0, h0L⟩
    have hi₁_mem := Finset.mem_filter.mp (Finset.max'_mem Lset ⟨0, h0L⟩)
    have hi₁_lt : i₁ < k := Finset.mem_range.mp hi₁_mem.1
    have hi₁_D : (p.getVert i₁).1 ∈ D := hi₁_mem.2
    let Rset : Finset ℕ := (Finset.Icc (k + 1) p.length).filter fun j ↦ (p.getVert j).1 ∈ D
    have hmR : p.length ∈ Rset := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [Walk.getVert_length]; exact hbD⟩
    let i₂ : ℕ := Rset.min' ⟨p.length, hmR⟩
    have hi₂_mem := Finset.mem_filter.mp (Finset.min'_mem Rset ⟨p.length, hmR⟩)
    have hi₂_bounds := Finset.mem_Icc.mp hi₂_mem.1
    have hi₂_D : (p.getVert i₂).1 ∈ D := hi₂_mem.2
    have hpar_idx : ∀ j ≤ p.length, ((p.getVert j).1 ∈ U ↔ Even j) := fun j hj ↦ by
      obtain ⟨s, hs_path, hs_len, _, _⟩ := tree_path_subwalk_isPath hp (Nat.zero_le j) hj
      have h := walk_parity s
      rw [hs_len, Nat.sub_zero, Walk.getVert_zero] at h
      exact (iff_true_left (hD_sub_U haD)).symm.trans h
    have hi₁_even : Even i₁ := (hpar_idx i₁ (by dsimp only [p] at *; omega)).mp (hD_sub_U hi₁_D)
    have hk_even : Even k := (hpar_idx k hk).mp hkU
    have hi₂_even : Even i₂ := (hpar_idx i₂ hi₂_bounds.2).mp (hD_sub_U hi₂_D)
    have hgap : 4 ≤ i₂ - i₁ := by
      obtain ⟨r₁, hr₁⟩ := hi₁_even
      obtain ⟨rk, hrk⟩ := hk_even
      obtain ⟨r₂, hr₂⟩ := hi₂_even
      have := hi₂_bounds.1
      omega
    obtain ⟨s, hs_path, hs_len, hs_get, _⟩ :=
      tree_path_subwalk_isPath hp (by omega : i₁ ≤ i₂) hi₂_bounds.2
    let embT : KT ↪g K := Embedding.induce T
    let Ps := s.map embT.toHom
    have hPs_path : Ps.IsPath := hs_path.map embT.injective
    have hPs_cl : Ps.IsChordless := isChordless_map_embedding embT
      (isChordless_of_length_eq_dist (tree_path_length_eq_dist hT_tree hs_path))
    have huw_ne : embT.toHom (p.getVert i₁) ≠ embT.toHom (p.getVert i₂) := fun heq ↦ by
      have := tree_path_getVert_inj hp (by omega) hi₂_bounds.2 (Subtype.ext heq); omega
    have huw_nadj : ¬ K.Adj (embT.toHom (p.getVert i₁)) (embT.toHom (p.getVert i₂)) :=
      hU_ind _ (hD_sub_U hi₁_D) _ (hD_sub_U hi₂_D)
    refine not_isChordalBipartite_of_chordless_path_and_common_adj hcb huw_ne huw_nadj
      hi₁_D.1.symm hi₂_D.1.symm hPs_path hPs_cl
      (by dsimp only [Ps]; rw [Walk.length_map, hs_len]; exact hgap)
      fun z hz hzu hzw ↦ ?_
    dsimp only [Ps] at hz; rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨zT, hzT_mem, rfl⟩ := hz
    obtain ⟨r, rfl, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzT_mem
    rw [hs_len] at hr_le
    have hget := hs_get r hr_le
    have hr_gt0 : 0 < r := by
      by_contra h0; have hr0 : r = 0 := by omega
      exact hzu (by rw [hget, hr0, Nat.add_zero])
    have hr_lt : r < i₂ - i₁ := by
      by_contra hge; have hrm : r = i₂ - i₁ := by omega
      exact hzw (by rw [hget, hrm, Nat.add_sub_of_le (by omega)])
    refine ⟨fun heq ↦ hxT (heq ▸ (s.getVert r).2), fun hadj ↦ ?_⟩
    have hadj' : K.Adj (s.getVert r).1 x := hadj
    rw [hget] at *
    have hzD : (p.getVert (i₁ + r)).1 ∈ D := ⟨hadj'.symm, (p.getVert (i₁ + r)).2⟩
    rcases lt_trichotomy (i₁ + r) k with hlt_k | heq_k | hgt_k
    · have hle_max := Finset.le_max' Lset (i₁ + r)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_k, hzD⟩)
      omega
    · exact hk_notD (heq_k ▸ hzD)
    · have hmin_le := Finset.min'_le Rset (i₁ + r)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzD⟩)
      omega
  -- Step iii: Every d ∈ D has v₁ ∈ T and d' ∈ D with d ≠ d' and d -- v₁ -- d'
  have step_iii : ∀ d : T, d.1 ∈ D →
      ∃ v₁ d' : T, d'.1 ∈ D ∧ d' ≠ d ∧ KT.Adj d v₁ ∧ KT.Adj v₁ d' := fun d hdD ↦ by
    have hex_b : ∃ b : T, b.1 ∈ D ∧ b ≠ d := by
      by_contra! hall
      have hsub : D ⊆ {d.1} := fun z hzD ↦
        Set.mem_singleton_iff.mpr (congrArg Subtype.val (hall ⟨z, hzD.2⟩ hzD))
      have hle1 : D.ncard ≤ 1 := (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton d.1)
      omega
    obtain ⟨b, hbD, hbd⟩ := hex_b
    have hdist_even : Even (KT.dist d b) :=
      (dist_parity d b).mp (iff_of_true (hD_sub_U hdD) (hD_sub_U hbD))
    have hdist_pos : 0 < KT.dist d b := by
      by_contra h0
      have hd0 : (tPath d b).length = 0 := by rw [htPath_len]; omega
      exact hbd (Walk.eq_of_length_eq_zero hd0).symm
    have hlen2 : 2 ≤ (tPath d b).length := by
      rw [htPath_len]; obtain ⟨m, hm⟩ := hdist_even; omega
    let p := tPath d b
    let v₁ := p.getVert 1
    let d' := p.getVert 2
    have hd'U : d'.1 ∈ U := by
      obtain ⟨s, hs_path, hs_len, _, _⟩ := tree_path_subwalk_isPath (htPath_isPath d b)
        (Nat.zero_le 2) hlen2
      have h := (walk_parity s).mpr ⟨1, by rw [hs_len]⟩
      rw [Walk.getVert_zero] at h
      exact h.mp (hD_sub_U hdD)
    have hd'D : d'.1 ∈ D := step_ii d b hdD hbD 2 hlen2 hd'U
    have hd'_ne : d' ≠ d := fun heq ↦ by
      have h20 : (tPath d b).getVert 2 = (tPath d b).getVert 0 :=
        heq.trans (Walk.getVert_zero _).symm
      have := tree_path_getVert_inj (htPath_isPath d b) hlen2 (Nat.zero_le _) h20; omega
    have hadj0 : KT.Adj d v₁ := by
      have h := p.adj_getVert_succ (i := 0) (by dsimp only [p]; omega)
      rwa [Walk.getVert_zero] at h
    have hadj1 : KT.Adj v₁ d' := p.adj_getVert_succ (i := 1) (by dsimp only [p]; omega)
    exact ⟨v₁, d', hd'D, hd'_ne, hadj0, hadj1⟩
  -- Step iv: Every vertex z ∈ T \ D has KT-distance ≤ 3 to D
  have step_iv : ∀ z₀ : T, z₀.1 ∉ D → ∃ d : T, d.1 ∈ D ∧ KT.dist z₀ d ≤ 3 := fun z₀ hz₀ ↦ by
    by_contra! hfar
    let DF : Finset T := Finset.univ.filter fun d : T ↦ d.1 ∈ D
    obtain ⟨w_some, hw_some⟩ := hne
    have hDF_ne : DF.Nonempty :=
      ⟨⟨w_some, hw_some.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_some⟩⟩
    obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := Finset.exists_min_image DF (fun d ↦ KT.dist z₀ d) hDF_ne
    have hd₀D : d₀.1 ∈ D := (Finset.mem_filter.mp hd₀_mem).2
    have hm_ge4 : 4 ≤ KT.dist z₀ d₀ := hfar d₀ hd₀D
    let q := tPath d₀ z₀
    have hq_path : q.IsPath := htPath_isPath d₀ z₀
    have hq_len : q.length = KT.dist z₀ d₀ :=
      (htPath_len d₀ z₀).trans (KT.dist_comm (u := d₀) (v := z₀))
    have hq_ge4 : 4 ≤ q.length := hq_len.symm ▸ hm_ge4
    have hnotD_lt : ∀ j : ℕ, j ≤ 4 → (q.getVert j).1 ≠ d₀.1 → (q.getVert j).1 ∉ D := by
      intro j hj hne_d₀ hjD
      by_cases hj4 : j = q.length
      · rw [hj4, Walk.getVert_length] at hjD; exact hz₀ hjD
      · have hj_pos : 0 < j := by
          by_contra h0; have hj0 : j = 0 := by omega
          exact hne_d₀ (by rw [hj0, Walk.getVert_zero])
        obtain ⟨_, _, hd_rem⟩ := walk_dist_getVert_le q j (by omega)
        rw [KT.dist_comm] at hd_rem
        have hmin_le := hd₀_min (q.getVert j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjD⟩)
        omega
    let u₁ := q.getVert 1; let u₂ := q.getVert 2; let u₃ := q.getVert 3; let u₄ := q.getVert 4
    have hu_notD : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), (q.getVert j).1 ∉ D := fun j hj ↦ by
      refine hnotD_lt j (by fin_cases hj <;> decide) fun heq ↦ ?_
      have h0j : q.getVert j = q.getVert 0 :=
        (Subtype.ext heq).trans (Walk.getVert_zero q).symm
      have := tree_path_getVert_inj hq_path (by fin_cases hj <;> omega) (Nat.zero_le _) h0j
      fin_cases hj <;> omega
    have hu₁V : u₁.1 ∈ V_part := (memV_iff u₁.1).mpr fun huU ↦ by
      have := (dist_parity d₀ u₁).mp (iff_of_true (hD_sub_U hd₀D) huU)
      have hd1 : KT.dist d₀ u₁ = 1 := KT.dist_eq_one_iff_adj.mpr (by
        have h := q.adj_getVert_succ (i := 0) (by omega)
        rwa [Walk.getVert_zero] at h)
      rw [hd1] at this; exact absurd this (by decide)
    have hu₂U : u₂.1 ∈ U := by
      by_contra hnU; exact hV_ind u₁.1 hu₁V u₂.1 ((memV_iff _).mpr hnU)
        (q.adj_getVert_succ (i := 1) (by omega))
    have hu₃V : u₃.1 ∈ V_part := (memV_iff u₃.1).mpr fun huU ↦
      hU_ind u₂.1 hu₂U u₃.1 huU (q.adj_getVert_succ (i := 2) (by omega))
    have hu₄U : u₄.1 ∈ U := by
      by_contra hnU; exact hV_ind u₃.1 hu₃V u₄.1 ((memV_iff _).mpr hnU)
        (q.adj_getVert_succ (i := 3) (by omega))
    obtain ⟨v₁, d', hd'D, hd'_ne, hd₀v₁, hv₁d'⟩ := step_iii d₀ hd₀D
    have hv₁V : v₁.1 ∈ V_part := hbip.mem_of_mem_adj (hD_sub_U hd₀D) hd₀v₁
    by_cases hv₁_eq : v₁ = u₁
    · subst hv₁_eq
      obtain ⟨s, hs_path, hs_len, hs_get, _⟩ := tree_path_subwalk_isPath hq_path
        (by decide : 1 ≤ 4) (by omega)
      let R : KT.Walk d' u₄ := .cons hv₁d'.symm s
      have hd'_not_s : d' ∉ s.support := fun hmem ↦ by
        obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
        rw [hs_len] at hk
        have hget := hs_get k hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          exact hu_notD (1 + _) (by decide) (hget ▸ hd'D)
      have hR_path : R.IsPath := (Walk.cons_isPath_iff hv₁d'.symm s).mpr ⟨hs_path, hd'_not_s⟩
      have hR_len : R.length = 4 := by simp [R, hs_len]
      have hR_adj := fun {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) ↦
        tree_path_adj_getVert_iff hT_tree hR_path (hR_len ▸ hi) (hR_len ▸ hj)
      exact not_isInducedSubgraphFree_graphZ_of_bipartite hV_ind hU_ind hbip.symm.disjoint
        hxV hu₁V hu₃V (hD_sub_U hd'D) (hD_sub_U hd₀D) hu₂U hu₄U
        (fun h ↦ hxT (h ▸ u₁.2)) (fun h ↦ hxT (h ▸ u₃.2))
        (fun h ↦ by have := tree_path_getVert_inj hq_path (by omega) (by omega) (Subtype.ext h)
                    omega)
        (Subtype.val_injective.ne hd'_ne)
        (fun h ↦ hu_notD 2 (by decide) (h ▸ hd'D))
        (fun h ↦ hu_notD 4 (by decide) (h ▸ hd'D))
        (fun h ↦ hu_notD 2 (by decide) (h ▸ hd₀D))
        (fun h ↦ hu_notD 4 (by decide) (h ▸ hd₀D))
        (fun h ↦ by have := tree_path_getVert_inj hq_path (by omega) (by omega) (Subtype.ext h)
                    omega)
        hd'D.1 hv₁d'.symm hd₀v₁.symm hd₀D.1.symm
        (q.adj_getVert_succ (i := 1) (by omega))
        (q.adj_getVert_succ (i := 2) (by omega))
        (q.adj_getVert_succ (i := 3) (by omega))
        (fun h ↦ hu_notD 2 (by decide) ⟨h, u₂.2⟩)
        (fun h ↦ hu_notD 4 (by decide) ⟨h, u₄.2⟩)
        (fun h ↦ by have := (tree_path_adj_getVert_iff hT_tree hq_path (by omega) (by omega)).mp h
                    omega)
        (fun h ↦ by
          have hr0 : R.getVert 0 = d' := rfl
          have hr3 : R.getVert 3 = u₃ := by
            change s.getVert 2 = u₃; exact hs_get 2 (by omega)
          have hadjR : KT.Adj (R.getVert 3) (R.getVert 0) := by rw [hr3, hr0]; exact h
          have := (hR_adj (by decide) (by decide)).mp hadjR; omega)
        (fun h ↦ by
          have h' : KT.Adj (q.getVert 3) (q.getVert 0) := by rw [Walk.getVert_zero]; exact h
          have := (tree_path_adj_getVert_iff hT_tree hq_path (by omega) (Nat.zero_le _)).mp h'
          omega)
        hZ
    · obtain ⟨s, hs_path, hs_len, hs_get, _⟩ := tree_path_subwalk_isPath hq_path
        (Nat.zero_le 3) (by omega)
      let s' : KT.Walk d₀ u₃ := s.copy (Walk.getVert_zero q) rfl
      have hs'_path : s'.IsPath := Walk.isPath_copy _ _ _ |>.mpr hs_path
      have hv₁_not_s' : v₁ ∉ s'.support := fun hmem ↦ by
        rw [Walk.support_copy] at hmem
        obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
        rw [hs_len] at hr
        have hget := hs_get r hr
        rw [Nat.zero_add] at hget
        have hadj_q : KT.Adj (q.getVert 0) (q.getVert r) := by
          rw [Walk.getVert_zero, ← hget]; exact hd₀v₁
        have := (tree_path_adj_getVert_iff hT_tree hq_path (Nat.zero_le _) (by omega)).mp hadj_q
        exact hv₁_eq (hget.trans (congrArg q.getVert (by omega)))
      let R₁ : KT.Walk v₁ u₃ := .cons hd₀v₁.symm s'
      have hR₁_path : R₁.IsPath := (Walk.cons_isPath_iff hd₀v₁.symm s').mpr ⟨hs'_path, hv₁_not_s'⟩
      have hd'_not_R₁ : d' ∉ R₁.support := fun hmem ↦ by
        simp only [R₁, Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with hd'v₁ | hmem_s
        · exact KT.ne_of_adj hv₁d' hd'v₁.symm
        · rw [Walk.support_copy] at hmem_s
          obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hmem_s
          rw [hs_len] at hr
          have hget := hs_get r hr
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
          · exact hd'_ne (hget.trans (Walk.getVert_zero q))
          · exact hu_notD 1 (by decide) (hget ▸ hd'D)
          · exact hu_notD 2 (by decide) (hget ▸ hd'D)
          · exact hu_notD 3 (by decide) (hget ▸ hd'D)
      let R : KT.Walk d' u₃ := .cons hv₁d'.symm R₁
      have hR_path : R.IsPath := (Walk.cons_isPath_iff hv₁d'.symm R₁).mpr ⟨hR₁_path, hd'_not_R₁⟩
      have hR_len : R.length = 5 := by
        dsimp only [R, R₁, s']
        rw [Walk.length_cons, Walk.length_cons, Walk.length_copy, hs_len]
      have hR_adj := fun {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5) ↦
        tree_path_adj_getVert_iff hT_tree hR_path (hR_len ▸ hi) (hR_len ▸ hj)
      have hr0 : R.getVert 0 = d' := rfl
      have hr1 : R.getVert 1 = v₁ := rfl
      have hr2 : R.getVert 2 = d₀ := Walk.getVert_zero s'
      have hr3 : R.getVert 3 = u₁ := (Walk.getVert_copy s 1 _ _).trans (hs_get 1 (by omega))
      have hr4 : R.getVert 4 = u₂ := (Walk.getVert_copy s 2 _ _).trans (hs_get 2 (by omega))
      have hr5 : R.getVert 5 = u₃ := (Walk.getVert_copy s 3 _ _).trans (hs_get 3 (by omega))
      exact not_isInducedSubgraphFree_graphZ_of_bipartite hU_ind hV_ind hbip.disjoint
        (hD_sub_U hd'D) (hD_sub_U hd₀D) hu₂U hxV hv₁V hu₁V hu₃V
        (Subtype.val_injective.ne hd'_ne)
        (fun h ↦ hu_notD 2 (by decide) (h ▸ hd'D))
        (fun h ↦ hu_notD 2 (by decide) (h ▸ hd₀D))
        (fun h ↦ hxT (h ▸ v₁.2)) (fun h ↦ hxT (h ▸ u₁.2)) (fun h ↦ hxT (h ▸ u₃.2))
        (Subtype.val_injective.ne hv₁_eq)
        (fun h ↦ by
          have := tree_path_getVert_inj hR_path (by rw [hR_len]; decide) (by rw [hR_len])
            (hr1.trans (Subtype.ext h |>.trans hr5.symm)); omega)
        (fun h ↦ by
          have := tree_path_getVert_inj hq_path (by omega) (by omega) (Subtype.ext h); omega)
        hd'D.1.symm hd₀D.1 hd₀v₁ hv₁d'
        (by have h := q.adj_getVert_succ (i := 0) (by omega); rwa [Walk.getVert_zero] at h)
        (q.adj_getVert_succ (i := 1) (by omega))
        (q.adj_getVert_succ (i := 2) (by omega))
        (fun h ↦ by
          have hadjR : KT.Adj (R.getVert 0) (R.getVert 3) := by rw [hr0, hr3]; exact h
          have := (hR_adj (by decide) (by decide)).mp hadjR; omega)
        (fun h ↦ by
          have hadjR : KT.Adj (R.getVert 0) (R.getVert 5) := by rw [hr0, hr5]; exact h
          have := (hR_adj (by decide) (by decide)).mp hadjR; omega)
        (fun h ↦ by
          have hadjR : KT.Adj (R.getVert 2) (R.getVert 5) := by rw [hr2, hr5]; exact h
          have := (hR_adj (by decide) (by decide)).mp hadjR; omega)
        (fun h ↦ hu_notD 2 (by decide) ⟨h.symm, u₂.2⟩)
        (fun h ↦ by
          have hadjR : KT.Adj (R.getVert 4) (R.getVert 1) := by rw [hr4, hr1]; exact h
          have := (hR_adj (by decide) (by decide)).mp hadjR; omega)
        hZ
  -- Step v: Two vertices in D at KT-distance ≥ 8
  have step_v : ∃ d₁ d₂ : T, d₁.1 ∈ D ∧ d₂.1 ∈ D ∧ 8 ≤ KT.dist d₁ d₂ := by
    obtain ⟨φ⟩ := not_isEmpty_iff.mp ((isInducedSubgraphFree_iff KT (pathGraph 14)).not.mp hT_P14)
    obtain ⟨Q₁₄, hQ_path, _, hQ_len, _⟩ := exists_chordless_walk_of_pathGraph_embedding (m := 13) φ
    have hex_u12 : ∃ u₀ u₁ : T, u₀.1 ∈ U ∧ u₁.1 ∈ U ∧ KT.dist u₀ u₁ = 12 := by
      by_cases h0U : (Q₁₄.getVert 0).1 ∈ U
      · obtain ⟨s, hs_path, hs_len, _, _⟩ :=
          tree_path_subwalk_isPath hQ_path (Nat.zero_le 12) (by omega)
        have hd12 : KT.dist (Q₁₄.getVert 0) (Q₁₄.getVert 12) = 12 := by
          rw [← tree_path_length_eq_dist hT_tree hs_path, hs_len]
        have h12U : (Q₁₄.getVert 12).1 ∈ U :=
          ((dist_parity _ _).mpr ⟨6, hd12⟩).mp h0U
        exact ⟨Q₁₄.getVert 0, Q₁₄.getVert 12, h0U, h12U, hd12⟩
      · have h0V : (Q₁₄.getVert 0).1 ∈ V_part := (memV_iff _).mpr h0U
        have h1U : (Q₁₄.getVert 1).1 ∈ U :=
          hbip.symm.mem_of_mem_adj h0V (Q₁₄.adj_getVert_succ (by omega))
        obtain ⟨s, hs_path, hs_len, _, _⟩ :=
          tree_path_subwalk_isPath hQ_path (by decide : 1 ≤ 13) (by omega)
        have hd12 : KT.dist (Q₁₄.getVert 1) (Q₁₄.getVert 13) = 12 := by
          rw [← tree_path_length_eq_dist hT_tree hs_path, hs_len]
        have h13U : (Q₁₄.getVert 13).1 ∈ U :=
          ((dist_parity _ _).mpr ⟨6, hd12⟩).mp h1U
        exact ⟨Q₁₄.getVert 1, Q₁₄.getVert 13, h1U, h13U, hd12⟩
    obtain ⟨u₀, u₁, hu₀U, hu₁U, hdu⟩ := hex_u12
    have near_D : ∀ u : T, u.1 ∈ U → ∃ d : T, d.1 ∈ D ∧ KT.dist u d ≤ 2 := fun u huU ↦ by
      by_cases huD : u.1 ∈ D
      · exact ⟨u, huD, by simp⟩
      · obtain ⟨d, hdD, hd3⟩ := step_iv u huD
        obtain ⟨r, hr⟩ := (dist_parity u d).mp (iff_of_true huU (hD_sub_U hdD))
        exact ⟨d, hdD, by omega⟩
    obtain ⟨d₁, hd₁D, hd₁_le⟩ := near_D u₀ hu₀U
    obtain ⟨d₂, hd₂D, hd₂_le⟩ := near_D u₁ hu₁U
    have htri : KT.dist u₀ u₁ ≤ KT.dist u₀ d₁ + KT.dist d₁ d₂ + KT.dist d₂ u₁ := by
      have h := KT.dist_le ((tPath u₀ d₁).append ((tPath d₁ d₂).append (tPath d₂ u₁)))
      simp only [Walk.length_append, htPath_len] at h; omega
    rw [KT.dist_comm (u := u₁) (v := d₂)] at hd₂_le
    exact ⟨d₁, d₂, hd₁D, hd₂D, by omega⟩
  -- Step vi & closest white non-D vertex contradiction
  rintro w_goal ⟨hw_goal_T, hw_goal_U⟩
  by_contra hw_goal_notD
  obtain ⟨d₁, d₂, hd₁D, hd₂D, hd12_8⟩ := step_v
  obtain ⟨p₈, hp₈_path, hp₈_len, hp₈_get, _⟩ :=
    tree_path_subwalk_isPath (htPath_isPath d₁ d₂) (Nat.zero_le 8)
      (by rw [htPath_len]; exact hd12_8)
  have hp₈_even_D : ∀ i : ℕ, i ≤ 8 → Even i → (p₈.getVert i).1 ∈ D := fun i hi hev ↦ by
    rw [hp₈_get i hi, zero_add]
    obtain ⟨s, hs_path, hs_len, _, _⟩ := tree_path_subwalk_isPath (htPath_isPath d₁ d₂)
      (Nat.zero_le i) (by rw [htPath_len]; omega)
    obtain ⟨r, rfl⟩ := hev
    have hiU : ((tPath d₁ d₂).getVert (r + r)).1 ∈ U := by
      have h := (walk_parity s).mpr ⟨r, by rw [hs_len]; omega⟩
      rw [Walk.getVert_zero] at h
      exact h.mp (hD_sub_U hd₁D)
    exact step_ii d₁ d₂ hd₁D hd₂D (r + r) (by rw [htPath_len]; omega) hiU
  let Cand : Finset (T × Fin 9) :=
    (Finset.univ.filter fun w : T ↦ w.1 ∈ U ∧ w.1 ∉ D) ×ˢ Finset.univ
  have hCand_ne : Cand.Nonempty :=
    ⟨(⟨w_goal, hw_goal_T⟩, 0), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_goal_U, hw_goal_notD⟩, Finset.mem_univ 0⟩⟩
  obtain ⟨⟨w₀, j₀⟩, hj₀_mem, hj₀_min⟩ :=
    Finset.exists_min_image Cand (fun p ↦ KT.dist p.1 (p₈.getVert p.2.1)) hCand_ne
  obtain ⟨hw₀_filt, _⟩ := Finset.mem_product.mp hj₀_mem
  obtain ⟨_, hw₀U, hw₀_notD⟩ := Finset.mem_filter.mp hw₀_filt
  -- Orient the 9-vertex path so the attachment index idx satisfies idx ≤ 4
  have hex_orient : ∃ (a_end b_end : T) (Pw : KT.Walk a_end b_end) (idx : ℕ),
      Pw.IsPath ∧ Pw.length = 8 ∧ idx ≤ 4 ∧ Pw.getVert idx = p₈.getVert j₀.1 ∧
      (∀ i : ℕ, i ≤ 8 → Even i → (Pw.getVert i).1 ∈ D) ∧
      (∀ (w : T), w.1 ∈ U → w.1 ∉ D → ∀ i : ℕ, i ≤ 8 →
        KT.dist w₀ (Pw.getVert idx) ≤ KT.dist w (Pw.getVert i)) := by
    by_cases hj4 : j₀.1 ≤ 4
    · refine ⟨_, _, p₈, j₀.1, hp₈_path, hp₈_len, hj4, rfl, hp₈_even_D, fun w hwU hwD i hi ↦ ?_⟩
      exact hj₀_min (w, ⟨i, by omega⟩) (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwU, hwD⟩, Finset.mem_univ _⟩)
    · refine ⟨_, _, p₈.reverse, 8 - j₀.1, hp₈_path.reverse,
        by rw [Walk.length_reverse, hp₈_len], by omega, ?_, fun i hi hev ↦ ?_,
        fun w hwU hwD i hi ↦ ?_⟩
      · rw [Walk.getVert_reverse, hp₈_len]; congr 1; have := j₀.2; omega
      · rw [Walk.getVert_reverse, hp₈_len]
        exact hp₈_even_D (8 - i) (by omega) (by obtain ⟨r, rfl⟩ := hev; exact ⟨4 - r, by omega⟩)
      · rw [Walk.getVert_reverse, Walk.getVert_reverse, hp₈_len]
        have hidx : 8 - (8 - j₀.1) = j₀.1 := by have := j₀.2; omega
        rw [hidx]
        exact hj₀_min (w, ⟨8 - i, by omega⟩) (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwU, hwD⟩, Finset.mem_univ _⟩)
  obtain ⟨a_end, b_end, Pw, idx, hPw_path, hPw_len, hidx_le4, _, hPw_even_D, hPw_min⟩ := hex_orient
  let v_att := Pw.getVert idx
  let q := tPath w₀ v_att
  have hq_path : q.IsPath := htPath_isPath w₀ v_att
  let k := q.length
  have hk_dist : k = KT.dist w₀ v_att := htPath_len w₀ v_att
  have hPw_par : ∀ i : ℕ, i ≤ 8 → ((Pw.getVert i).1 ∈ U ↔ Even i) := fun i hi ↦ by
    obtain ⟨s, hs_path, hs_len, _, _⟩ := tree_path_subwalk_isPath hPw_path (Nat.zero_le i)
      (by omega)
    have h := walk_parity s
    rw [hs_len, Nat.sub_zero, Walk.getVert_zero] at h
    have haU : a_end.1 ∈ U := by
      have h0 := hD_sub_U (hPw_even_D 0 (by decide) ⟨0, rfl⟩)
      rwa [Walk.getVert_zero] at h0
    exact (iff_true_left haU).symm.trans h
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hq0 : q.length = 0 := by dsimp only [k] at hk0; omega
    have heq : w₀ = v_att := Walk.eq_of_length_eq_zero hq0
    have hv_att_U : (Pw.getVert idx).1 ∈ U := congrArg Subtype.val heq ▸ hw₀U
    have hev : Even idx := (hPw_par idx (by omega)).mp hv_att_U
    have hv_att_D : v_att.1 ∈ D := hPw_even_D idx (by omega) hev
    exact hw₀_notD (congrArg Subtype.val heq.symm ▸ hv_att_D)
  have hq_avoid : ∀ r < k, ∀ i ≤ 8, q.getVert r ≠ Pw.getVert i := fun r hr i hi heq ↦ by
    obtain ⟨⟨_, hd_r⟩, _⟩ := walk_dist_getVert_le q r (by dsimp only [k] at hr; omega)
    rw [heq] at hd_r
    have hmin_le := hPw_min w₀ hw₀U hw₀_notD i hi
    dsimp only [v_att] at hk_dist
    omega
  obtain ⟨s_tail, hs_tail_path, hs_tail_len, hs_tail_get, _⟩ :=
    tree_path_subwalk_isPath hPw_path (by omega : idx ≤ 8) (by omega)
  let R : KT.Walk w₀ (Pw.getVert 8) := q.append s_tail
  have hR_path : R.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hq_path.support_nodup, hs_tail_path.support_nodup.tail, fun y hyq _ hys heq ↦ ?_⟩
    subst heq
    obtain ⟨r, rfl, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hyq
    have hs_ne0 : q.getVert r ≠ s_tail.getVert 0 := by
      intro h0
      have hnd := hs_tail_path.support_nodup
      rw [walk_support_eq_cons s_tail, List.nodup_cons] at hnd
      exact hnd.1 (h0 ▸ hys)
    have hr_lt : r < k := by
      by_contra hge; have hrk : r = k := by dsimp only [k] at *; omega
      exact hs_ne0 (by
        have h1 : q.getVert r = v_att := by rw [hrk]; exact Walk.getVert_length q
        exact h1.trans (Walk.getVert_zero s_tail).symm)
    obtain ⟨t, hts, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp
      (List.mem_of_mem_tail hys)
    rw [hs_tail_len] at ht_le
    exact hq_avoid r hr_lt (idx + t) (by omega) (hts.symm.trans (hs_tail_get t ht_le))
  have hR_len : R.length = k + (8 - idx) := by simp [R, k, hs_tail_len]
  have hR_get_q : ∀ r ≤ k, R.getVert r = q.getVert r := fun r hr ↦ by
    dsimp only [R]; rw [Walk.getVert_append']
    split_ifs with hle
    · rfl
    · exact absurd hr hle
  have hR_get_s : ∀ t ≤ 8 - idx, R.getVert (k + t) = Pw.getVert (idx + t) := fun t ht ↦ by
    dsimp only [R]
    by_cases ht0 : t = 0
    · subst ht0; rw [Nat.add_zero, Nat.add_zero, Walk.getVert_append']
      split_ifs with hle
      · exact Walk.getVert_length q
      · exact absurd le_rfl hle
    · rw [Walk.getVert_append]
      split_ifs with hlt
      · dsimp only [k] at hlt; omega
      · rw [show k + t - q.length = t by dsimp only [k]; omega]
        exact hs_tail_get t ht
  have hR1_V : (R.getVert 1).1 ∈ V_part := (memV_iff _).mpr fun hU ↦ by
    have hadj : KT.Adj w₀ (R.getVert 1) := by
      have h := R.adj_getVert_succ (i := 0) (by rw [hR_len]; omega)
      rwa [Walk.getVert_zero] at h
    exact hU_ind w₀.1 hw₀U (R.getVert 1).1 hU hadj
  have hR2_D : (R.getVert 2).1 ∈ D := by
    by_cases hk1 : k = 1
    · have hadj01 : KT.Adj w₀ v_att := by
        have h := q.adj_getVert_succ (i := 0) (by dsimp only [k] at hk1; omega)
        rwa [Walk.getVert_zero, show 0 + 1 = q.length by dsimp only [k] at hk1; omega,
          Walk.getVert_length] at h
      have hv_att_V : v_att.1 ∈ V_part := hbip.mem_of_mem_adj hw₀U hadj01
      have hidx_odd : ¬ Even idx := fun hev ↦
        (memV_iff v_att.1).mp hv_att_V ((hPw_par idx (by omega)).mpr hev)
      have hr2 : R.getVert 2 = Pw.getVert (idx + 1) := by
        have h := hR_get_s 1 (by omega); rwa [hk1] at h
      rw [hr2]
      exact hPw_even_D (idx + 1) (by omega) (Nat.even_add_one.mpr hidx_odd)
    · have hk2 : 2 ≤ k := by omega
      rw [hR_get_q 2 hk2]
      have hq1_V : (q.getVert 1).1 ∈ V_part := by
        have hadj : KT.Adj w₀ (q.getVert 1) := by
          have h := q.adj_getVert_succ (i := 0) (by dsimp only [k] at hk2; omega)
          rwa [Walk.getVert_zero] at h
        exact hbip.mem_of_mem_adj hw₀U hadj
      have hq2_U : (q.getVert 2).1 ∈ U :=
        hbip.symm.mem_of_mem_adj hq1_V
          (q.adj_getVert_succ (i := 1) (by dsimp only [k] at hk2; omega))
      by_contra hnotD
      obtain ⟨_, _, hd_rem⟩ := walk_dist_getVert_le q 2 (by dsimp only [k] at hk2; exact hk2)
      have hmin_le := hPw_min (q.getVert 2) hq2_U hnotD idx (by omega)
      dsimp only [k, v_att] at hk_dist hd_rem
      omega
  let i₆ : ℕ := k + (6 - idx)
  have hi₆_ge4 : 4 ≤ i₆ := by
    by_cases hk1 : k = 1
    · have hadj01 : KT.Adj w₀ v_att := by
        have h := q.adj_getVert_succ (i := 0) (by dsimp only [k] at hk1; omega)
        rwa [Walk.getVert_zero, show 0 + 1 = q.length by dsimp only [k] at hk1; omega,
          Walk.getVert_length] at h
      have hv_att_V : v_att.1 ∈ V_part := hbip.mem_of_mem_adj hw₀U hadj01
      have hidx_odd : ¬ Even idx := fun hev ↦
        (memV_iff v_att.1).mp hv_att_V ((hPw_par idx (by omega)).mpr hev)
      have hne4 : idx ≠ 4 := fun h4 ↦ hidx_odd (h4 ▸ ⟨2, rfl⟩)
      dsimp [i₆]; omega
    · dsimp [i₆]; omega
  have hi₆_eq : R.getVert i₆ = Pw.getVert 6 := by
    dsimp [i₆]; rw [hR_get_s (6 - idx) (by omega), Nat.add_sub_of_le (by omega)]
  have hi₇_eq : R.getVert (i₆ + 1) = Pw.getVert 7 := by
    rw [show i₆ + 1 = k + (7 - idx) by dsimp [i₆]; omega,
      hR_get_s (7 - idx) (by omega), Nat.add_sub_of_le (by omega)]
  have hi₈_eq : R.getVert (i₆ + 2) = Pw.getVert 8 := by
    rw [show i₆ + 2 = k + (8 - idx) by dsimp [i₆]; omega,
      hR_get_s (8 - idx) (by omega), Nat.add_sub_of_le (by omega)]
  have h6D : (R.getVert i₆).1 ∈ D := by rw [hi₆_eq]; exact hPw_even_D 6 (by decide) ⟨3, rfl⟩
  have h8D : (R.getVert (i₆ + 2)).1 ∈ D := by rw [hi₈_eq]; exact hPw_even_D 8 (by decide) ⟨4, rfl⟩
  have h7V : (R.getVert (i₆ + 1)).1 ∈ V_part := by
    rw [hi₇_eq, memV_iff, hPw_par 7 (by decide)]; decide
  have hR_le : i₆ + 2 ≤ R.length := by rw [hR_len]; dsimp [i₆]; omega
  have hR_ne : ∀ {a b : ℕ}, a ≤ R.length → b ≤ R.length → a ≠ b →
      (R.getVert a).1 ≠ (R.getVert b).1 :=
    fun ha hb hne heq ↦ hne (tree_path_getVert_inj hR_path ha hb (Subtype.ext heq))
  have hR_adj := fun {a b : ℕ} (ha : a ≤ R.length) (hb : b ≤ R.length) ↦
    tree_path_adj_getVert_iff hT_tree hR_path ha hb
  have hr0_eq : R.getVert 0 = w₀ := Walk.getVert_zero R
  exact not_isInducedSubgraphFree_graphZ_of_bipartite hV_ind hU_ind hbip.symm.disjoint
    h7V hxV hR1_V (hD_sub_U h6D) (hD_sub_U h8D) (hD_sub_U hR2_D) (by rw [hr0_eq]; exact hw₀U)
    (fun h ↦ hxT (h ▸ (R.getVert (i₆ + 1)).2))
    (hR_ne (by omega) (by omega) (by omega))
    (fun h ↦ hxT (h ▸ (R.getVert 1).2))
    (hR_ne (by omega) hR_le (by omega))
    (hR_ne (by omega) (by omega) (by omega))
    (hR_ne (by omega) (by omega) (by omega))
    (hR_ne hR_le (by omega) (by omega))
    (hR_ne hR_le (by omega) (by omega))
    (hR_ne (by omega) (by omega) (by omega))
    ((hR_adj (by omega) (by omega)).mpr (Or.inr rfl))
    h6D.1.symm h8D.1
    ((hR_adj hR_le (by omega)).mpr (Or.inr rfl))
    hR2_D.1
    ((hR_adj (by omega) (by omega)).mpr (Or.inr rfl))
    ((hR_adj (by omega) (by omega)).mpr (Or.inr rfl))
    (fun h ↦ by have := (hR_adj (by omega) (by omega)).mp h; omega)
    (fun h ↦ by have := (hR_adj (by omega) (by omega)).mp h; omega)
    (fun h ↦ hw₀_notD ⟨hr0_eq ▸ h, w₀.2⟩)
    (fun h ↦ by have := (hR_adj (by omega) (by omega)).mp h; omega)
    (fun h ↦ by have := (hR_adj (by omega) hR_le).mp h; omega)
    hZ

/-- **Maximal Induced Tree Claim (`Claim*`, `main.tex` lines 1354–1396)**: In a finite
$Z$-free chordal bipartite graph `K` with bipartition `(U, V_part)`, if `T` induces a maximal
induced tree in `K` and `K[T]` contains an induced $P_{14}$, then for every vertex `x ∉ T`,
`K.neighborSet x ∩ T` is either empty, `T ∩ U`, or `T ∩ V_part`. -/
theorem claim_maximal_tree_Z_free {W : Type*} [Finite W] {K : SimpleGraph W}
    (hcb : K.IsChordalBipartite) (hZ : K.IsInducedSubgraphFree graphZ)
    {U V_part T : Set W} (hbip : K.IsBipartiteWith U V_part) (huniv : U ∪ V_part = Set.univ)
    (hT_tree : (K.induce T).IsTree)
    (hT_max : ∀ w : W, w ∉ T → ¬ (K.induce (insert w T)).IsTree)
    (hT_P14 : ¬ (K.induce T).IsInducedSubgraphFree (pathGraph 14))
    {x : W} (hxT : x ∉ T) :
    K.neighborSet x ∩ T = ∅ ∨
      K.neighborSet x ∩ T = T ∩ U ∨ K.neighborSet x ∩ T = T ∩ V_part := by
  by_cases hne : (K.neighborSet x ∩ T).Nonempty
  · rcases (Set.mem_union x U V_part).mp (huniv ▸ Set.mem_univ x) with hxU | hxV
    · right; right
      have hsub1 : K.neighborSet x ∩ T ⊆ T ∩ V_part :=
        fun z ⟨hxz, hzT⟩ ↦ ⟨hzT, hbip.mem_of_mem_adj hxU hxz⟩
      have hsub2 := claim_white_side hcb hZ hbip.symm (Set.union_comm U V_part ▸ huniv)
        hT_tree hT_max hT_P14 hxT hxU hne
      exact Set.Subset.antisymm hsub1 hsub2
    · right; left
      have hsub1 : K.neighborSet x ∩ T ⊆ T ∩ U :=
        fun z ⟨hxz, hzT⟩ ↦ ⟨hzT, hbip.symm.mem_of_mem_adj hxV hxz⟩
      have hsub2 := claim_white_side hcb hZ hbip huniv hT_tree hT_max hT_P14 hxT hxV hne
      exact Set.Subset.antisymm hsub1 hsub2
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

private lemma exists_symmDiffPair_le_two_of_P14_Z_free {W : Type*} [Finite W] {K : SimpleGraph W}
    (hcb : K.IsChordalBipartite) (hZ : K.IsInducedSubgraphFree graphZ)
    (hf₁₄ : pathGraph 14 ↪g K) :
    ∃ u w : W, u ≠ w ∧ K.symmDiffPair u w ≤ 2 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨col⟩ := hcb.isBipartite
  let U : Set W := {z | col z = 0}
  let V_part : Set W := {z | col z = 1}
  have huniv_or : ∀ z : W, z ∈ U ∨ z ∈ V_part := fun z ↦ by
    have := (col z).isLt
    exact (by omega : (col z).val = 0 ∨ (col z).val = 1).imp Fin.ext Fin.ext
  have huniv : U ∪ V_part = Set.univ := Set.eq_univ_of_forall huniv_or
  have hbip : K.IsBipartiteWith U V_part :=
    ⟨Set.disjoint_left.mpr fun z h0 h1 ↦ absurd ((h0 : col z = 0).symm.trans h1) (by decide),
     fun {a b} hab ↦ by
      rcases huniv_or a with ha0 | ha1 <;> rcases huniv_or b with hb0 | hb1
      · exact absurd (ha0.trans hb0.symm) (col.valid hab)
      · exact Or.inl ⟨ha0, hb1⟩
      · exact Or.inr ⟨ha1, hb0⟩
      · exact absurd (ha1.trans hb1.symm) (col.valid hab)⟩
  let T₀ : Finset W := Finset.univ.image hf₁₄
  have hT₀_tree : (K.induce (T₀ : Set W)).IsTree := by
    let iso₀ : pathGraph 14 ≃g K.induce (T₀ : Set W) :=
      { toEquiv :=
          { toFun := fun i ↦ ⟨hf₁₄ i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp))⟩
            invFun := fun y ↦ (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose
            left_inv := fun i ↦ hf₁₄.injective
              (Finset.mem_image.mp (Finset.mem_image_of_mem hf₁₄ (Finset.mem_univ i))).choose_spec.2
            right_inv := fun y ↦ Subtype.ext
              (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose_spec.2 }
        map_rel_iff' := hf₁₄.map_rel_iff }
    exact iso₀.isTree_iff.mp (isTree_pathGraph_add_one 13)
  let Trees : Finset (Finset W) :=
    Finset.univ.filter fun F : Finset W ↦ T₀ ⊆ F ∧ (K.induce (F : Set W)).IsTree
  have hT₀_mem : T₀ ∈ Trees :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, Finset.Subset.refl T₀, hT₀_tree⟩
  obtain ⟨TF, hTF_mem, hTF_max⟩ :=
    Finset.exists_max_image Trees Finset.card ⟨T₀, hT₀_mem⟩
  obtain ⟨_, hT₀_sub, hT_tree⟩ := Finset.mem_filter.mp hTF_mem
  let T : Set W := (TF : Set W)
  have hT_max : ∀ w : W, w ∉ T → ¬ (K.induce (insert w T)).IsTree := fun w hwT htr ↦ by
    have hmem : insert w TF ∈ Trees := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hT₀_sub.trans (Finset.subset_insert w TF), by
        rw [Finset.coe_insert]; exact htr⟩
    have hle := hTF_max (insert w TF) hmem
    rw [Finset.card_insert_of_notMem (by simpa [T] using hwT)] at hle; omega
  have hT_P14 : ¬ (K.induce T).IsInducedSubgraphFree (pathGraph 14) := by
    rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
    exact ⟨⟨⟨fun i ↦ ⟨hf₁₄ i, Finset.mem_coe.mpr (hT₀_sub (Finset.mem_image_of_mem _ (by simp)))⟩,
      fun i j h ↦ hf₁₄.injective (Subtype.mk.inj h)⟩, hf₁₄.map_rel_iff⟩⟩
  let KT := K.induce T
  let _ : Fintype T := Fintype.ofFinite T
  have lift_sd : ∀ {u w : T}, (u.1 ∈ U ↔ w.1 ∈ U) →
      K.symmDiffPair u.1 w.1 = KT.symmDiffPair u w := fun {u w} hsame ↦ by
    have himg : Subtype.val ''
        {z : T | z ≠ u ∧ z ≠ w ∧ (KT.Adj u z ↔ ¬ KT.Adj w z)} =
        {z : W | z ≠ u.1 ∧ z ≠ w.1 ∧ (K.Adj u.1 z ↔ ¬ K.Adj w.1 z)} := by
      ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      refine ⟨fun ⟨_, hzT, ⟨h1, h2, h3⟩, rfl⟩ ↦
        ⟨Subtype.val_injective.ne h1, Subtype.val_injective.ne h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ?_⟩
      have hzT : z ∈ T := by
        by_contra hnotT
        rcases claim_maximal_tree_Z_free hcb hZ hbip huniv hT_tree hT_max hT_P14 hnotT with
          hemp | heqU | heqV
        · have hu_in : u.1 ∈ K.neighborSet z ∩ T ↔ False := by rw [hemp]; simp
          have hw_in : w.1 ∈ K.neighborSet z ∩ T ↔ False := by rw [hemp]; simp
          have hu_n : ¬ K.Adj u.1 z := fun h ↦ hu_in.mp ⟨h.symm, u.2⟩
          have hw_n : ¬ K.Adj w.1 z := fun h ↦ hw_in.mp ⟨h.symm, w.2⟩
          tauto
        · have hu_iff : K.Adj u.1 z ↔ u.1 ∈ U :=
            ⟨fun h ↦ (Set.ext_iff.mp heqU u.1 |>.mp ⟨h.symm, u.2⟩).2,
             fun hU ↦ (Set.ext_iff.mp heqU u.1 |>.mpr ⟨u.2, hU⟩).1.symm⟩
          have hw_iff : K.Adj w.1 z ↔ w.1 ∈ U :=
            ⟨fun h ↦ (Set.ext_iff.mp heqU w.1 |>.mp ⟨h.symm, w.2⟩).2,
             fun hU ↦ (Set.ext_iff.mp heqU w.1 |>.mpr ⟨w.2, hU⟩).1.symm⟩
          tauto
        · have hu_iff : K.Adj u.1 z ↔ u.1 ∈ V_part :=
            ⟨fun h ↦ (Set.ext_iff.mp heqV u.1 |>.mp ⟨h.symm, u.2⟩).2,
             fun hV ↦ (Set.ext_iff.mp heqV u.1 |>.mpr ⟨u.2, hV⟩).1.symm⟩
          have hw_iff : K.Adj w.1 z ↔ w.1 ∈ V_part :=
            ⟨fun h ↦ (Set.ext_iff.mp heqV w.1 |>.mp ⟨h.symm, w.2⟩).2,
             fun hV ↦ (Set.ext_iff.mp heqV w.1 |>.mpr ⟨w.2, hV⟩).1.symm⟩
          have hsameV : u.1 ∈ V_part ↔ w.1 ∈ V_part := by
            rcases huniv_or u.1 with hu0 | hu1 <;> rcases huniv_or w.1 with hw0 | hw1
            · exact iff_of_false (Set.disjoint_left.mp hbip.disjoint hu0)
                (Set.disjoint_left.mp hbip.disjoint hw0)
            · exact absurd (hsame.mp hu0) (Set.disjoint_right.mp hbip.disjoint hw1)
            · exact absurd (hsame.mpr hw0) (Set.disjoint_right.mp hbip.disjoint hu1)
            · exact iff_of_true hu1 hw1
          tauto
      exact ⟨z, hzT, ⟨fun h ↦ h1 (congrArg Subtype.val h),
        fun h ↦ h2 (congrArg Subtype.val h), h3⟩, rfl⟩
    rw [symmDiffPair_def, symmDiffPair_def, ← himg,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  let tPath : ∀ a b : T, KT.Walk a b := fun a b ↦ (hT_tree.existsUnique_path a b).choose
  have htPath_isPath : ∀ a b : T, (tPath a b).IsPath :=
    fun a b ↦ (hT_tree.existsUnique_path a b).choose_spec.1
  have htPath_len : ∀ a b : T, (tPath a b).length = KT.dist a b :=
    fun a b ↦ tree_path_length_eq_dist hT_tree (htPath_isPath a b)
  obtain ⟨φ₁₄⟩ := not_isEmpty_iff.mp ((isInducedSubgraphFree_iff KT (pathGraph 14)).not.mp hT_P14)
  obtain ⟨Q₁₄, hQ_path, _, hQ_len, _⟩ := exists_chordless_walk_of_pathGraph_embedding (m := 13) φ₁₄
  obtain ⟨ab, _, hab_max⟩ := Finset.exists_max_image (Finset.univ : Finset (T × T))
    (fun pq ↦ KT.dist pq.1 pq.2) ⟨(φ₁₄ 0, φ₁₄ 13), Finset.mem_univ _⟩
  have hM13 : 13 ≤ KT.dist ab.1 ab.2 := by
    have hd13 : KT.dist (φ₁₄ 0) (φ₁₄ 13) = 13 :=
      (tree_path_length_eq_dist hT_tree hQ_path).symm.trans hQ_len
    exact hd13 ▸ hab_max (φ₁₄ 0, φ₁₄ 13) (Finset.mem_univ _)
  let p := tPath ab.1 ab.2
  have hp_path : p.IsPath := htPath_isPath ab.1 ab.2
  let M := p.length
  have hM_eq : M = KT.dist ab.1 ab.2 := htPath_len ab.1 ab.2
  have hM_ge13 : 13 ≤ M := hM_eq ▸ hM13
  let p₀ := p.getVert 0; let p₁ := p.getVert 1; let p₂ := p.getVert 2; let p₃ := p.getVert 3
  let p_last := p.getVert M; let p_prev := p.getVert (M - 1)
  have hp₀_nb : KT.neighborSet p₀ ⊆ {p₁} := fun y hy ↦ by
    rw [Set.mem_singleton_iff]
    by_contra hne1
    have hy_not : y ∉ p.support := fun hmem ↦ by
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      have := (tree_path_adj_getVert_iff hT_tree hp_path (Nat.zero_le _) hj).mp hy
      exact hne1 (congrArg p.getVert (by omega))
    have hy0 : p₀ = ab.1 := Walk.getVert_zero p
    let q' : KT.Walk y ab.2 := .cons (hy0 ▸ hy.symm) p
    have hq'_path : q'.IsPath := (Walk.cons_isPath_iff _ p).mpr ⟨hp_path, hy_not⟩
    have hd_gt : KT.dist y ab.2 = M + 1 := (tree_path_length_eq_dist hT_tree hq'_path).symm
    have hle := hab_max (y, ab.2) (Finset.mem_univ _)
    dsimp only at hle; omega
  have hp_last_nb : KT.neighborSet p_last ⊆ {p_prev} := fun y hy ↦ by
    rw [Set.mem_singleton_iff]
    by_contra hne_prev
    have hy_not : y ∉ p.support := fun hmem ↦ by
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      have hadj_jm : KT.Adj (p.getVert j) (p.getVert p.length) := hy.symm
      have := (tree_path_adj_getVert_iff hT_tree hp_path hj le_rfl).mp hadj_jm
      exact hne_prev (congrArg p.getVert (by omega))
    have hlast : p_last = ab.2 := Walk.getVert_length p
    let q' : KT.Walk ab.1 y := p.concat (hlast ▸ hy)
    have hq'_path : q'.IsPath := hp_path.concat hy_not (hlast ▸ hy)
    have hd_gt : KT.dist ab.1 y = M + 1 :=
      (tree_path_length_eq_dist hT_tree hq'_path).symm.trans (Walk.length_concat _ _)
    have hle := hab_max (ab.1, y) (Finset.mem_univ _)
    dsimp only at hle; omega
  by_cases hp₂_sub : KT.neighborSet p₂ ⊆ {p₁, p₃}
  · have hp₀₂_ne : p₀.1 ≠ p₂.1 := fun h ↦ by
      have := tree_path_getVert_inj hp_path (Nat.zero_le _) (by omega) (Subtype.ext h); omega
    have hsame02 : p₀.1 ∈ U ↔ p₂.1 ∈ U := by
      have h01 := p.adj_getVert_succ (i := 0) (by omega)
      have h12 := p.adj_getVert_succ (i := 1) (by omega)
      rcases hbip.mem_of_adj h01 with ⟨h0U, h1V⟩ | ⟨h0V, h1U⟩
      · exact iff_of_true h0U (hbip.symm.mem_of_mem_adj h1V h12)
      · exact iff_of_false (Set.disjoint_right.mp hbip.disjoint h0V)
          (Set.disjoint_right.mp hbip.disjoint (hbip.mem_of_mem_adj h1U h12))
    have hnadj02 : ¬ KT.Adj p₀ p₂ := fun h ↦ by
      have := (tree_path_adj_getVert_iff hT_tree hp_path (Nat.zero_le _) (by omega)).mp h; omega
    refine ⟨p₀.1, p₂.1, hp₀₂_ne, ?_⟩
    rw [lift_sd hsame02, KT.symmDiffPair_eq_add_ncard_sdiff_of_not_adj hnadj02]
    have hsd1 : KT.neighborSet p₀ \ KT.neighborSet p₂ = ∅ := by
      ext z; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hz0
      have hzp₁ : z = p₁ := Set.mem_singleton_iff.mp (hp₀_nb hz0)
      subst hzp₁; exact (p.adj_getVert_succ (i := 1) (by omega)).symm
    have hsd2 : KT.neighborSet p₂ \ KT.neighborSet p₀ ⊆ {p₃} := fun z ⟨hz2, hz0⟩ ↦ by
      rcases hp₂_sub hz2 with rfl | h3
      · exact (hz0 (p.adj_getVert_succ (i := 0) (by omega))).elim
      · exact h3
    rw [hsd1, Set.ncard_empty, zero_add]
    exact ((Set.ncard_le_ncard hsd2).trans_eq (Set.ncard_singleton p₃)).trans (by decide)
  · obtain ⟨z₁, hz₁_nb, hz₁_not⟩ := Set.not_subset.mp hp₂_sub
    have hz₁_not_supp : z₁ ∉ p.support := fun hmem ↦ by
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      have := (tree_path_adj_getVert_iff hT_tree hp_path (by omega) hj).mp hz₁_nb
      rcases (by omega : j = 1 ∨ j = 3) with rfl | rfl
      · exact hz₁_not (Or.inl rfl)
      · exact hz₁_not (Or.inr rfl)
    let Branch : Finset T := Finset.univ.filter fun w : T ↦ z₁ ∈ (tPath p₂ w).support
    have hz₁_mem : z₁ ∈ Branch := Finset.mem_filter.mpr
      ⟨Finset.mem_univ z₁, (tPath p₂ z₁).end_mem_support⟩
    obtain ⟨w_star, hw_mem, hw_max⟩ :=
      Finset.exists_max_image Branch (fun w ↦ KT.dist p₂ w) ⟨z₁, hz₁_mem⟩
    have hz₁_in_star : z₁ ∈ (tPath p₂ w_star).support := (Finset.mem_filter.mp hw_mem).2
    have hw_ne_p₀ : w_star ≠ p₀ := fun heq ↦ by
      subst heq
      obtain ⟨s02, hs02_path, _, _, hs02_sub⟩ :=
        tree_path_subwalk_isPath hp_path (Nat.zero_le 2) (by dsimp only [M] at hM_ge13; omega)
      have huniq : tPath p₂ p₀ = s02.reverse :=
        (hT_tree.existsUnique_path p₂ p₀).unique (htPath_isPath p₂ p₀) hs02_path.reverse
      rw [huniq, Walk.support_reverse] at hz₁_in_star
      exact hz₁_not_supp (hs02_sub z₁ (List.mem_reverse.mp hz₁_in_star))
    have hw_ne_plast : w_star ≠ p_last := fun heq ↦ by
      subst heq
      obtain ⟨s2M, hs2M_path, _, _, hs2M_sub⟩ :=
        tree_path_subwalk_isPath hp_path (by omega : 2 ≤ M) le_rfl
      have huniq : tPath p₂ p_last = s2M :=
        (hT_tree.existsUnique_path p₂ p_last).unique (htPath_isPath p₂ p_last) hs2M_path
      rw [huniq] at hz₁_in_star
      exact hz₁_not_supp (hs2M_sub z₁ hz₁_in_star)
    have hw_deg1 : (KT.neighborSet w_star).ncard ≤ 1 := by
      let qb := tPath p₂ w_star
      have hqb_path : qb.IsPath := htPath_isPath p₂ w_star
      have hqb_pos : 1 ≤ qb.length := by
        by_contra h0
        have hqb0 : qb.length = 0 := by omega
        have heq : p₂ = w_star := Walk.eq_of_length_eq_zero hqb0
        subst heq
        have hlen0 : (tPath p₂ p₂).length = 0 := (htPath_len p₂ p₂).trans KT.dist_self
        obtain ⟨r, hr, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁_in_star
        have hr0 : r = 0 := by omega
        rw [hr0, Walk.getVert_zero] at hr
        exact KT.ne_of_adj hz₁_nb hr
      let pred := qb.getVert (qb.length - 1)
      have hsub_nb : KT.neighborSet w_star ⊆ {pred} := fun y hy ↦ by
        have hy_adj : KT.Adj w_star y := hy
        rw [Set.mem_singleton_iff]
        by_contra hne_pred
        have hy_not : y ∉ qb.support := fun hmem ↦ by
          obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
          have hadj_q : KT.Adj (qb.getVert qb.length) (qb.getVert j) := by
            rwa [Walk.getVert_length]
          have := (tree_path_adj_getVert_iff hT_tree hqb_path le_rfl hj).mp hadj_q
          exact hne_pred (congrArg qb.getVert (by omega))
        let qb' := qb.concat hy_adj
        have hqb'_path : qb'.IsPath := hqb_path.concat hy_not hy_adj
        have hqb'_eq : tPath p₂ y = qb' :=
          (hT_tree.existsUnique_path p₂ y).unique (htPath_isPath p₂ y) hqb'_path
        have hy_mem : y ∈ Branch := Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, by
            dsimp only [qb'] at hqb'_eq
            rw [hqb'_eq, Walk.support_concat]
            exact List.mem_append_left _ hz₁_in_star⟩
        have hd_y : KT.dist p₂ y = qb.length + 1 :=
          (tree_path_length_eq_dist hT_tree hqb'_path).symm.trans (Walk.length_concat _ _)
        have hd_w : KT.dist p₂ w_star = qb.length := (htPath_len p₂ w_star).symm
        have hle := hw_max y hy_mem
        omega
      exact (Set.ncard_le_ncard hsub_nb).trans_eq (Set.ncard_singleton pred)
    have hp₀_deg1 : (KT.neighborSet p₀).ncard ≤ 1 :=
      (Set.ncard_le_ncard hp₀_nb).trans_eq (Set.ncard_singleton p₁)
    have hplast_deg1 : (KT.neighborSet p_last).ncard ≤ 1 :=
      (Set.ncard_le_ncard hp_last_nb).trans_eq (Set.ncard_singleton p_prev)
    have hp₀_ne_plast : p₀ ≠ p_last := fun heq ↦ by
      have := tree_path_getVert_inj hp_path (Nat.zero_le _) le_rfl heq; omega
    have leaf_pair : ∀ {a b : T}, a ≠ b → (a.1 ∈ U ↔ b.1 ∈ U) →
        (KT.neighborSet a).ncard ≤ 1 → (KT.neighborSet b).ncard ≤ 1 →
        ∃ u w : W, u ≠ w ∧ K.symmDiffPair u w ≤ 2 := fun {a b} hne_ab hsame ha1 hb1 ↦ by
      have hnadj_ab : ¬ KT.Adj a b := fun hadj ↦ by
        rcases hbip.mem_of_adj hadj with ⟨haU, hbV⟩ | ⟨haV, hbU⟩
        · exact Set.disjoint_left.mp hbip.disjoint (hsame.mp haU) hbV
        · exact Set.disjoint_left.mp hbip.disjoint (hsame.mpr hbU) haV
      refine ⟨a.1, b.1, Subtype.val_injective.ne hne_ab, ?_⟩
      rw [lift_sd hsame, KT.symmDiffPair_eq_add_ncard_sdiff_of_not_adj hnadj_ab]
      have h1 : (KT.neighborSet a \ KT.neighborSet b).ncard ≤ 1 :=
        (Set.ncard_le_ncard Set.sdiff_subset).trans ha1
      have h2 : (KT.neighborSet b \ KT.neighborSet a).ncard ≤ 1 :=
        (Set.ncard_le_ncard Set.sdiff_subset).trans hb1
      omega
    by_cases h0U : p₀.1 ∈ U <;> by_cases hlU : p_last.1 ∈ U <;> by_cases hwU : w_star.1 ∈ U
    · exact leaf_pair hp₀_ne_plast (iff_of_true h0U hlU) hp₀_deg1 hplast_deg1
    · exact leaf_pair hp₀_ne_plast (iff_of_true h0U hlU) hp₀_deg1 hplast_deg1
    · exact leaf_pair hw_ne_p₀.symm (iff_of_true h0U hwU) hp₀_deg1 hw_deg1
    · exact leaf_pair hw_ne_plast.symm (iff_of_false hlU hwU) hplast_deg1 hw_deg1
    · exact leaf_pair hw_ne_plast.symm (iff_of_true hlU hwU) hplast_deg1 hw_deg1
    · exact leaf_pair hw_ne_p₀.symm (iff_of_false h0U hwU) hp₀_deg1 hw_deg1
    · exact leaf_pair hp₀_ne_plast (iff_of_false h0U hlU) hp₀_deg1 hplast_deg1
    · exact leaf_pair hp₀_ne_plast (iff_of_false h0U hlU) hp₀_deg1 hplast_deg1

/-- **Theorem (`\label{thm:Z}`, `main.tex` lines 1335–1397)**: The class of $Z$-free chordal
bipartite graphs is a factorial graph class. -/
theorem thm_Z :
    IsFactorialGraphClass (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree graphZ) := by
  classical
  rw [isFactorialGraphClass_iff]
  refine ⟨?_, hasAtLeastFactorialSpeed_chainGraphClass.mono fun _ _ hG ↦
    ⟨IsChainGraph.isChordalBipartite hG, IsChainGraph.isInducedSubgraphFree_graphZ hG⟩⟩
  refine hasAtMostFactorialSpeed_of_degree_or_symmDiff_elimination
    (isHereditaryGraphClass_chordalBipartite_isInducedSubgraphFree (pathGraph 14)).isGraphClass
    (hasAtMostFactorialSpeed_pathFreeChordalBipartite 14) 0 2 fun n G ⟨hcb, hZ⟩ S _ ↦ ?_
  let H := G.induce S
  by_cases hP14 : H.IsInducedSubgraphFree (pathGraph 14)
  · exact Or.inl ⟨hcb.induce S, hP14⟩
  · obtain ⟨f₁₄⟩ := not_isEmpty_iff.mp ((isInducedSubgraphFree_iff H (pathGraph 14)).not.mp hP14)
    let C₀ := H.connectedComponentMk (f₁₄ 0)
    let C : Set S := C₀.supp
    have hf_memC : ∀ i : Fin 14, f₁₄ i ∈ C := fun i ↦ by
      obtain ⟨p⟩ := ((isTree_pathGraph_add_one 13).connected.preconnected 0 i)
      exact (C₀.mem_supp_iff (f₁₄ i)).mpr
        (ConnectedComponent.sound (p.map f₁₄.toHom).reachable.symm)
    let f₁₄' : pathGraph 14 ↪g H.induce C :=
      ⟨⟨fun i ↦ ⟨f₁₄ i, hf_memC i⟩, fun i j h ↦ f₁₄.injective (Subtype.mk.inj h)⟩,
        f₁₄.map_rel_iff⟩
    obtain ⟨u, w, huw_ne, huw_sd⟩ :=
      exists_symmDiffPair_le_two_of_P14_Z_free ((hcb.induce S).induce C)
        ((hZ.induce S).induce C) f₁₄'
    refine Or.inr (Or.inr ⟨u.1, w.1, Subtype.val_injective.ne huw_ne, ?_⟩)
    rwa [← symmDiffPair_induce_connectedComponent C₀ u w]

end TheoremZ

/-! ### 3. Proper Induced Subgraphs of $2C_4$ and $2C_4^+$ (`main.tex` lines 1196–1200) -/

section ProperSubgraphsOfTwoC4Plus

/-- **At-most-factorial speed for proper induced subgraphs of $2C_4$ or $2C_4^+$ (`main.tex` lines
1196–1200)**: For every graph `H` on fewer than 8 vertices that is an induced subgraph of `twoC4`
or `twoC4Plus`, the hereditary class of `H`-free chordal bipartite graphs has at most factorial
speed of growth. -/
theorem hasAtMostFactorialSpeed_proper_subgraph_twoC4_or_twoC4Plus {W : Type*}
    (H : SimpleGraph W) (hcard : Nat.card W < 8) (hH : H ⊴ twoC4 ∨ H ⊴ twoC4Plus) :
    HasAtMostFactorialSpeed (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree H) := by
  rcases isIndContained_graphXYZ_of_lt_eight hcard hH with hX | hY | hZ
  · exact (isFactorialGraphClass_iff _ |>.mp thm_X).1.mono
      fun _ _ ⟨hcb, hf⟩ ↦ ⟨hcb, hf.mono_right hX⟩
  · exact (isFactorialGraphClass_iff _ |>.mp thm_Y).1.mono
      fun _ _ ⟨hcb, hf⟩ ↦ ⟨hcb, hf.mono_right hY⟩
  · exact (isFactorialGraphClass_iff _ |>.mp thm_Z).1.mono
      fun _ _ ⟨hcb, hf⟩ ↦ ⟨hcb, hf.mono_right hZ⟩

/-- **Two-sided factoriality for non-chain proper induced subgraphs of $2C_4$ or $2C_4^+$**: For
every non-chain graph `H` on fewer than 8 vertices that is an induced subgraph of `twoC4` or
`twoC4Plus` (in particular $X$, $Y$, $Z$, $C_4$, $C_4 + K_1$, $C_4 + K_2$, etc.), the class of
`H`-free chordal bipartite graphs is a factorial graph class. -/
theorem isFactorialGraphClass_proper_subgraph_twoC4_or_twoC4Plus {W : Type*}
    (H : SimpleGraph W) (hcard : Nat.card W < 8) (hH : H ⊴ twoC4 ∨ H ⊴ twoC4Plus)
    (hnot_chain : ¬ H.IsChainGraph) :
    IsFactorialGraphClass (fun ⦃_⦄ G ↦ G.IsChordalBipartite ∧ G.IsInducedSubgraphFree H) := by
  rw [isFactorialGraphClass_iff]
  refine ⟨hasAtMostFactorialSpeed_proper_subgraph_twoC4_or_twoC4Plus H hcard hH,
    hasAtLeastFactorialSpeed_chainGraphClass.mono fun _ G hG ↦
      ⟨IsChainGraph.isChordalBipartite hG, (isInducedSubgraphFree_iff G H).mpr ⟨fun f ↦
        hnot_chain (hG.of_embedding f)⟩⟩⟩

end ProperSubgraphsOfTwoC4Plus

end Papers.arxiv_2303_04453
