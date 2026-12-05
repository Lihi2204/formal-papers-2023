module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Vertex
   decomposability, shellability and Cohen-Macaulayness of graphs upon graph operations",
   arXiv:2306.07354, https://arxiv.org/abs/2306.07354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07354.Defs

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening
import Mathlib.Tactic.Abel

/-!
# Cycles and Chordal Graphs

This module formalizes the characterizations of vertex decomposability and shellability for cycle
graphs and chordal graphs from Section 2 of Fahimeh Khosh-Ahang Ghasr's *"Vertex decomposability,
shellability and Cohen-Macaulayness of graphs upon graph operations"* (`arXiv:2306.07354v1`),
proved under standard Lean axioms.

1. **Disjoint union helper**: `IsVertexDecomposable.sum` proves that the disjoint union `G ⊕g H`
   of two vertex decomposable graphs is vertex decomposable.
2. **Chordal graphs**:
   Using Dirac's simplicial vertex theorem (`SimpleGraph.IsChordal.exists_isSimplicial`) and
   `isSheddingVertex_of_isSimplicial_adj`, every finite chordal graph is vertex decomposable
   (`IsChordal.isVertexDecomposable`) and hence shellable (`IsChordal.isShellableGraph`).
3. **Cycle graphs**:
   - $C_3 = \top$ on `Fin 3` and $C_5$ (shedding sequence `0`, `2`, `3`) are vertex decomposable
     and hence shellable.
   - For even $n \ge 4$, the alternating maximal independent sets $\{0, 2, \dots\}$ and
     $\{1, 3, \dots\}$ admit no facet differing in a single element, ruling out any shelling.
   - For odd $n = 2k + 1 \ge 7$, the $n$ near-alternating facets
     $M_r = \{r, r+2, \dots, r+2k-2\}$ satisfy $M_r \setminus F = \{v\} \iff
     F \in \{M_{r-2}, M_{r+2}\}$, forcing a contradiction with the ordering implications
     $M_{r+4} < M_r \Rightarrow M_{r+2} < M_r$ and $M_{r-4} < M_r \Rightarrow M_{r-2} < M_r$.
   Thus for $n \ge 3$, $C_n$ is vertex decomposable (resp. shellable) iff $n = 3 \lor n = 5$.

## Main declarations

- `Papers.arxiv_2306_07354.IsVertexDecomposable.sum`.
- `Papers.arxiv_2306_07354.IsChordal.isVertexDecomposable`,
  `Papers.arxiv_2306_07354.IsChordal.isShellableGraph`.
- `Papers.arxiv_2306_07354.isVertexDecomposable_cycleGraph_iff`,
  `Papers.arxiv_2306_07354.isShellableGraph_cycleGraph_iff`.

## Source correspondence

- Section 2, `\label{2.1}` (`arXiv:2306.07354`):
  - Part 1 (`\cite[Proposition 4.1]{F+V}`): `isVertexDecomposable_cycleGraph_iff`,
    `isShellableGraph_cycleGraph_iff`.
  - Part 2 (`\cite[Theorem 1.2]{VV}`, `\cite[Corollary 7]{W}`):
    `IsChordal.isVertexDecomposable`, `IsChordal.isShellableGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_07354

/-! ### 1. Disjoint Union of Vertex Decomposable Graphs -/

section DisjointUnionHelper

universe u v

private def isoSumInduceInl {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) :
    ((G ⊕g H).induce ({Sum.inl x}ᶜ : Set (V ⊕ W))) ≃g
      (G.induce ({x}ᶜ : Set V) ⊕g H) where
  toEquiv :=
    { toFun := fun
        | ⟨.inl a, ha⟩ => .inl ⟨a, fun h ↦ ha (congrArg Sum.inl h)⟩
        | ⟨.inr b, _⟩ => .inr b
      invFun := fun
        | .inl ⟨a, ha⟩ => ⟨.inl a, fun h ↦ ha (Sum.inl.inj h)⟩
        | .inr b => ⟨.inr b, by simp⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
      right_inv := fun | .inl ⟨_, _⟩ => rfl | .inr _ => rfl }
  map_rel_iff' := by
    intro a b
    rcases a with ⟨a₁ | a₂, _⟩ <;> rcases b with ⟨b₁ | b₂, _⟩ <;> simp

private def isoSumInduceLinkInl {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W)
    (x : V) :
    ((G ⊕g H).induce ((G ⊕g H).closedNeighborSet (.inl x))ᶜ) ≃g
      (G.induce (G.closedNeighborSet x)ᶜ ⊕g H) where
  toEquiv :=
    { toFun := fun
        | ⟨.inl a, ha⟩ => .inl ⟨a, fun h ↦ ha (by
            rcases h with rfl | hxa
            · exact Or.inl rfl
            · exact Or.inr hxa)⟩
        | ⟨.inr b, _⟩ => .inr b
      invFun := fun
        | .inl ⟨a, ha⟩ => ⟨.inl a, fun h ↦ ha (by
            rcases h with h1 | hxa
            · exact Or.inl (Sum.inl.inj h1)
            · exact Or.inr hxa)⟩
        | .inr b => ⟨.inr b, by simp⟩
      left_inv := fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
      right_inv := fun | .inl ⟨_, _⟩ => rfl | .inr _ => rfl }
  map_rel_iff' := by
    intro a b
    rcases a with ⟨a₁ | a₂, _⟩ <;> rcases b with ⟨b₁ | b₂, _⟩ <;> simp

private def isoSumComm {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H) ≃g (H ⊕g G) :=
  SimpleGraph.Iso.sumComm

private lemma isSheddingVertex_sum_inl {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} {x : V} (hx : IsSheddingVertex G x) :
    IsSheddingVertex (G ⊕g H) (.inl x) := by
  intro S hSsub hSind hmax
  let S₁ : Set V := {v : V | Sum.inl v ∈ S}
  have hS₁_sub : S₁ ⊆ (G.closedNeighborSet x)ᶜ := by
    intro v hvS hvN
    apply hSsub hvS
    rcases hvN with rfl | hxv
    · exact Or.inl rfl
    · exact Or.inr hxv
  have hS₁_ind : G.IsIndepSet S₁ := fun u hu v hv huv hadj ↦
    hSind hu hv (fun h ↦ huv (Sum.inl.inj h)) hadj
  have hS₁_max : Maximal (G.induce ({x}ᶜ : Set V)).IsIndepSet
      ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' S₁) := by
    have hxS₁ : x ∉ S₁ := fun h ↦ hS₁_sub h (G.self_mem_closedNeighborSet x)
    have hpre : Subtype.val '' ((Subtype.val : ↥({x}ᶜ : Set V) → V) ⁻¹' S₁) = S₁ := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]
      intro u hu heq; exact hxS₁ (heq ▸ hu)
    rw [maximal_isIndepSet_induce_iff, hpre]
    refine ⟨hS₁_ind, fun w hwx hwS₁ ↦ ?_⟩
    have hw_not_S : Sum.inl w ∉ S := hwS₁
    have hw_ne : Sum.inl w ≠ (Sum.inl x : V ⊕ W) := fun h ↦ hwx (Sum.inl.inj h)
    have hx_not_S : Sum.inl x ∉ S := fun h ↦ hSsub h ((G ⊕g H).self_mem_closedNeighborSet _)
    obtain ⟨u, huS, huw⟩ :=
      ((maximal_isIndepSet_induce_compl_singleton_iff hx_not_S).mp hmax).2
        (Sum.inl w) hw_ne hw_not_S
    rcases u with u₁ | u₂
    · exact ⟨u₁, huS, huw⟩
    · simp at huw
  exact hx S₁ hS₁_sub hS₁_ind hS₁_max

/-- The disjoint union `G ⊕g H` of two vertex decomposable graphs is vertex decomposable. -/
theorem IsVertexDecomposable.sum {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : IsVertexDecomposable G) (hH : IsVertexDecomposable H) :
    IsVertexDecomposable (G ⊕g H) := by
  induction hG generalizing W H with
  | @of_bot V₀ =>
    induction hH with
    | @of_bot W₀ =>
      have hbot : ((⊥ : SimpleGraph V₀) ⊕g (⊥ : SimpleGraph W₀)) = ⊥ := by
        ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp
      rw [hbot]; exact .of_bot
    | @of_shedding W₁ H₁ y hy _ _ ihdel ihlink =>
      have hcomm : ((⊥ : SimpleGraph V₀) ⊕g H₁) ≃g (H₁ ⊕g (⊥ : SimpleGraph V₀)) :=
        isoSumComm (⊥ : SimpleGraph V₀) H₁
      rw [Iso.isVertexDecomposable_iff hcomm]
      have hshed : IsSheddingVertex (H₁ ⊕g (⊥ : SimpleGraph V₀)) (.inl y) :=
        isSheddingVertex_sum_inl hy
      have hdel := Iso.isVertexDecomposable ihdel
        ((isoSumComm (⊥ : SimpleGraph V₀) _).trans (isoSumInduceInl H₁ _ y).symm)
      have hlink := Iso.isVertexDecomposable ihlink
        ((isoSumComm (⊥ : SimpleGraph V₀) _).trans (isoSumInduceLinkInl H₁ _ y).symm)
      exact .of_shedding (.inl y) hshed hdel hlink
  | of_shedding x hx _ _ ihdel ihlink =>
    have hshed : IsSheddingVertex (_ ⊕g H) (.inl x) := isSheddingVertex_sum_inl hx
    have hdel := Iso.isVertexDecomposable (ihdel hH) (isoSumInduceInl _ H x).symm
    have hlink := Iso.isVertexDecomposable (ihlink hH) (isoSumInduceLinkInl _ H x).symm
    exact .of_shedding (.inl x) hshed hdel hlink

end DisjointUnionHelper

/-! ### 2. Chordal Graphs -/

section ChordalGraphs

universe u

private lemma isVertexDecomposable_of_isChordal_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsChordal → IsVertexDecomposable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hG
    classical
    by_cases hbot : G = ⊥
    · rw [hbot]; exact .of_bot
    · have hne : Nonempty V := by
        by_contra! hempty
        exact hbot (Subsingleton.elim _ _)
      obtain ⟨s, hs⟩ := hG.exists_isSimplicial
      by_cases hisol : ∃ y : V, G.Adj s y
      · obtain ⟨y, hsy⟩ := hisol
        have hy_shed : IsSheddingVertex G y := isSheddingVertex_of_isSimplicial_adj hs hsy
        have hdel_card : Nat.card ↥({y}ᶜ : Set V) < n := by
          rw [← hn]
          let _ := Fintype.ofFinite V
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
          have h1 : Fintype.card ↥({y} : Set V) = 1 := by simp
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega
        have hlink_card : Nat.card ↥(G.closedNeighborSet y)ᶜ < n := by
          rw [← hn]
          let _ := Fintype.ofFinite V
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
          have hposV : 0 < Fintype.card V := Fintype.card_pos
          have hpos : 0 < Fintype.card ↥(G.closedNeighborSet y) :=
            Fintype.card_pos_iff.mpr ⟨⟨y, G.self_mem_closedNeighborSet y⟩⟩
          omega
        have hdel := ih _ hdel_card rfl (hG.induce _)
        have hlink := ih _ hlink_card rfl (hG.induce _)
        exact .of_shedding y hy_shed hdel hlink
      · push Not at hisol
        let e : G ≃g (G.induce ({s}ᶜ : Set V) ⊕g (⊥ : SimpleGraph Unit)) :=
          { toEquiv :=
            { toFun := fun v ↦ if hv : v = s then .inr () else .inl ⟨v, hv⟩
              invFun := fun
                | .inl ⟨v, _⟩ => v
                | .inr () => s
              left_inv := fun v ↦ by by_cases hv : v = s <;> simp [hv]
              right_inv := fun
                | .inl ⟨v, hv⟩ => by have hvs : v ≠ s := hv; simp [hvs]
                | .inr () => by simp }
            map_rel_iff' := by
              intro a b
              by_cases ha : a = s <;> by_cases hb : b = s
              · simp [ha, hb]
              · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, false_iff]
                exact fun h ↦ hisol b (ha ▸ h)
              · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, false_iff]
                exact fun h ↦ hisol a (hb ▸ h.symm)
              · simp [ha, hb] }
        have hdel_card : Nat.card ↥({s}ᶜ : Set V) < n := by
          rw [← hn]
          let _ := Fintype.ofFinite V
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_compl_set]
          have h1 : Fintype.card ↥({s} : Set V) = 1 := by simp
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega
        have hdel := ih _ hdel_card rfl (hG.induce _)
        exact Iso.isVertexDecomposable (hdel.sum .of_bot) e.symm

/-- Every finite chordal simple graph is vertex decomposable. -/
theorem IsChordal.isVertexDecomposable {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : IsVertexDecomposable G :=
  isVertexDecomposable_of_isChordal_aux (Nat.card V) rfl hG

/-- Every finite chordal simple graph is shellable. -/
theorem IsChordal.isShellableGraph {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) : IsShellableGraph G :=
  (IsChordal.isVertexDecomposable hG).isShellableGraph

end ChordalGraphs

/-! ### 3. Cycle Graphs -/

section CycleGraphs

open SimpleGraph

private lemma cycleGraph_three_isVertexDecomposable :
    IsVertexDecomposable (cycleGraph 3) := by
  have htop : cycleGraph 3 = (⊤ : SimpleGraph (Fin 3)) := by
    ext a b
    revert a b; decide
  rw [htop]
  exact isVertexDecomposable_top

private lemma fin5_cases (u : Fin 5) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by
  revert u; decide

private lemma cycleGraph_five_isVertexDecomposable :
    IsVertexDecomposable (cycleGraph 5) := by
  have hshed0 : IsSheddingVertex (cycleGraph 5) 0 := by
    rw [isSheddingVertex_iff]
    intro S hSsub hSind
    have h0 : (0 : Fin 5) ∉ S := fun h ↦ hSsub h ((cycleGraph 5).self_mem_closedNeighborSet 0)
    have h1 : (1 : Fin 5) ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
    have h4 : (4 : Fin 5) ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
    by_cases h2 : (2 : Fin 5) ∈ S
    · refine ⟨4, by decide, h4, fun u hu hadj ↦ ?_⟩
      rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
      · exact h0 hu
      · exact h1 hu
      · exact (by decide : ¬ (cycleGraph 5).Adj 2 4) hadj
      · exact hSind h2 hu (by decide) (by decide)
      · exact h4 hu
    · refine ⟨1, by decide, h1, fun u hu hadj ↦ ?_⟩
      rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
      · exact h0 hu
      · exact h1 hu
      · exact h2 hu
      · exact (by decide : ¬ (cycleGraph 5).Adj 3 1) hadj
      · exact h4 hu
  let G₁ := (cycleGraph 5).induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))
  let v₂ : ↥({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨2, by decide⟩
  let v₃ : ↥({(0 : Fin 5)}ᶜ : Set (Fin 5)) := ⟨3, by decide⟩
  have hshed2 : IsSheddingVertex G₁ v₂ := by
    rw [isSheddingVertex_iff]
    intro S hSsub _
    have h2 : v₂ ∉ S := fun h ↦ hSsub h (G₁.self_mem_closedNeighborSet v₂)
    have h1 : (⟨1, by decide⟩ : ↥({(0 : Fin 5)}ᶜ : Set (Fin 5))) ∉ S :=
      fun h ↦ hSsub h (Or.inr (by decide))
    have h3 : v₃ ∉ S := fun h ↦ hSsub h (Or.inr (by decide))
    refine ⟨⟨1, by decide⟩, by decide, h1, fun ⟨u, hu0⟩ hu hadj ↦ ?_⟩
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
    · exact hu0 rfl
    · exact h1 hu
    · exact h2 hu
    · exact h3 hu
    · exact (by decide : ¬ (cycleGraph 5).Adj 4 1) hadj
  let G₂ := G₁.induce ({v₂}ᶜ : Set ↥({(0 : Fin 5)}ᶜ : Set (Fin 5)))
  let w₃ : ↥({v₂}ᶜ : Set ↥({(0 : Fin 5)}ᶜ : Set (Fin 5))) := ⟨v₃, by decide⟩
  have hshed3 : IsSheddingVertex G₂ w₃ := by
    rw [isSheddingVertex_iff]
    intro S hSsub _
    have h3 : w₃ ∉ S := fun h ↦ hSsub h (G₂.self_mem_closedNeighborSet w₃)
    have h4 : (⟨⟨4, by decide⟩, by decide⟩ :
        ↥({v₂}ᶜ : Set ↥({(0 : Fin 5)}ᶜ : Set (Fin 5)))) ∉ S :=
      fun h ↦ hSsub h (Or.inr (by decide))
    refine ⟨⟨⟨4, by decide⟩, by decide⟩, by decide, h4, fun ⟨⟨u, hu0⟩, hu2⟩ hu hadj ↦ ?_⟩
    rcases fin5_cases u with rfl | rfl | rfl | rfl | rfl
    · exact hu0 rfl
    · exact (by decide : ¬ (cycleGraph 5).Adj 1 4) hadj
    · exact hu2 (Subtype.ext rfl)
    · exact h3 hu
    · exact h4 hu
  have hG₂_del : IsVertexDecomposable (G₂.induce ({w₃}ᶜ)) := by
    have hbot : G₂.induce ({w₃}ᶜ) = ⊥ := by
      ext ⟨⟨⟨a, ha0⟩, ha2⟩, ha3⟩ ⟨⟨⟨b, hb0⟩, hb2⟩, hb3⟩
      simp only [G₂, G₁, bot_adj, SimpleGraph.induce_adj, iff_false]
      intro hadj
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact ha0 rfl
        | exact hb0 rfl
        | exact ha2 (Subtype.ext rfl)
        | exact hb2 (Subtype.ext rfl)
        | exact ha3 (Subtype.ext (Subtype.ext rfl))
        | exact hb3 (Subtype.ext (Subtype.ext rfl))
        | exact (by decide : ¬ (cycleGraph 5).Adj _ _) hadj
    rw [hbot]; exact .of_bot
  have hG₂_link : IsVertexDecomposable (G₂.induce (G₂.closedNeighborSet w₃)ᶜ) := by
    have hbot : G₂.induce (G₂.closedNeighborSet w₃)ᶜ = ⊥ := by
      ext ⟨⟨⟨a, ha0⟩, ha2⟩, haN⟩ ⟨⟨⟨b, hb0⟩, hb2⟩, hbN⟩
      simp only [G₂, G₁, bot_adj, SimpleGraph.induce_adj, iff_false]
      intro hadj
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact ha0 rfl
        | exact hb0 rfl
        | exact ha2 (Subtype.ext rfl)
        | exact hb2 (Subtype.ext rfl)
        | exact haN (Or.inl (Subtype.ext (Subtype.ext rfl)))
        | exact hbN (Or.inl (Subtype.ext (Subtype.ext rfl)))
        | exact haN (Or.inr (by decide : (cycleGraph 5).Adj 3 4))
        | exact hbN (Or.inr (by decide : (cycleGraph 5).Adj 3 4))
        | exact (by decide : ¬ (cycleGraph 5).Adj _ _) hadj
    rw [hbot]; exact .of_bot
  have hG₁_link : IsVertexDecomposable (G₁.induce (G₁.closedNeighborSet v₂)ᶜ) := by
    have hbot : G₁.induce (G₁.closedNeighborSet v₂)ᶜ = ⊥ := by
      ext ⟨⟨a, ha0⟩, haN⟩ ⟨⟨b, hb0⟩, hbN⟩
      simp only [G₁, bot_adj, SimpleGraph.induce_adj, iff_false]
      intro hadj
      rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact ha0 rfl
        | exact hb0 rfl
        | exact haN (Or.inl (Subtype.ext rfl))
        | exact hbN (Or.inl (Subtype.ext rfl))
        | exact haN (Or.inr (by decide : (cycleGraph 5).Adj 2 1))
        | exact hbN (Or.inr (by decide : (cycleGraph 5).Adj 2 1))
        | exact haN (Or.inr (by decide : (cycleGraph 5).Adj 2 3))
        | exact hbN (Or.inr (by decide : (cycleGraph 5).Adj 2 3))
        | exact (by decide : ¬ (cycleGraph 5).Adj _ _) hadj
    rw [hbot]; exact .of_bot
  have hG₁_vd : IsVertexDecomposable G₁ :=
    .of_shedding v₂ hshed2 (.of_shedding w₃ hshed3 hG₂_del hG₂_link) hG₁_link
  have hlink0_vd : IsVertexDecomposable
      ((cycleGraph 5).induce ((cycleGraph 5).closedNeighborSet 0)ᶜ) := by
    let e : (⊤ : SimpleGraph (Fin 2)) ≃g
        ((cycleGraph 5).induce ((cycleGraph 5).closedNeighborSet 0)ᶜ) :=
      { toEquiv :=
        { toFun := fun i ↦ if i = 0 then ⟨2, by rintro (h | h) <;> revert h <;> decide⟩
            else ⟨3, by rintro (h | h) <;> revert h <;> decide⟩
          invFun := fun x ↦ if x.1 = 2 then 0 else 1
          left_inv := fun i ↦ by revert i; decide
          right_inv := fun ⟨x, hx⟩ ↦ by
            apply Subtype.ext
            rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl
            · exact False.elim (hx (Or.inl rfl))
            · exact False.elim (hx (Or.inr (by decide)))
            · rfl
            · rfl
            · exact False.elim (hx (Or.inr (by decide))) }
        map_rel_iff' := by
          intro a b
          simp only [Equiv.coe_fn_mk, top_adj, SimpleGraph.induce_adj]
          revert a b; decide }
    exact Iso.isVertexDecomposable (isVertexDecomposable_top (V := Fin 2)) e
  exact .of_shedding 0 hshed0 hG₁_vd hlink0_vd

private lemma fin_val_sub_of_le {n : ℕ} [NeZero n] {a b : Fin n} (h : b.val ≤ a.val) :
    (a - b).val = a.val - b.val := by
  let c : Fin n := ⟨a.val - b.val, by have := a.isLt; omega⟩
  have hcb : c + b = a := by
    apply Fin.ext
    rw [Fin.val_add, Nat.mod_eq_of_lt (by have := a.isLt; dsimp [c]; omega)]
    dsimp [c]; omega
  rw [← eq_sub_of_add_eq hcb]

private lemma fin_val_neg_of_pos {n : ℕ} [NeZero n] {a : Fin n} (h : 0 < a.val) :
    (-a).val = n - a.val := by
  let c : Fin n := ⟨n - a.val, by have := a.isLt; omega⟩
  have hca : c + a = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero]
    have : c.val + a.val = n := by have := a.isLt; dsimp [c]; omega
    rw [this, Nat.mod_self]
  rw [neg_eq_of_add_eq_zero_left hca]

private lemma not_isShellable_cycleGraph_even_aux {n k : ℕ} [NeZero n] (hn_eq : n = 2 * k)
    (hk : 2 ≤ k) : ¬ IsShellableGraph (cycleGraph n) := by
  intro ⟨m, F, hFacet, _, hSurj, hExch⟩
  let A : Set (Fin n) := {v | v.val % 2 = 0}
  let B : Set (Fin n) := {v | v.val % 2 = 1}
  have hn3 : 3 ≤ n := by omega
  have hValOne : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hValTwo : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have h11 : (1 : Fin n) + 1 = 2 := Fin.ext (by
    rw [Fin.val_add, hValOne, hValTwo, Nat.mod_eq_of_lt (by omega)])
  have hMod2_add_one : ∀ u : Fin n, (u + 1).val % 2 ≠ u.val % 2 := by
    intro u
    have hu_lt := u.isLt
    rw [Fin.val_add, hValOne]
    by_cases hlt : u.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : u.val + 1 = n := by omega
      rw [this, Nat.mod_self]; omega
  have hMax : ∀ p : ℕ, p < 2 →
      Maximal (cycleGraph n).IsIndepSet {v : Fin n | v.val % 2 = p} := by
    intro p hp
    rw [maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun w hw ↦ ?_⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact hMod2_add_one u (hv.trans hu.symm)
      · exact hMod2_add_one v (hu.trans hv.symm)
    · refine ⟨w + 1, ?_, (TauCeti.cycleGraph_adj_add_one hn3 w).symm⟩
      have := hMod2_add_one w
      change (w + 1).val % 2 = p
      change ¬ w.val % 2 = p at hw
      omega
  have hNoSingle : ∀ p : ℕ, p < 2 → ∀ {C : Set (Fin n)},
      Maximal (cycleGraph n).IsIndepSet C → ∀ v : Fin n,
        {v : Fin n | v.val % 2 = p} \ C ≠ {v} := by
    intro p _ C hC v heq
    let S : Set (Fin n) := {w | w.val % 2 = p}
    have hvS : v ∈ S := by
      have : v ∈ ({v} : Set (Fin n)) := rfl; rw [← heq] at this; exact this.1
    have hvC : v ∉ C := by
      have : v ∈ ({v} : Set (Fin n)) := rfl; rw [← heq] at this; exact this.2
    have hSub : S \ {v} ⊆ C := by
      intro w ⟨hwS, hwv⟩
      by_contra hwC
      have hw_diff : w ∈ S \ C := ⟨hwS, hwC⟩
      rw [heq, Set.mem_singleton_iff] at hw_diff; exact hwv hw_diff
    have hv2_mod : ∀ u : Fin n, (u + 2).val % 2 = u.val % 2 := by
      intro u
      have hu_lt := u.isLt
      rw [Fin.val_add, hValTwo]
      by_cases hlt : u.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hge : n ≤ u.val + 2 := by omega
        have hlt2 : u.val + 2 - n < n := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; omega
    have h2ne : (2 : Fin n) ≠ 0 := by
      intro h; have := congrArg Fin.val h; rw [hValTwo, Fin.val_zero] at this; omega
    have hvp2 : v + 2 ∈ C :=
      hSub ⟨(hv2_mod v).trans hvS, fun h ↦ h2ne (add_left_cancel (h.trans (add_zero v).symm))⟩
    have hvm2 : v - 2 ∈ C := by
      refine hSub ⟨?_, fun h ↦ h2ne (sub_eq_self.mp h)⟩
      have := hv2_mod (v - 2)
      rw [sub_add_cancel] at this
      exact this.symm.trans hvS
    obtain ⟨u, huC, huv⟩ :=
      (maximal_isIndepSet_iff_forall_exists_adj.mp hC).2 v hvC
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with hvu | huv'
    · have hu_eq : u = v - 1 := eq_sub_of_add_eq hvu.symm
      subst u
      have hadj : (cycleGraph n).Adj (v - 2) (v - 1) := by
        have h1 : (v - 2) + 1 = v - 1 := by rw [← h11]; abel
        rw [← h1]
        exact TauCeti.cycleGraph_adj_add_one hn3 (v - 2)
      exact hC.prop hvm2 huC hadj.ne hadj
    · subst u
      have hadj : (cycleGraph n).Adj (v + 1) (v + 2) := by
        have h1 : (v + 1) + 1 = v + 2 := by rw [add_assoc, h11]
        rw [← h1]
        exact TauCeti.cycleGraph_adj_add_one hn3 (v + 1)
      exact hC.prop huC hvp2 hadj.ne hadj
  obtain ⟨i, hi⟩ := hSurj A (hMax 0 (by omega))
  obtain ⟨j, hj⟩ := hSurj B (hMax 1 (by omega))
  have hij_ne : i ≠ j := by
    intro hij; subst hij
    have h0A : (0 : Fin n) ∈ A := by simp [A]
    have h0B : (0 : Fin n) ∈ B := (hi.symm.trans hj) ▸ h0A
    simp [B] at h0B
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · obtain ⟨v, _, l, _, hdiff⟩ := hExch hij
    rw [hj] at hdiff
    exact hNoSingle 1 (by omega) (hFacet l) v hdiff
  · obtain ⟨v, _, l, _, hdiff⟩ := hExch hji
    rw [hi] at hdiff
    exact hNoSingle 0 (by omega) (hFacet l) v hdiff

private lemma impossible_cycle_order {n k m : ℕ} [NeZero n] (hn_eq : n = 2 * k + 1) (hk : 3 ≤ k)
    {g : Fin n → Fin m}
    (hg_inj : Function.Injective g)
    (hg0 : ∀ t : Fin n, t ≠ 0 → g 0 < g t)
    (h1 : ∀ t : Fin n, t ≠ 0 → g (t + 1) < g t ∨ g (t - 1) < g t)
    (hp2 : ∀ t : Fin n, g (t + 2) < g t → g (t + 1) < g t)
    (hm2 : ∀ t : Fin n, g (t - 2) < g t → g (t - 1) < g t) : False := by
  classical
  have hn : 7 ≤ n := by omega
  have hValZero : (0 : Fin n).val = 0 := rfl
  have hValOne : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hValTwo : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have h11 : (1 : Fin n) + 1 = 2 := Fin.ext (by
    rw [Fin.val_add, hValOne, hValTwo, Nat.mod_eq_of_lt (by omega)])
  have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [hValOne, hValZero] at this; omega
  have h2ne0 : (2 : Fin n) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [hValTwo, hValZero] at this; omega
  have h2ne1 : (2 : Fin n) ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; rw [hValTwo, hValOne] at this; omega
  obtain ⟨x, _, hx_max⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  have h_lt_x : ∀ t : Fin n, t ≠ x → g t < g x := fun t htx ↦
    lt_of_le_of_ne (hx_max t (Finset.mem_univ t)) (fun h ↦ htx (hg_inj h))
  have hx0 : x ≠ 0 := fun h ↦ by
    subst x; exact lt_irrefl _ (lt_trans (hg0 1 h1ne0) (h_lt_x 1 h1ne0))
  have herase_ne : (Finset.univ.erase x).Nonempty :=
    ⟨0, Finset.mem_erase.mpr ⟨hx0.symm, Finset.mem_univ 0⟩⟩
  obtain ⟨y, hy_mem, hy_max⟩ := Finset.exists_max_image (Finset.univ.erase x) g herase_ne
  have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
  have h_lt_y : ∀ t : Fin n, t ≠ x → t ≠ y → g t < g y := fun t htx hty ↦
    lt_of_le_of_ne (hy_max t (Finset.mem_erase.mpr ⟨htx, Finset.mem_univ t⟩))
      (fun h ↦ hty (hg_inj h))
  have hy0 : y ≠ 0 := fun h ↦ by
    subst y
    let z : Fin n := if x = 1 then 2 else 1
    have hz0 : z ≠ 0 := by
      dsimp only [z]; split_ifs
      · exact h2ne0
      · exact h1ne0
    have hzx : z ≠ x := by
      dsimp only [z]; split_ifs with hx1
      · rw [hx1]; exact h2ne1
      · exact Ne.symm hx1
    exact lt_irrefl _ (lt_trans (hg0 z hz0) (h_lt_y z hzx hz0))
  have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
  have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
  have hxy_val : x.val ≠ y.val := fun h ↦ hyx (Fin.ext h.symm)
  obtain ⟨a, b, ha_pos, hab_lt, hb_lt, h_val_xy⟩ :
      ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b < n ∧
        ∀ t : Fin n, (t.val = a ∨ t.val = b) ↔ (t = x ∨ t = y) := by
    rcases lt_or_gt_of_ne hxy_val with hlt | hgt
    · refine ⟨x.val, y.val, hx_pos, hlt, y.isLt, fun t ↦ ?_⟩
      exact ⟨fun h ↦ h.imp Fin.ext Fin.ext, fun h ↦ h.imp (congrArg Fin.val) (congrArg Fin.val)⟩
    · refine ⟨y.val, x.val, hy_pos, hgt, x.isLt, fun t ↦ ?_⟩
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with h1 | h2
        · exact Or.inr (Fin.ext h1)
        · exact Or.inl (Fin.ext h2)
      · rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
  have hb_eq : b = a + 1 := by
    by_contra hne_ab
    have ha1_lt : a + 1 < b := by omega
    let w₀ : Fin n := ⟨a + 1, by omega⟩
    have hw₀_val : w₀.val = a + 1 := rfl
    let S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n ↦ a < t.val ∧ t.val < b)
    have hS_ne : S.Nonempty := ⟨w₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hw₀_val]; omega, by rw [hw₀_val]; exact ha1_lt⟩⟩
    obtain ⟨z, hzS, hz_min⟩ := Finset.exists_min_image S g hS_ne
    obtain ⟨_, hza, hzb⟩ := Finset.mem_filter.mp hzS
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, hValZero] at hza; omega
    have hz_not_xy : z ≠ x ∧ z ≠ y := by
      have : ¬ (z.val = a ∨ z.val = b) := by omega
      rwa [h_val_xy, not_or] at this
    have hm1_val : (z - 1).val = z.val - 1 :=
      fin_val_sub_of_le (by rw [hValOne]; omega) |>.trans (by rw [hValOne])
    have hp1_val : (z + 1).val = z.val + 1 := by
      rw [Fin.val_add, hValOne, Nat.mod_eq_of_lt (by omega)]
    have hgt_m1 : g z < g (z - 1) := by
      by_cases hm1a : (z - 1).val = a
      · rcases (h_val_xy (z - 1)).mp (Or.inl hm1a) with hzx | hzy
        · rw [hzx]; exact h_lt_x z hz_not_xy.1
        · rw [hzy]; exact h_lt_y z hz_not_xy.1 hz_not_xy.2
      · have hm1S : z - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
        have hm1_ne : z - 1 ≠ z := fun h ↦ by have := congrArg Fin.val h; omega
        exact lt_of_le_of_ne (hz_min (z - 1) hm1S) (fun h ↦ hm1_ne (hg_inj h).symm)
    have hgt_p1 : g z < g (z + 1) := by
      by_cases hp1b : (z + 1).val = b
      · rcases (h_val_xy (z + 1)).mp (Or.inr hp1b) with hzx | hzy
        · rw [hzx]; exact h_lt_x z hz_not_xy.1
        · rw [hzy]; exact h_lt_y z hz_not_xy.1 hz_not_xy.2
      · have hp1S : z + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
        have hp1_ne : z + 1 ≠ z := fun h ↦ by have := congrArg Fin.val h; omega
        exact lt_of_le_of_ne (hz_min (z + 1) hp1S) (fun h ↦ hp1_ne (hg_inj h).symm)
    rcases h1 z hz0 with hp | hm
    · exact lt_irrefl _ (lt_trans hp hgt_p1)
    · exact lt_irrefl _ (lt_trans hm hgt_m1)
  let u : Fin n := ⟨a, by omega⟩
  have hu_val : u.val = a := rfl
  have hu1_val : (u + 1).val = b := by
    rw [Fin.val_add, hu_val, hValOne, Nat.mod_eq_of_lt (by omega)]; exact hb_eq.symm
  rcases (h_val_xy u).mp (Or.inl hu_val) with hux | huy
  · have hu1y : u + 1 = y := by
      rcases (h_val_xy (u + 1)).mp (Or.inr hu1_val) with h1 | h1
      · exfalso; have := congrArg Fin.val (h1.trans hux.symm); omega
      · exact h1
    have hm1_not_xy : u - 1 ≠ x ∧ u - 1 ≠ y := by
      have hm1_val : (u - 1).val = a - 1 := by
        rw [fin_val_sub_of_le (by rw [hu_val, hValOne]; exact ha_pos), hu_val, hValOne]
      rw [← not_or, ← h_val_xy]; omega
    have hlt_m2 : g ((u + 1) - 2) < g (u + 1) := by
      have hsub : (u + 1) - 2 = u - 1 := by rw [← h11]; abel
      rw [hsub, hu1y]
      exact h_lt_y (u - 1) hm1_not_xy.1 hm1_not_xy.2
    have hlt_m1 : g u < g (u + 1) := by
      have := hm2 (u + 1) hlt_m2; rwa [add_sub_cancel_right] at this
    have hxy_g : g x < g y := by rwa [← hux, ← hu1y]
    exact lt_irrefl _ (lt_trans hxy_g (h_lt_x y hyx))
  · have hu1x : u + 1 = x := by
      rcases (h_val_xy (u + 1)).mp (Or.inr hu1_val) with h1 | h1
      · exact h1
      · exfalso; have := congrArg Fin.val (h1.trans huy.symm); omega
    have hp2_not_xy : u + 2 ≠ x ∧ u + 2 ≠ y := by
      rw [← not_or, ← h_val_xy, Fin.val_add, hu_val, hValTwo]
      by_cases hlt : a + 2 < n
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hge : n ≤ a + 2 := by omega
        have hlt2 : a + 2 - n < n := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]; omega
    have hlt_p2 : g (u + 2) < g u := by
      have : g (u + 2) < g y := h_lt_y (u + 2) hp2_not_xy.1 hp2_not_xy.2
      rwa [← huy] at this
    have hlt_p1 : g (u + 1) < g u := hp2 u hlt_p2
    have hxy_g : g x < g y := by rwa [← hu1x, ← huy]
    exact lt_irrefl _ (lt_trans hxy_g (h_lt_x y hyx))

private lemma not_isShellable_cycleGraph_odd_aux {n k : ℕ} [NeZero n] (hn_eq : n = 2 * k + 1)
    (hk : 3 ≤ k) : ¬ IsShellableGraph (cycleGraph n) := by
  intro ⟨m, F, hFacet, hInj, hSurj, hExch⟩
  have hn : 7 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let M : Fin n → Set (Fin n) := fun r ↦
    {v : Fin n | (v - r).val % 2 = 0 ∧ (v - r).val < 2 * k}
  have hValOne : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hValTwo : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have hValThree : (3 : Fin n).val = 3 := by change 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)
  have h11 : (1 : Fin n) + 1 = 2 := Fin.ext (by
    rw [Fin.val_add, hValOne, hValTwo]; exact Nat.mod_eq_of_lt (by omega))
  have h21 : (2 : Fin n) + 1 = 3 := Fin.ext (by
    rw [Fin.val_add, hValTwo, hValOne, hValThree]; exact Nat.mod_eq_of_lt (by omega))
  have hM_max : ∀ r : Fin n, Maximal (cycleGraph n).IsIndepSet (M r) := by
    intro r
    rw [maximal_isIndepSet_iff_forall_exists_adj]
    refine ⟨fun u ⟨hu_even, hu_lt⟩ v ⟨hv_even, hv_lt⟩ _ hadj ↦ ?_, fun w hw ↦ ?_⟩
    · have hadj' : ∀ {a b : Fin n}, a ∈ M r → b ∈ M r → b = a + 1 → False := by
        intro a b ⟨ha_e, ha_lt⟩ ⟨hb_e, _⟩ hba
        have hba' : b - r = (a - r) + 1 := by rw [hba]; abel
        have hval := congrArg Fin.val hba'
        rw [Fin.val_add, hValOne, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hvu | huv
      · exact hadj' ⟨hu_even, hu_lt⟩ ⟨hv_even, hv_lt⟩ hvu
      · exact hadj' ⟨hv_even, hv_lt⟩ ⟨hu_even, hu_lt⟩ huv
    · change ¬ ((w - r).val % 2 = 0 ∧ (w - r).val < 2 * k) at hw
      have hlt := (w - r).isLt
      by_cases h2k : (w - r).val = 2 * k
      · refine ⟨r, ⟨by rw [sub_self, Fin.val_zero], by rw [sub_self, Fin.val_zero]; omega⟩, ?_⟩
        have hw_eq : w + 1 = r := by
          let c2k : Fin n := ⟨2 * k, by omega⟩
          have h1 : w - r = c2k := Fin.ext h2k
          have hw2 : w = r + c2k := eq_add_of_sub_eq' h1
          have h2k1 : c2k + 1 = 0 := by
            apply Fin.ext
            rw [Fin.val_add, hValOne, show c2k.val + 1 = n by dsimp [c2k]; omega,
              Nat.mod_self, Fin.val_zero]
          calc w + 1 = r + (c2k + 1) := by rw [hw2, add_assoc]
            _ = r := by rw [h2k1, add_zero]
        simpa [hw_eq] using (TauCeti.cycleGraph_adj_add_one hn3 w).symm
      · have hw_pos : 1 ≤ (w - r).val := by omega
        refine ⟨w - 1, ?_, ?_⟩
        · have hsub : (w - 1) - r = (w - r) - 1 := by abel
          have h1 : ((w - 1) - r).val = (w - r).val - 1 := by
            rw [hsub, fin_val_sub_of_le (by rw [hValOne]; exact hw_pos), hValOne]
          change ((w - 1) - r).val % 2 = 0 ∧ ((w - 1) - r).val < 2 * k
          rw [h1]; omega
        · have h1 : (w - 1) + 1 = w := sub_add_cancel w 1
          have hadj := TauCeti.cycleGraph_adj_add_one hn3 (w - 1)
          rw [h1] at hadj; exact hadj
  have hM_single : ∀ r : Fin n, ∀ {C : Set (Fin n)}, Maximal (cycleGraph n).IsIndepSet C →
      C ≠ M r → ∀ v : Fin n, M r \ C = {v} →
        (v = r ∧ C = M (r + 2)) ∨ (v = r - 3 ∧ C = M (r - 2)) := by
    intro r C hC _ v heq
    have hvM : v ∈ M r := by
      have : v ∈ ({v} : Set (Fin n)) := rfl; rw [← heq] at this; exact this.1
    have hvC : v ∉ C := by
      have : v ∈ ({v} : Set (Fin n)) := rfl; rw [← heq] at this; exact this.2
    have hSub : M r \ {v} ⊆ C := by
      intro w ⟨hwM, hwv⟩
      by_contra hwC
      have hw_diff : w ∈ M r \ C := ⟨hwM, hwC⟩
      rw [heq, Set.mem_singleton_iff] at hw_diff; exact hwv hw_diff
    have h2ne : (2 : Fin n) ≠ 0 := by
      intro h; have := congrArg Fin.val h; rw [hValTwo, Fin.val_zero] at this; omega
    rcases hvM with ⟨hv_e, hv_lt⟩
    have hvp2_if : (v - r).val + 2 < 2 * k → v + 2 ∈ C := by
      intro hlt; refine hSub ⟨?_, fun h ↦ h2ne (add_left_cancel (h.trans (add_zero v).symm))⟩
      have hsub : (v + 2) - r = (v - r) + 2 := by abel
      have hmod : ((v - r).val + 2) % n = (v - r).val + 2 := Nat.mod_eq_of_lt (by omega)
      change ((v + 2) - r).val % 2 = 0 ∧ ((v + 2) - r).val < 2 * k
      rw [hsub, Fin.val_add, hValTwo, hmod]
      exact ⟨by omega, hlt⟩
    have hvm2_if : 2 ≤ (v - r).val → v - 2 ∈ C := by
      intro hge; refine hSub ⟨?_, fun h ↦ h2ne (sub_eq_self.mp h)⟩
      have hsub : (v - 2) - r = (v - r) - 2 := by abel
      change ((v - 2) - r).val % 2 = 0 ∧ ((v - 2) - r).val < 2 * k
      rw [hsub, fin_val_sub_of_le (by rw [hValTwo]; exact hge), hValTwo]
      omega
    obtain ⟨u, huC, huv⟩ := (maximal_isIndepSet_iff_forall_exists_adj.mp hC).2 v hvC
    by_cases hv0 : (v - r).val = 0
    · have hvr : v = r := eq_of_sub_eq_zero (Fin.ext (by simpa using hv0))
      subst v
      have hr2C : r + 2 ∈ C := hvp2_if (by rw [sub_self, Fin.val_zero]; omega)
      have hr1_not_C : r + 1 ∉ C := fun h ↦ by
        have hadj : (cycleGraph n).Adj (r + 1) (r + 2) := by
          have h1 : (r + 1) + 1 = r + 2 := by rw [add_assoc, h11]
          rw [← h1]; exact TauCeti.cycleGraph_adj_add_one hn3 (r + 1)
        exact hC.prop h hr2C hadj.ne hadj
      have hur1 : u = r - 1 := by
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with hru | hur
        · exact eq_sub_of_add_eq hru.symm
        · exact False.elim (hr1_not_C (hur ▸ huC))
      subst u
      have hsubM : M (r + 2) ⊆ C := by
        intro w ⟨hw_e, hw_lt⟩
        by_cases hw_last : w = r - 1
        · exact hw_last ▸ huC
        · refine hSub ⟨?_, fun hwr ↦ ?_⟩
          · have hdif : w - r = (w - (r + 2)) + 2 := by abel
            have hne_2k2 : (w - (r + 2)).val ≠ 2 * k - 2 := by
              intro h; apply hw_last; apply eq_of_sub_eq_zero; apply Fin.ext
              have h1 : w - (r - 1) = (w - (r + 2)) + 3 := by rw [← h21]; abel
              rw [h1, Fin.val_add, hValThree, h, show 2 * k - 2 + 3 = n by omega,
                Nat.mod_self, Fin.val_zero]
            have hlt_w : (w - (r + 2)).val + 2 < 2 * k := by omega
            have hmod : ((w - (r + 2)).val + 2) % n = (w - (r + 2)).val + 2 :=
              Nat.mod_eq_of_lt (by omega)
            change ((w - r).val % 2 = 0 ∧ (w - r).val < 2 * k)
            rw [hdif, Fin.val_add, hValTwo, hmod]
            exact ⟨by omega, hlt_w⟩
          · rw [Set.mem_singleton_iff] at hwr
            rw [hwr] at hw_e
            have hsub0 : r - (r + 2) = -(2 : Fin n) := by abel
            have hval0 : (-(2 : Fin n)).val = n - 2 :=
              fin_val_neg_of_pos (by rw [hValTwo]; omega) |>.trans (by rw [hValTwo])
            rw [hsub0, hval0] at hw_e; omega
      exact Or.inl ⟨rfl, Set.Subset.antisymm ((hM_max (r + 2)).2 hC.prop hsubM) hsubM⟩
    · by_cases hvlast : (v - r).val = 2 * k - 2
      · have hv_eq : v = r - 3 := by
          apply eq_of_sub_eq_zero
          have h1 : v - (r - 3) = (v - r) + 3 := by abel
          apply Fin.ext
          rw [h1, Fin.val_add, hValThree, hvlast, show 2 * k - 2 + 3 = n by omega,
            Nat.mod_self, Fin.val_zero]
        have hvm2C : v - 2 ∈ C := hvm2_if (by omega)
        have hvm1_not_C : v - 1 ∉ C := fun h ↦ by
          have hadj : (cycleGraph n).Adj (v - 2) (v - 1) := by
            have h1 : (v - 2) + 1 = v - 1 := by rw [← h11]; abel
            rw [← h1]; exact TauCeti.cycleGraph_adj_add_one hn3 (v - 2)
          exact hC.prop hvm2C h hadj.ne hadj
        have huv1 : u = v + 1 := by
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with hvu' | huv'
          · exact False.elim (hvm1_not_C (eq_sub_of_add_eq hvu'.symm ▸ huC))
          · exact huv'
        have hu_eq : u = r - 2 := by rw [huv1, hv_eq, ← h21]; abel
        have hrm2C : r - 2 ∈ C := hu_eq ▸ huC
        have hsubM : M (r - 2) ⊆ C := by
          intro w ⟨hw_e, hw_lt⟩
          by_cases hw_first : w = r - 2
          · exact hw_first ▸ hrm2C
          · refine hSub ⟨?_, fun hwv ↦ ?_⟩
            · have hpos : 2 ≤ (w - (r - 2)).val := by
                rcases Nat.eq_zero_or_pos (w - (r - 2)).val with h0 | hpos
                · exfalso; apply hw_first; exact eq_of_sub_eq_zero (Fin.ext h0)
                · omega
              have hdif : w - r = (w - (r - 2)) - 2 := by abel
              change (w - r).val % 2 = 0 ∧ (w - r).val < 2 * k
              rw [hdif, fin_val_sub_of_le (by rw [hValTwo]; exact hpos), hValTwo]
              omega
            · rw [Set.mem_singleton_iff] at hwv
              rw [hwv, hv_eq] at hw_lt
              have hsub1 : (r - 3) - (r - 2) = -(1 : Fin n) := by rw [← h21]; abel
              have hval1 : (-(1 : Fin n)).val = n - 1 :=
                fin_val_neg_of_pos (by rw [hValOne]; omega) |>.trans (by rw [hValOne])
              rw [hsub1, hval1] at hw_lt; omega
        exact Or.inr ⟨hv_eq, Set.Subset.antisymm ((hM_max (r - 2)).2 hC.prop hsubM) hsubM⟩
      · exfalso
        have hvp2C : v + 2 ∈ C := hvp2_if (by omega)
        have hvm2C : v - 2 ∈ C := hvm2_if (by omega)
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with hvu | huv'
        · have hu_eq : u = v - 1 := eq_sub_of_add_eq hvu.symm
          subst u
          have hadj : (cycleGraph n).Adj (v - 2) (v - 1) := by
            have h1 : (v - 2) + 1 = v - 1 := by rw [← h11]; abel
            rw [← h1]; exact TauCeti.cycleGraph_adj_add_one hn3 (v - 2)
          exact hC.prop hvm2C huC hadj.ne hadj
        · subst u
          have hadj : (cycleGraph n).Adj (v + 1) (v + 2) := by
            have h1 : (v + 1) + 1 = v + 2 := by rw [add_assoc, h11]
            rw [← h1]; exact TauCeti.cycleGraph_adj_add_one hn3 (v + 1)
          exact hC.prop huC hvp2C hadj.ne hadj
  have hM_inj : Function.Injective M := by
    intro r₁ r₂ heq
    have hrm1 : r₁ - 1 ∉ M r₁ := by
      change ¬ ((r₁ - 1 - r₁).val % 2 = 0 ∧ (r₁ - 1 - r₁).val < 2 * k)
      have hsub : r₁ - 1 - r₁ = -(1 : Fin n) := by abel
      have hval : (-(1 : Fin n)).val = n - 1 :=
        fin_val_neg_of_pos (by rw [hValOne]; omega) |>.trans (by rw [hValOne])
      rw [hsub, hval]; omega
    have hrm2 : r₁ - 2 ∉ M r₁ := by
      change ¬ ((r₁ - 2 - r₁).val % 2 = 0 ∧ (r₁ - 2 - r₁).val < 2 * k)
      have hsub : r₁ - 2 - r₁ = -(2 : Fin n) := by abel
      have hval : (-(2 : Fin n)).val = n - 2 :=
        fin_val_neg_of_pos (by rw [hValTwo]; omega) |>.trans (by rw [hValTwo])
      rw [hsub, hval]; omega
    have hx_not : r₁ - 2 ∉ M r₂ := heq ▸ hrm2
    have hx1_not : (r₁ - 2) + 1 ∉ M r₂ := by
      have : (r₁ - 2) + 1 = r₁ - 1 := by rw [← h11]; abel
      rw [this]; exact heq ▸ hrm1
    change ¬ ((r₁ - 2 - r₂).val % 2 = 0 ∧ (r₁ - 2 - r₂).val < 2 * k) at hx_not
    change ¬ (((r₁ - 2) + 1 - r₂).val % 2 = 0 ∧ ((r₁ - 2) + 1 - r₂).val < 2 * k) at hx1_not
    have hlt := (r₁ - 2 - r₂).isLt
    have hne_2k : (r₁ - 2 - r₂).val ≠ 2 * k := by
      intro h2k; apply hx1_not
      have hsub : (r₁ - 2) + 1 - r₂ = (r₁ - 2 - r₂) + 1 := by abel
      rw [hsub, Fin.val_add, h2k, hValOne, show 2 * k + 1 = n from hn_eq.symm, Nat.mod_self]
      omega
    have hodd : (r₁ - 2 - r₂).val % 2 = 1 := by omega
    have hp1_val : ((r₁ - 2) + 1 - r₂).val = (r₁ - 2 - r₂).val + 1 := by
      have hsub : (r₁ - 2) + 1 - r₂ = (r₁ - 2 - r₂) + 1 := by abel
      rw [hsub, Fin.val_add, hValOne, Nat.mod_eq_of_lt (by omega)]
    have heq_2k1 : (r₁ - 2 - r₂).val = 2 * k - 1 := by
      rw [hp1_val] at hx1_not; omega
    have hdiff0 : (r₁ - 2) - (r₂ - 2) = 0 := by
      apply Fin.ext
      have hsub : (r₁ - 2) - (r₂ - 2) = (r₁ - 2 - r₂) + 2 := by abel
      rw [hsub, Fin.val_add, heq_2k1, hValTwo, show 2 * k - 1 + 2 = n by omega,
        Nat.mod_self, Fin.val_zero]
    have hm2_eq : r₁ - 2 = r₂ - 2 := eq_of_sub_eq_zero hdiff0
    exact sub_left_inj.mp hm2_eq
  classical
  choose idx hidx using fun r : Fin n ↦ hSurj (M r) (hM_max r)
  have hidx_inj : Function.Injective idx := fun r₁ r₂ h ↦
    hM_inj (by rw [← hidx r₁, ← hidx r₂, h])
  have hRule1 : ∀ r s : Fin n, idx s < idx r →
      idx (r + 2) < idx r ∨ idx (r - 2) < idx r := by
    intro r s hsr
    obtain ⟨v, _, l, hlr, hdiff⟩ := hExch hsr
    rw [hidx r] at hdiff
    have hlne : F l ≠ M r := fun h ↦ hlr.ne (hInj (h.trans (hidx r).symm))
    rcases hM_single r (hFacet l) hlne v hdiff with ⟨_, hl_eq⟩ | ⟨_, hl_eq⟩
    · left; exact hInj (hl_eq.trans (hidx (r + 2)).symm) ▸ hlr
    · right; exact hInj (hl_eq.trans (hidx (r - 2)).symm) ▸ hlr
  have hValFour : (4 : Fin n).val = 4 := by change 4 % n = 4; exact Nat.mod_eq_of_lt (by omega)
  have h22 : (2 : Fin n) + 2 = 4 := Fin.ext (by
    rw [Fin.val_add, hValTwo, hValFour]; exact Nat.mod_eq_of_lt (by omega))
  have hRulePlus4 : ∀ r : Fin n, idx (r + 4) < idx r → idx (r + 2) < idx r := by
    intro r hlt4
    obtain ⟨v, ⟨_, hvM4⟩, l, hlr, hdiff⟩ := hExch hlt4
    rw [hidx r] at hdiff; rw [hidx (r + 4)] at hvM4
    have hlne : F l ≠ M r := fun h ↦ hlr.ne (hInj (h.trans (hidx r).symm))
    rcases hM_single r (hFacet l) hlne v hdiff with ⟨_, hl_eq⟩ | ⟨hvr3, _⟩
    · exact hInj (hl_eq.trans (hidx (r + 2)).symm) ▸ hlr
    · exfalso; apply hvM4; rw [hvr3]
      have hsub : (r - 3) - (r + 4) = -((3 : Fin n) + 4) := by abel
      change ((r - 3 - (r + 4)).val % 2 = 0 ∧ (r - 3 - (r + 4)).val < 2 * k)
      by_cases hn7 : n = 7
      · have h34_0 : (3 : Fin n) + 4 = 0 := Fin.ext (by
          rw [Fin.val_add, hValThree, hValFour, show 3 + 4 = n by omega, Nat.mod_self,
            Fin.val_zero])
        rw [hsub, h34_0, neg_zero, Fin.val_zero]; omega
      · have h34_val : ((3 : Fin n) + 4).val = 7 := by
          rw [Fin.val_add, hValThree, hValFour]; exact Nat.mod_eq_of_lt (by omega)
        have hneg7 : (-((3 : Fin n) + 4)).val = n - 7 :=
          fin_val_neg_of_pos (by rw [h34_val]; omega) |>.trans (by rw [h34_val])
        rw [hsub, hneg7]; omega
  have hRuleMinus4 : ∀ r : Fin n, idx (r - 4) < idx r → idx (r - 2) < idx r := by
    intro r hlt4
    obtain ⟨v, ⟨_, hvM4⟩, l, hlr, hdiff⟩ := hExch hlt4
    rw [hidx r] at hdiff; rw [hidx (r - 4)] at hvM4
    have hlne : F l ≠ M r := fun h ↦ hlr.ne (hInj (h.trans (hidx r).symm))
    rcases hM_single r (hFacet l) hlne v hdiff with ⟨hvr, _⟩ | ⟨_, hl_eq⟩
    · exfalso; apply hvM4; rw [hvr]
      have hsub : r - (r - 4) = (4 : Fin n) := by abel
      change ((r - (r - 4)).val % 2 = 0 ∧ (r - (r - 4)).val < 2 * k)
      rw [hsub, hValFour]; omega
    · exact hInj (hl_eq.trans (hidx (r - 2)).symm) ▸ hlr
  obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image Finset.univ idx ⟨0, Finset.mem_univ 0⟩
  let φ : Fin n → Fin n := fun t ↦ r₀ + (t + t)
  have hnsmul_n : ∀ t : Fin n, n • t = 0 := by
    intro t
    have hval : ∀ m : ℕ, (m • t).val = (m * t.val) % n := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [succ_nsmul, Fin.val_add, ihm, Nat.mod_add_mod, ← Nat.succ_mul]
    apply Fin.ext
    rw [hval n, Nat.mul_mod_right, Fin.val_zero]
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    have h2 : (2 : ℕ) • t₁ = (2 : ℕ) • t₂ := by
      simpa [two_nsmul] using add_left_cancel h
    have hk2 : (k + 1) • ((2 : ℕ) • t₁) = (k + 1) • ((2 : ℕ) • t₂) := congrArg _ h2
    rw [← mul_nsmul', ← mul_nsmul', show (k + 1) * 2 = n + 1 by omega,
      succ_nsmul, succ_nsmul, hnsmul_n, hnsmul_n, zero_add, zero_add] at hk2
    exact hk2
  let g : Fin n → Fin m := fun t ↦ idx (φ t)
  have hg_inj : Function.Injective g := hidx_inj.comp hφ_inj
  have hg0 : ∀ t : Fin n, t ≠ 0 → g 0 < g t := fun t ht0 ↦ by
    have hφ0 : φ 0 = r₀ := by simp [φ]
    refine lt_of_le_of_ne ?_ (fun h ↦ ht0 (hg_inj h).symm)
    change idx (φ 0) ≤ idx (φ t)
    rw [hφ0]; exact hr₀_min (φ t) (Finset.mem_univ _)
  exact impossible_cycle_order hn_eq hk hg_inj hg0
    (fun t ht0 ↦ by
      have hsr : idx r₀ < idx (φ t) := by simpa [g, φ] using hg0 t ht0
      have hp1 : φ (t + 1) = φ t + 2 := by dsimp [φ]; rw [← h11]; abel
      have hm1 : φ (t - 1) = φ t - 2 := by dsimp [φ]; rw [← h11]; abel
      simpa [g, hp1, hm1] using hRule1 (φ t) r₀ hsr)
    (fun t hlt ↦ by
      have hp2 : φ (t + 2) = φ t + 4 := by dsimp [φ]; rw [← h22]; abel
      have hp1 : φ (t + 1) = φ t + 2 := by dsimp [φ]; rw [← h11]; abel
      simpa [g, hp1] using hRulePlus4 (φ t) (by simpa [g, hp2] using hlt))
    (fun t hlt ↦ by
      have hm2 : φ (t - 2) = φ t - 4 := by dsimp [φ]; rw [← h22]; abel
      have hm1 : φ (t - 1) = φ t - 2 := by dsimp [φ]; rw [← h11]; abel
      simpa [g, hm1] using hRuleMinus4 (φ t) (by simpa [g, hm2] using hlt))

/-- For $n \ge 3$, the cycle graph $C_n$ is shellable if and only if $n = 3$ or $n = 5$. -/
theorem isShellableGraph_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsShellableGraph (cycleGraph n) ↔ n = 3 ∨ n = 5 := by
  constructor
  · intro hS
    have : NeZero n := ⟨by omega⟩
    by_cases h3 : n = 3
    · exact Or.inl h3
    by_cases h5 : n = 5
    · exact Or.inr h5
    exfalso
    rcases Nat.even_or_odd' n with ⟨k, h2k | h2k1⟩
    · exact not_isShellable_cycleGraph_even_aux h2k (by omega) hS
    · exact not_isShellable_cycleGraph_odd_aux h2k1 (by omega) hS
  · rintro (rfl | rfl)
    · exact cycleGraph_three_isVertexDecomposable.isShellableGraph
    · exact cycleGraph_five_isVertexDecomposable.isShellableGraph

/-- For $n \ge 3$, the cycle graph $C_n$ is vertex decomposable if and only if $n = 3$ or
$n = 5$. -/
theorem isVertexDecomposable_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    IsVertexDecomposable (cycleGraph n) ↔ n = 3 ∨ n = 5 := by
  refine ⟨fun hVD ↦ (isShellableGraph_cycleGraph_iff hn).mp hVD.isShellableGraph, ?_⟩
  rintro (rfl | rfl)
  · exact cycleGraph_three_isVertexDecomposable
  · exact cycleGraph_five_isVertexDecomposable

end CycleGraphs

end Papers.arxiv_2306_07354

end
