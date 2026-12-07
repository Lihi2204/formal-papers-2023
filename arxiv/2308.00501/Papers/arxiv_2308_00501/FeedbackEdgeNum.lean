module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.WBDDPathRule

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 6: Feedback Edge Number Surgery Invariance

Establishes induced-subgraph monotonicity (`fesNum_induce_le`), leaf-gadget invariance
(`fesNum_leafGadgetGraph_eq`), and path-replacement invariance (`fesNum_pathReplaceGraph_eq`) for
`PaperLib`'s `SimpleGraph.fesNum` (reusing `SimpleGraph.fesNum_add_card_verts` and
`SimpleGraph.Iso.fesNum_eq` from `PaperLib.Combinatorics.SimpleGraph.TwoCoreExt`).

## Main results

* `Papers.«arxiv-2308.00501».fesNum_induce_le`: induced-subgraph monotonicity.
* `Papers.«arxiv-2308.00501».fesNum_leafGadgetGraph_eq`: leaf-gadget invariance.
* `Papers.«arxiv-2308.00501».fesNum_pathReplaceGraph_eq`: path-replacement invariance.
-/

public section

namespace Papers.arxiv_2308_00501

open SimpleGraph

variable {V W : Type*}

/-! ### Induced-subgraph, leaf-gadget, and path-replacement invariance of `SimpleGraph.fesNum` -/

/-- Induced subgraphs never increase `SimpleGraph.fesNum`. -/
theorem fesNum_induce_le [Finite V] (G : SimpleGraph V)
    (S : Set V) :
    SimpleGraph.fesNum (G.induce S) ≤ SimpleGraph.fesNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨F, hF, hFcard⟩ := SimpleGraph.exists_finset_isFeedbackEdgeSet_card_eq_fesNum G
  rw [SimpleGraph.isFeedbackEdgeSet_iff] at hF
  let emb : Sym2 S ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let F' : Finset (Sym2 S) := (F.preimage emb (fun _ _ _ _ h => emb.injective h)).filter
    fun e => e ∈ (G.induce S).edgeSet
  have hcard : F'.card ≤ F.card :=
    (Finset.card_filter_le _ _).trans
      (Finset.card_le_card_of_injOn emb (fun _ hx => Finset.mem_preimage.mp hx)
        (fun _ _ _ _ h => emb.injective h))
  have hF' : SimpleGraph.IsFeedbackEdgeSet (G.induce S) (F' : Set (Sym2 S)) := by
    refine SimpleGraph.isFeedbackEdgeSet_iff.mpr ⟨fun e he => (Finset.mem_filter.mp he).2, ?_⟩
    -- Embedding `(G.induce S).deleteEdges F'` into `G.deleteEdges F` via `Subtype.val`.
    let hom : ((G.induce S).deleteEdges (F' : Set (Sym2 S))) →g (G.deleteEdges (F : Set (Sym2 V)))
      :=
      ⟨Subtype.val, fun {u v} h => by
        simp only [deleteEdges_adj, induce_adj, Finset.mem_coe, F', Finset.mem_filter,
          Finset.mem_preimage, mem_edgeSet, emb, Function.Embedding.coeFn_mk] at h ⊢
        refine ⟨h.1, fun hmem => h.2 ⟨?_, h.1⟩⟩
        simpa [Sym2.map_mk] using hmem⟩
    intro v c hc
    have hmap := hc.map (f := hom) Subtype.val_injective
    exact hF.2 _ hmap
  exact (SimpleGraph.fesNum_le_card_of_isFeedbackEdgeSet hF').trans (hcard.trans hFcard.le)

/-- Attaching `w v` degree-1 leaves to each vertex `v` preserves `SimpleGraph.fesNum`
identically. -/
theorem fesNum_leafGadgetGraph_eq [Finite V] (G : SimpleGraph V) (w : V → ℕ) :
    SimpleGraph.fesNum (leafGadgetGraph G w) = SimpleGraph.fesNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set G' := leafGadgetGraph G w
  have hV : Fintype.card (V ⊕ Σ v : V, Fin (w v)) =
      Fintype.card V + Fintype.card (Σ v : V, Fin (w v)) := Fintype.card_sum
  -- Partition `G'.edgeFinset` into original edges `G.edgeFinset` and one leaf edge per leaf.
  let embG : Sym2 V ↪ Sym2 (V ⊕ Σ v : V, Fin (w v)) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let embL : (Σ v : V, Fin (w v)) ↪ Sym2 (V ⊕ Σ v : V, Fin (w v)) :=
    ⟨fun lt => s(Sum.inl lt.1, Sum.inr lt), fun a b h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Sum.inr.inj hr
      · cases hl⟩
  have hE_eq : G'.edgeFinset = G.edgeFinset.map embG ∪ Finset.univ.map embL := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        true_and]
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          rw [leafGadgetGraph_adj_inl_inl]
          constructor
          · intro h; left; exact ⟨s(u, v), h, rfl⟩
          · rintro (⟨e0, he0, heq⟩ | ⟨lt, heq⟩)
            · induction e0 using Sym2.ind with
              | _ x y =>
                change s(Sum.inl x, Sum.inl y) = s(Sum.inl u, Sum.inl v) at heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · rw [← Sum.inl.inj hx, ← Sum.inl.inj hy]; exact he0
                · rw [← Sum.inl.inj hx, ← Sum.inl.inj hy]; exact he0.symm
            · change s(Sum.inl lt.1, Sum.inr lt) = s(Sum.inl u, Sum.inl v) at heq
              rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        | inr lt =>
          rw [leafGadgetGraph_adj_inl_inr]
          constructor
          · rintro rfl; right; exact ⟨lt, rfl⟩
          · rintro (⟨e0, _, heq⟩ | ⟨lt', heq⟩)
            · induction e0 using Sym2.ind with
              | _ x y =>
                change s(Sum.inl x, Sum.inl y) = s(Sum.inl u, Sum.inr lt) at heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
            · change s(Sum.inl lt'.1, Sum.inr lt') = s(Sum.inl u, Sum.inr lt) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hl, hr⟩ | ⟨hl, _⟩
              · rw [← Sum.inl.inj hl, ← Sum.inr.inj hr]
              · cases hl
      | inr lt =>
        cases b with
        | inl u =>
          rw [leafGadgetGraph_adj_inr_inl]
          constructor
          · rintro rfl; right; exact ⟨lt, Sym2.eq_swap⟩
          · rintro (⟨e0, _, heq⟩ | ⟨lt', heq⟩)
            · induction e0 using Sym2.ind with
              | _ x y =>
                change s(Sum.inl x, Sum.inl y) = s(Sum.inr lt, Sum.inl u) at heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
            · change s(Sum.inl lt'.1, Sum.inr lt') = s(Sum.inr lt, Sum.inl u) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hl, _⟩ | ⟨hl, hr⟩
              · cases hl
              · rw [← Sum.inl.inj hl, ← Sum.inr.inj hr]
        | inr lt2 =>
          rw [leafGadgetGraph_adj_inr_inr]
          constructor
          · intro h; exact h.elim
          · rintro (⟨e0, _, heq⟩ | ⟨lt', heq⟩)
            · induction e0 using Sym2.ind with
              | _ x y =>
                change s(Sum.inl x, Sum.inl y) = s(Sum.inr lt, Sum.inr lt2) at heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
            · change s(Sum.inl lt'.1, Sum.inr lt') = s(Sum.inr lt, Sum.inr lt2) at heq
              rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hE_disj : Disjoint (G.edgeFinset.map embG) (Finset.univ.map embL) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨e0, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨lt, _, heq⟩ := Finset.mem_map.mp h2
    induction e0 using Sym2.ind with
    | _ x y =>
      change s(Sum.inl lt.1, Sum.inr lt) = s(Sum.inl x, Sum.inl y) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hE : G'.edgeFinset.card = G.edgeFinset.card + Fintype.card (Σ v : V, Fin (w v)) := by
    rw [hE_eq, Finset.card_union_of_disjoint hE_disj, Finset.card_map, Finset.card_map,
      Finset.card_univ]
  -- Connected components are in bijection via `Sum.inl` and projection `proj`.
  let proj : (V ⊕ Σ v : V, Fin (w v)) → V := fun z =>
    match z with | Sum.inl v => v | Sum.inr lt => lt.1
  have hreach_proj : ∀ a b, G'.Reachable a b → G.Reachable (proj a) (proj b) := by
    intro a b ⟨q⟩
    induction q with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have hstep : G.Reachable (proj x) (proj y) := by
        cases x with
        | inl u =>
          cases y with
          | inl v => exact (leafGadgetGraph_adj_inl_inl.mp hxy).reachable
          | inr lt => dsimp only [proj]; rw [leafGadgetGraph_adj_inl_inr.mp hxy]
        | inr lt =>
          cases y with
          | inl v => dsimp only [proj]; rw [leafGadgetGraph_adj_inr_inl.mp hxy]
          | inr lt2 => exact (leafGadgetGraph_adj_inr_inr.mp hxy).elim
      exact hstep.trans ih
  have hreach_inl : ∀ u v, G.Reachable u v → G'.Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v ⟨q⟩
    induction q with
    | nil => rfl
    | cons hxy _ ih => exact (leafGadgetGraph_adj_inl_inl.mpr hxy).reachable.trans ih
  have hCC : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent := by
    refine Nat.card_congr
      { toFun := ConnectedComponent.lift (fun z => G.connectedComponentMk (proj z))
          (fun _ _ h _ => ConnectedComponent.sound (hreach_proj _ _ h.reachable))
        invFun := ConnectedComponent.lift (fun v => G'.connectedComponentMk (Sum.inl v))
          (fun _ _ h _ => ConnectedComponent.sound (hreach_inl _ _ h.reachable))
        left_inv := fun c => c.ind fun z => by
          cases z with
          | inl v => rfl
          | inr lt =>
            exact ConnectedComponent.sound (leafGadgetGraph_adj_inl_inr.mpr rfl).reachable
        right_inv := fun c => c.ind fun v => rfl }
  have h1 := SimpleGraph.fesNum_add_card_verts G'
  have h2 := SimpleGraph.fesNum_add_card_verts G
  omega

/-- Replacing an inner-degree-2 path `p` (`5 ≤ ℓ`) by a path of length `ℓ'` (`5 ≤ ℓ'`) preserves
`SimpleGraph.fesNum` (`SimpleGraph.fesNum G' = SimpleGraph.fesNum G`). -/
theorem fesNum_pathReplaceGraph_eq [Finite V] {G : SimpleGraph V}
    {ℓ ℓ' : ℕ} {p : Fin ℓ ↪ V}
    (hp : IsInnerDegTwoPath G ℓ p) (hℓ' : 5 ≤ ℓ') :
    SimpleGraph.fesNum (pathReplaceGraph G ℓ ℓ' hp.five_le hℓ' p) = SimpleGraph.fesNum G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hℓ, hadj, hnbr⟩ := isInnerDegTwoPath_iff.mp hp
  set G' := pathReplaceGraph G ℓ ℓ' hℓ hℓ' p
  -- Use the cyclomatic identity `fen + |V| = |E| + ω`!
  -- 1. Vertex count delta: `|V'| + (ℓ - 2) = |V| + (ℓ' - 2)`
  let innerFin : Finset V := (Finset.univ.filter fun i : Fin ℓ => 0 < i.1 ∧ i.1 + 1 < ℓ).image p
  have hinner_iff : ∀ v : V, v ∈ innerFin ↔ v ∈ pathInnerSet ℓ p := by
    intro v; simp [innerFin, mem_pathInnerSet_iff, and_assoc]
  have hinner_card : innerFin.card = ℓ - 2 := by
    rw [Finset.card_image_of_injective _ p.injective]
    let e : Fin (ℓ - 2) ≃ { i : Fin ℓ // 0 < i.1 ∧ i.1 + 1 < ℓ } :=
      { toFun := fun j => ⟨⟨j.1 + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
        invFun := fun i => ⟨i.1.1 - 1, by omega⟩
        left_inv := fun j => Fin.ext (by dsimp only; omega)
        right_inv := fun i => Subtype.ext (Fin.ext (by dsimp only; omega)) }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_subtype] at h1
    exact h1.symm
  have hv_delta : Fintype.card ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) + (ℓ - 2) =
      Fintype.card V + (ℓ' - 2) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have hcompl : Fintype.card { v : V // v ∉ pathInnerSet ℓ p } + innerFin.card =
        Fintype.card V := by
      have h1 : Fintype.card { v : V // v ∉ pathInnerSet ℓ p } = (Finset.univ \ innerFin).card := by
        rw [Fintype.card_subtype]
        congr 1; ext v; simp [hinner_iff]
      rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    omega
  -- 2. Edge count delta: `|E'| + (ℓ - 1) = |E| + (ℓ' - 1)`
  let pEdges : Finset (Sym2 V) :=
    (Finset.univ : Finset (Fin (ℓ - 1))).image fun i => s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩)
  have hpEdges_sub : pEdges ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (hadj ⟨i.1, by omega⟩ (by dsimp only; omega))
  have hpEdges_card : pEdges.card = ℓ - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (p.injective h1); dsimp only at this; exact Fin.ext this
      · have ha := congrArg Fin.val (p.injective h1)
        have hb := congrArg Fin.val (p.injective h2)
        dsimp only at ha hb; omega
  let pEdges' : Finset (Sym2 ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2))) :=
    (Finset.univ : Finset (Fin (ℓ' - 1))).image fun i =>
      s(if h0 : i.1 = 0 then
          Sum.inl ⟨p ⟨0, by omega⟩, by
            intro hm; obtain ⟨j, hj0, _, hjp⟩ := mem_pathInnerSet_iff.mp hm
            have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega⟩
        else Sum.inr ⟨i.1 - 1, by omega⟩,
        if h1 : i.1 + 1 = ℓ' - 1 then
          Sum.inl ⟨p ⟨ℓ - 1, by omega⟩, by
            intro hm; obtain ⟨j, _, hj1, hjp⟩ := mem_pathInnerSet_iff.mp hm
            have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega⟩
        else Sum.inr ⟨i.1, by omega⟩)
  have hpEdges'_sub : pEdges' ⊆ G'.edgeFinset := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    rw [mem_edgeFinset, mem_edgeSet]
    dsimp only [G']
    split_ifs with h0 h1
    · omega
    · exact pathReplaceGraph_adj_inl_inr.mpr (Or.inl ⟨rfl, by dsimp only; omega⟩)
    · exact pathReplaceGraph_adj_inr_inl.mpr (Or.inr ⟨rfl, by dsimp only; omega⟩)
    · exact pathReplaceGraph_adj_inr_inr.mpr (Or.inl (by dsimp only; omega))
  have hpEdges'_card : pEdges'.card = ℓ' - 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
        · exact Fin.ext (by omega)
        · simp only [hi0, hj0, ↓reduceDIte] at h1; cases h1
        · simp only [hi0, hj0, ↓reduceDIte] at h1; cases h1
        · simp only [hi0, hj0, ↓reduceDIte] at h1
          have hv := congrArg Fin.val (Sum.inr.inj h1); dsimp only at hv; exact Fin.ext (by omega)
      · by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceDIte] at h1
          by_cases hj1 : j.1 + 1 = ℓ' - 1
          · simp only [hj1, ↓reduceDIte] at h1
            have hp' := congrArg Fin.val (p.injective (congrArg Subtype.val (Sum.inl.inj h1)))
            dsimp only at hp'; omega
          · simp only [hj1, ↓reduceDIte] at h1; cases h1
        · by_cases hj1 : j.1 + 1 = ℓ' - 1
          · simp only [hi0, hj1, ↓reduceDIte] at h1; cases h1
          · simp only [hi0, hj1, ↓reduceDIte] at h1
            have hv1 := congrArg Fin.val (Sum.inr.inj h1); dsimp only at hv1
            by_cases hi1 : i.1 + 1 = ℓ' - 1 <;> by_cases hj0 : j.1 = 0
            · omega
            · simp only [hi1, hj0, ↓reduceDIte] at h2; cases h2
            · simp only [hi1, hj0, ↓reduceDIte] at h2; cases h2
            · simp only [hi1, hj0, ↓reduceDIte] at h2
              have hv2 := congrArg Fin.val (Sum.inr.inj h2); dsimp only at hv2; omega
  -- Outside edges of `G` and `G'` are in bijection via `Sym2.map (Sum.inl ∘ Subtype.mk)`!
  let embOut : Sym2 { v : V // v ∉ pathInnerSet ℓ p } ↪
      Sym2 ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let embIn : Sym2 { v : V // v ∉ pathInnerSet ℓ p } ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let Eout : Finset (Sym2 { v : V // v ∉ pathInnerSet ℓ p }) :=
    (G.induce (pathInnerSet ℓ p)ᶜ).edgeFinset
  have hG_edges_eq : G.edgeFinset \ pEdges = Eout.map embIn := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_map, Eout, embIn,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hadj_uv, hnotp⟩
        have hu : u ∉ pathInnerSet ℓ p := by
          intro hmem; obtain ⟨i, hi0, hi1, rfl⟩ := mem_pathInnerSet_iff.mp hmem
          have hnb := hnbr i hi0 hi1
          have hvmem : v ∈ G.neighborSet (p i) := hadj_uv
          rw [hnb] at hvmem
          rcases hvmem with rfl | rfl
          · exact hnotp (Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, by
              have hEq : (⟨i.1 - 1 + 1, by omega⟩ : Fin ℓ) = i := Fin.ext (by dsimp only; omega)
              rw [hEq, Sym2.eq_swap]⟩)
          · exact hnotp (Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        have hv : v ∉ pathInnerSet ℓ p := by
          intro hmem; obtain ⟨i, hi0, hi1, rfl⟩ := mem_pathInnerSet_iff.mp hmem
          have hnb := hnbr i hi0 hi1
          have humem : u ∈ G.neighborSet (p i) := hadj_uv.symm
          rw [hnb] at humem
          rcases humem with rfl | rfl
          · exact hnotp (Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, by
              have hEq : (⟨i.1 - 1 + 1, by omega⟩ : Fin ℓ) = i := Fin.ext (by dsimp only; omega)
              rw [hEq]⟩)
          · exact hnotp (Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, by
              rw [Sym2.eq_swap]⟩)
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj_uv, by simp [Sym2.map_mk]⟩
      · rintro ⟨e0, he0, heq⟩
        induction e0 using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          have hadj_xy : G.Adj x.1 y.1 := he0
          refine ⟨?_, ?_⟩
          · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj_xy
            · exact hadj_xy.symm
          · intro hp_mem
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp_mem
            rw [Sym2.eq_iff] at hi
            -- Either `i.1 > 0` (so `p i` is inner) or `i.1 = 0` (so `p 1` is inner)!
            have hcase : ∀ a b : V, (a ∉ pathInnerSet ℓ p ∧ b ∉ pathInnerSet ℓ p) →
                (a = p ⟨i.1, by omega⟩ ∧ b = p ⟨i.1 + 1, by omega⟩) → False := by
              intro a b ⟨ha, hb⟩ ⟨h1, h2⟩
              by_cases hi0 : i.1 = 0
              · exact hb (mem_pathInnerSet_iff.mpr ⟨⟨1, by omega⟩, by dsimp only; omega,
                  by dsimp only; omega,
                    by rw [h2]; exact congrArg p (Fin.ext (by dsimp only; omega))⟩)
              · exact ha (mem_pathInnerSet_iff.mpr ⟨⟨i.1, by omega⟩, by dsimp only; omega,
                  by dsimp only; omega, h1.symm⟩)
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hcase _ _ ⟨x.2, y.2⟩ ⟨h1.symm, h2.symm⟩
            · exact hcase _ _ ⟨y.2, x.2⟩ ⟨h1.symm, h2.symm⟩
            · exact hcase _ _ ⟨y.2, x.2⟩ ⟨h1.symm, h2.symm⟩
            · exact hcase _ _ ⟨x.2, y.2⟩ ⟨h1.symm, h2.symm⟩
  have hG'_edges_eq : G'.edgeFinset \ pEdges' = Eout.map embOut := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_map, Eout, embOut,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hadj_ab, hnotp⟩
        cases a with
        | inl x =>
          cases b with
          | inl y => exact ⟨s(x, y), pathReplaceGraph_adj_inl_inl.mp hadj_ab, rfl⟩
          | inr j =>
            exfalso; rw [pathReplaceGraph_adj_inl_inr] at hadj_ab
            rcases hadj_ab with ⟨hx0, hj0⟩ | ⟨hxl, hjl⟩
            · refine hnotp (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩)
              simp only [↓reduceDIte, show ¬ ((0 : ℕ) + 1 = ℓ' - 1) by omega]
              have hxe : x = ⟨p ⟨0, by omega⟩, hx0 ▸ x.2⟩ := Subtype.ext hx0
              have hje : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hxe, hje]
            · refine hnotp (Finset.mem_image.mpr ⟨⟨ℓ' - 2, by omega⟩, Finset.mem_univ _, ?_⟩)
              have hne0 : ℓ' - 2 ≠ 0 := by omega
              have heql : (ℓ' - 2) + 1 = ℓ' - 1 := by omega
              simp only [hne0, ↓reduceDIte, heql]
              have hxe : x = ⟨p ⟨ℓ - 1, by omega⟩, hxl ▸ x.2⟩ := Subtype.ext hxl
              have hje : j = ⟨ℓ' - 2 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hxe, hje, Sym2.eq_swap]
        | inr i =>
          cases b with
          | inl y =>
            exfalso; rw [pathReplaceGraph_adj_inr_inl] at hadj_ab
            rcases hadj_ab with ⟨hy0, hi0⟩ | ⟨hyl, hil⟩
            · refine hnotp (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩)
              simp only [↓reduceDIte, show ¬ ((0 : ℕ) + 1 = ℓ' - 1) by omega]
              have hye : y = ⟨p ⟨0, by omega⟩, hy0 ▸ y.2⟩ := Subtype.ext hy0
              have hie : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hye, hie, Sym2.eq_swap]
            · refine hnotp (Finset.mem_image.mpr ⟨⟨ℓ' - 2, by omega⟩, Finset.mem_univ _, ?_⟩)
              have hne0 : ℓ' - 2 ≠ 0 := by omega
              have heql : (ℓ' - 2) + 1 = ℓ' - 1 := by omega
              simp only [hne0, ↓reduceDIte, heql]
              have hye : y = ⟨p ⟨ℓ - 1, by omega⟩, hyl ▸ y.2⟩ := Subtype.ext hyl
              have hie : i = ⟨ℓ' - 2 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hye, hie]
          | inr j =>
            exfalso; rw [pathReplaceGraph_adj_inr_inr] at hadj_ab
            rcases hadj_ab with hlt | hgt
            · refine hnotp (Finset.mem_image.mpr ⟨⟨i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩)
              have hne0 : i.1 + 1 ≠ 0 := by omega
              have hnel : (i.1 + 1) + 1 ≠ ℓ' - 1 := by omega
              simp only [hne0, ↓reduceDIte, hnel]
              rw [Sym2.eq_iff]; left
              exact ⟨congrArg Sum.inr (Fin.ext (by dsimp only; omega)),
                congrArg Sum.inr (Fin.ext hlt)⟩
            · refine hnotp (Finset.mem_image.mpr ⟨⟨j.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩)
              have hne0 : j.1 + 1 ≠ 0 := by omega
              have hnel : (j.1 + 1) + 1 ≠ ℓ' - 1 := by omega
              simp only [hne0, ↓reduceDIte, hnel]
              rw [Sym2.eq_iff]; right
              exact ⟨congrArg Sum.inr (Fin.ext (by dsimp only; omega)),
                congrArg Sum.inr (Fin.ext hgt)⟩
      · rintro ⟨e0, he0, heq⟩
        induction e0 using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          refine ⟨?_, ?_⟩
          · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact pathReplaceGraph_adj_inl_inl.mpr he0
            · exact pathReplaceGraph_adj_inl_inl.mpr he0.symm
          · intro hp_mem
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp_mem
            rw [Sym2.eq_iff] at hi
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals split_ifs at h1 h2; omega
  have he_delta : G'.edgeFinset.card + (ℓ - 1) = G.edgeFinset.card + (ℓ' - 1) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hpEdges_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hpEdges'_sub
    rw [hG_edges_eq, Finset.card_map, hpEdges_card] at h1
    rw [hG'_edges_eq, Finset.card_map, hpEdges'_card] at h2
    omega
  -- 3. Connected component bijection `G'.ConnectedComponent ≃ G.ConnectedComponent`!
  have hp0_out : p ⟨0, by omega⟩ ∉ pathInnerSet ℓ p := by
    intro hm; obtain ⟨j, hj0, _, hjp⟩ := mem_pathInnerSet_iff.mp hm
    have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega
  have hpl_out : p ⟨ℓ - 1, by omega⟩ ∉ pathInnerSet ℓ p := by
    intro hm; obtain ⟨j, _, hj1, hjp⟩ := mem_pathInnerSet_iff.mp hm
    have := congrArg Fin.val (p.injective hjp); dsimp only at this; omega
  have hreach_p : ∀ i : Fin ℓ, G.Reachable (p ⟨0, by omega⟩) (p i) := by
    intro i; induction h : i.1 generalizing i with
    | zero =>
      have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this]
    | succ m ih =>
      have hm : m < ℓ := by omega
      have h1 := ih ⟨m, hm⟩ rfl
      have h2 := hadj ⟨m, hm⟩ (by dsimp only; omega)
      have hieq : (⟨m + 1, by omega⟩ : Fin ℓ) = i := Fin.ext h.symm
      rw [hieq] at h2
      exact h1.trans h2.reachable
  have hreach_p' : ∀ j : Fin (ℓ' -
    2), G'.Reachable (Sum.inl ⟨p ⟨0, by omega⟩, hp0_out⟩) (Sum.inr j) := by
    intro j; induction h : j.1 generalizing j with
    | zero =>
      have hjeq : j = ⟨0, by omega⟩ := Fin.ext h; rw [hjeq]
      exact (pathReplaceGraph_adj_inl_inr.mpr (Or.inl ⟨rfl, rfl⟩)).reachable
    | succ m ih =>
      have hm : m < ℓ' - 2 := by omega
      have h1 := ih ⟨m, hm⟩ rfl
      have h2 : G'.Adj (Sum.inr ⟨m, hm⟩) (Sum.inr j) :=
        pathReplaceGraph_adj_inr_inr.mpr (Or.inl (by dsimp only; omega))
      exact h1.trans h2.reachable
  have hreach_ends' : G'.Reachable (Sum.inl ⟨p ⟨0, by omega⟩, hp0_out⟩)
      (Sum.inl ⟨p ⟨ℓ - 1, by omega⟩, hpl_out⟩) :=
    (hreach_p' ⟨ℓ' - 3, by omega⟩).trans
      (pathReplaceGraph_adj_inr_inl.mpr (Or.inr ⟨rfl, rfl⟩)).reachable
  have hreach_out_iff : ∀ x y : { v : V // v ∉ pathInnerSet ℓ p },
      G'.Reachable (Sum.inl x) (Sum.inl y) ↔ G.Reachable x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨w⟩
      -- Map any walk in `G'` between `Sum.inl x` and `Sum.inl y` to reachability in `G`:
      let toG : ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) → V := fun z =>
        match z with | Sum.inl u => u.1 | Sum.inr _ => p ⟨0, by omega⟩
      have hstep : ∀ a b, G'.Adj a b → G.Reachable (toG a) (toG b) := by
        intro a b hab
        cases a with
        | inl u =>
          cases b with
          | inl v => exact (pathReplaceGraph_adj_inl_inl.mp hab).reachable
          | inr j =>
            rw [pathReplaceGraph_adj_inl_inr] at hab
            rcases hab with ⟨hu0, _⟩ | ⟨hul, _⟩
            · dsimp only [toG]; rw [hu0]
            · dsimp only [toG]; rw [hul]; exact (hreach_p ⟨ℓ - 1, by omega⟩).symm
        | inr i =>
          cases b with
          | inl v =>
            rw [pathReplaceGraph_adj_inr_inl] at hab
            rcases hab with ⟨hv0, _⟩ | ⟨hvl, _⟩
            · dsimp only [toG]; rw [hv0]
            · dsimp only [toG]; rw [hvl]; exact hreach_p ⟨ℓ - 1, by omega⟩
          | inr j => dsimp only [toG]; rfl
      have hwalk : ∀ {a b}, G'.Walk a b → G.Reachable (toG a) (toG b) := by
        intro a b q; induction q with
        | nil => rfl
        | cons hadj' _ ih => exact (hstep _ _ hadj').trans ih
      exact hwalk w
    · rintro ⟨w⟩
      let toG' : V → ({ v : V // v ∉ pathInnerSet ℓ p } ⊕ Fin (ℓ' - 2)) := fun v =>
        if hin : v ∈ pathInnerSet ℓ p then Sum.inl ⟨p ⟨0, by omega⟩, hp0_out⟩
        else Sum.inl ⟨v, hin⟩
      have hstep : ∀ u v, G.Adj u v → G'.Reachable (toG' u) (toG' v) := by
        intro u v huv
        by_cases hu : u ∈ pathInnerSet ℓ p
        · by_cases hv : v ∈ pathInnerSet ℓ p
          · simp [toG', hu, hv]
          · simp only [toG', hu, ↓reduceDIte, hv]
            obtain ⟨i, hi0, hi1, rfl⟩ := mem_pathInnerSet_iff.mp hu
            have hvmem : v ∈ G.neighborSet (p i) := huv
            rw [hnbr i hi0 hi1] at hvmem
            rcases hvmem with rfl | rfl
            · by_cases h1 : i.1 - 1 = 0
              · have heq : (⟨i.1 - 1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext h1
                have heq2 : (⟨p ⟨i.1 - 1, by omega⟩, hv⟩ : { v : V // v ∉ pathInnerSet ℓ p }) =
                    ⟨p ⟨0, by omega⟩, hp0_out⟩ := Subtype.ext (congrArg p heq)
                rw [heq2]
              · exact (hv (mem_pathInnerSet_iff.mpr ⟨⟨i.1 -
                1, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩)).elim
            · by_cases h1 : i.1 + 1 = ℓ - 1
              · have heq : (⟨i.1 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext h1
                have heq2 : (⟨p ⟨i.1 + 1, by omega⟩, hv⟩ : { v : V // v ∉ pathInnerSet ℓ p }) =
                    ⟨p ⟨ℓ - 1, by omega⟩, hpl_out⟩ := Subtype.ext (congrArg p heq)
                rw [heq2]; exact hreach_ends'
              · exact (hv (mem_pathInnerSet_iff.mpr ⟨⟨i.1 +
                1, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩)).elim
        · by_cases hv : v ∈ pathInnerSet ℓ p
          · simp only [toG', hu, ↓reduceDIte, hv]
            obtain ⟨i, hi0, hi1, rfl⟩ := mem_pathInnerSet_iff.mp hv
            have humem : u ∈ G.neighborSet (p i) := huv.symm
            rw [hnbr i hi0 hi1] at humem
            rcases humem with rfl | rfl
            · by_cases h1 : i.1 - 1 = 0
              · have heq : (⟨i.1 - 1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := Fin.ext h1
                have heq2 : (⟨p ⟨i.1 - 1, by omega⟩, hu⟩ : { v : V // v ∉ pathInnerSet ℓ p }) =
                    ⟨p ⟨0, by omega⟩, hp0_out⟩ := Subtype.ext (congrArg p heq)
                rw [heq2]
              · exact (hu (mem_pathInnerSet_iff.mpr ⟨⟨i.1 -
                1, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩)).elim
            · by_cases h1 : i.1 + 1 = ℓ - 1
              · have heq : (⟨i.1 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext h1
                have heq2 : (⟨p ⟨i.1 + 1, by omega⟩, hu⟩ : { v : V // v ∉ pathInnerSet ℓ p }) =
                    ⟨p ⟨ℓ - 1, by omega⟩, hpl_out⟩ := Subtype.ext (congrArg p heq)
                rw [heq2]; exact hreach_ends'.symm
              · exact (hu (mem_pathInnerSet_iff.mpr ⟨⟨i.1 +
                1, by omega⟩, by dsimp only; omega, by dsimp only; omega, rfl⟩)).elim
          · simp only [toG', hu, ↓reduceDIte, hv]
            exact (pathReplaceGraph_adj_inl_inl.mpr huv).reachable
      have hwalk : ∀ {u v}, G.Walk u v → G'.Reachable (toG' u) (toG' v) := by
        intro u v q; induction q with
        | nil => rfl
        | cons hadj' _ ih => exact (hstep _ _ hadj').trans ih
      have hres := hwalk w
      simpa [toG', x.2, y.2] using hres
  -- Build equivalence `G'.ConnectedComponent ≃ G.ConnectedComponent`
  let ccToG : G'.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.lift
      (fun z => match z with
        | Sum.inl u => G.connectedComponentMk u.1
        | Sum.inr _ => G.connectedComponentMk (p ⟨0, by omega⟩))
      (fun a b hab _ => by
        cases a with
        | inl u =>
          cases b with
          | inl v => exact ConnectedComponent.sound ((hreach_out_iff u v).mp hab.reachable)
          | inr j =>
            have h1 := hab.reachable.trans (hreach_p' j).symm
            exact ConnectedComponent.sound ((hreach_out_iff u ⟨p ⟨0, by omega⟩, hp0_out⟩).mp h1)
        | inr i =>
          cases b with
          | inl v =>
            have h1 := (hreach_p' i).trans hab.reachable
            exact ConnectedComponent.sound ((hreach_out_iff ⟨p ⟨0, by omega⟩, hp0_out⟩ v).mp h1)
          | inr j => rfl)
  let ccToG' : G.ConnectedComponent → G'.ConnectedComponent :=
    ConnectedComponent.lift
      (fun v => if hin : v ∈ pathInnerSet ℓ p then
          G'.connectedComponentMk (Sum.inl ⟨p ⟨0, by omega⟩, hp0_out⟩)
        else G'.connectedComponentMk (Sum.inl ⟨v, hin⟩))
      (fun u v huv _ => by
        by_cases hu : u ∈ pathInnerSet ℓ p <;> by_cases hv : v ∈ pathInnerSet ℓ p
        · simp [hu, hv]
        · simp only [hu, ↓reduceDIte, hv]
          obtain ⟨i, _, _, rfl⟩ := mem_pathInnerSet_iff.mp hu
          exact ConnectedComponent.sound
            ((hreach_out_iff ⟨p ⟨0, by omega⟩, hp0_out⟩ ⟨v, hv⟩).mpr
              ((hreach_p i).trans huv.reachable))
        · simp only [hu, ↓reduceDIte, hv]
          obtain ⟨i, _, _, rfl⟩ := mem_pathInnerSet_iff.mp hv
          exact ConnectedComponent.sound
            ((hreach_out_iff ⟨u, hu⟩ ⟨p ⟨0, by omega⟩, hp0_out⟩).mpr
              (huv.reachable.trans (hreach_p i).symm))
        · simp only [hu, ↓reduceDIte, hv]
          exact ConnectedComponent.sound ((hreach_out_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr huv.reachable))
  have hccEquiv : G'.ConnectedComponent ≃ G.ConnectedComponent :=
    { toFun := ccToG, invFun := ccToG'
      left_inv := fun c => c.ind fun z => by
        cases z with
        | inl u =>
          change ccToG' (G.connectedComponentMk u.1) = G'.connectedComponentMk (Sum.inl u)
          dsimp only [ccToG', ConnectedComponent.lift_mk]
          simp [u.2]
        | inr j =>
          change ccToG' (G.connectedComponentMk (p ⟨0, by omega⟩)) =
            G'.connectedComponentMk (Sum.inr j)
          dsimp only [ccToG', ConnectedComponent.lift_mk]
          simp only [hp0_out, ↓reduceDIte]
          exact ConnectedComponent.sound (hreach_p' j)
      right_inv := fun c => c.ind fun v => by
        by_cases hv : v ∈ pathInnerSet ℓ p
        · change ccToG (if hin : v ∈ pathInnerSet ℓ p then
              G'.connectedComponentMk (Sum.inl ⟨p ⟨0, by omega⟩, hp0_out⟩)
            else G'.connectedComponentMk (Sum.inl ⟨v, hin⟩)) = G.connectedComponentMk v
          simp only [hv, ↓reduceDIte]
          obtain ⟨i, _, _, rfl⟩ := mem_pathInnerSet_iff.mp hv
          exact ConnectedComponent.sound (hreach_p i)
        · change ccToG (if hin : v ∈ pathInnerSet ℓ p then
              G'.connectedComponentMk (Sum.inl ⟨p ⟨0, by omega⟩, hp0_out⟩)
            else G'.connectedComponentMk (Sum.inl ⟨v, hin⟩)) = G.connectedComponentMk v
          simp [ccToG, hv] }
  have hcc_eq : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr hccEquiv
  have h1 := SimpleGraph.fesNum_add_card_verts G'
  have h2 := SimpleGraph.fesNum_add_card_verts G
  omega

/-- `feedbackEdgeNum G` is attained by a finite feedback edge set `F`. -/
theorem feedbackEdgeNum_attained [Finite V] (G : SimpleGraph V) :
    ∃ F : Finset (Sym2 V),
      Papers.arxiv_2308_00501.IsFeedbackEdgeSet G (F : Set (Sym2 V)) ∧
        F.card = feedbackEdgeNum G :=
  SimpleGraph.exists_finset_isFeedbackEdgeSet_card_eq_fesNum G

/-- Every finite feedback edge set has cardinality at least `feedbackEdgeNum G`. -/
theorem feedbackEdgeNum_le_card {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : Papers.arxiv_2308_00501.IsFeedbackEdgeSet G (F : Set (Sym2 V))) :
    feedbackEdgeNum G ≤ F.card :=
  SimpleGraph.fesNum_le_card_of_isFeedbackEdgeSet hF

/-- Fundamental cyclomatic identity: `feedbackEdgeNum G + |V| = |E| + ω(G)`. -/
theorem feedbackEdgeNum_add_card_verts [Fintype V] (G : SimpleGraph V) [inst : Fintype G.edgeSet] :
    feedbackEdgeNum G + Fintype.card V =
      G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  classical
  have h := SimpleGraph.fesNum_add_card_verts G
  have hcard : (@SimpleGraph.edgeFinset V G inst).card =
      (@SimpleGraph.edgeFinset V G G.fintypeEdgeSet).card := by
    congr 2
    exact Subsingleton.elim _ _
  rw [hcard]
  exact h

/-- Graph isomorphisms preserve `feedbackEdgeNum`. -/
theorem Iso.feedbackEdgeNum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    feedbackEdgeNum G = feedbackEdgeNum H :=
  SimpleGraph.Iso.fesNum_eq e

/-- Induced subgraphs never increase `feedbackEdgeNum`. -/
theorem feedbackEdgeNum_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    feedbackEdgeNum (G.induce S) ≤ feedbackEdgeNum G :=
  fesNum_induce_le G S

/-- Attaching `w v` degree-1 leaves to each vertex `v` preserves `feedbackEdgeNum` identically. -/
theorem feedbackEdgeNum_leafGadgetGraph_eq [Finite V] (G : SimpleGraph V) (w : V → ℕ) :
    feedbackEdgeNum (leafGadgetGraph G w) = feedbackEdgeNum G :=
  fesNum_leafGadgetGraph_eq G w

/-- Replacing an inner-degree-2 path `p` (`5 ≤ ℓ`) by a path of length `ℓ'` (`5 ≤ ℓ'`) preserves
`feedbackEdgeNum` (`feedbackEdgeNum G' = feedbackEdgeNum G`). -/
theorem feedbackEdgeNum_pathReplaceGraph_eq [Finite V] {G : SimpleGraph V}
    {ℓ ℓ' : ℕ} {p : Fin ℓ ↪ V}
    (hp : IsInnerDegTwoPath G ℓ p) (hℓ' : 5 ≤ ℓ') :
    feedbackEdgeNum (pathReplaceGraph G ℓ ℓ' hp.five_le hℓ' p) = feedbackEdgeNum G :=
  fesNum_pathReplaceGraph_eq hp hℓ'

end Papers.arxiv_2308_00501
