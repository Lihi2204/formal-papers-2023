module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.Decompositions
public import PaperLib.Combinatorics.LatinSquare.ShaoWei

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.Graph.EdgeEnds

/-!
# Identical Monochromatic Spanning Trees and Latin Row Set Enumeration

Formalization of Section 3.3 of Asthana and Goyal (`arXiv:2310.19242v2`, *"Rainbow Stars and
Rota's Basis Conjecture for Graphic Matroids"*):

1. When every monochromatic spanning tree `colorClass G c k` shares the same underlying simple
   graph (`HasSameUnderlyingEdges`), unordered rainbow spanning tree decompositions of `(G, c)` are
   in explicit bijection (`rainbowTreeDecompEquivLatinRowSet`) with unordered Latin row sets of
   order `V(G).ncard - 1`. Consequently, `TreesToTrees G c` holds and the exact number of
   decompositions equals `L_{n-1} / (n-1)! = shaoWeiSum (n - 1)`.
2. Concrete verification on the `n`-vertex identical spanning path multigraph
   `identicalPathGraph n` (`n = 4` yielding `2` rainbow tree decompositions while no color class
   is a star).

## Main declarations

* `Papers.arxiv_2310_19242.HasSameUnderlyingEdges`,
  `Papers.arxiv_2310_19242.IsStarAt.hasSameUnderlyingEdges`,
  `Papers.arxiv_2310_19242.IsSpanningStarAt.hasSameUnderlyingEdges`: shared underlying simple
  graph relation and same-center spanning star specialization.
* `Papers.arxiv_2310_19242.rainbowTreeDecompEquivLatinRowSet`,
  `Papers.arxiv_2310_19242.treesToTrees_of_same_underlying_trees`,
  `Papers.arxiv_2310_19242.factorial_mul_card_rainbowTreeDecomp_eq_card_latinSquare`,
  `Papers.arxiv_2310_19242.card_rainbowTreeDecomp_eq_div_factorial`,
  `Papers.arxiv_2310_19242.card_rainbowTreeDecomp_eq_shaoWeiSum`: bijection to
  `LatinSquare.IsLatinRowSet`, `TreesToTrees`, and exact enumeration for identical monochromatic
  spanning trees.
* `Papers.arxiv_2310_19242.identicalPathGraph`,
  `Papers.arxiv_2310_19242.treesToTrees_identicalPathGraph`,
  `Papers.arxiv_2310_19242.card_rainbowTreeDecomp_identicalPathGraph_four`,
  `Papers.arxiv_2310_19242.isMonoSpanningPathColoring_identicalPathGraph`,
  `Papers.arxiv_2310_19242.not_isStar_colorClass_identicalPathGraph_four`: `n`-vertex
  identical-path family and `4`-vertex Section 3.3 witness.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v2` (`main.tex`):

* Section 3.3 (identical monochromatic spanning trees, lines 889–1047): `HasSameUnderlyingEdges`,
  `rainbowTreeDecompEquivLatinRowSet`, `treesToTrees_of_same_underlying_trees`,
  `factorial_mul_card_rainbowTreeDecomp_eq_card_latinSquare`,
  `card_rainbowTreeDecomp_eq_div_factorial`, `card_rainbowTreeDecomp_eq_shaoWeiSum`,
  `identicalPathGraph`, `treesToTrees_identicalPathGraph`,
  `card_rainbowTreeDecomp_identicalPathGraph_four`,
  `not_isStar_colorClass_identicalPathGraph_four`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph

universe u v w

namespace Papers.arxiv_2310_19242

/-! ### 1. Same Underlying Edges Relation -/

section SameUnderlyingEdges

variable {α : Type u} {β : Type v} {G G₁ G₂ G₃ S₁ S₂ : Graph α β} {r : α}

/-- Two multigraphs `G₁` and `G₂` have the *same underlying edges* if they share the same vertex
set and the same vertex adjacency relation. -/
def HasSameUnderlyingEdges (G₁ G₂ : Graph α β) : Prop :=
  V(G₁) = V(G₂) ∧ ∀ x y, G₁.Adj x y ↔ G₂.Adj x y

/-- Unfolding characterization of `HasSameUnderlyingEdges`. -/
theorem hasSameUnderlyingEdges_def (G₁ G₂ : Graph α β) :
    HasSameUnderlyingEdges G₁ G₂ ↔ V(G₁) = V(G₂) ∧ ∀ x y, G₁.Adj x y ↔ G₂.Adj x y :=
  Iff.rfl

/-- Characterization of `HasSameUnderlyingEdges`. -/
@[simp, grind =] theorem hasSameUnderlyingEdges_iff {G₁ G₂ : Graph α β} :
    HasSameUnderlyingEdges G₁ G₂ ↔ V(G₁) = V(G₂) ∧ ∀ x y, G₁.Adj x y ↔ G₂.Adj x y :=
  Iff.rfl

/-- Two multigraphs with the same underlying edges have equal vertex sets. -/
theorem HasSameUnderlyingEdges.vertexSet_eq (h : HasSameUnderlyingEdges G₁ G₂) :
    V(G₁) = V(G₂) :=
  h.1

/-- Two multigraphs with the same underlying edges have the same adjacency relation. -/
theorem HasSameUnderlyingEdges.adj_iff (h : HasSameUnderlyingEdges G₁ G₂) (x y : α) :
    G₁.Adj x y ↔ G₂.Adj x y :=
  h.2 x y

/-- `HasSameUnderlyingEdges` is reflexive. -/
theorem HasSameUnderlyingEdges.refl (G : Graph α β) : HasSameUnderlyingEdges G G :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

/-- `HasSameUnderlyingEdges` is symmetric. -/
theorem HasSameUnderlyingEdges.symm (h : HasSameUnderlyingEdges G₁ G₂) :
    HasSameUnderlyingEdges G₂ G₁ :=
  ⟨h.1.symm, fun x y ↦ (h.2 x y).symm⟩

/-- `HasSameUnderlyingEdges` is transitive. -/
theorem HasSameUnderlyingEdges.trans (h₁₂ : HasSameUnderlyingEdges G₁ G₂)
    (h₂₃ : HasSameUnderlyingEdges G₂ G₃) : HasSameUnderlyingEdges G₁ G₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun x y ↦ (h₁₂.2 x y).trans (h₂₃.2 x y)⟩

/-- `HasSameUnderlyingEdges` is an equivalence relation on `Graph α β`. -/
theorem hasSameUnderlyingEdges_equivalence :
    Equivalence (HasSameUnderlyingEdges (α := α) (β := β)) :=
  ⟨HasSameUnderlyingEdges.refl, HasSameUnderlyingEdges.symm, HasSameUnderlyingEdges.trans⟩

private theorem reachable_of_hasSameUnderlyingEdges (h : HasSameUnderlyingEdges G₁ G₂)
    {x y : α} (hr : G₁.Reachable x y) : G₂.Reachable x y := by
  obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp hr
  clear hr
  induction p with
  | nil => exact Reachable.refl (h.vertexSet_eq ▸ hx)
  | @cons _ u _ e he _ ih =>
    obtain ⟨f, hf⟩ := (h.adj_iff _ u).mp he.adj
    exact hf.reachable.trans (ih he.right_mem)

/-- Multigraphs with the same underlying edges have the same vertex reachability relation. -/
theorem HasSameUnderlyingEdges.reachable_iff (h : HasSameUnderlyingEdges G₁ G₂) (x y : α) :
    G₁.Reachable x y ↔ G₂.Reachable x y :=
  ⟨reachable_of_hasSameUnderlyingEdges h, reachable_of_hasSameUnderlyingEdges h.symm⟩

/-- Multigraphs with the same underlying edges are connected iff the other is connected. -/
theorem HasSameUnderlyingEdges.connected_iff (h : HasSameUnderlyingEdges G₁ G₂) :
    G₁.Connected ↔ G₂.Connected := by
  simp only [connected_iff_forall_reachable, h.vertexSet_eq]
  exact and_congr_right fun _ ↦ forall₂_congr fun x y ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ h.reachable_iff x y

private theorem adj_of_isStarAt_of_isStarAt (h₁ : IsStarAt S₁ r) (h₂ : IsStarAt S₂ r)
    (hV : V(S₁) = V(S₂)) {x y : α} (hadj : S₁.Adj x y) : S₂.Adj x y := by
  obtain ⟨e, he⟩ := hadj
  obtain ⟨rfl | rfl, hne⟩ := h₁.eq_of_isLink he
  · obtain ⟨f, hf, _⟩ := h₂.existsUnique_isLink (hV ▸ he.right_mem) hne.symm
    exact hf.adj
  · obtain ⟨f, hf, _⟩ := h₂.existsUnique_isLink (hV ▸ he.left_mem) hne
    exact hf.symm.adj

/-- Two stars on the same vertex set sharing center `r` have the same underlying edges. -/
theorem IsStarAt.hasSameUnderlyingEdges (h₁ : IsStarAt S₁ r) (h₂ : IsStarAt S₂ r)
    (hV : V(S₁) = V(S₂)) : HasSameUnderlyingEdges S₁ S₂ :=
  ⟨hV, fun _ _ ↦ ⟨adj_of_isStarAt_of_isStarAt h₁ h₂ hV,
    adj_of_isStarAt_of_isStarAt h₂ h₁ hV.symm⟩⟩

/-- Two spanning stars of `G` sharing the same center `r` have the same underlying edges. -/
theorem IsSpanningStarAt.hasSameUnderlyingEdges (h₁ : IsSpanningStarAt S₁ G r)
    (h₂ : IsSpanningStarAt S₂ G r) : HasSameUnderlyingEdges S₁ S₂ :=
  h₁.isStarAt.hasSameUnderlyingEdges h₂.isStarAt (h₁.vertexSet_eq.trans h₂.vertexSet_eq.symm)

end SameUnderlyingEdges

/-! ### 2. Identical Monochromatic Spanning Trees and Latin Row Set Bijection -/

section IdenticalTrees

variable {α : Type u} {β : Type v} {ι : Type w} {G : Graph α β} {c : β → ι}

private lemma edge_adj_iff_colorClass_adj
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    (k : ι) {x y : α} : G.Adj x y ↔ (colorClass G c k).Adj x y := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, Adj.mono (colorClass_le G c k)⟩
  have hck : (colorClass G c (c e)).Adj x y := ⟨e, colorClass_isLink_iff.mpr ⟨he, rfl⟩⟩
  exact ((hsame (c e) k).adj_iff x y).mp hck

private lemma edgeEnds_mem_toSimpleGraph_edgeSet [G.Loopless] {e : β} (he : e ∈ E(G)) :
    G.edgeEnds ⟨e, he⟩ ∈ G.toSimpleGraph.edgeSet := by
  have hpair := Sym2.mk_fst_out_snd_out (G.edgeEnds ⟨e, he⟩)
  have hlink : G.IsLink e (G.edgeEnds ⟨e, he⟩).out.1.1 (G.edgeEnds ⟨e, he⟩).out.2.1 :=
    (G.edgeEnds_eq_iff_isLink ⟨e, he⟩ _ _).mp hpair.symm
  rw [← hpair, SimpleGraph.mem_edgeSet, G.toSimpleGraph_adj_iff]
  exact hlink.adj

private lemma ncard_toSimpleGraph_edgeSet_of_same_trees [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    Nat.card G.toSimpleGraph.edgeSet = V(G).ncard - 1 := by
  classical
  have _ : G.Loopless := hmono.loopless
  by_cases hempty : IsEmpty ι
  · have hE : E(G) = ∅ := eq_empty_iff_forall_notMem.mpr fun e _ ↦ hempty.elim (c e)
    have hP : G.toSimpleGraph.edgeSet = ∅ := by
      ext p
      induction p using Sym2.ind with | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, mem_empty_iff_false, iff_false]
      intro hadj
      obtain ⟨e, he⟩ := (G.toSimpleGraph_adj_iff x y).mp hadj
      have : e ∈ E(G) := he.edge_mem
      rw [hE] at this
      exact notMem_empty e this
    have hzero : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hP, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
    omega
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨k₀⟩ := hempty
    let T₀ := colorClass G c k₀
    have hT₀ : T₀.IsSpanningTree G := hmono.isSpanningTree k₀
    let f : T₀.edgeSet → G.toSimpleGraph.edgeSet := fun e ↦
      ⟨G.edgeEnds ⟨e.1, (colorClass_le G c k₀).edgeSet_mono e.2⟩,
        edgeEnds_mem_toSimpleGraph_edgeSet ((colorClass_le G c k₀).edgeSet_mono e.2)⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun e₁ e₂ heq ↦ ?_, fun p ↦ ?_⟩
      · have hends : G.edgeEnds ⟨e₁.1, (colorClass_le G c k₀).edgeSet_mono e₁.2⟩ =
            G.edgeEnds ⟨e₂.1, (colorClass_le G c k₀).edgeSet_mono e₂.2⟩ :=
          congrArg Subtype.val heq
        have hpair := Sym2.mk_fst_out_snd_out
          (G.edgeEnds ⟨e₁.1, (colorClass_le G c k₀).edgeSet_mono e₁.2⟩)
        have hG₁ := (G.edgeEnds_eq_iff_isLink _ _ _).mp hpair.symm
        have hG₂ := (G.edgeEnds_eq_iff_isLink _ _ _).mp (hends.symm.trans hpair.symm)
        have hL₁ := ((colorClass_le G c k₀).isLink_iff e₁.2).mpr hG₁
        have hL₂ := ((colorClass_le G c k₀).isLink_iff e₂.2).mpr hG₂
        exact Subtype.ext (hT₀.isTree.simple.eq_of_isLink hL₁ hL₂)
      · have hpair := Sym2.mk_fst_out_snd_out p.1
        have hadjG : G.Adj p.1.out.1.1 p.1.out.2.1 := by
          have hadjS : G.toSimpleGraph.Adj p.1.out.1 p.1.out.2 := by
            rw [← SimpleGraph.mem_edgeSet, hpair]
            exact p.2
          exact (G.toSimpleGraph_adj_iff p.1.out.1 p.1.out.2).mp hadjS
        obtain ⟨e, he⟩ := (edge_adj_iff_colorClass_adj hsame k₀).mp hadjG
        refine ⟨⟨e, he.edge_mem⟩, Subtype.ext ?_⟩
        exact ((G.edgeEnds_eq_iff_isLink _ _ _).mpr (he.mono (colorClass_le G c k₀))).trans hpair
    have hVfin : Finite V(T₀) := by rw [vertexSet_colorClass]; infer_instance
    have hTcard := hT₀.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [vertexSet_colorClass] at hTcard
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_coe_set_eq]
    omega

private noncomputable def edgeToPairColor [G.Loopless]
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    E(G) ≃ ι × G.toSimpleGraph.edgeSet :=
  Equiv.ofBijective
    (fun e ↦ (c e.1, ⟨G.edgeEnds e, edgeEnds_mem_toSimpleGraph_edgeSet e.2⟩))
    ⟨fun e₁ e₂ heq ↦ by
      have hc : c e₁.1 = c e₂.1 := congrArg Prod.fst heq
      have hends : G.edgeEnds e₁ = G.edgeEnds e₂ := congrArg (Subtype.val ∘ Prod.snd) heq
      let k := c e₁.1
      have hpair := Sym2.mk_fst_out_snd_out (G.edgeEnds e₁)
      have hG₁ := (G.edgeEnds_eq_iff_isLink e₁ _ _).mp hpair.symm
      have hG₂ := (G.edgeEnds_eq_iff_isLink e₂ _ _).mp (hends.symm.trans hpair.symm)
      have hL₁ : (colorClass G c k).IsLink e₁.1 _ _ := colorClass_isLink_iff.mpr ⟨hG₁, rfl⟩
      have hL₂ : (colorClass G c k).IsLink e₂.1 _ _ := colorClass_isLink_iff.mpr ⟨hG₂, hc.symm⟩
      exact Subtype.ext ((hmono.isSpanningTree k).isTree.simple.eq_of_isLink hL₁ hL₂),
    fun ⟨k, p⟩ ↦ by
      have hpair := Sym2.mk_fst_out_snd_out p.1
      have hadjS : G.toSimpleGraph.Adj p.1.out.1 p.1.out.2 := by
        rw [← SimpleGraph.mem_edgeSet, hpair]
        exact p.2
      have hadjG : G.Adj p.1.out.1.1 p.1.out.2.1 :=
        (G.toSimpleGraph_adj_iff p.1.out.1 p.1.out.2).mp hadjS
      obtain ⟨e, he⟩ := (edge_adj_iff_colorClass_adj hsame k).mp hadjG
      obtain ⟨heG, hce⟩ := colorClass_isLink_iff.mp he
      refine ⟨⟨e, heG.edge_mem⟩, Prod.ext hce (Subtype.ext ?_)⟩
      exact ((G.edgeEnds_eq_iff_isLink ⟨e, heG.edge_mem⟩ _ _).mpr heG).trans hpair⟩

private noncomputable def edgeCoordEquiv [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    E(G) ≃ Fin (V(G).ncard - 1) × Fin (V(G).ncard - 1) :=
  let hloopless : G.Loopless := hmono.loopless
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite G.toSimpleGraph.edgeSet
  let eι : ι ≃ Fin (V(G).ncard - 1) := Fintype.equivFinOfCardEq hcard
  let hcardP : Fintype.card G.toSimpleGraph.edgeSet = V(G).ncard - 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact ncard_toSimpleGraph_edgeSet_of_same_trees hcard hmono hsame
  let eP : G.toSimpleGraph.edgeSet ≃ Fin (V(G).ncard - 1) := Fintype.equivFinOfCardEq hcardP
  (edgeToPairColor hmono hsame).trans (Equiv.prodCongr eι eP)

private lemma edgeCoordEquiv_fst [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    {e₁ e₂ : E(G)} :
    (edgeCoordEquiv hcard hmono hsame e₁).1 = (edgeCoordEquiv hcard hmono hsame e₂).1 ↔
      c e₁.1 = c e₂.1 := by
  let hloopless : G.Loopless := hmono.loopless
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite G.toSimpleGraph.edgeSet
  let eι : ι ≃ Fin (V(G).ncard - 1) := Fintype.equivFinOfCardEq hcard
  exact eι.apply_eq_iff_eq

private lemma edgeCoordEquiv_snd [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    {e₁ e₂ : E(G)} :
    (edgeCoordEquiv hcard hmono hsame e₁).2 = (edgeCoordEquiv hcard hmono hsame e₂).2 ↔
      G.edgeEnds e₁ = G.edgeEnds e₂ := by
  let hloopless : G.Loopless := hmono.loopless
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype G.toSimpleGraph.edgeSet := Fintype.ofFinite G.toSimpleGraph.edgeSet
  let hcardP : Fintype.card G.toSimpleGraph.edgeSet = V(G).ncard - 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact ncard_toSimpleGraph_edgeSet_of_same_trees hcard hmono hsame
  let eP : G.toSimpleGraph.edgeSet ≃ Fin (V(G).ncard - 1) := Fintype.equivFinOfCardEq hcardP
  exact eP.apply_eq_iff_eq.trans Subtype.ext_iff

private noncomputable def treeOfPerm [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    (σ : Equiv.Perm (Fin (V(G).ncard - 1))) : Graph α β :=
  G.restrict (Set.range fun j : Fin (V(G).ncard - 1) ↦
    ((edgeCoordEquiv hcard hmono hsame).symm (σ j, j)).1)

private lemma mem_edgeSet_treeOfPerm_iff [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    (σ : Equiv.Perm (Fin (V(G).ncard - 1))) {e : β} :
    e ∈ E(treeOfPerm hcard hmono hsame σ) ↔
      ∃ he : e ∈ E(G),
        (edgeCoordEquiv hcard hmono hsame ⟨e, he⟩).1 =
          σ (edgeCoordEquiv hcard hmono hsame ⟨e, he⟩).2 := by
  let ecoord := edgeCoordEquiv hcard hmono hsame
  rw [treeOfPerm, edgeSet_restrict]
  simp only [mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨heG, j, hj⟩
    refine ⟨heG, ?_⟩
    have hsub : ecoord.symm (σ j, j) = ⟨e, heG⟩ := Subtype.ext hj
    have heq := ecoord.apply_symm_apply (σ j, j)
    rw [hsub] at heq
    rw [heq]
  · rintro ⟨heG, hσ⟩
    refine ⟨heG, (ecoord ⟨e, heG⟩).2, ?_⟩
    have hpair : (σ (ecoord ⟨e, heG⟩).2, (ecoord ⟨e, heG⟩).2) = ecoord ⟨e, heG⟩ :=
      Prod.ext hσ.symm rfl
    exact congrArg Subtype.val
      ((congrArg ecoord.symm hpair).trans (ecoord.symm_apply_apply ⟨e, heG⟩))

private lemma isRainbowSpanningTree_treeOfPerm [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    (σ : Equiv.Perm (Fin (V(G).ncard - 1))) :
    (treeOfPerm hcard hmono hsame σ).IsRainbowSpanningTree G c := by
  let ecoord := edgeCoordEquiv hcard hmono hsame
  let T := treeOfPerm hcard hmono hsame σ
  have hspan : T ≤s G := G.restrict_isSpanningSubgraph _
  have hVT : V(T) = V(G) := hspan.vertexSet_eq
  have hET_eq : E(T) = Set.range (fun j : Fin (V(G).ncard - 1) ↦ (ecoord.symm (σ j, j)).1) := by
    dsimp only [T, treeOfPerm]
    rw [edgeSet_restrict, inter_eq_right]
    rintro _ ⟨j, rfl⟩
    exact (ecoord.symm (σ j, j)).2
  have hinj_j : Injective (fun j : Fin (V(G).ncard - 1) ↦ (ecoord.symm (σ j, j)).1) := by
    intro j₁ j₂ h
    have h1 : ecoord.symm (σ j₁, j₁) = ecoord.symm (σ j₂, j₂) := Subtype.ext h
    exact congrArg Prod.snd (ecoord.symm.injective h1)
  have hET_ncard : E(T).ncard = V(G).ncard - 1 := by
    rw [hET_eq, Set.ncard_range_of_injective hinj_j, Nat.card_fin]
  have hconn : T.Connected := by
    by_cases hempty : IsEmpty ι
    · have hzero : V(G).ncard - 1 = 0 := by rw [← hcard]; exact Fintype.card_eq_zero
      have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
      have hVone : V(T).ncard = 1 := by rw [hVT]; omega
      obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hVone
      exact connected_of_vertexSet_eq_singleton hv
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨k₀⟩ := hempty
      let T₀ := colorClass G c k₀
      have hloopless : G.Loopless := hmono.loopless
      have hsame_T : HasSameUnderlyingEdges T T₀ := by
        refine ⟨hVT.trans (vertexSet_colorClass G c k₀).symm, fun x y ↦ ⟨fun hadj ↦ ?_, ?_⟩⟩
        · exact (edge_adj_iff_colorClass_adj hsame k₀).mp (hadj.mono hspan.le)
        · intro hadj₀
          obtain ⟨e₀, he₀⟩ := hadj₀.mono (colorClass_le G c k₀)
          have hxV : x ∈ V(G) := he₀.left_mem
          have hyV : y ∈ V(G) := he₀.right_mem
          have hpair : G.edgeEnds ⟨e₀, he₀.edge_mem⟩ = s(⟨x, hxV⟩, ⟨y, hyV⟩) :=
            (G.edgeEnds_eq_iff_isLink ⟨e₀, he₀.edge_mem⟩ ⟨x, hxV⟩ ⟨y, hyV⟩).mpr he₀
          let j : Fin (V(G).ncard - 1) := (ecoord ⟨e₀, he₀.edge_mem⟩).2
          let e₁ : E(G) := ecoord.symm (σ j, j)
          have hj₁ : (ecoord e₁).2 = (ecoord ⟨e₀, he₀.edge_mem⟩).2 := by
            have := ecoord.apply_symm_apply (σ j, j)
            change (ecoord e₁).2 = j
            rw [show ecoord e₁ = (σ j, j) from this]
          have hends₁ : G.edgeEnds e₁ = G.edgeEnds ⟨e₀, he₀.edge_mem⟩ :=
            (edgeCoordEquiv_snd hcard hmono hsame).mp hj₁
          have hlink₁ : G.IsLink e₁.1 x y :=
            (G.edgeEnds_eq_iff_isLink e₁ ⟨x, hxV⟩ ⟨y, hyV⟩).mp (hends₁.trans hpair)
          have he₁T : e₁.1 ∈ E(T) :=
            (mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ).mpr ⟨e₁.2, by
              have := ecoord.apply_symm_apply (σ j, j)
              change (ecoord e₁).1 = σ (ecoord e₁).2
              rw [show ecoord e₁ = (σ j, j) from this]⟩
          exact ⟨e₁.1, (hspan.le.isLink_iff he₁T).mpr hlink₁⟩
      exact hsame_T.connected_iff.mpr (hmono.isSpanningTree k₀).isTree.connected
  have hVfin : Finite V(T) := by rw [hVT]; infer_instance
  have hEfin : Finite E(T) := by
    rw [hET_eq]
    exact (Set.finite_range _).to_subtype
  have hVpos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
  have htree : T.IsTree := isTree_iff_connected_and_ncard_vertexSet_eq.mpr
    ⟨hconn, by rw [hVT, hET_ncard]; omega⟩
  refine ⟨(isSpanningTree_def T G).mpr ⟨hspan, htree⟩, (isRainbow_def T c).mpr ?_⟩
  intro e₁ he₁ e₂ he₂ hc
  have he₁G : e₁ ∈ E(G) := hspan.le.edgeSet_mono he₁
  have he₂G : e₂ ∈ E(G) := hspan.le.edgeSet_mono he₂
  have hσ₁ := ((mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ).mp he₁).2
  have hσ₂ := ((mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ).mp he₂).2
  have hfst : (ecoord ⟨e₁, he₁G⟩).1 = (ecoord ⟨e₂, he₂G⟩).1 :=
    (edgeCoordEquiv_fst hcard hmono hsame).mpr hc
  have hsnd : (ecoord ⟨e₁, he₁G⟩).2 = (ecoord ⟨e₂, he₂G⟩).2 :=
    σ.injective (hσ₁.symm.trans (hfst.trans hσ₂))
  exact congrArg Subtype.val (ecoord.injective (Prod.ext hfst hsnd))

private lemma disjoint_edgeSet_treeOfPerm_iff [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    {σ₁ σ₂ : Equiv.Perm (Fin (V(G).ncard - 1))} :
    Disjoint E(treeOfPerm hcard hmono hsame σ₁) E(treeOfPerm hcard hmono hsame σ₂) ↔
      ∀ j, σ₁ j ≠ σ₂ j := by
  let ecoord := edgeCoordEquiv hcard hmono hsame
  constructor
  · intro hdisj j hj
    let e := ecoord.symm (σ₁ j, j)
    have h₁ : e.1 ∈ E(treeOfPerm hcard hmono hsame σ₁) :=
      (mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ₁).mpr ⟨e.2, by
        have := ecoord.apply_symm_apply (σ₁ j, j)
        change (ecoord e).1 = σ₁ (ecoord e).2
        rw [show ecoord e = (σ₁ j, j) from this]⟩
    have h₂ : e.1 ∈ E(treeOfPerm hcard hmono hsame σ₂) :=
      (mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ₂).mpr ⟨e.2, by
        have := ecoord.apply_symm_apply (σ₁ j, j)
        change (ecoord e).1 = σ₂ (ecoord e).2
        rw [show ecoord e = (σ₁ j, j) from this, hj]⟩
    exact Set.disjoint_left.mp hdisj h₁ h₂
  · intro hne
    refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨heG, hσ₁⟩ := (mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ₁).mp he₁
    obtain ⟨_, hσ₂⟩ := (mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ₂).mp he₂
    exact hne (ecoord ⟨e, heG⟩).2 (hσ₁.symm.trans hσ₂)

private lemma treeOfPerm_injective [Finite V(G)] [Fintype ι]
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    Injective (treeOfPerm hcard hmono hsame) := by
  intro σ₁ σ₂ heq
  by_cases hzero : V(G).ncard - 1 = 0
  · ext j
    exact Fin.elim0 (hzero ▸ j)
  · ext j
    let ecoord := edgeCoordEquiv hcard hmono hsame
    let e : E(G) := ecoord.symm (σ₁ j, j)
    have hemem : e.1 ∈ E(treeOfPerm hcard hmono hsame σ₁) := by
      rw [mem_edgeSet_treeOfPerm_iff]
      refine ⟨e.2, ?_⟩
      have h : ecoord e = (σ₁ j, j) := ecoord.apply_symm_apply (σ₁ j, j)
      change (ecoord e).1 = σ₁ (ecoord e).2
      rw [h]
    rw [heq, mem_edgeSet_treeOfPerm_iff] at hemem
    obtain ⟨heG, hσ₂⟩ := hemem
    have he_sub : (⟨e.1, heG⟩ : E(G)) = e := Subtype.ext rfl
    change (ecoord ⟨e.1, heG⟩).1 = σ₂ (ecoord ⟨e.1, heG⟩).2 at hσ₂
    rw [he_sub] at hσ₂
    have h : ecoord e = (σ₁ j, j) := ecoord.apply_symm_apply (σ₁ j, j)
    rw [h] at hσ₂
    exact congrArg Fin.val hσ₂

private lemma existsUnique_perm_of_isRainbowSpanningTree [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂))
    {T : Graph α β} (hT : T.IsRainbowSpanningTree G c) :
    ∃! σ : Equiv.Perm (Fin (V(G).ncard - 1)), treeOfPerm hcard hmono hsame σ = T := by
  classical
  let ecoord := edgeCoordEquiv hcard hmono hsame
  have hloopless : G.Loopless := hmono.loopless
  have hVfinT : Finite V(T) := by rw [hT.vertexSet_eq]; infer_instance
  have hEfinT : E(T).Finite := hT.isTree.finite_edgeSet
  let _ : Fintype E(T) := hEfinT.fintype
  have hET_card : Fintype.card E(T) = V(G).ncard - 1 := by
    have hV := hT.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [hT.vertexSet_eq] at hV
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  let toCol : E(T) → Fin (V(G).ncard - 1) := fun e ↦ (ecoord ⟨e.1, hT.le.edgeSet_mono e.2⟩).2
  have htoCol_inj : Injective toCol := fun e₁ e₂ h ↦ by
    have hends : G.edgeEnds ⟨e₁.1, hT.le.edgeSet_mono e₁.2⟩ =
        G.edgeEnds ⟨e₂.1, hT.le.edgeSet_mono e₂.2⟩ :=
      (edgeCoordEquiv_snd hcard hmono hsame).mp h
    have hpair := Sym2.mk_fst_out_snd_out (G.edgeEnds ⟨e₁.1, hT.le.edgeSet_mono e₁.2⟩)
    have hG₁ := (G.edgeEnds_eq_iff_isLink _ _ _).mp hpair.symm
    have hG₂ := (G.edgeEnds_eq_iff_isLink _ _ _).mp (hends.symm.trans hpair.symm)
    have hT₁ := (hT.le.isLink_iff e₁.2).mpr hG₁
    have hT₂ := (hT.le.isLink_iff e₂.2).mpr hG₂
    exact Subtype.ext (hT.isTree.simple.eq_of_isLink hT₁ hT₂)
  have htoCol_bij : Bijective toCol :=
    (Fintype.bijective_iff_injective_and_card toCol).mpr
      ⟨htoCol_inj, by rw [hET_card, Fintype.card_fin]⟩
  let toRow : E(T) → Fin (V(G).ncard - 1) := fun e ↦ (ecoord ⟨e.1, hT.le.edgeSet_mono e.2⟩).1
  have htoRow_inj : Injective toRow := fun e₁ e₂ h ↦ by
    have hc := (edgeCoordEquiv_fst hcard hmono hsame).mp h
    exact Subtype.ext (hT.isRainbow.eq_of_mem e₁.2 e₂.2 hc)
  have htoRow_bij : Bijective toRow :=
    (Fintype.bijective_iff_injective_and_card toRow).mpr
      ⟨htoRow_inj, by rw [hET_card, Fintype.card_fin]⟩
  let σ : Equiv.Perm (Fin (V(G).ncard - 1)) :=
    (Equiv.ofBijective toCol htoCol_bij).symm.trans (Equiv.ofBijective toRow htoRow_bij)
  have hEeq : E(treeOfPerm hcard hmono hsame σ) = E(T) := by
    have hsub : E(T) ⊆ E(treeOfPerm hcard hmono hsame σ) := by
      intro e heT
      rw [mem_edgeSet_treeOfPerm_iff]
      refine ⟨hT.le.edgeSet_mono heT, ?_⟩
      change toRow ⟨e, heT⟩ = σ (toCol ⟨e, heT⟩)
      simp [σ]
    have hfin_tp : E(treeOfPerm hcard hmono hsame σ).Finite := by
      have hTp := isRainbowSpanningTree_treeOfPerm hG hcard hmono hsame σ
      have _ : Finite V(treeOfPerm hcard hmono hsame σ) := by
        rw [hTp.vertexSet_eq]; infer_instance
      exact hTp.isTree.finite_edgeSet
    have hcard_tp : E(treeOfPerm hcard hmono hsame σ).ncard = E(T).ncard := by
      have hTp := isRainbowSpanningTree_treeOfPerm hG hcard hmono hsame σ
      have _ : Finite V(treeOfPerm hcard hmono hsame σ) := by
        rw [hTp.vertexSet_eq]; infer_instance
      have h1 := hTp.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
      have h2 := hT.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
      rw [hTp.vertexSet_eq] at h1
      rw [hT.vertexSet_eq] at h2
      omega
    exact (eq_of_subset_of_ncard_le hsub hcard_tp.le hfin_tp).symm
  have hTeq : treeOfPerm hcard hmono hsame σ = T :=
    eq_of_isSpanningSubgraph_of_edgeSet_eq (G.restrict_isSpanningSubgraph _) hT.isSpanningSubgraph
      hEeq
  exact ⟨σ, hTeq, fun τ hτ ↦ treeOfPerm_injective hcard hmono hsame (hτ.trans hTeq.symm)⟩

/-- **Identical-Trees / Latin-Row-Set Bijection**: when `G` is connected, `|ι| = V(G).ncard - 1`,
and all monochromatic spanning trees `colorClass G c k` share the same underlying edges, unordered
rainbow spanning tree decompositions of `(G, c)` are in bijection with unordered Latin row sets of
order `V(G).ncard - 1`. -/
noncomputable def rainbowTreeDecompEquivLatinRowSet
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    {D : Set (Graph α β) // IsRainbowSpanningTreeDecomp G c D} ≃
      {S : Finset (Equiv.Perm (Fin (V(G).ncard - 1))) // LatinSquare.IsLatinRowSet S} where
  toFun D :=
    ⟨(Set.toFinite ((treeOfPerm hcard hmono hsame) ⁻¹' D.1)).toFinset, by
      classical
      let S := (Set.toFinite ((treeOfPerm hcard hmono hsame) ⁻¹' D.1)).toFinset
      have himg : (treeOfPerm hcard hmono hsame) '' (S : Set _) = D.1 := by
        rw [Set.Finite.coe_toFinset]
        refine subset_antisymm (image_preimage_subset _ _) fun T hTD ↦ ?_
        obtain ⟨σ, hσ, _⟩ := existsUnique_perm_of_isRainbowSpanningTree hG hcard hmono hsame
          (D.2.isRainbowSpanningTree_of_mem hTD)
        exact ⟨σ, Set.mem_preimage.mpr (hσ.symm ▸ hTD), hσ⟩
      refine LatinSquare.isLatinRowSet_iff.mpr ⟨?_, fun σ₁ hσ₁ σ₂ hσ₂ hne ↦ ?_⟩
      · have hinj := treeOfPerm_injective hcard hmono hsame
        change S.card = Fintype.card (Fin (V(G).ncard - 1))
        have hnc : (↑S : Set (Equiv.Perm (Fin (V(G).ncard - 1)))).ncard = D.1.ncard := by
          rw [← Set.ncard_image_of_injective (↑S : Set _) hinj, himg]
        rw [← Set.ncard_coe_finset, hnc, D.2.ncard_eq, hcard, Fintype.card_fin]
      · have hT₁ : treeOfPerm hcard hmono hsame σ₁ ∈ D.1 := by
          simpa [S] using hσ₁
        have hT₂ : treeOfPerm hcard hmono hsame σ₂ ∈ D.1 := by
          simpa [S] using hσ₂
        have hTne : treeOfPerm hcard hmono hsame σ₁ ≠ treeOfPerm hcard hmono hsame σ₂ :=
          fun h ↦ hne (treeOfPerm_injective hcard hmono hsame h)
        exact (disjoint_edgeSet_treeOfPerm_iff hcard hmono hsame).mp
          (D.2.pairwise_disjoint hT₁ hT₂ hTne)⟩
  invFun S :=
    ⟨(treeOfPerm hcard hmono hsame) '' (S.1 : Set _), by
      refine (isRainbowSpanningTreeDecomp_def G c _).mpr ⟨?_, ?_, ?_, ?_⟩
      · have hinj := treeOfPerm_injective hcard hmono hsame
        rw [hinj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard,
          (LatinSquare.isLatinRowSet_iff.mp S.2).1, Fintype.card_fin, hcard]
      · rintro _ ⟨σ, _, rfl⟩
        exact isRainbowSpanningTree_treeOfPerm hG hcard hmono hsame σ
      · rintro _ ⟨σ₁, hσ₁, rfl⟩ _ ⟨σ₂, hσ₂, rfl⟩ hne
        have hσne : σ₁ ≠ σ₂ := fun h ↦ hne (congrArg _ h)
        exact (disjoint_edgeSet_treeOfPerm_iff hcard hmono hsame).mpr
          ((LatinSquare.isLatinRowSet_iff.mp S.2).2 hσ₁ hσ₂ hσne)
      · refine subset_antisymm ?_ fun e heG ↦ ?_
        · exact iUnion₂_subset fun _ ⟨σ, _, hσ⟩ ↦
            hσ ▸ (isRainbowSpanningTree_treeOfPerm hG hcard hmono hsame σ).le.edgeSet_mono
        · let p := edgeCoordEquiv hcard hmono hsame ⟨e, heG⟩
          obtain ⟨σ, hσS, hσp⟩ :=
            (LatinSquare.isLatinRowSet_iff_exists_apply.mp S.2).2 p.1 p.2
          refine mem_iUnion₂.mpr ⟨treeOfPerm hcard hmono hsame σ, ⟨σ, hσS, rfl⟩, ?_⟩
          exact (mem_edgeSet_treeOfPerm_iff hcard hmono hsame σ).mpr ⟨heG, hσp.symm⟩⟩
  left_inv D := Subtype.ext <| by
    dsimp only
    rw [Set.Finite.coe_toFinset]
    refine subset_antisymm (image_preimage_subset _ _) fun T hTD ↦ ?_
    obtain ⟨σ, hσ, _⟩ := existsUnique_perm_of_isRainbowSpanningTree hG hcard hmono hsame
      (D.2.isRainbowSpanningTree_of_mem hTD)
    exact ⟨σ, Set.mem_preimage.mpr (hσ.symm ▸ hTD), hσ⟩
  right_inv S := Subtype.ext <| by
    dsimp only
    ext σ
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage,
      (treeOfPerm_injective hcard hmono hsame).mem_set_image, Finset.mem_coe]

private lemma treesToTrees_of_card_zero [Fintype ι] (hm : Fintype.card ι = 0) :
    TreesToTrees G c := by
  have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
  have hE : E(G) = ∅ := eq_empty_iff_forall_notMem.mpr fun e _ ↦ hempty.false (c e)
  refine (treesToTrees_def G c).mpr ⟨∅, (isRainbowSpanningTreeDecomp_def G c ∅).mpr ?_⟩
  refine ⟨?_, ?_, pairwise_empty _, ?_⟩
  · rw [encard_empty, hm, Nat.cast_zero]
  · exact fun _ hT ↦ False.elim (notMem_empty _ hT)
  · rw [biUnion_empty, hE]

/-- If `G` is connected, edge-colored with `V(G).ncard - 1` colors so that every color class
induces the same underlying spanning tree, then `TreesToTrees G c` holds (Section 3.3). -/
theorem treesToTrees_of_same_underlying_trees
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    TreesToTrees G c := by
  classical
  by_cases hzero : V(G).ncard - 1 = 0
  · exact treesToTrees_of_card_zero (hcard.trans hzero)
  · have _ : NeZero (V(G).ncard - 1) := ⟨hzero⟩
    let L := LatinSquare.add (Fin (V(G).ncard - 1))
    let D := (rainbowTreeDecompEquivLatinRowSet hG hcard hmono hsame).symm
      ⟨L.rowSet, L.isLatinRowSet_rowSet⟩
    exact (treesToTrees_def G c).mpr ⟨D.1, D.2⟩

/-- Under identical monochromatic spanning trees, `(V(G).ncard - 1)!` times the number of rainbow
spanning tree decompositions equals the number of Latin squares of order `V(G).ncard - 1`. -/
theorem factorial_mul_card_rainbowTreeDecomp_eq_card_latinSquare
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    (V(G).ncard - 1).factorial *
        Nat.card {D : Set (Graph α β) // IsRainbowSpanningTreeDecomp G c D} =
      Nat.card (LatinSquare (Fin (V(G).ncard - 1))) := by
  rw [Nat.card_congr (rainbowTreeDecompEquivLatinRowSet hG hcard hmono hsame)]
  simpa only [Fintype.card_fin] using
    LatinSquare.factorial_mul_card_latinRowSet_eq_card_latinSquare (Fin (V(G).ncard - 1))

/-- Under identical monochromatic spanning trees, the number of rainbow spanning tree
decompositions equals `Nat.card (LatinSquare (Fin (V(G).ncard - 1))) / (V(G).ncard - 1)!`. -/
theorem card_rainbowTreeDecomp_eq_div_factorial
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    Nat.card {D : Set (Graph α β) // IsRainbowSpanningTreeDecomp G c D} =
      Nat.card (LatinSquare (Fin (V(G).ncard - 1))) / (V(G).ncard - 1).factorial := by
  rw [Nat.card_congr (rainbowTreeDecompEquivLatinRowSet hG hcard hmono hsame)]
  simpa only [Fintype.card_fin] using
    LatinSquare.card_latinRowSet_eq_card_latinSquare_div_factorial (Fin (V(G).ncard - 1))

/-- Under identical monochromatic spanning trees, the number of rainbow spanning tree
decompositions equals `LatinSquare.shaoWeiSum (V(G).ncard - 1)`. -/
theorem card_rainbowTreeDecomp_eq_shaoWeiSum
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    (hmono : IsMonoSpanningTreeColoring G c)
    (hsame : ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂)) :
    (Nat.card {D : Set (Graph α β) // IsRainbowSpanningTreeDecomp G c D} : ℤ) =
      LatinSquare.shaoWeiSum (V(G).ncard - 1) := by
  rw [Nat.card_congr (rainbowTreeDecompEquivLatinRowSet hG hcard hmono hsame)]
  exact LatinSquare.card_latinRowSet_eq_shaoWeiSum (V(G).ncard - 1)

end IdenticalTrees

/-! ### 3. Identical Spanning Path Multigraph Family and `n = 4` Witness -/

section IdenticalPathWitness

/-- The canonical multigraph on `Fin n` (for `n ≥ 1`) consisting of `n - 1` monochromatic copies
of the spanning path `0 — 1 — ... — (n - 1)`. Each edge `(k, j)` has color `k` and links `j`
with `j + 1`. For `n = 4`, this models the `4`-vertex Z-shaped identical-tree example. -/
def identicalPathGraph (n : ℕ) [NeZero n] : Graph (Fin n) (Fin (n - 1) × Fin (n - 1)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x.1 = e.2.1 ∧ y.1 = e.2.1 + 1) ∨ (x.1 = e.2.1 + 1 ∧ y.1 = e.2.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨hx, hy⟩ | ⟨hx, hy⟩) (⟨hv, hw⟩ | ⟨hv, hw⟩)
    · exact Or.inl (Fin.ext (hx.trans hv.symm))
    · exact Or.inr (Fin.ext (hx.trans hw.symm))
    · exact Or.inr (Fin.ext (hx.trans hw.symm))
    · exact Or.inl (Fin.ext (hx.trans hv.symm))
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨⟨e.2.1, by have := e.2.isLt; omega⟩,
      ⟨e.2.1 + 1, by have := e.2.isLt; have := NeZero.pos n; omega⟩, Or.inl ⟨rfl, rfl⟩⟩,
      fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Vertex set of `identicalPathGraph n`. -/
@[simp, grind =] theorem identicalPathGraph_vertexSet (n : ℕ) [NeZero n] :
    V(identicalPathGraph n) = Set.univ := by
  rw [identicalPathGraph]

/-- Edge set of `identicalPathGraph n`. -/
@[simp, grind =] theorem identicalPathGraph_edgeSet (n : ℕ) [NeZero n] :
    E(identicalPathGraph n) = Set.univ := by
  rw [identicalPathGraph]

/-- Link characterization in `identicalPathGraph n`. -/
@[simp, grind =] theorem identicalPathGraph_isLink (n : ℕ) [NeZero n]
    (e : Fin (n - 1) × Fin (n - 1)) (x y : Fin n) :
    (identicalPathGraph n).IsLink e x y ↔
      (x.1 = e.2.1 ∧ y.1 = e.2.1 + 1) ∨ (x.1 = e.2.1 + 1 ∧ y.1 = e.2.1) := by
  rw [identicalPathGraph]

private lemma connected_colorClass_identicalPathGraph (n : ℕ) [NeZero n] (k : Fin (n - 1)) :
    (colorClass (identicalPathGraph n) Prod.fst k).Connected := by
  rw [connected_iff_forall_reachable]
  have hreach_nat : ∀ (m : ℕ) (hm : m < n),
      (colorClass (identicalPathGraph n) Prod.fst k).Reachable 0 ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact Reachable.refl (by simp)
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hlink : (colorClass (identicalPathGraph n) Prod.fst k).IsLink
          (k, ⟨m, by omega⟩) ⟨m, hm'⟩ ⟨m + 1, hm⟩ := by
        rw [colorClass_isLink_iff, identicalPathGraph_isLink]
        exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      exact (ih hm').trans hlink.reachable
  exact ⟨⟨0, by simp⟩, fun x y _ _ ↦
    (hreach_nat x.1 x.isLt).symm.trans (hreach_nat y.1 y.isLt)⟩

/-- Every color class of `(identicalPathGraph n, Prod.fst)` is a spanning tree of
`identicalPathGraph n`. -/
theorem isMonoSpanningTreeColoring_identicalPathGraph (n : ℕ) [NeZero n] :
    IsMonoSpanningTreeColoring (identicalPathGraph n) Prod.fst := by
  rw [isMonoSpanningTreeColoring_def]
  intro k
  let T := colorClass (identicalPathGraph n) Prod.fst k
  have hVfin : Finite V(T) := by rw [vertexSet_colorClass]; infer_instance
  have hEeq : E(T) = Set.range (fun j : Fin (n - 1) ↦ (k, j)) := by
    ext e
    rw [mem_edgeSet_colorClass_iff, identicalPathGraph_edgeSet, Set.mem_range]
    exact ⟨fun ⟨_, he⟩ ↦ ⟨e.2, Prod.ext he.symm rfl⟩, fun ⟨j, hj⟩ ↦ ⟨Set.mem_univ _, hj ▸ rfl⟩⟩
  have hEfin : Finite E(T) := by rw [hEeq]; exact (Set.finite_range _).to_subtype
  have hEcard : E(T).ncard = n - 1 := by
    have hinj : Injective (fun j : Fin (n - 1) ↦ (k, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [hEeq, Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hVcard : V(T).ncard = n := by
    rw [vertexSet_colorClass, identicalPathGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  have hpos : 1 ≤ n := NeZero.pos n
  have htree : T.IsTree := isTree_iff_connected_and_ncard_vertexSet_eq.mpr
    ⟨connected_colorClass_identicalPathGraph n k, by omega⟩
  exact (isSpanningTree_def T (identicalPathGraph n)).mpr
    ⟨colorClass_isSpanningSubgraph (identicalPathGraph n) Prod.fst k, htree⟩

/-- `identicalPathGraph n` is connected for every `n ≥ 1`. -/
theorem connected_identicalPathGraph (n : ℕ) [NeZero n] : (identicalPathGraph n).Connected := by
  by_cases hn : n = 1
  · subst hn
    refine connected_of_vertexSet_eq_singleton (x := 0) ?_
    ext x
    simp [Fin.eq_zero x]
  · have hpos : 0 < n - 1 := by have := NeZero.pos n; omega
    let k₀ : Fin (n - 1) := ⟨0, hpos⟩
    exact ((isMonoSpanningTreeColoring_identicalPathGraph n).isSpanningTree k₀).connected

/-- All color classes of `(identicalPathGraph n, Prod.fst)` share the same underlying edges. -/
theorem hasSameUnderlyingEdges_colorClass_identicalPathGraph (n : ℕ) [NeZero n]
    (k₁ k₂ : Fin (n - 1)) :
    HasSameUnderlyingEdges (colorClass (identicalPathGraph n) Prod.fst k₁)
      (colorClass (identicalPathGraph n) Prod.fst k₂) := by
  refine (hasSameUnderlyingEdges_def _ _).mpr ⟨by simp, fun x y ↦ ?_⟩
  simp only [Adj, colorClass_isLink_iff, identicalPathGraph_isLink]
  exact ⟨fun ⟨e, hlink, _⟩ ↦ ⟨(k₂, e.2), hlink, rfl⟩,
    fun ⟨e, hlink, _⟩ ↦ ⟨(k₁, e.2), hlink, rfl⟩⟩

/-- `TreesToTrees` holds for `(identicalPathGraph n, Prod.fst)` for all `n ≥ 1`. -/
theorem treesToTrees_identicalPathGraph (n : ℕ) [NeZero n] :
    TreesToTrees (identicalPathGraph n) Prod.fst :=
  treesToTrees_of_same_underlying_trees (connected_identicalPathGraph n)
    (by rw [Fintype.card_fin, identicalPathGraph_vertexSet, Set.ncard_univ, Nat.card_fin])
    (isMonoSpanningTreeColoring_identicalPathGraph n)
    (hasSameUnderlyingEdges_colorClass_identicalPathGraph n)

/-- On the `4`-vertex identical-path multigraph `identicalPathGraph 4`, the number of rainbow
spanning tree decompositions is `2`. -/
theorem card_rainbowTreeDecomp_identicalPathGraph_four :
    Nat.card {D : Set (Graph (Fin 4) (Fin 3 × Fin 3)) //
        IsRainbowSpanningTreeDecomp (identicalPathGraph 4) Prod.fst D} = 2 := by
  have hcard : Fintype.card (Fin 3) = V(identicalPathGraph 4).ncard - 1 := by
    rw [Fintype.card_fin, identicalPathGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  have h := card_rainbowTreeDecomp_eq_shaoWeiSum (connected_identicalPathGraph 4) hcard
    (isMonoSpanningTreeColoring_identicalPathGraph 4)
    (hasSameUnderlyingEdges_colorClass_identicalPathGraph 4)
  have hV : V(identicalPathGraph 4).ncard - 1 = 3 := by
    rw [identicalPathGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  rw [hV, LatinSquare.shaoWeiSum_three] at h
  exact Int.ofNat.inj h

/-- Every color class of `(identicalPathGraph n, Prod.fst)` is a spanning path of
`identicalPathGraph n`. -/
theorem isMonoSpanningPathColoring_identicalPathGraph (n : ℕ) [NeZero n] :
    IsMonoSpanningPathColoring (identicalPathGraph n) Prod.fst := by
  rw [isMonoSpanningPathColoring_def]
  intro k
  let T := colorClass (identicalPathGraph n) Prod.fst k
  have hST : T.IsSpanningTree (identicalPathGraph n) :=
    (isMonoSpanningTreeColoring_identicalPathGraph n).isSpanningTree k
  refine (isSpanningPath_def T (identicalPathGraph n)).mpr ⟨hST, fun v _ ↦ ?_⟩
  have hloop : T.Loopless := hST.isTree.loopless
  have hloop_empty : T.loopSet v = ∅ := by
    ext e
    exact ⟨fun h ↦ hloop.not_isLoopAt e v h, False.elim⟩
  rw [T.eDegree_def, hloop_empty, encard_empty, add_zero]
  by_cases hn1 : n = 1
  · subst hn1
    have hinc_empty : T.incidenceSet v = ∅ := by
      ext e
      exact ⟨fun _ ↦ Fin.elim0 e.2, fun he ↦ he.elim⟩
    rw [hinc_empty, encard_empty]
    exact zero_le
  · have hpos : 0 < n - 1 := by have := NeZero.pos n; omega
    let eR : Fin (n - 1) × Fin (n - 1) := (k, ⟨min v.1 (n - 2), by omega⟩)
    let eL : Fin (n - 1) × Fin (n - 1) := (k, ⟨v.1 - 1, by have := v.isLt; omega⟩)
    have hsub : T.incidenceSet v ⊆ {eR, eL} := by
      rintro e ⟨w, hw⟩
      rw [colorClass_isLink_iff, identicalPathGraph_isLink] at hw
      obtain ⟨hx | hx, hck⟩ := hw
      · refine Or.inl (Prod.ext hck (Fin.ext ?_))
        have hlt : e.2.1 < n - 1 := e.2.isLt
        simp only [eR]
        omega
      · refine Or.inr (Prod.ext hck (Fin.ext ?_))
        simp only [eL]
        omega
    exact (encard_le_encard hsub).trans (by
      calc ({eR, eL} : Set _).encard ≤ ({eL} : Set _).encard + 1 :=
          Set.encard_insert_le {eL} eR
        _ = 2 := by rw [encard_singleton]; rfl)

/-- No color class of `identicalPathGraph 4` is a star (separating the identical-tree theorem from
the same-center star theorem). -/
theorem not_isStar_colorClass_identicalPathGraph_four (k : Fin 3) :
    ¬ IsStar (colorClass (identicalPathGraph 4) Prod.fst k) :=
  ((isMonoSpanningPathColoring_identicalPathGraph 4).isSpanningPath k).not_isStar_of_four_le (by
    rw [identicalPathGraph_vertexSet, Set.ncard_univ, Nat.card_fin])

end IdenticalPathWitness

end Papers.arxiv_2310_19242
