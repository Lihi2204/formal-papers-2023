module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "On the maximum
   number of connected induced subgraphs of a graph", arXiv:2303.01964 (v1),
   https://arxiv.org/abs/2303.01964v1. Original paper copyright (c) 2023 Audace A. V. Dossou-Olory,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2303_01964.PendantFamilies

/-!
# Bridge Sets, Bridge Counts, Cut Decompositions, and Extremal Bridge Families

This module develops the bridge-counting infrastructure for `arXiv:2303.01964v1` on arbitrary
simple graphs without `[DecidableRel]` or `[DecidableEq]` assumptions:

1. **Bridge sets, bridge counts, isomorphism invariance, and component-increase criteria**:
   defines `bridgeSet G` (`{e : Sym2 V | e ∈ G.edgeSet ∧ G.IsBridge e}`, agreeing with
   `{e | G.IsBridge e}` whenever `G` is preconnected or connected) and
   `bridgeCount G := Nat.card (bridgeSet G)`; establishes isomorphism invariance, the
   component-increase characterization of bridges, and comparisons with `pendantVertexCount G`.
2. **Partition additivity, bridge-cut decomposition, and order bounds**:
   proves `bridgeCount_of_compl_no_edges`, analyzes the two-component cut
   `A := ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp` of a bridge `s(u, v)` in a
   connected graph `G`, and deduces `bridgeCount G ≤ |V| - 1` for connected graphs,
   `bridgeCount G = |V| - 1` for trees, and `bridgeCount G ≠ |V| - 2` for connected graphs of
   order at least `3`.
3. **Exact bridge counts for the three extremal graph families**:
   computes `bridgeCount` on `cliqueStarGraph`, `subdividedStarGraph`, and `starDisjointSingleton`.

## Main declarations

- **Bridge set, bridge count, isomorphism invariance, and component characterization**:
  `bridgeSet`, `bridgeSet_def`, `mem_bridgeSet_iff`, `mk_mem_bridgeSet_iff`,
  `mem_edgeSet_of_isBridge_of_preconnected`, `mem_bridgeSet_iff_isBridge_of_connected`,
  `bridgeSet_eq_of_connected`, `bridgeCount`, `bridgeCount_def`, `isBridge_map_iff_of_iso`,
  `bridgeSetEquiv_of_iso`, `bridgeCount_eq_of_iso`, `bridgeCount_map_equiv`,
  `bridgeCount_map_toEmbedding`, `mem_bridgeSet_iff_natCard_connectedComponent_lt`,
  `mem_bridgeSet_iff_mem_and_natCard_connectedComponent_lt`,
  `isBridge_iff_natCard_connectedComponent_lt_of_mem_edgeSet`,
  `isBridge_iff_mem_and_natCard_connectedComponent_lt`, `pendantVertexCount_le_bridgeCount`,
  `pendantVertexCount_eq_bridgeCount_of_forall_isBridge_isPendantEdge`.
- **Partition additivity, bridge-cut decomposition, and connected/tree bounds**:
  `bridgeCount_of_compl_no_edges`, `self_mem_supp_deleteEdges`,
  `mem_compl_supp_deleteEdges_of_isBridge`, `compl_supp_deleteEdges_eq_of_connected`,
  `connected_induce_supp_deleteEdges`, `connected_induce_compl_supp_deleteEdges_of_isBridge`,
  `adj_iff_eq_of_mem_supp_deleteEdges_of_isBridge`,
  `bridgeCount_eq_one_add_induce_supp_deleteEdges`,
  `nontrivial_supp_deleteEdges_of_not_isPendantEdge`,
  `nontrivial_compl_supp_deleteEdges_of_not_isPendantEdge`,
  `bridgeCount_le_sub_one_of_connected`, `bridgeSet_of_isAcyclic`, `bridgeCount_of_isTree`,
  `bridgeCount_eq_one_of_connected_of_natCard_eq_two`, `bridgeCount_ne_sub_two_of_connected`.
- **Bridge counts of canonical extremal families**:
  `isBridge_cliqueStarGraph_iff_isPendantEdge`, `bridgeCount_cliqueStarGraph`,
  `bridgeCount_subdividedStarGraph`, `bridgeCount_starDisjointSingleton`.

## Source correspondence

- `arXiv:2303.01964v1`:
  - Section 1, line 83: bridges (cut-edges) as edges whose deletion increases the number of
    connected components, and cycle-avoidance characterization.
  - Section 2, lines 304–319: bridge counts of the extremal families $J_{n, b}$ (`cliqueStarGraph`,
    `subdividedStarGraph`) and $S_{n - 1} \sqcup K_1$ (`starDisjointSingleton`), and reduction from
    bridges to pendant edges/vertices.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01964

open SimpleGraph

/-! ### Bridge sets, bridge counts, isomorphism transport, and component increase -/

section BridgeDefs

variable {V W : Type*}

/-- The set of bridge edges of a simple graph `G`, consisting of all edges `e ∈ G.edgeSet` whose
endpoints become unreachable in `G.deleteEdges {e}`. -/
def bridgeSet (G : SimpleGraph V) : Set (Sym2 V) :=
  {e : Sym2 V | e ∈ G.edgeSet ∧ G.IsBridge e}

/-- Explicit set-builder unfolding of `bridgeSet`. -/
theorem bridgeSet_def (G : SimpleGraph V) :
    bridgeSet G = {e : Sym2 V | e ∈ G.edgeSet ∧ G.IsBridge e} := (rfl)

@[simp, grind =] theorem mem_bridgeSet_iff {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ bridgeSet G ↔ e ∈ G.edgeSet ∧ G.IsBridge e := .rfl

/-- Characterization of `bridgeSet` membership on an unordered pair `s(u, v)`. -/
@[grind =] theorem mk_mem_bridgeSet_iff {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ bridgeSet G ↔ G.Adj u v ∧ G.IsBridge s(u, v) := by
  rw [mem_bridgeSet_iff, mem_edgeSet]

/-- Every element of `bridgeSet G` belongs to `G.edgeSet`. -/
theorem bridgeSet_subset_edgeSet (G : SimpleGraph V) : bridgeSet G ⊆ G.edgeSet := fun _ h ↦ h.1

/-- On a preconnected graph `G`, every `e` satisfying `G.IsBridge e` is an actual edge of `G`. -/
theorem mem_edgeSet_of_isBridge_of_preconnected {G : SimpleGraph V} (hG : G.Preconnected)
    {e : Sym2 V} (hb : G.IsBridge e) : e ∈ G.edgeSet := by
  induction e with | h u v
  exact G.mem_edgeSet.mpr (hb.reachable_iff_adj.mp (hG u v))

/-- On a preconnected graph `G`, membership in `bridgeSet G` coincides with `G.IsBridge`. -/
theorem mem_bridgeSet_iff_isBridge_of_preconnected {G : SimpleGraph V} (hG : G.Preconnected)
    {e : Sym2 V} : e ∈ bridgeSet G ↔ G.IsBridge e :=
  ⟨fun h ↦ h.2, fun hb ↦ ⟨mem_edgeSet_of_isBridge_of_preconnected hG hb, hb⟩⟩

/-- On a connected graph `G`, membership in `bridgeSet G` coincides with `G.IsBridge`. -/
theorem mem_bridgeSet_iff_isBridge_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {e : Sym2 V} : e ∈ bridgeSet G ↔ G.IsBridge e :=
  mem_bridgeSet_iff_isBridge_of_preconnected hG.preconnected

/-- On a connected graph `G`, `bridgeSet G` equals `{e : Sym2 V | G.IsBridge e}`. -/
theorem bridgeSet_eq_of_connected {G : SimpleGraph V} (hG : G.Connected) :
    bridgeSet G = {e : Sym2 V | G.IsBridge e} :=
  Set.ext fun _ ↦ mem_bridgeSet_iff_isBridge_of_connected hG

/-- Every pendant edge of `G` belongs to `bridgeSet G`. -/
theorem IsPendantEdge.mem_bridgeSet {G : SimpleGraph V} {e : Sym2 V} (he : IsPendantEdge G e) :
    e ∈ bridgeSet G :=
  ⟨(isPendantEdge_iff.mp he).1, he.isBridge⟩

/-- The number of bridges of `G`, defined as `Nat.card (bridgeSet G)`. -/
noncomputable def bridgeCount (G : SimpleGraph V) : ℕ := Nat.card (bridgeSet G)

/-- Definitional unfolding of `bridgeCount`. -/
theorem bridgeCount_def (G : SimpleGraph V) : bridgeCount G = Nat.card (bridgeSet G) := (rfl)

@[simp] theorem bridgeSet_bot : bridgeSet (⊥ : SimpleGraph V) = ∅ := by ext e; simp

@[simp] theorem bridgeCount_bot : bridgeCount (⊥ : SimpleGraph V) = 0 := by
  rw [bridgeCount_def, bridgeSet_bot, Nat.card_of_isEmpty]

/-- Every graph on a subsingleton vertex type has `0` bridges. -/
theorem bridgeCount_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : bridgeCount G = 0 := by
  have hemp : bridgeSet G = ∅ := by
    ext e; induction e with | h u v
    rw [mk_mem_bridgeSet_iff, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ h.1.ne (Subsingleton.elim u v)
  rw [bridgeCount_def, hemp, Nat.card_of_isEmpty]

private def deleteEdgesSingletonIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (e : Sym2 V) : G.deleteEdges {e} ≃g H.deleteEdges {e.map f} where
  toEquiv := f.toEquiv
  map_rel_iff' := @fun x y ↦ by
    rw [deleteEdges_adj, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_singleton_iff]
    change H.Adj (f x) (f y) ∧ s(x, y).map f ≠ e.map f ↔ G.Adj x y ∧ s(x, y) ≠ e
    rw [f.map_adj_iff]
    exact and_congr_right' (not_congr (Sym2.map.injective f.injective).eq_iff)

/-- A graph isomorphism preserves `IsBridge` under `Sym2.map`. -/
theorem isBridge_map_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {e : Sym2 V} : H.IsBridge (e.map f) ↔ G.IsBridge e := by
  induction e with | h u v
  change H.IsBridge s(f u, f v) ↔ G.IsBridge s(u, v)
  rw [isBridge_iff, isBridge_iff]
  exact not_congr (deleteEdgesSingletonIso f s(u, v)).reachable_iff

/-- A graph isomorphism preserves membership in `bridgeSet` under `Sym2.map`. -/
theorem map_mem_bridgeSet_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {e : Sym2 V} : e.map f ∈ bridgeSet H ↔ e ∈ bridgeSet G := by
  induction e with | h u v
  have hb := isBridge_map_iff_of_iso f (e := s(u, v))
  change s(f u, f v) ∈ bridgeSet H ↔ s(u, v) ∈ bridgeSet G
  change H.IsBridge s(f u, f v) ↔ G.IsBridge s(u, v) at hb
  rw [mk_mem_bridgeSet_iff, mk_mem_bridgeSet_iff, f.map_adj_iff, hb]

/-- Canonical equivalence between `bridgeSet G` and `bridgeSet H` induced by `f : G ≃g H`. -/
def bridgeSetEquiv_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    bridgeSet G ≃ bridgeSet H where
  toFun e := ⟨e.1.map f, (map_mem_bridgeSet_iff_of_iso f).mpr e.2⟩
  invFun e := ⟨e.1.map f.symm, (map_mem_bridgeSet_iff_of_iso f.symm).mpr e.2⟩
  left_inv := fun ⟨e₀, _⟩ ↦ Subtype.ext <| by
    induction e₀ with | h u v
    exact congrArg₂ (fun a b ↦ s(a, b)) (f.symm_apply_apply u) (f.symm_apply_apply v)
  right_inv := fun ⟨e₀, _⟩ ↦ Subtype.ext <| by
    induction e₀ with | h u v
    exact congrArg₂ (fun a b ↦ s(a, b)) (f.apply_symm_apply u) (f.apply_symm_apply v)

/-- Isomorphic graphs have the same number of bridges. -/
theorem bridgeCount_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    bridgeCount G = bridgeCount H :=
  Nat.card_congr (bridgeSetEquiv_of_iso f)

@[simp] theorem bridgeCount_map_equiv (f : V ≃ W) (G : SimpleGraph V) :
    bridgeCount (G.map f) = bridgeCount G :=
  (bridgeCount_eq_of_iso (Iso.map f G)).symm

/-- Pushing a graph forward along the embedding of a vertex equivalence preserves `bridgeCount`. -/
theorem bridgeCount_map_toEmbedding (f : V ≃ W) (G : SimpleGraph V) :
    bridgeCount (G.map f.toEmbedding) = bridgeCount G :=
  (bridgeCount_eq_of_iso (Iso.map f G)).symm

/-- On a finite vertex type, `e ∈ bridgeSet G` if and only if deleting `e` strictly increases the
number of connected components of `G`. -/
theorem mem_bridgeSet_iff_natCard_connectedComponent_lt [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} :
    e ∈ bridgeSet G ↔
      Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges {e}).ConnectedComponent := by
  classical
  let G' := G.deleteEdges {e}
  have := Fintype.ofFinite G.ConnectedComponent
  have := Fintype.ofFinite G'.ConnectedComponent
  let π : G'.ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE (deleteEdges_le {e}))
  have hsurj : Function.Surjective π := ConnectedComponent.surjective_map_ofLE (deleteEdges_le {e})
  have hle : Nat.card G.ConnectedComponent ≤ Nat.card G'.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective π hsurj
  have hinj_iff : Function.Injective π ↔ ∀ x y : V, G.Reachable x y → G'.Reachable x y := by
    refine ⟨fun hinj x y hr ↦ ConnectedComponent.exact (hinj ?_),
      fun hall ↦ ConnectedComponent.ind₂ fun x y hxy ↦ ?_⟩
    · simpa only [π, ConnectedComponent.map_mk, Hom.ofLE_apply] using ConnectedComponent.sound hr
    · simp only [π, ConnectedComponent.map_mk, Hom.ofLE_apply] at hxy
      exact ConnectedComponent.sound (hall x y (ConnectedComponent.exact hxy))
  have hbij := Nat.bijective_iff_surjective_and_card π
  rw [hle.lt_iff_ne, ne_eq, eq_comm,
    show Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent ↔ Function.Injective π from
      ⟨fun hc ↦ (hbij.mpr ⟨hsurj, hc⟩).1, fun hi ↦ (hbij.mp ⟨hi, hsurj⟩).2⟩,
    hinj_iff]
  induction e with | h u v
  rw [mk_mem_bridgeSet_iff, isBridge_iff]
  refine ⟨fun ⟨hadj, hnr⟩ hall ↦ hnr (hall u v hadj.reachable), fun hnot ↦ ?_⟩
  have hadj : G.Adj u v := by
    by_contra hna
    have hG' : G' = G := by
      ext x y
      simp only [G', deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact fun hxy heq ↦ hna (G.mem_edgeSet.mp (heq ▸ G.mem_edgeSet.mpr hxy))
    exact hnot fun x y hr ↦ hG' ▸ hr
  exact ⟨hadj,
    fun hr' ↦ hnot fun _ _ hr ↦ hr.reachable_deleteEdges_of_not_isBridge (not_not.mpr hr')⟩

/-- Equivalent form of `mem_bridgeSet_iff_natCard_connectedComponent_lt` making membership in
`G.edgeSet` explicit alongside component-count increase. -/
theorem mem_bridgeSet_iff_mem_and_natCard_connectedComponent_lt [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} :
    e ∈ bridgeSet G ↔
      e ∈ G.edgeSet ∧
        Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges {e}).ConnectedComponent :=
  ⟨fun h ↦ ⟨h.1, mem_bridgeSet_iff_natCard_connectedComponent_lt.mp h⟩,
    fun h ↦ mem_bridgeSet_iff_natCard_connectedComponent_lt.mpr h.2⟩

/-- For an edge `e ∈ G.edgeSet` of a finite graph `G`, `G.IsBridge e` holds if and only if deleting
`e` strictly increases the number of connected components of `G`. -/
theorem isBridge_iff_natCard_connectedComponent_lt_of_mem_edgeSet [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔
      Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges {e}).ConnectedComponent := by
  rw [← mem_bridgeSet_iff_natCard_connectedComponent_lt, mem_bridgeSet_iff, and_iff_right he]

/-- On a connected finite graph `G`, `G.IsBridge e` holds if and only if `e` is an edge of `G`
whose deletion strictly increases the number of connected components of `G`. -/
theorem isBridge_iff_mem_and_natCard_connectedComponent_lt [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {e : Sym2 V} :
    G.IsBridge e ↔
      e ∈ G.edgeSet ∧
        Nat.card G.ConnectedComponent < Nat.card (G.deleteEdges {e}).ConnectedComponent := by
  rw [← mem_bridgeSet_iff_isBridge_of_connected hconn,
    mem_bridgeSet_iff_mem_and_natCard_connectedComponent_lt]

/-- On a connected finite graph `G` of order at least `3`, the number of pendant vertices does not
exceed the number of bridges. -/
theorem pendantVertexCount_le_bridgeCount [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 3 ≤ Nat.card V) : pendantVertexCount G ≤ bridgeCount G := by
  rw [← natCard_pendantEdge_eq_pendantVertexCount hconn hcard, bridgeCount_def]
  exact Nat.card_mono (Set.toFinite (bridgeSet G)) fun _ he ↦ IsPendantEdge.mem_bridgeSet he

/-- On a connected finite graph `G` of order at least `3` in which every bridge is a pendant edge,
`pendantVertexCount G` equals `bridgeCount G`. -/
theorem pendantVertexCount_eq_bridgeCount_of_forall_isBridge_isPendantEdge [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Nat.card V)
    (h : ∀ e, G.IsBridge e → IsPendantEdge G e) : pendantVertexCount G = bridgeCount G := by
  rw [← natCard_pendantEdge_eq_pendantVertexCount hconn hcard, bridgeCount_def]
  have hset : {e : Sym2 V | IsPendantEdge G e} = bridgeSet G :=
    Set.ext fun e ↦ ⟨IsPendantEdge.mem_bridgeSet, fun he ↦ h e he.2⟩
  rw [hset]

end BridgeDefs

/-! ### Partition additivity, bridge-cut decomposition, and connected/tree bounds -/

section PartitionAndBridgeCut

universe u

private lemma reachable_deleteEdges_induce_iff_of_no_edges {V : Type u} {G : SimpleGraph V}
    {B : Set V} (hno : ∀ x ∈ B, ∀ y ∉ B, ¬ G.Adj x y) (b₁ b₂ : B) :
    ((G.induce B).deleteEdges {s(b₁, b₂)}).Reachable b₁ b₂ ↔
      (G.deleteEdges {s(b₁.1, b₂.1)}).Reachable b₁.1 b₂.1 := by
  refine ⟨fun ⟨q⟩ ↦ ?_, fun ⟨p⟩ ↦ ?_⟩
  · have hstep : ∀ {x y : B} (r : ((G.induce B).deleteEdges {s(b₁, b₂)}).Walk x y),
        (G.deleteEdges {s(b₁.1, b₂.1)}).Reachable x.1 y.1 := by
      intro x y r; induction r with
      | nil => exact .rfl
      | @cons x y _ hxy _ ih =>
        rw [deleteEdges_adj, Set.mem_singleton_iff, induce_adj] at hxy
        have hne : s(x.1, y.1) ≠ s(b₁.1, b₂.1) :=
          fun heq ↦ hxy.2 (Sym2.map.injective Subtype.val_injective heq)
        exact (deleteEdges_adj.mpr ⟨hxy.1, hne⟩).reachable.trans ih
    exact hstep q
  · have hstep : ∀ {x y : V} (r : (G.deleteEdges {s(b₁.1, b₂.1)}).Walk x y) (hx : x ∈ B),
        ∃ hy : y ∈ B, ((G.induce B).deleteEdges {s(b₁, b₂)}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y r hx; induction r with
      | nil => exact ⟨hx, .rfl⟩
      | @cons x y _ hxy _ ih =>
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
        have hy : y ∈ B := by_contra fun hy ↦ hno x hx y hy hxy.1
        obtain ⟨hz, hrz⟩ := ih hy
        have hne : s((⟨x, hx⟩ : B), ⟨y, hy⟩) ≠ s(b₁, b₂) :=
          fun heq ↦ hxy.2 (congrArg (Sym2.map Subtype.val) heq)
        have hadj : ((G.induce B).deleteEdges {s(b₁, b₂)}).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
          deleteEdges_adj.mpr ⟨hxy.1, hne⟩
        exact ⟨hz, hadj.reachable.trans hrz⟩
    exact (hstep p b₁.2).2

private lemma map_coe_mem_bridgeSet_iff_of_no_edges {V : Type u} {G : SimpleGraph V} {B : Set V}
    (hno : ∀ x ∈ B, ∀ y ∉ B, ¬ G.Adj x y) {e : Sym2 B} :
    e.map Subtype.val ∈ bridgeSet G ↔ e ∈ bridgeSet (G.induce B) := by
  induction e with | h b₁ b₂
  change s(b₁.1, b₂.1) ∈ bridgeSet G ↔ s(b₁, b₂) ∈ bridgeSet (G.induce B)
  rw [mk_mem_bridgeSet_iff, mk_mem_bridgeSet_iff, isBridge_iff, isBridge_iff, induce_adj,
    reachable_deleteEdges_induce_iff_of_no_edges hno b₁ b₂]

/-- When `G` has no edges crossing between `A` and `Aᶜ`, `bridgeCount G` splits additively as
`bridgeCount (G.induce A) + bridgeCount (G.induce Aᶜ)`. -/
theorem bridgeCount_of_compl_no_edges {V : Type u} [Finite V] {G : SimpleGraph V} {A : Set V}
    (hno : ∀ a ∈ A, ∀ b ∉ A, ¬ G.Adj a b) :
    bridgeCount G = bridgeCount (G.induce A) + bridgeCount (G.induce Aᶜ) := by
  have hno_compl : ∀ x ∈ (Aᶜ : Set V), ∀ y ∉ (Aᶜ : Set V), ¬ G.Adj x y :=
    fun x hx y hy hadj ↦ hno y (not_not.mp hy) x hx hadj.symm
  have hdisj : ∀ (e₁ : Sym2 A) (e₂ : Sym2 (Aᶜ : Set V)),
      e₁.map Subtype.val ≠ e₂.map Subtype.val := by
    intro e₁ e₂ heq
    induction e₁ with | h a₁ a₂
    induction e₂ with | h c₁ c₂
    rcases Sym2.eq_iff.mp (heq : s(a₁.1, a₂.1) = s(c₁.1, c₂.1)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact c₁.2 (h1 ▸ a₁.2)
    · exact c₂.2 (h1 ▸ a₁.2)
  let fwd : bridgeSet (G.induce A) ⊕ bridgeSet (G.induce Aᶜ) → bridgeSet G := fun
    | .inl e => ⟨e.1.map Subtype.val, (map_coe_mem_bridgeSet_iff_of_no_edges hno).mpr e.2⟩
    | .inr e => ⟨e.1.map Subtype.val, (map_coe_mem_bridgeSet_iff_of_no_edges hno_compl).mpr e.2⟩
  have hinj : Function.Injective fwd := by
    rintro (⟨e₁, _⟩ | ⟨e₁, _⟩) (⟨e₂, _⟩ | ⟨e₂, _⟩) heq
    · exact congrArg Sum.inl (Subtype.ext
        (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)))
    · exact (hdisj e₁ e₂ (congrArg Subtype.val heq)).elim
    · exact (hdisj e₂ e₁ (congrArg Subtype.val heq).symm).elim
    · exact congrArg Sum.inr (Subtype.ext
        (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)))
  have hsurj : Function.Surjective fwd := by
    rintro ⟨e, he⟩; induction e with | h u v
    obtain ⟨hadj, _⟩ := mk_mem_bridgeSet_iff.mp he
    by_cases hu : u ∈ A
    · have hv : v ∈ A := by_contra fun hv ↦ hno u hu v hv hadj
      let eA : Sym2 A := s(⟨u, hu⟩, ⟨v, hv⟩)
      exact ⟨.inl ⟨eA, (map_coe_mem_bridgeSet_iff_of_no_edges hno (e := eA)).mp he⟩, rfl⟩
    · have hv : v ∈ (Aᶜ : Set V) := fun hvA ↦ hno v hvA u hu hadj.symm
      let eAc : Sym2 (Aᶜ : Set V) := s(⟨u, hu⟩, ⟨v, hv⟩)
      exact ⟨.inr ⟨eAc, (map_coe_mem_bridgeSet_iff_of_no_edges hno_compl (e := eAc)).mp he⟩, rfl⟩
  rw [bridgeCount_def, bridgeCount_def, bridgeCount_def,
    ← Nat.card_congr (Equiv.ofBijective fwd ⟨hinj, hsurj⟩), Nat.card_sum]

/-- Vertex `u` belongs to the support of its own connected component in
`G.deleteEdges {s(u, v)}`. -/
theorem self_mem_supp_deleteEdges {V : Type u} (G : SimpleGraph V) (u v : V) :
    u ∈ ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp :=
  ConnectedComponent.connectedComponentMk_mem

/-- When `G.IsBridge s(u, v)`, `v` does not belong to the `u`-component support of
`G.deleteEdges {s(u, v)}`. -/
theorem notMem_supp_deleteEdges_of_isBridge {V : Type u} {G : SimpleGraph V} {u v : V}
    (hb : G.IsBridge s(u, v)) :
    v ∉ ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp := by
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  exact isBridge_iff.mp hb

/-- When `G.IsBridge s(u, v)`, `v` belongs to the complement of the `u`-component support of
`G.deleteEdges {s(u, v)}`. -/
theorem mem_compl_supp_deleteEdges_of_isBridge {V : Type u} {G : SimpleGraph V} {u v : V}
    (hb : G.IsBridge s(u, v)) :
    v ∈ (((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)ᶜ :=
  notMem_supp_deleteEdges_of_isBridge hb

/-- On a connected graph `G` with bridge `s(u, v)`, the complement of the `u`-component support in
`G.deleteEdges {s(u, v)}` is precisely the `v`-component support in `G.deleteEdges {s(u, v)}`. -/
theorem compl_supp_deleteEdges_eq_of_connected {V : Type u} {G : SimpleGraph V} {u v : V}
    (hconn : G.Connected) (hb : G.IsBridge s(u, v)) :
    (((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)ᶜ =
      ((G.deleteEdges {s(u, v)}).connectedComponentMk v).supp := by
  let G' := G.deleteEdges {s(u, v)}
  let Cu := G'.connectedComponentMk u
  let Cv := G'.connectedComponentMk v
  have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ Cu.supp ∪ Cv.supp → b ∈ Cu.supp ∪ Cv.supp := by
    intro a b p ha; induction p with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      apply ih
      by_cases heq : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact .inr ConnectedComponent.connectedComponentMk_mem
        · exact .inl ConnectedComponent.connectedComponentMk_mem
      · have hxy' : G'.Adj x y := deleteEdges_adj.mpr ⟨hxy, heq⟩
        exact ha.imp (fun hx ↦ Cu.mem_supp_of_adj_mem_supp hx hxy')
          (fun hx ↦ Cv.mem_supp_of_adj_mem_supp hx hxy')
  ext z
  simp only [Set.mem_compl_iff]
  refine ⟨fun hzu ↦ ?_, fun hzv hzu ↦ ?_⟩
  · obtain ⟨p⟩ := hconn u z
    exact (hwalk p (.inl ConnectedComponent.connectedComponentMk_mem)).resolve_left hzu
  · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hzu hzv
    exact isBridge_iff.mp hb (hzu.symm.trans hzv)

/-- The subgraph of `G` induced by `((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp` is
always connected. -/
theorem connected_induce_supp_deleteEdges {V : Type u} (G : SimpleGraph V) (u v : V) :
    (G.induce ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp).Connected := by
  let C := (G.deleteEdges {s(u, v)}).connectedComponentMk u
  have hle : (G.deleteEdges {s(u, v)}).induce C.supp ≤ G.induce C.supp :=
    fun _ _ h ↦ (deleteEdges_adj.mp h).1
  exact C.connected_toSimpleGraph.mono hle

/-- On a connected graph `G` with bridge `s(u, v)`, the subgraph induced by the complement of
`((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp` is connected. -/
theorem connected_induce_compl_supp_deleteEdges_of_isBridge {V : Type u} {G : SimpleGraph V}
    {u v : V} (hconn : G.Connected) (hb : G.IsBridge s(u, v)) :
    (G.induce (((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)ᶜ).Connected := by
  rw [compl_supp_deleteEdges_eq_of_connected hconn hb]
  have heq : ({s(u, v)} : Set (Sym2 V)) = {s(v, u)} := by rw [Sym2.eq_swap]
  exact heq ▸ connected_induce_supp_deleteEdges G v u

/-- On a connected graph `G` with bridge `s(u, v)`, `s(u, v)` is the unique edge of `G` crossing
between `A := ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp` and `Aᶜ`: for `x ∈ A` and
`y ∈ Aᶜ`, `G.Adj x y ↔ x = u ∧ y = v`. -/
theorem adj_iff_eq_of_mem_supp_deleteEdges_of_isBridge {V : Type u} {G : SimpleGraph V} {u v : V}
    (hconn : G.Connected) (hb : G.IsBridge s(u, v)) {x y : V}
    (hx : x ∈ ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)
    (hy : y ∈ (((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)ᶜ) :
    G.Adj x y ↔ x = u ∧ y = v := by
  have huv : G.Adj u v := hb.reachable_iff_adj.mp (hconn u v)
  refine ⟨fun hxy ↦ ?_, fun ⟨rfl, rfl⟩ ↦ huv⟩
  have heq : s(x, y) = s(u, v) := by
    by_contra hne
    have hxy' : (G.deleteEdges {s(u, v)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, hne⟩
    exact hy (((G.deleteEdges {s(u, v)}).connectedComponentMk u).mem_supp_of_adj_mem_supp hx hxy')
  rcases Sym2.eq_iff.mp heq with h | h
  · exact h
  · exact (notMem_supp_deleteEdges_of_isBridge hb (h.1 ▸ hx)).elim

private lemma bridgeSet_eq_insert_deleteEdges_of_mem_bridgeSet {V : Type u} {G : SimpleGraph V}
    {u v : V} (hb : s(u, v) ∈ bridgeSet G) :
    bridgeSet G = insert s(u, v) (bridgeSet (G.deleteEdges {s(u, v)})) := by
  obtain ⟨huv, hbr⟩ := mk_mem_bridgeSet_iff.mp hb
  let G' := G.deleteEdges {s(u, v)}
  have hsup : G' ⊔ edge u v = G := by
    ext x y; rw [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro (⟨hxy, _⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact hxy
      · exact huv
      · exact huv.symm
    · by_cases heq : s(x, y) = s(u, v)
      · exact .inr ⟨Sym2.eq_iff.mp heq, hxy.ne⟩
      · exact .inl ⟨hxy, heq⟩
  ext e; rw [Set.mem_insert_iff]
  by_cases he : e = s(u, v)
  · subst he; exact ⟨fun _ ↦ .inl rfl, fun _ ↦ hb⟩
  · simp only [he, false_or, mem_bridgeSet_iff, edgeSet_deleteEdges, Set.mem_sdiff]
    refine ⟨fun ⟨heG, heB⟩ ↦ ⟨⟨heG, Set.notMem_singleton_iff.mpr he⟩,
        heB.anti (deleteEdges_le _)⟩,
      fun ⟨⟨heG, heS⟩, heB'⟩ ↦ ⟨heG, ?_⟩⟩
    exact hsup ▸ IsBridge.sup_edge_of_not_reachable_of_isBridge (isBridge_iff.mp hbr) heB'
      (by rw [edgeSet_deleteEdges]; exact ⟨heG, heS⟩)

/-- Bridge-cut decomposition formula for `bridgeCount`: deleting a bridge `s(u, v)` of a connected
finite graph `G` decomposes `bridgeCount G` into `1` plus the bridge counts of the two induced sides
`G.induce A` and `G.induce Aᶜ`. -/
theorem bridgeCount_eq_one_add_induce_supp_deleteEdges {V : Type u} [Finite V] {G : SimpleGraph V}
    {u v : V} (hconn : G.Connected) (hb : G.IsBridge s(u, v)) :
    bridgeCount G =
      1 + bridgeCount (G.induce ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp) +
        bridgeCount (G.induce (((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)ᶜ) := by
  let G' := G.deleteEdges {s(u, v)}
  let A : Set V := (G'.connectedComponentMk u).supp
  have hb_mem : s(u, v) ∈ bridgeSet G := (mem_bridgeSet_iff_isBridge_of_connected hconn).mpr hb
  have hnotMem : s(u, v) ∉ bridgeSet G' := fun hmem ↦ by
    have hedge := hmem.1
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hedge
    exact hedge.2 rfl
  have hG_count : bridgeCount G = 1 + bridgeCount G' := by
    rw [bridgeCount_def, bridgeCount_def, bridgeSet_eq_insert_deleteEdges_of_mem_bridgeSet hb_mem,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnotMem]
    omega
  have hno' : ∀ a ∈ A, ∀ b ∉ A, ¬ G'.Adj a b :=
    fun a ha b hb hadj ↦ hb ((G'.connectedComponentMk u).mem_supp_of_adj_mem_supp ha hadj)
  have hindA : G'.induce A = G.induce A := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, G', deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩
    · exact notMem_supp_deleteEdges_of_isBridge hb (show v ∈ A from hy_eq ▸ hy)
    · exact notMem_supp_deleteEdges_of_isBridge hb (show v ∈ A from hx_eq ▸ hx)
  have hindAc : G'.induce Aᶜ = G.induce Aᶜ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, G', deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro _ heq
    rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
    · exact hx (hx_eq ▸ self_mem_supp_deleteEdges G u v)
    · exact hy (hy_eq ▸ self_mem_supp_deleteEdges G u v)
  rw [hG_count, bridgeCount_of_compl_no_edges hno', hindA, hindAc, Nat.add_assoc]

/-- If `s(u, v)` is a non-pendant bridge of a connected graph `G`, then the `u`-side component
`((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp` contains at least two vertices. -/
theorem nontrivial_supp_deleteEdges_of_not_isPendantEdge {V : Type u} {G : SimpleGraph V}
    {u v : V} (hconn : G.Connected) (hb : G.IsBridge s(u, v)) (hnp : ¬ IsPendantEdge G s(u, v)) :
    Nontrivial ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp := by
  let A : Set V := ((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp
  have huv : G.Adj u v := hb.reachable_iff_adj.mp (hconn u v)
  have hu_notP : u ∉ pendantVertexSet G :=
    fun huP ↦ hnp (isPendantEdge_mk_iff.mpr ⟨huv, .inl huP⟩)
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  refine hu_notP (mem_pendantVertexSet_of_existsUnique_adj ⟨v, huv, fun w huw ↦ ?_⟩)
  by_cases hw : w ∈ A
  · have heq : (⟨w, hw⟩ : A) = ⟨u, self_mem_supp_deleteEdges G u v⟩ := Subsingleton.elim _ _
    exact (huw.ne (congrArg Subtype.val heq).symm).elim
  · exact (adj_iff_eq_of_mem_supp_deleteEdges_of_isBridge hconn hb
      (self_mem_supp_deleteEdges G u v) hw |>.mp huw).2

/-- If `s(u, v)` is a non-pendant bridge of a connected graph `G`, then the `v`-side component
`(((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)ᶜ` contains at least two vertices. -/
theorem nontrivial_compl_supp_deleteEdges_of_not_isPendantEdge {V : Type u} {G : SimpleGraph V}
    {u v : V} (hconn : G.Connected) (hb : G.IsBridge s(u, v)) (hnp : ¬ IsPendantEdge G s(u, v)) :
    Nontrivial ((((G.deleteEdges {s(u, v)}).connectedComponentMk u).supp)ᶜ : Set V) := by
  rw [compl_supp_deleteEdges_eq_of_connected hconn hb]
  have heq : s(u, v) = s(v, u) := Sym2.eq_swap
  rw [heq] at hb hnp ⊢
  exact nontrivial_supp_deleteEdges_of_not_isPendantEdge hconn hb hnp

/-- Every connected finite graph `G` on `Nat.card V ≥ 1` vertices has at most `Nat.card V - 1`
bridges, proved by strong induction on `Nat.card V` via bridge-cut decomposition. -/
theorem bridgeCount_le_sub_one_of_connected {V : Type u} [Finite V] {G : SimpleGraph V}
    (hV : 1 ≤ Nat.card V) (hconn : G.Connected) :
    bridgeCount G ≤ Nat.card V - 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hV
  have hmain : ∀ m : ℕ, ∀ {U : Type u} [Finite U] (H : SimpleGraph U),
      Nat.card U = 1 + m → H.Connected → bridgeCount H ≤ m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro U _ H hcard Hconn
      rcases (bridgeSet H).eq_empty_or_nonempty with hemp | ⟨e, he⟩
      · rw [bridgeCount_def, hemp, Nat.card_of_isEmpty]; exact Nat.zero_le m
      · induction e with | h u v
        have hb : H.IsBridge s(u, v) := he.2
        let A : Set U := ((H.deleteEdges {s(u, v)}).connectedComponentMk u).supp
        have hA_pos : 1 ≤ Nat.card A := @Nat.card_pos A ⟨⟨u, self_mem_supp_deleteEdges H u v⟩⟩ _
        have hAc_pos : 1 ≤ Nat.card (Aᶜ : Set U) :=
          @Nat.card_pos (Aᶜ : Set U) ⟨⟨v, mem_compl_supp_deleteEdges_of_isBridge hb⟩⟩ _
        have hsum : Nat.card A + Nat.card (Aᶜ : Set U) = 1 + m := by
          have h := Set.ncard_add_ncard_compl A
          rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard] at h
        obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_add_of_le hA_pos
        obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_add_of_le hAc_pos
        have hb₁ := ih m₁ (by omega) (H.induce A) hm₁ (connected_induce_supp_deleteEdges H u v)
        have hb₂ := ih m₂ (by omega) (H.induce Aᶜ) hm₂
          (connected_induce_compl_supp_deleteEdges_of_isBridge Hconn hb)
        have hsplit : bridgeCount H = 1 + bridgeCount (H.induce A) + bridgeCount (H.induce Aᶜ) :=
          bridgeCount_eq_one_add_induce_supp_deleteEdges Hconn hb
        omega
  have hle := hmain k G hk hconn
  omega

/-- On an acyclic graph `G`, every edge is a bridge, so `bridgeSet G = G.edgeSet`. -/
theorem bridgeSet_of_isAcyclic {V : Type u} {G : SimpleGraph V} (ha : G.IsAcyclic) :
    bridgeSet G = G.edgeSet :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun he ↦ ⟨he, isAcyclic_iff_forall_isBridge.mp ha he⟩⟩

/-- Every finite tree `G` on `V` has `Nat.card V - 1` bridges. -/
theorem bridgeCount_of_isTree {V : Type u} [Finite V] {G : SimpleGraph V} (ht : G.IsTree) :
    bridgeCount G = Nat.card V - 1 := by
  rw [bridgeCount_def, bridgeSet_of_isAcyclic ht.isAcyclic]
  have hcard := ht.ncard_edgeSet_add_one
  rw [← Nat.card_coe_set_eq] at hcard
  omega

/-- Every connected graph on a vertex type of cardinality `2` is a tree and therefore has `1`
bridge. -/
theorem bridgeCount_eq_one_of_connected_of_natCard_eq_two {V : Type u} [Finite V]
    {G : SimpleGraph V} (hV : Nat.card V = 2) (hconn : G.Connected) :
    bridgeCount G = 1 := by
  have hacyc : G.IsAcyclic :=
    IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_natCard, hV]; exact le_rfl)
  rw [bridgeCount_of_isTree ⟨hconn, hacyc⟩, hV]

/-- No connected finite graph `G` of order `Nat.card V ≥ 3` has `Nat.card V - 2` bridges. -/
theorem bridgeCount_ne_sub_two_of_connected {V : Type u} [Finite V] {G : SimpleGraph V}
    (hV : 3 ≤ Nat.card V) (hconn : G.Connected) :
    bridgeCount G ≠ Nat.card V - 2 := by
  have hmain : ∀ n : ℕ, 3 ≤ n → ∀ {U : Type u} [Finite U] (H : SimpleGraph U),
      Nat.card U = n → H.Connected → bridgeCount H ≠ n - 2 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn3 U _ H hcard Hconn hbeq
      have hb_pos : 1 ≤ bridgeCount H := by omega
      have hne : (bridgeSet H).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [bridgeCount_def, hemp, Nat.card_of_isEmpty] at hb_pos; omega
      obtain ⟨e, he⟩ := hne; induction e with | h u v
      have hb : H.IsBridge s(u, v) := he.2
      let A : Set U := ((H.deleteEdges {s(u, v)}).connectedComponentMk u).supp
      have hconnA : (H.induce A).Connected := connected_induce_supp_deleteEdges H u v
      have hconnAc : (H.induce Aᶜ).Connected :=
        connected_induce_compl_supp_deleteEdges_of_isBridge Hconn hb
      have hA_pos : 1 ≤ Nat.card A := @Nat.card_pos A ⟨⟨u, self_mem_supp_deleteEdges H u v⟩⟩ _
      have hAc_pos : 1 ≤ Nat.card (Aᶜ : Set U) :=
        @Nat.card_pos (Aᶜ : Set U) ⟨⟨v, mem_compl_supp_deleteEdges_of_isBridge hb⟩⟩ _
      have hsum : Nat.card A + Nat.card (Aᶜ : Set U) = n := by
        have h := Set.ncard_add_ncard_compl A
        rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard] at h
      have hleA := bridgeCount_le_sub_one_of_connected hA_pos hconnA
      have hleAc := bridgeCount_le_sub_one_of_connected hAc_pos hconnAc
      have hsplit : bridgeCount H = 1 + bridgeCount (H.induce A) + bridgeCount (H.induce Aᶜ) :=
        bridgeCount_eq_one_add_induce_supp_deleteEdges Hconn hb
      rw [hbeq] at hsplit
      have hcase : bridgeCount (H.induce A) = Nat.card A - 2 ∧ 2 ≤ Nat.card A ∨
          bridgeCount (H.induce Aᶜ) = Nat.card (Aᶜ : Set U) - 2 ∧ 2 ≤ Nat.card (Aᶜ : Set U) := by
        omega
      rcases hcase with ⟨hbA, hA2⟩ | ⟨hbAc, hAc2⟩
      · rcases eq_or_lt_of_le hA2 with hA_eq2 | hA_gt2
        · have h1 := bridgeCount_eq_one_of_connected_of_natCard_eq_two hA_eq2.symm hconnA; omega
        · exact ih (Nat.card A) (by omega) hA_gt2 (H.induce A) rfl hconnA hbA
      · rcases eq_or_lt_of_le hAc2 with hAc_eq2 | hAc_gt2
        · have h1 := bridgeCount_eq_one_of_connected_of_natCard_eq_two hAc_eq2.symm hconnAc; omega
        · exact ih (Nat.card (Aᶜ : Set U)) (by omega) hAc_gt2 (H.induce Aᶜ) rfl hconnAc hbAc
  exact hmain (Nat.card V) hV G rfl hconn

end PartitionAndBridgeCut

/-! ### Exact bridge counts for the three extremal graph families -/

section ExtremalFamilyBridgeCounts

/-- For `b + 2 < n`, an unordered pair `e` is a bridge of `cliqueStarGraph n b` if and only if `e`
is a pendant edge of `cliqueStarGraph n b` (all edges inside the `K_{n - b}` clique lie in
triangles since `3 ≤ n - b`). -/
theorem isBridge_cliqueStarGraph_iff_isPendantEdge {n b : ℕ} (hb : b + 2 < n)
    {e : Sym2 (Fin n)} :
    (cliqueStarGraph n b).IsBridge e ↔ IsPendantEdge (cliqueStarGraph n b) e := by
  refine ⟨fun hbr ↦ ?_, IsPendantEdge.isBridge⟩
  have hconn := connected_cliqueStarGraph (b := b) (show 1 ≤ n by omega)
  have hadj_mem := mem_edgeSet_of_isBridge_of_preconnected hconn.preconnected hbr
  induction e with | h i j
  have hadj : (cliqueStarGraph n b).Adj i j := (cliqueStarGraph n b).mem_edgeSet.mp hadj_mem
  by_cases hi : n - b ≤ i.val
  · exact isPendantEdge_mk_iff.mpr ⟨hadj, .inl ((pendantVertexSet_cliqueStarGraph hb).symm ▸ hi)⟩
  · by_cases hj : n - b ≤ j.val
    · exact isPendantEdge_mk_iff.mpr ⟨hadj, .inr ((pendantVertexSet_cliqueStarGraph hb).symm ▸ hj)⟩
    · exfalso
      have hilt : i.val < n - b := Nat.lt_of_not_ge hi
      have hjlt : j.val < n - b := Nat.lt_of_not_ge hj
      let kval : ℕ :=
        if i.val ≠ 0 ∧ j.val ≠ 0 then 0 else if i.val ≠ 1 ∧ j.val ≠ 1 then 1 else 2
      let k : Fin n := ⟨kval, by dsimp [kval]; split_ifs <;> omega⟩
      have hklt : k.val < n - b := by dsimp [k, kval]; split_ifs <;> omega
      have hki : k ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [k, kval] at hv; split_ifs at hv <;> omega
      have hkj : k ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [k, kval] at hv; split_ifs at hv <;> omega
      have hik_adj : ((cliqueStarGraph n b).deleteEdges {s(i, j)}).Adj i k := by
        rw [deleteEdges_adj, Set.mem_singleton_iff, cliqueStarGraph_adj]
        refine ⟨⟨hki.symm, .inr (.inr ⟨hilt, hklt⟩)⟩, fun heq ↦ ?_⟩
        exact (Sym2.eq_iff.mp heq).elim (fun h ↦ hkj h.2) (fun h ↦ hki h.2)
      have hkj_adj : ((cliqueStarGraph n b).deleteEdges {s(i, j)}).Adj k j := by
        rw [deleteEdges_adj, Set.mem_singleton_iff, cliqueStarGraph_adj]
        refine ⟨⟨hkj, .inr (.inr ⟨hklt, hjlt⟩)⟩, fun heq ↦ ?_⟩
        exact (Sym2.eq_iff.mp heq).elim (fun h ↦ hki h.1) (fun h ↦ hkj h.1)
      exact isBridge_iff.mp hbr (hik_adj.reachable.trans hkj_adj.reachable)

/-- For `b + 2 < n` or `1 ≤ n ∧ b = n - 1`, `cliqueStarGraph n b` has `b` bridges. -/
theorem bridgeCount_cliqueStarGraph {n b : ℕ} (h : b + 2 < n ∨ (1 ≤ n ∧ b = n - 1)) :
    bridgeCount (cliqueStarGraph n b) = b := by
  rcases h with hb | ⟨hn1, rfl⟩
  · have hconn := connected_cliqueStarGraph (b := b) (show 1 ≤ n by omega)
    have hcard : 3 ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; omega
    rw [← pendantVertexCount_eq_bridgeCount_of_forall_isBridge_isPendantEdge hconn hcard
      (fun _ hbr ↦ (isBridge_cliqueStarGraph_iff_isPendantEdge hb).mp hbr),
      pendantVertexCount_cliqueStarGraph hb]
  · rw [cliqueStarGraph_sub_one hn1,
      bridgeCount_of_isTree (isTree_starGraph (⟨0, hn1⟩ : Fin n)), Nat.card_fin]

/-- For `3 ≤ n`, `subdividedStarGraph n` is a tree and has `n - 1` bridges. -/
theorem bridgeCount_subdividedStarGraph {n : ℕ} (hn : 3 ≤ n) :
    bridgeCount (subdividedStarGraph n) = n - 1 := by
  rw [bridgeCount_of_isTree (isTree_subdividedStarGraph hn), Nat.card_fin]

/-- For `2 ≤ n`, `starDisjointSingleton n` ($S_{n - 1} \sqcup K_1$) has `n - 2` bridges. -/
theorem bridgeCount_starDisjointSingleton {n : ℕ} (hn : 2 ≤ n) :
    bridgeCount (starDisjointSingleton n) = n - 2 := by
  let vn : Fin n := ⟨n - 1, by omega⟩
  let A : Set (Fin n) := ({vn} : Set (Fin n))ᶜ
  have hno : ∀ a ∈ A, ∀ b ∉ A, ¬ (starDisjointSingleton n).Adj a b := by
    intro a _ b hb hadj
    have hbn : b = vn := by simpa [A] using hb
    rw [hbn, starDisjointSingleton_adj] at hadj; dsimp [vn] at hadj; omega
  rw [bridgeCount_of_compl_no_edges hno]
  let rA : A := ⟨⟨0, by omega⟩, fun h ↦ by
    have := congrArg Fin.val (Set.mem_singleton_iff.mp h); dsimp [vn] at this; omega⟩
  have hA_star : (starDisjointSingleton n).induce A = starGraph rA := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hi_lt : i.val < n - 1 := by
      have hne : i ≠ vn := hi; have := i.isLt
      exact Nat.lt_of_not_ge fun hge ↦ hne (Fin.ext (by dsimp [vn]; omega))
    have hj_lt : j.val < n - 1 := by
      have hne : j ≠ vn := hj; have := j.isLt
      exact Nat.lt_of_not_ge fun hge ↦ hne (Fin.ext (by dsimp [vn]; omega))
    rw [induce_adj, starDisjointSingleton_adj, starGraph_adj]
    simp only [ne_eq, Subtype.mk.injEq, Fin.ext_iff, hi_lt, hj_lt, true_and, rA]
  have hcardA : Nat.card A = n - 1 := by
    have h := Set.ncard_add_ncard_compl ({vn} : Set (Fin n))
    rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, Nat.card_fin] at h
    dsimp only [A]; omega
  have hsubAc : Subsingleton (Aᶜ : Set (Fin n)) := by
    rw [show Aᶜ = ({vn} : Set (Fin n)) from compl_compl _]; infer_instance
  rw [hA_star, bridgeCount_of_isTree (isTree_starGraph rA), hcardA,
    @bridgeCount_of_subsingleton _ hsubAc, Nat.add_zero]
  omega

end ExtremalFamilyBridgeCounts

end Papers.arxiv_2303_01964
