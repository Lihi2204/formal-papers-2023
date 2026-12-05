module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11883.Defs

/-!
# Graph API for Automorphism Invariance, Transversals, and Edge Representativeness

Structural API lemmas for Klyachko–Terekhov, *Invariant systems of weighted representatives*
(`arXiv:2306.11883v3`, `DOR-PR-E.TEX`):

1. **Automorphism-invariant vertex and edge sets**: membership characterizations, closure under
   set operations (`∅`, `Set.univ`, `G.edgeSet`, `∪`, `∩`, `\`, `ᶜ`), transport along graph
   isomorphisms, and restriction of graph automorphisms to `G.deleteEdges X`
   (`IsAutInvariantEdges.isoDeleteEdges`).
2. **Vertex, edge, and symmetric edge transversals**: monotonicity, `SimpleGraph.Copy` bridges
   (`copy_toSubgraph_verts`, `copy_toSubgraph_edgeSet`, `exists_copy_toSubgraph_eq`,
   `isVertexTransversal_iff_forall_copy`, `isEdgeTransversal_iff_forall_copy`,
   `isSymEdgeTransversal_iff_forall_copy`), edge-deletion characterization
   (`isEdgeTransversal_iff_free_deleteEdges`), `sdiff`/`union` under `deleteEdges`, and isomorphism
   transport.
3. **Edge representativeness and edge-costliness**: `repE_le_repESym`, upper/lower bounds,
   attainment of `repE` and `repESym` (`exists_isEdgeTransversal_encard_eq_repE`,
   `exists_isSymEdgeTransversal_encard_eq_repESym`), finiteness and `Free` characterizations,
   isomorphism invariance (`repE_congr`, `repESym_congr`), `ENat`-multiplication characterizations
   of `IsEdgeCostly.{u}`, and the sufficient condition `not_isEdgeCostly_of_forall_repESym_le`.
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph

/-! ### 1. Automorphism Invariance -/

section AutInvariance

variable {V W : Type*}

theorem isAutInvariantVertices_iff_forall_mem {G : SimpleGraph V} {X : Set V} :
    IsAutInvariantVertices G X ↔ ∀ φ : G ≃g G, ∀ v ∈ X, φ v ∈ X := by
  rw [isAutInvariantVertices_iff]
  refine ⟨fun h φ v hv ↦ h φ ▸ Set.mem_image_of_mem φ hv, fun h φ ↦ ?_⟩
  refine Set.Subset.antisymm (fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ h φ v hv) fun w hw ↦ ?_
  exact ⟨φ.symm w, h φ.symm w hw, φ.apply_symm_apply w⟩

theorem isAutInvariantVertices_iff_mem_iff {G : SimpleGraph V} {X : Set V} :
    IsAutInvariantVertices G X ↔ ∀ φ : G ≃g G, ∀ v : V, φ v ∈ X ↔ v ∈ X := by
  rw [isAutInvariantVertices_iff_forall_mem]
  refine ⟨fun h φ v ↦ ⟨fun hfv ↦ ?_, h φ v⟩, fun h φ v hv ↦ (h φ v).mpr hv⟩
  simpa using h φ.symm (φ v) hfv

/-- Membership of `v` in an automorphism-invariant vertex set is preserved by any automorphism. -/
theorem IsAutInvariantVertices.apply_mem {G : SimpleGraph V} {X : Set V}
    (hX : IsAutInvariantVertices G X) (φ : G ≃g G) {v : V} (hv : v ∈ X) : φ v ∈ X :=
  (isAutInvariantVertices_iff_forall_mem.mp hX) φ v hv

theorem IsAutInvariantVertices.mem_iff {G : SimpleGraph V} {X : Set V}
    (hX : IsAutInvariantVertices G X) (φ : G ≃g G) (v : V) : φ v ∈ X ↔ v ∈ X :=
  (isAutInvariantVertices_iff_mem_iff.mp hX) φ v

/-- The empty vertex set is automorphism-invariant. -/
theorem isAutInvariantVertices_empty (G : SimpleGraph V) :
    IsAutInvariantVertices G ∅ := by simp

/-- The full vertex set `Set.univ` is automorphism-invariant. -/
theorem isAutInvariantVertices_univ (G : SimpleGraph V) :
    IsAutInvariantVertices G Set.univ := by
  rw [isAutInvariantVertices_iff]
  exact fun φ ↦ Set.image_univ_of_surjective φ.surjective

/-- The union of two automorphism-invariant vertex sets is automorphism-invariant. -/
theorem IsAutInvariantVertices.union {G : SimpleGraph V} {X Y : Set V}
    (hX : IsAutInvariantVertices G X) (hY : IsAutInvariantVertices G Y) :
    IsAutInvariantVertices G (X ∪ Y) := by
  rw [isAutInvariantVertices_iff] at hX hY ⊢
  exact fun φ ↦ by rw [Set.image_union, hX φ, hY φ]

/-- The intersection of two automorphism-invariant vertex sets is automorphism-invariant. -/
theorem IsAutInvariantVertices.inter {G : SimpleGraph V} {X Y : Set V}
    (hX : IsAutInvariantVertices G X) (hY : IsAutInvariantVertices G Y) :
    IsAutInvariantVertices G (X ∩ Y) := by
  rw [isAutInvariantVertices_iff] at hX hY ⊢
  exact fun φ ↦ by rw [Set.image_inter φ.injective, hX φ, hY φ]

/-- The set difference of two automorphism-invariant vertex sets is automorphism-invariant. -/
theorem IsAutInvariantVertices.sdiff {G : SimpleGraph V} {X Y : Set V}
    (hX : IsAutInvariantVertices G X) (hY : IsAutInvariantVertices G Y) :
    IsAutInvariantVertices G (X \ Y) := by
  rw [isAutInvariantVertices_iff] at hX hY ⊢
  exact fun φ ↦ by rw [Set.image_sdiff φ.injective, hX φ, hY φ]

/-- The complement of an automorphism-invariant vertex set is automorphism-invariant. -/
theorem IsAutInvariantVertices.compl {G : SimpleGraph V} {X : Set V}
    (hX : IsAutInvariantVertices G X) : IsAutInvariantVertices G Xᶜ := by
  rw [Set.compl_eq_univ_sdiff]
  exact (isAutInvariantVertices_univ G).sdiff hX

theorem isAutInvariantEdges_iff_forall_mem {G : SimpleGraph V} {X : Set (Sym2 V)} :
    IsAutInvariantEdges G X ↔
      X ⊆ G.edgeSet ∧ ∀ φ : G ≃g G, ∀ e ∈ X, Sym2.map φ e ∈ X := by
  rw [isAutInvariantEdges_iff]
  refine ⟨fun ⟨hsub, hinv⟩ ↦ ⟨hsub, fun φ e he ↦ hinv φ ▸ Set.mem_image_of_mem _ he⟩,
    fun ⟨hsub, hmem⟩ ↦ ⟨hsub, fun φ ↦ Set.Subset.antisymm
      (fun _ ⟨e, he, heq⟩ ↦ heq ▸ hmem φ e he) fun e he ↦ ?_⟩⟩
  refine ⟨Sym2.map φ.symm e, hmem φ.symm e he, ?_⟩
  have hcomp : (⇑φ ∘ ⇑φ.symm : V → V) = id := funext φ.apply_symm_apply
  rw [Sym2.map_map, hcomp, Sym2.map_id]
  rfl

theorem isAutInvariantEdges_iff_mem_iff {G : SimpleGraph V} {X : Set (Sym2 V)} :
    IsAutInvariantEdges G X ↔
      X ⊆ G.edgeSet ∧ ∀ φ : G ≃g G, ∀ e : Sym2 V, Sym2.map φ e ∈ X ↔ e ∈ X := by
  rw [isAutInvariantEdges_iff_forall_mem]
  refine and_congr_right fun _ ↦ ⟨fun h φ e ↦ ⟨fun hfe ↦ ?_, h φ e⟩, fun h φ e he ↦ (h φ e).mpr he⟩
  have hcomp : (⇑φ.symm ∘ ⇑φ : V → V) = id := funext φ.symm_apply_apply
  have hid : Sym2.map (⇑φ.symm ∘ ⇑φ) e = e := by rw [hcomp, Sym2.map_id]; rfl
  simpa [Sym2.map_map, hid] using h φ.symm (Sym2.map φ e) hfe

/-- Membership of `e` in an automorphism-invariant edge set is preserved by any automorphism. -/
theorem IsAutInvariantEdges.map_mem {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (φ : G ≃g G) {e : Sym2 V} (he : e ∈ X) :
    Sym2.map φ e ∈ X :=
  (isAutInvariantEdges_iff_forall_mem.mp hX).2 φ e he

theorem IsAutInvariantEdges.mem_iff {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (φ : G ≃g G) (e : Sym2 V) :
    Sym2.map φ e ∈ X ↔ e ∈ X :=
  (isAutInvariantEdges_iff_mem_iff.mp hX).2 φ e

/-- The empty edge set is automorphism-invariant. -/
theorem isAutInvariantEdges_empty (G : SimpleGraph V) : IsAutInvariantEdges G ∅ := by simp

/-- The full edge set `G.edgeSet` is automorphism-invariant. -/
theorem isAutInvariantEdges_edgeSet (G : SimpleGraph V) : IsAutInvariantEdges G G.edgeSet := by
  rw [isAutInvariantEdges_iff_forall_mem]
  exact ⟨Set.Subset.rfl, fun φ e he ↦ φ.map_mem_edgeSet_iff.mpr he⟩

/-- The union of two automorphism-invariant edge sets is automorphism-invariant. -/
theorem IsAutInvariantEdges.union {G : SimpleGraph V} {X Y : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (hY : IsAutInvariantEdges G Y) :
    IsAutInvariantEdges G (X ∪ Y) := by
  rw [isAutInvariantEdges_iff] at hX hY ⊢
  exact ⟨Set.union_subset hX.1 hY.1, fun φ ↦ by rw [Set.image_union, hX.2 φ, hY.2 φ]⟩

/-- The intersection of two automorphism-invariant edge sets is automorphism-invariant. -/
theorem IsAutInvariantEdges.inter {G : SimpleGraph V} {X Y : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (hY : IsAutInvariantEdges G Y) :
    IsAutInvariantEdges G (X ∩ Y) := by
  rw [isAutInvariantEdges_iff] at hX hY ⊢
  exact ⟨Set.inter_subset_left.trans hX.1, fun φ ↦ by
    rw [Set.image_inter (Sym2.map.injective φ.injective), hX.2 φ, hY.2 φ]⟩

/-- The set difference of two automorphism-invariant edge sets is automorphism-invariant. -/
theorem IsAutInvariantEdges.sdiff {G : SimpleGraph V} {X Y : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (hY : IsAutInvariantEdges G Y) :
    IsAutInvariantEdges G (X \ Y) := by
  rw [isAutInvariantEdges_iff] at hX hY ⊢
  exact ⟨Set.sdiff_subset.trans hX.1, fun φ ↦ by
    rw [Set.image_sdiff (Sym2.map.injective φ.injective), hX.2 φ, hY.2 φ]⟩

/-- Graph isomorphisms push forward automorphism-invariant vertex sets. -/
theorem IsAutInvariantVertices.map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) {X : Set V} (hX : IsAutInvariantVertices G X) :
    IsAutInvariantVertices H (ψ '' X) := by
  rw [isAutInvariantVertices_iff_forall_mem]
  rintro φ _ ⟨v, hv, rfl⟩
  exact ⟨ψ.symm (φ (ψ v)), hX.apply_mem ((ψ.trans φ).trans ψ.symm) hv, by simp⟩

/-- Graph isomorphisms push forward automorphism-invariant edge sets. -/
theorem IsAutInvariantEdges.map_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) {X : Set (Sym2 V)} (hX : IsAutInvariantEdges G X) :
    IsAutInvariantEdges H (Sym2.map ψ '' X) := by
  have hsub := (isAutInvariantEdges_iff.mp hX).1
  rw [isAutInvariantEdges_iff_forall_mem]
  refine ⟨fun _ ⟨_, he, heq⟩ ↦ heq ▸ ψ.map_mem_edgeSet_iff.mpr (hsub he), ?_⟩
  rintro φ _ ⟨e, he, rfl⟩
  refine ⟨_, hX.map_mem ((ψ.trans φ).trans ψ.symm) he, ?_⟩
  rw [Sym2.map_map, Sym2.map_map]
  congr 1; ext x; simp

/-- Every automorphism of `G` restricts to an automorphism of `G.deleteEdges X` whenever `X` is
automorphism-invariant. -/
@[expose]
def IsAutInvariantEdges.isoDeleteEdges {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (φ : G ≃g G) :
    G.deleteEdges X ≃g G.deleteEdges X where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    change (G.deleteEdges X).Adj (φ u) (φ v) ↔ (G.deleteEdges X).Adj u v
    simp only [deleteEdges_adj, φ.map_adj_iff]
    change G.Adj u v ∧ Sym2.map φ s(u, v) ∉ X ↔ G.Adj u v ∧ s(u, v) ∉ X
    rw [hX.mem_iff φ]

@[simp]
theorem IsAutInvariantEdges.isoDeleteEdges_apply {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (φ : G ≃g G) (v : V) :
    IsAutInvariantEdges.isoDeleteEdges hX φ v = φ v := by rfl

@[simp]
theorem IsAutInvariantEdges.isoDeleteEdges_symm_apply {G : SimpleGraph V} {X : Set (Sym2 V)}
    (hX : IsAutInvariantEdges G X) (φ : G ≃g G) (v : V) :
    (IsAutInvariantEdges.isoDeleteEdges hX φ).symm v = φ.symm v := by rfl

end AutInvariance

/-! ### 2. Vertex and Edge Transversals and `Copy` Bridges -/

section Transversals

variable {V W V' W' : Type*} {K : SimpleGraph W} {Γ : SimpleGraph V}

/-- A set of vertices `X : Set V` is a *vertex transversal* of copies of `K` in `Γ` if every
subgraph `S : Γ.Subgraph` isomorphic to `K` contains at least one vertex from `X`. -/
theorem IsVertexTransversal.mono {X Y : Set V} (hX : IsVertexTransversal K Γ X) (hXY : X ⊆ Y) :
    IsVertexTransversal K Γ Y := by
  rw [isVertexTransversal_iff] at hX ⊢
  exact fun S hS ↦ (hX S hS).mono (Set.inter_subset_inter_left S.verts hXY)

/-- Any superset `Y ⊆ Γ.edgeSet` of an edge transversal is an edge transversal. -/
theorem IsEdgeTransversal.mono {X Y : Set (Sym2 V)} (hX : IsEdgeTransversal K Γ X)
    (hXY : X ⊆ Y) (hY : Y ⊆ Γ.edgeSet) : IsEdgeTransversal K Γ Y := by
  rw [isEdgeTransversal_iff] at hX ⊢
  exact ⟨hY, fun S hS ↦ (hX.2 S hS).mono (Set.inter_subset_inter_left S.edgeSet hXY)⟩

/-- The vertex set of `f.toSubgraph` for a copy `f : K.Copy Γ` is `Set.range f`. -/
theorem copy_toSubgraph_verts (f : K.Copy Γ) : f.toSubgraph.verts = Set.range f := by
  simp [Copy.toSubgraph]

/-- The edge set of `f.toSubgraph` for a copy `f : K.Copy Γ` is `Sym2.map f '' K.edgeSet`. -/
theorem copy_toSubgraph_edgeSet (f : K.Copy Γ) :
    f.toSubgraph.edgeSet = Sym2.map f '' K.edgeSet := by
  simp [Copy.toSubgraph]

/-- The coercion of `f.toSubgraph` is isomorphic to `K`. -/
theorem copy_nonempty_coe_iso_toSubgraph (f : K.Copy Γ) :
    Nonempty (f.toSubgraph.coe ≃g K) :=
  ⟨f.isoToSubgraph.symm⟩

/-- Every subgraph `S : Γ.Subgraph` isomorphic to `K` arises as `f.toSubgraph` for some copy
`f : K.Copy Γ`. -/
theorem exists_copy_toSubgraph_eq {S : Γ.Subgraph} (hS : Nonempty (S.coe ≃g K)) :
    ∃ f : K.Copy Γ, f.toSubgraph = S := by
  obtain ⟨e⟩ := hS
  refine ⟨S.coeCopy.comp e.symm.toCopy, ?_⟩
  change Subgraph.map (S.hom.comp e.symm.toHom) ⊤ = S
  rw [Subgraph.map_comp, Subgraph.map_iso_top, Subgraph.map_hom_top]

/-- Every subgraph `S : Γ.Subgraph` isomorphic to `K` has `S.verts = Set.range f` and
`S.edgeSet = Sym2.map f '' K.edgeSet` for some copy `f : K.Copy Γ`. -/
theorem exists_copy_verts_edgeSet_eq {S : Γ.Subgraph} (hS : Nonempty (S.coe ≃g K)) :
    ∃ f : K.Copy Γ, S.verts = Set.range f ∧ S.edgeSet = Sym2.map f '' K.edgeSet := by
  obtain ⟨f, rfl⟩ := exists_copy_toSubgraph_eq hS
  exact ⟨f, copy_toSubgraph_verts f, copy_toSubgraph_edgeSet f⟩

/-- Vertex transversality in terms of `SimpleGraph.Copy`. -/
theorem isVertexTransversal_iff_forall_copy {X : Set V} :
    IsVertexTransversal K Γ X ↔ ∀ f : K.Copy Γ, (X ∩ Set.range f).Nonempty := by
  rw [isVertexTransversal_iff]
  refine ⟨fun h f ↦ ?_, fun h S hS ↦ ?_⟩
  · simpa [copy_toSubgraph_verts] using h f.toSubgraph (copy_nonempty_coe_iso_toSubgraph f)
  · obtain ⟨f, rfl⟩ := exists_copy_toSubgraph_eq hS
    simpa [copy_toSubgraph_verts] using h f

/-- Edge transversality in terms of `SimpleGraph.Copy`. -/
theorem isEdgeTransversal_iff_forall_copy {X : Set (Sym2 V)} :
    IsEdgeTransversal K Γ X ↔
      X ⊆ Γ.edgeSet ∧ ∀ f : K.Copy Γ, (X ∩ Sym2.map f '' K.edgeSet).Nonempty := by
  rw [isEdgeTransversal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h f ↦ ?_, fun h S hS ↦ ?_⟩
  · simpa [copy_toSubgraph_edgeSet] using h f.toSubgraph (copy_nonempty_coe_iso_toSubgraph f)
  · obtain ⟨f, rfl⟩ := exists_copy_toSubgraph_eq hS
    simpa [copy_toSubgraph_edgeSet] using h f

/-- Symmetric edge transversality in terms of `SimpleGraph.Copy`. -/
theorem isSymEdgeTransversal_iff_forall_copy {X : Set (Sym2 V)} :
    IsSymEdgeTransversal K Γ X ↔
      IsAutInvariantEdges Γ X ∧ ∀ f : K.Copy Γ, (X ∩ Sym2.map f '' K.edgeSet).Nonempty := by
  rw [isSymEdgeTransversal_iff, isEdgeTransversal_iff_forall_copy]
  exact ⟨fun ⟨⟨_, h2⟩, hinv⟩ ↦ ⟨hinv, h2⟩, fun ⟨hinv, h2⟩ ↦
    ⟨⟨(isAutInvariantEdges_iff.mp hinv).1, h2⟩, hinv⟩⟩

/-- `X ⊆ Γ.edgeSet` is an edge transversal of copies of `K` in `Γ` if and only if
`Γ.deleteEdges X` contains no copy of `K`. -/
theorem isEdgeTransversal_iff_free_deleteEdges {X : Set (Sym2 V)} :
    IsEdgeTransversal K Γ X ↔ X ⊆ Γ.edgeSet ∧ K.Free (Γ.deleteEdges X) := by
  rw [isEdgeTransversal_iff_forall_copy]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨f⟩ ↦ ?_, fun hfree f ↦ ?_⟩
  · obtain ⟨e, heX, ⟨e₀, he₀, he_eq⟩⟩ := h ((Copy.ofLE _ _ (deleteEdges_le X)).comp f)
    have he_del : e ∈ (Γ.deleteEdges X).edgeSet := by
      have he_eq' : Sym2.map f e₀ = e := by simpa using he_eq
      exact he_eq' ▸ f.toHom.map_mem_edgeSet he₀
    rw [edgeSet_deleteEdges] at he_del
    exact he_del.2 heX
  · by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    refine hfree ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, f.injective⟩⟩
    rw [deleteEdges_adj]
    refine ⟨f.toHom.map_adj hab, fun hmem ↦ ?_⟩
    exact Set.notMem_empty s(f a, f b) (hem ▸ ⟨hmem, s(a, b), K.mem_edgeSet.mpr hab, rfl⟩)

/-- `X` is a symmetric edge transversal of copies of `K` in `Γ` if and only if `K` is free in
`Γ.deleteEdges X` and `X` is automorphism-invariant in `Γ`. -/
theorem isSymEdgeTransversal_iff_free_deleteEdges {X : Set (Sym2 V)} :
    IsSymEdgeTransversal K Γ X ↔ K.Free (Γ.deleteEdges X) ∧ IsAutInvariantEdges Γ X := by
  rw [isSymEdgeTransversal_iff, isEdgeTransversal_iff_free_deleteEdges]
  exact ⟨fun ⟨⟨_, hf⟩, hinv⟩ ↦ ⟨hf, hinv⟩, fun ⟨hf, hinv⟩ ↦
    ⟨⟨(isAutInvariantEdges_iff.mp hinv).1, hf⟩, hinv⟩⟩

/-- If `K ≠ ⊥`, then `Γ.edgeSet` is an edge transversal of copies of `K`. -/
theorem isEdgeTransversal_edgeSet_of_ne_bot (hK : K ≠ ⊥) :
    IsEdgeTransversal K Γ Γ.edgeSet := by
  rw [isEdgeTransversal_iff_free_deleteEdges]
  refine ⟨Set.Subset.rfl, ?_⟩
  rw [deleteEdges_eq_bot.mpr Set.Subset.rfl]
  exact free_bot hK

/-- If `K ≠ ⊥`, then `Γ.edgeSet` is a symmetric edge transversal of copies of `K`. -/
theorem isSymEdgeTransversal_edgeSet_of_ne_bot (hK : K ≠ ⊥) :
    IsSymEdgeTransversal K Γ Γ.edgeSet :=
  isSymEdgeTransversal_iff.mpr
    ⟨isEdgeTransversal_edgeSet_of_ne_bot hK, isAutInvariantEdges_edgeSet Γ⟩

/-- If `Γ` contains no copy of `K`, then `∅` is a symmetric edge transversal. -/
theorem isSymEdgeTransversal_empty_of_free (hfree : K.Free Γ) :
    IsSymEdgeTransversal K Γ ∅ := by
  rw [isSymEdgeTransversal_iff_free_deleteEdges, deleteEdges_empty]
  exact ⟨hfree, isAutInvariantEdges_empty Γ⟩

/-- Deleting `Y` from an edge transversal `X` yields an edge transversal in `Γ.deleteEdges Y`. -/
theorem IsEdgeTransversal.sdiff_deleteEdges {X Y : Set (Sym2 V)}
    (hX : IsEdgeTransversal K Γ X) :
    IsEdgeTransversal K (Γ.deleteEdges Y) (X \ Y) := by
  rw [isEdgeTransversal_iff_free_deleteEdges] at hX ⊢
  refine ⟨by rw [edgeSet_deleteEdges]; exact Set.sdiff_subset_sdiff_left hX.1, ?_⟩
  rw [deleteEdges_deleteEdges, Set.union_sdiff_self]
  exact fun hcopy ↦ hX.2 (hcopy.mono_right (deleteEdges_anti Set.subset_union_right))

/-- Taking the union of `Y` with an edge transversal in `Γ.deleteEdges Y` yields an edge
transversal in `Γ`. -/
theorem IsEdgeTransversal.union_of_deleteEdges {X Y : Set (Sym2 V)} (hY : Y ⊆ Γ.edgeSet)
    (hX : IsEdgeTransversal K (Γ.deleteEdges Y) X) :
    IsEdgeTransversal K Γ (Y ∪ X) := by
  rw [isEdgeTransversal_iff_free_deleteEdges] at hX ⊢
  refine ⟨Set.union_subset hY (hX.1.trans (by rw [edgeSet_deleteEdges]; exact Set.sdiff_subset)),
    ?_⟩
  rw [← deleteEdges_deleteEdges]
  exact hX.2

/-- Transporting edge transversals along graph isomorphisms. -/
theorem IsEdgeTransversal.map_iso {K' : SimpleGraph W'} {Γ' : SimpleGraph V'}
    (eK : K ≃g K') (eΓ : Γ ≃g Γ') {X : Set (Sym2 V)} (hX : IsEdgeTransversal K Γ X) :
    IsEdgeTransversal K' Γ' (Sym2.map eΓ '' X) := by
  rw [isEdgeTransversal_iff_forall_copy] at hX ⊢
  refine ⟨fun _ ⟨_, he, heq⟩ ↦ heq ▸ eΓ.map_mem_edgeSet_iff.mpr (hX.1 he), fun f' ↦ ?_⟩
  let f : K.Copy Γ := (eΓ.symm.toCopy.comp f').comp eK.toCopy
  obtain ⟨e, heX, ⟨e₀, he₀, he_eq⟩⟩ := hX.2 f
  refine ⟨Sym2.map eΓ e, Set.mem_image_of_mem _ heX, Sym2.map eK e₀,
    eK.map_mem_edgeSet_iff.mpr he₀, ?_⟩
  have hcomp : (⇑eΓ ∘ ⇑f : W → V') = ⇑f' ∘ ⇑eK := by ext w; simp [f]
  rw [← he_eq, Sym2.map_map, Sym2.map_map, hcomp]

/-- Transporting symmetric edge transversals along graph isomorphisms. -/
theorem IsSymEdgeTransversal.map_iso {K' : SimpleGraph W'} {Γ' : SimpleGraph V'}
    (eK : K ≃g K') (eΓ : Γ ≃g Γ') {X : Set (Sym2 V)} (hX : IsSymEdgeTransversal K Γ X) :
    IsSymEdgeTransversal K' Γ' (Sym2.map eΓ '' X) := by
  rw [isSymEdgeTransversal_iff] at hX ⊢
  exact ⟨hX.1.map_iso eK eΓ, hX.2.map_iso eΓ⟩

end Transversals

/-! ### 3. Edge Representativeness and Edge-Costliness -/

section Representativeness

universe u
variable {V W V' W' : Type*} {K : SimpleGraph W} {Γ : SimpleGraph V}

/-- Edge representativeness is at most symmetric edge representativeness. -/
theorem repE_le_repESym (K : SimpleGraph W) (Γ : SimpleGraph V) :
    repE K Γ ≤ repESym K Γ := by
  rw [repE_def, repESym_def]
  exact le_iInf₂ fun X hX ↦ iInf₂_le X (isSymEdgeTransversal_iff.mp hX).1

/-- The cardinality of any edge transversal bounds `repE K Γ` from above. -/
theorem IsEdgeTransversal.repE_le {X : Set (Sym2 V)} (hX : IsEdgeTransversal K Γ X) :
    repE K Γ ≤ X.encard := by
  rw [repE_def]
  exact iInf₂_le X hX

/-- The cardinality of any symmetric edge transversal bounds `repESym K Γ` from above. -/
theorem IsSymEdgeTransversal.repESym_le {X : Set (Sym2 V)} (hX : IsSymEdgeTransversal K Γ X) :
    repESym K Γ ≤ X.encard := by
  rw [repESym_def]
  exact iInf₂_le X hX

theorem le_repE_iff {a : ℕ∞} :
    a ≤ repE K Γ ↔ ∀ X : Set (Sym2 V), IsEdgeTransversal K Γ X → a ≤ X.encard := by
  rw [repE_def]
  exact le_iInf₂_iff

theorem le_repESym_iff {a : ℕ∞} :
    a ≤ repESym K Γ ↔ ∀ X : Set (Sym2 V), IsSymEdgeTransversal K Γ X → a ≤ X.encard := by
  rw [repESym_def]
  exact le_iInf₂_iff

/-- Whenever at least one edge transversal exists, `repE K Γ` is attained by some edge
transversal. -/
theorem exists_isEdgeTransversal_encard_eq_repE (h : ∃ X : Set (Sym2 V), IsEdgeTransversal K Γ X) :
    ∃ X : Set (Sym2 V), IsEdgeTransversal K Γ X ∧ X.encard = repE K Γ := by
  have : Nonempty {X : Set (Sym2 V) // IsEdgeTransversal K Γ X} := nonempty_subtype.mpr h
  obtain ⟨⟨X, hX⟩, hEq⟩ :=
    ENat.exists_eq_iInf (fun Y : {X : Set (Sym2 V) // IsEdgeTransversal K Γ X} ↦ Y.1.encard)
  exact ⟨X, hX, by rw [hEq, repE_def, iInf_subtype']⟩

/-- When `repE K Γ ≠ ⊤`, it is attained by some edge transversal. -/
theorem exists_isEdgeTransversal_encard_eq_repE_of_ne_top (h : repE K Γ ≠ ⊤) :
    ∃ X : Set (Sym2 V), IsEdgeTransversal K Γ X ∧ X.encard = repE K Γ := by
  refine exists_isEdgeTransversal_encard_eq_repE ?_
  by_contra hnone
  push Not at hnone
  apply h
  have htop : ∀ X : Set (Sym2 V), (⨅ (_ : IsEdgeTransversal K Γ X), X.encard) = ⊤ := fun X ↦ by
    rw [eq_false (hnone X), iInf_false]
  rw [repE_def]
  simp_rw [htop]
  simp

/-- When `K ≠ ⊥`, `repE K Γ` is attained by some edge transversal. -/
theorem exists_isEdgeTransversal_encard_eq_repE_of_ne_bot (hK : K ≠ ⊥) :
    ∃ X : Set (Sym2 V), IsEdgeTransversal K Γ X ∧ X.encard = repE K Γ :=
  exists_isEdgeTransversal_encard_eq_repE ⟨Γ.edgeSet, isEdgeTransversal_edgeSet_of_ne_bot hK⟩

/-- Whenever at least one symmetric edge transversal exists, `repESym K Γ` is attained by some
symmetric edge transversal. -/
theorem exists_isSymEdgeTransversal_encard_eq_repESym
    (h : ∃ X : Set (Sym2 V), IsSymEdgeTransversal K Γ X) :
    ∃ X : Set (Sym2 V), IsSymEdgeTransversal K Γ X ∧ X.encard = repESym K Γ := by
  have : Nonempty {X : Set (Sym2 V) // IsSymEdgeTransversal K Γ X} := nonempty_subtype.mpr h
  obtain ⟨⟨X, hX⟩, hEq⟩ :=
    ENat.exists_eq_iInf (fun Y : {X : Set (Sym2 V) // IsSymEdgeTransversal K Γ X} ↦ Y.1.encard)
  exact ⟨X, hX, by rw [hEq, repESym_def, iInf_subtype']⟩

/-- When `repESym K Γ ≠ ⊤`, it is attained by some symmetric edge transversal. -/
theorem exists_isSymEdgeTransversal_encard_eq_repESym_of_ne_top (h : repESym K Γ ≠ ⊤) :
    ∃ X : Set (Sym2 V), IsSymEdgeTransversal K Γ X ∧ X.encard = repESym K Γ := by
  refine exists_isSymEdgeTransversal_encard_eq_repESym ?_
  by_contra hnone
  push Not at hnone
  apply h
  have htop : ∀ X : Set (Sym2 V), (⨅ (_ : IsSymEdgeTransversal K Γ X), X.encard) = ⊤ := fun X ↦ by
    rw [eq_false (hnone X), iInf_false]
  rw [repESym_def]
  simp_rw [htop]
  simp

/-- When `K ≠ ⊥`, `repESym K Γ` is attained by some symmetric edge transversal. -/
theorem exists_isSymEdgeTransversal_encard_eq_repESym_of_ne_bot (hK : K ≠ ⊥) :
    ∃ X : Set (Sym2 V), IsSymEdgeTransversal K Γ X ∧ X.encard = repESym K Γ :=
  exists_isSymEdgeTransversal_encard_eq_repESym
    ⟨Γ.edgeSet, isSymEdgeTransversal_edgeSet_of_ne_bot hK⟩

theorem repE_ne_top_iff_exists_finite :
    repE K Γ ≠ ⊤ ↔ ∃ X : Set (Sym2 V), IsEdgeTransversal K Γ X ∧ X.Finite := by
  refine ⟨fun h ↦ ?_, fun ⟨X, hX, hfin⟩ ↦ ne_top_of_le_ne_top hfin.encard_lt_top.ne hX.repE_le⟩
  obtain ⟨X, hX, hEq⟩ := exists_isEdgeTransversal_encard_eq_repE_of_ne_top h
  exact ⟨X, hX, Set.encard_ne_top_iff.mp (hEq ▸ h)⟩

theorem repESym_ne_top_iff_exists_finite :
    repESym K Γ ≠ ⊤ ↔ ∃ X : Set (Sym2 V), IsSymEdgeTransversal K Γ X ∧ X.Finite := by
  refine ⟨fun h ↦ ?_, fun ⟨X, hX, hfin⟩ ↦ ne_top_of_le_ne_top hfin.encard_lt_top.ne hX.repESym_le⟩
  obtain ⟨X, hX, hEq⟩ := exists_isSymEdgeTransversal_encard_eq_repESym_of_ne_top h
  exact ⟨X, hX, Set.encard_ne_top_iff.mp (hEq ▸ h)⟩

/-- If `Γ` contains no copy of `K`, then `repE K Γ = 0`. -/
theorem repE_eq_zero_of_free (hfree : K.Free Γ) : repE K Γ = 0 :=
  le_antisymm
    (by
      simpa using
        (isSymEdgeTransversal_iff.mp (isSymEdgeTransversal_empty_of_free hfree)).1.repE_le)
    bot_le

/-- If `Γ` contains no copy of `K`, then `repESym K Γ = 0`. -/
theorem repESym_eq_zero_of_free (hfree : K.Free Γ) : repESym K Γ = 0 :=
  le_antisymm (by simpa using (isSymEdgeTransversal_empty_of_free hfree).repESym_le) bot_le

/-- Graph isomorphisms preserve `repE`. -/
theorem repE_congr {K' : SimpleGraph W'} {Γ' : SimpleGraph V'} (eK : K ≃g K') (eΓ : Γ ≃g Γ') :
    repE K Γ = repE K' Γ' := by
  refine le_antisymm (le_repE_iff.mpr fun X' hX' ↦ ?_) (le_repE_iff.mpr fun X hX ↦ ?_)
  · have hcard : (Sym2.map eΓ.symm '' X').encard = X'.encard :=
      Set.InjOn.encard_image (Sym2.map.injective eΓ.symm.injective).injOn
    exact hcard ▸ (hX'.map_iso eK.symm eΓ.symm).repE_le
  · have hcard : (Sym2.map eΓ '' X).encard = X.encard :=
      Set.InjOn.encard_image (Sym2.map.injective eΓ.injective).injOn
    exact hcard ▸ (hX.map_iso eK eΓ).repE_le

/-- Graph isomorphisms preserve `repESym`. -/
theorem repESym_congr {K' : SimpleGraph W'} {Γ' : SimpleGraph V'} (eK : K ≃g K') (eΓ : Γ ≃g Γ') :
    repESym K Γ = repESym K' Γ' := by
  refine le_antisymm (le_repESym_iff.mpr fun X' hX' ↦ ?_) (le_repESym_iff.mpr fun X hX ↦ ?_)
  · have hcard : (Sym2.map eΓ.symm '' X').encard = X'.encard :=
      Set.InjOn.encard_image (Sym2.map.injective eΓ.symm.injective).injOn
    exact hcard ▸ (hX'.map_iso eK.symm eΓ.symm).repESym_le
  · have hcard : (Sym2.map eΓ '' X).encard = X.encard :=
      Set.InjOn.encard_image (Sym2.map.injective eΓ.injective).injOn
    exact hcard ▸ (hX.map_iso eK eΓ).repESym_le

/-- Characterization of `IsEdgeCostly.{u}` using `ENat` multiplication and `K.edgeSet.encard` for
graphs with finite edge set. -/
theorem isEdgeCostly_iff_encard (hK : K.edgeSet.Finite) :
    IsEdgeCostly.{u} K ↔
      ∀ m : ℕ, ∃ (V : Type u) (Γ : SimpleGraph V),
        repE K Γ ≠ ⊤ ∧ repESym K Γ = repE K Γ * K.edgeSet.encard ∧ (m : ℕ∞) ≤ repESym K Γ := by
  rw [isEdgeCostly_iff]
  refine ⟨fun hcost m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨V, Γ, n, hrep, hsym, hm⟩ := hcost m
    refine ⟨V, Γ, hrep ▸ ENat.natCast_ne_top n, ?_, ?_⟩
    · rw [hsym, hrep, ← hK.cast_ncard_eq, Nat.cast_mul]
    · rw [hsym, Nat.cast_le]; omega
  · obtain ⟨V, Γ, hne, hmul, hle⟩ := h m.toNat
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hle' : (m.toNat : ℕ∞) ≤ ((n * K.edgeSet.ncard : ℕ) : ℕ∞) := by
      simpa [hmul, ← hn, ← hK.cast_ncard_eq, Nat.cast_mul] using hle
    rw [Nat.cast_le] at hle'
    exact ⟨V, Γ, n, hn.symm, by rw [hmul, ← hn, ← hK.cast_ncard_eq, Nat.cast_mul], by omega⟩

/-- Integer-threshold `ENat`-multiplication characterization of `IsEdgeCostly.{u}` for graphs
with finite edge set. -/
theorem isEdgeCostly_iff_encard_int (hK : K.edgeSet.Finite) :
    IsEdgeCostly.{u} K ↔
      ∀ m : ℤ, ∃ (V : Type u) (Γ : SimpleGraph V),
        repE K Γ ≠ ⊤ ∧ repESym K Γ = repE K Γ * K.edgeSet.encard ∧
          ∃ k : ℕ, repESym K Γ = (k : ℕ∞) ∧ m ≤ (k : ℤ) := by
  rw [isEdgeCostly_iff_encard hK]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨V, Γ, hne, hmul, hle⟩ := h m.toNat
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hle' : (m.toNat : ℕ∞) ≤ ((n * K.edgeSet.ncard : ℕ) : ℕ∞) := by
      simpa [hmul, ← hn, ← hK.cast_ncard_eq, Nat.cast_mul] using hle
    rw [Nat.cast_le] at hle'
    exact ⟨V, Γ, hne, hmul, n * K.edgeSet.ncard,
      by rw [hmul, ← hn, ← hK.cast_ncard_eq, Nat.cast_mul], by omega⟩
  · obtain ⟨V, Γ, hne, hmul, k, hk, hm⟩ := h m
    exact ⟨V, Γ, hne, hmul, by rw [hk, Nat.cast_le]; omega⟩

/-- Any graph `K` satisfying `repESym K Γ ≤ (|E(K)| - 1) * repE K Γ` across all graphs `Γ` on
`Type u` is not edge-costly in universe `u`. -/
theorem not_isEdgeCostly_of_forall_repESym_le
    (hbound : ∀ (V : Type u) (Γ : SimpleGraph V),
      repESym K Γ ≤ ((K.edgeSet.ncard - 1 : ℕ) : ℕ∞) * repE K Γ) :
    ¬ IsEdgeCostly.{u} K := by
  intro hcost
  rw [isEdgeCostly_iff] at hcost
  obtain ⟨V, Γ, n, hrep, hsym, hm⟩ := hcost 1
  have h1 : 1 ≤ n * K.edgeSet.ncard := by omega
  have hle := hbound V Γ
  rw [hsym, hrep, ← Nat.cast_mul, Nat.cast_le] at hle
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at h1
  have hkpos : 0 < K.edgeSet.ncard := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at h1
  have hlt : (K.edgeSet.ncard - 1) * n < K.edgeSet.ncard * n :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hkpos Nat.zero_lt_one) hnpos
  rw [mul_comm K.edgeSet.ncard n] at hlt
  exact absurd hle (Nat.not_le_of_gt hlt)

end Representativeness

end Papers.arxiv_2306_11883
