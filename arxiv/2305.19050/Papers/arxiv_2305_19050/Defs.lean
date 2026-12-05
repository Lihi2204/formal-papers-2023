module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "Improved
   upper bound on the Frank number of $3$-edge-connected graphs", arXiv:2305.19050 (v1),
   https://arxiv.org/abs/2305.19050, DOI: https://doi.org/10.1016/j.ejc.2023.103913. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.Orientation
public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.NowhereZeroFlow.Reduction
public import TauCeti.Combinatorics.Graph.Delete

/-!
# Orientations, Deletable Arcs, Frank Number, and Flows on Simple Graphs

Foundational definitions, orientation-connectivity characterizations, Frank number API, and
integer/group flow predicates for `arXiv:2305.19050v1` on `SimpleGraph V` and
`TauCeti.DoubledQuiver.Orientation G` under standard Lean axioms (`toGraphOrientation`,
`IsStronglyConnectedOrientation`, `IsKArcConnectedOrientation`, `restrictOrientation`,
`IsDeletable`, `IsFrankFamily`, `HasFrankFamily`, `frankNumber`, `IsKFlow`, `IsNowhereZeroKFlow`,
`IsAllPositiveKFlow`, `IsGroupFlow`, `IsNowhereZeroGroupFlow`, and concrete witnesses).
-/

public section

namespace Papers.arxiv_2305_19050

open Finset Set TauCeti TauCeti.DoubledQuiver
open scoped Graph Sym2

universe u v

section OrientationBridge
variable {V : Type u}

/-- Convert a dart orientation `O` of `G` into an orientation of `Graph.ofSimpleGraph G`. -/
noncomputable def toGraphOrientation (G : SimpleGraph V) (O : Orientation G) :
    (Graph.ofSimpleGraph G).Orientation := G.graphOrientationEquiv.symm O
theorem toGraphOrientation_def (G : SimpleGraph V) :
    toGraphOrientation G = G.graphOrientationEquiv.symm := by rfl

/-- Convert an orientation of `Graph.ofSimpleGraph G` into a dart orientation of `G`. -/
noncomputable def ofGraphOrientation (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) : Orientation G := G.graphOrientationEquiv o
theorem ofGraphOrientation_def (G : SimpleGraph V) :
    ofGraphOrientation G = G.graphOrientationEquiv := by rfl
@[simp, grind =] theorem toGraphOrientation_ofGraphOrientation (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) :
    toGraphOrientation G (ofGraphOrientation G o) = o :=
  G.graphOrientationEquiv.symm_apply_apply o
@[simp, grind =] theorem ofGraphOrientation_toGraphOrientation (G : SimpleGraph V)
    (O : Orientation G) : ofGraphOrientation G (toGraphOrientation G O) = O :=
  G.graphOrientationEquiv.apply_symm_apply O
@[simp, grind =] theorem toDartOrientation_toGraphOrientation (G : SimpleGraph V)
    (O : Orientation G) : (toGraphOrientation G O).toDartOrientation = O := by
  rw [congrFun (toGraphOrientation_def G) O, G.graphOrientationEquiv_symm_apply,
    Graph.Orientation.toDartOrientation_ofDartOrientation]
@[simp, grind =] theorem mem_ofGraphOrientation_iff (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (d : G.Dart) :
    d ∈ ofGraphOrientation G o ↔ (o.tail ⟨d.edge, d.edge_mem⟩).1 = d.fst := by
  rw [congrFun (ofGraphOrientation_def G) o, G.graphOrientationEquiv_apply,
    Graph.Orientation.mem_toDartOrientation_iff]
@[simp] theorem tail_toGraphOrientation_of_mem (G : SimpleGraph V) (O : Orientation G)
    {d : G.Dart} (hd : d ∈ O) : ((toGraphOrientation G O).tail
      ⟨d.edge, (Graph.edgeSet_ofSimpleGraph G).symm.subset d.edge_mem⟩).1 = d.fst := by
  rw [congrFun (toGraphOrientation_def G) O, G.graphOrientationEquiv_symm_apply]
  exact Graph.Orientation.tail_ofDartOrientation O hd
@[simp] theorem head_toGraphOrientation_of_mem (G : SimpleGraph V) (O : Orientation G)
    {d : G.Dart} (hd : d ∈ O) : ((toGraphOrientation G O).head
      ⟨d.edge, (Graph.edgeSet_ofSimpleGraph G).symm.subset d.edge_mem⟩).1 = d.snd := by
  rw [congrFun (toGraphOrientation_def G) O, G.graphOrientationEquiv_symm_apply]
  exact Graph.Orientation.head_ofDartOrientation O hd
@[simp] theorem dart_toGraphOrientation_mem (G : SimpleGraph V) (O : Orientation G)
    (e : (Graph.ofSimpleGraph G).edgeSet) : (toGraphOrientation G O).dart e ∈ O := by
  rw [congrFun (toGraphOrientation_def G) O, G.graphOrientationEquiv_symm_apply]
  exact Graph.Orientation.dart_ofDartOrientation_mem O e

/-- Transport an edge map `G.edgeSet → α` to `E(Graph.ofSimpleGraph G) → α`. -/
def toEdgeFn (G : SimpleGraph V) {α : Type v} (f : G.edgeSet → α) :
    E(Graph.ofSimpleGraph G) → α := fun e ↦ f ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩
theorem toEdgeFn_def (G : SimpleGraph V) {α : Type v} (f : G.edgeSet → α) :
    toEdgeFn G f = fun e ↦ f ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩ := by rfl
@[simp, grind =] theorem toEdgeFn_apply (G : SimpleGraph V) {α : Type v} (f : G.edgeSet → α)
    (e : E(Graph.ofSimpleGraph G)) :
    toEdgeFn G f e = f ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩ := by rfl

/-- Transport an edge map `E(Graph.ofSimpleGraph G) → α` to `G.edgeSet → α`. -/
def ofEdgeFn (G : SimpleGraph V) {α : Type v} (f : E(Graph.ofSimpleGraph G) → α) :
    G.edgeSet → α := fun e ↦ f ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩
theorem ofEdgeFn_def (G : SimpleGraph V) {α : Type v} (f : E(Graph.ofSimpleGraph G) → α) :
    ofEdgeFn G f = fun e ↦ f ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩ := by rfl
@[simp, grind =] theorem ofEdgeFn_apply (G : SimpleGraph V) {α : Type v}
    (f : E(Graph.ofSimpleGraph G) → α) (e : G.edgeSet) :
    ofEdgeFn G f e = f ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩ := by rfl
@[simp, grind =] theorem toEdgeFn_ofEdgeFn (G : SimpleGraph V) {α : Type v}
    (f : E(Graph.ofSimpleGraph G) → α) : toEdgeFn G (ofEdgeFn G f) = f := by ext; rfl
@[simp, grind =] theorem ofEdgeFn_toEdgeFn (G : SimpleGraph V) {α : Type v} (f : G.edgeSet → α) :
    ofEdgeFn G (toEdgeFn G f) = f := by ext; rfl

end OrientationBridge

section StrongAndArcConnectivity
variable {V : Type u}

/-- `O` is strongly connected if `OrientedQuiver G O` is strongly connected. -/
def IsStronglyConnectedOrientation (G : SimpleGraph V) (O : Orientation G) : Prop :=
  Quiver.IsStronglyConnected (OrientedQuiver G O)
theorem isStronglyConnectedOrientation_def (G : SimpleGraph V) :
    IsStronglyConnectedOrientation G =
      fun O ↦ Quiver.IsStronglyConnected (OrientedQuiver G O) := by rfl
@[simp, grind =] theorem isStronglyConnectedOrientation_iff (G : SimpleGraph V)
    (O : Orientation G) :
    IsStronglyConnectedOrientation G O ↔ Quiver.IsStronglyConnected (OrientedQuiver G O) :=
  Iff.rfl

/-- Strong connectivity of `O` agrees with that of `G.graphOrientationEquiv.symm O`. -/
theorem isStronglyConnectedOrientation_iff_graphOrientation (G : SimpleGraph V)
    (O : Orientation G) : IsStronglyConnectedOrientation G O ↔
      @Quiver.IsStronglyConnected (Graph.ofSimpleGraph G).vertexSet
        ⟨(G.graphOrientationEquiv.symm O).Hom⟩ := by
  rw [isStronglyConnectedOrientation_iff]
  have hiff := (G.graphOrientationEquiv.symm O).isStronglyConnected_orientedQuiver_iff
  rwa [← congrFun (toGraphOrientation_def G) O, toDartOrientation_toGraphOrientation G O] at hiff
theorem isStronglyConnectedOrientation_iff_toGraphOrientation (G : SimpleGraph V)
    (O : Orientation G) : IsStronglyConnectedOrientation G O ↔
      @Quiver.IsStronglyConnected (Graph.ofSimpleGraph G).vertexSet
        ⟨(toGraphOrientation G O).Hom⟩ := by
  rw [congrFun (toGraphOrientation_def G) O]
  exact isStronglyConnectedOrientation_iff_graphOrientation G O

/-- `O` is `k`-arc-connected if `OrientedQuiver G O` is `k`-arc-strong. -/
def IsKArcConnectedOrientation (G : SimpleGraph V) (k : ℕ) (O : Orientation G) : Prop :=
  TauCeti.IsArcStrong (fun x y : OrientedQuiver G O ↦ (x ⟶ y)) k
theorem isKArcConnectedOrientation_def (G : SimpleGraph V) (k : ℕ) :
    IsKArcConnectedOrientation G k =
      fun O ↦ TauCeti.IsArcStrong (fun x y : OrientedQuiver G O ↦ (x ⟶ y)) k := by rfl
@[simp, grind =] theorem isKArcConnectedOrientation_iff (G : SimpleGraph V) (k : ℕ)
    (O : Orientation G) : IsKArcConnectedOrientation G k O ↔
      TauCeti.IsArcStrong (fun x y : OrientedQuiver G O ↦ (x ⟶ y)) k := Iff.rfl
theorem isKArcConnectedOrientation_iff_toGraphOrientation (G : SimpleGraph V) (k : ℕ)
    (O : Orientation G) :
    IsKArcConnectedOrientation G k O ↔ TauCeti.IsArcStrong (toGraphOrientation G O).Hom k := by
  rw [isKArcConnectedOrientation_iff]
  have hiff := (toGraphOrientation G O).isArcStrong_orientedQuiver_iff k
  rwa [toDartOrientation_toGraphOrientation G O] at hiff

theorem isKArcConnectedOrientation_zero (G : SimpleGraph V) (O : Orientation G) :
    IsKArcConnectedOrientation G 0 O := TauCeti.IsArcStrong.zero
theorem IsKArcConnectedOrientation.anti {G : SimpleGraph V} {k l : ℕ} {O : Orientation G}
    (hkl : k ≤ l) (h : IsKArcConnectedOrientation G l O) : IsKArcConnectedOrientation G k O :=
  TauCeti.IsArcStrong.anti hkl h
theorem isKArcConnectedOrientation_one_iff (G : SimpleGraph V) (O : Orientation G) :
    IsKArcConnectedOrientation G 1 O ↔ IsStronglyConnectedOrientation G O := by
  rw [isKArcConnectedOrientation_iff, TauCeti.isArcStrong_one, isStronglyConnectedOrientation_iff]

/-- Restrict a dart orientation `O` of `G` to `G.deleteEdges s`. -/
def restrictOrientation (G : SimpleGraph V) (O : Orientation G)
    (s : Set (Sym2 V)) : Orientation (G.deleteEdges s) where
  carrier := {d | (⟨d.toProd, (G.deleteEdges_adj.mp d.adj).1⟩ : G.Dart) ∈ O}
  symm_mem_iff_notMem d := by
    have hsymm : (⟨d.symm.toProd, (G.deleteEdges_adj.mp d.symm.adj).1⟩ : G.Dart) =
        (⟨d.toProd, (G.deleteEdges_adj.mp d.adj).1⟩ : G.Dart).symm := SimpleGraph.Dart.ext _ _ rfl
    change (⟨d.symm.toProd, (G.deleteEdges_adj.mp d.symm.adj).1⟩ : G.Dart) ∈ O ↔
      (⟨d.toProd, (G.deleteEdges_adj.mp d.adj).1⟩ : G.Dart) ∉ O
    rw [hsymm]; exact O.symm_mem_iff_notMem _
theorem restrictOrientation_def (G : SimpleGraph V) (O : Orientation G) (s : Set (Sym2 V)) :
    (restrictOrientation G O s : Set (G.deleteEdges s).Dart) =
      {d | (⟨d.toProd, (G.deleteEdges_adj.mp d.adj).1⟩ : G.Dart) ∈ O} := by rfl
@[simp, grind =] theorem mem_restrictOrientation_iff (G : SimpleGraph V) (O : Orientation G)
    (s : Set (Sym2 V)) (d : (G.deleteEdges s).Dart) :
    d ∈ restrictOrientation G O s ↔ (⟨d.toProd, (G.deleteEdges_adj.mp d.adj).1⟩ : G.Dart) ∈ O :=
  Iff.rfl

theorem mem_ofSimpleGraph_of_deleteEdges (G : SimpleGraph V) (s : Set (Sym2 V))
    (e : (Graph.ofSimpleGraph (G.deleteEdges s)).edgeSet) :
    e.1 ∈ (Graph.ofSimpleGraph G).edgeSet :=
  (Graph.edgeSet_ofSimpleGraph G).symm.subset (SimpleGraph.edgeSet_mono (G.deleteEdges_le s)
    ((Graph.edgeSet_ofSimpleGraph (G.deleteEdges s)).subset e.2))

private theorem tail_head_toGraphOrientation_restrictOrientation (G : SimpleGraph V)
    (O : Orientation G) (s : Set (Sym2 V))
    (e : (Graph.ofSimpleGraph (G.deleteEdges s)).edgeSet) :
    ((toGraphOrientation (G.deleteEdges s) (restrictOrientation G O s)).tail e).1 =
        ((toGraphOrientation G O).tail ⟨e.1, mem_ofSimpleGraph_of_deleteEdges G s e⟩).1 ∧
      ((toGraphOrientation (G.deleteEdges s) (restrictOrientation G O s)).head e).1 =
        ((toGraphOrientation G O).head ⟨e.1, mem_ofSimpleGraph_of_deleteEdges G s e⟩).1 := by
  let d := (toGraphOrientation (G.deleteEdges s) (restrictOrientation G O s)).dart e
  let d' : G.Dart := ⟨d.toProd, (G.deleteEdges_adj.mp d.adj).1⟩
  have hd' := (mem_restrictOrientation_iff G O s d).mp (dart_toGraphOrientation_mem _ _ e)
  have htail := tail_toGraphOrientation_of_mem G O hd'
  have hhead := head_toGraphOrientation_of_mem G O hd'
  have heq : (⟨d'.edge, (Graph.edgeSet_ofSimpleGraph G).symm.subset d'.edge_mem⟩ :
      (Graph.ofSimpleGraph G).edgeSet) = ⟨e.1, mem_ofSimpleGraph_of_deleteEdges G s e⟩ :=
    Subtype.ext ((SimpleGraph.Dart.edge_mk _).trans
      ((SimpleGraph.Dart.sym2Mk_fst_snd d).trans (Graph.Orientation.dart_edge _ e)))
  rw [heq] at htail hhead
  exact ⟨(Graph.Orientation.dart_fst _ e).symm.trans htail.symm,
    (Graph.Orientation.dart_snd _ e).symm.trans hhead.symm⟩

@[simp] theorem tail_toGraphOrientation_restrictOrientation (G : SimpleGraph V)
    (O : Orientation G) (s : Set (Sym2 V))
    (e : (Graph.ofSimpleGraph (G.deleteEdges s)).edgeSet) :
    ((toGraphOrientation (G.deleteEdges s) (restrictOrientation G O s)).tail e).1 =
      ((toGraphOrientation G O).tail ⟨e.1, mem_ofSimpleGraph_of_deleteEdges G s e⟩).1 :=
  (tail_head_toGraphOrientation_restrictOrientation G O s e).1
@[simp] theorem head_toGraphOrientation_restrictOrientation (G : SimpleGraph V)
    (O : Orientation G) (s : Set (Sym2 V))
    (e : (Graph.ofSimpleGraph (G.deleteEdges s)).edgeSet) :
    ((toGraphOrientation (G.deleteEdges s) (restrictOrientation G O s)).head e).1 =
      ((toGraphOrientation G O).head ⟨e.1, mem_ofSimpleGraph_of_deleteEdges G s e⟩).1 :=
  (tail_head_toGraphOrientation_restrictOrientation G O s e).2

/-- Compatibility of `restrictOrientation` with `Graph.Orientation.restrictDeleteEdges`. -/
theorem toGraphOrientation_restrictOrientation (G : SimpleGraph V) (O : Orientation G)
    (s : Set (Sym2 V)) : toGraphOrientation (G.deleteEdges s) (restrictOrientation G O s) =
      Graph.ofSimpleGraph_deleteEdges G s ▸
        ((G.graphOrientationEquiv.symm O).restrictDeleteEdges s) := by
  refine Graph.Orientation.ext fun e ↦ Subtype.ext ?_
  rw [tail_toGraphOrientation_restrictOrientation]
  have hcast : ∀ {G₁ G₂ : Graph V (Sym2 V)} (h : G₁ = G₂) (o₁ : G₁.Orientation)
      (x : G₂.edgeSet), ((h ▸ o₁).tail x).1 = (o₁.tail ⟨x.1, h.symm.le.edgeSet_mono x.2⟩).1 := by
    rintro G₁ _ rfl _ _; rfl
  rw [hcast (Graph.ofSimpleGraph_deleteEdges G s) _ e, Graph.Orientation.restrictDeleteEdges_tail]
  rfl

private theorem isStronglyConnected_cast {G₁ G₂ : Graph V (Sym2 V)} (h : G₁ = G₂)
    (o₁ : G₁.Orientation) :
    @Quiver.IsStronglyConnected G₂.vertexSet ⟨(h ▸ o₁).Hom⟩ ↔
      @Quiver.IsStronglyConnected G₁.vertexSet ⟨o₁.Hom⟩ := by cases h; rfl
private theorem isStronglyConnectedOrientation_restrict_iff (G : SimpleGraph V)
    (O : Orientation G) (s : Set (Sym2 V)) :
    IsStronglyConnectedOrientation (G.deleteEdges s) (restrictOrientation G O s) ↔
      @Quiver.IsStronglyConnected V((Graph.ofSimpleGraph G).deleteEdges s)
        ⟨((toGraphOrientation G O).restrictDeleteEdges s).Hom⟩ := by
  rw [isStronglyConnectedOrientation_iff_toGraphOrientation,
    toGraphOrientation_restrictOrientation, ← congrFun (toGraphOrientation_def G) O]
  exact isStronglyConnected_cast (Graph.ofSimpleGraph_deleteEdges G s) _
private def homEdge {G' : Graph V (Sym2 V)} (o : G'.Orientation)
    (a : Σ x y, o.Hom x y) : Sym2 V := a.2.2.edge.1
private theorem homEdge_injective {G' : Graph V (Sym2 V)} (o : G'.Orientation) :
    Function.Injective (homEdge o) := by
  rintro ⟨_, _, e₁, rfl, rfl⟩ ⟨_, _, e₂, rfl, rfl⟩ (he : e₁.1 = e₂.1)
  cases Subtype.ext he; rfl

private theorem path_restrictDeleteEdges_of_arrowWalk {G' : Graph V (Sym2 V)} (o : G'.Orientation)
    (s : Set (Sym2 V)) {F : Set (Σ x y, o.Hom x y)} (hFs : ∀ a, homEdge o a ∈ s → a ∈ F)
    {x y : V(G')} (q : TauCeti.ArrowWalk o.Hom x y) (hq : ∀ a ∈ q.arrows, a ∉ F) :
    Nonempty (@Quiver.Path V(G'.deleteEdges s) ⟨(o.restrictDeleteEdges s).Hom⟩ x y) := by
  induction q with
  | nil => exact ⟨@Quiver.Path.nil V(G'.deleteEdges s) ⟨(o.restrictDeleteEdges s).Hom⟩ _⟩
  | @cons z w _ e ih =>
    obtain ⟨p'⟩ := ih fun a ha ↦
      hq a (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)
    have he_notF : (⟨z, w, e⟩ : Σ a b, o.Hom a b) ∉ F :=
      hq ⟨z, w, e⟩ (by rw [TauCeti.ArrowWalk.arrows_cons]; simp)
    rcases e with ⟨e, rfl, rfl⟩
    let e' : E(G'.deleteEdges s) := ⟨e.1, e.2, fun hs ↦ he_notF (hFs _ hs)⟩
    exact ⟨@Quiver.Path.cons V(G'.deleteEdges s) ⟨(o.restrictDeleteEdges s).Hom⟩ _ _ _ p'
      ⟨e', Subtype.ext (o.restrictDeleteEdges_tail s e'),
        Subtype.ext (o.restrictDeleteEdges_head s e')⟩⟩

private theorem reachableWithout_of_path_restrictDeleteEdges {G' : Graph V (Sym2 V)}
    (o : G'.Orientation) (s : Set (Sym2 V)) {F : Set (Σ x y, o.Hom x y)}
    (hFs : ∀ a, a ∈ F → homEdge o a ∈ s) {x y : V(G'.deleteEdges s)}
    (q : @Quiver.Path V(G'.deleteEdges s) ⟨(o.restrictDeleteEdges s).Hom⟩ x y) :
    TauCeti.ReachableWithout (Q := o.Hom) F x y := by
  induction q with
  | nil => exact .refl _ _
  | @cons z w _ e ih =>
    rcases e with ⟨e, rfl, rfl⟩
    let arr : o.Hom _ _ := ⟨⟨e.1, e.2.1⟩, Subtype.ext (o.restrictDeleteEdges_tail s e).symm,
      Subtype.ext (o.restrictDeleteEdges_head s e).symm⟩
    exact ih.tail arr fun harr ↦ e.2.2 (hFs ⟨_, _, arr⟩ harr)

private theorem isKArcConnectedOrientation_of_forall_deleteEdges {G : SimpleGraph V} {k : ℕ}
    {O : Orientation G} (h : ∀ F : Finset (Sym2 V), ↑F ⊆ G.edgeSet → F.card < k →
      IsStronglyConnectedOrientation (G.deleteEdges ↑F) (restrictOrientation G O ↑F)) :
    IsKArcConnectedOrientation G k O := by
  classical
  let o := toGraphOrientation G O
  rw [isKArcConnectedOrientation_iff_toGraphOrientation, TauCeti.isArcStrong_def]; intro x y
  rw [TauCeti.isArcReachable_def]; intro A hA
  let F : Finset (Sym2 V) := A.image (homEdge o)
  have hF_sub : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (Graph.edgeSet_ofSimpleGraph G).subset a.2.2.edge.2
  have hsc := (isStronglyConnectedOrientation_restrict_iff G O ↑F).mp
    (h F hF_sub (Finset.card_image_le.trans_lt hA))
  obtain ⟨p⟩ := (@Quiver.isStronglyConnected_iff _ ⟨(o.restrictDeleteEdges ↑F).Hom⟩).mp hsc x y
  exact reachableWithout_of_path_restrictDeleteEdges o ↑F
    (fun _ ha ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha))) p

/-- **Edge-deletion characterization of `k`-arc-connectivity** (`Set` form). -/
theorem isKArcConnectedOrientation_iff_forall_set_deleteEdges (G : SimpleGraph V) (k : ℕ)
    (O : Orientation G) : IsKArcConnectedOrientation G k O ↔
      ∀ s : Set (Sym2 V), s.encard < k →
        IsStronglyConnectedOrientation (G.deleteEdges s) (restrictOrientation G O s) := by
  classical
  refine ⟨fun h s hs ↦ ?_, fun h ↦ isKArcConnectedOrientation_of_forall_deleteEdges
    fun F _ hF ↦ h ↑F (by rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt])⟩
  let o := toGraphOrientation G O
  rw [isKArcConnectedOrientation_iff_toGraphOrientation, TauCeti.isArcStrong_def] at h
  rw [isStronglyConnectedOrientation_restrict_iff,
    @Quiver.isStronglyConnected_iff _ ⟨(o.restrictDeleteEdges s).Hom⟩]; intro x y
  have hs_fin : s.Finite := Set.encard_lt_top_iff.mp (hs.trans (ENat.natCast_lt_top k))
  let A := hs_fin.toFinset.preimage (homEdge o) (homEdge_injective o).injOn
  have hAcard : #A < k := by
    have hle : #A ≤ #hs_fin.toFinset := by
      rw [← Finset.card_image_of_injective A (homEdge_injective o)]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr fun _ ha ↦ Finset.mem_preimage.mp ha)
    exact hle.trans_lt (by rwa [← Nat.cast_lt (α := ℕ∞), ← hs_fin.encard_eq_coe_toFinset_card])
  obtain ⟨p, hp⟩ := TauCeti.reachableWithout_def.mp
    ((TauCeti.isArcReachable_def.mp (h x y)) A hAcard)
  exact path_restrictDeleteEdges_of_arrowWalk o s
    (fun _ has ↦ Finset.mem_coe.mpr (Finset.mem_preimage.mpr (hs_fin.mem_toFinset.mpr has))) p hp

/-- **Edge-deletion characterization of `k`-arc-connectivity** (`Finset` form). -/
theorem isKArcConnectedOrientation_iff_forall_deleteEdges (G : SimpleGraph V) (k : ℕ)
    (O : Orientation G) : IsKArcConnectedOrientation G k O ↔
      ∀ F : Finset (Sym2 V), ↑F ⊆ G.edgeSet → F.card < k →
        IsStronglyConnectedOrientation (G.deleteEdges ↑F) (restrictOrientation G O ↑F) :=
  ⟨fun h F _ hF ↦ (isKArcConnectedOrientation_iff_forall_set_deleteEdges G k O).mp h ↑F
    (by rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]),
    isKArcConnectedOrientation_of_forall_deleteEdges⟩

theorem isEdgeConnected_two_of_isStronglyConnectedOrientation {G : SimpleGraph V}
    {O : Orientation G} (hO : IsStronglyConnectedOrientation G O) : G.IsEdgeConnected 2 :=
  SimpleGraph.isEdgeConnected_two_of_exists_stronglyConnected_orientation ⟨O, hO⟩

/-- **Robbins' theorem**: finite `G` admits a strongly connected orientation iff
`2`-edge-connected. -/
theorem exists_isStronglyConnectedOrientation_iff [Finite V] (G : SimpleGraph V) :
    (∃ O, IsStronglyConnectedOrientation G O) ↔ G.IsEdgeConnected 2 :=
  SimpleGraph.exists_stronglyConnected_orientation_iff

/-- **Nash–Williams's theorem**: finite `G` admits a `k`-arc-connected orientation iff
`(2 * k)`-edge-connected. -/
theorem exists_isKArcConnectedOrientation_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (∃ O, IsKArcConnectedOrientation G k O) ↔ G.IsEdgeConnected (2 * k) :=
  SimpleGraph.exists_isArcStrong_orientation_iff k

end StrongAndArcConnectivity

section FrankNumber
variable {V : Type u}

/-- Restrict an orientation `O` of `G` to `G.deleteEdges {e}`. -/
def deleteEdgeOrientation (G : SimpleGraph V) (O : Orientation G) (e : Sym2 V) :
    Orientation (G.deleteEdges {e}) := restrictOrientation G O {e}
theorem deleteEdgeOrientation_def (G : SimpleGraph V) (O : Orientation G) (e : Sym2 V) :
    deleteEdgeOrientation G O e = restrictOrientation G O {e} := by rfl
@[simp, grind =] theorem mem_deleteEdgeOrientation_iff (G : SimpleGraph V) (O : Orientation G)
    (e : Sym2 V) (d : (G.deleteEdges {e}).Dart) :
    d ∈ deleteEdgeOrientation G O e ↔ (⟨d.toProd, (G.deleteEdges_adj.mp d.adj).1⟩ : G.Dart) ∈ O :=
  Iff.rfl

/-- An edge `e` is deletable in `O` if `O - e` is strongly connected. -/
def IsDeletable (G : SimpleGraph V) (O : Orientation G) (e : Sym2 V) : Prop :=
  IsStronglyConnectedOrientation (G.deleteEdges {e}) (deleteEdgeOrientation G O e)
theorem isDeletable_def (G : SimpleGraph V) (O : Orientation G) : IsDeletable G O =
    fun e ↦ IsStronglyConnectedOrientation (G.deleteEdges {e}) (deleteEdgeOrientation G O e) := by
  rfl
@[simp, grind =] theorem isDeletable_iff (G : SimpleGraph V) (O : Orientation G) (e : Sym2 V) :
    IsDeletable G O e ↔
      IsStronglyConnectedOrientation (G.deleteEdges {e}) (deleteEdgeOrientation G O e) := Iff.rfl

private theorem isStronglyConnectedOrientation_restrictOrientation_empty (G : SimpleGraph V)
    (O : Orientation G) :
    IsStronglyConnectedOrientation (G.deleteEdges ∅) (restrictOrientation G O ∅) ↔
      IsStronglyConnectedOrientation G O := by
  rw [← isKArcConnectedOrientation_one_iff G O,
    isKArcConnectedOrientation_iff_forall_set_deleteEdges G 1 O]
  refine ⟨fun h s hs ↦ ?_, fun h ↦ h ∅ (by simp)⟩
  obtain rfl : s = ∅ := Set.encard_eq_zero.mp (by simpa using hs); exact h

/-- `O` is `2`-arc-connected iff strongly connected and every edge of `G` is deletable in `O`. -/
theorem isKArcConnectedOrientation_two_iff (G : SimpleGraph V) (O : Orientation G) :
    IsKArcConnectedOrientation G 2 O ↔
      IsStronglyConnectedOrientation G O ∧ ∀ e ∈ G.edgeSet, IsDeletable G O e := by
  classical
  rw [isKArcConnectedOrientation_iff_forall_deleteEdges]
  refine ⟨fun h ↦ ⟨?_, fun e he ↦ ?_⟩, fun ⟨hsc, hdel⟩ F hFsub hFcard ↦ ?_⟩
  · have h0 := h ∅ (by simp) (by norm_num); rw [Finset.coe_empty] at h0
    exact (isStronglyConnectedOrientation_restrictOrientation_empty G O).mp h0
  · have h1 := h {e} (by simpa [Finset.coe_singleton] using Set.singleton_subset_iff.mpr he)
      (by simp)
    rw [Finset.coe_singleton] at h1; rwa [isDeletable_iff, deleteEdgeOrientation_def]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : F.card ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty]
      exact (isStronglyConnectedOrientation_restrictOrientation_empty G O).mpr hsc
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1; rw [Finset.coe_singleton]
      exact (isDeletable_iff G O e).mp (hdel e (hFsub (by simp)))

/-- A nonempty `k`-tuple of strongly connected orientations covering all edges by deletability. -/
def IsFrankFamily (G : SimpleGraph V) {k : ℕ} (O : Fin k → Orientation G) : Prop :=
  1 ≤ k ∧ (∀ i, IsStronglyConnectedOrientation G (O i)) ∧
    ∀ e ∈ G.edgeSet, ∃ i, IsDeletable G (O i) e
theorem isFrankFamily_def (G : SimpleGraph V) {k : ℕ} (O : Fin k → Orientation G) :
    IsFrankFamily G O ↔ 1 ≤ k ∧ (∀ i, IsStronglyConnectedOrientation G (O i)) ∧
      ∀ e ∈ G.edgeSet, ∃ i, IsDeletable G (O i) e := Iff.rfl
@[simp, grind =] theorem isFrankFamily_iff (G : SimpleGraph V) {k : ℕ}
    (O : Fin k → Orientation G) :
    IsFrankFamily G O ↔ 1 ≤ k ∧ (∀ i, IsStronglyConnectedOrientation G (O i)) ∧
      ∀ e ∈ G.edgeSet, ∃ i, IsDeletable G (O i) e := Iff.rfl

/-- `G` admits a Frank family of `k` orientations. -/
def HasFrankFamily (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ O : Fin k → Orientation G, IsFrankFamily G O
theorem hasFrankFamily_def (G : SimpleGraph V) (k : ℕ) :
    HasFrankFamily G k = ∃ O : Fin k → Orientation G, IsFrankFamily G O := by rfl
@[simp, grind =] theorem hasFrankFamily_iff (G : SimpleGraph V) (k : ℕ) :
    HasFrankFamily G k ↔ ∃ O : Fin k → Orientation G, IsFrankFamily G O := Iff.rfl
theorem not_hasFrankFamily_zero (G : SimpleGraph V) : ¬ HasFrankFamily G 0 := by
  rintro ⟨_, hk, _, _⟩; omega
theorem HasFrankFamily.one_le {G : SimpleGraph V} {k : ℕ} (h : HasFrankFamily G k) : 1 ≤ k :=
  let ⟨_, hk, _, _⟩ := h; hk
theorem HasFrankFamily.mono {G : SimpleGraph V} {k l : ℕ} (hkl : k ≤ l)
    (h : HasFrankFamily G k) : HasFrankFamily G l := by
  obtain ⟨O, hk, hsc, hdel⟩ := h
  refine ⟨fun j ↦ if hj : j.1 < k then O ⟨j.1, hj⟩ else O ⟨0, hk⟩, hk.trans hkl, fun j ↦ ?_,
    fun e he ↦ ?_⟩
  · dsimp only; split_ifs with hj <;> [exact hsc ⟨j.1, hj⟩; exact hsc ⟨0, hk⟩]
  · obtain ⟨i, hi⟩ := hdel e he; exact ⟨⟨i.1, i.2.trans_le hkl⟩, by simpa [i.2] using hi⟩

/-- Equivalence between `HasFrankFamily G k` and a nonempty `Finset` of `≤ k` orientations. -/
theorem hasFrankFamily_iff_exists_finset {G : SimpleGraph V} {k : ℕ} :
    HasFrankFamily G k ↔ ∃ S : Finset (Orientation G), S.Nonempty ∧ S.card ≤ k ∧
      (∀ O ∈ S, IsStronglyConnectedOrientation G O) ∧
      ∀ e ∈ G.edgeSet, ∃ O ∈ S, IsDeletable G O e := by
  classical
  refine ⟨fun ⟨O, hk, hsc, hdel⟩ ↦ ?_, fun ⟨S, ⟨O₀, hO₀⟩, hScard, hSsc, hSdel⟩ ↦ ?_⟩
  · refine ⟨Finset.univ.image O, ⟨O ⟨0, hk⟩, Finset.mem_image_of_mem O (Finset.mem_univ _)⟩,
      Finset.card_image_le.trans (by simp), fun _ hO' ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hO'; exact hsc i
    · obtain ⟨i, hi⟩ := hdel e he; exact ⟨O i, Finset.mem_image_of_mem O (Finset.mem_univ i), hi⟩
  · let eS : Fin S.card ≃ S := S.equivFin.symm
    refine ⟨fun j ↦ if hj : j.1 < S.card then (eS ⟨j.1, hj⟩).1 else O₀,
      (Finset.card_pos.mpr ⟨O₀, hO₀⟩).trans_le hScard, fun j ↦ ?_, fun e he ↦ ?_⟩
    · dsimp only; split_ifs with hj <;> [exact hSsc _ (eS ⟨j.1, hj⟩).2; exact hSsc O₀ hO₀]
    · obtain ⟨O', hO'S, hO'del⟩ := hSdel e he
      let idx : Fin S.card := S.equivFin ⟨O', hO'S⟩
      have heq : (eS ⟨idx.1, idx.2⟩).1 = O' :=
        congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨O', hO'S⟩)
      exact ⟨⟨idx.1, idx.2.trans_le hScard⟩, by simpa [idx.2, heq] using hO'del⟩

/-- The **Frank number** `F(G) : ℕ∞` of a simple graph `G`. -/
noncomputable def frankNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasFrankFamily G k), (k : ℕ∞)
theorem frankNumber_def (G : SimpleGraph V) :
    frankNumber G = ⨅ (k : ℕ) (_ : HasFrankFamily G k), (k : ℕ∞) := by rfl
theorem HasFrankFamily.frankNumber_le {G : SimpleGraph V} {k : ℕ} (h : HasFrankFamily G k) :
    frankNumber G ≤ k := iInf₂_le k h
theorem one_le_frankNumber (G : SimpleGraph V) : 1 ≤ frankNumber G :=
  le_iInf₂ fun _ hk ↦ by exact_mod_cast hk.one_le
@[simp] theorem frankNumber_ne_zero (G : SimpleGraph V) : frankNumber G ≠ 0 := by
  have h := one_le_frankNumber G; intro h0; rw [h0] at h; norm_num at h

theorem frankNumber_le_natCast_iff {G : SimpleGraph V} {k : ℕ} :
    frankNumber G ≤ k ↔ HasFrankFamily G k := by
  refine ⟨fun h ↦ ?_, HasFrankFamily.frankNumber_le⟩
  have hlt := h.trans_lt (Nat.cast_lt (α := ℕ∞).mpr (Nat.lt_succ_self k))
  rw [frankNumber_def, iInf_lt_iff] at hlt
  obtain ⟨m, hm⟩ := hlt; obtain ⟨hFm, hmlt⟩ := iInf_lt_iff.mp hm
  exact hFm.mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hmlt))
theorem frankNumber_eq_top_iff {G : SimpleGraph V} :
    frankNumber G = ⊤ ↔ ∀ k, ¬ HasFrankFamily G k := by
  rw [frankNumber_def]; simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false]
theorem frankNumber_lt_top_iff {G : SimpleGraph V} :
    frankNumber G < ⊤ ↔ ∃ k, HasFrankFamily G k := by
  rw [lt_top_iff_ne_top, Ne, frankNumber_eq_top_iff]; push Not; rfl
theorem frankNumber_eq_natCast_iff {G : SimpleGraph V} {k : ℕ} :
    frankNumber G = k ↔ HasFrankFamily G k ∧ ∀ l < k, ¬ HasFrankFamily G l := by
  refine ⟨fun h ↦ ⟨frankNumber_le_natCast_iff.mp h.le, fun l hl hFl ↦ ?_⟩, fun ⟨hFk, hmin⟩ ↦ ?_⟩
  · have hle := hFl.frankNumber_le; rw [h, Nat.cast_le] at hle; omega
  · refine le_antisymm hFk.frankNumber_le (le_iInf₂ fun l hFl ↦ ?_)
    rw [Nat.cast_le]; by_contra! hlt; exact hmin l hlt hFl
theorem frankNumber_eq_one_iff_hasFrankFamily_one {G : SimpleGraph V} :
    frankNumber G = 1 ↔ HasFrankFamily G 1 := by
  rw [le_antisymm_iff, and_iff_left (one_le_frankNumber G), ← Nat.cast_one,
    frankNumber_le_natCast_iff]

end FrankNumber

section EdgeConnectivityCharacterizations
variable {V : Type u}

/-- **Cut-of-size-at-most-`2` obstruction**: any graph admitting a Frank family is
`3`-edge-connected (without finiteness assumptions). -/
theorem isEdgeConnected_three_of_hasFrankFamily {G : SimpleGraph V} {k : ℕ}
    (h : HasFrankFamily G k) : G.IsEdgeConnected 3 := by
  obtain ⟨O, hk, hsc, hdel⟩ := h
  have hG2 := isEdgeConnected_two_of_isStronglyConnectedOrientation (hsc ⟨0, hk⟩)
  intro u v s hs
  by_cases hex : ∃ e ∈ s, e ∈ G.edgeSet
  · obtain ⟨e, hes, heG⟩ := hex; obtain ⟨i, hi⟩ := hdel e heG
    have hGe2 := isEdgeConnected_two_of_isStronglyConnectedOrientation hi
    have hs_eq : (s \ {e}).encard + 1 = s.encard := by
      rw [← Set.encard_singleton e]
      exact Set.encard_sdiff_add_encard_of_subset (Set.singleton_subset_iff.mpr hes)
    have hreach := hGe2 u v ((ENat.add_lt_add_iff_right ENat.one_ne_top).mp (hs_eq.trans_lt hs))
    rwa [SimpleGraph.deleteEdges_deleteEdges,
      Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hes)] at hreach
  · push Not at hex
    have hdel_eq : G.deleteEdges s = G := by
      ext x y; simp only [SimpleGraph.deleteEdges_adj, and_iff_left_iff_imp]
      exact fun hadj hxs ↦ hex s(x, y) hxs (G.mem_edgeSet.mpr hadj)
    rw [hdel_eq]; simpa using hG2 u v (s := ∅) (by simp)

theorem not_hasFrankFamily_of_not_isEdgeConnected_three {G : SimpleGraph V}
    (hG : ¬ G.IsEdgeConnected 3) (k : ℕ) : ¬ HasFrankFamily G k :=
  fun hk ↦ hG (isEdgeConnected_three_of_hasFrankFamily hk)
theorem frankNumber_eq_top_of_not_isEdgeConnected_three {G : SimpleGraph V}
    (hG : ¬ G.IsEdgeConnected 3) : frankNumber G = ⊤ :=
  frankNumber_eq_top_iff.mpr (not_hasFrankFamily_of_not_isEdgeConnected_three hG)
theorem isEdgeConnected_three_of_frankNumber_lt_top {G : SimpleGraph V}
    (h : frankNumber G < ⊤) : G.IsEdgeConnected 3 :=
  let ⟨_, hk⟩ := frankNumber_lt_top_iff.mp h; isEdgeConnected_three_of_hasFrankFamily hk

theorem hasFrankFamily_one_iff_exists_two_arcConnected (G : SimpleGraph V) :
    HasFrankFamily G 1 ↔ ∃ O, IsKArcConnectedOrientation G 2 O := by
  refine ⟨fun ⟨O, _, hsc, hdel⟩ ↦ ⟨O 0, (isKArcConnectedOrientation_two_iff G (O 0)).mpr
    ⟨hsc 0, fun e he ↦ ?_⟩⟩, fun ⟨O, hO⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hdel e he; rwa [Fin.eq_zero i] at hi
  · obtain ⟨hsc, hdel⟩ := (isKArcConnectedOrientation_two_iff G O).mp hO
    exact ⟨fun _ ↦ O, le_rfl, fun _ ↦ hsc, fun e he ↦ ⟨0, hdel e he⟩⟩

/-- Characterization of `F(G) = 1`: for finite `G`, `frankNumber G = 1 ↔ G.IsEdgeConnected 4`. -/
theorem frankNumber_eq_one_iff [Finite V] (G : SimpleGraph V) :
    frankNumber G = 1 ↔ G.IsEdgeConnected 4 := by
  rw [frankNumber_eq_one_iff_hasFrankFamily_one, hasFrankFamily_one_iff_exists_two_arcConnected,
    exists_isKArcConnectedOrientation_iff G 2]; norm_num

theorem two_le_frankNumber_iff_not_isEdgeConnected_four [Finite V] (G : SimpleGraph V) :
    2 ≤ frankNumber G ↔ ¬ G.IsEdgeConnected 4 := by
  rw [← frankNumber_eq_one_iff]
  have h1 := one_le_frankNumber G
  cases hF : frankNumber G with
  | top => simp
  | coe n =>
    rw [hF] at h1; change ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) ↔ (n : ℕ∞) ≠ 1
    norm_cast at h1 ⊢; omega
theorem frankNumber_eq_two_iff [Finite V] {G : SimpleGraph V} :
    frankNumber G = 2 ↔ HasFrankFamily G 2 ∧ ¬ G.IsEdgeConnected 4 := by
  rw [← frankNumber_le_natCast_iff (k := 2), ← two_le_frankNumber_iff_not_isEdgeConnected_four,
    ← Nat.cast_two, le_antisymm_iff]
theorem two_le_frankNumber_of_edgeConnectivity_eq_three [Finite V] {G : SimpleGraph V}
    (hG : G.edgeConnectivity = 3) :
    G.IsEdgeConnected 3 ∧ ¬ G.IsEdgeConnected 4 ∧ 2 ≤ frankNumber G := by
  have h3 : G.IsEdgeConnected 3 := G.isEdgeConnected_iff_le_edgeConnectivity.mpr (by rw [hG])
  have hnot4 : ¬ G.IsEdgeConnected 4 := by
    rw [G.isEdgeConnected_iff_le_edgeConnectivity, hG]; norm_num
  exact ⟨h3, hnot4, (two_le_frankNumber_iff_not_isEdgeConnected_four G).mpr hnot4⟩

end EdgeConnectivityCharacterizations

section Flows
variable {V : Type u} [Finite V]

/-- An integer `k`-flow `(O, v)` on a finite simple graph `G`. -/
def IsKFlow (G : SimpleGraph V) (k : ℕ) (O : Orientation G) (v : G.edgeSet → ℤ) : Prop :=
  (toGraphOrientation G O).IsFlow (toEdgeFn G v) ∧ ∀ e : G.edgeSet, |v e| < k
theorem isKFlow_def (G : SimpleGraph V) (k : ℕ) (O : Orientation G) (v : G.edgeSet → ℤ) :
    IsKFlow G k O v ↔ (toGraphOrientation G O).IsFlow (toEdgeFn G v) ∧ ∀ e, |v e| < k := Iff.rfl
@[simp, grind =] theorem isKFlow_iff (G : SimpleGraph V) (k : ℕ) (O : Orientation G)
    (v : G.edgeSet → ℤ) :
    IsKFlow G k O v ↔ (toGraphOrientation G O).IsFlow (toEdgeFn G v) ∧ ∀ e, |v e| < k := Iff.rfl

/-- A nowhere-zero integer `k`-flow `(O, v)` on a finite simple graph `G`. -/
def IsNowhereZeroKFlow (G : SimpleGraph V) (k : ℕ) (O : Orientation G)
    (v : G.edgeSet → ℤ) : Prop := (toGraphOrientation G O).IsIntKFlow k (toEdgeFn G v)
theorem isNowhereZeroKFlow_def (G : SimpleGraph V) (k : ℕ) (O : Orientation G)
    (v : G.edgeSet → ℤ) :
    IsNowhereZeroKFlow G k O v ↔ (toGraphOrientation G O).IsIntKFlow k (toEdgeFn G v) := Iff.rfl
@[simp, grind =] theorem isNowhereZeroKFlow_iff (G : SimpleGraph V) (k : ℕ) (O : Orientation G)
    (v : G.edgeSet → ℤ) :
    IsNowhereZeroKFlow G k O v ↔ (toGraphOrientation G O).IsIntKFlow k (toEdgeFn G v) := Iff.rfl
theorem isNowhereZeroKFlow_iff_isKFlow_and_ne_zero (G : SimpleGraph V) (k : ℕ)
    (O : Orientation G) (v : G.edgeSet → ℤ) :
    IsNowhereZeroKFlow G k O v ↔ IsKFlow G k O v ∧ ∀ e : G.edgeSet, v e ≠ 0 := by
  rw [isNowhereZeroKFlow_iff, Graph.Orientation.isIntKFlow_def,
    Graph.Orientation.isNowhereZeroFlow_def, isKFlow_iff]
  exact ⟨fun ⟨⟨hf, hne⟩, hb⟩ ↦ ⟨⟨hf, fun e ↦ by
      simpa using hb ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩⟩,
    fun e ↦ by simpa using hne ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩⟩,
    fun ⟨⟨hf, hb⟩, hne⟩ ↦ ⟨⟨hf, fun e ↦ by
      simpa using hne ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩⟩,
    fun e ↦ by simpa using hb ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩⟩⟩
theorem IsNowhereZeroKFlow.mono {G : SimpleGraph V} {k l : ℕ} {O : Orientation G}
    {v : G.edgeSet → ℤ} (hkl : k ≤ l) (hv : IsNowhereZeroKFlow G k O v) :
    IsNowhereZeroKFlow G l O v := by
  rw [isNowhereZeroKFlow_iff, Graph.Orientation.isIntKFlow_def] at hv ⊢
  exact ⟨hv.1, fun e ↦ (hv.2 e).trans_le (Nat.cast_le.mpr hkl)⟩

/-- An all-positive nowhere-zero `k`-flow `(O, v)` on a finite simple graph `G`. -/
def IsAllPositiveKFlow (G : SimpleGraph V) (k : ℕ) (O : Orientation G)
    (v : G.edgeSet → ℤ) : Prop := IsNowhereZeroKFlow G k O v ∧ ∀ e : G.edgeSet, 0 < v e
theorem isAllPositiveKFlow_def (G : SimpleGraph V) (k : ℕ) (O : Orientation G)
    (v : G.edgeSet → ℤ) :
    IsAllPositiveKFlow G k O v ↔ IsNowhereZeroKFlow G k O v ∧ ∀ e, 0 < v e := Iff.rfl
@[simp, grind =] theorem isAllPositiveKFlow_iff (G : SimpleGraph V) (k : ℕ) (O : Orientation G)
    (v : G.edgeSet → ℤ) :
    IsAllPositiveKFlow G k O v ↔ IsNowhereZeroKFlow G k O v ∧ ∀ e, 0 < v e := Iff.rfl
theorem isAllPositiveKFlow_iff_isFlow_and_bounds (G : SimpleGraph V) (k : ℕ)
    (O : Orientation G) (v : G.edgeSet → ℤ) : IsAllPositiveKFlow G k O v ↔
      (toGraphOrientation G O).IsFlow (toEdgeFn G v) ∧ ∀ e : G.edgeSet, 1 ≤ v e ∧ v e < k := by
  rw [isAllPositiveKFlow_iff, isNowhereZeroKFlow_iff_isKFlow_and_ne_zero, isKFlow_iff]
  refine ⟨fun ⟨⟨⟨hflow, habs⟩, _⟩, hpos⟩ ↦ ⟨hflow, fun e ↦ ⟨by have := hpos e; omega,
    by have h1 := habs e; rwa [abs_of_pos (hpos e)] at h1⟩⟩, fun ⟨hflow, hb⟩ ↦ ?_⟩
  refine ⟨⟨⟨hflow, fun e ↦ ?_⟩, fun e ↦ by have := (hb e).1; omega⟩,
    fun e ↦ by have := (hb e).1; omega⟩
  rw [abs_of_pos (by have := (hb e).1; omega)]; exact (hb e).2
theorem IsAllPositiveKFlow.bounds {G : SimpleGraph V} {k : ℕ} {O : Orientation G}
    {v : G.edgeSet → ℤ} (hv : IsAllPositiveKFlow G k O v) (e : G.edgeSet) : 1 ≤ v e ∧ v e < k :=
  ((isAllPositiveKFlow_iff_isFlow_and_bounds G k O v).mp hv).2 e

/-- An `H`-flow `(O, f)` on a finite simple graph `G` with values in an abelian group `H`. -/
def IsGroupFlow (G : SimpleGraph V) (H : Type v) [AddCommGroup H] (O : Orientation G)
    (f : G.edgeSet → H) : Prop := (toGraphOrientation G O).IsFlow (toEdgeFn G f)
theorem isGroupFlow_def (G : SimpleGraph V) (H : Type v) [AddCommGroup H] (O : Orientation G)
    (f : G.edgeSet → H) : IsGroupFlow G H O f ↔ (toGraphOrientation G O).IsFlow (toEdgeFn G f) :=
  Iff.rfl
@[simp, grind =] theorem isGroupFlow_iff (G : SimpleGraph V) (H : Type v) [AddCommGroup H]
    (O : Orientation G) (f : G.edgeSet → H) :
    IsGroupFlow G H O f ↔ (toGraphOrientation G O).IsFlow (toEdgeFn G f) := Iff.rfl

/-- A nowhere-zero `H`-flow `(O, f)` on a finite simple graph `G`. -/
def IsNowhereZeroGroupFlow (G : SimpleGraph V) (H : Type v) [AddCommGroup H] (O : Orientation G)
    (f : G.edgeSet → H) : Prop := (toGraphOrientation G O).IsNowhereZeroFlow (toEdgeFn G f)
theorem isNowhereZeroGroupFlow_def (G : SimpleGraph V) (H : Type v) [AddCommGroup H]
    (O : Orientation G) (f : G.edgeSet → H) :
    IsNowhereZeroGroupFlow G H O f ↔ (toGraphOrientation G O).IsNowhereZeroFlow (toEdgeFn G f) :=
  Iff.rfl
@[simp, grind =] theorem isNowhereZeroGroupFlow_iff (G : SimpleGraph V) (H : Type v)
    [AddCommGroup H] (O : Orientation G) (f : G.edgeSet → H) :
    IsNowhereZeroGroupFlow G H O f ↔ (toGraphOrientation G O).IsNowhereZeroFlow (toEdgeFn G f) :=
  Iff.rfl
theorem isNowhereZeroGroupFlow_iff_isGroupFlow_and_ne_zero (G : SimpleGraph V) (H : Type v)
    [AddCommGroup H] (O : Orientation G) (f : G.edgeSet → H) :
    IsNowhereZeroGroupFlow G H O f ↔ IsGroupFlow G H O f ∧ ∀ e : G.edgeSet, f e ≠ 0 := by
  rw [isNowhereZeroGroupFlow_iff, Graph.Orientation.isNowhereZeroFlow_def, isGroupFlow_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h e ↦ by simpa using h ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩,
      fun h e ↦ by simpa using h ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩⟩

theorem exists_isNowhereZeroKFlow_iff (G : SimpleGraph V) (k : ℕ) :
    (∃ (O : Orientation G) (v : G.edgeSet → ℤ), IsNowhereZeroKFlow G k O v) ↔
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (v : E(Graph.ofSimpleGraph G) → ℤ),
        o.IsIntKFlow k v :=
  ⟨fun ⟨O, v, hv⟩ ↦ ⟨toGraphOrientation G O, toEdgeFn G v, hv⟩,
    fun ⟨o, v, hv⟩ ↦ ⟨ofGraphOrientation G o, ofEdgeFn G v, by
      rwa [isNowhereZeroKFlow_iff, toGraphOrientation_ofGraphOrientation, toEdgeFn_ofEdgeFn]⟩⟩
theorem exists_isNowhereZeroGroupFlow_iff (G : SimpleGraph V) (H : Type v) [AddCommGroup H] :
    (∃ (O : Orientation G) (f : G.edgeSet → H), IsNowhereZeroGroupFlow G H O f) ↔
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → H),
        o.IsNowhereZeroFlow f :=
  ⟨fun ⟨O, f, hf⟩ ↦ ⟨toGraphOrientation G O, toEdgeFn G f, hf⟩,
    fun ⟨o, f, hf⟩ ↦ ⟨ofGraphOrientation G o, ofEdgeFn G f, by
      rwa [isNowhereZeroGroupFlow_iff, toGraphOrientation_ofGraphOrientation, toEdgeFn_ofEdgeFn]⟩⟩

end Flows

section Witnesses

/-- Concrete witness (`F(G) = 1`): `K₅` is `4`-edge-connected and has Frank number `1`. -/
theorem frankNumber_completeGraph_five : frankNumber (⊤ : SimpleGraph (Fin 5)) = 1 :=
  (frankNumber_eq_one_iff (⊤ : SimpleGraph (Fin 5))).mpr
    SimpleGraph.exists_isArcStrong_orientation_top_fin_five.1

/-- Concrete witness (`F(G) = ∞`): `C₄` is not `3`-edge-connected and has Frank number `⊤`. -/
theorem frankNumber_cycleGraph_four : frankNumber (SimpleGraph.cycleGraph 4) = ⊤ := by
  refine frankNumber_eq_top_of_not_isEdgeConnected_three fun h3 ↦ ?_
  have hdeg := h3.le_degree (u := (0 : Fin 4))
  have hval : (SimpleGraph.cycleGraph 4).degree 0 = 2 := by decide
  rw [hval] at hdeg; norm_num at hdeg

/-- Concrete witness (`κ'(G) = 3` and `2 ≤ F(G)`): `K₄` has edge-connectivity `3` and
`2 ≤ frankNumber K₄`. -/
theorem two_le_frankNumber_completeGraph_four :
    (⊤ : SimpleGraph (Fin 4)).edgeConnectivity = 3 ∧
      2 ≤ frankNumber (⊤ : SimpleGraph (Fin 4)) := by
  have h3 : (⊤ : SimpleGraph (Fin 4)).IsEdgeConnected 3 :=
    SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mpr (by decide)
  have hle : (⊤ : SimpleGraph (Fin 4)).edgeConnectivity ≤ 3 := by
    have hval : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by decide
    simpa [hval] using (⊤ : SimpleGraph (Fin 4)).edgeConnectivity_le_degree (0 : Fin 4)
  have heq : (⊤ : SimpleGraph (Fin 4)).edgeConnectivity = 3 :=
    le_antisymm hle ((⊤ : SimpleGraph (Fin 4)).isEdgeConnected_iff_le_edgeConnectivity.mp h3)
  exact ⟨heq, (two_le_frankNumber_of_edgeConnectivity_eq_three heq).2.2⟩

end Witnesses

end Papers.arxiv_2305_19050
