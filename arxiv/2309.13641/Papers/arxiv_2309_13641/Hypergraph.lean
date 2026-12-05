module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Trinity Vittadello, "Transformations
   on hypergraph families", arXiv:2309.13641 (v1), https://arxiv.org/abs/2309.13641v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph

/-!
# Finite Labelled Hypergraphs, Connectivity, Components, and Direct Difference

This module formalizes the foundational hypergraph carriers, strong and induced subhypergraphs,
walks, paths, connectivity, connected components, hypergraph union, direct sum, and direct
difference from Section 2 of Sean Trinity Vittadello, *Transformations on hypergraph families*
(`arXiv:2309.13641v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_13641.minEdgeCard`, `Papers.arxiv_2309_13641.TaggedEdge`,
  `Papers.arxiv_2309_13641.FinHypergraph`: finite vertex- and hyperedge-labelled hypergraphs
  allowing (`loops = true`) or disallowing (`loops = false`) singleton loops, excluding empty
  hyperedges.
- `Papers.arxiv_2309_13641.FinHypergraph.null`,
  `Papers.arxiv_2309_13641.FinHypergraph.toSimpleHypergraph`,
  `Papers.arxiv_2309_13641.FinHypergraph.toMultiHypergraph`,
  `Papers.arxiv_2309_13641.FinHypergraph.unitEquivSimpleHypergraph`,
  `Papers.arxiv_2309_13641.FinHypergraph.familyVerts`,
  `Papers.arxiv_2309_13641.FinHypergraph.familyEdges`,
  `Papers.arxiv_2309_13641.FinHypergraph.nonnullSub`: null hypergraph, canonical bridges, and
  family vertex/edge unions.
- `Papers.arxiv_2309_13641.FinHypergraph.IsStrongSub`,
  `Papers.arxiv_2309_13641.FinHypergraph.IsProperSub`,
  `Papers.arxiv_2309_13641.FinHypergraph.IsInducedSub`,
  `Papers.arxiv_2309_13641.FinHypergraph.induce`,
  `Papers.arxiv_2309_13641.FinHypergraph.IsMaximalIn`: strong/proper/induced subhypergraphs
  (with `PartialOrder`) and maximality.
- `Papers.arxiv_2309_13641.FinHypergraph.Walk`,
  `Papers.arxiv_2309_13641.FinHypergraph.Walk.IsPath`,
  `Papers.arxiv_2309_13641.FinHypergraph.VertConnected`,
  `Papers.arxiv_2309_13641.FinHypergraph.IsConnected`,
  `Papers.arxiv_2309_13641.FinHypergraph.IsComponent`,
  `Papers.arxiv_2309_13641.FinHypergraph.components`,
  `Papers.arxiv_2309_13641.FinHypergraph.compFamily`: walks, paths, connectivity (bridged to
  `Hypergraph.VertReachable` and `Hypergraph.IsConnected`), and connected components.
- `Papers.arxiv_2309_13641.FinHypergraph.VertDisjoint`,
  `Papers.arxiv_2309_13641.FinHypergraph.CompDisjoint`,
  `Papers.arxiv_2309_13641.FinHypergraph.union`,
  `Papers.arxiv_2309_13641.FinHypergraph.directSum`,
  `Papers.arxiv_2309_13641.FinHypergraph.oplus`,
  `Papers.arxiv_2309_13641.FinHypergraph.indexedDirectSum`,
  `Papers.arxiv_2309_13641.FinHypergraph.directDiff`: disjointness, union, direct sum, direct
  difference, and Proposition `prop:DirectDiff` (`directDiff_add_cancel`, `add_directDiff_cancel`,
  `directDiff_comm`, `directSum_directDiff_comm`).

## Source correspondence

- `main.tex` (`arXiv:2309.13641v1`):
  - `\label{sec:Preliminaries}` (Preliminaries): `TaggedEdge`, `FinHypergraph`, `null`,
    `IsStrongSub`, `IsInducedSub`, `IsMaximalIn`, `Walk`, `Walk.IsPath`, `VertConnected`,
    `IsConnected`, `IsComponent`, `components`, `VertDisjoint`, `CompDisjoint`, `union`,
    `directSum`, `directDiff`.
  - `\label{prop:DirectDiff}`: `directDiff_add_cancel`, `add_directDiff_cancel`,
    `directDiff_comm`, `directSum_directDiff_comm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2309_13641

section Carriers

/-- Minimum hyperedge cardinality permitted by `loops`: `1` when singleton loops are allowed
(`loops = true`), and `2` when singleton loops are disallowed (`loops = false`). -/
def minEdgeCard (loops : Bool) : ℕ := if loops then 1 else 2

lemma minEdgeCard_def (loops : Bool) : minEdgeCard loops = if loops then 1 else 2 := rfl
@[simp, grind =] lemma minEdgeCard_true : minEdgeCard true = 1 := rfl
@[simp, grind =] lemma minEdgeCard_false : minEdgeCard false = 2 := rfl
theorem one_le_minEdgeCard (loops : Bool) : 1 ≤ minEdgeCard loops := by cases loops <;> decide

/-- A labelled finite hyperedge over vertex type `V` and edge-label type `M`, carrying a finite
vertex set `verts`, an identifying label `label`, and `minEdgeCard loops ≤ verts.card`. -/
@[ext]
structure TaggedEdge (V M : Type*) (loops : Bool) where
  /-- The finite set of incident vertices of the hyperedge. -/
  verts : Finset V
  /-- The identifying label distinguishing parallel hyperedges on the same vertex set. -/
  label : M
  /-- Minimum-cardinality bound (`1` or `2`). -/
  card_ge : minEdgeCard loops ≤ verts.card

namespace TaggedEdge
variable {V M : Type*} {loops : Bool}
/-- Structural decidable equality on `TaggedEdge V M loops` from
`[DecidableEq V] [DecidableEq M]`. -/
instance instDecidableEq [DecidableEq V] [DecidableEq M] :
    DecidableEq (TaggedEdge V M loops) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.verts = e₂.verts ∧ e₁.label = e₂.label)
    ⟨fun ⟨hv, hl⟩ ↦ TaggedEdge.ext hv hl, fun h ↦ ⟨congrArg verts h, congrArg label h⟩⟩
/-- Every `TaggedEdge` has at least `1` incident vertex. -/
theorem one_le_card (e : TaggedEdge V M loops) : 1 ≤ e.verts.card :=
  (one_le_minEdgeCard loops).trans e.card_ge
/-- Every `TaggedEdge` has a nonempty vertex set. -/
theorem verts_nonempty (e : TaggedEdge V M loops) : e.verts.Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one e.one_le_card)
end TaggedEdge

/-- A finite vertex- and hyperedge-labelled hypergraph over `V` and `M` with loop policy `loops`. -/
@[ext]
structure FinHypergraph (V M : Type*) (loops : Bool) where
  /-- The finite vertex set `V(X)`. -/
  verts : Finset V
  /-- The finite hyperedge set `E(X)`. -/
  edges : Finset (TaggedEdge V M loops)
  /-- Every hyperedge in `edges` has all of its vertices in `verts`. -/
  edge_subset : ∀ e ∈ edges, e.verts ⊆ verts

namespace FinHypergraph

section NullAndBridges

variable {V M : Type*} {loops : Bool}

/-- Structural decidable equality on `FinHypergraph V M loops` from
`[DecidableEq V] [DecidableEq M]`. -/
instance instDecidableEq [DecidableEq V] [DecidableEq M] :
    DecidableEq (FinHypergraph V M loops) :=
  fun X Y ↦ decidable_of_iff (X.verts = Y.verts ∧ X.edges = Y.edges)
    ⟨fun ⟨hv, he⟩ ↦ FinHypergraph.ext hv he, fun h ↦ ⟨congrArg verts h, congrArg edges h⟩⟩

/-- The *null hypergraph* `𝒩`, having empty vertex set and empty hyperedge set. -/
def null : FinHypergraph V M loops where
  verts := ∅
  edges := ∅
  edge_subset _ h := False.elim (Finset.notMem_empty _ h)

lemma null_def :
    (null : FinHypergraph V M loops) = ⟨∅, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩ :=
  rfl
@[simp, grind =] lemma null_verts : (null : FinHypergraph V M loops).verts = ∅ := rfl
@[simp, grind =] lemma null_edges : (null : FinHypergraph V M loops).edges = ∅ := rfl

theorem edges_eq_empty_of_verts_eq_empty {X : FinHypergraph V M loops} (h : X.verts = ∅) :
    X.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
  let ⟨_, hv⟩ := e.verts_nonempty; Finset.notMem_empty _ (h ▸ X.edge_subset e he hv)

/-- A `FinHypergraph` equals `null` if and only if its vertex set is empty. -/
theorem null_iff {X : FinHypergraph V M loops} : X = null ↔ X.verts = ∅ :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ FinHypergraph.ext h (edges_eq_empty_of_verts_eq_empty h)⟩

theorem ne_null_iff_verts_nonempty {X : FinHypergraph V M loops} : X ≠ null ↔ X.verts.Nonempty := by
  rw [ne_eq, null_iff, Finset.nonempty_iff_ne_empty]

/-- Canonical projection from `FinHypergraph V M loops` to Mathlib's `Hypergraph V`. -/
def toSimpleHypergraph (X : FinHypergraph V M loops) : Hypergraph V where
  vertexSet := (X.verts : Set V)
  edgeSet := (fun e : TaggedEdge V M loops ↦ (e.verts : Set V)) '' (X.edges : Set _)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩; exact Finset.coe_subset.mpr (X.edge_subset e he)

@[simp, grind =] lemma toSimpleHypergraph_vertexSet (X : FinHypergraph V M loops) :
    V(X.toSimpleHypergraph) = (X.verts : Set V) := rfl
lemma toSimpleHypergraph_edgeSet (X : FinHypergraph V M loops) :
    E(X.toSimpleHypergraph) =
      (fun e : TaggedEdge V M loops ↦ (e.verts : Set V)) '' (X.edges : Set _) := rfl
@[simp, grind =] lemma mem_toSimpleHypergraph_edgeSet_iff {X : FinHypergraph V M loops}
    {s : Set V} : s ∈ E(X.toSimpleHypergraph) ↔ ∃ e ∈ X.edges, (e.verts : Set V) = s := Iff.rfl

theorem toSimpleHypergraph_finite_vertexSet (X : FinHypergraph V M loops) :
    V(X.toSimpleHypergraph).Finite := X.verts.finite_toSet
theorem toSimpleHypergraph_finite_edgeSet (X : FinHypergraph V M loops) :
    E(X.toSimpleHypergraph).Finite := X.edges.finite_toSet.image _
theorem toSimpleHypergraph_minEdgeCard (X : FinHypergraph V M loops) :
    ∀ s ∈ E(X.toSimpleHypergraph), minEdgeCard loops ≤ s.ncard := by
  rintro _ ⟨e, -, rfl⟩; rw [Set.ncard_coe_finset]; exact e.card_ge
theorem toSimpleHypergraph_hasNonemptyEdges (X : FinHypergraph V M loops) :
    X.toSimpleHypergraph.HasNonemptyEdges := by
  rintro _ ⟨e, -, rfl⟩; exact Finset.coe_nonempty.mpr e.verts_nonempty

@[simp] theorem toSimpleHypergraph_null :
    (null : FinHypergraph V M loops).toSimpleHypergraph = ⊥ := by
  apply Hypergraph.ext <;> simp [toSimpleHypergraph]

/-- Canonical embedding of `FinHypergraph V M loops` as an edge-indexed `MultiHypergraph`. -/
noncomputable def toMultiHypergraph (X : FinHypergraph V M loops) :
    MultiHypergraph V (TaggedEdge V M loops) where
  verts := X.verts
  edges := X.edges
  inc e := @ite _ (e ∈ X.edges) (Classical.dec _) e.verts ∅
  inc_subset_verts e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ X.edges)) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact X.edge_subset e he
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ X.edges)) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ absurd h he]

@[simp, grind =] lemma toMultiHypergraph_verts (X : FinHypergraph V M loops) :
    X.toMultiHypergraph.verts = X.verts := rfl
@[simp, grind =] lemma toMultiHypergraph_edges (X : FinHypergraph V M loops) :
    X.toMultiHypergraph.edges = X.edges := rfl

lemma toMultiHypergraph_inc_of_mem {X : FinHypergraph V M loops} {e : TaggedEdge V M loops}
    (he : e ∈ X.edges) : X.toMultiHypergraph.inc e = e.verts := by
  classical
  change @ite _ (e ∈ X.edges) (Classical.dec _) e.verts ∅ = e.verts
  rw [Subsingleton.elim (Classical.dec (e ∈ X.edges)) inferInstance]
  exact ite_eq_left_iff.mpr fun h ↦ absurd he h

lemma toMultiHypergraph_inc_of_notMem {X : FinHypergraph V M loops} {e : TaggedEdge V M loops}
    (he : e ∉ X.edges) : X.toMultiHypergraph.inc e = ∅ :=
  X.toMultiHypergraph.inc_eq_empty_of_notMem he

@[simp] theorem toMultiHypergraph_null :
    (null : FinHypergraph V M loops).toMultiHypergraph = MultiHypergraph.empty := by
  refine MultiHypergraph.ext rfl rfl (funext fun e ↦ ?_)
  rw [toMultiHypergraph_inc_of_notMem (Finset.notMem_empty e), MultiHypergraph.empty_inc]

/-- Auxiliary inverse map for `unitEquivSimpleHypergraph`. -/
noncomputable def unitSimpleToFin (V : Type*) (loops : Bool)
    (H : { H : Hypergraph V //
      V(H).Finite ∧ E(H).Finite ∧ ∀ e ∈ E(H), minEdgeCard loops ≤ e.ncard }) :
    FinHypergraph V Unit loops where
  verts := H.2.1.toFinset
  edges := @Finset.image _ (TaggedEdge V Unit loops) (Classical.decEq _)
    (fun e : { s : Set V // s ∈ H.2.2.1.toFinset } ↦
      have hs : e.1 ∈ E(H.1) := H.2.2.1.mem_toFinset.mp e.2
      { verts := (H.1.finite_of_mem_edgeSet H.2.1 hs).toFinset
        label := ()
        card_ge := by
          rw [← Set.ncard_eq_toFinset_card _ (H.1.finite_of_mem_edgeSet H.2.1 hs)]
          exact H.2.2.2 e.1 hs })
    H.2.2.1.toFinset.attach
  edge_subset e he v hv := by
    classical
    rw [Subsingleton.elim (Classical.decEq (TaggedEdge V Unit loops)) inferInstance] at he
    rcases Finset.mem_image.mp he with ⟨⟨s, hs⟩, -, rfl⟩
    rw [Set.Finite.mem_toFinset] at hv ⊢
    exact H.1.subset_vertexSet_of_mem_edgeSet (H.2.2.1.mem_toFinset.mp hs) hv

/-- When `M = Unit`, `FinHypergraph V Unit loops` is equivalent to the subtype of simple
`Hypergraph V`s with finite vertex/edge sets and hyperedge cardinalities `≥ minEdgeCard loops`. -/
noncomputable def unitEquivSimpleHypergraph (V : Type*) (loops : Bool) :
    FinHypergraph V Unit loops ≃
      { H : Hypergraph V //
          V(H).Finite ∧ E(H).Finite ∧ ∀ e ∈ E(H), minEdgeCard loops ≤ e.ncard } where
  toFun X :=
    ⟨X.toSimpleHypergraph, X.toSimpleHypergraph_finite_vertexSet,
      X.toSimpleHypergraph_finite_edgeSet, X.toSimpleHypergraph_minEdgeCard⟩
  invFun := unitSimpleToFin V loops
  left_inv X := by
    classical
    apply FinHypergraph.ext
    · simp [unitSimpleToFin]
    · ext e
      change e ∈ @Finset.image _ (TaggedEdge V Unit loops) (Classical.decEq _) _ _ ↔ e ∈ X.edges
      rw [Subsingleton.elim (Classical.decEq (TaggedEdge V Unit loops)) inferInstance]
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨fun ⟨s, hs, hEq⟩ ↦ ?_, fun he ↦ ?_⟩
      · rcases X.toSimpleHypergraph_finite_edgeSet.mem_toFinset.mp hs with ⟨e', he', rfl⟩
        have h' : (⟨(X.toSimpleHypergraph.finite_of_mem_edgeSet
            X.toSimpleHypergraph_finite_vertexSet ⟨e', he', rfl⟩).toFinset, (), by
              rw [← Set.ncard_eq_toFinset_card _ e'.verts.finite_toSet]
              exact X.toSimpleHypergraph_minEdgeCard _ ⟨e', he', rfl⟩⟩ :
            TaggedEdge V Unit loops) = e' := by ext w; simp
        exact (h'.symm.trans hEq) ▸ he'
      · refine ⟨(e.verts : Set V),
          X.toSimpleHypergraph_finite_edgeSet.mem_toFinset.mpr ⟨e, he, rfl⟩, ?_⟩
        ext w; simp
  right_inv H := by
    classical
    refine Subtype.ext (Hypergraph.ext (by simp [unitSimpleToFin]) ?_)
    ext s
    rw [toSimpleHypergraph_edgeSet, Set.mem_image]
    change (∃ x ∈ @Finset.image _ (TaggedEdge V Unit loops) (Classical.decEq _) _ _,
      (x.verts : Set V) = s) ↔ s ∈ E(H.1)
    rw [Subsingleton.elim (Classical.decEq (TaggedEdge V Unit loops)) inferInstance]
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun ⟨e, ⟨t, ht, hEq⟩, hs⟩ ↦ ?_, fun hs ↦ ?_⟩
    · have htE : t ∈ E(H.1) := H.2.2.1.mem_toFinset.mp ht
      have hst : (e.verts : Set V) = t := by rw [← hEq, Set.Finite.coe_toFinset]
      exact (hst.symm.trans hs) ▸ htE
    · refine ⟨⟨(H.1.finite_of_mem_edgeSet H.2.1 hs).toFinset, (), by
        rw [← Set.ncard_eq_toFinset_card _ (H.1.finite_of_mem_edgeSet H.2.1 hs)]
        exact H.2.2.2 s hs⟩,
        ⟨s, H.2.2.1.mem_toFinset.mpr hs, rfl⟩, Set.Finite.coe_toFinset _⟩

@[simp] lemma unitEquivSimpleHypergraph_apply_coe (X : FinHypergraph V Unit loops) :
    (unitEquivSimpleHypergraph V loops X).1 = X.toSimpleHypergraph := rfl

/-- The union `V(𝔛)` of vertex sets across a family `𝔛` of hypergraphs. -/
def familyVerts (𝔛 : Set (FinHypergraph V M loops)) : Set V := ⋃ X ∈ 𝔛, (X.verts : Set V)
lemma familyVerts_def (𝔛 : Set (FinHypergraph V M loops)) :
    familyVerts 𝔛 = ⋃ X ∈ 𝔛, (X.verts : Set V) := rfl
@[simp, grind =] lemma mem_familyVerts_iff {𝔛 : Set (FinHypergraph V M loops)} {v : V} :
    v ∈ familyVerts 𝔛 ↔ ∃ X ∈ 𝔛, v ∈ X.verts := by simp [familyVerts_def]

/-- The union `E(𝔛)` of hyperedge sets across a family `𝔛` of hypergraphs. -/
def familyEdges (𝔛 : Set (FinHypergraph V M loops)) : Set (TaggedEdge V M loops) :=
  ⋃ X ∈ 𝔛, (X.edges : Set (TaggedEdge V M loops))
lemma familyEdges_def (𝔛 : Set (FinHypergraph V M loops)) :
    familyEdges 𝔛 = ⋃ X ∈ 𝔛, (X.edges : Set (TaggedEdge V M loops)) := rfl
@[simp, grind =] lemma mem_familyEdges_iff {𝔛 : Set (FinHypergraph V M loops)}
    {e : TaggedEdge V M loops} : e ∈ familyEdges 𝔛 ↔ ∃ X ∈ 𝔛, e ∈ X.edges := by
  simp [familyEdges_def]

/-- The nonnull subcollection `𝔛* := 𝔛 \ {𝒩}` of a family `𝔛` of hypergraphs. -/
def nonnullSub (𝔛 : Set (FinHypergraph V M loops)) : Set (FinHypergraph V M loops) := 𝔛 \ {null}
lemma nonnullSub_def (𝔛 : Set (FinHypergraph V M loops)) : nonnullSub 𝔛 = 𝔛 \ {null} := rfl
@[simp, grind =] lemma mem_nonnullSub_iff {𝔛 : Set (FinHypergraph V M loops)}
    {X : FinHypergraph V M loops} : X ∈ nonnullSub 𝔛 ↔ X ∈ 𝔛 ∧ X ≠ null := Iff.rfl

end NullAndBridges

/-! ### Strong Subhypergraphs, Induced Subhypergraphs, and Maximality -/

section Subhypergraphs

variable {V M : Type*} {loops : Bool}

/-- `X` is a *strong subhypergraph* of `Y` if `X.verts ⊆ Y.verts` and `X.edges ⊆ Y.edges`. -/
def IsStrongSub (X Y : FinHypergraph V M loops) : Prop := X.verts ⊆ Y.verts ∧ X.edges ⊆ Y.edges
lemma isStrongSub_def (X Y : FinHypergraph V M loops) :
    X.IsStrongSub Y ↔ X.verts ⊆ Y.verts ∧ X.edges ⊆ Y.edges := Iff.rfl
@[simp, grind =] theorem isStrongSub_iff {X Y : FinHypergraph V M loops} :
    X.IsStrongSub Y ↔ X.verts ⊆ Y.verts ∧ X.edges ⊆ Y.edges := Iff.rfl
@[refl] theorem IsStrongSub.refl (X : FinHypergraph V M loops) : X.IsStrongSub X :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
theorem IsStrongSub.trans {X Y Z : FinHypergraph V M loops}
    (h₁ : X.IsStrongSub Y) (h₂ : Y.IsStrongSub Z) : X.IsStrongSub Z :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
theorem IsStrongSub.antisymm {X Y : FinHypergraph V M loops}
    (h₁ : X.IsStrongSub Y) (h₂ : Y.IsStrongSub X) : X = Y :=
  FinHypergraph.ext (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₁.2 h₂.2)
theorem null_isStrongSub (X : FinHypergraph V M loops) :
    (null : FinHypergraph V M loops).IsStrongSub X := ⟨Finset.empty_subset _, Finset.empty_subset _⟩

theorem isStrongSub_toMultiHypergraph_iff {X Y : FinHypergraph V M loops} :
    X.toMultiHypergraph.IsSubhypergraph Y.toMultiHypergraph ↔ X.IsStrongSub Y := by
  rw [MultiHypergraph.isSubhypergraph_iff, isStrongSub_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun e he ↦ ?_⟩⟩
  rw [toMultiHypergraph_inc_of_mem he, toMultiHypergraph_inc_of_mem (h.2 he)]

theorem IsStrongSub.toSimpleHypergraph {X Y : FinHypergraph V M loops} (h : X.IsStrongSub Y) :
    X.toSimpleHypergraph.IsSubhypergraph Y.toSimpleHypergraph :=
  ⟨Finset.coe_subset.mpr h.1, Set.image_mono (Finset.coe_subset.mpr h.2)⟩

/-- Strong subhypergraph inclusion forms a partial order on `FinHypergraph V M loops`. -/
instance instPartialOrder : PartialOrder (FinHypergraph V M loops) where
  le := IsStrongSub
  le_refl := IsStrongSub.refl
  le_trans _ _ _ := IsStrongSub.trans
  le_antisymm _ _ := IsStrongSub.antisymm

lemma le_iff_isStrongSub {X Y : FinHypergraph V M loops} : X ≤ Y ↔ X.IsStrongSub Y := Iff.rfl

/-- `X` is a *proper strong subhypergraph* of `Y`. -/
def IsProperSub (X Y : FinHypergraph V M loops) : Prop := X.IsStrongSub Y ∧ X ≠ Y
lemma isProperSub_def (X Y : FinHypergraph V M loops) :
    X.IsProperSub Y ↔ X.IsStrongSub Y ∧ X ≠ Y := Iff.rfl
@[simp, grind =] theorem isProperSub_iff {X Y : FinHypergraph V M loops} :
    X.IsProperSub Y ↔ X.IsStrongSub Y ∧ X ≠ Y := Iff.rfl
theorem lt_iff_isProperSub {X Y : FinHypergraph V M loops} : X < Y ↔ X.IsProperSub Y :=
  lt_iff_le_and_ne

/-- `X` is *induced* by `X.verts` in `Y` if `X.edges` retains all edges of `Y` inside `X.verts`. -/
def IsInducedSub (X Y : FinHypergraph V M loops) : Prop :=
  X.IsStrongSub Y ∧
    X.edges = @Finset.filter (TaggedEdge V M loops) (fun e ↦ e.verts ⊆ X.verts)
      (Classical.decPred _) Y.edges
lemma isInducedSub_def (X Y : FinHypergraph V M loops) :
    X.IsInducedSub Y ↔ X.IsStrongSub Y ∧
      X.edges = @Finset.filter (TaggedEdge V M loops) (fun e ↦ e.verts ⊆ X.verts)
        (Classical.decPred _) Y.edges := Iff.rfl

theorem isInducedSub_iff_forall {X Y : FinHypergraph V M loops} :
    X.IsInducedSub Y ↔ X.IsStrongSub Y ∧ ∀ e ∈ Y.edges, e.verts ⊆ X.verts → e ∈ X.edges := by
  classical
  rw [isInducedSub_def]
  refine and_congr_right fun hsub ↦ ?_
  rw [Finset.ext_iff]
  exact ⟨fun h e heY hesub ↦ (h e).mpr ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨heY, hesub⟩), fun h e ↦ by
    rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]
    exact ⟨fun heX ↦ ⟨hsub.2 heX, X.edge_subset e heX⟩, fun ⟨heY, hesub⟩ ↦ h e heY hesub⟩⟩

/-- The subhypergraph `Y.induce S` of `Y` induced by `S : Finset V`. -/
noncomputable def induce (Y : FinHypergraph V M loops) (S : Finset V) :
    FinHypergraph V M loops where
  verts := @Finset.filter V (· ∈ S) (Classical.decPred _) Y.verts
  edges := @Finset.filter (TaggedEdge V M loops) (fun e ↦ e.verts ⊆ S) (Classical.decPred _) Y.edges
  edge_subset e he v hv := by
    classical
    have he' := (@Finset.mem_filter (TaggedEdge V M loops) (fun e ↦ e.verts ⊆ S)
      (Classical.decPred _) _ _).mp he
    exact (@Finset.mem_filter V (· ∈ S) (Classical.decPred _) _ _).mpr
      ⟨Y.edge_subset e he'.1 hv, he'.2 hv⟩

@[simp, grind =] lemma mem_induce_verts_iff {Y : FinHypergraph V M loops} {S : Finset V} {v : V} :
    v ∈ (Y.induce S).verts ↔ v ∈ Y.verts ∧ v ∈ S :=
  @Finset.mem_filter V (· ∈ S) (Classical.decPred _) Y.verts v
@[simp, grind =] lemma mem_induce_edges_iff {Y : FinHypergraph V M loops} {S : Finset V}
    {e : TaggedEdge V M loops} : e ∈ (Y.induce S).edges ↔ e ∈ Y.edges ∧ e.verts ⊆ S :=
  @Finset.mem_filter (TaggedEdge V M loops) (fun e ↦ e.verts ⊆ S) (Classical.decPred _) Y.edges e

theorem induce_isStrongSub (Y : FinHypergraph V M loops) (S : Finset V) :
    (Y.induce S).IsStrongSub Y :=
  ⟨fun _ hv ↦ (mem_induce_verts_iff.mp hv).1, fun _ he ↦ (mem_induce_edges_iff.mp he).1⟩
theorem induce_isInducedSub (Y : FinHypergraph V M loops) (S : Finset V) :
    (Y.induce S).IsInducedSub Y :=
  isInducedSub_iff_forall.mpr ⟨Y.induce_isStrongSub S, fun _ heY hesub ↦
    mem_induce_edges_iff.mpr ⟨heY, fun _ hv ↦ (mem_induce_verts_iff.mp (hesub hv)).2⟩⟩

@[simp] theorem induce_verts_self (Y : FinHypergraph V M loops) : Y.induce Y.verts = Y := by
  apply FinHypergraph.ext
  · ext v; simp [mem_induce_verts_iff]
  · ext e; simp only [mem_induce_edges_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Y.edge_subset _ h⟩⟩

theorem induce_eq_self_of_isInducedSub {X Y : FinHypergraph V M loops} (h : X.IsInducedSub Y) :
    Y.induce X.verts = X := by
  rw [isInducedSub_iff_forall] at h
  apply FinHypergraph.ext
  · ext v; simp only [mem_induce_verts_iff]; exact ⟨fun hv ↦ hv.2, fun hv ↦ ⟨h.1.1 hv, hv⟩⟩
  · ext e; simp only [mem_induce_edges_iff]
    exact ⟨fun ⟨heY, hesub⟩ ↦ h.2 _ heY hesub, fun heX ↦ ⟨h.1.2 heX, X.edge_subset _ heX⟩⟩

/-- `X` is *maximal* in a family `ℱ` if `X ∈ ℱ` and no `Z ∈ ℱ` properly contains `X`. -/
def IsMaximalIn (X : FinHypergraph V M loops) (ℱ : Set (FinHypergraph V M loops)) : Prop :=
  X ∈ ℱ ∧ ∀ Z ∈ ℱ, X.IsStrongSub Z → Z = X
lemma isMaximalIn_def (X : FinHypergraph V M loops) (ℱ : Set (FinHypergraph V M loops)) :
    X.IsMaximalIn ℱ ↔ X ∈ ℱ ∧ ∀ Z ∈ ℱ, X.IsStrongSub Z → Z = X := Iff.rfl
@[simp, grind =] theorem isMaximalIn_iff {X : FinHypergraph V M loops}
    {ℱ : Set (FinHypergraph V M loops)} :
    X.IsMaximalIn ℱ ↔ X ∈ ℱ ∧ ∀ Z ∈ ℱ, X.IsStrongSub Z → Z = X := Iff.rfl
theorem isMaximalIn_iff_not_isProperSub {X : FinHypergraph V M loops}
    {ℱ : Set (FinHypergraph V M loops)} :
    X.IsMaximalIn ℱ ↔ X ∈ ℱ ∧ ∀ Z ∈ ℱ, ¬ X.IsProperSub Z := by
  simp only [isMaximalIn_iff, isProperSub_iff, not_and, not_not]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h hsub ↦ (h hsub).symm, fun h hsub ↦ (h hsub).symm⟩

end Subhypergraphs

/-! ### Walks, Paths, Connectivity, and Connected Components -/

section Connectivity

variable {V M : Type*} {loops : Bool}

/-- A *walk* in `X` from `u` to `v` is a nonempty alternating sequence of vertices in `X.verts`
and hyperedges in `X.edges` with consecutive vertices contained in each traversed hyperedge. -/
inductive Walk (X : FinHypergraph V M loops) : V → V → Type _
  | nil {u : V} (hu : u ∈ X.verts) : X.Walk u u
  | cons {u v w : V} (e : TaggedEdge V M loops) (he : e ∈ X.edges)
      (hu : u ∈ e.verts) (hv : v ∈ e.verts) (p : X.Walk v w) : X.Walk u w

namespace Walk
variable {X Y : FinHypergraph V M loops}
/-- Number of hyperedge steps in a walk. -/
def length {u v : V} : X.Walk u v → ℕ | nil _ => 0 | cons _ _ _ _ p => p.length + 1
/-- Ordered list of vertices visited by a walk. -/
def vertices {u v : V} : X.Walk u v → List V | nil _ => [u] | cons _ _ _ _ p => u :: p.vertices
/-- Ordered list of hyperedges traversed by a walk. -/
def edges {u v : V} : X.Walk u v → List (TaggedEdge V M loops)
  | nil _ => [] | cons e _ _ _ p => e :: p.edges
@[simp] lemma vertices_nil {u : V} (hu : u ∈ X.verts) :
    (Walk.nil hu : X.Walk u u).vertices = [u] := rfl
@[simp] lemma vertices_cons {u v w : V} (e : TaggedEdge V M loops) (he : e ∈ X.edges)
    (hu : u ∈ e.verts) (hv : v ∈ e.verts) (p : X.Walk v w) :
    (Walk.cons e he hu hv p).vertices = u :: p.vertices := rfl
@[simp] lemma edges_nil {u : V} (hu : u ∈ X.verts) :
    (Walk.nil hu : X.Walk u u).edges = [] := rfl
@[simp] lemma edges_cons {u v w : V} (e : TaggedEdge V M loops) (he : e ∈ X.edges)
    (hu : u ∈ e.verts) (hv : v ∈ e.verts) (p : X.Walk v w) :
    (Walk.cons e he hu hv p).edges = e :: p.edges := rfl

/-- Single-hyperedge walk `(u, e, v)` in `X`. -/
def single {u v : V} (e : TaggedEdge V M loops) (he : e ∈ X.edges)
    (hu : u ∈ e.verts) (hv : v ∈ e.verts) : X.Walk u v :=
  cons e he hu hv (nil (X.edge_subset e he hv))
@[simp] lemma vertices_single {u v : V} (e : TaggedEdge V M loops) (he : e ∈ X.edges)
    (hu : u ∈ e.verts) (hv : v ∈ e.verts) :
    (single e he hu hv : X.Walk u v).vertices = [u, v] := rfl
@[simp] lemma edges_single {u v : V} (e : TaggedEdge V M loops) (he : e ∈ X.edges)
    (hu : u ∈ e.verts) (hv : v ∈ e.verts) :
    (single e he hu hv : X.Walk u v).edges = [e] := rfl

/-- Concatenation of two walks sharing an intermediate vertex. -/
def append {u v w : V} : X.Walk u v → X.Walk v w → X.Walk u w
  | nil _, q => q | cons e he hu hv p, q => cons e he hu hv (p.append q)
/-- Reversal of a walk. -/
def reverse {u v : V} : X.Walk u v → X.Walk v u
  | nil hu => nil hu | cons e he hu hv p => p.reverse.append (single e he hv hu)

theorem start_mem {u v : V} (w : X.Walk u v) : u ∈ X.verts := by
  cases w with | nil hu => exact hu | cons _ he hu _ _ => exact X.edge_subset _ he hu
theorem end_mem {u v : V} (w : X.Walk u v) : v ∈ X.verts := by
  induction w with | nil hu => exact hu | cons _ _ _ _ _ ih => exact ih

/-- Transport a walk along a strong subhypergraph inclusion. -/
def ofStrongSub (hsub : X.IsStrongSub Y) {u v : V} : X.Walk u v → Y.Walk u v
  | nil hu => nil (hsub.1 hu)
  | cons e he hu hv p => cons e (hsub.2 he) hu hv (p.ofStrongSub hsub)
@[simp] lemma vertices_ofStrongSub (hsub : X.IsStrongSub Y) {u v : V} (w : X.Walk u v) :
    (w.ofStrongSub hsub).vertices = w.vertices := by induction w <;> simp [ofStrongSub, *]
@[simp] lemma edges_ofStrongSub (hsub : X.IsStrongSub Y) {u v : V} (w : X.Walk u v) :
    (w.ofStrongSub hsub).edges = w.edges := by induction w <;> simp [ofStrongSub, *]

/-- A walk is a *path* if its vertices and traversed hyperedges are each pairwise distinct. -/
def IsPath {u v : V} (w : X.Walk u v) : Prop := w.vertices.Nodup ∧ w.edges.Nodup
lemma isPath_def {u v : V} (w : X.Walk u v) :
    w.IsPath ↔ w.vertices.Nodup ∧ w.edges.Nodup := Iff.rfl
@[simp, grind =] theorem isPath_iff {u v : V} {w : X.Walk u v} :
    w.IsPath ↔ w.vertices.Nodup ∧ w.edges.Nodup := Iff.rfl
theorem isPath_nil {u : V} (hu : u ∈ X.verts) : (Walk.nil hu : X.Walk u u).IsPath := by
  simp [isPath_def]
theorem isPath_single {u v : V} (e : TaggedEdge V M loops) (he : e ∈ X.edges)
    (hu : u ∈ e.verts) (hv : v ∈ e.verts) (hne : u ≠ v) :
    (Walk.single e he hu hv : X.Walk u v).IsPath := by simp [isPath_def, hne]
theorem IsPath.ofStrongSub (hsub : X.IsStrongSub Y) {u v : V} {w : X.Walk u v} (hw : w.IsPath) :
    (w.ofStrongSub hsub).IsPath := by
  rw [isPath_iff, vertices_ofStrongSub, edges_ofStrongSub]; exact hw
end Walk

/-- Two vertices `u` and `v` are *connected* in `X` if there exists a path in `X` from `u` to
`v`. -/
def VertConnected (X : FinHypergraph V M loops) (u v : V) : Prop := ∃ w : X.Walk u v, w.IsPath
lemma vertConnected_def (X : FinHypergraph V M loops) (u v : V) :
    X.VertConnected u v ↔ ∃ w : X.Walk u v, w.IsPath := Iff.rfl

private lemma toSimpleHypergraph_vertReachable_of_walk {X : FinHypergraph V M loops} {u v : V}
    (w : X.Walk u v) : X.toSimpleHypergraph.VertReachable u v := by
  induction w with
  | nil hu => exact Hypergraph.VertReachable.refl hu
  | cons e he hu hv _ ih =>
    exact (Hypergraph.VertReachable.of_mem_edgeSet (e := (e.verts : Set V))
      (mem_toSimpleHypergraph_edgeSet_iff.mpr ⟨e, he, rfl⟩) hu hv).trans ih

private noncomputable def liftSimpleWalk {X : FinHypergraph V M loops} :
    ∀ {u v : V}, X.toSimpleHypergraph.Walk u v → X.Walk u v
  | _, _, .nil hu => Walk.nil hu
  | _, _, .cons _ hs hu hv _ p =>
    let hs' := mem_toSimpleHypergraph_edgeSet_iff.mp hs
    let e := Classical.choose hs'
    let hspec := Classical.choose_spec hs'
    Walk.cons e hspec.1 (Finset.mem_coe.mp (hspec.2.symm ▸ hu))
      (Finset.mem_coe.mp (hspec.2.symm ▸ hv)) (liftSimpleWalk p)

private lemma liftSimpleWalk_vertices {X : FinHypergraph V M loops} {u v : V}
    (p : X.toSimpleHypergraph.Walk u v) : (liftSimpleWalk p).vertices = p.vertices := by
  induction p with | nil _ => rfl | cons _ _ _ _ _ _ ih => simp [liftSimpleWalk, ih]

private lemma liftSimpleWalk_edges_map {X : FinHypergraph V M loops} {u v : V}
    (p : X.toSimpleHypergraph.Walk u v) :
    (liftSimpleWalk p).edges.map (fun e : TaggedEdge V M loops ↦ (e.verts : Set V)) = p.edges := by
  induction p with
  | nil _ => rfl
  | cons _ hs _ _ _ p ih =>
    simp only [liftSimpleWalk, Walk.edges_cons, List.map_cons, Hypergraph.Walk.edges_cons, ih]
    exact congrArg (· :: p.edges)
      (Classical.choose_spec (mem_toSimpleHypergraph_edgeSet_iff.mp hs)).2

private lemma liftSimpleWalk_isPath {X : FinHypergraph V M loops} {u v : V}
    {p : X.toSimpleHypergraph.Walk u v} (hp : p.IsPath) : (liftSimpleWalk p).IsPath := by
  rw [Walk.isPath_iff, liftSimpleWalk_vertices]
  refine ⟨hp.1, List.Nodup.of_map (fun e : TaggedEdge V M loops ↦ (e.verts : Set V)) ?_⟩
  rw [liftSimpleWalk_edges_map]; exact hp.2

/-- Two vertices are connected in `X` iff they are reachable in `X.toSimpleHypergraph`. -/
theorem vertConnected_iff_toSimpleHypergraph {X : FinHypergraph V M loops} {u v : V} :
    X.VertConnected u v ↔ X.toSimpleHypergraph.VertReachable u v := by
  refine ⟨fun ⟨w, _⟩ ↦ toSimpleHypergraph_vertReachable_of_walk w, fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := Hypergraph.vertReachable_iff_exists_isPath.mp h
  exact ⟨liftSimpleWalk p, liftSimpleWalk_isPath hp⟩

theorem vertConnected_iff_exists_walk {X : FinHypergraph V M loops} {u v : V} :
    X.VertConnected u v ↔ Nonempty (X.Walk u v) :=
  ⟨fun ⟨w, _⟩ ↦ ⟨w⟩, fun ⟨w⟩ ↦ vertConnected_iff_toSimpleHypergraph.mpr
    (toSimpleHypergraph_vertReachable_of_walk w)⟩

theorem VertConnected.mem_left {X : FinHypergraph V M loops} {u v : V}
    (h : X.VertConnected u v) : u ∈ X.verts := by obtain ⟨w, _⟩ := h; exact w.start_mem
theorem VertConnected.mem_right {X : FinHypergraph V M loops} {u v : V}
    (h : X.VertConnected u v) : v ∈ X.verts := by obtain ⟨w, _⟩ := h; exact w.end_mem
theorem VertConnected.refl {X : FinHypergraph V M loops} {u : V} (hu : u ∈ X.verts) :
    X.VertConnected u u := ⟨Walk.nil hu, Walk.isPath_nil hu⟩
@[symm] theorem VertConnected.symm {X : FinHypergraph V M loops} {u v : V}
    (h : X.VertConnected u v) : X.VertConnected v u :=
  vertConnected_iff_toSimpleHypergraph.mpr (vertConnected_iff_toSimpleHypergraph.mp h).symm
@[trans] theorem VertConnected.trans {X : FinHypergraph V M loops} {u v w : V}
    (h₁ : X.VertConnected u v) (h₂ : X.VertConnected v w) : X.VertConnected u w :=
  vertConnected_iff_toSimpleHypergraph.mpr
    ((vertConnected_iff_toSimpleHypergraph.mp h₁).trans
      (vertConnected_iff_toSimpleHypergraph.mp h₂))
theorem VertConnected.of_mem_edges {X : FinHypergraph V M loops} {e : TaggedEdge V M loops}
    (he : e ∈ X.edges) {u v : V} (hu : u ∈ e.verts) (hv : v ∈ e.verts) :
    X.VertConnected u v := by
  by_cases huv : u = v
  · subst huv; exact VertConnected.refl (X.edge_subset e he hu)
  · exact ⟨Walk.single e he hu hv, Walk.isPath_single e he hu hv huv⟩
theorem VertConnected.ofStrongSub {X Y : FinHypergraph V M loops} (hsub : X.IsStrongSub Y)
    {u v : V} (h : X.VertConnected u v) : Y.VertConnected u v := by
  obtain ⟨w, hw⟩ := h; exact ⟨w.ofStrongSub hsub, hw.ofStrongSub hsub⟩

/-- A hypergraph `X` is *connected* if it is nonnull and every pair of vertices in `X.verts` is
connected in `X`. -/
def IsConnected (X : FinHypergraph V M loops) : Prop :=
  X ≠ null ∧ ∀ u ∈ X.verts, ∀ v ∈ X.verts, X.VertConnected u v
lemma isConnected_def (X : FinHypergraph V M loops) :
    X.IsConnected ↔ X ≠ null ∧ ∀ u ∈ X.verts, ∀ v ∈ X.verts, X.VertConnected u v := Iff.rfl
@[simp, grind =] theorem isConnected_iff {X : FinHypergraph V M loops} :
    X.IsConnected ↔ X ≠ null ∧ ∀ u ∈ X.verts, ∀ v ∈ X.verts, X.VertConnected u v := Iff.rfl

/-- `X` is connected if and only if `X.toSimpleHypergraph` is connected. -/
theorem isConnected_iff_toSimpleHypergraph {X : FinHypergraph V M loops} :
    X.IsConnected ↔ X.toSimpleHypergraph.IsConnected := by
  rw [isConnected_def, Hypergraph.isConnected_def, ne_null_iff_verts_nonempty,
    toSimpleHypergraph_vertexSet, Finset.coe_nonempty]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    vertConnected_iff_toSimpleHypergraph

theorem not_isConnected_null : ¬ (null : FinHypergraph V M loops).IsConnected := by
  simp [isConnected_def]
theorem IsConnected.nonempty_verts {X : FinHypergraph V M loops} (h : X.IsConnected) :
    X.verts.Nonempty := ne_null_iff_verts_nonempty.mp h.1

/-- `C` is a *connected component* of `X` if `C` is a connected strong subhypergraph of `X` maximal
among connected strong subhypergraphs of `X`. -/
def IsComponent (C X : FinHypergraph V M loops) : Prop :=
  C.IsStrongSub X ∧ C.IsConnected ∧ ∀ Z, Z.IsStrongSub X → Z.IsConnected → C.IsStrongSub Z → Z = C
lemma isComponent_def (C X : FinHypergraph V M loops) :
    IsComponent C X ↔ C.IsStrongSub X ∧ C.IsConnected ∧
      ∀ Z, Z.IsStrongSub X → Z.IsConnected → C.IsStrongSub Z → Z = C := Iff.rfl

/-- The connected component of `u` in `X`. -/
noncomputable def componentOf (X : FinHypergraph V M loops) (u : V) : FinHypergraph V M loops :=
  X.induce (@Finset.filter V (fun v ↦ X.VertConnected u v) (Classical.decPred _) X.verts)
lemma componentOf_def (X : FinHypergraph V M loops) (u : V) : X.componentOf u =
    X.induce (@Finset.filter V (fun v ↦ X.VertConnected u v) (Classical.decPred _) X.verts) := rfl

@[simp, grind =] lemma mem_componentOf_verts_iff {X : FinHypergraph V M loops} {u v : V} :
    v ∈ (X.componentOf u).verts ↔ X.VertConnected u v := by
  rw [componentOf_def, mem_induce_verts_iff, @Finset.mem_filter V _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨h.mem_right, h.mem_right, h⟩⟩

@[simp, grind =] lemma mem_componentOf_edges_iff {X : FinHypergraph V M loops} {u : V}
    {e : TaggedEdge V M loops} :
    e ∈ (X.componentOf u).edges ↔ e ∈ X.edges ∧ ∀ v ∈ e.verts, X.VertConnected u v := by
  rw [componentOf_def, mem_induce_edges_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [@Finset.mem_filter V _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_right, h⟩⟩

lemma mem_componentOf_edges_iff_exists {X : FinHypergraph V M loops} {u : V}
    {e : TaggedEdge V M loops} :
    e ∈ (X.componentOf u).edges ↔ e ∈ X.edges ∧ ∃ v ∈ e.verts, X.VertConnected u v := by
  rw [mem_componentOf_edges_iff]
  refine and_congr_right fun he ↦ ⟨fun h ↦ ?_, fun ⟨v, hv, huv⟩ w hw ↦ ?_⟩
  · obtain ⟨v, hv⟩ := e.verts_nonempty; exact ⟨v, hv, h v hv⟩
  · exact huv.trans (VertConnected.of_mem_edges he hv hw)

theorem componentOf_isStrongSub (X : FinHypergraph V M loops) (u : V) :
    (X.componentOf u).IsStrongSub X := induce_isStrongSub _ _

private def walk_to_componentOf {X : FinHypergraph V M loops} {u x y : V}
    (hx : X.VertConnected u x) (w : X.Walk x y) : (X.componentOf u).Walk x y :=
  match w with
  | .nil _ => Walk.nil (mem_componentOf_verts_iff.mpr hx)
  | @Walk.cons _ _ _ _ a b _ e he ha hb p =>
    have hb_conn : X.VertConnected u b := hx.trans (VertConnected.of_mem_edges he ha hb)
    have he_comp : e ∈ (X.componentOf u).edges :=
      mem_componentOf_edges_iff_exists.mpr ⟨he, a, ha, hx⟩
    Walk.cons e he_comp ha hb (walk_to_componentOf hb_conn p)

theorem componentOf_isConnected {X : FinHypergraph V M loops} {u : V} (hu : u ∈ X.verts) :
    (X.componentOf u).IsConnected := by
  refine ⟨ne_null_iff_verts_nonempty.mpr ⟨u, mem_componentOf_verts_iff.mpr (VertConnected.refl hu)⟩,
    fun x hx y hy ↦ ?_⟩
  rw [mem_componentOf_verts_iff] at hx hy; obtain ⟨w, _⟩ := hx.symm.trans hy
  exact vertConnected_iff_exists_walk.mpr ⟨walk_to_componentOf hx w⟩

theorem isComponent_componentOf {X : FinHypergraph V M loops} {u : V} (hu : u ∈ X.verts) :
    IsComponent (X.componentOf u) X := by
  refine ⟨X.componentOf_isStrongSub u, X.componentOf_isConnected hu, fun Z hZX hZconn hsub ↦ ?_⟩
  have huZ : u ∈ Z.verts := hsub.1 (mem_componentOf_verts_iff.mpr (VertConnected.refl hu))
  have hverts : Z.verts = (X.componentOf u).verts := by
    ext v; exact ⟨fun hv ↦ mem_componentOf_verts_iff.mpr ((hZconn.2 u huZ v hv).ofStrongSub hZX),
      fun hv ↦ hsub.1 hv⟩
  apply FinHypergraph.ext hverts
  ext e; exact ⟨fun he ↦ mem_componentOf_edges_iff.mpr
    ⟨hZX.2 he, fun w hw ↦ mem_componentOf_verts_iff.mp (hverts ▸ Z.edge_subset _ he hw)⟩,
    fun he ↦ hsub.2 he⟩

theorem eq_componentOf_of_isComponent {C X : FinHypergraph V M loops} (hC : IsComponent C X)
    {u : V} (hu : u ∈ C.verts) : C = X.componentOf u := by
  have hsub : C.IsStrongSub (X.componentOf u) :=
    ⟨fun v hv ↦ mem_componentOf_verts_iff.mpr ((hC.2.1.2 u hu v hv).ofStrongSub hC.1),
      fun e he ↦ mem_componentOf_edges_iff.mpr ⟨hC.1.2 he, fun v hv ↦
        (hC.2.1.2 u hu v (C.edge_subset e he hv)).ofStrongSub hC.1⟩⟩
  exact (hC.2.2 _ (X.componentOf_isStrongSub u) (X.componentOf_isConnected (hC.1.1 hu)) hsub).symm

/-- The finite set `𝒞(X)` of connected components of `X`. -/
noncomputable def components (X : FinHypergraph V M loops) : Finset (FinHypergraph V M loops) :=
  @Finset.image V (FinHypergraph V M loops) (Classical.decEq _) X.componentOf X.verts

/-- Membership in `X.components` coincides with `IsComponent C X`. -/
@[grind =] theorem mem_components_iff {C X : FinHypergraph V M loops} :
    C ∈ X.components ↔ IsComponent C X := by
  classical
  change C ∈ @Finset.image V (FinHypergraph V M loops) (Classical.decEq _) X.componentOf
    X.verts ↔ IsComponent C X
  rw [Subsingleton.elim (Classical.decEq (FinHypergraph V M loops)) inferInstance, Finset.mem_image]
  refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ X.isComponent_componentOf hu, fun hC ↦ ?_⟩
  obtain ⟨u, hu⟩ := hC.2.1.nonempty_verts
  exact ⟨u, hC.1.1 hu, (eq_componentOf_of_isComponent hC hu).symm⟩

theorem componentOf_mem_components {X : FinHypergraph V M loops} {u : V} (hu : u ∈ X.verts) :
    X.componentOf u ∈ X.components := mem_components_iff.mpr (X.isComponent_componentOf hu)

@[simp] theorem null_components : (null : FinHypergraph V M loops).components = ∅ := by
  ext C; simp only [mem_components_iff, isComponent_def, Finset.notMem_empty, iff_false, not_and]
  intro hsub hC _; exact hC.1 (null_iff.mpr (Finset.subset_empty.mp hsub.1))

@[simp] theorem components_eq_empty_iff {X : FinHypergraph V M loops} :
    X.components = ∅ ↔ X = null := by
  refine ⟨fun h ↦ null_iff.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_),
    fun h ↦ h ▸ null_components⟩
  have hmem := componentOf_mem_components hu; rw [h] at hmem; exact Finset.notMem_empty _ hmem

theorem mem_components_isStrongSub {C X : FinHypergraph V M loops} (hC : C ∈ X.components) :
    C.IsStrongSub X := (mem_components_iff.mp hC).1
theorem mem_components_isConnected {C X : FinHypergraph V M loops} (hC : C ∈ X.components) :
    C.IsConnected := (mem_components_iff.mp hC).2.1

theorem mem_components_verts_disjoint_or_eq {X C₁ C₂ : FinHypergraph V M loops}
    (h₁ : C₁ ∈ X.components) (h₂ : C₂ ∈ X.components) :
    Disjoint C₁.verts C₂.verts ∨ C₁ = C₂ := by
  by_cases hdisj : Disjoint C₁.verts C₂.verts
  · exact Or.inl hdisj
  · right; rw [Finset.not_disjoint_iff] at hdisj; obtain ⟨w, hw₁, hw₂⟩ := hdisj
    rw [eq_componentOf_of_isComponent (mem_components_iff.mp h₁) hw₁,
      eq_componentOf_of_isComponent (mem_components_iff.mp h₂) hw₂]

theorem isConnected_iff_components_eq_singleton {X : FinHypergraph V M loops} :
    X.IsConnected ↔ X.components = {X} := by
  constructor
  · intro hX; ext C; rw [Finset.mem_singleton, mem_components_iff]
    refine ⟨fun hC ↦ ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hC.2.1.nonempty_verts; rw [eq_componentOf_of_isComponent hC hu]
      apply FinHypergraph.ext
      · ext v; simp only [mem_componentOf_verts_iff]
        exact ⟨fun huv ↦ huv.mem_right, fun hv ↦ hX.2 u (hC.1.1 hu) v hv⟩
      · ext e; simp only [mem_componentOf_edges_iff]
        exact ⟨fun he ↦ he.1, fun he ↦
          ⟨he, fun w hw ↦ hX.2 u (hC.1.1 hu) w (X.edge_subset _ he hw)⟩⟩
    · intro hEq; subst hEq
      exact ⟨IsStrongSub.refl C, hX, fun Z hZX _ hXZ ↦ hZX.antisymm hXZ⟩
  · intro h; exact mem_components_isConnected (h ▸ Finset.mem_singleton_self X)

theorem IsConnected.components_eq_singleton {X : FinHypergraph V M loops} (hX : X.IsConnected) :
    X.components = {X} := isConnected_iff_components_eq_singleton.mp hX

/-- The union `𝒞(𝔛) := ⋃_{X ∈ 𝔛} 𝒞(X)` of connected components across a hypergraph family `𝔛`. -/
noncomputable def compFamily (𝔛 : Set (FinHypergraph V M loops)) :
    Set (FinHypergraph V M loops) := ⋃ X ∈ 𝔛, (X.components : Set (FinHypergraph V M loops))
lemma compFamily_def (𝔛 : Set (FinHypergraph V M loops)) :
    compFamily 𝔛 = ⋃ X ∈ 𝔛, (X.components : Set (FinHypergraph V M loops)) := rfl
@[simp, grind =] lemma mem_compFamily_iff {𝔛 : Set (FinHypergraph V M loops)}
    {C : FinHypergraph V M loops} : C ∈ compFamily 𝔛 ↔ ∃ X ∈ 𝔛, C ∈ X.components := by
  simp [compFamily_def]
@[simp] lemma compFamily_singleton (X : FinHypergraph V M loops) :
    compFamily ({X} : Set (FinHypergraph V M loops)) = (X.components : Set _) := by ext C; simp

end Connectivity

/-! ### Disjointness, Union, Direct Sum, Direct Difference, and Proposition `prop:DirectDiff` -/

section DirectSumAndDiff

variable {V M : Type*} {loops : Bool}

/-- Two hypergraphs `X` and `Y` are *vertex disjoint* if `Disjoint X.verts Y.verts`. -/
def VertDisjoint (X Y : FinHypergraph V M loops) : Prop := Disjoint X.verts Y.verts
lemma vertDisjoint_def (X Y : FinHypergraph V M loops) :
    X.VertDisjoint Y ↔ Disjoint X.verts Y.verts := Iff.rfl
@[simp, grind =] theorem vertDisjoint_iff {X Y : FinHypergraph V M loops} :
    X.VertDisjoint Y ↔ Disjoint X.verts Y.verts := Iff.rfl
@[symm] theorem VertDisjoint.symm {X Y : FinHypergraph V M loops} (h : X.VertDisjoint Y) :
    Y.VertDisjoint X := Disjoint.symm h
theorem vertDisjoint_comm {X Y : FinHypergraph V M loops} :
    X.VertDisjoint Y ↔ Y.VertDisjoint X := disjoint_comm

theorem VertDisjoint.disjoint_edges {X Y : FinHypergraph V M loops} (h : X.VertDisjoint Y) :
    Disjoint X.edges Y.edges := Finset.disjoint_left.mpr fun e heX heY ↦
  let ⟨_, hv⟩ := e.verts_nonempty
  Finset.disjoint_left.mp h (X.edge_subset e heX hv) (Y.edge_subset e heY hv)

theorem null_vertDisjoint (X : FinHypergraph V M loops) :
    (null : FinHypergraph V M loops).VertDisjoint X := by simp [VertDisjoint]
theorem vertDisjoint_null (X : FinHypergraph V M loops) :
    X.VertDisjoint (null : FinHypergraph V M loops) := by simp [VertDisjoint]
theorem vertDisjoint_self_iff {X : FinHypergraph V M loops} :
    X.VertDisjoint X ↔ X = null := by
  rw [vertDisjoint_iff, disjoint_self, Finset.bot_eq_empty, null_iff]
theorem VertDisjoint.mono_left {X X' Y : FinHypergraph V M loops} (h : X.VertDisjoint Y)
    (hsub : X'.IsStrongSub X) : X'.VertDisjoint Y := Finset.disjoint_of_subset_left hsub.1 h
theorem VertDisjoint.mono_right {X Y Y' : FinHypergraph V M loops} (h : X.VertDisjoint Y)
    (hsub : Y'.IsStrongSub Y) : X.VertDisjoint Y' := Finset.disjoint_of_subset_right hsub.1 h

/-- Distinct connected components of a hypergraph `X` are pairwise vertex disjoint. -/
theorem components_pairwise_vertDisjoint (X : FinHypergraph V M loops) :
    (X.components : Set (FinHypergraph V M loops)).Pairwise VertDisjoint := fun _ h₁ _ h₂ hne ↦
  (mem_components_verts_disjoint_or_eq (Finset.mem_coe.mp h₁)
    (Finset.mem_coe.mp h₂)).resolve_right hne

/-- Two hypergraphs `X` and `Y` are *component disjoint* if `Disjoint X.components Y.components`. -/
def CompDisjoint (X Y : FinHypergraph V M loops) : Prop := Disjoint X.components Y.components
lemma compDisjoint_def (X Y : FinHypergraph V M loops) :
    X.CompDisjoint Y ↔ Disjoint X.components Y.components := Iff.rfl
@[simp, grind =] theorem compDisjoint_iff {X Y : FinHypergraph V M loops} :
    X.CompDisjoint Y ↔ Disjoint X.components Y.components := Iff.rfl
@[symm] theorem CompDisjoint.symm {X Y : FinHypergraph V M loops} (h : X.CompDisjoint Y) :
    Y.CompDisjoint X := Disjoint.symm h
theorem compDisjoint_comm {X Y : FinHypergraph V M loops} :
    X.CompDisjoint Y ↔ Y.CompDisjoint X := disjoint_comm

/-- Vertex disjointness implies component disjointness. -/
theorem VertDisjoint.compDisjoint {X Y : FinHypergraph V M loops} (h : X.VertDisjoint Y) :
    X.CompDisjoint Y := by
  rw [compDisjoint_iff, Finset.disjoint_left]
  intro C hCX hCY; obtain ⟨_, hv⟩ := (mem_components_isConnected hCX).nonempty_verts
  exact Finset.disjoint_left.mp h ((mem_components_isStrongSub hCX).1 hv)
    ((mem_components_isStrongSub hCY).1 hv)

theorem null_compDisjoint (X : FinHypergraph V M loops) :
    (null : FinHypergraph V M loops).CompDisjoint X := by simp [CompDisjoint]
theorem compDisjoint_null (X : FinHypergraph V M loops) :
    X.CompDisjoint (null : FinHypergraph V M loops) := by simp [CompDisjoint]

/-- The *hypergraph union* `X ∪ Y`, taking the union of vertex sets and hyperedge sets. -/
noncomputable def union (X Y : FinHypergraph V M loops) : FinHypergraph V M loops :=
  let _ := Classical.decEq V
  let _ := Classical.decEq (TaggedEdge V M loops)
  { verts := X.verts ∪ Y.verts
    edges := X.edges ∪ Y.edges
    edge_subset := fun e he ↦ (Finset.mem_union.mp he).elim
      (fun h ↦ (X.edge_subset e h).trans Finset.subset_union_left)
      (fun h ↦ (Y.edge_subset e h).trans Finset.subset_union_right) }

@[simp, grind =] lemma mem_union_verts_iff {X Y : FinHypergraph V M loops} {v : V} :
    v ∈ (X.union Y).verts ↔ v ∈ X.verts ∨ v ∈ Y.verts := by
  classical
  dsimp [union]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]
  exact Finset.mem_union

@[simp, grind =] lemma mem_union_edges_iff {X Y : FinHypergraph V M loops}
    {e : TaggedEdge V M loops} : e ∈ (X.union Y).edges ↔ e ∈ X.edges ∨ e ∈ Y.edges := by
  classical
  dsimp [union]
  rw [Subsingleton.elim (Classical.decEq (TaggedEdge V M loops)) inferInstance]
  exact Finset.mem_union

theorem union_comm (X Y : FinHypergraph V M loops) : X.union Y = Y.union X := by
  ext <;> simp [or_comm]
theorem union_assoc (X Y Z : FinHypergraph V M loops) :
    (X.union Y).union Z = X.union (Y.union Z) := by ext <;> simp [or_assoc]
@[simp] theorem union_null (X : FinHypergraph V M loops) : X.union null = X := by ext <;> simp
@[simp] theorem null_union (X : FinHypergraph V M loops) : null.union X = X := by ext <;> simp
@[simp] theorem union_self (X : FinHypergraph V M loops) : X.union X = X := by ext <;> simp
theorem isStrongSub_union_left (X Y : FinHypergraph V M loops) : X.IsStrongSub (X.union Y) :=
  ⟨fun _ h ↦ mem_union_verts_iff.mpr (Or.inl h), fun _ h ↦ mem_union_edges_iff.mpr (Or.inl h)⟩
theorem isStrongSub_union_right (X Y : FinHypergraph V M loops) : Y.IsStrongSub (X.union Y) :=
  ⟨fun _ h ↦ mem_union_verts_iff.mpr (Or.inr h), fun _ h ↦ mem_union_edges_iff.mpr (Or.inr h)⟩

theorem vertDisjoint_union_left {X Y Z : FinHypergraph V M loops} :
    (X.union Y).VertDisjoint Z ↔ X.VertDisjoint Z ∧ Y.VertDisjoint Z := by
  simp only [vertDisjoint_iff, Finset.disjoint_left, mem_union_verts_iff]
  exact ⟨fun h ↦ ⟨fun v hvX ↦ h (Or.inl hvX), fun v hvY ↦ h (Or.inr hvY)⟩,
    fun ⟨h₁, h₂⟩ v hv ↦ hv.elim (@h₁ v) (@h₂ v)⟩

theorem vertDisjoint_union_right {X Y Z : FinHypergraph V M loops} :
    X.VertDisjoint (Y.union Z) ↔ X.VertDisjoint Y ∧ X.VertDisjoint Z := by
  rw [vertDisjoint_comm, vertDisjoint_union_left, vertDisjoint_comm (X := Y),
    vertDisjoint_comm (X := Z)]

/-- The *direct sum* `⨁ ℱ` of a finite family `ℱ` of hypergraphs. -/
noncomputable def directSum (ℱ : Finset (FinHypergraph V M loops)) :
    FinHypergraph V M loops where
  verts := @Finset.biUnion _ V (Classical.decEq V) ℱ FinHypergraph.verts
  edges := @Finset.biUnion _ (TaggedEdge V M loops) (Classical.decEq _) ℱ FinHypergraph.edges
  edge_subset e he v hv := by
    classical
    rw [Subsingleton.elim (Classical.decEq (TaggedEdge V M loops)) inferInstance] at he
    rw [Subsingleton.elim (Classical.decEq V) inferInstance]
    rcases Finset.mem_biUnion.mp he with ⟨X, hX, heX⟩
    exact Finset.mem_biUnion.mpr ⟨X, hX, X.edge_subset e heX hv⟩

@[simp, grind =] lemma mem_directSum_verts_iff {ℱ : Finset (FinHypergraph V M loops)} {v : V} :
    v ∈ (directSum ℱ).verts ↔ ∃ X ∈ ℱ, v ∈ X.verts := by
  classical
  dsimp [directSum]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance]
  exact Finset.mem_biUnion

@[simp, grind =] lemma mem_directSum_edges_iff {ℱ : Finset (FinHypergraph V M loops)}
    {e : TaggedEdge V M loops} : e ∈ (directSum ℱ).edges ↔ ∃ X ∈ ℱ, e ∈ X.edges := by
  classical
  dsimp [directSum]
  rw [Subsingleton.elim (Classical.decEq (TaggedEdge V M loops)) inferInstance]
  exact Finset.mem_biUnion

@[simp] theorem directSum_empty :
    directSum (∅ : Finset (FinHypergraph V M loops)) = null := by ext <;> simp
@[simp] theorem directSum_singleton (X : FinHypergraph V M loops) :
    directSum ({X} : Finset (FinHypergraph V M loops)) = X := by ext <;> simp
theorem directSum_insert [DecidableEq (FinHypergraph V M loops)] (X : FinHypergraph V M loops)
    (ℱ : Finset (FinHypergraph V M loops)) : directSum (insert X ℱ) = X.union (directSum ℱ) := by
  ext v <;> simp [Finset.mem_insert]
theorem directSum_union [DecidableEq (FinHypergraph V M loops)]
    (ℱ₁ ℱ₂ : Finset (FinHypergraph V M loops)) :
    directSum (ℱ₁ ∪ ℱ₂) = (directSum ℱ₁).union (directSum ℱ₂) := by
  ext v <;> simp only [mem_directSum_verts_iff, mem_directSum_edges_iff, mem_union_verts_iff,
    mem_union_edges_iff, Finset.mem_union] <;> exact ⟨fun ⟨X, h, hv⟩ ↦ h.elim
    (fun h₁ ↦ Or.inl ⟨X, h₁, hv⟩) (fun h₂ ↦ Or.inr ⟨X, h₂, hv⟩), fun h ↦ h.elim
    (fun ⟨X, h₁, hv⟩ ↦ ⟨X, Or.inl h₁, hv⟩) (fun ⟨X, h₂, hv⟩ ↦ ⟨X, Or.inr h₂, hv⟩)⟩

theorem isStrongSub_directSum {X : FinHypergraph V M loops}
    {ℱ : Finset (FinHypergraph V M loops)} (hX : X ∈ ℱ) : X.IsStrongSub (directSum ℱ) :=
  ⟨fun _ hv ↦ mem_directSum_verts_iff.mpr ⟨X, hX, hv⟩,
    fun _ he ↦ mem_directSum_edges_iff.mpr ⟨X, hX, he⟩⟩
theorem directSum_mono {ℱ₁ ℱ₂ : Finset (FinHypergraph V M loops)} (h : ℱ₁ ⊆ ℱ₂) :
    (directSum ℱ₁).IsStrongSub (directSum ℱ₂) :=
  ⟨fun _ hv ↦ let ⟨X, hX, hvX⟩ := mem_directSum_verts_iff.mp hv
    mem_directSum_verts_iff.mpr ⟨X, h hX, hvX⟩,
   fun _ he ↦ let ⟨X, hX, heX⟩ := mem_directSum_edges_iff.mp he
    mem_directSum_edges_iff.mpr ⟨X, h hX, heX⟩⟩

theorem vertDisjoint_directSum_left {ℱ : Finset (FinHypergraph V M loops)}
    {Y : FinHypergraph V M loops} :
    (directSum ℱ).VertDisjoint Y ↔ ∀ X ∈ ℱ, X.VertDisjoint Y := by
  simp only [vertDisjoint_iff, Finset.disjoint_left, mem_directSum_verts_iff]
  exact ⟨fun h X hX v hvX ↦ h ⟨X, hX, hvX⟩, fun h v ⟨X, hX, hvX⟩ ↦ h X hX hvX⟩
theorem vertDisjoint_directSum_right {Y : FinHypergraph V M loops}
    {ℱ : Finset (FinHypergraph V M loops)} :
    Y.VertDisjoint (directSum ℱ) ↔ ∀ X ∈ ℱ, Y.VertDisjoint X := by
  rw [vertDisjoint_comm, vertDisjoint_directSum_left]
  exact forall₂_congr fun _ _ ↦ vertDisjoint_comm

/-- Binary direct sum `X ⊕ Y`, definitionally equal to `X.union Y`. -/
noncomputable abbrev oplus (X Y : FinHypergraph V M loops) : FinHypergraph V M loops := X.union Y
lemma oplus_eq_union (X Y : FinHypergraph V M loops) : X.oplus Y = X.union Y := rfl
theorem oplus_eq_directSum_pair [DecidableEq (FinHypergraph V M loops)]
    (X Y : FinHypergraph V M loops) : X.oplus Y = directSum ({X, Y} : Finset _) := by
  rw [oplus_eq_union, directSum_insert, directSum_singleton]

/-- Direct sum of a `Fin m`-indexed family of hypergraphs. -/
noncomputable def indexedDirectSum {m : ℕ} (X : Fin m → FinHypergraph V M loops) :
    FinHypergraph V M loops :=
  directSum (@Finset.image (Fin m) (FinHypergraph V M loops) (Classical.decEq _) X Finset.univ)

@[simp, grind =] lemma mem_indexedDirectSum_verts_iff {m : ℕ}
    {X : Fin m → FinHypergraph V M loops} {v : V} :
    v ∈ (indexedDirectSum X).verts ↔ ∃ i : Fin m, v ∈ (X i).verts := by
  classical
  change v ∈ (directSum (@Finset.image (Fin m) (FinHypergraph V M loops) (Classical.decEq _)
    X Finset.univ)).verts ↔ _
  rw [mem_directSum_verts_iff, Subsingleton.elim (Classical.decEq (FinHypergraph V M loops))
    inferInstance]
  simp [Finset.mem_image]

@[simp, grind =] lemma mem_indexedDirectSum_edges_iff {m : ℕ}
    {X : Fin m → FinHypergraph V M loops} {e : TaggedEdge V M loops} :
    e ∈ (indexedDirectSum X).edges ↔ ∃ i : Fin m, e ∈ (X i).edges := by
  classical
  change e ∈ (directSum (@Finset.image (Fin m) (FinHypergraph V M loops) (Classical.decEq _)
    X Finset.univ)).edges ↔ _
  rw [mem_directSum_edges_iff, Subsingleton.elim (Classical.decEq (FinHypergraph V M loops))
    inferInstance]
  simp [Finset.mem_image]

@[simp] theorem indexedDirectSum_zero (X : Fin 0 → FinHypergraph V M loops) :
    indexedDirectSum X = null := by ext <;> simp

/-- Every hypergraph equals the direct sum of its connected components: `X = ⨁ 𝒞(X)`. -/
theorem eq_directSum_components (X : FinHypergraph V M loops) : X = directSum X.components := by
  apply FinHypergraph.ext
  · ext v; rw [mem_directSum_verts_iff]
    exact ⟨fun hv ↦ ⟨X.componentOf v, componentOf_mem_components hv,
      mem_componentOf_verts_iff.mpr (VertConnected.refl hv)⟩,
      fun ⟨_, hC, hv⟩ ↦ (mem_components_isStrongSub hC).1 hv⟩
  · ext e; rw [mem_directSum_edges_iff]
    refine ⟨fun he ↦ ?_, fun ⟨_, hC, he⟩ ↦ (mem_components_isStrongSub hC).2 he⟩
    obtain ⟨u, hu⟩ := e.verts_nonempty
    exact ⟨X.componentOf u, componentOf_mem_components (X.edge_subset e he hu),
      mem_componentOf_edges_iff.mpr ⟨he, fun w hw ↦ VertConnected.of_mem_edges he hu hw⟩⟩

theorem eq_of_components_eq {X Y : FinHypergraph V M loops} (h : X.components = Y.components) :
    X = Y := by rw [eq_directSum_components X, eq_directSum_components Y, h]

private def walk_in_directSum_mem {ℱ : Finset (FinHypergraph V M loops)}
    (hpair : (ℱ : Set (FinHypergraph V M loops)).Pairwise VertDisjoint)
    {X : FinHypergraph V M loops} (hX : X ∈ ℱ) {u v : V} (hu : u ∈ X.verts)
    (w : (directSum ℱ).Walk u v) : X.Walk u v :=
  match w with
  | .nil _ => Walk.nil hu
  | @Walk.cons _ _ _ _ a b _ e he ha hb p =>
    have heX : e ∈ X.edges := by
      rcases mem_directSum_edges_iff.mp he with ⟨Y, hY, heY⟩
      by_cases hXY : X = Y
      · exact hXY ▸ heY
      · exact False.elim (Finset.disjoint_left.mp (hpair hX hY hXY) hu (Y.edge_subset e heY ha))
    Walk.cons e heX ha hb (walk_in_directSum_mem hpair hX (X.edge_subset e heX hb) p)

private lemma componentOf_directSum_eq {ℱ : Finset (FinHypergraph V M loops)}
    (hpair : (ℱ : Set (FinHypergraph V M loops)).Pairwise VertDisjoint)
    {X : FinHypergraph V M loops} (hX : X ∈ ℱ) {u : V} (hu : u ∈ X.verts) :
    (directSum ℱ).componentOf u = X.componentOf u := by
  have hconn : ∀ v : V, (directSum ℱ).VertConnected u v ↔ X.VertConnected u v := fun v ↦
    ⟨fun ⟨w, _⟩ ↦ vertConnected_iff_exists_walk.mpr ⟨walk_in_directSum_mem hpair hX hu w⟩,
      fun h ↦ h.ofStrongSub (isStrongSub_directSum hX)⟩
  apply FinHypergraph.ext
  · ext v; simp only [mem_componentOf_verts_iff, hconn]
  · ext e; simp only [mem_componentOf_edges_iff]
    refine ⟨fun ⟨he, hw⟩ ↦ ?_, fun ⟨he, hw⟩ ↦
      ⟨(isStrongSub_directSum hX).2 he, fun a ha ↦ (hconn a).mpr (hw a ha)⟩⟩
    rcases mem_directSum_edges_iff.mp he with ⟨Y, hY, heY⟩
    obtain ⟨a, ha⟩ := e.verts_nonempty
    have hXY : X = Y := by
      by_contra hne
      exact Finset.disjoint_left.mp (hpair hX hY hne) ((hconn a).mp (hw a ha)).mem_right
        (Y.edge_subset e heY ha)
    subst hXY; exact ⟨heY, fun b hb ↦ (hconn b).mp (hw b hb)⟩

@[simp, grind =] theorem mem_components_directSum_iff {ℱ : Finset (FinHypergraph V M loops)}
    (hpair : (ℱ : Set (FinHypergraph V M loops)).Pairwise VertDisjoint)
    {C : FinHypergraph V M loops} :
    C ∈ (directSum ℱ).components ↔ ∃ X ∈ ℱ, C ∈ X.components := by
  classical
  change C ∈ @Finset.image V (FinHypergraph V M loops) (Classical.decEq _)
    (directSum ℱ).componentOf (directSum ℱ).verts ↔ _
  rw [Subsingleton.elim (Classical.decEq (FinHypergraph V M loops)) inferInstance, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases mem_directSum_verts_iff.mp hu with ⟨X, hX, huX⟩
    exact ⟨X, hX, (componentOf_directSum_eq hpair hX huX) ▸ componentOf_mem_components huX⟩
  · rintro ⟨X, hX, hC⟩
    obtain ⟨u, hu⟩ := (mem_components_isConnected hC).nonempty_verts
    have huX : u ∈ X.verts := (mem_components_isStrongSub hC).1 hu
    exact ⟨u, (isStrongSub_directSum hX).1 huX, (componentOf_directSum_eq hpair hX huX).trans
      (eq_componentOf_of_isComponent (mem_components_iff.mp hC) hu).symm⟩

theorem components_directSum [DecidableEq (FinHypergraph V M loops)]
    {ℱ : Finset (FinHypergraph V M loops)}
    (hpair : (ℱ : Set (FinHypergraph V M loops)).Pairwise VertDisjoint) :
    (directSum ℱ).components = ℱ.biUnion components := by
  ext C; rw [Finset.mem_biUnion, mem_components_directSum_iff hpair]

@[grind =] theorem mem_components_union_of_vertDisjoint {X Y : FinHypergraph V M loops}
    (hdisj : X.VertDisjoint Y) {C : FinHypergraph V M loops} :
    C ∈ (X.union Y).components ↔ C ∈ X.components ∨ C ∈ Y.components := by
  classical
  rw [← oplus_eq_union, oplus_eq_directSum_pair, mem_components_directSum_iff]
  · simp [Finset.mem_insert, Finset.mem_singleton]
  · intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
      first | exact absurd rfl hne | exact hdisj | exact hdisj.symm

theorem components_union_of_vertDisjoint [DecidableEq (FinHypergraph V M loops)]
    {X Y : FinHypergraph V M loops} (hdisj : X.VertDisjoint Y) :
    (X.union Y).components = X.components ∪ Y.components := by
  ext C; rw [Finset.mem_union, mem_components_union_of_vertDisjoint hdisj]

theorem components_directSum_of_connected {ℱ : Finset (FinHypergraph V M loops)}
    (hpair : (ℱ : Set (FinHypergraph V M loops)).Pairwise VertDisjoint)
    (hconn : ∀ X ∈ ℱ, X.IsConnected) : (directSum ℱ).components = ℱ := by
  ext C; rw [mem_components_directSum_iff hpair]
  exact ⟨fun ⟨X, hX, hC⟩ ↦ by
    rw [(hconn X hX).components_eq_singleton, Finset.mem_singleton] at hC; exact hC ▸ hX,
    fun hC ↦ ⟨C, hC, by
      rw [(hconn C hC).components_eq_singleton]; exact Finset.mem_singleton_self C⟩⟩

theorem components_directSum_of_subset_components {X : FinHypergraph V M loops}
    {ℱ : Finset (FinHypergraph V M loops)} (hsub : ℱ ⊆ X.components) :
    (directSum ℱ).components = ℱ :=
  components_directSum_of_connected
    (X.components_pairwise_vertDisjoint.mono (Finset.coe_subset.mpr hsub))
    fun _ hC ↦ mem_components_isConnected (hsub hC)

theorem components_indexedDirectSum [DecidableEq (FinHypergraph V M loops)] {m : ℕ}
    {X : Fin m → FinHypergraph V M loops}
    (hpair : Pairwise fun i j ↦ (X i).VertDisjoint (X j)) :
    (indexedDirectSum X).components = Finset.univ.biUnion fun i ↦ (X i).components := by
  classical
  have himg : indexedDirectSum X = directSum (Finset.univ.image X) := by
    change directSum (@Finset.image (Fin m) _ (Classical.decEq _) X Finset.univ) = _
    rw [Subsingleton.elim (Classical.decEq (FinHypergraph V M loops)) inferInstance]
  rw [himg, components_directSum]
  · ext C; simp [Finset.mem_biUnion, Finset.mem_image]
  · rintro A hA B hB hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨j, -, rfl⟩
    exact hpair fun hij ↦ hne (congrArg X hij)

theorem isStrongSub_of_components_subset {X Y : FinHypergraph V M loops}
    (h : X.components ⊆ Y.components) : X.IsStrongSub Y := by
  rw [eq_directSum_components X, eq_directSum_components Y]; exact directSum_mono h

theorem components_subset_iff_exists_subset_components {X Y : FinHypergraph V M loops} :
    X.components ⊆ Y.components ↔ ∃ ℱ ⊆ Y.components, X = directSum ℱ :=
  ⟨fun h ↦ ⟨X.components, h, eq_directSum_components X⟩,
    fun ⟨_, hℱ, hX⟩ ↦ hX ▸ (components_directSum_of_subset_components hℱ).symm ▸ hℱ⟩

theorem CompDisjoint.vertDisjoint_of_components_subset {X Y Z : FinHypergraph V M loops}
    (hcomp : X.CompDisjoint Y) (hX : X.components ⊆ Z.components)
    (hY : Y.components ⊆ Z.components) : X.VertDisjoint Y := by
  rw [vertDisjoint_iff, Finset.disjoint_left]
  intro v hvX hvY
  rw [eq_directSum_components X, mem_directSum_verts_iff] at hvX
  rw [eq_directSum_components Y, mem_directSum_verts_iff] at hvY
  rcases hvX with ⟨C₁, hC₁X, hv₁⟩; rcases hvY with ⟨C₂, hC₂Y, hv₂⟩
  exact Finset.disjoint_left.mp (Z.components_pairwise_vertDisjoint (hX hC₁X) (hY hC₂Y)
    fun h ↦ Finset.disjoint_left.mp hcomp hC₁X (h ▸ hC₂Y)) hv₁ hv₂

/-- The *direct difference* `X ⊖ Z := ⨁ (𝒞(X) \ 𝒞(Z))`. -/
noncomputable def directDiff (X Z : FinHypergraph V M loops) : FinHypergraph V M loops :=
  let _ := Classical.decEq (FinHypergraph V M loops)
  directSum (X.components \ Z.components)

@[simp, grind =] theorem mem_directDiff_components_iff {C X Z : FinHypergraph V M loops} :
    C ∈ (X.directDiff Z).components ↔ C ∈ X.components ∧ C ∉ Z.components := by
  classical
  dsimp [directDiff]
  rw [Subsingleton.elim (Classical.decEq (FinHypergraph V M loops)) inferInstance,
    components_directSum_of_subset_components Finset.sdiff_subset, Finset.mem_sdiff]

theorem components_directDiff [DecidableEq (FinHypergraph V M loops)]
    (X Z : FinHypergraph V M loops) :
    (X.directDiff Z).components = X.components \ Z.components := by
  ext C; rw [Finset.mem_sdiff, mem_directDiff_components_iff]

theorem directDiff_isStrongSub (X Z : FinHypergraph V M loops) :
    (X.directDiff Z).IsStrongSub X :=
  isStrongSub_of_components_subset fun _ hC ↦ (mem_directDiff_components_iff.mp hC).1

theorem directDiff_vertDisjoint_of_components_subset {X Z : FinHypergraph V M loops}
    (hZ : Z.components ⊆ X.components) : (X.directDiff Z).VertDisjoint Z :=
  CompDisjoint.vertDisjoint_of_components_subset
    (by simp [CompDisjoint, Finset.disjoint_left])
    (fun _ hC ↦ (mem_directDiff_components_iff.mp hC).1) hZ

@[simp] theorem directDiff_null (X : FinHypergraph V M loops) : X.directDiff null = X := by
  apply eq_of_components_eq; ext C; simp
@[simp] theorem null_directDiff (Z : FinHypergraph V M loops) :
    (null : FinHypergraph V M loops).directDiff Z = null := by
  apply eq_of_components_eq; ext C; simp
@[simp] theorem directDiff_self (X : FinHypergraph V M loops) : X.directDiff X = null := by
  apply eq_of_components_eq; ext C; simp

theorem components_subset_iff_exists_disjoint_union {X Y : FinHypergraph V M loops} :
    X.components ⊆ Y.components ↔ ∃ W, X.VertDisjoint W ∧ Y = X.union W := by
  constructor
  · intro h
    refine ⟨Y.directDiff X, (directDiff_vertDisjoint_of_components_subset h).symm, ?_⟩
    apply eq_of_components_eq; ext C
    rw [mem_components_union_of_vertDisjoint (directDiff_vertDisjoint_of_components_subset h).symm,
      mem_directDiff_components_iff]
    exact ⟨fun hC ↦ by by_cases hCX : C ∈ X.components <;> tauto,
      fun hC ↦ hC.elim (fun hCX ↦ h hCX) And.left⟩
  · rintro ⟨W, hdisj, rfl⟩ C hCX
    exact (mem_components_union_of_vertDisjoint hdisj).mpr (Or.inl hCX)

/-- Specification of direct difference: if `Y` and `Z` are vertex disjoint and `X = Y ∪ Z`, then
`X ⊖ Z = Y` and `𝒞(Z) ⊆ 𝒞(X)`. -/
theorem directDiff_spec {X Y Z : FinHypergraph V M loops} (hdisj : Y.VertDisjoint Z)
    (hX : X = Y.union Z) : X.directDiff Z = Y ∧ Z.components ⊆ X.components := by
  have hcomp : ∀ C, C ∈ X.components ↔ C ∈ Y.components ∨ C ∈ Z.components := fun C ↦ by
    rw [hX, mem_components_union_of_vertDisjoint hdisj]
  refine ⟨?_, fun C hCZ ↦ (hcomp C).mpr (Or.inr hCZ)⟩
  apply eq_of_components_eq; ext C; rw [mem_directDiff_components_iff, hcomp C]
  have hdisjC := hdisj.compDisjoint; rw [compDisjoint_iff, Finset.disjoint_left] at hdisjC
  exact ⟨fun ⟨hC, hn⟩ ↦ hC.resolve_right hn, fun hCY ↦ ⟨Or.inl hCY, fun hCZ ↦ hdisjC hCY hCZ⟩⟩

/-- If `Y` and `Z` are vertex disjoint and `X = Y ⊕ Z`, then `X = (X ⊖ Z) ⊕ Z`. -/
theorem directDiff_add_cancel {X Y Z : FinHypergraph V M loops} (hdisj : Y.VertDisjoint Z)
    (hX : X = Y.oplus Z) : X = (X.directDiff Z).oplus Z := by
  rw [(directDiff_spec hdisj hX).1, ← hX]

/-- If `𝒞(Z) ⊆ 𝒞(X)`, then `(X ⊖ Z) ⊕ Z = X`. -/
theorem directDiff_oplus_cancel_of_components_subset {X Z : FinHypergraph V M loops}
    (hZ : Z.components ⊆ X.components) : (X.directDiff Z).oplus Z = X := by
  apply eq_of_components_eq; ext C
  rw [oplus_eq_union, mem_components_union_of_vertDisjoint
    (directDiff_vertDisjoint_of_components_subset hZ), mem_directDiff_components_iff]
  exact ⟨fun h ↦ h.elim And.left fun hCZ ↦ hZ hCZ,
    fun hCX ↦ by by_cases hCZ : C ∈ Z.components <;> tauto⟩

/-- If `Y` and `Z` are vertex disjoint, then `Y = (Y ⊕ Z) ⊖ Z`. -/
theorem add_directDiff_cancel {Y Z : FinHypergraph V M loops} (hdisj : Y.VertDisjoint Z) :
    Y = (Y.oplus Z).directDiff Z := (directDiff_spec hdisj rfl).1.symm

/-- Direct difference commutes unconditionally: `(X ⊖ Y) ⊖ Z = (X ⊖ Z) ⊖ Y`. -/
theorem directDiff_comm (X Y Z : FinHypergraph V M loops) :
    (X.directDiff Y).directDiff Z = (X.directDiff Z).directDiff Y := by
  apply eq_of_components_eq; ext C; simp only [mem_directDiff_components_iff]; tauto

/-- If `Y` is vertex disjoint with both `X` and `Z`, then `(X ⊕ Y) ⊖ Z = (X ⊖ Z) ⊕ Y`. -/
theorem directSum_directDiff_comm {X Y Z : FinHypergraph V M loops} (hYX : Y.VertDisjoint X)
    (hYZ : Y.VertDisjoint Z) :
    (X.oplus Y).directDiff Z = (X.directDiff Z).oplus Y := by
  apply eq_of_components_eq
  have hY_diff : (X.directDiff Z).VertDisjoint Y := hYX.symm.mono_left (directDiff_isStrongSub X Z)
  ext C
  rw [mem_directDiff_components_iff, oplus_eq_union,
    mem_components_union_of_vertDisjoint hYX.symm, oplus_eq_union,
    mem_components_union_of_vertDisjoint hY_diff, mem_directDiff_components_iff]
  have hdisjYZ := hYZ.compDisjoint; rw [compDisjoint_iff, Finset.disjoint_left] at hdisjYZ
  exact ⟨fun ⟨hC, hnZ⟩ ↦ hC.elim (fun hCX ↦ Or.inl ⟨hCX, hnZ⟩) Or.inr,
    fun hC ↦ hC.elim (fun ⟨hCX, hnZ⟩ ↦ ⟨Or.inl hCX, hnZ⟩)
      fun hCY ↦ ⟨Or.inr hCY, fun hCZ ↦ hdisjYZ hCY hCZ⟩⟩

end DirectSumAndDiff

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `FinHypergraph` witnesses on `Fin 3` and `Fin 4` exercising loop policies, parallel
edges, strong vs induced subhypergraphs, `CompDisjoint` vs `VertDisjoint`, connectivity, and
`directSum`/`directDiff`. -/
theorem exists_nontrivial_hypergraph_witnesses :
    (∃ e : TaggedEdge (Fin 3) Unit true, e.verts = {0}) ∧
      (¬ ∃ e : TaggedEdge (Fin 3) Unit false, e.verts = {0}) ∧
      (∃ X : FinHypergraph (Fin 3) (Fin 2) false,
        X.edges.card = 2 ∧ E(X.toSimpleHypergraph).ncard = 1) ∧
      (∃ X Y : FinHypergraph (Fin 3) Unit false,
        X.IsStrongSub Y ∧ ¬ X.IsInducedSub Y ∧ ¬ X.components ⊆ Y.components) ∧
      (∃ X Y : FinHypergraph (Fin 3) Unit false, X.CompDisjoint Y ∧ ¬ X.VertDisjoint Y) ∧
      (∃ C₁ C₂ : FinHypergraph (Fin 4) Unit false,
        C₁.IsConnected ∧ C₂.IsConnected ∧ C₁.VertDisjoint C₂ ∧
          ¬ (C₁.oplus C₂).IsConnected ∧
          (∀ C, C ∈ (C₁.oplus C₂).components ↔ C = C₁ ∨ C = C₂) ∧
          (C₁.oplus C₂).directDiff C₂ = C₁) := by
  classical
  let eLoop : TaggedEdge (Fin 3) Unit true := ⟨{0}, (), by decide⟩
  let e01a : TaggedEdge (Fin 3) (Fin 2) false := ⟨{0, 1}, 0, by decide⟩
  let e01b : TaggedEdge (Fin 3) (Fin 2) false := ⟨{0, 1}, 1, by decide⟩
  let Xpar : FinHypergraph (Fin 3) (Fin 2) false :=
    ⟨{0, 1}, {e01a, e01b}, fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | h
      · exact Finset.Subset.refl _
      · rw [Finset.mem_singleton.mp h]⟩
  have hpar : Xpar.edges.card = 2 ∧ E(Xpar.toSimpleHypergraph).ncard = 1 := by
    have hne : e01a ≠ e01b := fun h ↦ by
      have h01 : (0 : Fin 2) = 1 := congrArg TaggedEdge.label h
      exact absurd h01 (by decide)
    refine ⟨by simp [Xpar, Finset.card_pair hne], ?_⟩
    have himg : E(Xpar.toSimpleHypergraph) = {({0, 1} : Set (Fin 3))} := by
      ext s; simp [FinHypergraph.toSimpleHypergraph_edgeSet, Xpar, e01a, e01b]
    rw [himg, Set.ncard_singleton]
  let e01 : TaggedEdge (Fin 3) Unit false := ⟨{0, 1}, (), by decide⟩
  let e02 : TaggedEdge (Fin 3) Unit false := ⟨{0, 2}, (), by decide⟩
  let Xiso : FinHypergraph (Fin 3) Unit false :=
    ⟨{0, 1}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  let Yedge : FinHypergraph (Fin 3) Unit false :=
    ⟨{0, 1}, {e01}, fun e he ↦ by rw [Finset.mem_singleton.mp he]⟩
  let Zedge : FinHypergraph (Fin 3) Unit false :=
    ⟨{0, 2}, {e02}, fun e he ↦ by rw [Finset.mem_singleton.mp he]⟩
  have hYconn : Yedge.IsConnected :=
    ⟨by simp [FinHypergraph.null_iff, Yedge], fun u hu v hv ↦
      FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self e01)
        (by simpa [Yedge, e01] using hu) (by simpa [Yedge, e01] using hv)⟩
  have hZconn : Zedge.IsConnected :=
    ⟨by simp [FinHypergraph.null_iff, Zedge], fun u hu v hv ↦
      FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self e02)
        (by simpa [Zedge, e02] using hu) (by simpa [Zedge, e02] using hv)⟩
  have hNotInd : ¬ Xiso.IsInducedSub Yedge := fun h ↦
    Finset.notMem_empty _ ((FinHypergraph.isInducedSub_iff_forall.mp h).2 e01
      (Finset.mem_singleton_self e01) (by decide))
  have hNotCompSub : ¬ Xiso.components ⊆ Yedge.components := fun hsub ↦ by
    have hC0 : Xiso.componentOf 0 ∈ Yedge.components :=
      hsub (FinHypergraph.componentOf_mem_components (by decide : (0 : Fin 3) ∈ Xiso.verts))
    rw [hYconn.components_eq_singleton, Finset.mem_singleton] at hC0
    have he01 : e01 ∈ (Xiso.componentOf 0).edges := by
      rw [hC0]; exact Finset.mem_singleton_self e01
    exact Finset.notMem_empty _ (FinHypergraph.mem_componentOf_edges_iff.mp he01).1
  have hCompDisj : Yedge.CompDisjoint Zedge := by
    rw [FinHypergraph.compDisjoint_iff, hYconn.components_eq_singleton,
      hZconn.components_eq_singleton, Finset.disjoint_singleton]
    intro hEq
    have h1 : (1 : Fin 3) ∈ Zedge.verts := hEq ▸ (by decide : (1 : Fin 3) ∈ Yedge.verts)
    revert h1; decide
  let eA : TaggedEdge (Fin 4) Unit false := ⟨{0, 1}, (), by decide⟩
  let eB : TaggedEdge (Fin 4) Unit false := ⟨{2, 3}, (), by decide⟩
  let C₁ : FinHypergraph (Fin 4) Unit false :=
    ⟨{0, 1}, {eA}, fun e he ↦ by rw [Finset.mem_singleton.mp he]⟩
  let C₂ : FinHypergraph (Fin 4) Unit false :=
    ⟨{2, 3}, {eB}, fun e he ↦ by rw [Finset.mem_singleton.mp he]⟩
  have hC₁ : C₁.IsConnected :=
    ⟨by simp [FinHypergraph.null_iff, C₁], fun u hu v hv ↦
      FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self eA)
        (by simpa [C₁, eA] using hu) (by simpa [C₁, eA] using hv)⟩
  have hC₂ : C₂.IsConnected :=
    ⟨by simp [FinHypergraph.null_iff, C₂], fun u hu v hv ↦
      FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self eB)
        (by simpa [C₂, eB] using hu) (by simpa [C₂, eB] using hv)⟩
  have hDisj : C₁.VertDisjoint C₂ := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have hComps : ∀ C, C ∈ (C₁.oplus C₂).components ↔ C = C₁ ∨ C = C₂ := fun C ↦ by
    rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_components_union_of_vertDisjoint hDisj,
      hC₁.components_eq_singleton, hC₂.components_eq_singleton,
      Finset.mem_singleton, Finset.mem_singleton]
  have hNotConn : ¬ (C₁.oplus C₂).IsConnected := fun hc ↦ by
    have hsing := hc.components_eq_singleton
    have hC₁mem : C₁ ∈ ({C₁.oplus C₂} : Finset _) := by rw [← hsing, hComps]; exact Or.inl rfl
    have h2 : (2 : Fin 4) ∈ C₁.verts :=
      (Finset.mem_singleton.mp hC₁mem).symm ▸ (by simp [C₂])
    revert h2; decide
  refine ⟨⟨eLoop, rfl⟩, fun ⟨e, he⟩ ↦ by have := e.card_ge; rw [he] at this; revert this; decide,
    ⟨Xpar, hpar⟩, ⟨Xiso, Yedge, ⟨Finset.Subset.refl _, Finset.empty_subset _⟩, hNotInd,
    hNotCompSub⟩, ⟨Yedge, Zedge, hCompDisj, by
      rw [FinHypergraph.vertDisjoint_iff, Finset.not_disjoint_iff]
      exact ⟨0, by decide, by decide⟩⟩,
    ⟨C₁, C₂, hC₁, hC₂, hDisj, hNotConn, hComps, (FinHypergraph.add_directDiff_cancel hDisj).symm⟩⟩

end Witnesses

end FinHypergraph

end Carriers

end Papers.arxiv_2309_13641
