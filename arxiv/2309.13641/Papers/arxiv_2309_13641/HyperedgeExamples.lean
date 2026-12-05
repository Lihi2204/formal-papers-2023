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

public import Papers.arxiv_2309_13641.Support
public import PaperLib.Combinatorics.Hypergraph.Quotient

/-!
# Hyperedge Addition and Deletion Hypergraph Transformations

This module formalizes Section 3.2.1 (`main.tex`, lines 549-648) of Sean Trinity Vittadello,
*Transformations on hypergraph families* (`arXiv:2309.13641v1`), under standard Lean axioms.

It develops the hyperedge `ZMod 2`-vector space via `Finset.SymmDiffSpace` and `Set.SymmDiffSpace`,
hyperedge symmetric difference `FinHypergraph.edgeXor`, component-meeting hypergraphs
`FinHypergraph.meetEdgesSet` and `FinHypergraph.meetEdges`, `H`-closedness predicates
(`IsEdgeClosedAdd`, `IsEdgeClosedDel`, `IsEdgeClosed`), the hyperedge addition/deletion
transformation `edgeXorHT` (`prop:HEpt`, including greatestness of `𝒮`), the hyperedge addition
transformation `edgeAddHT` (`prop:HEtadd`, Parts (1) and (2), including its support-reduction
characterization), and a concrete `Fin 4` non-vacuity witness.

## Main declarations

- `Papers.arxiv_2309_13641.HyperedgeSpace`, `FinHyperedgeSpace`,
  `finHyperedgeSpaceSingletonBasis`, `hyperedgeSpaceSingletonBasis`: hyperedge `ZMod 2`-vector
  spaces and singleton bases.
- `Papers.arxiv_2309_13641.FinHypergraph.edgeXor`, `partialEdgeXor`: hyperedge
  addition/deletion operation `X ⊞ H` and partial transformation `π_H`.
- `Papers.arxiv_2309_13641.FinHypergraph.meetEdgesSet`, `FinHypergraph.meetEdges`: meet
  hypergraph `X ∧ H` for arbitrary sets and finite sets of hyperedges.
- `Papers.arxiv_2309_13641.IsEdgeClosedAdd`, `IsEdgeClosedDel`, `IsEdgeClosed`:
  `H`-closedness predicates.
- `Papers.arxiv_2309_13641.edgeXorDist`, `edgeXorMaxSubset`, `edgeXorHT`,
  `edgeXorHT_dist_greatest`: hyperedge addition/deletion hypergraph transformation (`prop:HEpt`).
- `Papers.arxiv_2309_13641.partialEdgeAdd`, `edgeAddDist`, `edgeAddMaxSubset`, `edgeAddHT`,
  `edgeAddHT_eq_supportReduction`: hyperedge addition hypergraph transformation (`prop:HEtadd`).
- `Papers.arxiv_2309_13641.exists_nontrivial_hyperedge_transform_witness`: concrete `Fin 4`
  non-vacuity witness.

## Source correspondence and mathematical notes

- Singletons form a `ZMod 2`-basis unconditionally on the finite-subset hyperedge space
  `FinHyperedgeSpace` (`finHyperedgeSpaceSingletonBasis`), and on the full power-set hyperedge
  space `HyperedgeSpace` when `V` and `M` are finite (`hyperedgeSpaceSingletonBasis`; see
  `README.md#formalization-notes` and `Errata.lean` for infinite label types).
-/

public section

namespace Papers.arxiv_2309_13641

open scoped Finset symmDiff

/-! ### Hyperedge Space (`main.tex`, lines 552-554) -/

section HyperedgeSpace

/-- The hyperedge space `ℰ := ℘(E(𝒳))` over `ZMod 2` with symmetric difference as addition. -/
abbrev HyperedgeSpace (V M : Type*) (loops : Bool) : Type _ :=
  Set.SymmDiffSpace (TaggedEdge V M loops)

/-- The finite hyperedge space of finite subsets of `TaggedEdge V M loops` over `ZMod 2`. -/
abbrev FinHyperedgeSpace (V M : Type*) (loops : Bool) : Type _ :=
  Finset.SymmDiffSpace (TaggedEdge V M loops)

/-- Unconditional `ZMod 2`-basis of singleton hyperedge sets in `FinHyperedgeSpace V M loops`. -/
noncomputable def finHyperedgeSpaceSingletonBasis (V M : Type*) (loops : Bool) :
    Module.Basis (TaggedEdge V M loops) (ZMod 2) (FinHyperedgeSpace V M loops) :=
  Finset.SymmDiffSpace.singletonBasis _

lemma finHyperedgeSpaceSingletonBasis_def (V M : Type*) (loops : Bool) :
    finHyperedgeSpaceSingletonBasis V M loops = Finset.SymmDiffSpace.singletonBasis _ := by rfl

@[simp, grind =] theorem finHyperedgeSpaceSingletonBasis_apply {V M : Type*} {loops : Bool}
    (e : TaggedEdge V M loops) : finHyperedgeSpaceSingletonBasis V M loops e = ⟨{e}⟩ := by
  rw [finHyperedgeSpaceSingletonBasis_def]
  exact Finset.SymmDiffSpace.singletonBasis_apply e

@[simp] theorem finHyperedgeSpaceSingletonBasis_repr {V M : Type*} {loops : Bool}
    (x : FinHyperedgeSpace V M loops) (e : TaggedEdge V M loops) :
    (finHyperedgeSpaceSingletonBasis V M loops).repr x e = x.toFinsupp e := by rfl

/-- When both `V` and `M` are finite, `TaggedEdge V M loops` is finite. -/
theorem taggedEdge_finite (V M : Type*) (loops : Bool) [Finite V] [Finite M] :
    Finite (TaggedEdge V M loops) := by
  have _ : Finite (Finset V) := inferInstance
  exact Finite.of_injective (fun e : TaggedEdge V M loops ↦ (e.verts, e.label))
    fun _ _ h ↦ let ⟨hv, hl⟩ := Prod.ext_iff.mp h; TaggedEdge.ext hv hl

/-- Under `[Finite V] [Finite M]`, singletons form a `ZMod 2`-basis of `HyperedgeSpace`. -/
noncomputable def hyperedgeSpaceSingletonBasis (V M : Type*) (loops : Bool)
    [Finite V] [Finite M] :
    Module.Basis (TaggedEdge V M loops) (ZMod 2) (HyperedgeSpace V M loops) :=
  @Set.SymmDiffSpace.singletonBasis (TaggedEdge V M loops) (taggedEdge_finite V M loops)

lemma hyperedgeSpaceSingletonBasis_def (V M : Type*) (loops : Bool) [Finite V] [Finite M] :
    hyperedgeSpaceSingletonBasis V M loops =
      @Set.SymmDiffSpace.singletonBasis (TaggedEdge V M loops) (taggedEdge_finite V M loops) := by
  rfl

@[simp, grind =] theorem hyperedgeSpaceSingletonBasis_apply {V M : Type*} {loops : Bool}
    [Finite V] [Finite M] (e : TaggedEdge V M loops) :
    hyperedgeSpaceSingletonBasis V M loops e = ⟨{e}⟩ := by
  rw [hyperedgeSpaceSingletonBasis_def]
  exact @Set.SymmDiffSpace.singletonBasis_apply (TaggedEdge V M loops)
    (taggedEdge_finite V M loops) e

@[simp] theorem hyperedgeSpaceSingletonBasis_repr {V M : Type*} {loops : Bool}
    [Finite V] [Finite M] (x : HyperedgeSpace V M loops) (e : TaggedEdge V M loops) :
    (hyperedgeSpaceSingletonBasis V M loops).repr x e =
      Set.SymmDiffSpace.toFunLinearEquiv (TaggedEdge V M loops) x e := by rfl

end HyperedgeSpace

/-! ### `X ⊞ H` and `π_H` (`main.tex`, lines 556-570) -/

section EdgeXorAndPartial

variable {V M : Type*} {loops : Bool}

namespace FinHypergraph

/-- Hyperedge symmetric-difference modification `X ⊞ H` of `X` by `H` with `⋃ H ⊆ V(X)`. -/
noncomputable def edgeXor (X : FinHypergraph V M loops) (H : Finset (TaggedEdge V M loops))
    (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) : FinHypergraph V M loops where
  verts := X.verts
  edges :=
    let _ := Classical.decEq (TaggedEdge V M loops)
    X.edges ∆ H
  edge_subset e he := by
    classical
    rw [Subsingleton.elim (Classical.decEq (TaggedEdge V M loops)) inferInstance] at he
    exact (Finset.mem_symmDiff.mp he).elim (fun h ↦ X.edge_subset e h.1) fun h ↦ hsub e h.1

lemma edgeXor_def (X : FinHypergraph V M loops) (H : Finset (TaggedEdge V M loops))
    (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    X.edgeXor H hsub =
      { verts := X.verts
        edges :=
          let _ := Classical.decEq (TaggedEdge V M loops)
          X.edges ∆ H
        edge_subset := fun e he ↦ by
          classical
          rw [Subsingleton.elim (Classical.decEq (TaggedEdge V M loops)) inferInstance] at he
          exact (Finset.mem_symmDiff.mp he).elim
            (fun h ↦ X.edge_subset e h.1) fun h ↦ hsub e h.1 } := by rfl

@[simp, grind =] theorem edgeXor_verts (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (X.edgeXor H hsub).verts = X.verts := by rfl

@[simp, grind =] theorem edgeXor_edges [DecidableEq (TaggedEdge V M loops)]
    (X : FinHypergraph V M loops) (H : Finset (TaggedEdge V M loops))
    (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (X.edgeXor H hsub).edges = X.edges ∆ H := by
  classical
  change (let _ := Classical.decEq (TaggedEdge V M loops); X.edges ∆ H) = X.edges ∆ H
  rw [Subsingleton.elim (Classical.decEq (TaggedEdge V M loops)) inferInstance]

@[simp, grind =] theorem mem_edgeXor_edges_iff {X : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} {hsub : ∀ e ∈ H, e.verts ⊆ X.verts}
    {e : TaggedEdge V M loops} :
    e ∈ (X.edgeXor H hsub).edges ↔ (e ∈ X.edges ∧ e ∉ H) ∨ (e ∈ H ∧ e ∉ X.edges) := by
  classical
  rw [edgeXor_edges, Finset.mem_symmDiff]

theorem edgeXor_edges_eq_sdiff_union_sdiff [DecidableEq (TaggedEdge V M loops)]
    (X : FinHypergraph V M loops) (H : Finset (TaggedEdge V M loops))
    (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (X.edgeXor H hsub).edges = (X.edges \ H) ∪ (H \ X.edges) := by
  rw [edgeXor_edges, Finset.symmDiff_def]

theorem edgeXor_edges_eq_union_of_disjoint [DecidableEq (TaggedEdge V M loops)]
    (X : FinHypergraph V M loops) (H : Finset (TaggedEdge V M loops))
    (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) (hdisj : Disjoint H X.edges) :
    (X.edgeXor H hsub).edges = X.edges ∪ H := by
  ext e; rw [mem_edgeXor_edges_iff, Finset.mem_union]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) fun h2 ↦ Or.inr h2.1, fun h ↦ h.elim
    (fun heX ↦ Or.inl ⟨heX, Finset.disjoint_right.mp hdisj heX⟩)
    fun heH ↦ Or.inr ⟨heH, Finset.disjoint_left.mp hdisj heH⟩⟩

@[simp] theorem edgeXor_empty (X : FinHypergraph V M loops)
    (hsub : ∀ e ∈ (∅ : Finset (TaggedEdge V M loops)), e.verts ⊆ X.verts) :
    X.edgeXor ∅ hsub = X := by ext <;> simp

theorem edgeXor_edgeXor_cancel (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (X.edgeXor H hsub).edgeXor H (fun e he ↦ by rw [edgeXor_verts]; exact hsub e he) = X := by
  ext v <;> [simp; (simp only [mem_edgeXor_edges_iff]; tauto)]

/-- Bridge between `FinHypergraph.edgeXor` and addition in `FinHyperedgeSpace`. -/
theorem toFinHyperedgeSpace_edgeXor (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (⟨(X.edgeXor H hsub).edges⟩ : FinHyperedgeSpace V M loops) = ⟨X.edges⟩ + ⟨H⟩ := by
  ext e; simp only [Finset.SymmDiffSpace.mem_toFinset_add, mem_edgeXor_edges_iff]

/-- Bridge between `FinHypergraph.edgeXor` and addition in `HyperedgeSpace`. -/
theorem toHyperedgeSpace_edgeXor (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (⟨((X.edgeXor H hsub).edges : Set _)⟩ : HyperedgeSpace V M loops) =
      ⟨(X.edges : Set _)⟩ + ⟨(H : Set _)⟩ := by
  ext e
  simp only [Set.SymmDiffSpace.toSet_add, Set.mem_symmDiff, Finset.mem_coe, mem_edgeXor_edges_iff]

/-- When `Y.VertDisjoint S` and `⋃ H ⊆ V(S)`, `(Y ⊕ S) ⊞ H = Y ⊕ (S ⊞ H)`. -/
theorem oplus_edgeXor_right {Y S : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hdisj : Y.VertDisjoint S)
    (hsubS : ∀ e ∈ H, e.verts ⊆ S.verts)
    (hsubYS : ∀ e ∈ H, e.verts ⊆ (Y.oplus S).verts) :
    (Y.oplus S).edgeXor H hsubYS = Y.oplus (S.edgeXor H hsubS) := by
  apply FinHypergraph.ext
  · ext v; simp [oplus_eq_union]
  · ext e; simp only [mem_edgeXor_edges_iff, oplus_eq_union, mem_union_edges_iff]
    have hdisjYE : Disjoint Y.edges H := Finset.disjoint_left.mpr fun e' heY heH ↦ by
      obtain ⟨v, hv⟩ := e'.verts_nonempty
      exact Finset.disjoint_left.mp hdisj (Y.edge_subset e' heY hv) (hsubS e' heH hv)
    refine ⟨?_, ?_⟩
    · rintro (⟨heY | heS, hnH⟩ | ⟨heH, hnot⟩)
      · exact Or.inl heY
      · exact Or.inr (Or.inl ⟨heS, hnH⟩)
      · exact Or.inr (Or.inr ⟨heH, fun heS ↦ hnot (Or.inr heS)⟩)
    · rintro (heY | (⟨heS, hnH⟩ | ⟨heH, hnS⟩))
      · exact Or.inl ⟨Or.inl heY, Finset.disjoint_left.mp hdisjYE heY⟩
      · exact Or.inl ⟨Or.inr heS, hnH⟩
      · exact Or.inr ⟨heH, fun h ↦ h.elim (fun heY ↦ Finset.disjoint_left.mp hdisjYE heY heH) hnS⟩

/-- Symmetric version of `oplus_edgeXor_right` when `⋃ H ⊆ V(Y)`. -/
theorem oplus_edgeXor_left {Y S : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hdisj : Y.VertDisjoint S)
    (hsubY : ∀ e ∈ H, e.verts ⊆ Y.verts)
    (hsubYS : ∀ e ∈ H, e.verts ⊆ (Y.oplus S).verts) :
    (Y.oplus S).edgeXor H hsubYS = (Y.edgeXor H hsubY).oplus S := by
  have hsubSY : ∀ e ∈ H, e.verts ⊆ (S.oplus Y).verts := fun e he v hv ↦ by
    rw [oplus_eq_union, mem_union_verts_iff]; exact Or.inr (hsubY e he hv)
  have hcomm : Y.oplus S = S.oplus Y := union_comm Y S
  have heq : (Y.oplus S).edgeXor H hsubYS = (S.oplus Y).edgeXor H hsubSY := by
    ext v <;> [rw [edgeXor_verts, edgeXor_verts, hcomm]; simp only [mem_edgeXor_edges_iff, hcomm]]
  rw [heq, oplus_edgeXor_right hdisj.symm hsubY hsubSY]
  exact union_comm S (Y.edgeXor H hsubY)

end FinHypergraph

/-- The hyperedge addition/deletion partial transformation `π_H : 𝔛 → FinHypergraph V M loops`
(`main.tex`, lines 560-570). -/
noncomputable def partialEdgeXor (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : PartialTransform V M loops where
  dom := 𝔛
  toFun X :=
    let _ := Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.1.verts)
    if hsub : ∀ e ∈ H, e.verts ⊆ X.1.verts then X.1.edgeXor H hsub else X.1

lemma partialEdgeXor_def (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    partialEdgeXor H 𝔛 =
      { dom := 𝔛
        toFun := fun X ↦
          let _ := Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.1.verts)
          if hsub : ∀ e ∈ H, e.verts ⊆ X.1.verts then X.1.edgeXor H hsub else X.1 } := by rfl

@[simp, grind =] theorem partialEdgeXor_dom (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : (partialEdgeXor H 𝔛).dom = 𝔛 := by rfl

theorem partialEdgeXor_apply_of_subset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEdgeXor H 𝔛).dom) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (partialEdgeXor H 𝔛).apply X hX = X.edgeXor H hsub := by
  classical
  change (let _ := Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.verts)
    if h : ∀ e ∈ H, e.verts ⊆ X.verts then X.edgeXor H h else X) = X.edgeXor H hsub
  rw [Subsingleton.elim (Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.verts)) inferInstance]
  split_ifs
  rfl

theorem partialEdgeXor_apply_of_not_subset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEdgeXor H 𝔛).dom) (hnotsub : ¬ ∀ e ∈ H, e.verts ⊆ X.verts) :
    (partialEdgeXor H 𝔛).apply X hX = X := by
  classical
  change (let _ := Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.verts)
    if h : ∀ e ∈ H, e.verts ⊆ X.verts then X.edgeXor H h else X) = X
  rw [Subsingleton.elim (Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.verts)) inferInstance]
  split_ifs
  rfl

theorem partialEdgeXor_apply_null {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty)
    (h0 : FinHypergraph.null ∈ (partialEdgeXor H 𝔛).dom) :
    (partialEdgeXor H 𝔛).apply FinHypergraph.null h0 = FinHypergraph.null := by
  apply partialEdgeXor_apply_of_not_subset h0
  intro hsub; obtain ⟨e, he⟩ := hH; obtain ⟨v, hv⟩ := e.verts_nonempty
  exact Finset.notMem_empty v (hsub e he hv)

end EdgeXorAndPartial

/-! ### `X ∧ H`: Meet Hypergraph (`main.tex`, lines 572-574) -/

section MeetEdges

variable {V M : Type*} {loops : Bool}

namespace FinHypergraph

/-- The hypergraph `X ∧ H` formed by the union of connected components of `X` whose vertex sets
meet some hyperedge in `H : Set (TaggedEdge V M loops)`. -/
noncomputable def meetEdgesSet (X : FinHypergraph V M loops)
    (H : Set (TaggedEdge V M loops)) : FinHypergraph V M loops :=
  directSum (@Finset.filter _ (fun C ↦ ∃ e ∈ H, ¬ Disjoint e.verts C.verts)
    (Classical.decPred _) X.components)

lemma meetEdgesSet_def (X : FinHypergraph V M loops) (H : Set (TaggedEdge V M loops)) :
    X.meetEdgesSet H =
      directSum (@Finset.filter _ (fun C ↦ ∃ e ∈ H, ¬ Disjoint e.verts C.verts)
        (Classical.decPred _) X.components) := by rfl

@[simp, grind =] theorem mem_meetEdgesSet_components_iff {X : FinHypergraph V M loops}
    {H : Set (TaggedEdge V M loops)} {C : FinHypergraph V M loops} :
    C ∈ (X.meetEdgesSet H).components ↔
      C ∈ X.components ∧ ∃ e ∈ H, ¬ Disjoint e.verts C.verts := by
  classical
  rw [meetEdgesSet_def,
    components_directSum_of_subset_components (@Finset.filter_subset _ _ _ X.components),
    Subsingleton.elim (Classical.decPred (fun C : FinHypergraph V M loops ↦
      ∃ e ∈ H, ¬ Disjoint e.verts C.verts)) inferInstance,
    Finset.mem_filter]

@[simp] theorem meetEdgesSet_empty (X : FinHypergraph V M loops) :
    X.meetEdgesSet ∅ = null := by
  apply eq_of_components_eq; ext C; simp [mem_meetEdgesSet_components_iff]

@[simp] theorem meetEdgesSet_null (H : Set (TaggedEdge V M loops)) :
    (null : FinHypergraph V M loops).meetEdgesSet H = null := by
  apply eq_of_components_eq; ext C; simp [mem_meetEdgesSet_components_iff]

theorem meetEdgesSet_components_subset (X : FinHypergraph V M loops)
    (H : Set (TaggedEdge V M loops)) : (X.meetEdgesSet H).components ⊆ X.components :=
  fun _ hC ↦ (mem_meetEdgesSet_components_iff.mp hC).1

theorem meetEdgesSet_isStrongSub (X : FinHypergraph V M loops)
    (H : Set (TaggedEdge V M loops)) : (X.meetEdgesSet H).IsStrongSub X :=
  isStrongSub_of_components_subset (X.meetEdgesSet_components_subset H)

@[simp] theorem meetEdgesSet_idemp (X : FinHypergraph V M loops)
    (H : Set (TaggedEdge V M loops)) :
    (X.meetEdgesSet H).meetEdgesSet H = X.meetEdgesSet H := by
  apply eq_of_components_eq; ext C; simp only [mem_meetEdgesSet_components_iff]; tauto

theorem meetEdgesSet_ne_null_of_subset {X : FinHypergraph V M loops}
    {H : Set (TaggedEdge V M loops)} (hH : H.Nonempty) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    X.meetEdgesSet H ≠ null := by
  obtain ⟨e, he⟩ := hH; obtain ⟨v, hv⟩ := e.verts_nonempty
  have hvX : v ∈ X.verts := hsub e he hv
  have hC : X.componentOf v ∈ (X.meetEdgesSet H).components :=
    mem_meetEdgesSet_components_iff.mpr
      ⟨componentOf_mem_components hvX, e, he, Finset.not_disjoint_iff.mpr
        ⟨v, hv, mem_componentOf_verts_iff.mpr (VertConnected.refl hvX)⟩⟩
  intro hnull; rw [hnull, null_components] at hC; exact Finset.notMem_empty _ hC

theorem subset_meetEdgesSet_verts_of_subset {X : FinHypergraph V M loops}
    {H : Set (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    ∀ e ∈ H, e.verts ⊆ (X.meetEdgesSet H).verts := by
  intro e he v hv
  have hvX : v ∈ X.verts := hsub e he hv
  have hvC : v ∈ (X.componentOf v).verts :=
    mem_componentOf_verts_iff.mpr (VertConnected.refl hvX)
  have hC : X.componentOf v ∈ (X.meetEdgesSet H).components :=
    mem_meetEdgesSet_components_iff.mpr
      ⟨componentOf_mem_components hvX, e, he, Finset.not_disjoint_iff.mpr ⟨v, hv, hvC⟩⟩
  rw [eq_directSum_components (X.meetEdgesSet H), mem_directSum_verts_iff]
  exact ⟨X.componentOf v, hC, hvC⟩

theorem meetEdgesSet_eq_of_components_subset {X S : FinHypergraph V M loops}
    {H : Set (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ S.verts)
    (hcomp : S.components ⊆ X.components) :
    X.meetEdgesSet H = S.meetEdgesSet H := by
  apply eq_of_components_eq; ext C; simp only [mem_meetEdgesSet_components_iff]
  refine ⟨fun ⟨hCX, e, he, hndisj⟩ ↦ ⟨?_, e, he, hndisj⟩, fun ⟨hCS, h⟩ ↦ ⟨hcomp hCS, h⟩⟩
  obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.mp hndisj
  have hvS : v ∈ S.verts := hsub e he hve
  rw [eq_directSum_components S, mem_directSum_verts_iff] at hvS
  obtain ⟨C', hC'S, hvC'⟩ := hvS
  exact (mem_components_verts_disjoint_or_eq hCX (hcomp hC'S)).resolve_left
    (Finset.not_disjoint_iff.mpr ⟨v, hvC, hvC'⟩) ▸ hC'S

theorem meetEdgesSet_eq_self_of_components_subset {X S : FinHypergraph V M loops}
    {H : Set (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ S.verts)
    (hcomp : S.components ⊆ X.components) (hmeet : S = S.meetEdgesSet H) :
    X.meetEdgesSet H = S :=
  (meetEdgesSet_eq_of_components_subset hsub hcomp).trans hmeet.symm

/-- Finite-edge-set version of `meetEdgesSet`: `X ∧ H` for `H : Finset (TaggedEdge V M loops)`. -/
noncomputable def meetEdges (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) : FinHypergraph V M loops :=
  X.meetEdgesSet (H : Set (TaggedEdge V M loops))

lemma meetEdges_def (X : FinHypergraph V M loops) (H : Finset (TaggedEdge V M loops)) :
    X.meetEdges H = X.meetEdgesSet (H : Set (TaggedEdge V M loops)) := by rfl

@[simp, grind =] theorem mem_meetEdges_components_iff {X : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} {C : FinHypergraph V M loops} :
    C ∈ (X.meetEdges H).components ↔
      C ∈ X.components ∧ ∃ e ∈ H, ¬ Disjoint e.verts C.verts := by
  simp only [meetEdges_def, mem_meetEdgesSet_components_iff, Finset.mem_coe]

@[simp] theorem meetEdges_empty (X : FinHypergraph V M loops) : X.meetEdges ∅ = null := by
  rw [meetEdges_def, Finset.coe_empty, meetEdgesSet_empty]

@[simp] theorem meetEdges_null (H : Finset (TaggedEdge V M loops)) :
    (null : FinHypergraph V M loops).meetEdges H = null := by
  rw [meetEdges_def]; apply meetEdgesSet_null

theorem meetEdges_components_subset (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) : (X.meetEdges H).components ⊆ X.components := by
  rw [meetEdges_def]; apply meetEdgesSet_components_subset

theorem meetEdges_isStrongSub (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) : (X.meetEdges H).IsStrongSub X := by
  rw [meetEdges_def]; apply meetEdgesSet_isStrongSub

@[simp] theorem meetEdges_idemp (X : FinHypergraph V M loops)
    (H : Finset (TaggedEdge V M loops)) : (X.meetEdges H).meetEdges H = X.meetEdges H := by
  rw [meetEdges_def, meetEdges_def]; apply meetEdgesSet_idemp

theorem meetEdges_ne_null_of_subset {X : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hH : H.Nonempty) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    X.meetEdges H ≠ null := by
  rw [meetEdges_def]; exact meetEdgesSet_ne_null_of_subset (Finset.coe_nonempty.mpr hH) hsub

theorem subset_meetEdges_verts_of_subset {X : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    ∀ e ∈ H, e.verts ⊆ (X.meetEdges H).verts := by
  rw [meetEdges_def]; exact fun e he ↦ subset_meetEdgesSet_verts_of_subset hsub e he

theorem meetEdges_eq_of_components_subset {X S : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ S.verts)
    (hcomp : S.components ⊆ X.components) : X.meetEdges H = S.meetEdges H := by
  rw [meetEdges_def, meetEdges_def]; exact meetEdgesSet_eq_of_components_subset hsub hcomp

theorem meetEdges_eq_self_of_components_subset {X S : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ S.verts)
    (hcomp : S.components ⊆ X.components) (hmeet : S = S.meetEdges H) :
    X.meetEdges H = S := by
  rw [meetEdges_def]; rw [meetEdges_def] at hmeet
  exact meetEdgesSet_eq_self_of_components_subset hsub hcomp hmeet

private lemma mem_edges_of_mem_components_not_disjoint {X C : FinHypergraph V M loops}
    {e : TaggedEdge V M loops} (hCX : C ∈ X.components) (heX : e ∈ X.edges)
    (hndisj : ¬ Disjoint e.verts C.verts) : e ∈ C.edges := by
  obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.mp hndisj
  rw [eq_componentOf_of_isComponent (mem_components_iff.mp hCX) hvC]
  exact mem_componentOf_edges_iff_exists.mpr
    ⟨heX, v, hve, VertConnected.refl (X.edge_subset e heX hve)⟩

/-- Any hyperedge of `X` meeting `S` when `S.components ⊆ X.components` belongs to `S.edges`. -/
theorem mem_edges_of_components_subset_of_not_disjoint {S X : FinHypergraph V M loops}
    (hcomp : S.components ⊆ X.components) {e : TaggedEdge V M loops}
    (heX : e ∈ X.edges) (hndisj : ¬ Disjoint e.verts S.verts) : e ∈ S.edges := by
  obtain ⟨v, hve, hvS⟩ := Finset.not_disjoint_iff.mp hndisj
  rw [eq_directSum_components S, mem_directSum_verts_iff] at hvS
  obtain ⟨C, hCS, hvC⟩ := hvS
  exact (eq_directSum_components S).symm ▸ mem_directSum_edges_iff.mpr
    ⟨C, hCS, mem_edges_of_mem_components_not_disjoint (hcomp hCS) heX
      (Finset.not_disjoint_iff.mpr ⟨v, hve, hvC⟩)⟩

/-- If `S = S.meetEdges H`, then `S` and `S.edgeXor H hsub` are component disjoint. -/
theorem compDisjoint_edgeXor_of_eq_meetEdges {S : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ S.verts)
    (hmeet : S = S.meetEdges H) : S.CompDisjoint (S.edgeXor H hsub) := by
  rw [compDisjoint_iff, Finset.disjoint_left]; intro C hCS hCXor
  obtain ⟨_, e, heH, hndisj⟩ := mem_meetEdges_components_iff.mp (hmeet ▸ hCS)
  by_cases heS : e ∈ S.edges
  · have heXor := (mem_components_isStrongSub hCXor).2
      (mem_edges_of_mem_components_not_disjoint hCS heS hndisj)
    exact (mem_edgeXor_edges_iff.mp heXor).elim (fun h ↦ h.2 heH) fun h ↦ h.2 heS
  · have heXor : e ∈ (S.edgeXor H hsub).edges := mem_edgeXor_edges_iff.mpr (Or.inr ⟨heH, heS⟩)
    exact heS ((mem_components_isStrongSub hCS).2
      (mem_edges_of_mem_components_not_disjoint hCXor heXor hndisj))

private lemma edgeXor_congr_left {H : Finset (TaggedEdge V M loops)}
    {A B : FinHypergraph V M loops} (hAB : A = B)
    (hA : ∀ e ∈ H, e.verts ⊆ A.verts) (hB : ∀ e ∈ H, e.verts ⊆ B.verts) :
    A.edgeXor H hA = B.edgeXor H hB := by subst hAB; rfl

/-- `S` and `S.edgeXor H hsub` are component disjoint if and only if `S = S.meetEdges H`. -/
theorem compDisjoint_edgeXor_iff_eq_meetEdges {S : FinHypergraph V M loops}
    {H : Finset (TaggedEdge V M loops)} (hsub : ∀ e ∈ H, e.verts ⊆ S.verts) :
    S.CompDisjoint (S.edgeXor H hsub) ↔ S = S.meetEdges H := by
  refine ⟨fun hdisj ↦ ?_, compDisjoint_edgeXor_of_eq_meetEdges hsub⟩
  apply eq_of_components_eq; ext C; rw [mem_meetEdges_components_iff]
  refine ⟨fun hCS ↦ ⟨hCS, ?_⟩, And.left⟩
  by_contra hno; push Not at hno
  have hCsub : C.components ⊆ S.components := by
    rw [(mem_components_isConnected hCS).components_eq_singleton]
    exact Finset.singleton_subset_iff.mpr hCS
  have hCdisj : (S.directDiff C).VertDisjoint C :=
    directDiff_vertDisjoint_of_components_subset hCsub
  have hS_eq : S = (S.directDiff C).oplus C :=
    (directDiff_oplus_cancel_of_components_subset hCsub).symm
  have hsubDiff : ∀ e ∈ H, e.verts ⊆ (S.directDiff C).verts := fun e heH v hv ↦ by
    have hvOplus : v ∈ ((S.directDiff C).oplus C).verts := hS_eq ▸ hsub e heH hv
    rw [oplus_eq_union, mem_union_verts_iff] at hvOplus
    exact hvOplus.resolve_right (Finset.disjoint_left.mp (hno e heH) hv)
  have hsubOplus : ∀ e ∈ H, e.verts ⊆ ((S.directDiff C).oplus C).verts := fun e he ↦
    hS_eq ▸ hsub e he
  have hXor_eq : S.edgeXor H hsub = ((S.directDiff C).oplus C).edgeXor H hsubOplus :=
    edgeXor_congr_left hS_eq hsub hsubOplus
  rw [oplus_edgeXor_left hCdisj hsubDiff hsubOplus] at hXor_eq
  have hdisjXor : ((S.directDiff C).edgeXor H hsubDiff).VertDisjoint C := by
    rw [vertDisjoint_iff, edgeXor_verts]; exact hCdisj
  have hCinXor : C ∈ (S.edgeXor H hsub).components := by
    rw [hXor_eq, oplus_eq_union, mem_components_union_of_vertDisjoint hdisjXor]
    exact Or.inr
      ((mem_components_isConnected hCS).components_eq_singleton ▸ Finset.mem_singleton_self C)
  exact Finset.disjoint_left.mp (compDisjoint_iff.mp hdisj) hCS hCinXor

end FinHypergraph

end MeetEdges

/-! ### `H`-Closed Sets of Hypergraphs (`main.tex`, lines 576-578) -/

section EdgeClosed

variable {V M : Type*} {loops : Bool}

/-- `𝔛` is *$H$-closed for addition* if whenever `X ∈ 𝔛`, `⋃ H ⊆ V(X)`, and `Disjoint H X.edges`,
we have `X.meetEdges H ∈ 𝔛`. -/
def IsEdgeClosedAdd (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → Disjoint H X.edges → X.meetEdges H ∈ 𝔛

lemma isEdgeClosedAdd_def (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    IsEdgeClosedAdd H 𝔛 ↔
      ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → Disjoint H X.edges →
        X.meetEdges H ∈ 𝔛 := Iff.rfl

@[simp, grind =] theorem isEdgeClosedAdd_iff {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} :
    IsEdgeClosedAdd H 𝔛 ↔
      ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → Disjoint H X.edges →
        X.meetEdges H ∈ 𝔛 := Iff.rfl

/-- `𝔛` is *$H$-closed for deletion* if whenever `X ∈ 𝔛`, `⋃ H ⊆ V(X)`, and `H ⊆ X.edges`,
we have `X.meetEdges H ∈ 𝔛`. -/
def IsEdgeClosedDel (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → H ⊆ X.edges → X.meetEdges H ∈ 𝔛

lemma isEdgeClosedDel_def (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    IsEdgeClosedDel H 𝔛 ↔
      ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → H ⊆ X.edges →
        X.meetEdges H ∈ 𝔛 := Iff.rfl

@[simp, grind =] theorem isEdgeClosedDel_iff {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} :
    IsEdgeClosedDel H 𝔛 ↔
      ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → H ⊆ X.edges →
        X.meetEdges H ∈ 𝔛 := Iff.rfl

/-- `𝔛` is *$H$-closed* if whenever `X ∈ 𝔛` and `⋃ H ⊆ V(X)`, we have `X.meetEdges H ∈ 𝔛`. -/
def IsEdgeClosed (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : Prop :=
  ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → X.meetEdges H ∈ 𝔛

lemma isEdgeClosed_def (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    IsEdgeClosed H 𝔛 ↔
      ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → X.meetEdges H ∈ 𝔛 := Iff.rfl

@[simp, grind =] theorem isEdgeClosed_iff {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} :
    IsEdgeClosed H 𝔛 ↔
      ∀ ⦃X⦄, X ∈ 𝔛 → (∀ e ∈ H, e.verts ⊆ X.verts) → X.meetEdges H ∈ 𝔛 := Iff.rfl

theorem IsEdgeClosed.isEdgeClosedAdd {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (h : IsEdgeClosed H 𝔛) :
    IsEdgeClosedAdd H 𝔛 := fun _ hX hsub _ ↦ h hX hsub

theorem IsEdgeClosed.isEdgeClosedDel {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (h : IsEdgeClosed H 𝔛) :
    IsEdgeClosedDel H 𝔛 := fun _ hX hsub _ ↦ h hX hsub

end EdgeClosed

/-! ### Hyperedge Addition/Deletion Transformation `𝒯_H` (`prop:HEpt`, lines 580-604) -/

section EdgeXorHT

variable {V M : Type*} {loops : Bool}

/-- The distinguished hypergraph collection `𝒮 := { S ∈ 𝔛 | ⋃ H ⊆ V(S) ∧ S = S ∧ H }` for
`edgeXorHT` (`prop:HEpt`). -/
def edgeXorDist (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : Set (FinHypergraph V M loops) :=
  { S ∈ 𝔛 | (∀ e ∈ H, e.verts ⊆ S.verts) ∧ S = S.meetEdges H }

lemma edgeXorDist_def (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    edgeXorDist H 𝔛 =
      { S ∈ 𝔛 | (∀ e ∈ H, e.verts ⊆ S.verts) ∧ S = S.meetEdges H } := by rfl

@[simp, grind =] theorem mem_edgeXorDist_iff {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {S : FinHypergraph V M loops} :
    S ∈ edgeXorDist H 𝔛 ↔ S ∈ 𝔛 ∧ (∀ e ∈ H, e.verts ⊆ S.verts) ∧ S = S.meetEdges H := by rfl

theorem edgeXorDist_subset_dom (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : edgeXorDist H 𝔛 ⊆ 𝔛 :=
  fun _ hS ↦ (mem_edgeXorDist_iff.mp hS).1

theorem null_notMem_edgeXorDist {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) :
    FinHypergraph.null ∉ edgeXorDist H 𝔛 := fun hmem ↦ by
  obtain ⟨e, he⟩ := hH; obtain ⟨v, hv⟩ := e.verts_nonempty
  exact Finset.notMem_empty v ((mem_edgeXorDist_iff.mp hmem).2.1 e he hv)

/-- The `𝒮`-maximal subset `D_X` for `edgeXorHT` (`prop:HEpt`): `{X ∧ H}` if `⋃ H ⊆ V(X)`, else
`∅`. -/
noncomputable def edgeXorMaxSubset (H : Finset (TaggedEdge V M loops))
    (X : FinHypergraph V M loops) : Finset (FinHypergraph V M loops) :=
  let _ := Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.verts)
  if ∀ e ∈ H, e.verts ⊆ X.verts then {X.meetEdges H} else ∅

lemma edgeXorMaxSubset_def (H : Finset (TaggedEdge V M loops)) (X : FinHypergraph V M loops) :
    edgeXorMaxSubset H X =
      (let _ := Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.verts)
      if ∀ e ∈ H, e.verts ⊆ X.verts then {X.meetEdges H} else ∅) := by rfl

@[simp, grind =] theorem mem_edgeXorMaxSubset_iff {H : Finset (TaggedEdge V M loops)}
    {X S : FinHypergraph V M loops} :
    S ∈ edgeXorMaxSubset H X ↔ (∀ e ∈ H, e.verts ⊆ X.verts) ∧ S = X.meetEdges H := by
  classical
  dsimp [edgeXorMaxSubset]
  rw [Subsingleton.elim (Classical.propDecidable (∀ e ∈ H, e.verts ⊆ X.verts)) inferInstance]
  split_ifs with h
  · rw [Finset.mem_singleton]; exact ⟨fun hs ↦ ⟨h, hs⟩, And.right⟩
  · simp [h]

theorem edgeXorMaxSubset_of_subset {H : Finset (TaggedEdge V M loops)}
    {X : FinHypergraph V M loops} (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    edgeXorMaxSubset H X = {X.meetEdges H} := by
  ext S; rw [mem_edgeXorMaxSubset_iff, Finset.mem_singleton]
  exact ⟨And.right, fun hs ↦ ⟨hsub, hs⟩⟩

theorem edgeXorMaxSubset_of_not_subset {H : Finset (TaggedEdge V M loops)}
    {X : FinHypergraph V M loops} (hnotsub : ¬ ∀ e ∈ H, e.verts ⊆ X.verts) :
    edgeXorMaxSubset H X = ∅ := by
  ext S; simp [hnotsub]

theorem isCompMaxSubset_edgeXorMaxSubset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    IsCompMaxSubset (edgeXorDist H 𝔛) X (edgeXorMaxSubset H X) := by
  by_cases hsub : ∀ e ∈ H, e.verts ⊆ X.verts
  · rw [edgeXorMaxSubset_of_subset hsub]
    refine ⟨?_, by simp, fun h0 ↦ absurd h0 (null_notMem_edgeXorDist hH), ?_, ?_⟩
    · intro S hS; rw [Finset.mem_coe, Finset.mem_singleton] at hS; subst hS
      exact mem_edgeXorDist_iff.mpr ⟨hclosed hX hsub,
        FinHypergraph.subset_meetEdges_verts_of_subset hsub,
        (FinHypergraph.meetEdges_idemp X H).symm⟩
    · intro T hT; rw [Finset.mem_singleton.mp hT]
      exact FinHypergraph.meetEdges_components_subset X H
    · intro S hS hcomp; rw [mem_edgeXorDist_iff] at hS
      refine ⟨X.meetEdges H, Finset.mem_singleton_self _, ?_⟩
      rw [FinHypergraph.meetEdges_eq_self_of_components_subset hS.2.1 hcomp hS.2.2]
  · rw [edgeXorMaxSubset_of_not_subset hsub]
    refine ⟨by simp, by simp, fun h0 ↦ absurd h0 (null_notMem_edgeXorDist hH), by simp, ?_⟩
    intro S hS hcomp; rw [mem_edgeXorDist_iff] at hS
    exact absurd (fun e he ↦ (hS.2.1 e he).trans
      (FinHypergraph.isStrongSub_of_components_subset hcomp).1) hsub

theorem isCompMax_edgeXorDist {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    IsCompMax (edgeXorDist H 𝔛) 𝔛 :=
  ⟨edgeXorDist_subset_dom H 𝔛, fun _ hX ↦ ⟨edgeXorMaxSubset H _,
    isCompMaxSubset_edgeXorMaxSubset hH hclosed hX⟩⟩

theorem isHypergraphTransform_partialEdgeXor {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    IsHypergraphTransform (partialEdgeXor H 𝔛) (edgeXorDist H 𝔛) := by
  have hsub : edgeXorDist H 𝔛 ⊆ (partialEdgeXor H 𝔛).dom := edgeXorDist_subset_dom H 𝔛
  have hmax : IsCompMax (edgeXorDist H 𝔛) (partialEdgeXor H 𝔛).dom :=
    isCompMax_edgeXorDist hH hclosed
  refine ⟨hsub, ⟨fun S hS ↦ ?_, fun h0 ↦ absurd h0 (null_notMem_edgeXorDist hH)⟩, hmax,
    fun X hX ↦ ?_⟩
  · have hS' := mem_edgeXorDist_iff.mp hS
    rw [partialEdgeXor_apply_of_subset (hsub hS) hS'.2.1]
    exact FinHypergraph.compDisjoint_edgeXor_of_eq_meetEdges hS'.2.1 hS'.2.2
  · have hD : compMaxSubset (edgeXorDist H 𝔛) (partialEdgeXor H 𝔛).dom X hmax hX =
        edgeXorMaxSubset H X :=
      compMaxSubset_eq hmax hX (isCompMaxSubset_edgeXorMaxSubset hH hclosed hX)
    have hSX : distSet (partialEdgeXor H 𝔛) (edgeXorMaxSubset H X) X = edgeXorMaxSubset H X := by
      ext S; rw [mem_distSet_iff]; refine ⟨And.left, fun hS ↦ ⟨hS, ?_⟩⟩
      have hSdist := (isCompMaxSubset_edgeXorMaxSubset hH hclosed hX).1 (Finset.mem_coe.mpr hS)
      have hS' := mem_edgeXorDist_iff.mp hSdist
      refine ⟨hsub hSdist, ?_⟩
      rw [partialEdgeXor_apply_of_subset (hsub hSdist) hS'.2.1, FinHypergraph.vertDisjoint_iff,
        FinHypergraph.edgeXor_verts, ← FinHypergraph.vertDisjoint_iff]
      exact (FinHypergraph.directDiff_vertDisjoint_of_components_subset
        ((isCompMaxSubset_edgeXorMaxSubset hH hclosed hX).2.2.2.1 S hS)).symm
    dsimp only; rw [hD, hSX]
    by_cases hsubX : ∀ e ∈ H, e.verts ⊆ X.verts
    · rw [edgeXorMaxSubset_of_subset hsubX]
      let S := X.meetEdges H
      have hSdom : S ∈ (partialEdgeXor H 𝔛).dom := hclosed hX hsubX
      have hSsub := FinHypergraph.subset_meetEdges_verts_of_subset hsubX
      rw [PartialTransform.imageFinset_singleton hSdom, FinHypergraph.directSum_singleton,
        FinHypergraph.directSum_singleton, partialEdgeXor_apply_of_subset hSdom hSsub,
        partialEdgeXor_apply_of_subset hX hsubX]
      refine ⟨by simp, by simp, ?_⟩
      have hdisjS : (X.directDiff S).VertDisjoint S :=
        FinHypergraph.directDiff_vertDisjoint_of_components_subset
          (FinHypergraph.meetEdges_components_subset X H)
      have hX_eq : (X.directDiff S).oplus S = X :=
        FinHypergraph.directDiff_oplus_cancel_of_components_subset
          (FinHypergraph.meetEdges_components_subset X H)
      have hsubOplus : ∀ e ∈ H, e.verts ⊆ ((X.directDiff S).oplus S).verts := fun e he ↦
        hX_eq.symm ▸ hsubX e he
      rw [← FinHypergraph.oplus_edgeXor_right hdisjS hSsub hsubOplus]
      ext v <;> [rw [FinHypergraph.edgeXor_verts, FinHypergraph.edgeXor_verts, hX_eq];
        simp only [FinHypergraph.mem_edgeXor_edges_iff, hX_eq]]
    · rw [edgeXorMaxSubset_of_not_subset hsubX, PartialTransform.imageFinset_empty,
        FinHypergraph.directSum_empty, FinHypergraph.directDiff_null,
        FinHypergraph.oplus_eq_union, FinHypergraph.union_null,
        partialEdgeXor_apply_of_not_subset hX hsubX]
      exact ⟨by simp, by simp, rfl⟩

/-- The hyperedge addition/deletion hypergraph transformation `𝒯_H := (𝔛, π_H, 𝒮)`
(`prop:HEpt`). -/
noncomputable def edgeXorHT (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty)
    (hclosed : IsEdgeClosed H 𝔛) : HypergraphTransform V M loops where
  partialMap := partialEdgeXor H 𝔛
  dist := edgeXorDist H 𝔛
  isHT := isHypergraphTransform_partialEdgeXor hH hclosed

lemma edgeXorHT_def (H : Finset (TaggedEdge V M loops)) (𝔛 : Set (FinHypergraph V M loops))
    (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    edgeXorHT H 𝔛 hH hclosed =
      { partialMap := partialEdgeXor H 𝔛
        dist := edgeXorDist H 𝔛
        isHT := isHypergraphTransform_partialEdgeXor hH hclosed } := by rfl

@[simp, grind =] theorem edgeXorHT_partialMap (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    (edgeXorHT H 𝔛 hH hclosed).partialMap = partialEdgeXor H 𝔛 := by rfl

@[simp, grind =] theorem edgeXorHT_dom (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    (edgeXorHT H 𝔛 hH hclosed).dom = 𝔛 := by rfl

@[simp, grind =] theorem edgeXorHT_dist (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    (edgeXorHT H 𝔛 hH hclosed).dist = edgeXorDist H 𝔛 := by rfl

theorem edgeXorHT_D_eq {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeXorHT H 𝔛 hH hclosed).dom) :
    (edgeXorHT H 𝔛 hH hclosed).D X hX = edgeXorMaxSubset H X :=
  compMaxSubset_eq (edgeXorHT H 𝔛 hH hclosed).isCompMax hX
    (isCompMaxSubset_edgeXorMaxSubset hH hclosed hX)

theorem edgeXorHT_S_X_eq {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeXorHT H 𝔛 hH hclosed).dom) :
    (edgeXorHT H 𝔛 hH hclosed).S_X X hX = edgeXorMaxSubset H X := by
  rw [HypergraphTransform.S_X_def, edgeXorHT_D_eq hH hclosed hX, edgeXorHT_partialMap]
  ext S; rw [mem_distSet_iff]; refine ⟨And.left, fun hS ↦ ⟨hS, ?_⟩⟩
  have hSdist := (isCompMaxSubset_edgeXorMaxSubset hH hclosed hX).1 (Finset.mem_coe.mpr hS)
  have hS' := mem_edgeXorDist_iff.mp hSdist
  refine ⟨edgeXorDist_subset_dom H 𝔛 hSdist, ?_⟩
  rw [partialEdgeXor_apply_of_subset (edgeXorDist_subset_dom H 𝔛 hSdist) hS'.2.1,
    FinHypergraph.vertDisjoint_iff, FinHypergraph.edgeXor_verts, ← FinHypergraph.vertDisjoint_iff]
  exact (FinHypergraph.directDiff_vertDisjoint_of_components_subset
    ((isCompMaxSubset_edgeXorMaxSubset hH hclosed hX).2.2.2.1 S hS)).symm

private lemma partialTransform_apply_congr {π₁ π₂ : PartialTransform V M loops}
    (heq : π₁ = π₂) {X : FinHypergraph V M loops} (h₁ : X ∈ π₁.dom) (h₂ : X ∈ π₂.dom) :
    π₁.apply X h₁ = π₂.apply X h₂ := by subst heq; rfl

theorem edgeXorHT_apply {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeXorHT H 𝔛 hH hclosed).dom) :
    (edgeXorHT H 𝔛 hH hclosed).apply X hX =
      (partialEdgeXor H 𝔛).apply X
        (by rw [partialEdgeXor_dom, ← edgeXorHT_dom H 𝔛 hH hclosed]; exact hX) := by
  rw [HypergraphTransform.apply_def]
  exact partialTransform_apply_congr (edgeXorHT_partialMap H 𝔛 hH hclosed) hX _

theorem edgeXorHT_apply_of_subset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeXorHT H 𝔛 hH hclosed).dom)
    (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) :
    (edgeXorHT H 𝔛 hH hclosed).apply X hX = X.edgeXor H hsub := by
  rw [edgeXorHT_apply]; exact partialEdgeXor_apply_of_subset _ hsub

theorem edgeXorHT_apply_of_not_subset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeXorHT H 𝔛 hH hclosed).dom)
    (hnotsub : ¬ ∀ e ∈ H, e.verts ⊆ X.verts) :
    (edgeXorHT H 𝔛 hH hclosed).apply X hX = X := by
  rw [edgeXorHT_apply]; exact partialEdgeXor_apply_of_not_subset _ hnotsub

/-- Greatestness of `edgeXorDist H 𝔛` with respect to inclusion for `partialEdgeXor H 𝔛`
(`prop:HEpt`). -/
theorem edgeXorHT_dist_greatest {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {T' : HypergraphTransform V M loops}
    (hmap : T'.partialMap = partialEdgeXor H 𝔛) : T'.dist ⊆ edgeXorDist H 𝔛 := by
  intro S hS
  have hSdom : S ∈ T'.dom := T'.dist_subset_dom hS
  have hS𝔛 : S ∈ 𝔛 := by rwa [HypergraphTransform.dom_def, hmap, partialEdgeXor_dom] at hSdom
  have hSπ : S ∈ (partialEdgeXor H 𝔛).dom := by rw [partialEdgeXor_dom]; exact hS𝔛
  have happlyEq : T'.apply S hSdom = (partialEdgeXor H 𝔛).apply S hSπ := by
    rw [HypergraphTransform.apply_def]; exact partialTransform_apply_congr hmap hSdom hSπ
  have hdisj : S.CompDisjoint ((partialEdgeXor H 𝔛).apply S hSπ) :=
    happlyEq ▸ T'.compDisjoint_apply_of_mem_dist hS
  by_cases hsub : ∀ e ∈ H, e.verts ⊆ S.verts
  · rw [partialEdgeXor_apply_of_subset hSπ hsub,
      FinHypergraph.compDisjoint_edgeXor_iff_eq_meetEdges] at hdisj
    exact mem_edgeXorDist_iff.mpr ⟨hS𝔛, hsub, hdisj⟩
  · exfalso
    rw [partialEdgeXor_apply_of_not_subset hSπ hsub, FinHypergraph.compDisjoint_iff,
      disjoint_self, Finset.bot_eq_empty, FinHypergraph.components_eq_empty_iff] at hdisj
    subst hdisj
    have h0ne := T'.apply_null_ne_null hS
    rw [happlyEq, partialEdgeXor_apply_of_not_subset hSπ hsub] at h0ne
    exact h0ne rfl

/-- Single-element insertion formulation of greatestness for `edgeXorDist H 𝔛` (`prop:HEpt`,
proof). -/
theorem mem_edgeXorDist_of_isHypergraphTransform_insert {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {T : FinHypergraph V M loops}
    (hHT : IsHypergraphTransform (partialEdgeXor H 𝔛) (edgeXorDist H 𝔛 ∪ {T})) :
    T ∈ edgeXorDist H 𝔛 :=
  edgeXorHT_dist_greatest (T' := ⟨partialEdgeXor H 𝔛, edgeXorDist H 𝔛 ∪ {T}, hHT⟩) rfl
    (Set.mem_union_right _ (Set.mem_singleton T))

end EdgeXorHT

/-! ### `π^+_H` and Hyperedge Addition Transformation `𝒯^+_H` (`prop:HEtadd`, lines 606-648) -/

section EdgeAddHT

variable {V M : Type*} {loops : Bool}

/-- The hyperedge addition partial transformation `π^+_H : 𝔛 → FinHypergraph V M loops`
(`main.tex`, lines 606-616). -/
noncomputable def partialEdgeAdd (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : PartialTransform V M loops where
  dom := 𝔛
  toFun X :=
    let _ := Classical.propDecidable ((∀ e ∈ H, e.verts ⊆ X.1.verts) ∧ Disjoint H X.1.edges)
    if h : (∀ e ∈ H, e.verts ⊆ X.1.verts) ∧ Disjoint H X.1.edges then X.1.edgeXor H h.1 else X.1

lemma partialEdgeAdd_def (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    partialEdgeAdd H 𝔛 =
      { dom := 𝔛
        toFun := fun X ↦
          let _ := Classical.propDecidable ((∀ e ∈ H, e.verts ⊆ X.1.verts) ∧ Disjoint H X.1.edges)
          if h : (∀ e ∈ H, e.verts ⊆ X.1.verts) ∧ Disjoint H X.1.edges then
            X.1.edgeXor H h.1
          else X.1 } := by rfl

@[simp, grind =] theorem partialEdgeAdd_dom (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : (partialEdgeAdd H 𝔛).dom = 𝔛 := by rfl

theorem partialEdgeAdd_apply_of_subset_disjoint {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEdgeAdd H 𝔛).dom) (hsub : ∀ e ∈ H, e.verts ⊆ X.verts)
    (hdisj : Disjoint H X.edges) :
    (partialEdgeAdd H 𝔛).apply X hX = X.edgeXor H hsub := by
  classical
  change (let _ := Classical.propDecidable ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges)
    if h : (∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges then
      X.edgeXor H h.1
    else X) = X.edgeXor H hsub
  rw [Subsingleton.elim (Classical.propDecidable _) inferInstance]
  split_ifs with h
  · rfl
  · exact absurd ⟨hsub, hdisj⟩ h

theorem partialEdgeAdd_apply_of_not {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEdgeAdd H 𝔛).dom)
    (hnot : ¬ ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges)) :
    (partialEdgeAdd H 𝔛).apply X hX = X := by
  classical
  change (let _ := Classical.propDecidable ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges)
    if h : (∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges then
      X.edgeXor H h.1
    else X) = X
  rw [Subsingleton.elim (Classical.propDecidable _) inferInstance]
  split_ifs
  rfl

theorem partialEdgeAdd_apply_of_not_subset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEdgeAdd H 𝔛).dom) (hnotsub : ¬ ∀ e ∈ H, e.verts ⊆ X.verts) :
    (partialEdgeAdd H 𝔛).apply X hX = X :=
  partialEdgeAdd_apply_of_not hX fun h ↦ hnotsub h.1

theorem partialEdgeAdd_apply_of_not_disjoint {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialEdgeAdd H 𝔛).dom) (hndisj : ¬ Disjoint H X.edges) :
    (partialEdgeAdd H 𝔛).apply X hX = X :=
  partialEdgeAdd_apply_of_not hX fun h ↦ hndisj h.2

/-- The distinguished hypergraph collection `𝒮⁺` for `edgeAddHT` (`prop:HEtadd`). -/
def edgeAddDist (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : Set (FinHypergraph V M loops) :=
  { S ∈ 𝔛 | (∀ e ∈ H, e.verts ⊆ S.verts) ∧ Disjoint H S.edges ∧ S = S.meetEdges H }

lemma edgeAddDist_def (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    edgeAddDist H 𝔛 =
      { S ∈ 𝔛 |
        (∀ e ∈ H, e.verts ⊆ S.verts) ∧ Disjoint H S.edges ∧ S = S.meetEdges H } := by rfl

@[simp, grind =] theorem mem_edgeAddDist_iff {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} {S : FinHypergraph V M loops} :
    S ∈ edgeAddDist H 𝔛 ↔
      S ∈ 𝔛 ∧ (∀ e ∈ H, e.verts ⊆ S.verts) ∧ Disjoint H S.edges ∧ S = S.meetEdges H := by rfl

theorem edgeAddDist_subset_dom (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) : edgeAddDist H 𝔛 ⊆ 𝔛 :=
  fun _ hS ↦ (mem_edgeAddDist_iff.mp hS).1

theorem null_notMem_edgeAddDist {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) :
    FinHypergraph.null ∉ edgeAddDist H 𝔛 := fun hmem ↦ by
  obtain ⟨e, he⟩ := hH; obtain ⟨v, hv⟩ := e.verts_nonempty
  exact Finset.notMem_empty v ((mem_edgeAddDist_iff.mp hmem).2.1 e he hv)

/-- The `𝒮⁺`-maximal subset `D⁺_X` for `edgeAddHT` (`prop:HEtadd`). -/
noncomputable def edgeAddMaxSubset (H : Finset (TaggedEdge V M loops))
    (X : FinHypergraph V M loops) : Finset (FinHypergraph V M loops) :=
  let _ := Classical.propDecidable ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges)
  if (∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges then {X.meetEdges H} else ∅

lemma edgeAddMaxSubset_def (H : Finset (TaggedEdge V M loops)) (X : FinHypergraph V M loops) :
    edgeAddMaxSubset H X =
      (let _ := Classical.propDecidable ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges)
      if (∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges then {X.meetEdges H} else ∅) := by
  rfl

@[simp, grind =] theorem mem_edgeAddMaxSubset_iff {H : Finset (TaggedEdge V M loops)}
    {X S : FinHypergraph V M loops} :
    S ∈ edgeAddMaxSubset H X ↔
      ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges) ∧ S = X.meetEdges H := by
  classical
  dsimp [edgeAddMaxSubset]
  rw [Subsingleton.elim (Classical.propDecidable _) inferInstance]
  split_ifs with h
  · rw [Finset.mem_singleton]; exact ⟨fun hs ↦ ⟨h, hs⟩, And.right⟩
  · simp [h]

theorem edgeAddMaxSubset_of_subset_disjoint {H : Finset (TaggedEdge V M loops)}
    {X : FinHypergraph V M loops} (hsub : ∀ e ∈ H, e.verts ⊆ X.verts)
    (hdisj : Disjoint H X.edges) :
    edgeAddMaxSubset H X = {X.meetEdges H} := by
  ext S; rw [mem_edgeAddMaxSubset_iff, Finset.mem_singleton]
  exact ⟨And.right, fun hs ↦ ⟨⟨hsub, hdisj⟩, hs⟩⟩

theorem edgeAddMaxSubset_of_not {H : Finset (TaggedEdge V M loops)}
    {X : FinHypergraph V M loops}
    (hnot : ¬ ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges)) :
    edgeAddMaxSubset H X = ∅ := by
  ext S; simp [hnot]

private lemma not_disjoint_edges_of_components_subset {H : Finset (TaggedEdge V M loops)}
    {S X : FinHypergraph V M loops} (hsub : ∀ e ∈ H, e.verts ⊆ S.verts)
    (hcomp : S.components ⊆ X.components) (he : ∃ e ∈ H, e ∈ X.edges) :
    ¬ Disjoint H S.edges := by
  obtain ⟨e, heH, heX⟩ := he; obtain ⟨v, hv⟩ := e.verts_nonempty
  exact Finset.not_disjoint_iff.mpr ⟨e, heH,
    FinHypergraph.mem_edges_of_components_subset_of_not_disjoint hcomp heX
      (Finset.not_disjoint_iff.mpr ⟨v, hv, hsub e heH hv⟩)⟩

theorem isCompMaxSubset_edgeAddMaxSubset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    IsCompMaxSubset (edgeAddDist H 𝔛) X (edgeAddMaxSubset H X) := by
  by_cases hcond : (∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges
  · rw [edgeAddMaxSubset_of_subset_disjoint hcond.1 hcond.2]
    refine ⟨?_, by simp, fun h0 ↦ absurd h0 (null_notMem_edgeAddDist hH), ?_, ?_⟩
    · intro S hS; rw [Finset.mem_coe, Finset.mem_singleton] at hS; subst hS
      exact mem_edgeAddDist_iff.mpr ⟨hclosed hX hcond.1 hcond.2,
        FinHypergraph.subset_meetEdges_verts_of_subset hcond.1,
        Finset.disjoint_of_subset_right (FinHypergraph.meetEdges_isStrongSub X H).2 hcond.2,
        (FinHypergraph.meetEdges_idemp X H).symm⟩
    · intro T hT; rw [Finset.mem_singleton.mp hT]
      exact FinHypergraph.meetEdges_components_subset X H
    · intro S hS hcomp; rw [mem_edgeAddDist_iff] at hS
      refine ⟨X.meetEdges H, Finset.mem_singleton_self _, ?_⟩
      rw [FinHypergraph.meetEdges_eq_self_of_components_subset hS.2.1 hcomp hS.2.2.2]
  · rw [edgeAddMaxSubset_of_not hcond]
    refine ⟨by simp, by simp, fun h0 ↦ absurd h0 (null_notMem_edgeAddDist hH), by simp, ?_⟩
    intro S hS hcomp; rw [mem_edgeAddDist_iff] at hS
    exfalso; apply hcond
    refine ⟨fun e he ↦ (hS.2.1 e he).trans
      (FinHypergraph.isStrongSub_of_components_subset hcomp).1, ?_⟩
    by_contra hndisj; rw [Finset.not_disjoint_iff] at hndisj
    exact not_disjoint_edges_of_components_subset hS.2.1 hcomp hndisj hS.2.2.1

theorem isCompMax_edgeAddDist {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛) :
    IsCompMax (edgeAddDist H 𝔛) 𝔛 :=
  ⟨edgeAddDist_subset_dom H 𝔛, fun _ hX ↦ ⟨edgeAddMaxSubset H _,
    isCompMaxSubset_edgeAddMaxSubset hH hclosed hX⟩⟩

theorem isHypergraphTransform_partialEdgeAdd {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛) :
    IsHypergraphTransform (partialEdgeAdd H 𝔛) (edgeAddDist H 𝔛) := by
  have hsub : edgeAddDist H 𝔛 ⊆ (partialEdgeAdd H 𝔛).dom := edgeAddDist_subset_dom H 𝔛
  have hmax : IsCompMax (edgeAddDist H 𝔛) (partialEdgeAdd H 𝔛).dom :=
    isCompMax_edgeAddDist hH hclosed
  refine ⟨hsub, ⟨fun S hS ↦ ?_, fun h0 ↦ absurd h0 (null_notMem_edgeAddDist hH)⟩, hmax,
    fun X hX ↦ ?_⟩
  · have hS' := mem_edgeAddDist_iff.mp hS
    rw [partialEdgeAdd_apply_of_subset_disjoint (hsub hS) hS'.2.1 hS'.2.2.1]
    exact FinHypergraph.compDisjoint_edgeXor_of_eq_meetEdges hS'.2.1 hS'.2.2.2
  · have hD : compMaxSubset (edgeAddDist H 𝔛) (partialEdgeAdd H 𝔛).dom X hmax hX =
        edgeAddMaxSubset H X :=
      compMaxSubset_eq hmax hX (isCompMaxSubset_edgeAddMaxSubset hH hclosed hX)
    have hSX : distSet (partialEdgeAdd H 𝔛) (edgeAddMaxSubset H X) X = edgeAddMaxSubset H X := by
      ext S; rw [mem_distSet_iff]; refine ⟨And.left, fun hS ↦ ⟨hS, ?_⟩⟩
      have hSdist := (isCompMaxSubset_edgeAddMaxSubset hH hclosed hX).1 (Finset.mem_coe.mpr hS)
      have hS' := mem_edgeAddDist_iff.mp hSdist
      refine ⟨hsub hSdist, ?_⟩
      rw [partialEdgeAdd_apply_of_subset_disjoint (hsub hSdist) hS'.2.1 hS'.2.2.1,
        FinHypergraph.vertDisjoint_iff, FinHypergraph.edgeXor_verts,
        ← FinHypergraph.vertDisjoint_iff]
      exact (FinHypergraph.directDiff_vertDisjoint_of_components_subset
        ((isCompMaxSubset_edgeAddMaxSubset hH hclosed hX).2.2.2.1 S hS)).symm
    dsimp only; rw [hD, hSX]
    by_cases hcond : (∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges
    · rw [edgeAddMaxSubset_of_subset_disjoint hcond.1 hcond.2]
      let S := X.meetEdges H
      have hSdom : S ∈ (partialEdgeAdd H 𝔛).dom := hclosed hX hcond.1 hcond.2
      have hSsub := FinHypergraph.subset_meetEdges_verts_of_subset hcond.1
      have hSdisj : Disjoint H S.edges :=
        Finset.disjoint_of_subset_right (FinHypergraph.meetEdges_isStrongSub X H).2 hcond.2
      rw [PartialTransform.imageFinset_singleton hSdom, FinHypergraph.directSum_singleton,
        FinHypergraph.directSum_singleton,
        partialEdgeAdd_apply_of_subset_disjoint hSdom hSsub hSdisj,
        partialEdgeAdd_apply_of_subset_disjoint hX hcond.1 hcond.2]
      refine ⟨by simp, by simp, ?_⟩
      have hdisjS : (X.directDiff S).VertDisjoint S :=
        FinHypergraph.directDiff_vertDisjoint_of_components_subset
          (FinHypergraph.meetEdges_components_subset X H)
      have hX_eq : (X.directDiff S).oplus S = X :=
        FinHypergraph.directDiff_oplus_cancel_of_components_subset
          (FinHypergraph.meetEdges_components_subset X H)
      have hsubOplus : ∀ e ∈ H, e.verts ⊆ ((X.directDiff S).oplus S).verts := fun e he ↦
        hX_eq.symm ▸ hcond.1 e he
      rw [← FinHypergraph.oplus_edgeXor_right hdisjS hSsub hsubOplus]
      ext v <;> [rw [FinHypergraph.edgeXor_verts, FinHypergraph.edgeXor_verts, hX_eq];
        simp only [FinHypergraph.mem_edgeXor_edges_iff, hX_eq]]
    · rw [edgeAddMaxSubset_of_not hcond, PartialTransform.imageFinset_empty,
        FinHypergraph.directSum_empty, FinHypergraph.directDiff_null,
        FinHypergraph.oplus_eq_union, FinHypergraph.union_null,
        partialEdgeAdd_apply_of_not hX hcond]
      exact ⟨by simp, by simp, rfl⟩

/-- The hyperedge addition hypergraph transformation `𝒯^+_H := (𝔛, π^+_H, 𝒮^+)`
(`prop:HEtadd`, Part (1)). -/
noncomputable def edgeAddHT (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty)
    (hclosed : IsEdgeClosedAdd H 𝔛) : HypergraphTransform V M loops where
  partialMap := partialEdgeAdd H 𝔛
  dist := edgeAddDist H 𝔛
  isHT := isHypergraphTransform_partialEdgeAdd hH hclosed

lemma edgeAddHT_def (H : Finset (TaggedEdge V M loops)) (𝔛 : Set (FinHypergraph V M loops))
    (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛) :
    edgeAddHT H 𝔛 hH hclosed =
      { partialMap := partialEdgeAdd H 𝔛
        dist := edgeAddDist H 𝔛
        isHT := isHypergraphTransform_partialEdgeAdd hH hclosed } := by rfl

@[simp, grind =] theorem edgeAddHT_partialMap (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛) :
    (edgeAddHT H 𝔛 hH hclosed).partialMap = partialEdgeAdd H 𝔛 := by rfl

@[simp, grind =] theorem edgeAddHT_dom (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛) :
    (edgeAddHT H 𝔛 hH hclosed).dom = 𝔛 := by rfl

@[simp, grind =] theorem edgeAddHT_dist (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛) :
    (edgeAddHT H 𝔛 hH hclosed).dist = edgeAddDist H 𝔛 := by rfl

theorem edgeAddHT_D_eq {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeAddHT H 𝔛 hH hclosed).dom) :
    (edgeAddHT H 𝔛 hH hclosed).D X hX = edgeAddMaxSubset H X :=
  compMaxSubset_eq (edgeAddHT H 𝔛 hH hclosed).isCompMax hX
    (isCompMaxSubset_edgeAddMaxSubset hH hclosed hX)

theorem edgeAddHT_S_X_eq {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeAddHT H 𝔛 hH hclosed).dom) :
    (edgeAddHT H 𝔛 hH hclosed).S_X X hX = edgeAddMaxSubset H X := by
  rw [HypergraphTransform.S_X_def, edgeAddHT_D_eq hH hclosed hX, edgeAddHT_partialMap]
  ext S; rw [mem_distSet_iff]; refine ⟨And.left, fun hS ↦ ⟨hS, ?_⟩⟩
  have hSdist := (isCompMaxSubset_edgeAddMaxSubset hH hclosed hX).1 (Finset.mem_coe.mpr hS)
  have hS' := mem_edgeAddDist_iff.mp hSdist
  refine ⟨edgeAddDist_subset_dom H 𝔛 hSdist, ?_⟩
  rw [partialEdgeAdd_apply_of_subset_disjoint (edgeAddDist_subset_dom H 𝔛 hSdist) hS'.2.1
      hS'.2.2.1,
    FinHypergraph.vertDisjoint_iff, FinHypergraph.edgeXor_verts, ← FinHypergraph.vertDisjoint_iff]
  exact (FinHypergraph.directDiff_vertDisjoint_of_components_subset
    ((isCompMaxSubset_edgeAddMaxSubset hH hclosed hX).2.2.2.1 S hS)).symm

theorem edgeAddHT_apply {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeAddHT H 𝔛 hH hclosed).dom) :
    (edgeAddHT H 𝔛 hH hclosed).apply X hX =
      (partialEdgeAdd H 𝔛).apply X
        (by rw [partialEdgeAdd_dom, ← edgeAddHT_dom H 𝔛 hH hclosed]; exact hX) := by
  rw [HypergraphTransform.apply_def]
  exact partialTransform_apply_congr (edgeAddHT_partialMap H 𝔛 hH hclosed) hX _

theorem edgeAddHT_apply_of_subset_disjoint {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeAddHT H 𝔛 hH hclosed).dom)
    (hsub : ∀ e ∈ H, e.verts ⊆ X.verts) (hdisj : Disjoint H X.edges) :
    (edgeAddHT H 𝔛 hH hclosed).apply X hX = X.edgeXor H hsub := by
  rw [edgeAddHT_apply]; exact partialEdgeAdd_apply_of_subset_disjoint _ hsub hdisj

theorem edgeAddHT_apply_of_not {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosedAdd H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (edgeAddHT H 𝔛 hH hclosed).dom)
    (hnot : ¬ ((∀ e ∈ H, e.verts ⊆ X.verts) ∧ Disjoint H X.edges)) :
    (edgeAddHT H 𝔛 hH hclosed).apply X hX = X := by
  rw [edgeAddHT_apply]; exact partialEdgeAdd_apply_of_not _ hnot

/-- `𝒮⁺ = { S ∈ 𝒮 | H ∩ E(S) = ∅ }` (`prop:HEtadd`, Part (2)). -/
theorem edgeAddDist_eq_sep (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    edgeAddDist H 𝔛 = { S ∈ edgeXorDist H 𝔛 | Disjoint H S.edges } := by
  ext S; simp only [mem_edgeAddDist_iff, Set.mem_ofPred_eq, mem_edgeXorDist_iff]; tauto

theorem edgeAddDist_subset_edgeXorDist (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    edgeAddDist H 𝔛 ⊆ edgeXorDist H 𝔛 := by
  rw [edgeAddDist_eq_sep]; exact Set.sep_subset _ _

/-- `𝒮⁺` is upward closed with respect to `𝒮` (`prop:HEtadd`, Part (2)). -/
theorem edgeAddDist_isUpwardClosed (H : Finset (TaggedEdge V M loops))
    (𝔛 : Set (FinHypergraph V M loops)) :
    IsUpwardClosed (edgeAddDist H 𝔛) (edgeXorDist H 𝔛) := by
  rw [isUpwardClosed_iff]; intro S T hS hT hcomp
  rw [mem_edgeAddDist_iff] at hS; rw [mem_edgeXorDist_iff] at hT
  exact (FinHypergraph.meetEdges_eq_self_of_components_subset hS.2.1 hcomp hS.2.2.2).symm.trans
    hT.2.2.symm ▸ mem_edgeAddDist_iff.mpr hS

/-- `D⁺_X = D_X ∩ 𝒮⁺` for `X ∈ 𝔛` (`prop:HEtadd`, Part (2)). -/
theorem edgeAddMaxSubset_eq_inter {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hclosed : IsEdgeClosedAdd H 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    (edgeAddMaxSubset H X : Set (FinHypergraph V M loops)) =
      (edgeXorMaxSubset H X : Set (FinHypergraph V M loops)) ∩ edgeAddDist H 𝔛 := by
  ext S; simp only [Finset.mem_coe, mem_edgeAddMaxSubset_iff, Set.mem_inter_iff,
    mem_edgeXorMaxSubset_iff, mem_edgeAddDist_iff]
  constructor
  · rintro ⟨⟨hsub, hdisj⟩, rfl⟩
    exact ⟨⟨hsub, rfl⟩, hclosed hX hsub hdisj,
      FinHypergraph.subset_meetEdges_verts_of_subset hsub,
      Finset.disjoint_of_subset_right (FinHypergraph.meetEdges_isStrongSub X H).2 hdisj,
      (FinHypergraph.meetEdges_idemp X H).symm⟩
  · rintro ⟨⟨hsub, rfl⟩, _, _, hdisjS, _⟩
    refine ⟨⟨hsub, ?_⟩, rfl⟩
    by_contra hndisj; rw [Finset.not_disjoint_iff] at hndisj
    exact not_disjoint_edges_of_components_subset
      (FinHypergraph.subset_meetEdges_verts_of_subset hsub)
      (FinHypergraph.meetEdges_components_subset X H) hndisj hdisjS

/-- `𝒯^+_H` is a support reduction of `𝒯_H` (`prop:HEtadd`, Part (2)). -/
theorem edgeAddHT_isSupportReduction {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    IsSupportReduction (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd)
      (edgeXorHT H 𝔛 hH hclosed) := by
  refine isSupportReduction_iff.mpr ⟨rfl, ?_, ?_, fun S hS hS' ↦ ?_⟩
  · rw [edgeAddHT_dist, edgeXorHT_dist]; exact edgeAddDist_subset_edgeXorDist H 𝔛
  · rw [edgeAddHT_dist, edgeXorHT_dist]; exact edgeAddDist_isUpwardClosed H 𝔛
  · rw [edgeAddHT_dist] at hS; rw [edgeXorHT_dist] at hS'
    have hS1 := mem_edgeAddDist_iff.mp hS; have hS2 := mem_edgeXorDist_iff.mp hS'
    rw [edgeAddHT_apply_of_subset_disjoint hH hclosed.isEdgeClosedAdd _ hS1.2.1 hS1.2.2.1,
      edgeXorHT_apply_of_subset hH hclosed _ hS2.2.1]

/-- `𝒯^+_H` equals the canonical support reduction of `𝒯_H` corresponding to `𝒮⁺`
(`prop:HEtadd`, Part (2)). -/
theorem edgeAddHT_eq_supportReduction {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd =
      (edgeXorHT H 𝔛 hH hclosed).supportReduction (edgeAddDist H 𝔛)
        (edgeXorHT_dist H 𝔛 hH hclosed ▸ edgeAddDist_subset_edgeXorDist H 𝔛)
        (edgeXorHT_dist H 𝔛 hH hclosed ▸ edgeAddDist_isUpwardClosed H 𝔛) :=
  HypergraphTransform.supportReduction_unique (edgeXorHT H 𝔛 hH hclosed) (edgeAddDist H 𝔛)
    _ _ (edgeAddHT_isSupportReduction hH hclosed) (edgeAddHT_dist H 𝔛 hH hclosed.isEdgeClosedAdd)

theorem edgeAddHT_support_subset {H : Finset (TaggedEdge V M loops)}
    {𝔛 : Set (FinHypergraph V M loops)} (hH : H.Nonempty) (hclosed : IsEdgeClosed H 𝔛) :
    (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).support ⊆
      (edgeXorHT H 𝔛 hH hclosed).support :=
  (edgeAddHT_isSupportReduction hH hclosed).support_subset

end EdgeAddHT

/-! ### Concrete Non-Vacuity Witness on `Fin 4` -/

section Witness

private def vertFin4 (v : Fin 4) : FinHypergraph (Fin 4) Unit false :=
  ⟨{v}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

private lemma vertFin4_isConnected (v : Fin 4) : (vertFin4 v).IsConnected := by
  refine ⟨FinHypergraph.ne_null_iff_verts_nonempty.mpr ⟨v, Finset.mem_singleton_self v⟩, ?_⟩
  intro x hx y hy
  obtain rfl := Finset.mem_singleton.mp hx; obtain rfl := Finset.mem_singleton.mp hy
  exact FinHypergraph.VertConnected.refl (Finset.mem_singleton_self _)

private def singleEdgeFin4 (vs : Finset (Fin 4)) (hvs : 2 ≤ vs.card) :
    FinHypergraph (Fin 4) Unit false :=
  ⟨vs, {⟨vs, (), hvs⟩}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]⟩

private lemma singleEdgeFin4_isConnected (vs : Finset (Fin 4)) (hvs : 2 ≤ vs.card)
    (hne : vs.Nonempty) : (singleEdgeFin4 vs hvs).IsConnected :=
  ⟨FinHypergraph.ne_null_iff_verts_nonempty.mpr hne, fun _ hu _ hv ↦
    FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self _) hu hv⟩

/-- Concrete `Fin 4` non-vacuity witness exercising `edgeXorHT`, `edgeAddHT`, strict support
reduction, disconnected bystander components, hyperedge addition and deletion, and
`finHyperedgeSpaceSingletonBasis`. -/
theorem exists_nontrivial_hyperedge_transform_witness :
    ∃ (H : Finset (TaggedEdge (Fin 4) Unit false)) (hH : H.Nonempty)
      (𝔛 : Set (FinHypergraph (Fin 4) Unit false)) (hclosed : IsEdgeClosed H 𝔛)
      (X Y Z : FinHypergraph (Fin 4) Unit false) (e01 e23 : TaggedEdge (Fin 4) Unit false),
      H = {e01} ∧ X ∈ 𝔛 ∧ Y ∈ 𝔛 ∧ Z ∈ 𝔛 ∧
        Disjoint H X.edges ∧ H ⊆ Y.edges ∧ ¬ (∀ e ∈ H, e.verts ⊆ Z.verts) ∧
        (∀ hX : X ∈ (edgeXorHT H 𝔛 hH hclosed).dom,
          (edgeXorHT H 𝔛 hH hclosed).apply X hX = Y) ∧
        (∀ hY : Y ∈ (edgeXorHT H 𝔛 hH hclosed).dom,
          (edgeXorHT H 𝔛 hH hclosed).apply Y hY = X) ∧
        (∀ hZ : Z ∈ (edgeXorHT H 𝔛 hH hclosed).dom,
          (edgeXorHT H 𝔛 hH hclosed).apply Z hZ = Z) ∧
        (∀ hX : X ∈ (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).dom,
          (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).apply X hX = Y) ∧
        (∀ hY : Y ∈ (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).dom,
          (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).apply Y hY = Y) ∧
        IsSupportReduction (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd)
          (edgeXorHT H 𝔛 hH hclosed) ∧
        (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).dist ⊂
          (edgeXorHT H 𝔛 hH hclosed).dist ∧
        (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).support ⊂
          (edgeXorHT H 𝔛 hH hclosed).support ∧
        (edgeXorHT H 𝔛 hH hclosed).support ⊂ (edgeXorHT H 𝔛 hH hclosed).dom ∧
        (⟨X.edges⟩ : FinHyperedgeSpace (Fin 4) Unit false) +
            finHyperedgeSpaceSingletonBasis (Fin 4) Unit false e01 = ⟨Y.edges⟩ ∧
        (⟨Y.edges⟩ : FinHyperedgeSpace (Fin 4) Unit false) +
            finHyperedgeSpaceSingletonBasis (Fin 4) Unit false e01 = ⟨X.edges⟩ ∧
        (finHyperedgeSpaceSingletonBasis (Fin 4) Unit false).repr ⟨X.edges⟩ e23 = 1 ∧
        (finHyperedgeSpaceSingletonBasis (Fin 4) Unit false).repr ⟨X.edges⟩ e01 = 0 := by
  classical
  let e01 : TaggedEdge (Fin 4) Unit false := ⟨{0, 1}, (), by decide⟩
  let e23 : TaggedEdge (Fin 4) Unit false := ⟨{2, 3}, (), by decide⟩
  have he_ne : e01 ≠ e23 := fun h ↦ by
    have hv : (0 : Fin 4) ∈ e23.verts := h ▸ (by decide : (0 : Fin 4) ∈ e01.verts)
    revert hv; decide
  let H : Finset (TaggedEdge (Fin 4) Unit false) := {e01}
  have hH : H.Nonempty := Finset.singleton_nonempty e01
  let S0 : FinHypergraph (Fin 4) Unit false :=
    ⟨{0, 1}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  let S1 := singleEdgeFin4 ({0, 1} : Finset (Fin 4)) (by decide)
  let B := singleEdgeFin4 ({2, 3} : Finset (Fin 4)) (by decide)
  let X := S0.oplus B; let Y := S1.oplus B; let Z := B
  let 𝔛 : Set (FinHypergraph (Fin 4) Unit false) := {S0, S1, X, Y, Z}
  have hS0_eq : S0 = (vertFin4 0).oplus (vertFin4 1) := by
    ext v
    · simp only [S0, FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff, vertFin4,
        Finset.mem_insert, Finset.mem_singleton]
    · simp [S0, FinHypergraph.oplus_eq_union, vertFin4]
  have h01_disj : (vertFin4 0).VertDisjoint (vertFin4 1) := by
    rw [FinHypergraph.vertDisjoint_iff]; decide
  have hS0_comp : ∀ C, C ∈ S0.components ↔ C = vertFin4 0 ∨ C = vertFin4 1 := fun C ↦ by
    rw [hS0_eq, FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_components_union_of_vertDisjoint h01_disj,
      (vertFin4_isConnected 0).components_eq_singleton,
      (vertFin4_isConnected 1).components_eq_singleton,
      Finset.mem_singleton, Finset.mem_singleton]
  have hS0_meet : S0 = S0.meetEdges H := by
    apply FinHypergraph.eq_of_components_eq; ext C
    rw [FinHypergraph.mem_meetEdges_components_iff]
    refine ⟨fun hC ↦ ⟨hC, e01, Finset.mem_singleton_self e01, ?_⟩, And.left⟩
    rw [hS0_comp] at hC; rcases hC with rfl | rfl
    · exact Finset.not_disjoint_iff.mpr ⟨0, by decide, by simp [vertFin4]⟩
    · exact Finset.not_disjoint_iff.mpr ⟨1, by decide, by simp [vertFin4]⟩
  have hS1_conn : S1.IsConnected := singleEdgeFin4_isConnected {0, 1} (by decide) ⟨0, by decide⟩
  have hS1_meet : S1 = S1.meetEdges H := by
    apply FinHypergraph.eq_of_components_eq; ext C
    rw [FinHypergraph.mem_meetEdges_components_iff, hS1_conn.components_eq_singleton,
      Finset.mem_singleton]
    refine ⟨fun hC ↦ ⟨hC, e01, Finset.mem_singleton_self e01, ?_⟩, And.left⟩
    subst hC; exact Finset.not_disjoint_iff.mpr ⟨0, by decide, by decide⟩
  have hS0B_disj : S0.VertDisjoint B := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have hS1B_disj : S1.VertDisjoint B := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have hS0_sub_X : S0.components ⊆ X.components := fun C hC ↦ by
    change C ∈ (S0.oplus B).components
    rw [FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_components_union_of_vertDisjoint hS0B_disj]
    exact Or.inl hC
  have hS1_sub_Y : S1.components ⊆ Y.components := fun C hC ↦ by
    change C ∈ (S1.oplus B).components
    rw [FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_components_union_of_vertDisjoint hS1B_disj]
    exact Or.inl hC
  have hS0_verts : ∀ e ∈ H, e.verts ⊆ S0.verts := fun e he ↦
    (Finset.mem_singleton.mp he).symm ▸ Finset.Subset.rfl
  have hS1_verts : ∀ e ∈ H, e.verts ⊆ S1.verts := fun e he ↦
    (Finset.mem_singleton.mp he).symm ▸ Finset.Subset.rfl
  have hX_meet : X.meetEdges H = S0 :=
    FinHypergraph.meetEdges_eq_self_of_components_subset hS0_verts hS0_sub_X hS0_meet
  have hY_meet : Y.meetEdges H = S1 :=
    FinHypergraph.meetEdges_eq_self_of_components_subset hS1_verts hS1_sub_Y hS1_meet
  have hZ_notsub : ¬ ∀ e ∈ H, e.verts ⊆ Z.verts := fun h ↦
    absurd (h e01 (Finset.mem_singleton_self e01) (by decide : (0 : Fin 4) ∈ e01.verts))
      (by decide)
  have hclosed : IsEdgeClosed H 𝔛 := by
    rw [isEdgeClosed_iff]; intro W hW hWsub
    rcases hW with rfl | rfl | rfl | rfl | hW
    · rw [← hS0_meet]; exact Or.inl rfl
    · rw [← hS1_meet]; exact Or.inr (Or.inl rfl)
    · rw [hX_meet]; exact Or.inl rfl
    · rw [hY_meet]; exact Or.inr (Or.inl rfl)
    · exact False.elim (hZ_notsub (Set.mem_singleton_iff.mp hW ▸ hWsub))
  have hX_sub : ∀ e ∈ H, e.verts ⊆ X.verts := fun e he v hv ↦ by
    dsimp only [X]; rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
    exact Or.inl (hS0_verts e he hv)
  have hY_sub : ∀ e ∈ H, e.verts ⊆ Y.verts := fun e he v hv ↦ by
    dsimp only [Y]; rw [FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
    exact Or.inl (hS1_verts e he hv)
  have hX_edges : X.edges = {e23} := by
    ext e; simp [X, S0, B, singleEdgeFin4, FinHypergraph.oplus_eq_union, e23]
  have hY_edges : Y.edges = {e01, e23} := by
    ext e; simp [Y, S1, B, singleEdgeFin4, FinHypergraph.oplus_eq_union, e01, e23]
  have hX_disj : Disjoint H X.edges := by rw [hX_edges, Finset.disjoint_singleton]; exact he_ne
  have hY_sub_edges : H ⊆ Y.edges := by
    rw [hY_edges, Finset.singleton_subset_iff]; exact Finset.mem_insert_self e01 _
  have hX_xor_eq : X.edgeXor H hX_sub = Y := by
    apply FinHypergraph.ext
    · ext v; simp [X, Y, S0, S1, singleEdgeFin4, FinHypergraph.oplus_eq_union]
    · ext e; rw [FinHypergraph.mem_edgeXor_edges_iff, hX_edges, hY_edges]
      simp only [H, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ Or.inr h1) fun ⟨h1, _⟩ ↦ Or.inl h1,
        fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨h1, h1 ▸ he_ne⟩)
          fun h2 ↦ Or.inl ⟨h2, fun h' ↦ he_ne (h'.symm.trans h2)⟩⟩
  have hY_xor_eq : Y.edgeXor H hY_sub = X :=
    (FinHypergraph.edgeXor_congr_left hX_xor_eq.symm hY_sub _).trans
      (FinHypergraph.edgeXor_edgeXor_cancel X H hX_sub)
  have hS1_in_xor : S1 ∈ (edgeXorHT H 𝔛 hH hclosed).dist := by
    rw [edgeXorHT_dist, mem_edgeXorDist_iff]; exact ⟨Or.inr (Or.inl rfl), hS1_verts, hS1_meet⟩
  have hS1_notin_add : S1 ∉ (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).dist := fun hmem ↦ by
    rw [edgeAddHT_dist, mem_edgeAddDist_iff] at hmem
    exact Finset.disjoint_left.mp hmem.2.2.1 (Finset.mem_singleton_self e01)
      (Finset.mem_singleton_self e01)
  have hX_ne_Y : X ≠ Y := fun h ↦ by
    have he01X : e01 ∈ X.edges := h ▸ (hY_edges ▸ Finset.mem_insert_self e01 _)
    rw [hX_edges, Finset.mem_singleton] at he01X; exact he_ne he01X
  have hY_dom : Y ∈ (edgeXorHT H 𝔛 hH hclosed).dom := by
    rw [edgeXorHT_dom]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hY_in_xorSupp : Y ∈ (edgeXorHT H 𝔛 hH hclosed).support :=
    HypergraphTransform.mem_support_iff.mpr ⟨hY_dom, by
      rw [edgeXorHT_apply_of_subset hH hclosed hY_dom hY_sub, hY_xor_eq]; exact hX_ne_Y⟩
  have hY_notin_addSupp : Y ∉ (edgeAddHT H 𝔛 hH hclosed.isEdgeClosedAdd).support := fun hmem ↦ by
    obtain ⟨hYdom, hne⟩ := HypergraphTransform.mem_support_iff.mp hmem
    exact hne (edgeAddHT_apply_of_not hH hclosed.isEdgeClosedAdd hYdom fun h ↦
      Finset.disjoint_left.mp h.2 (Finset.mem_singleton_self e01)
        (hY_sub_edges (Finset.mem_singleton_self e01)))
  have hZ_notin_xorSupp : Z ∉ (edgeXorHT H 𝔛 hH hclosed).support := fun hmem ↦ by
    obtain ⟨hZdom, hne⟩ := HypergraphTransform.mem_support_iff.mp hmem
    exact hne (edgeXorHT_apply_of_not_subset hH hclosed hZdom hZ_notsub)
  refine ⟨H, hH, 𝔛, hclosed, X, Y, Z, e01, e23, rfl,
    Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    Or.inr (Or.inr (Or.inr (Or.inr rfl))), hX_disj, hY_sub_edges, hZ_notsub,
    fun hX ↦ by rw [edgeXorHT_apply_of_subset hH hclosed hX hX_sub, hX_xor_eq],
    fun hY ↦ by rw [edgeXorHT_apply_of_subset hH hclosed hY hY_sub, hY_xor_eq],
    fun hZ ↦ edgeXorHT_apply_of_not_subset hH hclosed hZ hZ_notsub,
    fun hX ↦ by
      rw [edgeAddHT_apply_of_subset_disjoint hH hclosed.isEdgeClosedAdd hX hX_sub hX_disj,
        hX_xor_eq],
    fun hY ↦ edgeAddHT_apply_of_not hH hclosed.isEdgeClosedAdd hY fun h ↦
      Finset.disjoint_left.mp h.2 (Finset.mem_singleton_self e01)
        (hY_sub_edges (Finset.mem_singleton_self e01)),
    edgeAddHT_isSupportReduction hH hclosed,
    ⟨by rw [edgeAddHT_dist, edgeXorHT_dist]; exact edgeAddDist_subset_edgeXorDist H 𝔛,
      fun hsub ↦ hS1_notin_add (hsub hS1_in_xor)⟩,
    ⟨edgeAddHT_support_subset hH hclosed, fun hsub ↦ hY_notin_addSupp (hsub hY_in_xorSupp)⟩,
    ⟨(edgeXorHT H 𝔛 hH hclosed).support_subset_dom,
      fun hsub ↦ hZ_notin_xorSupp (hsub (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [finHyperedgeSpaceSingletonBasis_apply]
    have heq : (⟨{e01}⟩ : FinHyperedgeSpace (Fin 4) Unit false) = ⟨H⟩ := rfl
    rw [heq, ← FinHypergraph.toFinHyperedgeSpace_edgeXor X H hX_sub, hX_xor_eq]
  · rw [finHyperedgeSpaceSingletonBasis_apply]
    have heq : (⟨{e01}⟩ : FinHyperedgeSpace (Fin 4) Unit false) = ⟨H⟩ := rfl
    rw [heq, ← FinHypergraph.toFinHyperedgeSpace_edgeXor Y H hY_sub, hY_xor_eq]
  · rw [finHyperedgeSpaceSingletonBasis_repr, Finset.SymmDiffSpace.toFinsupp_apply,
      Subsingleton.elim (Classical.decEq (TaggedEdge (Fin 4) Unit false)) inferInstance]
    have hmem : e23 ∈ X.edges := hX_edges ▸ Finset.mem_singleton_self e23
    simp [hmem]
  · rw [finHyperedgeSpaceSingletonBasis_repr, Finset.SymmDiffSpace.toFinsupp_apply,
      Subsingleton.elim (Classical.decEq (TaggedEdge (Fin 4) Unit false)) inferInstance]
    have hnmem : e01 ∉ X.edges := by rw [hX_edges, Finset.mem_singleton]; exact he_ne
    simp [hnmem]

end Witness

end Papers.arxiv_2309_13641
