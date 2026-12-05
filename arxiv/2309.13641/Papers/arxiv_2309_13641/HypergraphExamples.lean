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
# Hypergraph Addition/Deletion and Addition Hypergraph Transformations

Formalizes Section 3.2.2 (`subsubsec:Transformations_Ex_HG`: component space, `def:HadT`,
`prop:HadT`, `def:HaT`, `prop:HaT`, and Remark) of Sean Trinity Vittadello, *Transformations
on hypergraph families* (`arXiv:2309.13641v1`, `main.tex`, lines 653-741), proved under standard
Lean axioms.

## Main declarations

- `ConnHypergraph`, `ComponentSpace`, `FinComponentSpace`, `finComponentSpaceSingletonBasis`,
  `componentSpaceSingletonBasis`: connected hypergraphs and the `ZMod 2`-vector space of
  connected components via `Finset.SymmDiffSpace` and `Set.SymmDiffSpace`.
- `FinHypergraph.compSymmDiff`, `FinHypergraph.toFinComponentSpace`,
  `FinHypergraph.ofFinComponentSpace`, `FinHypergraph.toComponentSpace`: component symmetric
  difference `⨁ (𝒞(X) ⊞ 𝒞(W))` and bridges with `FinComponentSpace` and `ComponentSpace`.
- `partialHypergraphXor`, `hypergraphXorDist`, `hypergraphXorMaxSubset`, `hypergraphXorHT`,
  `hypergraphXorHT_dist_greatest`: hypergraph addition/deletion partial and hypergraph
  transformations (`def:HadT`, `prop:HadT`), with greatestness of `{null, W}`.
- `partialHypergraphAdd`, `hypergraphAddDist`, `hypergraphAddMaxSubset`, `hypergraphAddHT`:
  hypergraph addition partial and hypergraph transformations (`def:HaT`, `prop:HaT`).
- `hypergraphAddDist_not_isUpwardClosed`, `hypergraphAddHT_not_isSupportReduction`: failure of
  upward closure of `{null}` in `{null, W}` and support-reduction failure (Remark).
- `exists_nontrivial_hypergraphXor_add_witness`: concrete `Fin 4` non-vacuity witness.

## Source correspondence and mathematical notes

- In `main.tex` (`arXiv:2309.13641v1`, lines 676-690), Proposition `prop:HadT` omits the
  hypothesis `W ∈ 𝔛` needed for `𝒮 = {𝒩, W} ⊆ 𝔛` (for instance, when `𝔛 = {𝒩}` and
  `W ≠ 𝒩`, we have `W ∈ 𝒮` but `W ∉ 𝔛`). We supply the explicit hypothesis `hWdom : W ∈ 𝔛`
  in `hypergraphXorHT`; by contrast, `hypergraphAddHT` (`prop:HaT`) has `𝒮⁺ = {𝒩}` and does
  not require `W ∈ 𝔛`.
- Singletons form a `ZMod 2`-basis unconditionally on the finite-subset component space
  `FinComponentSpace` (`finComponentSpaceSingletonBasis`), and on the full power-set component
  space `ComponentSpace` when `V` and `M` are finite (`componentSpaceSingletonBasis`).
-/

public section

namespace Papers.arxiv_2309_13641

open scoped Finset symmDiff

/-! ### Component Space and Component Symmetric Difference -/

section ComponentSpace

/-- Connected hypergraphs over vertex type `V`, edge-label type `M`, and loop policy `loops`. -/
abbrev ConnHypergraph (V M : Type*) (loops : Bool) :=
  { C : FinHypergraph V M loops // C.IsConnected }

/-- The component space `𝒫(𝒞(𝔛_univ))` as a `ZMod 2`-vector space under symmetric difference. -/
abbrev ComponentSpace (V M : Type*) (loops : Bool) :=
  Set.SymmDiffSpace (ConnHypergraph V M loops)

/-- The finite-subset component space over `ConnHypergraph V M loops` as a `ZMod 2`-vector
space under symmetric difference. -/
abbrev FinComponentSpace (V M : Type*) (loops : Bool) :=
  Finset.SymmDiffSpace (ConnHypergraph V M loops)

/-- `TaggedEdge V M loops` is finite whenever `V` and `M` are finite. -/
theorem finite_taggedEdge (V M : Type*) (loops : Bool) [Finite V] [Finite M] :
    Finite (TaggedEdge V M loops) :=
  Finite.of_injective (fun e : TaggedEdge V M loops ↦ (e.verts, e.label))
    fun _ _ h ↦ let ⟨hv, hl⟩ := Prod.ext_iff.mp h; TaggedEdge.ext hv hl

/-- `FinHypergraph V M loops` is finite whenever `V` and `M` are finite. -/
theorem finite_finHypergraph (V M : Type*) (loops : Bool) [Finite V] [Finite M] :
    Finite (FinHypergraph V M loops) := by
  have _ : Finite (TaggedEdge V M loops) := finite_taggedEdge V M loops
  exact Finite.of_injective (fun X : FinHypergraph V M loops ↦ (X.verts, X.edges))
    fun _ _ h ↦ let ⟨hv, he⟩ := Prod.ext_iff.mp h; FinHypergraph.ext hv he

/-- `ConnHypergraph V M loops` is finite whenever `V` and `M` are finite. -/
theorem finite_connHypergraph (V M : Type*) (loops : Bool) [Finite V] [Finite M] :
    Finite (ConnHypergraph V M loops) := by
  have _ : Finite (FinHypergraph V M loops) := finite_finHypergraph V M loops
  exact Subtype.finite

/-- Unconditional `ZMod 2`-basis of `FinComponentSpace V M loops` consisting of singletons. -/
noncomputable def finComponentSpaceSingletonBasis (V M : Type*) (loops : Bool) :
    Module.Basis (ConnHypergraph V M loops) (ZMod 2) (FinComponentSpace V M loops) :=
  Finset.SymmDiffSpace.singletonBasis _

lemma finComponentSpaceSingletonBasis_def (V M : Type*) (loops : Bool) :
    finComponentSpaceSingletonBasis V M loops = Finset.SymmDiffSpace.singletonBasis _ := by rfl

@[simp, grind =] theorem finComponentSpaceSingletonBasis_apply (V M : Type*) (loops : Bool)
    (C : ConnHypergraph V M loops) :
    finComponentSpaceSingletonBasis V M loops C = ⟨{C}⟩ := by
  rw [finComponentSpaceSingletonBasis_def, Finset.SymmDiffSpace.singletonBasis_apply]

@[simp, grind =] theorem finComponentSpaceSingletonBasis_repr (V M : Type*) (loops : Bool)
    (G : FinComponentSpace V M loops) (C : ConnHypergraph V M loops) :
    (finComponentSpaceSingletonBasis V M loops).repr G C = G.toFinsupp C := by
  rw [finComponentSpaceSingletonBasis_def, Finset.SymmDiffSpace.singletonBasis_repr]

/-- Under `[Finite V] [Finite M]`, singletons form a `ZMod 2`-basis of
`ComponentSpace V M loops`. -/
noncomputable def componentSpaceSingletonBasis (V M : Type*) (loops : Bool)
    [Finite V] [Finite M] :
    Module.Basis (ConnHypergraph V M loops) (ZMod 2) (ComponentSpace V M loops) :=
  have _ : Finite (ConnHypergraph V M loops) := finite_connHypergraph V M loops
  Set.SymmDiffSpace.singletonBasis _

lemma componentSpaceSingletonBasis_def (V M : Type*) (loops : Bool) [Finite V] [Finite M] :
    componentSpaceSingletonBasis V M loops =
      (have _ : Finite (ConnHypergraph V M loops) := finite_connHypergraph V M loops
       Set.SymmDiffSpace.singletonBasis _) := by rfl

@[simp, grind =] theorem componentSpaceSingletonBasis_apply (V M : Type*) (loops : Bool)
    [Finite V] [Finite M] (C : ConnHypergraph V M loops) :
    componentSpaceSingletonBasis V M loops C = ⟨{C}⟩ := by
  have _ : Finite (ConnHypergraph V M loops) := finite_connHypergraph V M loops
  exact Set.SymmDiffSpace.singletonBasis_apply C

@[simp, grind =] theorem componentSpaceSingletonBasis_repr (V M : Type*) (loops : Bool)
    [Finite V] [Finite M] (G : ComponentSpace V M loops) (C : ConnHypergraph V M loops) :
    (componentSpaceSingletonBasis V M loops).repr G C =
      Set.SymmDiffSpace.toFunLinearEquiv (ConnHypergraph V M loops) G C := by
  have _ : Finite (ConnHypergraph V M loops) := finite_connHypergraph V M loops
  exact Set.SymmDiffSpace.singletonBasis_repr G C

namespace FinHypergraph

variable {V M : Type*} {loops : Bool}

/-- The direct sum `⨁ (𝒞(X) ⊞ 𝒞(W))` of the symmetric difference of connected components. -/
noncomputable def compSymmDiff (X W : FinHypergraph V M loops) : FinHypergraph V M loops :=
  FinHypergraph.directSum
    (let _ := Classical.decEq (FinHypergraph V M loops); X.components ∆ W.components)

lemma compSymmDiff_def (X W : FinHypergraph V M loops) :
    X.compSymmDiff W =
      FinHypergraph.directSum
        (let _ := Classical.decEq (FinHypergraph V M loops); X.components ∆ W.components) := by
  rfl

theorem compSymmDiff_comm (X W : FinHypergraph V M loops) :
    X.compSymmDiff W = W.compSymmDiff X := by
  classical
  rw [compSymmDiff_def, compSymmDiff_def]
  exact congrArg FinHypergraph.directSum (by ext C; simp only [Finset.mem_symmDiff]; tauto)

@[simp] theorem compSymmDiff_self (X : FinHypergraph V M loops) :
    X.compSymmDiff X = FinHypergraph.null := by
  classical
  rw [compSymmDiff_def, ← FinHypergraph.directSum_empty]
  exact congrArg FinHypergraph.directSum (by ext C; simp [Finset.mem_symmDiff])

@[simp] theorem compSymmDiff_null (X : FinHypergraph V M loops) :
    X.compSymmDiff FinHypergraph.null = X := by
  classical
  rw [compSymmDiff_def]
  exact (congrArg FinHypergraph.directSum (by ext C; simp [Finset.mem_symmDiff])).trans
    (FinHypergraph.eq_directSum_components X).symm

@[simp] theorem null_compSymmDiff (W : FinHypergraph V M loops) :
    (FinHypergraph.null : FinHypergraph V M loops).compSymmDiff W = W := by
  rw [compSymmDiff_comm, compSymmDiff_null]

/-- When `W.components ⊆ X.components`, `X.compSymmDiff W` equals `X.directDiff W`. -/
theorem compSymmDiff_eq_directDiff {X W : FinHypergraph V M loops}
    (hsub : W.components ⊆ X.components) : X.compSymmDiff W = X.directDiff W := by
  classical
  rw [compSymmDiff_def]
  refine (congrArg FinHypergraph.directSum ?_).trans
    (FinHypergraph.eq_directSum_components (X.directDiff W)).symm
  ext C; simp only [Finset.mem_symmDiff, FinHypergraph.mem_directDiff_components_iff]
  exact ⟨fun h ↦ h.elim id fun h' ↦ absurd (hsub h'.1) h'.2, fun h ↦ Or.inl h⟩

/-- When `W` and `X` are vertex disjoint, `X.compSymmDiff W` equals `X.oplus W`. -/
theorem compSymmDiff_eq_oplus {X W : FinHypergraph V M loops} (hdisj : W.VertDisjoint X) :
    X.compSymmDiff W = X.oplus W := by
  classical
  have hcomp : Disjoint W.components X.components := hdisj.compDisjoint
  rw [compSymmDiff_def]
  have hEq : (let _ := Classical.decEq (FinHypergraph V M loops)
      X.components ∆ W.components) = X.components ∪ W.components := by
    ext C; simp only [Finset.mem_symmDiff, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun h₁ ↦ Or.inl h₁.1) (fun h₂ ↦ Or.inr h₂.1),
      fun h ↦ h.elim (fun hCX ↦ Or.inl ⟨hCX, fun hCW ↦ Finset.disjoint_left.mp hcomp hCW hCX⟩)
        (fun hCW ↦ Or.inr ⟨hCW, fun hCX ↦ Finset.disjoint_left.mp hcomp hCW hCX⟩)⟩
  rw [congrArg FinHypergraph.directSum hEq, FinHypergraph.directSum_union,
    ← FinHypergraph.eq_directSum_components X, ← FinHypergraph.eq_directSum_components W,
    FinHypergraph.oplus_eq_union]

/-- Components of `X.compSymmDiff W` when `W.components ⊆ X.components`. -/
theorem mem_components_compSymmDiff_iff_of_subset {X W C : FinHypergraph V M loops}
    (hsub : W.components ⊆ X.components) :
    C ∈ (X.compSymmDiff W).components ↔ C ∈ X.components ∧ C ∉ W.components := by
  rw [compSymmDiff_eq_directDiff hsub, FinHypergraph.mem_directDiff_components_iff]

/-- Components of `X.compSymmDiff W` when `W` and `X` are vertex disjoint. -/
theorem mem_components_compSymmDiff_iff_of_vertDisjoint {X W C : FinHypergraph V M loops}
    (hdisj : W.VertDisjoint X) :
    C ∈ (X.compSymmDiff W).components ↔ C ∈ X.components ∨ C ∈ W.components := by
  rw [compSymmDiff_eq_oplus hdisj, FinHypergraph.oplus_eq_union,
    FinHypergraph.mem_components_union_of_vertDisjoint hdisj.symm]

/-- Embed `X` into `FinComponentSpace V M loops` via its set of connected components. -/
noncomputable def toFinComponentSpace (X : FinHypergraph V M loops) :
    FinComponentSpace V M loops :=
  ⟨@Finset.subtype _ (fun C : FinHypergraph V M loops ↦ C.IsConnected)
    (Classical.decPred _) X.components⟩

lemma toFinComponentSpace_def (X : FinHypergraph V M loops) :
    X.toFinComponentSpace =
      ⟨@Finset.subtype _ (fun C : FinHypergraph V M loops ↦ C.IsConnected)
        (Classical.decPred _) X.components⟩ := by rfl

@[simp, grind =] theorem mem_toFinComponentSpace_iff {X : FinHypergraph V M loops}
    {C : ConnHypergraph V M loops} :
    C ∈ X.toFinComponentSpace.toFinset ↔ C.1 ∈ X.components := by
  rw [toFinComponentSpace_def]
  exact @Finset.mem_subtype _ (fun C : FinHypergraph V M loops ↦ C.IsConnected)
    (Classical.decPred _) X.components C

@[simp] theorem toFinComponentSpace_null :
    (FinHypergraph.null : FinHypergraph V M loops).toFinComponentSpace = 0 := by
  ext C; simp

/-- Reconstruct a `FinHypergraph` as the direct sum of an element of `FinComponentSpace`. -/
noncomputable def ofFinComponentSpace (G : FinComponentSpace V M loops) :
    FinHypergraph V M loops :=
  let _ := Classical.decEq (FinHypergraph V M loops)
  FinHypergraph.directSum (Finset.image Subtype.val G.toFinset)

lemma ofFinComponentSpace_def (G : FinComponentSpace V M loops) :
    ofFinComponentSpace G =
      (let _ := Classical.decEq (FinHypergraph V M loops)
       FinHypergraph.directSum (Finset.image Subtype.val G.toFinset)) := by rfl

@[simp] theorem ofFinComponentSpace_zero :
    (ofFinComponentSpace (0 : FinComponentSpace V M loops) : FinHypergraph V M loops) =
      FinHypergraph.null := by
  classical
  rw [ofFinComponentSpace_def, ← FinHypergraph.directSum_empty]
  exact congrArg FinHypergraph.directSum (by ext C; simp)

@[simp] theorem ofFinComponentSpace_toFinComponentSpace (X : FinHypergraph V M loops) :
    ofFinComponentSpace X.toFinComponentSpace = X := by
  classical
  rw [ofFinComponentSpace_def]
  refine (congrArg FinHypergraph.directSum ?_).trans
    (FinHypergraph.eq_directSum_components X).symm
  ext C; simp only [Finset.mem_image, mem_toFinComponentSpace_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, hmem, rfl⟩ ↦ hmem,
    fun hC ↦ ⟨C, FinHypergraph.mem_components_isConnected hC, hC, rfl⟩⟩

theorem toFinComponentSpace_injective :
    Function.Injective (toFinComponentSpace (V := V) (M := M) (loops := loops)) :=
  fun _ _ h ↦ by have h' := congrArg ofFinComponentSpace h; simpa using h'

/-- Addition in `FinComponentSpace` corresponds unconditionally to `compSymmDiff` upon
taking direct sums. -/
theorem ofFinComponentSpace_add_toFinComponentSpace (X W : FinHypergraph V M loops) :
    ofFinComponentSpace (X.toFinComponentSpace + W.toFinComponentSpace) = X.compSymmDiff W := by
  classical
  rw [ofFinComponentSpace_def, compSymmDiff_def]
  refine congrArg FinHypergraph.directSum ?_
  ext C; simp only [Finset.mem_image, Finset.SymmDiffSpace.mem_toFinset_add,
    mem_toFinComponentSpace_iff, Finset.mem_symmDiff, Subtype.exists]
  refine ⟨fun ⟨_, _, hmem, rfl⟩ ↦ hmem, fun hmem ↦ ?_⟩
  rcases hmem with ⟨hCX, hCW⟩ | ⟨hCW, hCX⟩
  · exact ⟨C, FinHypergraph.mem_components_isConnected hCX, Or.inl ⟨hCX, hCW⟩, rfl⟩
  · exact ⟨C, FinHypergraph.mem_components_isConnected hCW, Or.inr ⟨hCW, hCX⟩, rfl⟩

theorem toFinComponentSpace_compSymmDiff_of_subset {X W : FinHypergraph V M loops}
    (hsub : W.components ⊆ X.components) :
    (X.compSymmDiff W).toFinComponentSpace = X.toFinComponentSpace + W.toFinComponentSpace := by
  ext C
  simp only [mem_toFinComponentSpace_iff, Finset.SymmDiffSpace.mem_toFinset_add,
    mem_components_compSymmDiff_iff_of_subset hsub]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h' ↦ absurd (hsub h'.1) h'.2⟩

theorem toFinComponentSpace_compSymmDiff_of_vertDisjoint {X W : FinHypergraph V M loops}
    (hdisj : W.VertDisjoint X) :
    (X.compSymmDiff W).toFinComponentSpace = X.toFinComponentSpace + W.toFinComponentSpace := by
  have hcomp : Disjoint W.components X.components := hdisj.compDisjoint
  ext C
  simp only [mem_toFinComponentSpace_iff, Finset.SymmDiffSpace.mem_toFinset_add,
    mem_components_compSymmDiff_iff_of_vertDisjoint hdisj]
  exact ⟨fun h ↦ h.elim (fun hCX ↦ Or.inl ⟨hCX, fun hCW ↦ Finset.disjoint_left.mp hcomp hCW hCX⟩)
      (fun hCW ↦ Or.inr ⟨hCW, fun hCX ↦ Finset.disjoint_left.mp hcomp hCW hCX⟩),
    fun h ↦ h.elim (fun h' ↦ Or.inl h'.1) (fun h' ↦ Or.inr h'.1)⟩

theorem toFinComponentSpace_conn_eq_singletonBasis (C : ConnHypergraph V M loops) :
    C.1.toFinComponentSpace = finComponentSpaceSingletonBasis V M loops C := by
  ext C'
  simp only [mem_toFinComponentSpace_iff, C.2.components_eq_singleton, Finset.mem_singleton,
    finComponentSpaceSingletonBasis_apply]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- Embed `X` into `ComponentSpace V M loops` via its set of connected components. -/
noncomputable def toComponentSpace (X : FinHypergraph V M loops) :
    ComponentSpace V M loops :=
  ⟨(X.toFinComponentSpace.toFinset : Set (ConnHypergraph V M loops))⟩

lemma toComponentSpace_def (X : FinHypergraph V M loops) :
    X.toComponentSpace =
      ⟨(X.toFinComponentSpace.toFinset : Set (ConnHypergraph V M loops))⟩ := by rfl

@[simp, grind =] theorem mem_toComponentSpace_iff {X : FinHypergraph V M loops}
    {C : ConnHypergraph V M loops} :
    C ∈ X.toComponentSpace.toSet ↔ C.1 ∈ X.components := by
  rw [toComponentSpace_def]; exact mem_toFinComponentSpace_iff

@[simp] theorem toComponentSpace_null :
    (FinHypergraph.null : FinHypergraph V M loops).toComponentSpace = 0 := by
  ext C; simp

theorem toComponentSpace_compSymmDiff_of_subset {X W : FinHypergraph V M loops}
    (hsub : W.components ⊆ X.components) :
    (X.compSymmDiff W).toComponentSpace = X.toComponentSpace + W.toComponentSpace := by
  ext C; simp only [mem_toComponentSpace_iff, Set.SymmDiffSpace.toSet_add, Set.mem_symmDiff,
    mem_components_compSymmDiff_iff_of_subset hsub]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h' ↦ absurd (hsub h'.1) h'.2⟩

theorem toComponentSpace_compSymmDiff_of_vertDisjoint {X W : FinHypergraph V M loops}
    (hdisj : W.VertDisjoint X) :
    (X.compSymmDiff W).toComponentSpace = X.toComponentSpace + W.toComponentSpace := by
  have hcomp : Disjoint W.components X.components := hdisj.compDisjoint
  ext C; simp only [mem_toComponentSpace_iff, Set.SymmDiffSpace.toSet_add, Set.mem_symmDiff,
    mem_components_compSymmDiff_iff_of_vertDisjoint hdisj]
  exact ⟨fun h ↦ h.elim (fun hCX ↦ Or.inl ⟨hCX, fun hCW ↦ Finset.disjoint_left.mp hcomp hCW hCX⟩)
      (fun hCW ↦ Or.inr ⟨hCW, fun hCX ↦ Finset.disjoint_left.mp hcomp hCW hCX⟩),
    fun h ↦ h.elim (fun h' ↦ Or.inl h'.1) (fun h' ↦ Or.inr h'.1)⟩

end FinHypergraph

end ComponentSpace

/-! ### Hypergraph Addition/Deletion Transformation (`def:HadT`, `prop:HadT`) -/

section HypergraphXor

variable {V M : Type*} {loops : Bool}

private lemma not_vertDisjoint_of_components_subset {W X : FinHypergraph V M loops}
    (hW : W ≠ FinHypergraph.null) (hsub : W.components ⊆ X.components) :
    ¬ W.VertDisjoint X := by
  intro hdisj
  obtain ⟨v, hv⟩ := FinHypergraph.ne_null_iff_verts_nonempty.mp hW
  have hC : W.componentOf v ∈ X.components := hsub (FinHypergraph.componentOf_mem_components hv)
  have hvX : v ∈ X.verts := (FinHypergraph.mem_components_isStrongSub hC).1
    (FinHypergraph.mem_componentOf_verts_iff.mpr (FinHypergraph.VertConnected.refl hv))
  exact Finset.disjoint_left.mp hdisj hv hvX

/-- The *hypergraph addition/deletion partial transformation* `π_W : 𝔛 → 𝔛_univ` mapping `X`
to `X.compSymmDiff W` when `W.components ⊆ X.components ∨ W.VertDisjoint X`, and fixing `X`
otherwise (`def:HadT`). -/
noncomputable def partialHypergraphXor (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : PartialTransform V M loops where
  dom := 𝔛
  toFun X :=
    have _ := Classical.propDecidable (W.components ⊆ X.1.components ∨ W.VertDisjoint X.1)
    if W.components ⊆ X.1.components ∨ W.VertDisjoint X.1 then X.1.compSymmDiff W else X.1

lemma partialHypergraphXor_def (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) :
    partialHypergraphXor W 𝔛 =
      { dom := 𝔛
        toFun := fun X ↦
          have _ := Classical.propDecidable (W.components ⊆ X.1.components ∨ W.VertDisjoint X.1)
          if W.components ⊆ X.1.components ∨ W.VertDisjoint X.1 then X.1.compSymmDiff W
          else X.1 } := by rfl

@[simp, grind =] theorem partialHypergraphXor_dom (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : (partialHypergraphXor W 𝔛).dom = 𝔛 := by rfl

@[simp, grind =] theorem partialHypergraphXor_apply (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphXor W 𝔛).dom) :
    (partialHypergraphXor W 𝔛).apply X hX =
      (have _ := Classical.propDecidable (W.components ⊆ X.components ∨ W.VertDisjoint X)
       if W.components ⊆ X.components ∨ W.VertDisjoint X then X.compSymmDiff W else X) := by
  rfl

theorem partialHypergraphXor_apply_of_subset {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphXor W 𝔛).dom) (hsub : W.components ⊆ X.components) :
    (partialHypergraphXor W 𝔛).apply X hX = X.compSymmDiff W := by
  rw [partialHypergraphXor_apply]
  split_ifs with h
  · rfl
  · exact absurd (Or.inl hsub) h

theorem partialHypergraphXor_apply_eq_directDiff_of_subset {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphXor W 𝔛).dom) (hsub : W.components ⊆ X.components) :
    (partialHypergraphXor W 𝔛).apply X hX = X.directDiff W := by
  rw [partialHypergraphXor_apply_of_subset hX hsub, FinHypergraph.compSymmDiff_eq_directDiff hsub]

theorem partialHypergraphXor_apply_of_vertDisjoint {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphXor W 𝔛).dom) (hdisj : W.VertDisjoint X) :
    (partialHypergraphXor W 𝔛).apply X hX = X.compSymmDiff W := by
  rw [partialHypergraphXor_apply]
  split_ifs with h
  · rfl
  · exact absurd (Or.inr hdisj) h

theorem partialHypergraphXor_apply_eq_oplus_of_vertDisjoint {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphXor W 𝔛).dom) (hdisj : W.VertDisjoint X) :
    (partialHypergraphXor W 𝔛).apply X hX = X.oplus W := by
  rw [partialHypergraphXor_apply_of_vertDisjoint hX hdisj,
    FinHypergraph.compSymmDiff_eq_oplus hdisj]

theorem partialHypergraphXor_apply_of_neither {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphXor W 𝔛).dom) (hnsub : ¬ W.components ⊆ X.components)
    (hndisj : ¬ W.VertDisjoint X) :
    (partialHypergraphXor W 𝔛).apply X hX = X := by
  rw [partialHypergraphXor_apply]
  split_ifs with h
  · exact False.elim (h.elim hnsub hndisj)
  · rfl

theorem partialHypergraphXor_apply_null {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)}
    (h0 : FinHypergraph.null ∈ (partialHypergraphXor W 𝔛).dom) :
    (partialHypergraphXor W 𝔛).apply FinHypergraph.null h0 = W := by
  rw [partialHypergraphXor_apply_of_vertDisjoint h0 (FinHypergraph.vertDisjoint_null W),
    FinHypergraph.null_compSymmDiff]

theorem partialHypergraphXor_apply_self {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} (hW : W ∈ (partialHypergraphXor W 𝔛).dom) :
    (partialHypergraphXor W 𝔛).apply W hW = FinHypergraph.null := by
  rw [partialHypergraphXor_apply_of_subset hW Finset.Subset.rfl, FinHypergraph.compSymmDiff_self]

/-- The distinguished set `𝒮 := {𝒩, W}` for `partialHypergraphXor W 𝔛` (`prop:HadT`). -/
def hypergraphXorDist (W : FinHypergraph V M loops) : Set (FinHypergraph V M loops) :=
  {FinHypergraph.null, W}

lemma hypergraphXorDist_def (W : FinHypergraph V M loops) :
    hypergraphXorDist W = {FinHypergraph.null, W} := by rfl

@[simp, grind =] theorem mem_hypergraphXorDist_iff {W S : FinHypergraph V M loops} :
    S ∈ hypergraphXorDist W ↔ S = FinHypergraph.null ∨ S = W := by
  rw [hypergraphXorDist_def]; rfl

/-- The `𝒮`-maximal subset `D_X` (`{𝒩, W}` if `W.components ⊆ X.components`, else `{𝒩}`)
for `hypergraphXorHT` (`prop:HadT`). -/
noncomputable def hypergraphXorMaxSubset (W X : FinHypergraph V M loops) :
    Finset (FinHypergraph V M loops) :=
  let _ := Classical.decEq (FinHypergraph V M loops)
  have _ := Classical.propDecidable (W.components ⊆ X.components)
  if W.components ⊆ X.components then {FinHypergraph.null, W} else {FinHypergraph.null}

lemma hypergraphXorMaxSubset_def (W X : FinHypergraph V M loops) :
    hypergraphXorMaxSubset W X =
      (let _ := Classical.decEq (FinHypergraph V M loops)
       have _ := Classical.propDecidable (W.components ⊆ X.components)
       if W.components ⊆ X.components then ({FinHypergraph.null, W} : Finset _)
       else {FinHypergraph.null}) := by rfl

@[simp, grind =] theorem mem_hypergraphXorMaxSubset_iff {W X S : FinHypergraph V M loops} :
    S ∈ hypergraphXorMaxSubset W X ↔
      S = FinHypergraph.null ∨ (W.components ⊆ X.components ∧ S = W) := by
  classical
  rw [hypergraphXorMaxSubset_def]
  change S ∈ (let _ := Classical.decEq (FinHypergraph V M loops)
    have _ := Classical.propDecidable (W.components ⊆ X.components)
    if W.components ⊆ X.components then ({FinHypergraph.null, W} : Finset _)
    else {FinHypergraph.null}) ↔ _
  rw [Subsingleton.elim (Classical.decEq (FinHypergraph V M loops)) inferInstance,
    Subsingleton.elim (Classical.propDecidable (W.components ⊆ X.components)) inferInstance]
  split_ifs with hsub
  · simp [hsub, Finset.mem_insert, Finset.mem_singleton]
  · simp [hsub, Finset.mem_singleton]

theorem hypergraphXorMaxSubset_of_subset [DecidableEq (FinHypergraph V M loops)]
    {W X : FinHypergraph V M loops} (hsub : W.components ⊆ X.components) :
    hypergraphXorMaxSubset W X = {FinHypergraph.null, W} := by
  ext S; simp [hsub, Finset.mem_insert, Finset.mem_singleton]

theorem hypergraphXorMaxSubset_of_not_subset {W X : FinHypergraph V M loops}
    (hnsub : ¬ W.components ⊆ X.components) :
    hypergraphXorMaxSubset W X = {FinHypergraph.null} := by
  ext S; simp [hnsub, Finset.mem_singleton]

theorem hypergraphXorDist_isCompMaxSubset (W X : FinHypergraph V M loops) :
    IsCompMaxSubset (hypergraphXorDist W) X (hypergraphXorMaxSubset W X) := by
  refine ⟨fun S hS ↦ ?_, fun A hA B hB hne ↦ ?_, ?_, fun S hS ↦ ?_, fun S hS hsub ↦ ?_⟩
  · rcases mem_hypergraphXorMaxSubset_iff.mp (Finset.mem_coe.mp hS) with rfl | ⟨_, rfl⟩ <;>
      simp
  · rcases mem_hypergraphXorMaxSubset_iff.mp (Finset.mem_coe.mp hA) with rfl | ⟨_, rfl⟩
    · exact FinHypergraph.null_compDisjoint B
    · rcases mem_hypergraphXorMaxSubset_iff.mp (Finset.mem_coe.mp hB) with rfl | ⟨_, rfl⟩
      · exact FinHypergraph.compDisjoint_null A
      · exact absurd rfl hne
  · intro _; exact mem_hypergraphXorMaxSubset_iff.mpr (Or.inl rfl)
  · rcases mem_hypergraphXorMaxSubset_iff.mp hS with rfl | ⟨hsub, rfl⟩
    · simp [FinHypergraph.null_components]
    · exact hsub
  · rcases mem_hypergraphXorDist_iff.mp hS with rfl | rfl
    · exact ⟨FinHypergraph.null, mem_hypergraphXorMaxSubset_iff.mpr (Or.inl rfl), by simp⟩
    · exact ⟨S, mem_hypergraphXorMaxSubset_iff.mpr (Or.inr ⟨hsub, rfl⟩), Finset.Subset.rfl⟩

theorem hypergraphXorDist_isCompMax (W : FinHypergraph V M loops)
    {𝔛 : Set (FinHypergraph V M loops)} (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    IsCompMax (hypergraphXorDist W) 𝔛 :=
  ⟨fun _ hS ↦ (mem_hypergraphXorDist_iff.mp hS).elim (· ▸ h0) (· ▸ hWdom),
   fun X _ ↦ ⟨hypergraphXorMaxSubset W X, hypergraphXorDist_isCompMaxSubset W X⟩⟩

private lemma hypergraphXor_distSet_eq_iff {W X S : FinHypergraph V M loops}
    (𝔛 : Set (FinHypergraph V M loops)) (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    S ∈ distSet (partialHypergraphXor W 𝔛) (hypergraphXorMaxSubset W X) X ↔
      (W.components ⊆ X.components ∧ S = W) ∨ (W.VertDisjoint X ∧ S = FinHypergraph.null) := by
  have h0dom : FinHypergraph.null ∈ (partialHypergraphXor W 𝔛).dom :=
    partialHypergraphXor_dom W 𝔛 ▸ h0
  have hWdom' : W ∈ (partialHypergraphXor W 𝔛).dom := partialHypergraphXor_dom W 𝔛 ▸ hWdom
  rw [mem_distSet_iff, mem_hypergraphXorMaxSubset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | ⟨hsub, rfl⟩, hSdom, hdisj⟩
    · rw [partialHypergraphXor_apply_null hSdom, FinHypergraph.directDiff_null] at hdisj
      exact Or.inr ⟨hdisj, rfl⟩
    · exact Or.inl ⟨hsub, rfl⟩
  · rintro (⟨hsub, rfl⟩ | ⟨hdisj, rfl⟩)
    · refine ⟨Or.inr ⟨hsub, rfl⟩, hWdom', ?_⟩
      rw [partialHypergraphXor_apply_self hWdom']; exact FinHypergraph.null_vertDisjoint _
    · refine ⟨Or.inl rfl, h0dom, ?_⟩
      rw [partialHypergraphXor_apply_null h0dom, FinHypergraph.directDiff_null]; exact hdisj

/-- Proof that `(partialHypergraphXor W 𝔛, hypergraphXorDist W)` is a hypergraph
transformation whenever `W ≠ null`, `null ∈ 𝔛`, and `W ∈ 𝔛` (`prop:HadT`). -/
theorem partialHypergraphXor_isHypergraphTransform (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    IsHypergraphTransform (partialHypergraphXor W 𝔛) (hypergraphXorDist W) := by
  have hmax : IsCompMax (hypergraphXorDist W) (partialHypergraphXor W 𝔛).dom :=
    hypergraphXorDist_isCompMax W h0 hWdom
  have h0dom : FinHypergraph.null ∈ (partialHypergraphXor W 𝔛).dom :=
    partialHypergraphXor_dom W 𝔛 ▸ h0
  have hWdom' : W ∈ (partialHypergraphXor W 𝔛).dom := partialHypergraphXor_dom W 𝔛 ▸ hWdom
  refine ⟨hmax.1, ⟨fun S hS ↦ ?_, fun _ ↦ ?_⟩, hmax, fun X hX ↦ ?_⟩
  · rcases mem_hypergraphXorDist_iff.mp hS with rfl | rfl
    · exact FinHypergraph.null_compDisjoint _
    · rw [partialHypergraphXor_apply_self hWdom']; exact FinHypergraph.compDisjoint_null S
  · rw [partialHypergraphXor_apply_null h0dom]; exact hW
  · dsimp only
    rw [compMaxSubset_eq hmax hX (hypergraphXorDist_isCompMaxSubset W X)]
    set S_X := distSet (partialHypergraphXor W 𝔛) (hypergraphXorMaxSubset W X) X
    by_cases hsub : W.components ⊆ X.components
    · have hndisj : ¬ W.VertDisjoint X := not_vertDisjoint_of_components_subset hW hsub
      have hSX : S_X = {W} := by
        ext S; rw [hypergraphXor_distSet_eq_iff 𝔛 h0 hWdom, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim And.right fun h' ↦ absurd h'.1 hndisj, fun h ↦ Or.inl ⟨hsub, h⟩⟩
      have himg : (partialHypergraphXor W 𝔛).imageFinset S_X = {FinHypergraph.null} := by
        rw [hSX, PartialTransform.imageFinset_singleton hWdom', partialHypergraphXor_apply_self]
      rw [himg, hSX]
      refine ⟨by simp, by simp, ?_⟩
      rw [partialHypergraphXor_apply_eq_directDiff_of_subset hX hsub,
        FinHypergraph.directSum_singleton, FinHypergraph.directSum_singleton,
        FinHypergraph.oplus_eq_union, FinHypergraph.union_null]
    · by_cases hdisj : W.VertDisjoint X
      · have hSX : S_X = {FinHypergraph.null} := by
          ext S; rw [hypergraphXor_distSet_eq_iff 𝔛 h0 hWdom, Finset.mem_singleton]
          exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.1 hsub) And.right, fun h ↦ Or.inr ⟨hdisj, h⟩⟩
        have himg : (partialHypergraphXor W 𝔛).imageFinset S_X = {W} := by
          rw [hSX, PartialTransform.imageFinset_singleton h0dom, partialHypergraphXor_apply_null]
        rw [himg, hSX]
        refine ⟨by simp, by simp, ?_⟩
        rw [partialHypergraphXor_apply_eq_oplus_of_vertDisjoint hX hdisj,
          FinHypergraph.directSum_singleton, FinHypergraph.directSum_singleton,
          FinHypergraph.directDiff_null]
      · have hSX : S_X = ∅ := by
          ext S; simp only [Finset.notMem_empty, iff_false]
          rw [hypergraphXor_distSet_eq_iff 𝔛 h0 hWdom]
          exact fun h ↦ h.elim (fun h' ↦ hsub h'.1) (fun h' ↦ hdisj h'.1)
        rw [hSX, PartialTransform.imageFinset_empty]
        refine ⟨by simp, by simp, ?_⟩
        rw [partialHypergraphXor_apply_of_neither hX hsub hdisj, FinHypergraph.directSum_empty,
          FinHypergraph.directDiff_null, FinHypergraph.oplus_eq_union, FinHypergraph.union_null]

/-- The hypergraph addition/deletion hypergraph transformation `𝒯_W := (𝔛, π_W, {𝒩, W})`
(`prop:HadT`, with explicit `hWdom : W ∈ 𝔛`). -/
noncomputable def hypergraphXorHT (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    HypergraphTransform V M loops where
  partialMap := partialHypergraphXor W 𝔛
  dist := hypergraphXorDist W
  isHT := partialHypergraphXor_isHypergraphTransform W hW 𝔛 h0 hWdom

@[simp, grind =] theorem hypergraphXorHT_partialMap (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).partialMap = partialHypergraphXor W 𝔛 := by rfl

@[simp, grind =] theorem hypergraphXorHT_dom (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).dom = 𝔛 := by rfl

@[simp, grind =] theorem hypergraphXorHT_dist (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).dist = hypergraphXorDist W := by rfl

@[simp, grind =] theorem hypergraphXorHT_D_eq (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).D X hX = hypergraphXorMaxSubset W X :=
  compMaxSubset_eq _ hX (hypergraphXorDist_isCompMaxSubset W X)

@[simp, grind =] theorem mem_hypergraphXorHT_S_X_iff (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) {X S : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) :
    S ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).S_X X hX ↔
      (W.components ⊆ X.components ∧ S = W) ∨ (W.VertDisjoint X ∧ S = FinHypergraph.null) := by
  rw [HypergraphTransform.S_X_def, hypergraphXorHT_D_eq, hypergraphXorHT_partialMap,
    hypergraphXor_distSet_eq_iff 𝔛 h0 hWdom]

theorem hypergraphXorHT_S_X_of_subset {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {hWdom : W ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) (hsub : W.components ⊆ X.components) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).S_X X hX = {W} := by
  have hndisj := not_vertDisjoint_of_components_subset hW hsub
  ext S; simp only [mem_hypergraphXorHT_S_X_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim And.right fun h' ↦ absurd h'.1 hndisj, fun h ↦ Or.inl ⟨hsub, h⟩⟩

theorem hypergraphXorHT_S_X_of_vertDisjoint {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {hWdom : W ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) (hdisj : W.VertDisjoint X) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).S_X X hX = {FinHypergraph.null} := by
  have hnsub : ¬ W.components ⊆ X.components :=
    fun hsub ↦ not_vertDisjoint_of_components_subset hW hsub hdisj
  ext S; simp only [mem_hypergraphXorHT_S_X_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.1 hnsub) And.right, fun h ↦ Or.inr ⟨hdisj, h⟩⟩

theorem hypergraphXorHT_S_X_of_neither {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {hWdom : W ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) (hnsub : ¬ W.components ⊆ X.components)
    (hndisj : ¬ W.VertDisjoint X) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).S_X X hX = ∅ := by
  ext S; simp only [mem_hypergraphXorHT_S_X_iff, Finset.notMem_empty, iff_false]
  exact fun h ↦ h.elim (fun h' ↦ hnsub h'.1) (fun h' ↦ hndisj h'.1)

theorem hypergraphXorHT_S_X_eq (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).S_X X hX =
      (have _ := Classical.propDecidable (W.components ⊆ X.components)
       have _ := Classical.propDecidable (W.VertDisjoint X)
       if W.components ⊆ X.components then ({W} : Finset _)
       else if W.VertDisjoint X then {FinHypergraph.null} else ∅) := by
  classical
  change _ = have _ := Classical.propDecidable (W.components ⊆ X.components)
    have _ := Classical.propDecidable (W.VertDisjoint X)
    if W.components ⊆ X.components then ({W} : Finset _)
    else if W.VertDisjoint X then {FinHypergraph.null} else ∅
  rw [Subsingleton.elim (Classical.propDecidable (W.components ⊆ X.components)) inferInstance,
    Subsingleton.elim (Classical.propDecidable (W.VertDisjoint X)) inferInstance]
  split_ifs with hsub hdisj
  · exact hypergraphXorHT_S_X_of_subset hX hsub
  · exact hypergraphXorHT_S_X_of_vertDisjoint hX hdisj
  · exact hypergraphXorHT_S_X_of_neither hX hsub hdisj

@[simp, grind =] theorem hypergraphXorHT_apply (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).apply X hX =
      (have _ := Classical.propDecidable (W.components ⊆ X.components ∨ W.VertDisjoint X)
       if W.components ⊆ X.components ∨ W.VertDisjoint X then X.compSymmDiff W else X) := by rfl

theorem hypergraphXorHT_apply_of_subset {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {hWdom : W ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) (hsub : W.components ⊆ X.components) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).apply X hX = X.directDiff W := by
  classical
  rw [hypergraphXorHT_apply]
  split_ifs with h
  · exact FinHypergraph.compSymmDiff_eq_directDiff hsub
  · exact absurd (Or.inl hsub) h

theorem hypergraphXorHT_apply_of_vertDisjoint {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {hWdom : W ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) (hdisj : W.VertDisjoint X) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).apply X hX = X.oplus W := by
  classical
  rw [hypergraphXorHT_apply]
  split_ifs with h
  · exact FinHypergraph.compSymmDiff_eq_oplus hdisj
  · exact absurd (Or.inr hdisj) h

theorem hypergraphXorHT_apply_of_neither {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {hWdom : W ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).dom) (hnsub : ¬ W.components ⊆ X.components)
    (hndisj : ¬ W.VertDisjoint X) :
    (hypergraphXorHT W hW 𝔛 h0 hWdom).apply X hX = X := by
  classical
  rw [hypergraphXorHT_apply]
  split_ifs with h
  · exact absurd h (not_or.mpr ⟨hnsub, hndisj⟩)
  · rfl

theorem mem_hypergraphXorHT_support_iff (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) {X : FinHypergraph V M loops} :
    X ∈ (hypergraphXorHT W hW 𝔛 h0 hWdom).support ↔
      X ∈ 𝔛 ∧ (W.components ⊆ X.components ∨ W.VertDisjoint X) := by
  let T := hypergraphXorHT W hW 𝔛 h0 hWdom
  refine ⟨fun hmem ↦ ?_, fun ⟨hX, h⟩ ↦ (T.mem_support_iff_S_X_nonempty hX).mpr ?_⟩
  · have hX := T.support_subset_dom hmem
    obtain ⟨S, hS⟩ := (T.mem_support_iff_S_X_nonempty hX).mp hmem
    rw [mem_hypergraphXorHT_S_X_iff] at hS
    exact ⟨hX, hS.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
  · rcases h with hsub | hdisj
    · exact ⟨W, (mem_hypergraphXorHT_S_X_iff W hW 𝔛 h0 hWdom hX).mpr (Or.inl ⟨hsub, rfl⟩)⟩
    · exact ⟨FinHypergraph.null,
        (mem_hypergraphXorHT_S_X_iff W hW 𝔛 h0 hWdom hX).mpr (Or.inr ⟨hdisj, rfl⟩)⟩

/-- Greatestness of `hypergraphXorDist W = {𝒩, W}`: any hypergraph transformation whose partial
map equals `partialHypergraphXor W 𝔛` has distinguished set contained in `hypergraphXorDist W`
(`prop:HadT`). -/
theorem hypergraphXorHT_dist_greatest {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {T' : HypergraphTransform V M loops}
    (hmap : T'.partialMap = partialHypergraphXor W 𝔛) :
    T'.dist ⊆ hypergraphXorDist W := by
  intro T hT
  have hTdom : T ∈ (partialHypergraphXor W 𝔛).dom := by rw [← hmap]; exact T'.dist_subset_dom hT
  have hdisjC : T.CompDisjoint ((partialHypergraphXor W 𝔛).apply T hTdom) := by
    have h := T'.compDisjoint_apply_of_mem_dist hT
    simpa [HypergraphTransform.apply_def, hmap] using h
  rw [FinHypergraph.compDisjoint_iff, Finset.disjoint_left] at hdisjC
  by_cases hsub : W.components ⊆ T.components
  · rw [partialHypergraphXor_apply_eq_directDiff_of_subset hTdom hsub] at hdisjC
    have hTsubW : T.components ⊆ W.components := fun C hCT ↦ by_contra fun hCW ↦
      hdisjC hCT (FinHypergraph.mem_directDiff_components_iff.mpr ⟨hCT, hCW⟩)
    exact Or.inr (FinHypergraph.eq_of_components_eq (Finset.Subset.antisymm hTsubW hsub))
  · by_cases hdisj : W.VertDisjoint T
    · rw [partialHypergraphXor_apply_eq_oplus_of_vertDisjoint hTdom hdisj,
        FinHypergraph.oplus_eq_union] at hdisjC
      have hT0 : T.components = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun C hCT ↦
        hdisjC hCT ((FinHypergraph.mem_components_union_of_vertDisjoint hdisj.symm).mpr
          (Or.inl hCT))
      exact Or.inl (FinHypergraph.components_eq_empty_iff.mp hT0)
    · rw [partialHypergraphXor_apply_of_neither hTdom hsub hdisj] at hdisjC
      have hT0 : T.components = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun C hCT ↦ hdisjC hCT hCT
      exact Or.inl (FinHypergraph.components_eq_empty_iff.mp hT0)

/-- Corollary of greatestness: adjoining `T` to `hypergraphXorDist W` as a hypergraph
transformation for `partialHypergraphXor W 𝔛` forces `T ∈ hypergraphXorDist W` (`prop:HadT`). -/
theorem mem_hypergraphXorDist_of_isHypergraphTransform_union {W T : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)}
    (hHT : IsHypergraphTransform (partialHypergraphXor W 𝔛) (hypergraphXorDist W ∪ {T})) :
    T ∈ hypergraphXorDist W :=
  hypergraphXorHT_dist_greatest
    (T' := ⟨partialHypergraphXor W 𝔛, hypergraphXorDist W ∪ {T}, hHT⟩) rfl
    (Set.mem_union_right _ (Set.mem_singleton T))

end HypergraphXor

/-! ### Hypergraph Addition Transformation (`def:HaT`, `prop:HaT`, and Remark) -/

section HypergraphAdd

variable {V M : Type*} {loops : Bool}

/-- The *hypergraph addition partial transformation* `π^+_W : 𝔛 → 𝔛_univ` mapping `X` to
`X.oplus W` when `W.VertDisjoint X`, and fixing `X` otherwise (`def:HaT`). -/
noncomputable def partialHypergraphAdd (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : PartialTransform V M loops where
  dom := 𝔛
  toFun X :=
    have _ := Classical.propDecidable (W.VertDisjoint X.1)
    if W.VertDisjoint X.1 then X.1.oplus W else X.1

lemma partialHypergraphAdd_def (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) :
    partialHypergraphAdd W 𝔛 =
      { dom := 𝔛
        toFun := fun X ↦
          have _ := Classical.propDecidable (W.VertDisjoint X.1)
          if W.VertDisjoint X.1 then X.1.oplus W else X.1 } := by rfl

@[simp, grind =] theorem partialHypergraphAdd_dom (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) : (partialHypergraphAdd W 𝔛).dom = 𝔛 := by rfl

@[simp, grind =] theorem partialHypergraphAdd_apply (W : FinHypergraph V M loops)
    (𝔛 : Set (FinHypergraph V M loops)) {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphAdd W 𝔛).dom) :
    (partialHypergraphAdd W 𝔛).apply X hX =
      (have _ := Classical.propDecidable (W.VertDisjoint X)
       if W.VertDisjoint X then X.oplus W else X) := by rfl

theorem partialHypergraphAdd_apply_of_vertDisjoint {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphAdd W 𝔛).dom) (hdisj : W.VertDisjoint X) :
    (partialHypergraphAdd W 𝔛).apply X hX = X.oplus W := by
  rw [partialHypergraphAdd_apply]; split_ifs; rfl

theorem partialHypergraphAdd_apply_of_not_vertDisjoint {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)} {X : FinHypergraph V M loops}
    (hX : X ∈ (partialHypergraphAdd W 𝔛).dom) (hndisj : ¬ W.VertDisjoint X) :
    (partialHypergraphAdd W 𝔛).apply X hX = X := by
  rw [partialHypergraphAdd_apply]; split_ifs; rfl

theorem partialHypergraphAdd_apply_null {W : FinHypergraph V M loops}
    {𝔛 : Set (FinHypergraph V M loops)}
    (h0 : FinHypergraph.null ∈ (partialHypergraphAdd W 𝔛).dom) :
    (partialHypergraphAdd W 𝔛).apply FinHypergraph.null h0 = W := by
  rw [partialHypergraphAdd_apply_of_vertDisjoint h0 (FinHypergraph.vertDisjoint_null W),
    FinHypergraph.oplus_eq_union, FinHypergraph.null_union]

/-- The distinguished set `𝒮⁺ := {𝒩}` for `partialHypergraphAdd W 𝔛` (`prop:HaT`). -/
def hypergraphAddDist : Set (FinHypergraph V M loops) := {FinHypergraph.null}

lemma hypergraphAddDist_def :
    (hypergraphAddDist : Set (FinHypergraph V M loops)) = {FinHypergraph.null} := by rfl

@[simp, grind =] theorem mem_hypergraphAddDist_iff {S : FinHypergraph V M loops} :
    S ∈ (hypergraphAddDist : Set (FinHypergraph V M loops)) ↔ S = FinHypergraph.null := by
  rw [hypergraphAddDist_def]; rfl

/-- The `𝒮⁺`-maximal subset `D⁺_X := {𝒩}` for `hypergraphAddHT` (`prop:HaT`). -/
def hypergraphAddMaxSubset : Finset (FinHypergraph V M loops) := {FinHypergraph.null}

lemma hypergraphAddMaxSubset_def :
    (hypergraphAddMaxSubset : Finset (FinHypergraph V M loops)) = {FinHypergraph.null} := by rfl

@[simp, grind =] theorem mem_hypergraphAddMaxSubset_iff {S : FinHypergraph V M loops} :
    S ∈ (hypergraphAddMaxSubset : Finset (FinHypergraph V M loops)) ↔
      S = FinHypergraph.null := by
  rw [hypergraphAddMaxSubset_def, Finset.mem_singleton]

theorem hypergraphAddDist_isCompMaxSubset (X : FinHypergraph V M loops) :
    IsCompMaxSubset (hypergraphAddDist : Set (FinHypergraph V M loops)) X
      hypergraphAddMaxSubset := by
  refine ⟨fun S hS ↦ ?_, fun A hA B hB hne ↦ ?_, fun _ ↦ ?_, fun S hS ↦ ?_, fun S hS _ ↦ ?_⟩
  · rw [Finset.mem_coe, mem_hypergraphAddMaxSubset_iff] at hS; exact hS
  · rw [Finset.mem_coe, mem_hypergraphAddMaxSubset_iff] at hA hB
    exact absurd (hA.trans hB.symm) hne
  · exact mem_hypergraphAddMaxSubset_iff.mpr rfl
  · rw [mem_hypergraphAddMaxSubset_iff] at hS; subst hS; simp [FinHypergraph.null_components]
  · rw [mem_hypergraphAddDist_iff] at hS; subst hS
    exact ⟨FinHypergraph.null, mem_hypergraphAddMaxSubset_iff.mpr rfl, by simp⟩

theorem hypergraphAddDist_isCompMax {𝔛 : Set (FinHypergraph V M loops)}
    (h0 : FinHypergraph.null ∈ 𝔛) :
    IsCompMax (hypergraphAddDist : Set (FinHypergraph V M loops)) 𝔛 :=
  ⟨fun _ hS ↦ (mem_hypergraphAddDist_iff.mp hS).symm ▸ h0,
   fun X _ ↦ ⟨hypergraphAddMaxSubset, hypergraphAddDist_isCompMaxSubset X⟩⟩

private lemma hypergraphAdd_distSet_eq_iff {W X S : FinHypergraph V M loops}
    (𝔛 : Set (FinHypergraph V M loops)) (h0 : FinHypergraph.null ∈ 𝔛) :
    S ∈ distSet (partialHypergraphAdd W 𝔛) hypergraphAddMaxSubset X ↔
      W.VertDisjoint X ∧ S = FinHypergraph.null := by
  have h0dom : FinHypergraph.null ∈ (partialHypergraphAdd W 𝔛).dom :=
    partialHypergraphAdd_dom W 𝔛 ▸ h0
  rw [mem_distSet_iff, mem_hypergraphAddMaxSubset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, hSdom, hdisj⟩
    rw [partialHypergraphAdd_apply_null hSdom, FinHypergraph.directDiff_null] at hdisj
    exact ⟨hdisj, rfl⟩
  · rintro ⟨hdisj, rfl⟩
    refine ⟨rfl, h0dom, ?_⟩
    rw [partialHypergraphAdd_apply_null h0dom, FinHypergraph.directDiff_null]; exact hdisj

/-- Proof that `(partialHypergraphAdd W 𝔛, hypergraphAddDist)` is a hypergraph transformation
whenever `W ≠ null` and `null ∈ 𝔛` (`prop:HaT`; note `W ∈ 𝔛` is not required). -/
theorem partialHypergraphAdd_isHypergraphTransform (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) :
    IsHypergraphTransform (partialHypergraphAdd W 𝔛) hypergraphAddDist := by
  have hmax : IsCompMax (hypergraphAddDist : Set (FinHypergraph V M loops))
      (partialHypergraphAdd W 𝔛).dom := hypergraphAddDist_isCompMax h0
  have h0dom : FinHypergraph.null ∈ (partialHypergraphAdd W 𝔛).dom :=
    partialHypergraphAdd_dom W 𝔛 ▸ h0
  refine ⟨hmax.1, ⟨fun S hS ↦ ?_, fun _ ↦ ?_⟩, hmax, fun X hX ↦ ?_⟩
  · rw [mem_hypergraphAddDist_iff] at hS; subst hS; exact FinHypergraph.null_compDisjoint _
  · rw [partialHypergraphAdd_apply_null h0dom]; exact hW
  · dsimp only
    rw [compMaxSubset_eq hmax hX (hypergraphAddDist_isCompMaxSubset X)]
    set S_X := distSet (partialHypergraphAdd W 𝔛) hypergraphAddMaxSubset X
    by_cases hdisj : W.VertDisjoint X
    · have hSX : S_X = {FinHypergraph.null} := by
        ext S; rw [hypergraphAdd_distSet_eq_iff 𝔛 h0, Finset.mem_singleton]
        exact ⟨And.right, fun h ↦ ⟨hdisj, h⟩⟩
      have himg : (partialHypergraphAdd W 𝔛).imageFinset S_X = {W} := by
        rw [hSX, PartialTransform.imageFinset_singleton h0dom, partialHypergraphAdd_apply_null]
      rw [himg, hSX]
      refine ⟨by simp, by simp, ?_⟩
      rw [partialHypergraphAdd_apply_of_vertDisjoint hX hdisj,
        FinHypergraph.directSum_singleton, FinHypergraph.directSum_singleton,
        FinHypergraph.directDiff_null]
    · have hSX : S_X = ∅ := by
        ext S; simp only [Finset.notMem_empty, iff_false]
        rw [hypergraphAdd_distSet_eq_iff 𝔛 h0]; exact fun h ↦ hdisj h.1
      rw [hSX, PartialTransform.imageFinset_empty]
      refine ⟨by simp, by simp, ?_⟩
      rw [partialHypergraphAdd_apply_of_not_vertDisjoint hX hdisj, FinHypergraph.directSum_empty,
        FinHypergraph.directDiff_null, FinHypergraph.oplus_eq_union, FinHypergraph.union_null]

/-- The hypergraph addition hypergraph transformation `𝒯⁺_W := (𝔛, π⁺_W, {𝒩})` (`prop:HaT`). -/
noncomputable def hypergraphAddHT (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (h0 : FinHypergraph.null ∈ 𝔛) :
    HypergraphTransform V M loops where
  partialMap := partialHypergraphAdd W 𝔛
  dist := hypergraphAddDist
  isHT := partialHypergraphAdd_isHypergraphTransform W hW 𝔛 h0

@[simp, grind =] theorem hypergraphAddHT_partialMap (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).partialMap = partialHypergraphAdd W 𝔛 := by rfl

@[simp, grind =] theorem hypergraphAddHT_dom (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).dom = 𝔛 := by rfl

@[simp, grind =] theorem hypergraphAddHT_dist (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).dist = hypergraphAddDist := by rfl

@[simp, grind =] theorem hypergraphAddHT_D_eq (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) :
    (hypergraphAddHT W hW 𝔛 h0).D X hX = hypergraphAddMaxSubset :=
  compMaxSubset_eq _ hX (hypergraphAddDist_isCompMaxSubset X)

@[simp, grind =] theorem mem_hypergraphAddHT_S_X_iff (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) {X S : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) :
    S ∈ (hypergraphAddHT W hW 𝔛 h0).S_X X hX ↔
      W.VertDisjoint X ∧ S = FinHypergraph.null := by
  rw [HypergraphTransform.S_X_def, hypergraphAddHT_D_eq, hypergraphAddHT_partialMap,
    hypergraphAdd_distSet_eq_iff 𝔛 h0]

theorem hypergraphAddHT_S_X_of_vertDisjoint {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) (hdisj : W.VertDisjoint X) :
    (hypergraphAddHT W hW 𝔛 h0).S_X X hX = {FinHypergraph.null} := by
  ext S; simp only [mem_hypergraphAddHT_S_X_iff, Finset.mem_singleton]
  exact ⟨And.right, fun h ↦ ⟨hdisj, h⟩⟩

theorem hypergraphAddHT_S_X_of_not_vertDisjoint {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) (hndisj : ¬ W.VertDisjoint X) :
    (hypergraphAddHT W hW 𝔛 h0).S_X X hX = ∅ := by
  ext S; simp only [mem_hypergraphAddHT_S_X_iff, Finset.notMem_empty, iff_false]
  exact fun h ↦ hndisj h.1

theorem hypergraphAddHT_S_X_eq (W : FinHypergraph V M loops) (hW : W ≠ FinHypergraph.null)
    (𝔛 : Set (FinHypergraph V M loops)) (h0 : FinHypergraph.null ∈ 𝔛)
    {X : FinHypergraph V M loops} (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) :
    (hypergraphAddHT W hW 𝔛 h0).S_X X hX =
      (have _ := Classical.propDecidable (W.VertDisjoint X)
       if W.VertDisjoint X then ({FinHypergraph.null} : Finset _) else ∅) := by
  classical
  change _ = have _ := Classical.propDecidable (W.VertDisjoint X)
    if W.VertDisjoint X then ({FinHypergraph.null} : Finset _) else ∅
  rw [Subsingleton.elim (Classical.propDecidable (W.VertDisjoint X)) inferInstance]
  split_ifs with hdisj
  · exact hypergraphAddHT_S_X_of_vertDisjoint hX hdisj
  · exact hypergraphAddHT_S_X_of_not_vertDisjoint hX hdisj

@[simp, grind =] theorem hypergraphAddHT_apply (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) :
    (hypergraphAddHT W hW 𝔛 h0).apply X hX =
      (have _ := Classical.propDecidable (W.VertDisjoint X)
       if W.VertDisjoint X then X.oplus W else X) := by rfl

theorem hypergraphAddHT_apply_of_vertDisjoint {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) (hdisj : W.VertDisjoint X) :
    (hypergraphAddHT W hW 𝔛 h0).apply X hX = X.oplus W := by
  rw [hypergraphAddHT_apply]; split_ifs; rfl

theorem hypergraphAddHT_apply_of_not_vertDisjoint {W : FinHypergraph V M loops}
    {hW : W ≠ FinHypergraph.null} {𝔛 : Set (FinHypergraph V M loops)}
    {h0 : FinHypergraph.null ∈ 𝔛} {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) (hndisj : ¬ W.VertDisjoint X) :
    (hypergraphAddHT W hW 𝔛 h0).apply X hX = X := by
  rw [hypergraphAddHT_apply]; split_ifs; rfl

theorem mem_hypergraphAddHT_support_iff (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) {X : FinHypergraph V M loops} :
    X ∈ (hypergraphAddHT W hW 𝔛 h0).support ↔ X ∈ 𝔛 ∧ W.VertDisjoint X := by
  let T := hypergraphAddHT W hW 𝔛 h0
  refine ⟨fun hmem ↦ ?_, fun ⟨hX, hdisj⟩ ↦ (T.mem_support_iff_S_X_nonempty hX).mpr
      ⟨FinHypergraph.null, (mem_hypergraphAddHT_S_X_iff W hW 𝔛 h0 hX).mpr ⟨hdisj, rfl⟩⟩⟩
  have hX := T.support_subset_dom hmem
  obtain ⟨S, hS⟩ := (T.mem_support_iff_S_X_nonempty hX).mp hmem
  rw [mem_hypergraphAddHT_S_X_iff] at hS
  exact ⟨hX, hS.1⟩

theorem hypergraphAddDist_ne_hypergraphXorDist {W : FinHypergraph V M loops}
    (hW : W ≠ FinHypergraph.null) :
    (hypergraphAddDist : Set (FinHypergraph V M loops)) ≠ hypergraphXorDist W := fun hEq ↦ by
  have hmem : W ∈ (hypergraphAddDist : Set (FinHypergraph V M loops)) := by
    rw [hEq]; exact Or.inr rfl
  exact hW (mem_hypergraphAddDist_iff.mp hmem)

/-- `hypergraphAddDist = {𝒩}` is not upward closed with respect to
`hypergraphXorDist W = {𝒩, W}` whenever `W ≠ 𝒩`, since `𝒩 ∈ 𝒮⁺`, `W ∈ 𝒮`,
`𝒞(𝒩) ⊆ 𝒞(W)`, and `W ∉ 𝒮⁺` (equivalently via `eq_of_null_mem_of_isUpwardClosed`)
(Remark after `prop:HaT`). -/
theorem hypergraphAddDist_not_isUpwardClosed {W : FinHypergraph V M loops}
    (hW : W ≠ FinHypergraph.null) :
    ¬ IsUpwardClosed (hypergraphAddDist (V := V) (M := M) (loops := loops))
      (hypergraphXorDist W) := by
  intro hup
  have hsub : (hypergraphAddDist : Set (FinHypergraph V M loops)) ⊆ hypergraphXorDist W :=
    fun _ hS ↦ Or.inl (mem_hypergraphAddDist_iff.mp hS)
  have h0 : (FinHypergraph.null : FinHypergraph V M loops) ∈ hypergraphAddDist :=
    mem_hypergraphAddDist_iff.mpr rfl
  exact hypergraphAddDist_ne_hypergraphXorDist hW (eq_of_null_mem_of_isUpwardClosed hsub hup h0)

/-- The hypergraph addition transformation `𝒯⁺_W` is not a support reduction of `𝒯_W`
(Remark after `prop:HaT`). -/
theorem hypergraphAddHT_not_isSupportReduction {W : FinHypergraph V M loops}
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    ¬ IsSupportReduction (hypergraphAddHT W hW 𝔛 h0)
      (hypergraphXorHT W hW 𝔛 h0 hWdom) := fun hred ↦
  hypergraphAddDist_not_isUpwardClosed hW (isSupportReduction_iff.mp hred).2.2.1

theorem hypergraphAddHT_support_subset_hypergraphXorHT {W : FinHypergraph V M loops}
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).support ⊆ (hypergraphXorHT W hW 𝔛 h0 hWdom).support := by
  intro X hX; rw [mem_hypergraphAddHT_support_iff] at hX
  exact (mem_hypergraphXorHT_support_iff W hW 𝔛 h0 hWdom).mpr ⟨hX.1, Or.inr hX.2⟩

end HypergraphAdd

/-! ### Concrete Non-Vacuity Witness on `Fin 4` -/

section Witnesses

private def edgeHG {V : Type*} (vs : Finset V) (hvs : 2 ≤ vs.card) :
    FinHypergraph V Unit false :=
  ⟨vs, {⟨vs, (), hvs⟩}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]⟩

private lemma edgeHG_isConnected {V : Type*} (vs : Finset V) (hvs : 2 ≤ vs.card)
    (hne : vs.Nonempty) : (edgeHG vs hvs).IsConnected :=
  ⟨FinHypergraph.ne_null_iff_verts_nonempty.mpr hne, fun _ hu _ hv ↦
    FinHypergraph.VertConnected.of_mem_edges (Finset.mem_singleton_self _) hu hv⟩

/-- Concrete `Fin 4` non-vacuity witness exercising `hypergraphXorHT` (deletion, addition, and
fixed-point actions), `hypergraphAddHT`, `hypergraphAddHT_not_isSupportReduction`, and
`finComponentSpaceSingletonBasis`. -/
theorem exists_nontrivial_hypergraphXor_add_witness :
    ∃ (W X_del X_add X_fix : FinHypergraph (Fin 4) Unit false)
      (hW : W ≠ FinHypergraph.null) (hWconn : W.IsConnected) (hC2conn : X_add.IsConnected)
      (𝔛 : Set (FinHypergraph (Fin 4) Unit false))
      (h0 : FinHypergraph.null ∈ 𝔛) (hWdom : W ∈ 𝔛)
      (hXdel : X_del ∈ 𝔛) (hXadd : X_add ∈ 𝔛) (hXfix : X_fix ∈ 𝔛),
      let T := hypergraphXorHT W hW 𝔛 h0 hWdom
      let Tadd := hypergraphAddHT W hW 𝔛 h0
      let b := finComponentSpaceSingletonBasis (Fin 4) Unit false
      T.apply X_del (hypergraphXorHT_dom W hW 𝔛 h0 hWdom ▸ hXdel) = X_add ∧ X_add ≠ X_del ∧
      T.apply X_add (hypergraphXorHT_dom W hW 𝔛 h0 hWdom ▸ hXadd) = X_del ∧
      T.apply X_fix (hypergraphXorHT_dom W hW 𝔛 h0 hWdom ▸ hXfix) = X_fix ∧
      Tadd.apply X_add (hypergraphAddHT_dom W hW 𝔛 h0 ▸ hXadd) = X_del ∧
      Tadd.apply X_del (hypergraphAddHT_dom W hW 𝔛 h0 ▸ hXdel) = X_del ∧
      ¬ IsSupportReduction Tadd T ∧
      b ⟨W, hWconn⟩ + b ⟨X_add, hC2conn⟩ = X_del.toFinComponentSpace ∧
      X_del.toFinComponentSpace + W.toFinComponentSpace = X_add.toFinComponentSpace ∧
      b.repr X_del.toFinComponentSpace ⟨W, hWconn⟩ = 1 ∧
      b.repr X_add.toFinComponentSpace ⟨W, hWconn⟩ = 0 := by
  let W := edgeHG ({0, 1} : Finset (Fin 4)) (by decide)
  let X_add := edgeHG ({2, 3} : Finset (Fin 4)) (by decide)
  let X_fix := edgeHG ({1, 2} : Finset (Fin 4)) (by decide)
  let X_del := X_add.oplus W
  have hWconn : W.IsConnected := edgeHG_isConnected {0, 1} (by decide) ⟨0, by decide⟩
  have hC2conn : X_add.IsConnected := edgeHG_isConnected {2, 3} (by decide) ⟨2, by decide⟩
  have hXfixConn : X_fix.IsConnected := edgeHG_isConnected {1, 2} (by decide) ⟨1, by decide⟩
  have hW : W ≠ FinHypergraph.null := hWconn.1
  have hdisj : W.VertDisjoint X_add := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have hWcomp : W.components = {W} := hWconn.components_eq_singleton
  have hC2comp : X_add.components = {X_add} := hC2conn.components_eq_singleton
  have hXfixComp : X_fix.components = {X_fix} := hXfixConn.components_eq_singleton
  have hdelComp : ∀ C, C ∈ X_del.components ↔ C = X_add ∨ C = W := fun C ↦ by
    dsimp only [X_del]
    rw [FinHypergraph.oplus_eq_union,
      FinHypergraph.mem_components_union_of_vertDisjoint hdisj.symm,
      hC2comp, hWcomp, Finset.mem_singleton, Finset.mem_singleton]
  have hW_sub_del : W.components ⊆ X_del.components := fun C hC ↦ by
    rw [hWcomp, Finset.mem_singleton] at hC; exact (hdelComp C).mpr (Or.inr hC)
  have hW_ndisj_del : ¬ W.VertDisjoint X_del := fun h ↦ Finset.disjoint_left.mp h
    (by decide : (0 : Fin 4) ∈ W.verts) (by simp [X_del, FinHypergraph.oplus_eq_union, W, edgeHG])
  have hW_nsub_fix : ¬ W.components ⊆ X_fix.components := fun h ↦ by
    have hmem : W ∈ X_fix.components := h (by rw [hWcomp]; exact Finset.mem_singleton_self W)
    rw [hXfixComp, Finset.mem_singleton] at hmem
    have h0mem : (0 : Fin 4) ∈ X_fix.verts := hmem ▸ (by decide : (0 : Fin 4) ∈ W.verts)
    revert h0mem; decide
  have hW_ndisj_fix : ¬ W.VertDisjoint X_fix := fun h ↦
    Finset.disjoint_left.mp h (by decide : (1 : Fin 4) ∈ W.verts)
      (by decide : (1 : Fin 4) ∈ X_fix.verts)
  have hne_add_del : X_add ≠ X_del := fun h ↦ by
    have h0mem : (0 : Fin 4) ∈ X_add.verts :=
      h ▸ (by simp [X_del, FinHypergraph.oplus_eq_union, W, edgeHG] : (0 : Fin 4) ∈ X_del.verts)
    revert h0mem; decide
  have hne_W_add : W ≠ X_add := fun h ↦ by
    have h0mem : (0 : Fin 4) ∈ X_add.verts := h ▸ (by decide : (0 : Fin 4) ∈ W.verts)
    revert h0mem; decide
  let 𝔛 : Set (FinHypergraph (Fin 4) Unit false) := {FinHypergraph.null, W, X_del, X_add, X_fix}
  have h0 : FinHypergraph.null ∈ 𝔛 := Set.mem_insert _ _
  have hWdom : W ∈ 𝔛 := Or.inr (Or.inl rfl)
  have hXdel : X_del ∈ 𝔛 := Or.inr (Or.inr (Or.inl rfl))
  have hXadd : X_add ∈ 𝔛 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hXfix : X_fix ∈ 𝔛 := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨W, X_del, X_add, X_fix, hW, hWconn, hC2conn, 𝔛, h0, hWdom, hXdel, hXadd, hXfix, ?_⟩
  intro T Tadd b
  refine ⟨?_, hne_add_del, ?_, ?_, ?_, ?_,
    hypergraphAddHT_not_isSupportReduction hW 𝔛 h0 hWdom, ?_, ?_, ?_, ?_⟩
  · rw [hypergraphXorHT_apply_of_subset _ hW_sub_del]
    exact (FinHypergraph.add_directDiff_cancel hdisj.symm).symm
  · exact hypergraphXorHT_apply_of_vertDisjoint _ hdisj
  · exact hypergraphXorHT_apply_of_neither _ hW_nsub_fix hW_ndisj_fix
  · exact hypergraphAddHT_apply_of_vertDisjoint _ hdisj
  · exact hypergraphAddHT_apply_of_not_vertDisjoint _ hW_ndisj_del
  · ext C
    rw [Finset.SymmDiffSpace.mem_toFinset_add, finComponentSpaceSingletonBasis_apply,
      finComponentSpaceSingletonBasis_apply, Finset.mem_singleton, Finset.mem_singleton,
      FinHypergraph.mem_toFinComponentSpace_iff, hdelComp]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact Or.inr (congrArg Subtype.val h1)
      · exact Or.inl (congrArg Subtype.val h2)
    · rintro (hCX | hCW)
      · exact Or.inr
          ⟨Subtype.ext hCX, fun h ↦ hne_W_add ((congrArg Subtype.val h).symm.trans hCX)⟩
      · exact Or.inl
          ⟨Subtype.ext hCW, fun h ↦ hne_W_add (hCW.symm.trans (congrArg Subtype.val h))⟩
  · rw [← FinHypergraph.toFinComponentSpace_compSymmDiff_of_subset hW_sub_del,
      FinHypergraph.compSymmDiff_eq_directDiff hW_sub_del,
      ← FinHypergraph.add_directDiff_cancel hdisj.symm]
  · simp only [b, finComponentSpaceSingletonBasis_repr, Finset.SymmDiffSpace.toFinsupp_apply]
    split_ifs with h
    · rfl
    · exact absurd
        (FinHypergraph.mem_toFinComponentSpace_iff.mpr ((hdelComp W).mpr (Or.inr rfl))) h
  · simp only [b, finComponentSpaceSingletonBasis_repr, Finset.SymmDiffSpace.toFinsupp_apply]
    split_ifs with h
    · rw [FinHypergraph.mem_toFinComponentSpace_iff, hC2comp, Finset.mem_singleton] at h
      exact absurd h hne_W_add
    · rfl

end Witnesses

end Papers.arxiv_2309_13641
