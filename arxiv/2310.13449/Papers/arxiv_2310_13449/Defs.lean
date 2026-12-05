module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# Finitary Hypergraphs, Independence Hypergraphs, and Simplicial/Independence Closures

Combinatorial foundations of finitary hypergraphs on `Hypergraph V`, integer- and natural-graded
hyperedge subtypes, hypergraph morphisms, independence hypergraphs, full-subcategory embeddings of
simplicial complexes and independence hypergraphs into hypergraphs, and the associated and
lower-associated simplicial/independence closure functors from `arXiv:2310.13449v1` under standard
Lean axioms.

## Main declarations

- **Finitary hypergraphs and graded hyperedges**: `finEdges`, `finEdgesOfDim`, `EdgeOfDim`,
  `IntDimEdge`, `isEmpty_intDimEdge_of_neg`, `intDimEdgeNatEquiv`, `IsFinsetHypergraph`,
  `ofFinsets`.
- **Hypergraph morphisms**: `HypergraphHom`, `HypergraphHom.map_edge`,
  `HypergraphHom.map_finEdges`, `HypergraphHom.ofMapFinEdgesCoe`, `HypergraphHom.id`,
  `HypergraphHom.comp`, `HypergraphHom.ofLE`.
- **Independence hypergraphs and simplicial bridge**: `IndependenceHypergraph`,
  `IndependenceHypergraph.Hom`, `IndependenceHypergraph.toHypergraph`,
  `IndependenceHypergraph.Hom.equivHypergraphHom`, `simplicialToHypergraph`,
  `simplicialMapEquivHypergraphHom`.
- **Subclasses and closure operators**: `IsSimplicialHypergraph`, `IsIndependenceHypergraph`,
  `upperSimplicial`, `lowerSimplicial`, `upperIndependence`, `lowerIndependence`, universal
  adjunction characterization lemmas, and functoriality in `HypergraphHom`.

## Source correspondence

- Section 3 (`main.tex`, lines 517–549, 681–697): `finEdges`,
  `finEdgesOfDim`, `EdgeOfDim`, `IntDimEdge`, `IsFinsetHypergraph`, `ofFinsets`, `HypergraphHom`,
  `IndependenceHypergraph`, `IndependenceHypergraph.Hom`, `simplicialToHypergraph`,
  `IsSimplicialHypergraph`, `IsIndependenceHypergraph`, `simplicialMapEquivHypergraphHom`,
  `IndependenceHypergraph.Hom.equivHypergraphHom`.
- Section 4.2 (`\label{le-5.a}`, lines 1316–1357,
  1568–1589): `upperSimplicial`, `lowerSimplicial`, `upperIndependence`, `lowerIndependence`,
  `lowerSimplicial_le_upperSimplicial`, `lowerIndependence_le_upperIndependence`,
  `HypergraphHom.lowerSimplicial`, `HypergraphHom.upperSimplicial`,
  `HypergraphHom.lowerIndependence`, `HypergraphHom.upperIndependence`,
  `HypergraphHom.comp_lowerSimplicial_toHypergraph`,
  `HypergraphHom.upperSimplicial_comp_toHypergraph`,
  `HypergraphHom.comp_lowerIndependence_toHypergraph`,
  `HypergraphHom.upperIndependence_comp_toHypergraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13449

open scoped Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Finitary hypergraphs on `Hypergraph V`, graded hyperedges, and morphisms -/

section FinEdges
variable {V : Type*}

/-- Nonempty finite subsets `$\sigma : \mathrm{Finset}\,V$` whose underlying set is a hyperedge of
`$H$`. -/
def finEdges (H : Hypergraph V) : Set (Finset V) :=
  {σ : Finset V | σ.Nonempty ∧ (σ : Set V) ∈ E(H)}
lemma finEdges_def (H : Hypergraph V) :
    finEdges H = {σ : Finset V | σ.Nonempty ∧ (σ : Set V) ∈ E(H)} := rfl
@[simp, grind =] theorem mem_finEdges_iff {H : Hypergraph V} {σ : Finset V} :
    σ ∈ finEdges H ↔ σ.Nonempty ∧ (σ : Set V) ∈ E(H) := Iff.rfl
@[simp] theorem finEdges_bot : finEdges (⊥ : Hypergraph V) = ∅ := by ext σ; simp
@[simp] theorem finEdges_trivialOn (s : Set V) : finEdges (Hypergraph.trivialOn s) = ∅ := by
  ext σ; simp

/-- The set of `$n$`-hyperedges of `$H$`: finite subsets `$\sigma$` in `$E(H)$` of cardinality
`$n + 1$`. -/
def finEdgesOfDim (H : Hypergraph V) (n : ℕ) : Set (Finset V) :=
  {σ : Finset V | (σ : Set V) ∈ E(H) ∧ σ.card = n + 1}
lemma finEdgesOfDim_def (H : Hypergraph V) (n : ℕ) :
    finEdgesOfDim H n = {σ : Finset V | (σ : Set V) ∈ E(H) ∧ σ.card = n + 1} := rfl
@[simp, grind =] theorem mem_finEdgesOfDim_iff {H : Hypergraph V} {n : ℕ} {σ : Finset V} :
    σ ∈ finEdgesOfDim H n ↔ (σ : Set V) ∈ E(H) ∧ σ.card = n + 1 := Iff.rfl
/-- Every `$n$`-hyperedge has cardinality `$n + 1$`, hence is nonempty and lies in
`finEdges H`. -/
theorem finEdgesOfDim_subset_finEdges (H : Hypergraph V) (n : ℕ) :
    finEdgesOfDim H n ⊆ finEdges H := fun _ ⟨he, hc⟩ ↦ ⟨Finset.card_pos.mp (by omega), he⟩

/-- Bundled type of `$n$`-hyperedges of `$H$`, of cardinality `$n + 1$` in `$E(H)$`. -/
def EdgeOfDim (H : Hypergraph V) (n : ℕ) : Type _ :=
  {σ : Finset V // (σ : Set V) ∈ E(H) ∧ σ.card = n + 1}
lemma edgeOfDim_def (H : Hypergraph V) (n : ℕ) :
    EdgeOfDim H n = {σ : Finset V // (σ : Set V) ∈ E(H) ∧ σ.card = n + 1} := rfl

namespace EdgeOfDim
/-- Two `$n$`-hyperedges are equal iff their underlying `Finset V`s are equal. -/
@[ext] theorem ext {H : Hypergraph V} {n : ℕ} {e₁ e₂ : EdgeOfDim H n}
    (h : e₁.val = e₂.val) : e₁ = e₂ := Subtype.ext h
/-- The underlying set of an `$n$`-hyperedge belongs to `$E(H)$`. -/
theorem mem_edgeSet {H : Hypergraph V} {n : ℕ} (e : EdgeOfDim H n) :
    (e.val : Set V) ∈ E(H) := e.2.1
/-- An `$n$`-hyperedge has cardinality `$n + 1$`. -/
theorem card_eq {H : Hypergraph V} {n : ℕ} (e : EdgeOfDim H n) : e.val.card = n + 1 := e.2.2
/-- Every `$n$`-hyperedge is nonempty since its cardinality is `$n + 1$`. -/
theorem nonempty {H : Hypergraph V} {n : ℕ} (e : EdgeOfDim H n) : e.val.Nonempty :=
  Finset.card_pos.mp (by have := e.card_eq; omega)
/-- Every `$n$`-hyperedge belongs to `finEdges H`. -/
theorem mem_finEdges {H : Hypergraph V} {n : ℕ} (e : EdgeOfDim H n) :
    e.val ∈ finEdges H := ⟨e.nonempty, e.mem_edgeSet⟩
/-- Every `$n$`-hyperedge belongs to `finEdgesOfDim H n`. -/
theorem mem_finEdgesOfDim {H : Hypergraph V} {n : ℕ} (e : EdgeOfDim H n) :
    e.val ∈ finEdgesOfDim H n := e.2
end EdgeOfDim

/-- Bundled `$k$`-hyperedges of `$H$` for `$k : \mathbb{Z}$`: nonempty finite edges of `$H$` with
`$(\sigma.\mathrm{card} : \mathbb{Z}) = k + 1$` (automatically empty when `$k < 0$`). -/
def IntDimEdge (H : Hypergraph V) (k : ℤ) : Type _ :=
  {σ : Finset V // σ ∈ finEdges H ∧ (σ.card : ℤ) = k + 1}
lemma intDimEdge_def (H : Hypergraph V) (k : ℤ) :
    IntDimEdge H k = {σ : Finset V // σ ∈ finEdges H ∧ (σ.card : ℤ) = k + 1} := rfl

namespace IntDimEdge
/-- Two integer-graded `$k$`-hyperedges are equal iff their underlying `Finset V`s are equal. -/
@[ext] theorem ext {H : Hypergraph V} {k : ℤ} {e₁ e₂ : IntDimEdge H k}
    (h : e₁.val = e₂.val) : e₁ = e₂ := Subtype.ext h
/-- Every `$k$`-hyperedge belongs to `finEdges H`. -/
theorem mem_finEdges {H : Hypergraph V} {k : ℤ} (e : IntDimEdge H k) :
    e.val ∈ finEdges H := e.2.1
/-- Every `$k$`-hyperedge is nonempty. -/
theorem nonempty {H : Hypergraph V} {k : ℤ} (e : IntDimEdge H k) : e.val.Nonempty :=
  e.mem_finEdges.1
/-- The underlying set of a `$k$`-hyperedge belongs to `$E(H)$`. -/
theorem mem_edgeSet {H : Hypergraph V} {k : ℤ} (e : IntDimEdge H k) :
    (e.val : Set V) ∈ E(H) := e.mem_finEdges.2
/-- An integer-graded `$k$`-hyperedge satisfies `$(\sigma.\mathrm{card} : \mathbb{Z}) = k + 1$`. -/
theorem card_eq {H : Hypergraph V} {k : ℤ} (e : IntDimEdge H k) :
    (e.val.card : ℤ) = k + 1 := e.2.2
end IntDimEdge

/-- For `$k < 0$`, there are no `$k$`-hyperedges since nonempty finite sets have positive
cardinality. -/
theorem isEmpty_intDimEdge_of_neg {H : Hypergraph V} {k : ℤ} (hk : k < 0) :
    IsEmpty (IntDimEdge H k) :=
  ⟨fun e ↦ by
    have hpos : 0 < e.val.card := Finset.card_pos.mpr e.nonempty
    have hc := e.card_eq; omega⟩

/-- Typeclass witness that `IntDimEdge H k` is empty whenever `Fact (k < 0)` holds. -/
instance instIsEmptyIntDimEdgeOfNeg (H : Hypergraph V) (k : ℤ) [Fact (k < 0)] :
    IsEmpty (IntDimEdge H k) :=
  isEmpty_intDimEdge_of_neg Fact.out

/-- Canonical equivalence between integer-graded `$(n : \mathbb{Z})$`-hyperedges and natural-graded
`$n$`-hyperedges. -/
def intDimEdgeNatEquiv (H : Hypergraph V) (n : ℕ) : IntDimEdge H (n : ℤ) ≃ EdgeOfDim H n where
  toFun e := ⟨e.val, e.mem_edgeSet, by have hc := e.card_eq; omega⟩
  invFun e := ⟨e.val, e.mem_finEdges, by have hc := e.card_eq; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem intDimEdgeNatEquiv_apply (H : Hypergraph V) (n : ℕ) (σ : Finset V) (h) :
    intDimEdgeNatEquiv H n ⟨σ, h⟩ = ⟨σ, h.1.2, by have := h.2; omega⟩ := rfl
@[simp] theorem intDimEdgeNatEquiv_symm_apply (H : Hypergraph V) (n : ℕ) (σ : Finset V) (h) :
    (intDimEdgeNatEquiv H n).symm ⟨σ, h⟩ =
      ⟨σ, ⟨Finset.card_pos.mp (by omega), h.1⟩, by have := h.2; omega⟩ := rfl
@[simp] theorem val_intDimEdgeNatEquiv {H : Hypergraph V} {n : ℕ} (e : IntDimEdge H (n : ℤ)) :
    (intDimEdgeNatEquiv H n e).val = e.val := rfl
@[simp] theorem val_intDimEdgeNatEquiv_symm {H : Hypergraph V} {n : ℕ} (e : EdgeOfDim H n) :
    ((intDimEdgeNatEquiv H n).symm e).val = e.val := rfl

/-- `$H$` is a *finset hypergraph* if `$V(H) = \mathrm{Set.univ}$` and all hyperedges are finite
and nonempty. -/
def IsFinsetHypergraph (H : Hypergraph V) : Prop :=
  V(H) = Set.univ ∧ ∀ e ∈ E(H), e.Finite ∧ e.Nonempty
lemma isFinsetHypergraph_def (H : Hypergraph V) :
    IsFinsetHypergraph H ↔ V(H) = Set.univ ∧ ∀ e ∈ E(H), e.Finite ∧ e.Nonempty := Iff.rfl
@[grind =] theorem isFinsetHypergraph_iff {H : Hypergraph V} :
    IsFinsetHypergraph H ↔ V(H) = Set.univ ∧ ∀ e ∈ E(H), e.Finite ∧ e.Nonempty := Iff.rfl

/-- Construct a finitary hypergraph on `$V$` from a family of finite subsets, retaining nonempty
members. -/
def ofFinsets (S : Set (Finset V)) : Hypergraph V :=
  ⟨Set.univ, (↑) '' {σ ∈ S | σ.Nonempty}, fun _ _ ↦ Set.subset_univ _⟩
lemma ofFinsets_def (S : Set (Finset V)) :
    ofFinsets S = ⟨Set.univ, (↑) '' {σ ∈ S | σ.Nonempty}, fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem ofFinsets_vertexSet (S : Set (Finset V)) : V(ofFinsets S) = Set.univ := rfl
theorem ofFinsets_edgeSet (S : Set (Finset V)) :
    E(ofFinsets S) = (↑) '' {σ ∈ S | σ.Nonempty} := rfl
@[simp, grind =] theorem coe_mem_ofFinsets_edgeSet_iff {S : Set (Finset V)} {σ : Finset V} :
    (σ : Set V) ∈ E(ofFinsets S) ↔ σ ∈ S ∧ σ.Nonempty := by
  rw [ofFinsets_edgeSet]
  exact ⟨fun ⟨τ, hτ, hEq⟩ ↦ Finset.coe_injective hEq ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
/-- Every hypergraph constructed via `ofFinsets` is a finset hypergraph. -/
@[simp] theorem isFinsetHypergraph_ofFinsets (S : Set (Finset V)) :
    IsFinsetHypergraph (ofFinsets S) := by
  refine ⟨rfl, ?_⟩; rintro _ ⟨σ, ⟨-, hne⟩, rfl⟩
  exact ⟨σ.finite_toSet, Finset.coe_nonempty.mpr hne⟩
/-- The finite hyperedges of `ofFinsets S` are precisely the nonempty members of `$S$`. -/
@[simp] theorem finEdges_ofFinsets (S : Set (Finset V)) :
    finEdges (ofFinsets S) = {σ ∈ S | σ.Nonempty} := by ext σ; simp [and_comm]
/-- When every member of `$S$` is nonempty, `finEdges (ofFinsets S) = S`. -/
theorem finEdges_ofFinsets_of_nonempty {S : Set (Finset V)} (hS : ∀ σ ∈ S, σ.Nonempty) :
    finEdges (ofFinsets S) = S := by
  ext σ; simp only [finEdges_ofFinsets, Set.mem_sep_iff, and_iff_left_iff_imp]
  exact fun h ↦ hS σ h
/-- Reconstructing a finset hypergraph from its `finEdges` recovers `$H$`. -/
@[simp] theorem ofFinsets_finEdges {H : Hypergraph V} (hH : IsFinsetHypergraph H) :
    ofFinsets (finEdges H) = H := by
  ext x
  · simp [hH.1]
  · refine ⟨fun ⟨σ, ⟨⟨_, he⟩, _⟩, hEq⟩ ↦ hEq ▸ he, fun he ↦ ?_⟩
    obtain ⟨hfin, hne⟩ := hH.2 x he
    have hne' : hfin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
    exact ⟨hfin.toFinset, ⟨⟨hne', by simpa using he⟩, hne'⟩, by simp⟩
/-- Two finset hypergraphs are equal iff their `finEdges` coincide. -/
theorem IsFinsetHypergraph.ext {H₁ H₂ : Hypergraph V} (h₁ : IsFinsetHypergraph H₁)
    (h₂ : IsFinsetHypergraph H₂) (h : finEdges H₁ = finEdges H₂) : H₁ = H₂ := by
  rw [← ofFinsets_finEdges h₁, ← ofFinsets_finEdges h₂, h]
/-- If `$H$` is a finset hypergraph and `finEdges H ⊆ finEdges H'`, then `$E(H) \subseteq
E(H')$`. -/
theorem IsFinsetHypergraph.edgeSet_subset_of_finEdges_subset {H H' : Hypergraph V}
    (hH : IsFinsetHypergraph H) (hsub : finEdges H ⊆ finEdges H') : E(H) ⊆ E(H') := by
  intro e he; obtain ⟨hfin, hne⟩ := hH.2 e he
  simpa using (hsub ⟨(Set.Finite.toFinset_nonempty hfin).mpr hne, by simpa using he⟩).2

end FinEdges

section Hom
variable {V V' V'' V''' : Type*}

/-- A morphism of hypergraphs `$\varphi : H \to H'$` carrying each `$e \in E(H)$` to
`$\varphi '' e \in E(H')$`. -/
@[ext] structure HypergraphHom (H : Hypergraph V) (H' : Hypergraph V') where
  /-- The underlying map on ambient vertex types. -/
  toFun : V → V'
  /-- Every hyperedge maps onto a hyperedge in the codomain. -/
  map_edge' : ∀ ⦃e : Set V⦄, e ∈ E(H) → toFun '' e ∈ E(H')

namespace HypergraphHom
variable {H H₁ H₂ : Hypergraph V} {H' : Hypergraph V'} {H'' : Hypergraph V''}
  {H''' : Hypergraph V'''}

/-- Coercion of hypergraph morphisms to vertex functions. -/
instance instFunLike : FunLike (HypergraphHom H H') V V' where
  coe := toFun
  coe_injective φ ψ _ := by cases φ; cases ψ; congr
@[simp] theorem coe_mk (f : V → V') (hf) :
    ⇑(HypergraphHom.mk f hf : HypergraphHom H H') = f := rfl
/-- A hypergraph morphism maps every hyperedge of `$H$` onto a hyperedge of `$H'$`. -/
theorem map_edge (φ : HypergraphHom H H') {e : Set V} (he : e ∈ E(H)) : φ '' e ∈ E(H') :=
  φ.map_edge' he
/-- A hypergraph morphism maps `$\sigma \in \mathrm{finEdges}\,H$` to
`$\sigma.\mathrm{image}\,\varphi \in \mathrm{finEdges}\,H'$`. -/
theorem map_finEdges [DecidableEq V'] (φ : HypergraphHom H H') {σ : Finset V}
    (hσ : σ ∈ finEdges H) : σ.image φ ∈ finEdges H' := by
  refine ⟨Finset.image_nonempty.mpr hσ.1, ?_⟩; rw [Finset.coe_image]; exact φ.map_edge hσ.2
/-- Construct a hypergraph morphism out of a finset hypergraph without decidable equality. -/
def ofMapFinEdgesCoe (hH : IsFinsetHypergraph H) (f : V → V')
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ finEdges H → ∃ τ ∈ finEdges H', (τ : Set V') = f '' (σ : Set V)) :
    HypergraphHom H H' :=
  ⟨f, fun e he ↦ by
    obtain ⟨hfin, hne⟩ := hH.2 e he
    obtain ⟨τ, hτ, hEq⟩ := hf ⟨(Set.Finite.toFinset_nonempty hfin).mpr hne, by simpa using he⟩
    rw [Set.Finite.coe_toFinset] at hEq; exact hEq ▸ hτ.2⟩
@[simp] theorem coe_ofMapFinEdgesCoe (hH : IsFinsetHypergraph H) (f : V → V') (hf) :
    ⇑(ofMapFinEdgesCoe (H' := H') hH f hf) = f := rfl

/-- The identity morphism on a hypergraph `$H$`. -/
def id (H : Hypergraph V) : HypergraphHom H H := ⟨_root_.id, fun _ he ↦ by simpa using he⟩
@[simp] theorem coe_id (H : Hypergraph V) : ⇑(HypergraphHom.id H) = _root_.id := rfl
@[simp] theorem id_apply (H : Hypergraph V) (v : V) : HypergraphHom.id H v = v := rfl
/-- Composition of hypergraph morphisms. -/
def comp (ψ : HypergraphHom H' H'') (φ : HypergraphHom H H') : HypergraphHom H H'' :=
  ⟨ψ ∘ φ, fun _ he ↦ by rw [Set.image_comp]; exact ψ.map_edge (φ.map_edge he)⟩
@[simp] theorem coe_comp (ψ : HypergraphHom H' H'') (φ : HypergraphHom H H') :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl
@[simp] theorem comp_apply (ψ : HypergraphHom H' H'') (φ : HypergraphHom H H') (v : V) :
    ψ.comp φ v = ψ (φ v) := rfl
@[simp] theorem comp_id (φ : HypergraphHom H H') : φ.comp (HypergraphHom.id H) = φ := by
  ext v; rfl
@[simp] theorem id_comp (φ : HypergraphHom H H') : (HypergraphHom.id H').comp φ = φ := by
  ext v; rfl
@[simp] theorem comp_assoc (χ : HypergraphHom H'' H''') (ψ : HypergraphHom H' H'')
    (φ : HypergraphHom H H') : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext v; rfl
/-- Canonical inclusion morphism induced by the identity on `$V$` when `$E(H_1) \subseteq
E(H_2)$`. -/
def ofLE (h : E(H₁) ⊆ E(H₂)) : HypergraphHom H₁ H₂ := ⟨_root_.id, fun _ he ↦ by simpa using h he⟩
@[simp] theorem coe_ofLE (h : E(H₁) ⊆ E(H₂)) : ⇑(ofLE h) = _root_.id := rfl
@[simp] theorem ofLE_apply (h : E(H₁) ⊆ E(H₂)) (v : V) : ofLE h v = v := rfl

end HypergraphHom
end Hom

/-! ### 2. Independence hypergraphs, simplicial complexes, and full-subcategory bijections -/

/-- An *independence hypergraph* on `$V$`: nonempty finite subsets upward closed under finite
supersets. -/
@[ext] structure IndependenceHypergraph (V : Type*) where
  /-- The nonempty finite vertex subsets belonging to the independence hypergraph. -/
  faces : Set (Finset V)
  /-- Every member of `faces` is nonempty. -/
  nonempty_of_mem : ∀ ⦃σ : Finset V⦄, σ ∈ faces → σ.Nonempty
  /-- Upward closure under finite supersets in `$V$`. -/
  upper_closed : ∀ ⦃σ τ : Finset V⦄, σ ∈ faces → σ ⊆ τ → τ ∈ faces

namespace IndependenceHypergraph
section Lattice
variable {V : Type*}

/-- Membership in an independence hypergraph is membership in `faces`. -/
instance instSetLike : SetLike (IndependenceHypergraph V) (Finset V) where
  coe L := L.faces
  coe_injective L₁ L₂ _ := by cases L₁; cases L₂; congr
@[simp] theorem mem_faces {L : IndependenceHypergraph V} {σ : Finset V} :
    σ ∈ L.faces ↔ σ ∈ L := Iff.rfl
/-- Intersection of two independence hypergraphs. -/
instance instMin : Min (IndependenceHypergraph V) := ⟨fun L₁ L₂ ↦ ⟨L₁.faces ∩ L₂.faces,
  fun _ h ↦ L₁.nonempty_of_mem h.1,
  fun _ _ h hs ↦ ⟨L₁.upper_closed h.1 hs, L₂.upper_closed h.2 hs⟩⟩⟩
/-- Union of two independence hypergraphs. -/
instance instMax : Max (IndependenceHypergraph V) := ⟨fun L₁ L₂ ↦ ⟨L₁.faces ∪ L₂.faces,
  fun _ h ↦ h.elim (fun h₁ ↦ L₁.nonempty_of_mem h₁) (fun h₂ ↦ L₂.nonempty_of_mem h₂),
  fun _ _ h hs ↦ h.elim (fun h₁ ↦ .inl (L₁.upper_closed h₁ hs))
    (fun h₂ ↦ .inr (L₂.upper_closed h₂ hs))⟩⟩
/-- Inclusion order on independence hypergraphs. -/
instance instLE : LE (IndependenceHypergraph V) where le L₁ L₂ := L₁.faces ⊆ L₂.faces
/-- Strict inclusion order on independence hypergraphs. -/
instance instLT : LT (IndependenceHypergraph V) where lt L₁ L₂ := L₁.faces ⊂ L₂.faces
/-- Order on independence hypergraphs agrees with inclusion of face sets. -/
instance instIsConcreteLE : IsConcreteLE (IndependenceHypergraph V) (Finset V) where le_iff := .rfl
/-- Partial order on independence hypergraphs lifted from `faces`. -/
instance instPartialOrder : PartialOrder (IndependenceHypergraph V) :=
  PartialOrder.lift (fun L ↦ L.faces) (fun _ _ ↦ IndependenceHypergraph.ext)
/-- Arbitrary union of independence hypergraphs. -/
instance instSupSet : SupSet (IndependenceHypergraph V) := ⟨fun S ↦ ⟨⋃ L ∈ S, L.faces,
  fun _ h ↦ let ⟨L, _, hL⟩ := Set.mem_iUnion₂.mp h; L.nonempty_of_mem hL,
  fun _ _ h hs ↦ let ⟨L, hS, hL⟩ := Set.mem_iUnion₂.mp h
    Set.mem_iUnion₂.mpr ⟨L, hS, L.upper_closed hL hs⟩⟩⟩
/-- Arbitrary intersection of independence hypergraphs inside `$\Delta[V]$`. -/
instance instInfSet : InfSet (IndependenceHypergraph V) := ⟨fun S ↦
  ⟨(⋂ L ∈ S, L.faces) ∩ {σ | σ.Nonempty}, fun _ h ↦ h.2, fun _ _ h hs ↦
    ⟨Set.mem_iInter₂.mpr fun L hS ↦ L.upper_closed (Set.mem_iInter₂.mp h.1 L hS) hs,
      h.2.mono hs⟩⟩⟩
/-- Largest independence hypergraph `$\Delta[V]$` of all nonempty finite subsets. -/
instance instTop : Top (IndependenceHypergraph V) :=
  ⟨⟨{σ | σ.Nonempty}, fun _ h ↦ h, fun _ _ h hs ↦ h.mono hs⟩⟩
/-- Empty independence hypergraph. -/
instance instBot : Bot (IndependenceHypergraph V) := ⟨⟨∅, fun _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩⟩
/-- Complete join-semilattice structure on `IndependenceHypergraph V`. -/
instance instCompleteSemilatticeSup : CompleteSemilatticeSup (IndependenceHypergraph V) where
  isLUB_sSup _ := .of_image SetLike.coe_subset_coe isLUB_biSup
/-- Complete meet-semilattice structure on `IndependenceHypergraph V`. -/
instance instCompleteSemilatticeInf : CompleteSemilatticeInf (IndependenceHypergraph V) where
  isGLB_sInf _ := ⟨fun _ hL ↦ Set.inter_subset_left.trans (Set.biInter_subset_of_mem hL),
    fun L hL _ hσ ↦ ⟨Set.mem_iInter₂.mpr fun _ hM ↦ hL hM hσ, L.nonempty_of_mem hσ⟩⟩
/-- Complete lattice structure on `IndependenceHypergraph V`. -/
instance instCompleteLattice : CompleteLattice (IndependenceHypergraph V) where
  inf := min
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sup := max
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  le_top L _ hσ := L.nonempty_of_mem hσ
  bot_le _ _ hσ := hσ.elim

@[simp] theorem mem_inf {L₁ L₂ : IndependenceHypergraph V} {σ : Finset V} :
    σ ∈ L₁ ⊓ L₂ ↔ σ ∈ L₁ ∧ σ ∈ L₂ := Iff.rfl
@[simp] theorem mem_sup {L₁ L₂ : IndependenceHypergraph V} {σ : Finset V} :
    σ ∈ L₁ ⊔ L₂ ↔ σ ∈ L₁ ∨ σ ∈ L₂ := Iff.rfl
@[simp] theorem notMem_bot {σ : Finset V} : σ ∉ (⊥ : IndependenceHypergraph V) := id
@[simp] theorem faces_bot : (⊥ : IndependenceHypergraph V).faces = ∅ := rfl
@[simp] theorem mem_top_iff {σ : Finset V} : σ ∈ (⊤ : IndependenceHypergraph V) ↔ σ.Nonempty := .rfl
@[simp] theorem faces_top : (⊤ : IndependenceHypergraph V).faces = {σ : Finset V | σ.Nonempty} :=
  rfl

end Lattice

section Hom
variable {V V' V'' V''' : Type*}

/-- A morphism of independence hypergraphs `$\varphi : L \to L'$` on ambient vertex types. -/
@[ext] structure Hom (L : IndependenceHypergraph V) (L' : IndependenceHypergraph V') where
  /-- The underlying map on ambient vertex types. -/
  toFun : V → V'
  /-- Every face maps onto a face of the target independence hypergraph. -/
  map_face_coe' : ∀ ⦃σ : Finset V⦄, σ ∈ L → ∃ τ ∈ L', (τ : Set V') = toFun '' (σ : Set V)

namespace Hom
variable {L L₁ L₂ : IndependenceHypergraph V} {L' : IndependenceHypergraph V'}
  {L'' : IndependenceHypergraph V''} {L''' : IndependenceHypergraph V'''}

/-- Coercion of morphisms of independence hypergraphs to vertex maps. -/
instance instFunLike : FunLike (Hom L L') V V' where
  coe := toFun
  coe_injective φ ψ _ := by cases φ; cases ψ; congr
@[simp] theorem coe_mk (f : V → V') (hf) : ⇑(Hom.mk f hf : Hom L L') = f := rfl
/-- Under decidable equality on `$V'$`, `$\varphi$` maps `$\sigma \in L$` to
`$\sigma.\mathrm{image}\,\varphi \in L'$`. -/
theorem map_face [DecidableEq V'] (φ : Hom L L') {σ : Finset V} (hσ : σ ∈ L) : σ.image φ ∈ L' := by
  obtain ⟨τ, hτ, hEq⟩ := φ.map_face_coe' hσ
  exact Finset.coe_injective (hEq.trans Finset.coe_image.symm) ▸ hτ
/-- Construct a morphism of independence hypergraphs from `Finset.image` preservation. -/
def ofMapFace [DecidableEq V'] (f : V → V')
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ L → σ.image f ∈ L') : Hom L L' :=
  ⟨f, fun σ hσ ↦ ⟨σ.image f, hf hσ, Finset.coe_image⟩⟩
@[simp] theorem coe_ofMapFace [DecidableEq V'] (f : V → V') (hf) :
    ⇑(ofMapFace f hf : Hom L L') = f := rfl
/-- Identity morphism on an independence hypergraph. -/
def id (L : IndependenceHypergraph V) : Hom L L := ⟨_root_.id, fun σ hσ ↦ ⟨σ, hσ, by simp⟩⟩
@[simp] theorem coe_id (L : IndependenceHypergraph V) : ⇑(Hom.id L) = _root_.id := rfl
@[simp] theorem id_apply (L : IndependenceHypergraph V) (v : V) : Hom.id L v = v := rfl
/-- Composition of morphisms of independence hypergraphs. -/
def comp (ψ : Hom L' L'') (φ : Hom L L') : Hom L L'' := ⟨ψ ∘ φ, fun _ hσ ↦ by
  obtain ⟨τ, hτ, h₁⟩ := φ.map_face_coe' hσ; obtain ⟨ρ, hρ, h₂⟩ := ψ.map_face_coe' hτ
  exact ⟨ρ, hρ, by rw [Set.image_comp]; exact h₂.trans (congrArg (Set.image ψ.toFun) h₁)⟩⟩
@[simp] theorem coe_comp (ψ : Hom L' L'') (φ : Hom L L') : ⇑(ψ.comp φ) = ψ ∘ φ := rfl
@[simp] theorem comp_apply (ψ : Hom L' L'') (φ : Hom L L') (v : V) : ψ.comp φ v = ψ (φ v) := rfl
@[simp] theorem comp_id (φ : Hom L L') : φ.comp (Hom.id L) = φ := by ext v; rfl
@[simp] theorem id_comp (φ : Hom L L') : (Hom.id L').comp φ = φ := by ext v; rfl
@[simp] theorem comp_assoc (χ : Hom L'' L''') (ψ : Hom L' L'') (φ : Hom L L') :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext v; rfl
/-- Inclusion morphism induced by `$L_1 \le L_2$`, acting as the identity on `$V$`. -/
def inclusion (h : L₁ ≤ L₂) : Hom L₁ L₂ := ⟨_root_.id, fun σ hσ ↦ ⟨σ, h hσ, by simp⟩⟩
@[simp] theorem coe_inclusion (h : L₁ ≤ L₂) : ⇑(inclusion h) = _root_.id := rfl
@[simp] theorem inclusion_apply (h : L₁ ≤ L₂) (v : V) : inclusion h v = v := rfl

end Hom

/-- Embed an independence hypergraph `$L$` into `Hypergraph V` as `ofFinsets L.faces`. -/
def toHypergraph (L : IndependenceHypergraph V) : Hypergraph V := ofFinsets L.faces
lemma toHypergraph_def (L : IndependenceHypergraph V) : L.toHypergraph = ofFinsets L.faces := rfl
@[simp] theorem toHypergraph_vertexSet (L : IndependenceHypergraph V) :
    V(L.toHypergraph) = Set.univ := rfl
@[simp] theorem isFinsetHypergraph_toHypergraph (L : IndependenceHypergraph V) :
    IsFinsetHypergraph L.toHypergraph := isFinsetHypergraph_ofFinsets L.faces
@[simp] theorem finEdges_toHypergraph (L : IndependenceHypergraph V) :
    finEdges L.toHypergraph = L.faces :=
  finEdges_ofFinsets_of_nonempty fun _ hσ ↦ L.nonempty_of_mem hσ
@[simp, grind =] theorem coe_mem_toHypergraph_edgeSet_iff {L : IndependenceHypergraph V}
    {σ : Finset V} : (σ : Set V) ∈ E(L.toHypergraph) ↔ σ ∈ L := by
  rw [toHypergraph_def, coe_mem_ofFinsets_edgeSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, L.nonempty_of_mem h⟩⟩
/-- The embedding `toHypergraph` from independence hypergraphs into hypergraphs is injective. -/
theorem toHypergraph_injective : Function.Injective (toHypergraph (V := V)) := by
  intro L₁ L₂ h; ext σ; have hfin := congrArg finEdges h
  rw [finEdges_toHypergraph, finEdges_toHypergraph] at hfin; exact Set.ext_iff.mp hfin σ

/-- Full-subcategory bijection `Hom L L' ≃ HypergraphHom L.toHypergraph L'.toHypergraph`. -/
def Hom.equivHypergraphHom (L : IndependenceHypergraph V) (L' : IndependenceHypergraph V') :
    Hom L L' ≃ HypergraphHom L.toHypergraph L'.toHypergraph where
  toFun φ := HypergraphHom.ofMapFinEdgesCoe L.isFinsetHypergraph_toHypergraph φ fun _ hσ ↦ by
    rw [finEdges_toHypergraph] at hσ; obtain ⟨τ, hτ, hEq⟩ := φ.map_face_coe' hσ
    exact ⟨τ, by rwa [finEdges_toHypergraph], hEq⟩
  invFun ψ := ⟨ψ, fun σ hσ ↦ by
    classical
    have himg := ψ.map_finEdges (by rwa [finEdges_toHypergraph] : σ ∈ finEdges L.toHypergraph)
    rw [finEdges_toHypergraph] at himg; exact ⟨σ.image ψ, himg, Finset.coe_image⟩⟩
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl
@[simp] theorem Hom.coe_equivHypergraphHom {L : IndependenceHypergraph V}
    {L' : IndependenceHypergraph V'} (φ : Hom L L') :
    ⇑(Hom.equivHypergraphHom L L' φ) = φ := rfl
@[simp] theorem Hom.coe_equivHypergraphHom_symm {L : IndependenceHypergraph V}
    {L' : IndependenceHypergraph V'} (ψ : HypergraphHom L.toHypergraph L'.toHypergraph) :
    ⇑((Hom.equivHypergraphHom L L').symm ψ) = ψ := rfl

end Hom
end IndependenceHypergraph

section SimplicialBridge
variable {V V' : Type*}

/-- Embed a simplicial complex `$K$` on `$V$` into `Hypergraph V` as `ofFinsets K.faces`. -/
def simplicialToHypergraph (K : PreAbstractSimplicialComplex V) : Hypergraph V :=
  ofFinsets K.faces
lemma simplicialToHypergraph_def (K : PreAbstractSimplicialComplex V) :
    simplicialToHypergraph K = ofFinsets K.faces := rfl
@[simp] theorem simplicialToHypergraph_vertexSet (K : PreAbstractSimplicialComplex V) :
    V(simplicialToHypergraph K) = Set.univ := rfl
@[simp] theorem isFinsetHypergraph_simplicialToHypergraph (K : PreAbstractSimplicialComplex V) :
    IsFinsetHypergraph (simplicialToHypergraph K) :=
  isFinsetHypergraph_ofFinsets K.faces
@[simp] theorem finEdges_simplicialToHypergraph (K : PreAbstractSimplicialComplex V) :
    finEdges (simplicialToHypergraph K) = K.faces :=
  finEdges_ofFinsets_of_nonempty fun _ hσ ↦ (K.isRelLowerSet_faces hσ).1
@[simp, grind =] theorem coe_mem_simplicialToHypergraph_edgeSet_iff
    {K : PreAbstractSimplicialComplex V} {σ : Finset V} :
    (σ : Set V) ∈ E(simplicialToHypergraph K) ↔ σ ∈ K := by
  rw [simplicialToHypergraph_def, coe_mem_ofFinsets_edgeSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (K.isRelLowerSet_faces h).1⟩⟩
/-- The embedding `simplicialToHypergraph` from simplicial complexes into hypergraphs is
injective. -/
theorem simplicialToHypergraph_injective :
    Function.Injective (simplicialToHypergraph (V := V)) := by
  intro K₁ K₂ h; refine SetLike.ext fun σ ↦ ?_
  have hfin := congrArg finEdges h
  rw [finEdges_simplicialToHypergraph, finEdges_simplicialToHypergraph] at hfin
  exact Set.ext_iff.mp hfin σ

/-- Full-subcategory bijection between simplicial maps `$K \to K'$` and hypergraph morphisms
`simplicialToHypergraph K → simplicialToHypergraph K'`. -/
def simplicialMapEquivHypergraphHom [DecidableEq V']
    (K : PreAbstractSimplicialComplex V) (K' : PreAbstractSimplicialComplex V') :
    PreAbstractSimplicialComplex.SimplicialMap K K' ≃
      HypergraphHom (simplicialToHypergraph K) (simplicialToHypergraph K') where
  toFun φ := HypergraphHom.ofMapFinEdgesCoe (isFinsetHypergraph_simplicialToHypergraph K) φ
    fun σ hσ ↦ by
      rw [finEdges_simplicialToHypergraph] at hσ
      exact ⟨σ.image φ, by rw [finEdges_simplicialToHypergraph]; exact φ.map_face hσ,
        Finset.coe_image⟩
  invFun ψ := ⟨ψ, fun σ hσ ↦ by
    have himg := ψ.map_finEdges
      (by rwa [finEdges_simplicialToHypergraph] : σ ∈ finEdges (simplicialToHypergraph K))
    rwa [finEdges_simplicialToHypergraph] at himg⟩
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl
@[simp] theorem coe_simplicialMapEquivHypergraphHom [DecidableEq V']
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    (φ : PreAbstractSimplicialComplex.SimplicialMap K K') :
    ⇑(simplicialMapEquivHypergraphHom K K' φ) = φ := rfl
@[simp] theorem coe_simplicialMapEquivHypergraphHom_symm [DecidableEq V']
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    (ψ : HypergraphHom (simplicialToHypergraph K) (simplicialToHypergraph K')) :
    ⇑((simplicialMapEquivHypergraphHom K K').symm ψ) = ψ := rfl

end SimplicialBridge

/-! ### 3. Subclass predicates and associated/lower-associated closures -/

section SubclassesAndClosures
variable {V : Type*}

/-- `$H$` is a *simplicial hypergraph* if it is a finset hypergraph downward closed on nonempty
subsets. -/
def IsSimplicialHypergraph (H : Hypergraph V) : Prop :=
  IsFinsetHypergraph H ∧
    ∀ ⦃σ τ : Finset V⦄, σ ∈ finEdges H → τ.Nonempty → τ ⊆ σ → τ ∈ finEdges H
lemma isSimplicialHypergraph_def (H : Hypergraph V) :
    IsSimplicialHypergraph H ↔ IsFinsetHypergraph H ∧
      ∀ ⦃σ τ : Finset V⦄, σ ∈ finEdges H → τ.Nonempty → τ ⊆ σ → τ ∈ finEdges H := Iff.rfl
/-- Every embedded `PreAbstractSimplicialComplex` satisfies `IsSimplicialHypergraph`. -/
@[simp] theorem isSimplicialHypergraph_simplicialToHypergraph
    (K : PreAbstractSimplicialComplex V) :
    IsSimplicialHypergraph (simplicialToHypergraph K) := by
  refine ⟨isFinsetHypergraph_simplicialToHypergraph K, fun σ τ hσ hτ hτσ ↦ ?_⟩
  rw [finEdges_simplicialToHypergraph] at hσ ⊢
  exact (K.isRelLowerSet_faces hσ).2 hτσ hτ
/-- `$H$` satisfies `IsSimplicialHypergraph` iff `$H = \mathrm{simplicialToHypergraph}\,K$` for
some simplicial complex `$K$`. -/
theorem isSimplicialHypergraph_iff_exists_simplicialToHypergraph {H : Hypergraph V} :
    IsSimplicialHypergraph H ↔
      ∃ K : PreAbstractSimplicialComplex V, H = simplicialToHypergraph K := by
  refine ⟨fun ⟨hH, hdown⟩ ↦ ⟨⟨finEdges H, fun {_} hσ ↦ ⟨hσ.1, fun _ hτσ hτ ↦ hdown hσ hτ hτσ⟩⟩,
    (ofFinsets_finEdges hH).symm⟩, ?_⟩
  rintro ⟨K, rfl⟩; exact isSimplicialHypergraph_simplicialToHypergraph K

/-- `$H$` is an *independence hypergraph* if it is a finset hypergraph upward closed under finite
supersets. -/
def IsIndependenceHypergraph (H : Hypergraph V) : Prop :=
  IsFinsetHypergraph H ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ finEdges H → σ ⊆ τ → τ ∈ finEdges H
lemma isIndependenceHypergraph_def (H : Hypergraph V) :
    IsIndependenceHypergraph H ↔
      IsFinsetHypergraph H ∧ ∀ ⦃σ τ : Finset V⦄, σ ∈ finEdges H → σ ⊆ τ → τ ∈ finEdges H :=
  Iff.rfl
/-- Every embedded `IndependenceHypergraph` satisfies `IsIndependenceHypergraph`. -/
@[simp] theorem isIndependenceHypergraph_toHypergraph (L : IndependenceHypergraph V) :
    IsIndependenceHypergraph L.toHypergraph := by
  refine ⟨L.isFinsetHypergraph_toHypergraph, fun σ τ hσ hστ ↦ ?_⟩
  rw [IndependenceHypergraph.finEdges_toHypergraph] at hσ ⊢
  exact L.upper_closed hσ hστ
/-- `$H$` satisfies `IsIndependenceHypergraph` iff `$H = L.\mathrm{toHypergraph}$` for some
`$L$`. -/
theorem isIndependenceHypergraph_iff_exists_toHypergraph {H : Hypergraph V} :
    IsIndependenceHypergraph H ↔ ∃ L : IndependenceHypergraph V, H = L.toHypergraph := by
  refine ⟨fun ⟨hH, hup⟩ ↦ ⟨⟨finEdges H, fun _ hσ ↦ hσ.1, hup⟩, (ofFinsets_finEdges hH).symm⟩, ?_⟩
  rintro ⟨L, rfl⟩; exact isIndependenceHypergraph_toHypergraph L

/-- The *associated simplicial complex* `$\Delta\mathcal{H}$`: smallest simplicial complex
containing `finEdges H`. -/
def upperSimplicial (H : Hypergraph V) : PreAbstractSimplicialComplex V :=
  ⟨{τ : Finset V | τ.Nonempty ∧ ∃ σ ∈ finEdges H, τ ⊆ σ},
    fun {_} ⟨hne, σ, hσ, hτσ⟩ ↦ ⟨hne, fun _ hρτ hρne ↦ ⟨hρne, σ, hσ, hρτ.trans hτσ⟩⟩⟩
lemma upperSimplicial_def (H : Hypergraph V) :
    (upperSimplicial H).faces = {τ : Finset V | τ.Nonempty ∧ ∃ σ ∈ finEdges H, τ ⊆ σ} := rfl
@[simp, grind =] theorem mem_upperSimplicial_iff {H : Hypergraph V} {τ : Finset V} :
    τ ∈ upperSimplicial H ↔ τ.Nonempty ∧ ∃ σ ∈ finEdges H, τ ⊆ σ := Iff.rfl

/-- The *lower-associated simplicial complex* `$\delta\mathcal{H}$`: largest simplicial complex
contained in `finEdges H`. -/
def lowerSimplicial (H : Hypergraph V) : PreAbstractSimplicialComplex V :=
  ⟨{σ ∈ finEdges H | ∀ τ : Finset V, τ.Nonempty → τ ⊆ σ → τ ∈ finEdges H},
    fun {_} ⟨hσ, hdown⟩ ↦
      ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hdown τ hτne hτσ, fun ρ hρne hρτ ↦ hdown ρ hρne (hρτ.trans hτσ)⟩⟩⟩
lemma lowerSimplicial_def (H : Hypergraph V) : (lowerSimplicial H).faces =
    {σ ∈ finEdges H | ∀ τ : Finset V, τ.Nonempty → τ ⊆ σ → τ ∈ finEdges H} := rfl
@[simp, grind =] theorem mem_lowerSimplicial_iff {H : Hypergraph V} {σ : Finset V} :
    σ ∈ lowerSimplicial H ↔
      σ ∈ finEdges H ∧ ∀ τ : Finset V, τ.Nonempty → τ ⊆ σ → τ ∈ finEdges H := Iff.rfl

/-- The *associated independence hypergraph* `$\bar\Delta\mathcal{H}$`: smallest independence
hypergraph containing `finEdges H`. -/
def upperIndependence (H : Hypergraph V) : IndependenceHypergraph V :=
  ⟨{τ : Finset V | ∃ σ ∈ finEdges H, σ ⊆ τ}, fun _ ⟨_, hσ, hστ⟩ ↦ hσ.1.mono hστ,
    fun _ _ ⟨σ, hσ, hστ⟩ hτρ ↦ ⟨σ, hσ, hστ.trans hτρ⟩⟩
lemma upperIndependence_def (H : Hypergraph V) :
    (upperIndependence H).faces = {τ : Finset V | ∃ σ ∈ finEdges H, σ ⊆ τ} := rfl
@[simp, grind =] theorem mem_upperIndependence_iff {H : Hypergraph V} {τ : Finset V} :
    τ ∈ upperIndependence H ↔ ∃ σ ∈ finEdges H, σ ⊆ τ := Iff.rfl

/-- The *lower-associated independence hypergraph* `$\bar\delta\mathcal{H}$`: largest independence
hypergraph contained in `finEdges H`. -/
def lowerIndependence (H : Hypergraph V) : IndependenceHypergraph V :=
  ⟨{σ ∈ finEdges H | ∀ τ : Finset V, σ ⊆ τ → τ ∈ finEdges H}, fun _ hσ ↦ hσ.1.1,
    fun _ τ ⟨_, hup⟩ hστ ↦ ⟨hup τ hστ, fun ρ hτρ ↦ hup ρ (hστ.trans hτρ)⟩⟩
lemma lowerIndependence_def (H : Hypergraph V) :
    (lowerIndependence H).faces = {σ ∈ finEdges H | ∀ τ : Finset V, σ ⊆ τ → τ ∈ finEdges H} := rfl
@[simp, grind =] theorem mem_lowerIndependence_iff {H : Hypergraph V} {σ : Finset V} :
    σ ∈ lowerIndependence H ↔ σ ∈ finEdges H ∧ ∀ τ : Finset V, σ ⊆ τ → τ ∈ finEdges H := Iff.rfl

/-- Universal property of `$\Delta\mathcal{H}$` as smallest simplicial complex containing
`finEdges H`. -/
@[simp] theorem upperSimplicial_le_iff {H : Hypergraph V} {K : PreAbstractSimplicialComplex V} :
    upperSimplicial H ≤ K ↔ finEdges H ⊆ K.faces :=
  ⟨fun h σ hσ ↦ h ⟨hσ.1, σ, hσ, Finset.Subset.rfl⟩,
    fun h _ ⟨hτ, _, hσ, hτσ⟩ ↦ (K.isRelLowerSet_faces (h hσ)).2 hτσ hτ⟩
/-- Universal property of `$\delta\mathcal{H}$` as largest simplicial complex in `finEdges H`. -/
@[simp] theorem le_lowerSimplicial_iff {H : Hypergraph V} {K : PreAbstractSimplicialComplex V} :
    K ≤ lowerSimplicial H ↔ K.faces ⊆ finEdges H :=
  ⟨fun h _ hσ ↦ (h hσ).1,
    fun h _ hσ ↦ ⟨h hσ, fun _ hτ hτσ ↦ h ((K.isRelLowerSet_faces hσ).2 hτσ hτ)⟩⟩
/-- Universal property of `$\bar\Delta\mathcal{H}$` as smallest independence hypergraph containing
`finEdges H`. -/
@[simp] theorem upperIndependence_le_iff {H : Hypergraph V} {L : IndependenceHypergraph V} :
    upperIndependence H ≤ L ↔ finEdges H ⊆ L.faces :=
  ⟨fun h σ hσ ↦ h ⟨σ, hσ, Finset.Subset.rfl⟩, fun h _ ⟨_, hσ, hστ⟩ ↦ L.upper_closed (h hσ) hστ⟩
/-- Universal property of `$\bar\delta\mathcal{H}$` as largest independence hypergraph in
`finEdges H`. -/
@[simp] theorem le_lowerIndependence_iff {H : Hypergraph V} {L : IndependenceHypergraph V} :
    L ≤ lowerIndependence H ↔ L.faces ⊆ finEdges H :=
  ⟨fun h _ hσ ↦ (h hσ).1, fun h _ hσ ↦ ⟨h hσ, fun _ hστ ↦ h (L.upper_closed hσ hστ)⟩⟩

/-- Canonical inclusion `$\delta\mathcal{H} \le \Delta\mathcal{H}$`. -/
theorem lowerSimplicial_le_upperSimplicial (H : Hypergraph V) :
    lowerSimplicial H ≤ upperSimplicial H :=
  (le_lowerSimplicial_iff.mp le_rfl).trans (upperSimplicial_le_iff.mp le_rfl)
/-- Canonical inclusion `$\bar\delta\mathcal{H} \le \bar\Delta\mathcal{H}$`. -/
theorem lowerIndependence_le_upperIndependence (H : Hypergraph V) :
    lowerIndependence H ≤ upperIndependence H :=
  (le_lowerIndependence_iff.mp le_rfl).trans (upperIndependence_le_iff.mp le_rfl)
/-- Edge-set inclusion `$E(\mathrm{simplicialToHypergraph}\,(\delta\mathcal{H})) \subseteq
E(H)$`. -/
theorem lowerSimplicial_toHypergraph_edgeSet_subset (H : Hypergraph V) :
    E(simplicialToHypergraph (lowerSimplicial H)) ⊆ E(H) := by
  rintro _ ⟨σ, ⟨hσ, -⟩, rfl⟩; exact hσ.1.2
/-- Edge-set inclusion `$E(H) \subseteq E(\mathrm{simplicialToHypergraph}\,(\Delta\mathcal{H}))$`
for finset hypergraphs. -/
theorem IsFinsetHypergraph.edgeSet_subset_upperSimplicial {H : Hypergraph V}
    (hH : IsFinsetHypergraph H) : E(H) ⊆ E(simplicialToHypergraph (upperSimplicial H)) := by
  refine hH.edgeSet_subset_of_finEdges_subset ?_
  rw [finEdges_simplicialToHypergraph]; exact upperSimplicial_le_iff.mp le_rfl
/-- Edge-set inclusion `$E((\bar\delta\mathcal{H}).\mathrm{toHypergraph}) \subseteq E(H)$`. -/
theorem lowerIndependence_toHypergraph_edgeSet_subset (H : Hypergraph V) :
    E((lowerIndependence H).toHypergraph) ⊆ E(H) := by
  rintro _ ⟨σ, ⟨hσ, -⟩, rfl⟩; exact hσ.1.2
/-- Edge-set inclusion `$E(H) \subseteq E((\bar\Delta\mathcal{H}).\mathrm{toHypergraph})$` for
finset hypergraphs. -/
theorem IsFinsetHypergraph.edgeSet_subset_upperIndependence {H : Hypergraph V}
    (hH : IsFinsetHypergraph H) : E(H) ⊆ E((upperIndependence H).toHypergraph) := by
  refine hH.edgeSet_subset_of_finEdges_subset ?_
  rw [IndependenceHypergraph.finEdges_toHypergraph]; exact upperIndependence_le_iff.mp le_rfl

@[simp] theorem upperSimplicial_simplicialToHypergraph (K : PreAbstractSimplicialComplex V) :
    upperSimplicial (simplicialToHypergraph K) = K :=
  le_antisymm (upperSimplicial_le_iff.mpr (by simp))
    (fun σ hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1, σ, by simpa using hσ, Finset.Subset.rfl⟩)
@[simp] theorem lowerSimplicial_simplicialToHypergraph (K : PreAbstractSimplicialComplex V) :
    lowerSimplicial (simplicialToHypergraph K) = K :=
  le_antisymm (fun _ hσ ↦ by simpa using hσ.1) (le_lowerSimplicial_iff.mpr (by simp))
@[simp] theorem upperIndependence_toHypergraph (L : IndependenceHypergraph V) :
    upperIndependence L.toHypergraph = L :=
  le_antisymm (upperIndependence_le_iff.mpr (by simp))
    (fun σ hσ ↦ ⟨σ, by simpa using hσ, Finset.Subset.rfl⟩)
@[simp] theorem lowerIndependence_toHypergraph (L : IndependenceHypergraph V) :
    lowerIndependence L.toHypergraph = L :=
  le_antisymm (fun _ hσ ↦ by simpa using hσ.1) (le_lowerIndependence_iff.mpr (by simp))

/-- Monotonicity of `$\Delta\mathcal{H}$` with respect to `finEdges` inclusion. -/
theorem upperSimplicial_mono {H₁ H₂ : Hypergraph V} (h : finEdges H₁ ⊆ finEdges H₂) :
    upperSimplicial H₁ ≤ upperSimplicial H₂ :=
  upperSimplicial_le_iff.mpr (h.trans (upperSimplicial_le_iff.mp le_rfl))
/-- Monotonicity of `$\delta\mathcal{H}$` with respect to `finEdges` inclusion. -/
theorem lowerSimplicial_mono {H₁ H₂ : Hypergraph V} (h : finEdges H₁ ⊆ finEdges H₂) :
    lowerSimplicial H₁ ≤ lowerSimplicial H₂ :=
  le_lowerSimplicial_iff.mpr ((le_lowerSimplicial_iff.mp le_rfl).trans h)
/-- Monotonicity of `$\bar\Delta\mathcal{H}$` with respect to `finEdges` inclusion. -/
theorem upperIndependence_mono {H₁ H₂ : Hypergraph V} (h : finEdges H₁ ⊆ finEdges H₂) :
    upperIndependence H₁ ≤ upperIndependence H₂ :=
  upperIndependence_le_iff.mpr (h.trans (upperIndependence_le_iff.mp le_rfl))
/-- Monotonicity of `$\bar\delta\mathcal{H}$` with respect to `finEdges` inclusion. -/
theorem lowerIndependence_mono {H₁ H₂ : Hypergraph V} (h : finEdges H₁ ⊆ finEdges H₂) :
    lowerIndependence H₁ ≤ lowerIndependence H₂ :=
  le_lowerIndependence_iff.mpr ((le_lowerIndependence_iff.mp le_rfl).trans h)

end SubclassesAndClosures

/-! ### 4. Functoriality of simplicial and independence closures -/

namespace HypergraphHom
section ClosureFunctoriality
variable {V V' V'' : Type*} {H : Hypergraph V} {H' : Hypergraph V'} {H'' : Hypergraph V''}

/-- The simplicial map `$\Delta\varphi : \Delta H \to \Delta H'$` induced by
`$\varphi : H \to H'$`. -/
def upperSimplicial [DecidableEq V'] (φ : HypergraphHom H H') :
    PreAbstractSimplicialComplex.SimplicialMap
      (Papers.arxiv_2310_13449.upperSimplicial H)
      (Papers.arxiv_2310_13449.upperSimplicial H') :=
  ⟨φ, fun _ ⟨hτ, σ, hσ, hτσ⟩ ↦
    ⟨Finset.image_nonempty.mpr hτ, σ.image φ, φ.map_finEdges hσ, Finset.image_mono φ hτσ⟩⟩
@[simp] theorem coe_upperSimplicial [DecidableEq V'] (φ : HypergraphHom H H') :
    ⇑φ.upperSimplicial = φ := rfl
/-- The simplicial map `$\delta\varphi : \delta H \to \delta H'$` induced by
`$\varphi : H \to H'$`. -/
def lowerSimplicial [DecidableEq V'] (φ : HypergraphHom H H') :
    PreAbstractSimplicialComplex.SimplicialMap
      (Papers.arxiv_2310_13449.lowerSimplicial H)
      (Papers.arxiv_2310_13449.lowerSimplicial H') :=
  ⟨φ, fun _ ⟨hσ, hdown⟩ ↦ ⟨φ.map_finEdges hσ, fun _ hne hsub ↦
    let ⟨ρ, hρσ, hEq⟩ := Finset.subset_image_iff.mp hsub
    hEq ▸ φ.map_finEdges (hdown ρ (Finset.image_nonempty.mp (hEq ▸ hne)) hρσ)⟩⟩
@[simp] theorem coe_lowerSimplicial [DecidableEq V'] (φ : HypergraphHom H H') :
    ⇑φ.lowerSimplicial = φ := rfl
@[simp] theorem upperSimplicial_id [DecidableEq V] (H : Hypergraph V) :
    (HypergraphHom.id H).upperSimplicial =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (Papers.arxiv_2310_13449.upperSimplicial H) := by
  apply DFunLike.coe_injective; simp
@[simp] theorem lowerSimplicial_id [DecidableEq V] (H : Hypergraph V) :
    (HypergraphHom.id H).lowerSimplicial =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (Papers.arxiv_2310_13449.lowerSimplicial H) := by
  apply DFunLike.coe_injective; simp
@[simp] theorem upperSimplicial_comp [DecidableEq V'] [DecidableEq V'']
    (ψ : HypergraphHom H' H'') (φ : HypergraphHom H H') :
    (ψ.comp φ).upperSimplicial = ψ.upperSimplicial.comp φ.upperSimplicial := by
  apply DFunLike.coe_injective; simp
@[simp] theorem lowerSimplicial_comp [DecidableEq V'] [DecidableEq V'']
    (ψ : HypergraphHom H' H'') (φ : HypergraphHom H H') :
    (ψ.comp φ).lowerSimplicial = ψ.lowerSimplicial.comp φ.lowerSimplicial := by
  apply DFunLike.coe_injective; simp

/-- Top square of the simplicial closure diagram (`simplicialToHypergraph (lowerSimplicial H) →
H`). -/
theorem comp_lowerSimplicial_toHypergraph [DecidableEq V'] (φ : HypergraphHom H H') :
    (HypergraphHom.ofLE (lowerSimplicial_toHypergraph_edgeSet_subset H')).comp
        (simplicialMapEquivHypergraphHom _ _ φ.lowerSimplicial) =
      φ.comp (HypergraphHom.ofLE (lowerSimplicial_toHypergraph_edgeSet_subset H)) := by
  ext v; rfl
/-- Bottom square of the simplicial closure diagram (`H → simplicialToHypergraph
(upperSimplicial H)`). -/
theorem upperSimplicial_comp_toHypergraph [DecidableEq V'] (φ : HypergraphHom H H')
    (hH : IsFinsetHypergraph H) (hH' : IsFinsetHypergraph H') :
    (simplicialMapEquivHypergraphHom _ _ φ.upperSimplicial).comp
        (HypergraphHom.ofLE hH.edgeSet_subset_upperSimplicial) =
      (HypergraphHom.ofLE hH'.edgeSet_subset_upperSimplicial).comp φ := by
  ext v; rfl
/-- Outer square of the simplicial closure diagram (`$\delta H \le \Delta H$`). -/
theorem inclusion_comp_lowerSimplicial [DecidableEq V] [DecidableEq V'] (φ : HypergraphHom H H') :
    (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (lowerSimplicial_le_upperSimplicial H')).comp φ.lowerSimplicial =
      φ.upperSimplicial.comp (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (lowerSimplicial_le_upperSimplicial H)) := by
  apply DFunLike.coe_injective; simp

/-- The morphism `$\bar\Delta\varphi : \bar\Delta H \to \bar\Delta H'$` induced by `$\varphi$`. -/
def upperIndependence (φ : HypergraphHom H H') :
    IndependenceHypergraph.Hom
      (Papers.arxiv_2310_13449.upperIndependence H)
      (Papers.arxiv_2310_13449.upperIndependence H') :=
  ⟨φ, fun τ ⟨σ, hσ, hστ⟩ ↦ by
    classical
    exact ⟨τ.image φ, ⟨σ.image φ, φ.map_finEdges hσ, Finset.image_mono φ hστ⟩, Finset.coe_image⟩⟩
@[simp] theorem coe_upperIndependence (φ : HypergraphHom H H') :
    ⇑φ.upperIndependence = φ := rfl
/-- The morphism `$\bar\delta\varphi : \bar\delta H \to \bar\delta H'$` for bijective
`$\varphi$`. -/
def lowerIndependence (φ : HypergraphHom H H') (hφ : Function.Bijective φ) :
    IndependenceHypergraph.Hom
      (Papers.arxiv_2310_13449.lowerIndependence H)
      (Papers.arxiv_2310_13449.lowerIndependence H') :=
  ⟨φ, fun σ ⟨hσ, hup⟩ ↦ by
    classical
    refine ⟨σ.image φ, ⟨φ.map_finEdges hσ, fun τ' hστ' ↦ ?_⟩, Finset.coe_image⟩
    let g : V' → V := Function.surjInv hφ.surjective
    have hg : Function.RightInverse g φ := Function.rightInverse_surjInv hφ.surjective
    have himg : (σ ∪ τ'.image g).image φ = τ' := by
      ext y; simp only [Finset.mem_image, Finset.mem_union]
      refine ⟨?_, fun hy ↦ ⟨g y, Or.inr ⟨y, hy, rfl⟩, hg y⟩⟩
      rintro ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
      · exact hστ' (Finset.mem_image_of_mem φ hx)
      · rwa [hg z]
    exact himg ▸ φ.map_finEdges (hup (σ ∪ τ'.image g) Finset.subset_union_left)⟩
@[simp] theorem coe_lowerIndependence (φ : HypergraphHom H H') (hφ : Function.Bijective φ) :
    ⇑(φ.lowerIndependence hφ) = φ := rfl
@[simp] theorem upperIndependence_id (H : Hypergraph V) :
    (HypergraphHom.id H).upperIndependence =
      IndependenceHypergraph.Hom.id (Papers.arxiv_2310_13449.upperIndependence H) := by
  ext v; rfl
@[simp] theorem lowerIndependence_id (H : Hypergraph V) :
    (HypergraphHom.id H).lowerIndependence Function.bijective_id =
      IndependenceHypergraph.Hom.id (Papers.arxiv_2310_13449.lowerIndependence H) := by
  ext v; rfl
@[simp] theorem upperIndependence_comp (ψ : HypergraphHom H' H'') (φ : HypergraphHom H H') :
    (ψ.comp φ).upperIndependence = ψ.upperIndependence.comp φ.upperIndependence := by
  ext v; rfl
@[simp] theorem lowerIndependence_comp (ψ : HypergraphHom H' H'') (φ : HypergraphHom H H')
    (hψ : Function.Bijective ψ) (hφ : Function.Bijective φ) :
    (ψ.comp φ).lowerIndependence (hψ.comp hφ) =
      (ψ.lowerIndependence hψ).comp (φ.lowerIndependence hφ) := by
  ext v; rfl

/-- Top square of the independence closure diagram for bijective `$\varphi$`. -/
theorem comp_lowerIndependence_toHypergraph (φ : HypergraphHom H H') (hφ : Function.Bijective φ) :
    (HypergraphHom.ofLE (lowerIndependence_toHypergraph_edgeSet_subset H')).comp
        (IndependenceHypergraph.Hom.equivHypergraphHom _ _ (φ.lowerIndependence hφ)) =
      φ.comp (HypergraphHom.ofLE (lowerIndependence_toHypergraph_edgeSet_subset H)) := by
  ext v; rfl
/-- Bottom square of the independence closure diagram (`H → (upperIndependence H).toHypergraph`). -/
theorem upperIndependence_comp_toHypergraph (φ : HypergraphHom H H')
    (hH : IsFinsetHypergraph H) (hH' : IsFinsetHypergraph H') :
    (IndependenceHypergraph.Hom.equivHypergraphHom _ _ φ.upperIndependence).comp
        (HypergraphHom.ofLE hH.edgeSet_subset_upperIndependence) =
      (HypergraphHom.ofLE hH'.edgeSet_subset_upperIndependence).comp φ := by
  ext v; rfl
/-- Outer square of the independence closure diagram for bijective `$\varphi$`. -/
theorem inclusion_comp_lowerIndependence (φ : HypergraphHom H H') (hφ : Function.Bijective φ) :
    (IndependenceHypergraph.Hom.inclusion (lowerIndependence_le_upperIndependence H')).comp
        (φ.lowerIndependence hφ) =
      φ.upperIndependence.comp
        (IndependenceHypergraph.Hom.inclusion (lowerIndependence_le_upperIndependence H)) := by
  ext v; rfl

end ClosureFunctoriality
end HypergraphHom

end Papers.arxiv_2310_13449
