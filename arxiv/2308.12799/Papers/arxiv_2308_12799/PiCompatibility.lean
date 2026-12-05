module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, "On $\pi$-compatible
   topologies and their special cases", arXiv:2308.12799, https://arxiv.org/abs/2308.12799v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.PiCompatible
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Constructions

/-!
# $\pi$-Compatible Topologies and Invariance of Category Notions

This module formalizes Section 3 of Vitalij A. Chatyrko's paper *"On $\pi$-compatible topologies
and their special cases"* (`arXiv:2308.12799v1`), proving that $\pi$-compatibility is an
equivalence relation on topologies that preserves nowhere dense sets, meagre sets, sets with the
Baire property, the Baire space property, common nonempty $G_\delta$ $\pi$-networks, dense
subsets, topological density, and arbitrary as well as finite products.

All proofs are verified under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2308_12799.piNetwork_iff`,
  `Papers.arxiv_2308_12799.piCompatible_iff`,
  `Papers.arxiv_2308_12799.piCompatible_equivalence`:
  $\pi$-networks, $\pi$-compatible topologies, and the equivalence relation of $\pi$-compatibility.
- `Papers.arxiv_2308_12799.piCompatible_isNowhereDense_iff`,
  `Papers.arxiv_2308_12799.piCompatible_isMeagre_iff`:
  coincidence of nowhere dense and meagre sets for $\pi$-compatible topologies.
- `Papers.arxiv_2308_12799.piCompatible_isNowhereDense_sdiff_closure_interior`,
  `Papers.arxiv_2308_12799.piCompatible_open_decomposition`:
  decomposition of any nonempty open set of one topology as the union of a nonempty open set of
  a $\pi$-compatible topology and a nowhere dense set.
- `Papers.arxiv_2308_12799.piCompatible_baireMeasurableSet_iff`:
  coincidence of the families of sets possessing the Baire property.
- `Papers.arxiv_2308_12799.isOpen_baireSpace`,
  `Papers.arxiv_2308_12799.piCompatible_baireSpace_iff`,
  `Papers.arxiv_2308_12799.commonIsGδFamily`,
  `Papers.arxiv_2308_12799.piCompatible_commonIsGδFamily_isPiNetwork`:
  preservation of Baire spaces and existence of a common nonempty $G_\delta$ $\pi$-network.
- `Papers.arxiv_2308_12799.piCompatible_dense_iff`,
  `Papers.arxiv_2308_12799.piCompatible_density_eq`:
  coincidence of dense subsets and topological density.
- `Papers.arxiv_2308_12799.piCompatible_pi`,
  `Papers.arxiv_2308_12799.piCompatible_fin_product_density_eq`,
  `Papers.arxiv_2308_12799.piCompatible_fin_product_baireSpace_iff`:
  stability of $\pi$-compatibility under arbitrary products and equality of density and Baire
  property for finite products indexed by `Fin n`.

## Source correspondence

- Paper: Vitalij A. Chatyrko, *"On $\pi$-compatible topologies and their special cases"*,
  `arXiv:2308.12799v1`, Section 3.
- Definition 3.1 & equivalence remark: `piNetwork_iff`,
  `piCompatible_iff`, `piCompatible_equivalence`.
- Lemma 3.2: `piCompatible_isNowhereDense_iff`,
  `piCompatible_nowhereDense_setOf_eq`, `piCompatible_isMeagre_iff`,
  `piCompatible_meagre_setOf_eq`.
- Claim & Theorem 3.3:
  `piCompatible_isNowhereDense_sdiff_closure_interior`,
  `piCompatible_exists_isOpen_union_isNowhereDense_right`,
  `piCompatible_exists_isOpen_union_isNowhereDense_left`,
  `piCompatible_open_decomposition`.
- Corollary 3.5: `piCompatible_baireMeasurableSet_iff`,
  `piCompatible_baireMeasurableSet_setOf_eq`.
- Open-subset remark & Theorem 3.9(a)-(b):
  `isOpen_baireSpace`, `piCompatible_baireSpace_iff`, `commonIsGδFamily`,
  `commonIsGδFamily_def`, `mem_commonIsGδFamily_iff`,
  `piCompatible_commonIsGδFamily_isPiNetwork`.
- Proposition 3.10: `piCompatible_dense_iff`, `piCompatible_density_eq`.
- Proposition 3.11: `piCompatible_pi`.
- Corollary 3.12(a)-(b): `piCompatible_fin_pi`,
  `piCompatible_fin_product_density_eq`, `piCompatible_fin_product_baireSpace_iff`.
-/

public section

open Filter Set Topology

universe u

namespace Papers.arxiv_2308_12799

/-! ## $\pi$-Networks and $\pi$-Compatible Topologies -/

section DefinitionAndEquivalence

variable {X : Type*}

/-- Characterization of a topology `τ` forming a $\pi$-network for a topology `σ` on `X`. -/
theorem piNetwork_iff {τ σ : TopologicalSpace X} :
    TopologicalSpace.IsPiNetwork τ σ ↔
      ∀ O : Set X, IsOpen[σ] O → O.Nonempty →
        ∃ V : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ V ⊆ O :=
  TopologicalSpace.isPiNetwork_iff

/-- Two topologies `τ` and `σ` on `X` are $\pi$-compatible if and only if each is a
$\pi$-network for the other. -/
theorem piCompatible_iff {τ σ : TopologicalSpace X} :
    TopologicalSpace.PiCompatible τ σ ↔
      TopologicalSpace.IsPiNetwork τ σ ∧ TopologicalSpace.IsPiNetwork σ τ :=
  TopologicalSpace.piCompatible_iff

/-- Every topology on `X` is $\pi$-compatible with itself. -/
theorem piCompatible_refl (τ : TopologicalSpace X) : TopologicalSpace.PiCompatible τ τ :=
  TopologicalSpace.piCompatible_self τ

/-- $\pi$-compatibility of topologies is symmetric. -/
theorem piCompatible_symm {τ σ : TopologicalSpace X} (h : TopologicalSpace.PiCompatible τ σ) :
    TopologicalSpace.PiCompatible σ τ :=
  h.symm

/-- $\pi$-compatibility of topologies is transitive. -/
theorem piCompatible_trans {τ₁ τ₂ τ₃ : TopologicalSpace X}
    (h₁₂ : TopologicalSpace.PiCompatible τ₁ τ₂)
    (h₂₃ : TopologicalSpace.PiCompatible τ₂ τ₃) :
    TopologicalSpace.PiCompatible τ₁ τ₃ :=
  h₁₂.trans h₂₃

/-- $\pi$-compatibility is an equivalence relation on the type of all topologies on `X`. -/
theorem piCompatible_equivalence : Equivalence (TopologicalSpace.PiCompatible (X := X)) :=
  TopologicalSpace.equivalence_piCompatible

end DefinitionAndEquivalence

/-! ## Nowhere Dense, Meagre, and Baire Measurable Sets -/

section CategoryInvariance

variable {X : Type*}

/-- $\pi$-compatible topologies on `X` share the exact same nowhere dense sets. -/
theorem piCompatible_isNowhereDense_iff {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) (s : Set X) :
    @IsNowhereDense X τ s ↔ @IsNowhereDense X σ s :=
  h.isNowhereDense_iff

/-- The family of nowhere dense subsets of `(X, τ)` coincides with that of `(X, σ)` when
`τ` and `σ` are $\pi$-compatible. -/
theorem piCompatible_nowhereDense_setOf_eq {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) :
    {s : Set X | @IsNowhereDense X τ s} = {s : Set X | @IsNowhereDense X σ s} := by
  ext s
  exact piCompatible_isNowhereDense_iff h s

/-- $\pi$-compatible topologies on `X` share the exact same meagre sets. -/
theorem piCompatible_isMeagre_iff {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) (s : Set X) :
    @IsMeagre X τ s ↔ @IsMeagre X σ s :=
  h.isMeagre_iff

/-- The family of meagre subsets of `(X, τ)` coincides with that of `(X, σ)` when `τ` and
`σ` are $\pi$-compatible. -/
theorem piCompatible_meagre_setOf_eq {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) :
    {s : Set X | @IsMeagre X τ s} = {s : Set X | @IsMeagre X σ s} := by
  ext s
  exact piCompatible_isMeagre_iff h s

/-- If `τ` and `σ` are $\pi$-compatible topologies on `X` and `O` is a nonempty `τ`-open set,
then its `σ`-interior `interior[σ] O` is nonempty. -/
theorem piCompatible_interior_nonempty_of_isOpen {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) {O : Set X} (hO : IsOpen[τ] O) (hne : O.Nonempty) :
    (@interior X σ O).Nonempty :=
  (h.isNowhereDense_sdiff_closure_interior hO hne).1

/-- For $\pi$-compatible topologies `τ` and `σ` and a nonempty `τ`-open set `O`, the set
`O \ closure[σ] (interior[σ] O)` is nowhere dense in both `σ` and `τ`. -/
theorem piCompatible_isNowhereDense_sdiff_closure_interior {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) {O : Set X} (hO : IsOpen[τ] O) (hne : O.Nonempty) :
    @IsNowhereDense X σ (O \ @closure X σ (@interior X σ O)) ∧
      @IsNowhereDense X τ (O \ @closure X σ (@interior X σ O)) := by
  have hσ := (h.isNowhereDense_sdiff_closure_interior hO hne).2
  exact ⟨hσ, (piCompatible_isNowhereDense_iff h _).mpr hσ⟩

/-- Every nonempty `τ`-open set is the union of a nonempty `σ`-open set and a set that is
nowhere dense in both `τ` and `σ`, whenever `τ` and `σ` are $\pi$-compatible. -/
theorem piCompatible_exists_isOpen_union_isNowhereDense_right {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) {O : Set X} (hO : IsOpen[τ] O) (hne : O.Nonempty) :
    ∃ V A : Set X, IsOpen[σ] V ∧ V.Nonempty ∧ @IsNowhereDense X σ A ∧ @IsNowhereDense X τ A ∧
      O = V ∪ A :=
  h.exists_isOpen_union_isNowhereDense hO hne

/-- Symmetric direction: every nonempty `σ`-open set is the union of a nonempty `τ`-open set
and a set that is nowhere dense in both `τ` and `σ`. -/
theorem piCompatible_exists_isOpen_union_isNowhereDense_left {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) {O : Set X} (hO : IsOpen[σ] O) (hne : O.Nonempty) :
    ∃ V A : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ @IsNowhereDense X τ A ∧ @IsNowhereDense X σ A ∧
      O = V ∪ A :=
  h.symm.exists_isOpen_union_isNowhereDense hO hne

/-- Bidirectional open-set decomposition for $\pi$-compatible topologies `τ` and `σ`. -/
theorem piCompatible_open_decomposition {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) :
    (∀ O : Set X, IsOpen[τ] O → O.Nonempty →
      ∃ V A : Set X, IsOpen[σ] V ∧ V.Nonempty ∧ @IsNowhereDense X σ A ∧ @IsNowhereDense X τ A ∧
        O = V ∪ A) ∧
    (∀ O : Set X, IsOpen[σ] O → O.Nonempty →
      ∃ V A : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ @IsNowhereDense X τ A ∧ @IsNowhereDense X σ A ∧
        O = V ∪ A) :=
  ⟨fun _ hO hne ↦ piCompatible_exists_isOpen_union_isNowhereDense_right h hO hne,
   fun _ hO hne ↦ piCompatible_exists_isOpen_union_isNowhereDense_left h hO hne⟩

/-- $\pi$-compatible topologies on `X` have the exact same sets possessing the Baire property. -/
theorem piCompatible_baireMeasurableSet_iff {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) (B : Set X) :
    @BaireMeasurableSet X τ B ↔ @BaireMeasurableSet X σ B :=
  h.baireMeasurableSet_iff

/-- The family of subsets of `X` with the Baire property in `(X, τ)` coincides with that in
`(X, σ)` when `τ` and `σ` are $\pi$-compatible. -/
theorem piCompatible_baireMeasurableSet_setOf_eq {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) :
    {B : Set X | @BaireMeasurableSet X τ B} = {B : Set X | @BaireMeasurableSet X σ B} := by
  ext B
  exact piCompatible_baireMeasurableSet_iff h B

end CategoryInvariance

/-! ## Baire Spaces, Common $G_\delta$ $\pi$-Networks, and Density -/

section BaireAndDensity

/-- Every open subset of a Baire space is itself a Baire space in the subspace topology. -/
theorem isOpen_baireSpace (X : Type*) [TopologicalSpace X] [BaireSpace X]
    {O : Set X} (hO : IsOpen O) : BaireSpace O :=
  hO.baireSpace

/-- Explicit-topology version: an open subset of `(X, τ)` is a Baire space whenever `(X, τ)`
is a Baire space. -/
theorem isOpen_baireSpace_of_topology {X : Type*} {τ : TopologicalSpace X}
    (hBaire : @BaireSpace X τ) {O : Set X} (hO : IsOpen[τ] O) :
    @BaireSpace O (@instTopologicalSpaceSubtype X (· ∈ O) τ) :=
  @IsOpen.baireSpace X τ hBaire O hO

/-- For $\pi$-compatible topologies `τ` and `σ` on `X`, `(X, τ)` is a Baire space if and
only if `(X, σ)` is a Baire space. -/
theorem piCompatible_baireSpace_iff {X : Type*} {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) :
    @BaireSpace X τ ↔ @BaireSpace X σ :=
  h.baireSpace_iff

/-- The family of all nonempty subsets of `X` that are $G_\delta$ in both `(X, τ)` and
`(X, σ)`. -/
@[expose] def commonIsGδFamily {X : Type*} (τ σ : TopologicalSpace X) : Set (Set X) :=
  {A : Set X | A.Nonempty ∧ @IsGδ X τ A ∧ @IsGδ X σ A}

theorem commonIsGδFamily_def {X : Type*} (τ σ : TopologicalSpace X) :
    commonIsGδFamily τ σ = {A : Set X | A.Nonempty ∧ @IsGδ X τ A ∧ @IsGδ X σ A} :=
  rfl

@[simp]
theorem mem_commonIsGδFamily_iff {X : Type*} {τ σ : TopologicalSpace X} {A : Set X} :
    A ∈ commonIsGδFamily τ σ ↔ A.Nonempty ∧ @IsGδ X τ A ∧ @IsGδ X σ A :=
  Iff.rfl

/-- If `τ` and `σ` are $\pi$-compatible topologies on `X` and at least one of `(X, τ)` or
`(X, σ)` is a Baire space, then the family of nonempty sets that are $G_\delta$ in both `τ`
and `σ` forms a $\pi$-network for both `(X, τ)` and `(X, σ)`. -/
theorem piCompatible_commonIsGδFamily_isPiNetwork {X : Type*} {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) (hBaire : @BaireSpace X τ ∨ @BaireSpace X σ) :
    (∀ O : Set X, IsOpen[τ] O → O.Nonempty →
      ∃ A ∈ commonIsGδFamily τ σ, A ⊆ O ∧ O ⊆ @closure X τ A) ∧
    (∀ O : Set X, IsOpen[σ] O → O.Nonempty →
      ∃ A ∈ commonIsGδFamily τ σ, A ⊆ O ∧ O ⊆ @closure X σ A) := by
  have hBaireτ : @BaireSpace X τ := hBaire.elim id (piCompatible_baireSpace_iff h).mpr
  have hBaireσ : @BaireSpace X σ := (piCompatible_baireSpace_iff h).mp hBaireτ
  refine ⟨?_, ?_⟩
  · intro O hO hne
    obtain ⟨B, hBne, hGτ, hGσ, hBO, hOcl⟩ := h.exists_isGδ_subset_closure hBaireτ hO hne
    exact ⟨B, ⟨hBne, hGτ, hGσ⟩, hBO, hOcl⟩
  · intro O hO hne
    obtain ⟨B, hBne, hGσ, hGτ, hBO, hOcl⟩ := h.symm.exists_isGδ_subset_closure hBaireσ hO hne
    exact ⟨B, ⟨hBne, hGτ, hGσ⟩, hBO, hOcl⟩

/-- For $\pi$-compatible topologies `τ` and `σ` on `X`, a subset `A` of `X` is dense in
`(X, τ)` if and only if `A` is dense in `(X, σ)`. -/
theorem piCompatible_dense_iff {X : Type*} {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) (A : Set X) :
    @Dense X τ A ↔ @Dense X σ A :=
  h.dense_iff

/-- $\pi$-compatible topologies on `X` have equal topological density. -/
theorem piCompatible_density_eq {X : Type u} {τ σ : TopologicalSpace X}
    (h : TopologicalSpace.PiCompatible τ σ) :
    @TopologicalSpace.density X τ = @TopologicalSpace.density X σ :=
  h.density_eq

end BaireAndDensity

/-! ## Products of $\pi$-Compatible Topologies -/

section Products

/-- Arbitrary products of $\pi$-compatible factor topologies are $\pi$-compatible. -/
theorem piCompatible_pi {ι : Type*} {X : ι → Type*} {τ σ : ∀ i : ι, TopologicalSpace (X i)}
    (h : ∀ i : ι, TopologicalSpace.PiCompatible (τ i) (σ i)) :
    TopologicalSpace.PiCompatible (@Pi.topologicalSpace ι X τ) (@Pi.topologicalSpace ι X σ) :=
  TopologicalSpace.PiCompatible.pi h

/-- Finite products indexed by `Fin n` of $\pi$-compatible factor topologies are
$\pi$-compatible. -/
theorem piCompatible_fin_pi {n : ℕ} {X : Fin n → Type*}
    {τ σ : ∀ i : Fin n, TopologicalSpace (X i)}
    (h : ∀ i : Fin n, TopologicalSpace.PiCompatible (τ i) (σ i)) :
    TopologicalSpace.PiCompatible
      (@Pi.topologicalSpace (Fin n) X τ) (@Pi.topologicalSpace (Fin n) X σ) :=
  piCompatible_pi h

/-- Finite products indexed by `Fin n` of $\pi$-compatible factor topologies have equal
topological density. -/
theorem piCompatible_fin_product_density_eq {n : ℕ} {X : Fin n → Type u}
    {τ σ : ∀ i : Fin n, TopologicalSpace (X i)}
    (h : ∀ i : Fin n, TopologicalSpace.PiCompatible (τ i) (σ i)) :
    @TopologicalSpace.density (∀ i : Fin n, X i) (@Pi.topologicalSpace (Fin n) X τ) =
      @TopologicalSpace.density (∀ i : Fin n, X i) (@Pi.topologicalSpace (Fin n) X σ) :=
  TopologicalSpace.PiCompatible.density_pi_eq h

/-- Finite products indexed by `Fin n` of $\pi$-compatible factor topologies are Baire spaces
simultaneously. -/
theorem piCompatible_fin_product_baireSpace_iff {n : ℕ} {X : Fin n → Type*}
    {τ σ : ∀ i : Fin n, TopologicalSpace (X i)}
    (h : ∀ i : Fin n, TopologicalSpace.PiCompatible (τ i) (σ i)) :
    @BaireSpace (∀ i : Fin n, X i) (@Pi.topologicalSpace (Fin n) X τ) ↔
      @BaireSpace (∀ i : Fin n, X i) (@Pi.topologicalSpace (Fin n) X σ) :=
  TopologicalSpace.PiCompatible.baireSpace_pi_iff h

end Products

end Papers.arxiv_2308_12799
