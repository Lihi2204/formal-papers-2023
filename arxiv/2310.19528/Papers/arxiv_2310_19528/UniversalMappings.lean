module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-E. Porst, "The history of the General
   Adjoint Functor Theorem", arXiv:2310.19528, https://arxiv.org/abs/2310.19528. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19528.ConcreteConverse
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Limits.SmallComplete

/-!
# Samuel's Universal Mapping Theorem, Proposition 1, and Freyd's GAFT

Formalization of Section 2.2 (*The problem of universal mappings*, lines 383–482) and Section 3
(*Freyd's GAFT (1964)*, lines 486–502) of Hans-E. Porst, *The history of the General Adjoint
Functor Theorem* (`arXiv:2310.19528`).

## Main declarations

- `Papers.arxiv_2310_19528.IsUniversalSTMapping`,
  `Papers.arxiv_2310_19528.nonempty_isUniversal_iff_existsUnique`,
  `Papers.arxiv_2310_19528.isUniversalSTMapping_concreteFunHom_iff`: universal `(S-T)`-mappings
  and their equivalence with `StructuredArrow.IsUniversal` for concrete functors.
- `Papers.arxiv_2310_19528.small_category_universal_arrow`: small-category product construction
  of universal arrows (using thinness of small complete categories).
- `Papers.arxiv_2310_19528.STMapping.HasSolSet`,
  `Papers.arxiv_2310_19528.HasObjectSolSet`,
  `Papers.arxiv_2310_19528.hasObjectSolSet_iff_solutionSetCondition`: Condition `SolSet` and
  its equivalence with Freyd's `SolutionSetCondition` for locally small codomains.
- `Papers.arxiv_2310_19528.STMapping.hasSolSet_of_hasSizeBound`,
  `Papers.arxiv_2310_19528.samuel_universalMapping_of_solSet`,
  `Papers.arxiv_2310_19528.samuel_universalMapping_of_hasSizeBound`: Samuel's two-step
  construction (product over a solution set followed by `T`-closure of the image).
- `Papers.arxiv_2310_19528.prop_one_tSet`,
  `Papers.arxiv_2310_19528.concreteClosure`,
  `Papers.arxiv_2310_19528.ConcreteHasSizeBound`,
  `Papers.arxiv_2310_19528.prop_one_concrete`: Proposition `\label{prop:1}` for both Samuel
  `TSet` categories and general concrete categories over `Type u`.
- `Papers.arxiv_2310_19528.exists_universal_arrow_of_preservesLimits_of_hasObjectSolSet`,
  `Papers.arxiv_2310_19528.gaft_of_hasObjectSolSet`,
  `Papers.arxiv_2310_19528.isRightAdjoint_iff_preservesLimits_and_hasObjectSolSet`: Freyd's
  General Adjoint Functor Theorem from `SolSet` and Kan's passage from universal arrows to left
  adjoints.

## Source correspondence

Anchored to `main.tex`:
- Section 2.2, universal mapping problem (lines 388–392): `IsUniversalSTMapping`,
  `nonempty_isUniversal_iff_existsUnique`, `isUniversalSTMapping_concreteFunHom_iff`.
- Section 2.2, small-category observation (lines 394–401): `small_category_universal_arrow`.
- Section 2.2, two-step construction (lines 403–455): `STMapping.hasSolSet_of_hasSizeBound`,
  `samuel_step2_equalizer_diagram`, `samuel_universalMapping_of_solSet`,
  `samuel_universalMapping_of_hasSizeBound`.
- Section 2.2, `\label{prop:1}` (lines 458–461): `prop_one_tSet`, `concreteClosure`,
  `ConcreteHasSizeBound`, `prop_one_concrete`.
- Section 2.2, Condition `SolSet` (lines 464–481): `STMapping.HasSolSet`, `HasObjectSolSet`.
- Section 3, Freyd's GAFT (lines 486–502): `hasObjectSolSet_iff_solutionSetCondition`,
  `exists_universal_arrow_of_preservesLimits_of_hasObjectSolSet`, `gaft_of_hasObjectSolSet`,
  `isRightAdjoint_iff_preservesLimits_and_hasObjectSolSet`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2310_19528

open CategoryTheory Limits PaperLib.CategoryTheory
open scoped Cardinal

universe w v v₁ u u' u''

section UniversalDefinitions

/-- A solution to Samuel's universal mapping problem for an `(S-T)`-mapping structure `M` at an
`S`-set `X`: an `(S-T)`-mapping `ψ : X.carrier → Y₀.carrier` through which every `(S-T)`-mapping
`φ ∈ M.Hom X Y` factors via a unique `T`-morphism `f : Y₀ ⟶ Y`. -/
def IsUniversalSTMapping {S T : StructureKind.{u}} (M : STMapping S T) (X : TSet S)
    (Y₀ : TSet T) (ψ : X.carrier → Y₀.carrier) : Prop :=
  ψ ∈ M.Hom X Y₀ ∧
    ∀ (Y : TSet T) (φ : X.carrier → Y.carrier), φ ∈ M.Hom X Y →
      ∃! f : Y₀ ⟶ Y, (f : Y₀.carrier → Y.carrier) ∘ ψ = φ

/-- Unfolding characterization of `IsUniversalSTMapping`. -/
@[grind =] lemma isUniversalSTMapping_iff {S T : StructureKind.{u}} (M : STMapping S T)
    (X : TSet S) (Y₀ : TSet T) (ψ : X.carrier → Y₀.carrier) :
    IsUniversalSTMapping M X Y₀ ψ ↔
      ψ ∈ M.Hom X Y₀ ∧
        ∀ (Y : TSet T) (φ : X.carrier → Y.carrier), φ ∈ M.Hom X Y →
          ∃! f : Y₀ ⟶ Y, (f : Y₀.carrier → Y.carrier) ∘ ψ = φ :=
  Iff.rfl

/-- Construct `StructuredArrow.IsUniversal (StructuredArrow.mk ψ)` from unique factorization of
every morphism `φ : X ⟶ E.obj Y` through `ψ`. -/
noncomputable def isUniversalOfExistsUnique {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{w} D] {E : D ⥤ C} {X : C} {Y₀ : D} (ψ : X ⟶ E.obj Y₀)
    (h : ∀ (Y : D) (φ : X ⟶ E.obj Y), ∃! f : Y₀ ⟶ Y, ψ ≫ E.map f = φ) :
    StructuredArrow.IsUniversal (StructuredArrow.mk ψ) :=
  IsInitial.ofUniqueHom
    (fun g ↦ StructuredArrow.homMk (h g.right g.hom).choose (h g.right g.hom).choose_spec.1)
    (fun g m ↦ by
      ext
      exact (h g.right g.hom).choose_spec.2 m.right m.w)

/-- Existence of a `StructuredArrow.IsUniversal` witness for `ψ : X ⟶ E.obj Y₀` is equivalent to
unique factorization of every `φ : X ⟶ E.obj Y` as `ψ ≫ E.map f`. -/
theorem nonempty_isUniversal_iff_existsUnique {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{w} D] {E : D ⥤ C} {X : C} {Y₀ : D} (ψ : X ⟶ E.obj Y₀) :
    Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) ↔
      ∀ (Y : D) (φ : X ⟶ E.obj Y), ∃! f : Y₀ ⟶ Y, ψ ≫ E.map f = φ := by
  constructor
  · rintro ⟨hUniv⟩ Y φ
    refine ⟨(hUniv.to (StructuredArrow.mk φ)).right, (hUniv.to (StructuredArrow.mk φ)).w,
      fun f hf ↦ ?_⟩
    have hm : StructuredArrow.homMk (f := StructuredArrow.mk ψ) (f' := StructuredArrow.mk φ) f hf =
        hUniv.to (StructuredArrow.mk φ) := IsInitial.hom_ext hUniv _ _
    exact congrArg StructuredArrow.Hom.right hm
  · intro h
    exact ⟨isUniversalOfExistsUnique ψ h⟩

/-- Any two `E`-universal arrows from the same object `X` are canonically isomorphic via a unique
morphism commuting with the universal maps. -/
noncomputable def universalArrowUniqueIso {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{w} D] {E : D ⥤ C} {X : C} {Y₁ Y₂ : D}
    {ψ₁ : X ⟶ E.obj Y₁} {ψ₂ : X ⟶ E.obj Y₂}
    (h₁ : StructuredArrow.IsUniversal (StructuredArrow.mk ψ₁))
    (h₂ : StructuredArrow.IsUniversal (StructuredArrow.mk ψ₂)) :
    Y₁ ≅ Y₂ :=
  (StructuredArrow.proj X E).mapIso (h₁.uniqueUpToIso h₂)

/-- The canonical isomorphism between two `E`-universal arrows commutes with the universal maps. -/
@[reassoc (attr := simp)] lemma universalArrowUniqueIso_comm {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{w} D] {E : D ⥤ C} {X : C} {Y₁ Y₂ : D}
    {ψ₁ : X ⟶ E.obj Y₁} {ψ₂ : X ⟶ E.obj Y₂}
    (h₁ : StructuredArrow.IsUniversal (StructuredArrow.mk ψ₁))
    (h₂ : StructuredArrow.IsUniversal (StructuredArrow.mk ψ₂)) :
    ψ₁ ≫ E.map (universalArrowUniqueIso h₁ h₂).hom = ψ₂ :=
  (h₁.uniqueUpToIso h₂).hom.w

/-- For the `(S-T)`-mapping family induced by a product-preserving concrete functor
`E : TSet K_T ⥤ TSet K_S`, universality of the induced `(S-T)`-mapping agrees with
`StructuredArrow.IsUniversal`. -/
theorem isUniversalSTMapping_concreteFunHom_iff {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    [∀ ι : Type u, PreservesLimitsOfShape (Discrete ι) E]
    {X : TSet K_S} {Y₀ : TSet K_T} (ψ₀ : X ⟶ E.obj Y₀) :
    IsUniversalSTMapping (stMappingOfConcreteFunctor E hE) X Y₀ (fun x ↦ hE.hom.app Y₀ (ψ₀ x)) ↔
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ₀)) := by
  rw [isUniversalSTMapping_iff, nonempty_isUniversal_iff_existsUnique]
  have hmem : (fun x ↦ hE.hom.app Y₀ (ψ₀ x)) ∈ (stMappingOfConcreteFunctor E hE).Hom X Y₀ :=
    ⟨ψ₀, fun _ ↦ rfl⟩
  have hcomp_iff : ∀ {Y : TSet K_T} (f : Y₀ ⟶ Y) (φ₀ : X ⟶ E.obj Y),
      ((f : Y₀.carrier → Y.carrier) ∘ (fun x ↦ hE.hom.app Y₀ (ψ₀ x)) =
        fun x ↦ hE.hom.app Y (φ₀ x)) ↔ ψ₀ ≫ E.map f = φ₀ := by
    intro Y f φ₀
    constructor
    · intro h
      refine ConcreteCategory.ext_apply fun x ↦ (asIso (hE.hom.app Y)).toEquiv.injective ?_
      have hnat := ConcreteCategory.congr_hom (hE.hom.naturality f) (ψ₀ x)
      have hx := congrFun h x
      change hE.hom.app Y (E.map f (ψ₀ x)) = f (hE.hom.app Y₀ (ψ₀ x)) at hnat
      change f (hE.hom.app Y₀ (ψ₀ x)) = hE.hom.app Y (φ₀ x) at hx
      exact hnat.trans hx
    · intro h
      funext x
      have hnat := ConcreteCategory.congr_hom (hE.hom.naturality f) (ψ₀ x)
      have hx := ConcreteCategory.congr_hom h x
      change hE.hom.app Y (E.map f (ψ₀ x)) = f (hE.hom.app Y₀ (ψ₀ x)) at hnat
      change E.map f (ψ₀ x) = φ₀ x at hx
      exact hnat.symm.trans (congrArg (hE.hom.app Y) hx)
  constructor
  · rintro ⟨-, hU⟩ Y φ₀
    obtain ⟨f, hf, huniq⟩ := hU Y (fun x ↦ hE.hom.app Y (φ₀ x)) ⟨φ₀, fun _ ↦ rfl⟩
    exact ⟨f, (hcomp_iff f φ₀).1 hf, fun g hg ↦ huniq g ((hcomp_iff g φ₀).2 hg)⟩
  · intro hU
    refine ⟨hmem, fun Y φ hφ ↦ ?_⟩
    obtain ⟨φ₀, hφ₀⟩ := hφ
    have hφ_eq : φ = fun x ↦ hE.hom.app Y (φ₀ x) := funext fun x ↦ (hφ₀ x).symm
    subst hφ_eq
    obtain ⟨f, hf, huniq⟩ := hU Y φ₀
    exact ⟨f, (hcomp_iff f φ₀).2 hf, fun g hg ↦ huniq g ((hcomp_iff g φ₀).1 hg)⟩

end UniversalDefinitions

section SmallCategoryObservation

/-- Any concrete category over `Type u` is locally `u`-small. -/
lemma locallySmall_of_concrete (C : Type u') [Category.{v} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] : LocallySmall.{u} C where
  hom_small _ _ := small_of_injective (forget C).map_injective

/-- For a `u`-small category `T` with all `u`-small products and a product-preserving functor
`E : T ⥤ S` into a locally `u`-small category `S`, the product `∏ᶜ` over all arrows
`X ⟶ E.obj Y` directly yields an `E`-universal arrow for every `X : S` (uniqueness following
automatically because any small category with small products is thin). -/
theorem small_category_universal_arrow {T : Type u} [SmallCategory T] [HasProducts.{u} T]
    {S : Type u'} [Category.{v} S] [LocallySmall.{u} S]
    (E : T ⥤ S) [∀ ι : Type u, PreservesLimitsOfShape (Discrete ι) E] (X : S) :
    ∃ (Y₀ : T) (ψ : X ⟶ E.obj Y₀),
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) := by
  let Δ : Type u := Σ Y : T, Shrink.{u} (X ⟶ E.obj Y)
  let fam : Δ → T := fun d ↦ d.1
  let Y₀ : T := ∏ᶜ fam
  have hFan : IsLimit (Fan.mk (E.obj Y₀) (fun d : Δ ↦ E.map (Pi.π fam d))) :=
    isLimitFanMkObjOfIsLimit E fam (Pi.π fam) (productIsProduct fam)
  let ψ : X ⟶ E.obj Y₀ := Fan.IsLimit.lift hFan fun d ↦ (equivShrink (X ⟶ E.obj d.1)).symm d.2
  refine ⟨Y₀, ψ, (nonempty_isUniversal_iff_existsUnique ψ).2 fun Y φ ↦ ?_⟩
  let d : Δ := ⟨Y, equivShrink (X ⟶ E.obj Y) φ⟩
  refine ⟨Pi.π fam d, ?_, fun g _ ↦ Subsingleton.elim g (Pi.π fam d)⟩
  have hfac := Fan.IsLimit.fac hFan (fun e : Δ ↦ (equivShrink (X ⟶ E.obj e.1)).symm e.2) d
  simpa [ψ, d] using hfac

end SmallCategoryObservation

section SolutionSetConditions

/-- Condition `SolSet` for an `(S-T)`-mapping structure `M`: for every `S`-set `X` there is a
`u`-small family `Z : ι → TSet T` of `T`-objects such that every `(S-T)`-mapping `φ ∈ M.Hom X Y`
factors through some `Z i` via an `(S-T)`-mapping and a `T`-morphism. -/
def STMapping.HasSolSet {S T : StructureKind.{u}} (M : STMapping S T) : Prop :=
  ∀ X : TSet S, ∃ (ι : Type u) (Z : ι → TSet T),
    ∀ (Y : TSet T) (φ : X.carrier → Y.carrier), φ ∈ M.Hom X Y →
      ∃ (i : ι) (ψ : X.carrier → (Z i).carrier) (f : Z i ⟶ Y),
        ψ ∈ M.Hom X (Z i) ∧ (f : (Z i).carrier → Y.carrier) ∘ ψ = φ

/-- Unfolding characterization of `STMapping.HasSolSet`. -/
@[grind =] lemma STMapping.hasSolSet_iff {S T : StructureKind.{u}} (M : STMapping S T) :
    M.HasSolSet ↔
      ∀ X : TSet S, ∃ (ι : Type u) (Z : ι → TSet T),
        ∀ (Y : TSet T) (φ : X.carrier → Y.carrier), φ ∈ M.Hom X Y →
          ∃ (i : ι) (ψ : X.carrier → (Z i).carrier) (f : Z i ⟶ Y),
            ψ ∈ M.Hom X (Z i) ∧ (f : (Z i).carrier → Y.carrier) ∘ ψ = φ :=
  Iff.rfl

/-- Object-based solution set condition `SolSet` for a functor `G : D ⥤ C`: for every `X : C`
there is a `w`-small family of objects `Z : ι → D` such that every arrow `φ : X ⟶ G.obj Y`
factors as `ψ ≫ G.map f` through some `Z i`. -/
def HasObjectSolSet {C : Type u'} [Category.{v} C] {D : Type u''} [Category.{v₁} D]
    (G : D ⥤ C) : Prop :=
  ∀ X : C, ∃ (ι : Type w) (Z : ι → D),
    ∀ (Y : D) (φ : X ⟶ G.obj Y),
      ∃ (i : ι) (ψ : X ⟶ G.obj (Z i)) (f : Z i ⟶ Y), ψ ≫ G.map f = φ

/-- Unfolding characterization of `HasObjectSolSet`. -/
@[grind =] lemma hasObjectSolSet_iff {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{v₁} D] (G : D ⥤ C) :
    HasObjectSolSet.{w} G ↔
      ∀ X : C, ∃ (ι : Type w) (Z : ι → D),
        ∀ (Y : D) (φ : X ⟶ G.obj Y),
          ∃ (i : ι) (ψ : X ⟶ G.obj (Z i)) (f : Z i ⟶ Y), ψ ≫ G.map f = φ :=
  Iff.rfl

/-- Condition `SolSet` implies Freyd's `SolutionSetCondition` whenever the codomain category `C`
is locally `w`-small. -/
theorem solutionSetCondition_of_hasObjectSolSet {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{v₁} D] (G : D ⥤ C) [LocallySmall.{w} C]
    (h : HasObjectSolSet.{w} G) : SolutionSetCondition.{w} G := by
  intro X
  obtain ⟨ι, Z, hZ⟩ := h X
  let ι' : Type w := Σ i : ι, Shrink.{w} (X ⟶ G.obj (Z i))
  refine ⟨ι', fun p ↦ Z p.1, fun p ↦ (equivShrink (X ⟶ G.obj (Z p.1))).symm p.2, fun Y φ ↦ ?_⟩
  obtain ⟨i, ψ, f, hfac⟩ := hZ Y φ
  refine ⟨⟨i, equivShrink (X ⟶ G.obj (Z i)) ψ⟩, f, ?_⟩
  simpa using hfac

/-- Freyd's `SolutionSetCondition` immediately implies `HasObjectSolSet` by forgetting the
distinguished family of arrows. -/
theorem hasObjectSolSet_of_solutionSetCondition {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{v₁} D] (G : D ⥤ C) (h : SolutionSetCondition.{w} G) :
    HasObjectSolSet.{w} G := by
  intro X
  obtain ⟨ι, B, f, hfac⟩ := h X
  refine ⟨ι, B, fun Y φ ↦ ?_⟩
  obtain ⟨i, g, hg⟩ := hfac Y φ
  exact ⟨i, f i, g, hg⟩

/-- Over a locally `w`-small codomain `C`, object-based `SolSet` and Freyd's arrow-based
`SolutionSetCondition` are equivalent. -/
theorem hasObjectSolSet_iff_solutionSetCondition {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{v₁} D] (G : D ⥤ C) [LocallySmall.{w} C] :
    HasObjectSolSet.{w} G ↔ SolutionSetCondition.{w} G :=
  ⟨solutionSetCondition_of_hasObjectSolSet G, hasObjectSolSet_of_solutionSetCondition G⟩

end SolutionSetConditions

section SamuelTwoStepConstruction

variable {K_S K_T : StructureKind.{u}}

/-- Step 1 (size reduction via Axiom `S₃` and `(S-T)₃`): under `IsTransportable K_T`,
`IsSamuelStructure K_T`, `HasSizeBound K_T`, and `M.HasSubobjectCorestriction`, the family
`Λ_X := Σ S : Set (κ (#X.carrier)).out, K_T.Struct S` witnesses `M.HasSolSet`. -/
theorem STMapping.hasSolSet_of_hasSizeBound [IsTransportable K_T] [IsSamuelStructure K_T]
    (hS3 : HasSizeBound K_T) (M : STMapping K_S K_T) (h3 : M.HasSubobjectCorestriction) :
    M.HasSolSet := by
  obtain ⟨κ, hmono, hκ⟩ := hS3
  intro X
  let U : Type u := (κ (#X.carrier)).out
  let Λ : Type u := Σ S : Set U, K_T.Struct S
  let Z : Λ → TSet K_T := fun p ↦ ⟨p.1, p.2⟩
  refine ⟨Λ, Z, fun Y φ hφ ↦ ?_⟩
  let hCl : IsTClosed Y (closure Y (Set.range φ)) := isTClosed_closure Y (Set.range φ)
  let Y' : TSet K_T := tClosedObj hCl
  let φ' : X.carrier → Y'.carrier :=
    fun x ↦ ⟨φ x, subset_closure Y (Set.range φ) ⟨x, rfl⟩⟩
  have hφ' : φ' ∈ M.Hom X Y' := M.closure_corestriction_mem h3 hφ
  have hcard : #(Y'.carrier) ≤ #U := by
    calc #(Y'.carrier)
        = #(closure Y (Set.range φ)) := rfl
      _ ≤ κ (#(Set.range φ)) := hκ Y (Set.range φ)
      _ ≤ κ (#X.carrier) := hmono Cardinal.mk_range_le
      _ = #U := (Cardinal.mk_out (κ (#X.carrier))).symm
  obtain ⟨emb⟩ := (Cardinal.le_def Y'.carrier U).1 hcard
  let S : Set U := Set.range emb
  let e : Y'.carrier ≃ S := Equiv.ofInjective emb emb.injective
  obtain ⟨τ, hIsoMem⟩ := IsTransportable.exists_transport Y'.struct e
  let isoHom : Y' ⟶ (⟨S, τ⟩ : TSet K_T) := ⟨e, K_T.iso_subset_hom hIsoMem⟩
  have hIsIso : IsIso isoHom := (TSet.isIso_iff_mem_iso isoHom).2 hIsoMem
  let iso : Y' ≅ ⟨S, τ⟩ := asIso isoHom
  refine ⟨⟨S, τ⟩, (iso.hom : Y'.carrier → S) ∘ φ', iso.inv ≫ tClosedHom hCl,
    M.comp_mem iso.hom hφ', funext fun x ↦ ?_⟩
  have hcancel : iso.inv (iso.hom (φ' x)) = φ' x := by
    have h := ConcreteCategory.congr_hom iso.hom_inv_id (φ' x)
    simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using h
  change tClosedHom hCl (iso.inv (iso.hom (φ' x))) = φ x
  rw [hcancel]
  exact tClosedHom_apply hCl (φ' x)

/-- Step 2 equalizer diagram: if `Y_0` is the `T`-closure of `Set.range ψ'` inside `Y'_0` with
inclusion `i : Y_0 ⟶ Y'_0`, then any pair of `T`-morphisms `f', g' : Y'_0 ⟶ Y` agreeing on `ψ'`
satisfies `i ≫ f' = i ≫ g'` (since `Y_0` lies inside `Eq(f', g')`). -/
theorem samuel_step2_equalizer_diagram [IsSamuelStructure K_T]
    {X : Type u} {Y'_0 Y : TSet K_T} (ψ' : X → Y'_0.carrier)
    (f' g' : Y'_0 ⟶ Y) (hfg : (f' : Y'_0.carrier → Y.carrier) ∘ ψ' = g' ∘ ψ') :
    let hCl := isTClosed_closure Y'_0 (Set.range ψ')
    tClosedHom hCl ≫ f' = tClosedHom hCl ≫ g' := by
  intro hCl
  have hsub : closure Y'_0 (Set.range ψ') ⊆ { y : Y'_0.carrier | f' y = g' y } := by
    refine closure_minimal ?_ (isTClosed_equalizer f' g')
    rintro _ ⟨x, rfl⟩
    exact congrFun hfg x
  exact ConcreteCategory.ext_apply fun z ↦ hsub z.2

/-- Samuel's universal mapping theorem under `SolSet`: given `IsSamuelStructure K_T` and an
`(S-T)`-mapping `M : STMapping K_S K_T` satisfying `(S-T)₃` and `M.HasSolSet`, Samuel's two-step
construction (product over a solution set followed by `T`-closure of the image) produces a
universal `(S-T)`-mapping for every `S`-set `X`. -/
theorem samuel_universalMapping_of_solSet [IsSamuelStructure K_T]
    (M : STMapping K_S K_T) (h3 : M.HasSubobjectCorestriction) (hSol : M.HasSolSet)
    (X : TSet K_S) :
    ∃ (Y₀ : TSet K_T) (ψ : X.carrier → Y₀.carrier), IsUniversalSTMapping M X Y₀ ψ := by
  obtain ⟨ι, Z, hZ⟩ := hSol X
  let Δ : Type u := Σ i : ι, { ψ : X.carrier → (Z i).carrier // ψ ∈ M.Hom X (Z i) }
  let fam : Δ → TSet K_T := fun d ↦ Z d.1
  let Y'_0 : TSet K_T := prodObj fam
  let ψ' : X.carrier → Y'_0.carrier := fun x d ↦ d.2.1 x
  have hψ' : ψ' ∈ M.Hom X Y'_0 :=
    M.pi_mem Y'_0.struct (isProductStruct_prodObj fam) (fun d ↦ d.2.1) (fun d ↦ d.2.2)
  have hWeak : ∀ (Y : TSet K_T) (φ : X.carrier → Y.carrier), φ ∈ M.Hom X Y →
      ∃ h : Y'_0 ⟶ Y, (h : Y'_0.carrier → Y.carrier) ∘ ψ' = φ := fun Y φ hφ ↦ by
    obtain ⟨i, ψ₁, f, hψ₁, hfac⟩ := hZ Y φ hφ
    let d : Δ := ⟨i, ⟨ψ₁, hψ₁⟩⟩
    refine ⟨prodProj fam d ≫ f, funext fun x ↦ ?_⟩
    exact congrFun hfac x
  let hCl : IsTClosed Y'_0 (closure Y'_0 (Set.range ψ')) :=
    isTClosed_closure Y'_0 (Set.range ψ')
  let Y₀ : TSet K_T := tClosedObj hCl
  let incl : Y₀ ⟶ Y'_0 := tClosedHom hCl
  let ψ : X.carrier → Y₀.carrier := fun x ↦ ⟨ψ' x, subset_closure Y'_0 (Set.range ψ') ⟨x, rfl⟩⟩
  have hψ : ψ ∈ M.Hom X Y₀ := M.closure_corestriction_mem h3 hψ'
  refine ⟨Y₀, ψ, hψ, fun Y φ hφ ↦ ?_⟩
  obtain ⟨h, hh⟩ := hWeak Y φ hφ
  refine ⟨incl ≫ h, funext fun x ↦ congrFun hh x, fun g hg ↦ ?_⟩
  let f₀ : Y₀ ⟶ Y := incl ≫ h
  have hEq : IsTClosed Y₀ { y : Y₀.carrier | g y = f₀ y } := isTClosed_equalizer g f₀
  have hmemE : ∀ x : X.carrier, ψ x ∈ { y : Y₀.carrier | g y = f₀ y } := fun x ↦
    (congrFun hg x).trans (congrFun hh x).symm
  let ψE : X.carrier → (tClosedObj hEq).carrier := fun x ↦ ⟨ψ x, hmemE x⟩
  have hψE : ψE ∈ M.Hom X (tClosedObj hEq) := h3 hEq.choose_spec hψ hmemE
  obtain ⟨r, hr⟩ := hWeak (tClosedObj hEq) ψE hψE
  let endo : Y'_0 ⟶ Y'_0 := r ≫ tClosedHom hEq ≫ incl
  have hendo_ψ' : (endo : Y'_0.carrier → Y'_0.carrier) ∘ ψ' = (𝟙 Y'_0 : Y'_0 ⟶ Y'_0) ∘ ψ' := by
    funext x
    have hrx : r (ψ' x) = ψE x := congrFun hr x
    change incl (tClosedHom hEq (r (ψ' x))) = ψ' x
    rw [hrx]
    rfl
  have hfix : incl ≫ endo = incl ≫ 𝟙 Y'_0 :=
    samuel_step2_equalizer_diagram ψ' endo (𝟙 Y'_0) hendo_ψ'
  refine ConcreteCategory.ext_apply fun y ↦ ?_
  have hy_fix : incl (tClosedHom hEq (r (incl y))) = incl y := by
    have h1 := ConcreteCategory.congr_hom hfix y
    simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply, endo] using h1
  have hy_eq : tClosedHom hEq (r (incl y)) = y := Subtype.ext hy_fix
  rw [← hy_eq]
  exact (r (incl y)).2

/-- Samuel's universal mapping theorem under Axiom `S₃`: given `IsTransportable K_T`,
`IsSamuelStructure K_T`, `HasSizeBound K_T`, and an `(S-T)`-mapping `M : STMapping K_S K_T`
satisfying `(S-T)₃`, every `S`-set `X` admits a universal `(S-T)`-mapping. -/
theorem samuel_universalMapping_of_hasSizeBound [IsTransportable K_T] [IsSamuelStructure K_T]
    (hS3 : HasSizeBound K_T) (M : STMapping K_S K_T) (h3 : M.HasSubobjectCorestriction)
    (X : TSet K_S) :
    ∃ (Y₀ : TSet K_T) (ψ : X.carrier → Y₀.carrier), IsUniversalSTMapping M X Y₀ ψ :=
  samuel_universalMapping_of_solSet M h3 (M.hasSolSet_of_hasSizeBound hS3 h3) X

/-- Proposition 1 for Samuel `TSet` categories: if `K_T` is a transportable Samuel structure
satisfying Axiom `S₃`, `forget (TSet K_S)` creates `u`-small limits, and
`E : TSet K_T ⥤ TSet K_S` is concrete, then `E` preserves `u`-small limits, admits an
`E`-universal arrow for every `S`-object, and is a right adjoint. -/
theorem prop_one_tSet [IsTransportable K_T] [IsSamuelStructure K_T]
    [CreatesLimitsOfSize.{u, u} (forget (TSet K_S))]
    (hS3 : HasSizeBound K_T) (E : TSet K_T ⥤ TSet K_S)
    (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) :
    PreservesLimitsOfSize.{u, u} E ∧
      (∀ X : TSet K_S, ∃ (Y₀ : TSet K_T) (ψ : X ⟶ E.obj Y₀),
        Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ))) ∧
      E.IsRightAdjoint := by
  have hPres : PreservesLimitsOfSize.{u, u} E := TSet.preservesLimitsOfSize_of_concrete E hE
  let M : STMapping K_S K_T := stMappingOfConcreteFunctor E hE
  have h3 : M.HasSubobjectCorestriction :=
    stMappingOfConcreteFunctor_hasSubobjectCorestriction E hE
  have hUniv : ∀ X : TSet K_S, ∃ (Y₀ : TSet K_T) (ψ : X ⟶ E.obj Y₀),
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) := fun X ↦ by
    obtain ⟨Y₀, ψ, hU⟩ := samuel_universalMapping_of_hasSizeBound hS3 M h3 X
    obtain ⟨ψ₀, hψ₀⟩ := hU.1
    have hψ_eq : ψ = fun x ↦ hE.hom.app Y₀ (ψ₀ x) := funext fun x ↦ (hψ₀ x).symm
    subst hψ_eq
    exact ⟨Y₀, ψ₀, (isUniversalSTMapping_concreteFunHom_iff E hE ψ₀).1 hU⟩
  have hInit : ∀ X : TSet K_S, HasInitial (StructuredArrow X E) := fun X ↦ by
    obtain ⟨Y₀, ψ, ⟨h⟩⟩ := hUniv X
    exact h.hasInitial
  exact ⟨hPres, hUniv, isRightAdjointOfStructuredArrowInitials E⟩

end SamuelTwoStepConstruction

section GeneralConcretePropositionOne

section ConcreteClosureAPI

variable {T : Type u'} [Category.{v} T] {FT : T → T → Type*} {CT : T → Type u}
  [∀ X Y, FunLike (FT X Y) (CT X) (CT Y)] [ConcreteCategory.{u} T FT]

/-- A subset `S ⊆ (forget T).obj Y` is the range of a concrete subobject if it is the range of
some `(forget T)`-initial injection `m : A ⟶ Y`. -/
def IsConcreteSubobjectRange (Y : T) (S : Set ((forget T).obj Y)) : Prop :=
  ∃ (A : T) (m : A ⟶ Y), IsInitialInjection (forget T) m ∧ Set.range ((forget T).map m) = S

/-- Unfolding characterization of `IsConcreteSubobjectRange`. -/
@[grind =] lemma isConcreteSubobjectRange_iff (Y : T) (S : Set ((forget T).obj Y)) :
    IsConcreteSubobjectRange Y S ↔
      ∃ (A : T) (m : A ⟶ Y), IsInitialInjection (forget T) m ∧ Set.range ((forget T).map m) = S :=
  Iff.rfl

/-- The `T`-closure of a subset `Z ⊆ (forget T).obj Y` in a general concrete category `T`: the
intersection of all ranges of `(forget T)`-initial injections into `Y` containing `Z`. -/
def concreteClosure (Y : T) (Z : Set ((forget T).obj Y)) : Set ((forget T).obj Y) :=
  ⋂₀ { S : Set ((forget T).obj Y) | IsConcreteSubobjectRange Y S ∧ Z ⊆ S }

/-- Unfolding characterization of `concreteClosure`. -/
lemma concreteClosure_def (Y : T) (Z : Set ((forget T).obj Y)) :
    concreteClosure Y Z =
      ⋂₀ { S : Set ((forget T).obj Y) | IsConcreteSubobjectRange Y S ∧ Z ⊆ S } :=
  rfl

/-- Any subset `Z` is contained in `concreteClosure Y Z`. -/
lemma subset_concreteClosure (Y : T) (Z : Set ((forget T).obj Y)) : Z ⊆ concreteClosure Y Z :=
  fun _ hx _ hS ↦ hS.2 hx

/-- Minimality of `concreteClosure Y Z` among concrete subobject ranges containing `Z`. -/
lemma concreteClosure_minimal {Y : T} {Z S : Set ((forget T).obj Y)}
    (hZ : Z ⊆ S) (hS : IsConcreteSubobjectRange Y S) : concreteClosure Y Z ⊆ S :=
  Set.sInter_subset_of_mem ⟨hS, hZ⟩

/-- When `forget T` creates `u`-small limits, `concreteClosure Y Z` is itself realized as the
range of a `(forget T)`-initial injection into `Y`. -/
lemma isConcreteSubobjectRange_concreteClosure [CreatesLimitsOfSize.{u, u} (forget T)]
    (Y : T) (Z : Set ((forget T).obj Y)) :
    IsConcreteSubobjectRange Y (concreteClosure Y Z) := by
  let ι : Type u := { S : Set ((forget T).obj Y) // IsConcreteSubobjectRange Y S ∧ Z ⊆ S }
  choose A m hm_init hm_range using fun s : ι ↦ s.2.1
  obtain ⟨W, w, hw_init, hw_range⟩ := exists_concreteIntersection_of_createsLimits m hm_init
  refine ⟨W, w, hw_init, ?_⟩
  rw [hw_range]
  ext y
  simp only [Set.mem_iInter, hm_range, concreteClosure_def, Set.mem_sInter, Set.mem_ofPred_eq,
    Subtype.forall, ι]

/-- Axiom `S₃` for an arbitrary concrete category `T` over `Type u`: there exists a monotone
cardinal function `κ` bounding `#(concreteClosure Y Z)` by `κ (#Z)`. -/
def ConcreteHasSizeBound (T : Type u') [Category.{v} T] {FT : T → T → Type*} {CT : T → Type u}
    [∀ X Y, FunLike (FT X Y) (CT X) (CT Y)] [ConcreteCategory.{u} T FT] : Prop :=
  ∃ κ : Cardinal.{u} → Cardinal.{u}, Monotone κ ∧
    ∀ (Y : T) (Z : Set ((forget T).obj Y)), #(concreteClosure Y Z) ≤ κ (#Z)

/-- Unfolding characterization of `ConcreteHasSizeBound`. -/
@[grind =] lemma concreteHasSizeBound_iff (T : Type u') [Category.{v} T]
    {FT : T → T → Type*} {CT : T → Type u} [∀ X Y, FunLike (FT X Y) (CT X) (CT Y)]
    [ConcreteCategory.{u} T FT] :
    ConcreteHasSizeBound T ↔
      ∃ κ : Cardinal.{u} → Cardinal.{u}, Monotone κ ∧
        ∀ (Y : T) (Z : Set ((forget T).obj Y)), #(concreteClosure Y Z) ≤ κ (#Z) :=
  Iff.rfl

end ConcreteClosureAPI

/-- For a transportable Samuel structure `K_T`, `concreteClosure Y Z` agrees with Samuel's
`closure Y Z`. -/
lemma concreteClosure_tSet_eq {K_T : StructureKind.{u}} [IsTransportable K_T]
    (Y : TSet K_T) (Z : Set Y.carrier) :
    concreteClosure Y Z = closure Y Z := by
  ext y
  simp only [concreteClosure_def, closure_def, Set.mem_sInter, Set.mem_ofPred_eq]
  constructor
  · intro hy S ⟨hS, hZS⟩
    refine hy S ⟨⟨tClosedObj hS, tClosedHom hS, isInitialInjection_tClosedHom hS, ?_⟩, hZS⟩
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2
    · intro hw
      exact ⟨⟨w, hw⟩, rfl⟩
  · rintro hy S ⟨⟨A, m, hm_init, hm_range⟩, hZS⟩
    have hm_inj : Function.Injective (m : A.carrier → Y.carrier) := hm_init.injective
    have hm_range' : Set.range (m : A.carrier → Y.carrier) = S := hm_range
    let e : A.carrier ≃ S := Equiv.ofBijective
      (fun a : A.carrier ↦ (⟨m a, hm_range' ▸ ⟨a, rfl⟩⟩ : S))
      ⟨fun _ _ h ↦ hm_inj (Subtype.ext_iff.1 h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨a, rfl⟩ := hm_range' ▸ hy
        exact ⟨a, rfl⟩⟩
    have he_val : ∀ a : A.carrier, (e a : Y.carrier) = m a := fun _ ↦ rfl
    obtain ⟨τ, hIsoMem⟩ := IsTransportable.exists_transport A.struct e
    let isoHom : A ⟶ (⟨S, τ⟩ : TSet K_T) := ⟨e, K_T.iso_subset_hom hIsoMem⟩
    have hIsIso : IsIso isoHom := (TSet.isIso_iff_mem_iso isoHom).2 hIsoMem
    let iso : A ≅ ⟨S, τ⟩ := asIso isoHom
    have hInd : IsInduced Y S τ := by
      refine ⟨?_, fun F f hf ↦ ?_⟩
      · have hval : (Subtype.val : S → Y.carrier) = (iso.inv ≫ m : (⟨S, τ⟩ : TSet K_T) ⟶ Y) := by
          funext s
          have h1 : iso.hom (iso.inv s) = s := by
            have hc := ConcreteCategory.congr_hom iso.inv_hom_id s
            simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using hc
          have h2 : (iso.hom (iso.inv s) : Y.carrier) = m (iso.inv s) := he_val (iso.inv s)
          exact (congrArg Subtype.val h1).symm.trans h2
        rw [hval]
        exact (iso.inv ≫ m).mem_hom
      · have hrange : Set.range ((forget (TSet K_T)).map f) ⊆
            Set.range ((forget (TSet K_T)).map m) := by
          rw [hm_range]
          rintro _ ⟨x, rfl⟩
          exact hf x
        obtain ⟨g, hg, -⟩ := hm_init.existsUnique_factor f hrange
        have hfun : (fun x ↦ (⟨f x, hf x⟩ : S)) = (g ≫ iso.hom : F ⟶ ⟨S, τ⟩) := by
          funext x
          apply Subtype.ext
          have hgx : m (g x) = f x := ConcreteCategory.congr_hom hg x
          have hegx : ((g ≫ iso.hom) x : Y.carrier) = m (g x) := he_val (g x)
          exact hgx.symm.trans hegx.symm
        rw [hfun]
        exact (g ≫ iso.hom).mem_hom
    exact hy S ⟨⟨τ, hInd⟩, hZS⟩

/-- For a transportable Samuel structure `K_T`, `HasSizeBound K_T` is equivalent to
`ConcreteHasSizeBound (TSet K_T)`. -/
theorem concreteHasSizeBound_tSet_iff {K_T : StructureKind.{u}} [IsTransportable K_T] :
    ConcreteHasSizeBound (TSet K_T) ↔ HasSizeBound K_T := by
  simp only [concreteHasSizeBound_iff, hasSizeBound_iff, TSet.forget_obj, concreteClosure_tSet_eq]

/-- In a fiber-small concrete category `T` whose forgetful functor creates `u`-small limits and
satisfies `ConcreteHasSizeBound T`, any concrete functor `E : T ⥤ S` (where `forget S` also
creates `u`-small limits) satisfies `HasObjectSolSet.{u} E`. -/
theorem hasObjectSolSet_of_concreteHasSizeBound
    {S : Type u'} [Category.{v} S] {FS : S → S → Type*} {CS : S → Type u}
    [∀ X Y, FunLike (FS X Y) (CS X) (CS Y)] [ConcreteCategory.{u} S FS]
    [CreatesLimitsOfSize.{u, u} (forget S)]
    {T : Type u''} [Category.{v₁} T] {FT : T → T → Type*} {CT : T → Type u}
    [∀ X Y, FunLike (FT X Y) (CT X) (CT Y)] [ConcreteCategory.{u} T FT]
    [CreatesLimitsOfSize.{u, u} (forget T)] [FiberSmall (forget T)]
    (hS3 : ConcreteHasSizeBound T) (E : T ⥤ S) (hE : E ⋙ forget S ≅ forget T) :
    HasObjectSolSet.{u} E := by
  obtain ⟨κ, hmono, hκ⟩ := hS3
  intro X
  let U : Type u := (κ (#((forget S).obj X))).out
  let Λ : Type u := Σ A : Set U, Shrink.{u} (IsoClassOver (forget T) A)
  let repObj : Λ → T := fun p ↦ (Quotient.out ((equivShrink _).symm p.2)).1
  refine ⟨Λ, repObj, fun Y φ ↦ ?_⟩
  let imSet : Set ((forget T).obj Y) := Set.range (fun x ↦ hE.hom.app Y ((forget S).map φ x))
  obtain ⟨W, m, hm_init, hm_range⟩ := isConcreteSubobjectRange_concreteClosure Y imSet
  have hcard : #((forget T).obj W) ≤ #U := by
    have hW_eq : #((forget T).obj W) = #(concreteClosure Y imSet) := by
      rw [← hm_range]
      exact Cardinal.eq.2 ⟨Equiv.ofInjective ((forget T).map m) hm_init.injective⟩
    calc #((forget T).obj W)
        = #(concreteClosure Y imSet) := hW_eq
      _ ≤ κ (#imSet) := hκ Y imSet
      _ ≤ κ (#((forget S).obj X)) := hmono Cardinal.mk_range_le
      _ = #U := (Cardinal.mk_out (κ (#((forget S).obj X)))).symm
  obtain ⟨emb⟩ := (Cardinal.le_def ((forget T).obj W) U).1 hcard
  let A : Set U := Set.range emb
  let eWA : (forget T).obj W ≃ A := Equiv.ofInjective emb emb.injective
  let q : IsoClassOver (forget T) A :=
    Quotient.mk (IsoClassOverSetoid (forget T) A) ⟨W, ⟨eWA⟩⟩
  let p : Λ := ⟨A, equivShrink (IsoClassOver (forget T) A) q⟩
  have hIsoRep : Nonempty (W ≅ repObj p) := by
    have hq_eq : Quotient.mk (IsoClassOverSetoid (forget T) A) (Quotient.out q) = q :=
      Quotient.out_eq q
    have hrel : (IsoClassOverSetoid (forget T) A).r (Quotient.out q) ⟨W, ⟨eWA⟩⟩ :=
      Quotient.exact hq_eq
    have hrep : repObj p = (Quotient.out q).1 := by
      simp [repObj, p]
    rw [hrep]
    exact ⟨hrel.some.symm⟩
  obtain ⟨iso⟩ := hIsoRep
  have hEm_inj : Function.Injective ((forget S).map (E.map m)) := by
    intro w₁ w₂ hw
    apply (asIso (hE.hom.app W)).toEquiv.injective
    apply hm_init.injective
    have h1 := ConcreteCategory.congr_hom (hE.hom.naturality m) w₁
    have h2 := ConcreteCategory.congr_hom (hE.hom.naturality m) w₂
    exact h1.symm.trans ((congrArg (hE.hom.app Y) hw).trans h2)
  have hEm_init : IsInitialInjection (forget S) (E.map m) :=
    isInitialInjection_of_injective (forget S) (E.map m) hEm_inj
  have hrange : Set.range ((forget S).map φ) ⊆ Set.range ((forget S).map (E.map m)) := by
    rintro _ ⟨x, rfl⟩
    have hmem : hE.hom.app Y ((forget S).map φ x) ∈ Set.range ((forget T).map m) := by
      rw [hm_range]
      exact subset_concreteClosure Y imSet ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    refine ⟨hE.inv.app W w, (asIso (hE.hom.app Y)).toEquiv.injective ?_⟩
    have hnat := ConcreteCategory.congr_hom (hE.hom.naturality m) (hE.inv.app W w)
    have hhi : hE.hom.app W (hE.inv.app W w) = w :=
      ConcreteCategory.congr_hom (hE.inv_hom_id_app W) w
    change hE.hom.app Y ((forget S).map (E.map m) (hE.inv.app W w)) =
      (forget T).map m (hE.hom.app W (hE.inv.app W w)) at hnat
    change hE.hom.app Y ((forget S).map (E.map m) (hE.inv.app W w)) =
      hE.hom.app Y ((forget S).map φ x)
    rw [hnat, hhi, hw]
  obtain ⟨φ', hφ', -⟩ := hEm_init.existsUnique_factor φ hrange
  refine ⟨p, φ' ≫ E.map iso.hom, iso.inv ≫ m, ?_⟩
  rw [Category.assoc, ← E.map_comp, Iso.hom_inv_id_assoc, hφ']

/-- Proposition 1 for general concrete categories over `Type u`: if `S` and `T` are concrete
categories whose forgetful functors create `u`-small limits, `T` is fiber-small and satisfies
Axiom `S₃` (`ConcreteHasSizeBound T`), and `E : T ⥤ S` is a concrete functor, then `E` preserves
`u`-small limits, admits an `E`-universal arrow for every `X : S` (constructed via Samuel's
product-and-closure method), and is a right adjoint. -/
theorem prop_one_concrete
    {S : Type u'} [Category.{v} S] {FS : S → S → Type*} {CS : S → Type u}
    [∀ X Y, FunLike (FS X Y) (CS X) (CS Y)] [ConcreteCategory.{u} S FS]
    [CreatesLimitsOfSize.{u, u} (forget S)]
    {T : Type u''} [Category.{v₁} T] {FT : T → T → Type*} {CT : T → Type u}
    [∀ X Y, FunLike (FT X Y) (CT X) (CT Y)] [ConcreteCategory.{u} T FT]
    [CreatesLimitsOfSize.{u, u} (forget T)] [FiberSmall (forget T)]
    (hS3 : ConcreteHasSizeBound T) (E : T ⥤ S) (hE : E ⋙ forget S ≅ forget T) :
    PreservesLimitsOfSize.{u, u} E ∧
      HasObjectSolSet.{u} E ∧
      (∀ X : S, ∃ (Y₀ : T) (ψ : X ⟶ E.obj Y₀),
        Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ))) ∧
      E.IsRightAdjoint := by
  have : HasLimitsOfSize.{u, u} T := hasLimits_of_hasLimits_createsLimits (forget T)
  have : PreservesLimitsOfSize.{u, u} (forget T) := inferInstance
  have : (forget T).ReflectsIsomorphisms := reflectsIsomorphisms_of_createsLimitsOfSize.{u} _
  have : LocallySmall.{u} S := locallySmall_of_concrete S
  have hPres : PreservesLimitsOfSize.{u, u} E := preservesLimitsOfSize_of_concrete E hE
  have hSol : HasObjectSolSet.{u} E := hasObjectSolSet_of_concreteHasSizeBound hS3 E hE
  have hUniv : ∀ X : S, ∃ (Y₀ : T) (ψ : X ⟶ E.obj Y₀),
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) := fun X ↦ by
    obtain ⟨ι, Z, hZ⟩ := hSol X
    let Δ : Type u := Σ i : ι, Shrink.{u} (X ⟶ E.obj (Z i))
    let fam : Δ → T := fun d ↦ Z d.1
    let Y'_0 : T := ∏ᶜ fam
    have hFan : IsLimit (Fan.mk (E.obj Y'_0) (fun d : Δ ↦ E.map (Pi.π fam d))) :=
      isLimitFanMkObjOfIsLimit E fam (Pi.π fam) (productIsProduct fam)
    let ψ' : X ⟶ E.obj Y'_0 :=
      Fan.IsLimit.lift hFan fun d ↦ (equivShrink (X ⟶ E.obj (Z d.1))).symm d.2
    have hWeak : ∀ (Y : T) (φ : X ⟶ E.obj Y), ∃ h : Y'_0 ⟶ Y, ψ' ≫ E.map h = φ := fun Y φ ↦ by
      obtain ⟨i, ψ₁, f, hfac⟩ := hZ Y φ
      let d : Δ := ⟨i, equivShrink (X ⟶ E.obj (Z i)) ψ₁⟩
      refine ⟨Pi.π fam d ≫ f, ?_⟩
      rw [E.map_comp, ← Category.assoc]
      have hpr : ψ' ≫ E.map (Pi.π fam d) = ψ₁ := by
        simpa [ψ', d] using
          Fan.IsLimit.fac hFan (fun e : Δ ↦ (equivShrink (X ⟶ E.obj (Z e.1))).symm e.2) d
      rw [hpr, hfac]
    let imψ' : Set ((forget T).obj Y'_0) :=
      Set.range (fun x ↦ hE.hom.app Y'_0 ((forget S).map ψ' x))
    obtain ⟨Y₀, incl, hincl_init, hincl_range⟩ :=
      isConcreteSubobjectRange_concreteClosure Y'_0 imψ'
    have hEincl_inj : Function.Injective ((forget S).map (E.map incl)) := by
      intro w₁ w₂ hw
      apply (asIso (hE.hom.app Y₀)).toEquiv.injective
      apply hincl_init.injective
      have h1 := ConcreteCategory.congr_hom (hE.hom.naturality incl) w₁
      have h2 := ConcreteCategory.congr_hom (hE.hom.naturality incl) w₂
      exact h1.symm.trans ((congrArg (hE.hom.app Y'_0) hw).trans h2)
    have hEincl_init : IsInitialInjection (forget S) (E.map incl) :=
      isInitialInjection_of_injective (forget S) (E.map incl) hEincl_inj
    have hrange : Set.range ((forget S).map ψ') ⊆ Set.range ((forget S).map (E.map incl)) := by
      rintro _ ⟨x, rfl⟩
      have hmem : hE.hom.app Y'_0 ((forget S).map ψ' x) ∈ Set.range ((forget T).map incl) := by
        rw [hincl_range]
        exact subset_concreteClosure Y'_0 imψ' ⟨x, rfl⟩
      obtain ⟨w, hw⟩ := hmem
      refine ⟨hE.inv.app Y₀ w, (asIso (hE.hom.app Y'_0)).toEquiv.injective ?_⟩
      have hnat := ConcreteCategory.congr_hom (hE.hom.naturality incl) (hE.inv.app Y₀ w)
      have hhi : hE.hom.app Y₀ (hE.inv.app Y₀ w) = w :=
        ConcreteCategory.congr_hom (hE.inv_hom_id_app Y₀) w
      change hE.hom.app Y'_0 ((forget S).map (E.map incl) (hE.inv.app Y₀ w)) =
        (forget T).map incl (hE.hom.app Y₀ (hE.inv.app Y₀ w)) at hnat
      change hE.hom.app Y'_0 ((forget S).map (E.map incl) (hE.inv.app Y₀ w)) =
        hE.hom.app Y'_0 ((forget S).map ψ' x)
      rw [hnat, hhi, hw]
    obtain ⟨ψ, hψ_fac, -⟩ := hEincl_init.existsUnique_factor ψ' hrange
    refine ⟨Y₀, ψ, (nonempty_isUniversal_iff_existsUnique ψ).2 fun Y φ ↦ ?_⟩
    obtain ⟨h, hh⟩ := hWeak Y φ
    refine ⟨incl ≫ h, ?_, fun g hg ↦ ?_⟩
    · dsimp only
      rw [E.map_comp, ← Category.assoc, hψ_fac, hh]
    let f₀ : Y₀ ⟶ Y := incl ≫ h
    have : CreatesLimitsOfShape WalkingParallelPair (forget T) :=
      createsLimitsOfShapeAsSmall (forget T) WalkingParallelPair
    have : HasEqualizers T := hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget T)
    have : PreservesLimitsOfShape WalkingParallelPair (forget T) := inferInstance
    let eqι : equalizer g f₀ ⟶ Y₀ := equalizer.ι g f₀
    have heqι_init : IsInitialInjection (forget T) eqι :=
      isInitialInjection_equalizer_iota (forget T) g f₀
    have hcomp_init : IsInitialInjection (forget T) (eqι ≫ incl) :=
      heqι_init.comp hincl_init
    have him_sub : imψ' ⊆ Set.range ((forget T).map (eqι ≫ incl)) := by
      rintro _ ⟨x, rfl⟩
      have hEq_app : (forget T).map g (hE.hom.app Y₀ ((forget S).map ψ x)) =
          (forget T).map f₀ (hE.hom.app Y₀ ((forget S).map ψ x)) := by
        have hng := ConcreteCategory.congr_hom (hE.hom.naturality g) ((forget S).map ψ x)
        have hnf := ConcreteCategory.congr_hom (hE.hom.naturality f₀) ((forget S).map ψ x)
        have hf₀_fac : ψ ≫ E.map f₀ = φ := by
          change ψ ≫ E.map (incl ≫ h) = φ
          rw [E.map_comp, ← Category.assoc, hψ_fac, hh]
        have hgf : ψ ≫ E.map g = ψ ≫ E.map f₀ := hg.trans hf₀_fac.symm
        have hgfx := ConcreteCategory.congr_hom hgf x
        have hgfx' : (forget S).map (E.map g) ((forget S).map ψ x) =
            (forget S).map (E.map f₀) ((forget S).map ψ x) := by
          change (E.map g) (ψ x) = (E.map f₀) (ψ x)
          simpa only [CategoryTheory.comp_apply] using hgfx
        change hE.hom.app Y ((forget S).map (E.map g) ((forget S).map ψ x)) =
          (forget T).map g (hE.hom.app Y₀ ((forget S).map ψ x)) at hng
        change hE.hom.app Y ((forget S).map (E.map f₀) ((forget S).map ψ x)) =
          (forget T).map f₀ (hE.hom.app Y₀ ((forget S).map ψ x)) at hnf
        exact hng.symm.trans ((congrArg (hE.hom.app Y) hgfx').trans hnf)
      have hfork : IsLimit (Fork.ofι ((forget T).map eqι) (by
          rw [← (forget T).map_comp, ← (forget T).map_comp, equalizer.condition]) :
          Fork ((forget T).map g) ((forget T).map f₀)) :=
        isLimitForkMapOfIsLimit (forget T) (equalizer.condition g f₀) (equalizerIsEqualizer g f₀)
      obtain ⟨w, hw, -⟩ :=
        Types.unique_of_type_equalizer ((forget T).map eqι) _ hfork _ hEq_app
      refine ⟨w, ?_⟩
      rw [(forget T).map_comp, types_comp_apply, hw]
      have hni := ConcreteCategory.congr_hom (hE.hom.naturality incl) ((forget S).map ψ x)
      have hψx := ConcreteCategory.congr_hom hψ_fac x
      have hψx' : (forget S).map (E.map incl) ((forget S).map ψ x) = (forget S).map ψ' x := by
        change (E.map incl) (ψ x) = ψ' x
        simpa only [CategoryTheory.comp_apply] using hψx
      change hE.hom.app Y'_0 ((forget S).map (E.map incl) ((forget S).map ψ x)) =
        (forget T).map incl (hE.hom.app Y₀ ((forget S).map ψ x)) at hni
      exact hni.symm.trans (congrArg (hE.hom.app Y'_0) hψx')
    have hcl_sub : Set.range ((forget T).map incl) ⊆ Set.range ((forget T).map (eqι ≫ incl)) := by
      rw [hincl_range]
      exact concreteClosure_minimal him_sub ⟨equalizer g f₀, eqι ≫ incl, hcomp_init, rfl⟩
    have heqι_surj : Function.Surjective ((forget T).map eqι) := fun y ↦ by
      obtain ⟨w, hw⟩ := hcl_sub ⟨y, rfl⟩
      rw [(forget T).map_comp, types_comp_apply] at hw
      exact ⟨w, hincl_init.injective hw⟩
    have : IsIso ((forget T).map eqι) :=
      (isIso_iff_bijective _).2 ⟨heqι_init.injective, heqι_surj⟩
    have : IsIso eqι := isIso_of_reflects_iso eqι (forget T)
    have hcancel := equalizer.condition g f₀
    exact (cancel_epi eqι).1 hcancel
  have hInit : ∀ X : S, HasInitial (StructuredArrow X E) := fun X ↦ by
    obtain ⟨Y₀, ψ, ⟨h⟩⟩ := hUniv X
    exact h.hasInitial
  exact ⟨hPres, hSol, hUniv, isRightAdjointOfStructuredArrowInitials E⟩

end GeneralConcretePropositionOne

section FreydGAFT

variable {A : Type u'} [Category.{v} A] {B : Type u''} [Category.{v₁} B]

/-- Freyd's General Adjoint Functor Theorem (universal-arrow form): if `A` has `w`-small limits
and is locally `w`-small, `B` is locally `w`-small, and `G : A ⥤ B` preserves `w`-small limits
and satisfies `HasObjectSolSet.{w} G`, then every `X : B` admits a `G`-universal arrow. -/
theorem exists_universal_arrow_of_preservesLimits_of_hasObjectSolSet
    [HasLimitsOfSize.{w, w} A] [LocallySmall.{w} A] [LocallySmall.{w} B]
    (G : A ⥤ B) [PreservesLimitsOfSize.{w, w} G] (hSol : HasObjectSolSet.{w} G) (X : B) :
    ∃ (Y₀ : A) (ψ : X ⟶ G.obj Y₀),
      Nonempty (StructuredArrow.IsUniversal (StructuredArrow.mk ψ)) := by
  have hSSC : SolutionSetCondition.{w} G := solutionSetCondition_of_hasObjectSolSet G hSol
  have : G.IsRightAdjoint := isRightAdjoint_of_preservesLimits_of_solutionSetCondition G hSSC
  let adj := Adjunction.ofIsRightAdjoint G
  refine ⟨G.leftAdjoint.obj X, adj.unit.app X,
    ⟨isUniversalOfExistsUnique.{v, v₁, u'', u'} (adj.unit.app X) fun Y φ ↦ ?_⟩⟩
  refine ⟨(adj.homEquiv X Y).symm φ, ?_, fun f hf ↦ ?_⟩
  · exact (adj.homEquiv_unit (f := (adj.homEquiv X Y).symm φ)).symm.trans
      ((adj.homEquiv X Y).apply_symm_apply φ)
  · apply (adj.homEquiv X Y).injective
    exact ((adj.homEquiv_unit (f := f)).trans hf).trans
      ((adj.homEquiv X Y).apply_symm_apply φ).symm

/-- Freyd's General Adjoint Functor Theorem (adjunction form, combining universal arrows with
Kan's theorem): if `A` is `w`-small complete and locally `w`-small, `B` is locally `w`-small,
and `G : A ⥤ B` preserves `w`-small limits and satisfies `HasObjectSolSet.{w} G`, then `G` has
a left adjoint. -/
theorem gaft_of_hasObjectSolSet [HasLimitsOfSize.{w, w} A] [LocallySmall.{w} A]
    [LocallySmall.{w} B] (G : A ⥤ B) [PreservesLimitsOfSize.{w, w} G]
    (hSol : HasObjectSolSet.{w} G) : G.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition G
    (solutionSetCondition_of_hasObjectSolSet G hSol)

/-- Complete characterization of right adjoints on a `w`-small complete, locally `w`-small
category `A` into a locally `w`-small category `B`: `G` is a right adjoint if and only if `G`
preserves `w`-small limits and satisfies `HasObjectSolSet.{w} G` (equivalently
`SolutionSetCondition.{w} G`). -/
theorem isRightAdjoint_iff_preservesLimits_and_hasObjectSolSet [HasLimitsOfSize.{w, w} A]
    [LocallySmall.{w} A] [LocallySmall.{w} B] (G : A ⥤ B) :
    G.IsRightAdjoint ↔
      Nonempty (PreservesLimitsOfSize.{w, w} G) ∧ HasObjectSolSet.{w} G := by
  constructor
  · intro _
    exact ⟨⟨inferInstance⟩,
      hasObjectSolSet_of_solutionSetCondition G (solutionSetCondition_of_isRightAdjoint G)⟩
  · rintro ⟨⟨_⟩, hSol⟩
    exact gaft_of_hasObjectSolSet G hSol

end FreydGAFT

end Papers.arxiv_2310_19528
