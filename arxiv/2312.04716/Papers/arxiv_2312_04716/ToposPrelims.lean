module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo J. Dubuc, "From Yoneda to Topoi
   morphisms", arXiv:2312.04716 (v1), https://arxiv.org/abs/2312.04716v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.CanonicalTopology
public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Universal
public import PaperLib.CategoryTheory.Sites.Giraud
public import PaperLib.CategoryTheory.Sites.GiraudAxioms
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Pretopology
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.Logic.Small.Defs

/-!
# Preliminaries on Topos Theory

Formalization of the preliminaries on sites, pretopologies, topological generators, sheaves,
associated sheaf functors, canonical functors, Grothendieck topoi, and topos morphisms from
Eduardo J. Dubuc, *From Yoneda to Topoi morphisms*, `arXiv:2312.04716v1`.

## Main declarations

* **Sites, pretopologies, topological generators, and sheaves**:
  `Papers.arxiv_2312_04716.HasTopologicalGenerators`,
  `Papers.arxiv_2312_04716.hasTopologicalGenerators_iff`,
  `Papers.arxiv_2312_04716.HasPretopologyTopologicalGenerators`,
  `Papers.arxiv_2312_04716.hasTopologicalGenerators_toGrothendieck_of_pretopology`,
  `Papers.arxiv_2312_04716.canonicalPretopology`,
  `Papers.arxiv_2312_04716.mem_canonicalPretopology_iff`,
  `Papers.arxiv_2312_04716.ofArrows_mem_canonicalPretopology_iff`,
  `Papers.arxiv_2312_04716.canonicalPretopology_toGrothendieck`,
  `Papers.arxiv_2312_04716.hasPretopologyTopologicalGenerators_canonicalPretopology_type`,
  `Papers.arxiv_2312_04716.hasTopologicalGenerators_canonicalTopology_type`,
  `Papers.arxiv_2312_04716.IsSubcanonicalPretopology`,
  `Papers.arxiv_2312_04716.isSubcanonicalPretopology_iff_subcanonical`,
  `Papers.arxiv_2312_04716.isSubcanonicalPretopology_iff_yoneda_isSheaf`,
  `Papers.arxiv_2312_04716.isSheaf_toGrothendieck_iff_pretopology`,
  `Papers.arxiv_2312_04716.isSheafFor_ofArrows_iff_yoneda_desc`,
  `Papers.arxiv_2312_04716.natTrans_ext_of_isCoverDense`,
  `Papers.arxiv_2312_04716.natTrans_ext_of_hasPretopologyTopologicalGenerators`,
  `Papers.arxiv_2312_04716.sheafEquivOfTopologicalGenerators`,
  `Papers.arxiv_2312_04716.associatedSheafOfCoverDense`,
  `Papers.arxiv_2312_04716.associatedSheafAdjunctionOfCoverDense`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_associatedSheafOfCoverDense`,
  `Papers.arxiv_2312_04716.associatedSheafOfCoverDense_comp_inclusion_iso`,
  `Papers.arxiv_2312_04716.toAssociatedSheafOfCoverDense`,
  `Papers.arxiv_2312_04716.subcanonical_iff_yoneda_isSheaf`.
* **Associated sheaf and canonical functors**:
  `Papers.arxiv_2312_04716.associatedSheafAdjunction`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_associatedSheaf`,
  `Papers.arxiv_2312_04716.sheafification_comp_inclusion_iso`,
  `Papers.arxiv_2312_04716.toAssociatedSheaf`,
  `Papers.arxiv_2312_04716.canonicalFunctor`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_canonicalFunctor`,
  `Papers.arxiv_2312_04716.canonicalFunctor_sends_covering_to_effectiveEpimorphic`,
  `Papers.arxiv_2312_04716.canonicalFunctor_sends_covering_arrows_to_effectiveEpimorphic`,
  `Papers.arxiv_2312_04716.canonicalFunctor_sends_pretopology_to_effectiveEpimorphic`,
  `Papers.arxiv_2312_04716.canonicalFunctorIsoYoneda`,
  `Papers.arxiv_2312_04716.canonicalFunctorCompSheafToPresheafIso`,
  `Papers.arxiv_2312_04716.canonicalFunctor_fullyFaithful_of_subcanonical`.
* **Grothendieck topoi and canonical sheafification**:
  `Papers.arxiv_2312_04716.IsGrothendieckTopos`,
  `Papers.arxiv_2312_04716.isGrothendieckTopos_iff`,
  `Papers.arxiv_2312_04716.isGrothendieckTopos_hasLimits`,
  `Papers.arxiv_2312_04716.isGrothendieckTopos_hasColimits`,
  `Papers.arxiv_2312_04716.isGrothendieckTopos_hasFiniteLimits`,
  `Papers.arxiv_2312_04716.isGrothendieckTopos_of_sheaf`,
  `Papers.arxiv_2312_04716.exists_smallSite_equiv_of_topologicalGenerators`,
  `Papers.arxiv_2312_04716.isGrothendieckTopos_type`,
  `Papers.arxiv_2312_04716.isGrothendieckTopos_presheaf`,
  `Papers.arxiv_2312_04716.toposSheafify`,
  `Papers.arxiv_2312_04716.yonedaCompToposSheafifyIso`,
  `Papers.arxiv_2312_04716.toposSheafifyAdj`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_toposSheafify`.
* **Morphisms of topoi**:
  `Papers.arxiv_2312_04716.ToposMorphism`,
  `Papers.arxiv_2312_04716.ToposMorphism.instCategory`,
  `Papers.arxiv_2312_04716.ToposMorphism.homEquivInvImage`,
  `Papers.arxiv_2312_04716.ToposMorphism.id`,
  `Papers.arxiv_2312_04716.ToposMorphism.comp`.

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`):
  - Section `\ref{top_prelim}`, `\label{sheaf_def}`:
    `HasTopologicalGenerators`, `HasPretopologyTopologicalGenerators`,
    `hasTopologicalGenerators_toGrothendieck_of_pretopology`, `canonicalPretopology`,
    `mem_canonicalPretopology_iff`, `ofArrows_mem_canonicalPretopology_iff`,
    `canonicalPretopology_toGrothendieck`,
    `IsSubcanonicalPretopology`, `isSubcanonicalPretopology_iff_subcanonical`,
    `isSubcanonicalPretopology_iff_yoneda_isSheaf`, `isSheaf_toGrothendieck_iff_pretopology`,
    `subcanonical_iff_yoneda_isSheaf`.
  - `\label{ls_Sh}`: `natTrans_ext_of_isCoverDense`,
    `natTrans_ext_of_hasPretopologyTopologicalGenerators`, `sheafEquivOfTopologicalGenerators`.
  - `\label{sheaf_ass}`: `associatedSheafAdjunction`, `preservesFiniteLimits_associatedSheaf`,
    `sheafification_comp_inclusion_iso`, `toAssociatedSheaf`,
    `associatedSheafOfCoverDense`, `associatedSheafAdjunctionOfCoverDense`.
  - `\label{canonico}`: `canonicalFunctor`, `preservesFiniteLimits_canonicalFunctor`,
    `canonicalFunctor_sends_covering_to_effectiveEpimorphic`,
    `canonicalFunctor_sends_covering_arrows_to_effectiveEpimorphic`,
    `canonicalFunctor_sends_pretopology_to_effectiveEpimorphic`,
    `canonicalFunctorIsoYoneda`, `canonicalFunctorCompSheafToPresheafIso`,
    `canonicalFunctor_fullyFaithful_of_subcanonical`.
  - `\label{topos_def}`: `IsGrothendieckTopos`, `isGrothendieckTopos_hasLimits`,
    `isGrothendieckTopos_hasColimits`, `isGrothendieckTopos_hasFiniteLimits`,
    `isGrothendieckTopos_of_sheaf`, `isGrothendieckTopos_type`, `isGrothendieckTopos_presheaf`,
    `toposSheafify`, `yonedaCompToposSheafifyIso`, `toposSheafifyAdj`,
    `preservesFiniteLimits_toposSheafify`.
  - `\label{TOP}`: `ToposMorphism`, `ToposMorphism.instCategory`,
    `ToposMorphism.homEquivInvImage`.

## Formalization Notes

None.
-/

@[expose] public section

universe u u' u₁ u₂ u₃ v₁ v₂ v₃ w w'

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite PaperLib.CategoryTheory

/-! ## 1. Sites, topological generators, and sheaves -/

section TopologicalGenerators

/-- A site `(C, J)` has topological generators if there exists a small category `G` and a
fully faithful, cover-dense functor `ι : G ⥤ C`. -/
def HasTopologicalGenerators (C : Type u') [Category.{u} C]
    (J : GrothendieckTopology C) : Prop :=
  ∃ (G : Type u) (_ : SmallCategory G) (ι : G ⥤ C),
    ι.Full ∧ ι.Faithful ∧ ι.IsCoverDense J

lemma hasTopologicalGenerators_iff (C : Type u') [Category.{u} C]
    (J : GrothendieckTopology C) :
    HasTopologicalGenerators C J ↔
      ∃ (G : Type u) (_ : SmallCategory G) (ι : G ⥤ C),
        ι.Full ∧ ι.Faithful ∧ ι.IsCoverDense J :=
  Iff.rfl

/-- A Grothendieck topology `J` is subcanonical if and only if every representable presheaf is a
`J`-sheaf. -/
theorem subcanonical_iff_yoneda_isSheaf {C : Type u'} [Category.{u} C]
    (J : GrothendieckTopology C) :
    J.Subcanonical ↔ ∀ X : C, Presieve.IsSheaf J (CategoryTheory.yoneda.obj X) :=
  ⟨fun _ _ => GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _,
    GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj J⟩

/-- A site `(C, K)` given by a pretopology `K` has topological generators if there exists a
`Type u`-small set `G : Set C` such that every object `X : C` admits a `K`-covering presieve
`R ∈ K X` whose arrows all have domains in `G`. -/
def HasPretopologyTopologicalGenerators (C : Type u') [Category.{u} C] [HasPullbacks C]
    (K : Pretopology C) : Prop :=
  ∃ (G : Set C), Small.{u} G ∧
    ∀ X : C, ∃ R ∈ K X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), R f → Y ∈ G

/-- If `(C, K)` has a `Type u`-small generating set of objects `G` for the pretopology `K`, then
`(C, K.toGrothendieck)` has topological generators via the full subcategory on `Shrink.{u} G`. -/
theorem hasTopologicalGenerators_toGrothendieck_of_pretopology {C : Type u'} [Category.{u} C]
    [HasPullbacks C] (K : Pretopology C) (h : HasPretopologyTopologicalGenerators C K) :
    HasTopologicalGenerators C K.toGrothendieck := by
  obtain ⟨G, hsmall, hgen⟩ := h
  let obj : Shrink.{u} G → C := fun g => ((equivShrink.{u} G).symm g).1
  let ι : InducedCategory C obj ⥤ C := inducedFunctor obj
  refine ⟨InducedCategory C obj, inferInstance, ι, inferInstance, inferInstance, ⟨fun X => ?_⟩⟩
  obtain ⟨R, hRX, hRG⟩ := hgen X
  rw [Pretopology.mem_toGrothendieck]
  refine ⟨R, hRX, fun Y f hf => ?_⟩
  let g : Shrink.{u} G := equivShrink.{u} G ⟨Y, hRG f hf⟩
  have hobj : ι.obj g = Y :=
    congrArg Subtype.val ((equivShrink.{u} G).symm_apply_apply ⟨Y, hRG f hf⟩)
  exact ⟨g, eqToHom hobj.symm, eqToHom hobj ≫ f, by simp⟩

/-- The canonical pretopology on `C`, induced by `Sheaf.canonicalTopology C`. -/
def canonicalPretopology (C : Type u') [Category.{u} C] [HasPullbacks C] : Pretopology C :=
  (Sheaf.canonicalTopology C).toPretopology

/-- A presieve `R` is covering for `canonicalPretopology C` if and only if the sieve it generates
belongs to `Sheaf.canonicalTopology C`. -/
lemma mem_canonicalPretopology_iff {C : Type u'} [Category.{u} C] [HasPullbacks C]
    {X : C} (R : Presieve X) :
    R ∈ canonicalPretopology C X ↔ Sieve.generate R ∈ Sheaf.canonicalTopology C X :=
  (Sheaf.canonicalTopology C).mem_toPretopology (S := R)

/-- A presieve of arrows `Presieve.ofArrows Y π` belongs to `canonicalPretopology C X` if and
only if `(Y, π)` is a universal effective epimorphic family. -/
theorem ofArrows_mem_canonicalPretopology_iff {C : Type u'} [Category.{u} C] [HasPullbacks C]
    {X : C} {ι : Type w} (Y : ι → C) (π : (i : ι) → Y i ⟶ X) :
    Presieve.ofArrows Y π ∈ canonicalPretopology C X ↔ UniversalEffectiveEpiFamily Y π := by
  rw [mem_canonicalPretopology_iff]
  exact Sheaf.ofArrows_mem_canonicalTopology_iff Y π

/-- The Grothendieck topology generated by `canonicalPretopology C` is
`Sheaf.canonicalTopology C`. -/
theorem canonicalPretopology_toGrothendieck (C : Type u') [Category.{u} C] [HasPullbacks C] :
    (canonicalPretopology C).toGrothendieck = Sheaf.canonicalTopology C := by
  ext X S
  rw [Pretopology.mem_toGrothendieck]
  constructor
  · rintro ⟨R, hR, hRS⟩
    rw [mem_canonicalPretopology_iff] at hR
    exact (Sheaf.canonicalTopology C).superset_covering
      ((Sieve.generate_le_iff R S).2 hRS) hR
  · intro hS
    refine ⟨S.arrows, ?_, le_rfl⟩
    rw [mem_canonicalPretopology_iff, Sieve.generate_sieve]
    exact hS

/-- Unconditional non-degenerate witness for `HasPretopologyTopologicalGenerators`: the large site
`(Type u, canonicalPretopology (Type u))` is generated by the `Type u`-small singleton set
`{PUnit.{u + 1}}`, since every `X : Type u` is covered by the family of global elements
`(fun _ => x) : PUnit.{u + 1} ⟶ X` (`x : X`). -/
theorem hasPretopologyTopologicalGenerators_canonicalPretopology_type :
    HasPretopologyTopologicalGenerators.{u} (Type u) (canonicalPretopology (Type u)) := by
  refine ⟨{PUnit.{u + 1}}, inferInstance, fun X => ?_⟩
  let R : Presieve X :=
    Presieve.ofArrows (fun _ : X => PUnit.{u + 1}) (fun x => TypeCat.ofHom fun _ => x)
  refine ⟨R, ?_, ?_⟩
  · rw [ofArrows_mem_canonicalPretopology_iff, Types.universalEffectiveEpiFamily_iff]
    intro x
    exact ⟨x, PUnit.unit, rfl⟩
  · rintro Y f ⟨_⟩
    rfl

/-- Unconditional non-degenerate witness for `HasTopologicalGenerators`: the large canonical site
`(Type u, Sheaf.canonicalTopology (Type u))` admits a `Type u`-small category of topological
generators. -/
theorem hasTopologicalGenerators_canonicalTopology_type :
    HasTopologicalGenerators.{u} (Type u) (Sheaf.canonicalTopology (Type u)) := by
  rw [← canonicalPretopology_toGrothendieck (Type u)]
  exact hasTopologicalGenerators_toGrothendieck_of_pretopology
    (canonicalPretopology (Type u))
    hasPretopologyTopologicalGenerators_canonicalPretopology_type

/-- A pretopology `K` on `C` is subcanonical if every `K`-covering presieve is effective
epimorphic. -/
def IsSubcanonicalPretopology {C : Type u'} [Category.{u} C] [HasPullbacks C]
    (K : Pretopology C) : Prop :=
  ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → R.EffectiveEpimorphic

/-- A pretopology `K` is subcanonical if and only if every representable presheaf is a sheaf for
`K.toGrothendieck`. -/
theorem isSubcanonicalPretopology_iff_yoneda_isSheaf {C : Type u'} [Category.{u} C]
    [HasPullbacks C] (K : Pretopology C) :
    IsSubcanonicalPretopology K ↔
      ∀ X : C, Presieve.IsSheaf K.toGrothendieck (CategoryTheory.yoneda.obj X) := by
  simp_rw [Presieve.isSheaf_pretopology K, IsSubcanonicalPretopology,
    Presieve.EffectiveEpimorphic, Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda,
    ← Presieve.isSheafFor_iff_generate]
  exact ⟨fun h X Y R hR => h R hR X, fun h Y R hR X => h X R hR⟩

/-- A pretopology `K` is subcanonical if and only if its generated Grothendieck topology
`K.toGrothendieck` is subcanonical. -/
theorem isSubcanonicalPretopology_iff_subcanonical {C : Type u'} [Category.{u} C]
    [HasPullbacks C] (K : Pretopology C) :
    IsSubcanonicalPretopology K ↔ K.toGrothendieck.Subcanonical :=
  (isSubcanonicalPretopology_iff_yoneda_isSheaf K).trans
    (subcanonical_iff_yoneda_isSheaf K.toGrothendieck).symm

/-- A presheaf `H : Cᵒᵖ ⥤ Type u` is a sheaf for `K.toGrothendieck` if and only if it satisfies
the sheaf condition for every `K`-covering presieve. -/
theorem isSheaf_toGrothendieck_iff_pretopology {C : Type u'} [Category.{u} C]
    [HasPullbacks C] (K : Pretopology C) (H : Cᵒᵖ ⥤ Type u) :
    Presieve.IsSheaf K.toGrothendieck H ↔
      ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → R.IsSheafFor H :=
  Presieve.isSheaf_pretopology K

/-- A presheaf `H : Cᵒᵖ ⥤ Type u` satisfies `IsSheafFor` for a covering family
`Presieve.ofArrows Y π` if and only if it believes that `(yoneda.map (π i))` is a strict
epimorphic family in presheaves: every compatible family
`f : (i : ι) → yoneda.obj (Y i) ⟶ H` factors uniquely through `yoneda.obj X ⟶ H`. -/
theorem isSheafFor_ofArrows_iff_yoneda_desc {C : Type u'} [Category.{u} C]
    {X : C} {ι : Type w} (Y : ι → C) (π : (i : ι) → Y i ⟶ X) (H : Cᵒᵖ ⥤ Type u) :
    (Presieve.ofArrows Y π).IsSheafFor H ↔
      ∀ (f : (i : ι) → CategoryTheory.yoneda.obj (Y i) ⟶ H),
        (∀ {Z : C} (i j : ι) (x : Z ⟶ Y i) (y : Z ⟶ Y j),
          x ≫ π i = y ≫ π j →
            CategoryTheory.yoneda.map x ≫ f i = CategoryTheory.yoneda.map y ≫ f j) →
        ∃! m : CategoryTheory.yoneda.obj X ⟶ H,
          ∀ i : ι, CategoryTheory.yoneda.map (π i) ≫ m = f i := by
  rw [Presieve.isSheafFor_arrows_iff]
  constructor
  · intro h f hf
    let x : ∀ i : ι, H.obj (op (Y i)) := fun i => CategoryTheory.yonedaEquiv (f i)
    have hx : Presieve.Arrows.Compatible H π x := by
      intro i j Z a b hab
      dsimp [x]
      rw [CategoryTheory.yonedaEquiv_naturality, CategoryTheory.yonedaEquiv_naturality]
      exact congrArg CategoryTheory.yonedaEquiv (hf i j a b hab)
    obtain ⟨t, ht₁, ht₂⟩ := h x hx
    refine ⟨CategoryTheory.yonedaEquiv.symm t, fun i => ?_, fun m hm => ?_⟩
    · apply CategoryTheory.yonedaEquiv.injective
      rw [← CategoryTheory.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact ht₁ i
    · apply CategoryTheory.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      refine ht₂ (CategoryTheory.yonedaEquiv m) fun i => ?_
      rw [CategoryTheory.yonedaEquiv_naturality]
      exact congrArg CategoryTheory.yonedaEquiv (hm i)
  · intro h x hx
    let f : (i : ι) → CategoryTheory.yoneda.obj (Y i) ⟶ H := fun i =>
      CategoryTheory.yonedaEquiv.symm (x i)
    have hf : ∀ {Z : C} (i j : ι) (a : Z ⟶ Y i) (b : Z ⟶ Y j),
        a ≫ π i = b ≫ π j →
          CategoryTheory.yoneda.map a ≫ f i = CategoryTheory.yoneda.map b ≫ f j := by
      intro Z i j a b hab
      apply CategoryTheory.yonedaEquiv.injective
      rw [← CategoryTheory.yonedaEquiv_naturality, ← CategoryTheory.yonedaEquiv_naturality]
      dsimp [f]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hx i j Z a b hab
    obtain ⟨m, hm₁, hm₂⟩ := h f hf
    refine ⟨CategoryTheory.yonedaEquiv m, fun i => ?_, fun t ht => ?_⟩
    · rw [CategoryTheory.yonedaEquiv_naturality]
      have := congrArg CategoryTheory.yonedaEquiv (hm₁ i)
      dsimp [f] at this
      rwa [Equiv.apply_symm_apply] at this
    · have hm' : CategoryTheory.yonedaEquiv.symm t = m := by
        refine hm₂ (CategoryTheory.yonedaEquiv.symm t) fun i => ?_
        apply CategoryTheory.yonedaEquiv.injective
        rw [← CategoryTheory.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        dsimp [f]
        rw [Equiv.apply_symm_apply]
        exact ht i
      rw [← hm', Equiv.apply_symm_apply]

/-- Natural transformations between `J`-sheaves are determined by their restriction along a
full, cover-dense functor `ι : G ⥤ C`. -/
theorem natTrans_ext_of_isCoverDense {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} {G : Type u} [SmallCategory G] (ι : G ⥤ C)
    [ι.Full] [ι.IsCoverDense J] {A : Type w} [Category.{w'} A]
    {ℱ ℱ' : Sheaf J A} {α β : ℱ ⟶ ℱ'}
    (h : ∀ g : G, α.hom.app (op (ι.obj g)) = β.hom.app (op (ι.obj g))) :
    α = β := by
  have hw : whiskerLeft ι.op α.hom = whiskerLeft ι.op β.hom := by
    ext ⟨g⟩
    exact h g
  exact Sheaf.hom_ext ((IsCoverDense.sheafHom_eq ι α.hom).symm.trans
    (by rw [hw]; exact IsCoverDense.sheafHom_eq ι β.hom))

/-- Natural transformations between `K.toGrothendieck`-sheaves are determined by their components on
a `Type u`-small set of topological generators `G : Set C`. -/
theorem natTrans_ext_of_hasPretopologyTopologicalGenerators {C : Type u'} [Category.{u} C]
    [HasPullbacks C] {K : Pretopology C} {G : Set C} (hsmall : Small.{u} G)
    (hgen : ∀ X : C, ∃ R ∈ K X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), R f → Y ∈ G)
    {A : Type w} [Category.{w'} A] {ℱ ℱ' : Sheaf K.toGrothendieck A} {α β : ℱ ⟶ ℱ'}
    (h : ∀ g ∈ G, α.hom.app (op g) = β.hom.app (op g)) :
    α = β := by
  let obj : Shrink.{u} G → C := fun g => ((equivShrink.{u} G).symm g).1
  let ι : InducedCategory C obj ⥤ C := inducedFunctor obj
  have : ι.IsCoverDense K.toGrothendieck := ⟨fun X => by
    obtain ⟨R, hRX, hRG⟩ := hgen X
    rw [Pretopology.mem_toGrothendieck]
    refine ⟨R, hRX, fun Y f hf => ?_⟩
    let g : Shrink.{u} G := equivShrink.{u} G ⟨Y, hRG f hf⟩
    have hobj : ι.obj g = Y :=
      congrArg Subtype.val ((equivShrink.{u} G).symm_apply_apply ⟨Y, hRG f hf⟩)
    exact ⟨g, eqToHom hobj.symm, eqToHom hobj ≫ f, by simp⟩⟩
  exact natTrans_ext_of_isCoverDense ι fun g =>
    h (ι.obj g) ((equivShrink.{u} G).symm g).2

/-- If `(C, J)` admits a small category of topological generators `ι : G ⥤ C`, then `J`-sheaves
of `Type u` are equivalent to sheaves on the small site `(G, ι.inducedTopology J)`. -/
noncomputable def sheafEquivOfTopologicalGenerators {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} {G : Type u} [SmallCategory G] (ι : G ⥤ C)
    [ι.Full] [ι.Faithful] [ι.IsCoverDense J] :
    Sheaf J (Type u) ≌ Sheaf (ι.inducedTopology J) (Type u) :=
  have : ∀ X : Cᵒᵖ, HasLimitsOfShape (StructuredArrow X ι.op) (Type u) := fun _ =>
    Limits.hasLimitsOfShape_of_essentiallySmall.{u} _ _
  (ι.sheafInducedTopologyEquivOfIsCoverDense J (Type u)).symm

/-- Associated sheaf functor `(Cᵒᵖ ⥤ Type u) ⥤ Sheaf J (Type u)` for a site `(C, J)` admitting a
small category of topological generators `ι : G ⥤ C`. -/
noncomputable def associatedSheafOfCoverDense {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} {G : Type u} [SmallCategory G] (ι : G ⥤ C)
    [ι.Full] [ι.Faithful] [ι.IsCoverDense J] :
    (Cᵒᵖ ⥤ Type u) ⥤ Sheaf J (Type u) :=
  have : ∀ X : Cᵒᵖ, HasLimitsOfShape (StructuredArrow X ι.op) (Type u) := fun _ =>
    Limits.hasLimitsOfShape_of_essentiallySmall.{u} _ _
  Functor.IsDenseSubsite.sheafifyOfIsEquivalence (ι.inducedTopology J) J ι (Type u)

/-- When `(C, J)` admits a small category of topological generators `ι : G ⥤ C`,
`associatedSheafOfCoverDense ι` is left adjoint to `sheafToPresheaf J (Type u)`. -/
noncomputable def associatedSheafAdjunctionOfCoverDense {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} {G : Type u} [SmallCategory G] (ι : G ⥤ C)
    [ι.Full] [ι.Faithful] [ι.IsCoverDense J] :
    associatedSheafOfCoverDense ι ⊣ sheafToPresheaf J (Type u) :=
  have : ∀ X : Cᵒᵖ, HasLimitsOfShape (StructuredArrow X ι.op) (Type u) := fun _ =>
    Limits.hasLimitsOfShape_of_essentiallySmall.{u} _ _
  Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence (ι.inducedTopology J) J ι (Type u)

/-- When `(C, J)` admits a small category of topological generators `ι : G ⥤ C`,
`associatedSheafOfCoverDense (J := J) ι` preserves finite limits (Theorem `\label{sheaf_ass}`). -/
theorem preservesFiniteLimits_associatedSheafOfCoverDense {C : Type u'} [Category.{u} C]
    (J : GrothendieckTopology C) {G : Type u} [SmallCategory G] (ι : G ⥤ C)
    [ι.Full] [ι.Faithful] [ι.IsCoverDense J] :
    PreservesFiniteLimits (associatedSheafOfCoverDense (J := J) ι) := by
  have : ∀ X : Cᵒᵖ, HasLimitsOfShape (StructuredArrow X ι.op) (Type u) := fun _ =>
    Limits.hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let e : Sheaf J (Type u) ≌ Sheaf (ι.inducedTopology J) (Type u) :=
    sheafEquivOfTopologicalGenerators ι
  have hcomp : PreservesFiniteLimits
      ((Functor.whiskeringLeft Gᵒᵖ Cᵒᵖ (Type u)).obj ι.op ⋙
        presheafToSheaf (ι.inducedTopology J) (Type u)) := by
    have hwh : PreservesFiniteLimits
        ((Functor.whiskeringLeft Gᵒᵖ Cᵒᵖ (Type u)).obj ι.op) := by
      refine ⟨fun L _ _ => Limits.preservesLimitsOfShape_of_evaluation _ L fun g => ?_⟩
      rw [CategoryTheory.whiskeringLeft_comp_evaluation]
      infer_instance
    exact Limits.comp_preservesFiniteLimits _ (presheafToSheaf (ι.inducedTopology J) (Type u))
  have hiso : associatedSheafOfCoverDense (J := J) ι ⋙ e.functor ≅
      (Functor.whiskeringLeft Gᵒᵖ Cᵒᵖ (Type u)).obj ι.op ⋙
        presheafToSheaf (ι.inducedTopology J) (Type u) :=
    Functor.IsDenseSubsite.sheafifyOfIsEquivalenceCompIso (ι.inducedTopology J) J ι (Type u)
  have hiso2 : associatedSheafOfCoverDense (J := J) ι ≅
      ((Functor.whiskeringLeft Gᵒᵖ Cᵒᵖ (Type u)).obj ι.op ⋙
        presheafToSheaf (ι.inducedTopology J) (Type u)) ⋙ e.inverse :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (associatedSheafOfCoverDense (J := J) ι) e.unitIso ≪≫
      (Functor.associator _ e.functor e.inverse).symm ≪≫
      Functor.isoWhiskerRight hiso e.inverse
  have hfin : PreservesFiniteLimits
      (((Functor.whiskeringLeft Gᵒᵖ Cᵒᵖ (Type u)).obj ι.op ⋙
        presheafToSheaf (ι.inducedTopology J) (Type u)) ⋙ e.inverse) :=
    Limits.comp_preservesFiniteLimits _ e.inverse
  exact Limits.preservesFiniteLimits_of_natIso hiso2.symm

/-- For a site `(C, J)` with topological generators `ι : G ⥤ C`, the counit of
`associatedSheafAdjunctionOfCoverDense ι` is an isomorphism `i ⋙ a ≅ 𝟭 (Sheaf J (Type u))`
(`id ≈ a ∘ i` in Theorem `\label{sheaf_ass}`). -/
noncomputable def associatedSheafOfCoverDense_comp_inclusion_iso {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} {G : Type u} [SmallCategory G] (ι : G ⥤ C)
    [ι.Full] [ι.Faithful] [ι.IsCoverDense J] :
    sheafToPresheaf J (Type u) ⋙ associatedSheafOfCoverDense (J := J) ι ≅
      𝟭 (Sheaf J (Type u)) :=
  have : IsIso (associatedSheafAdjunctionOfCoverDense (J := J) ι).counit :=
    Adjunction.counit_isIso_of_R_fully_faithful (associatedSheafAdjunctionOfCoverDense (J := J) ι)
  asIso (associatedSheafAdjunctionOfCoverDense (J := J) ι).counit

/-- For a site `(C, J)` with topological generators `ι : G ⥤ C`, the unit of
`associatedSheafAdjunctionOfCoverDense ι` gives `𝟭 (Cᵒᵖ ⥤ Type u) ⟶ a ⋙ i`
(`id ⇒ i ∘ a` in Theorem `\label{sheaf_ass}`). -/
noncomputable def toAssociatedSheafOfCoverDense {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} {G : Type u} [SmallCategory G] (ι : G ⥤ C)
    [ι.Full] [ι.Faithful] [ι.IsCoverDense J] :
    𝟭 (Cᵒᵖ ⥤ Type u) ⟶ associatedSheafOfCoverDense (J := J) ι ⋙ sheafToPresheaf J (Type u) :=
  (associatedSheafAdjunctionOfCoverDense (J := J) ι).unit

end TopologicalGenerators

/-! ## 2. Associated sheaf functor and canonical functor -/

section CanonicalFunctor

variable {C : Type u} [SmallCategory C]

/-- The sheafification adjunction `a ⊣ i` between presheaves and sheaves on a small site. -/
noncomputable def associatedSheafAdjunction (J : GrothendieckTopology C) :
    presheafToSheaf J (Type u) ⊣ sheafToPresheaf J (Type u) :=
  sheafificationAdjunction J (Type u)

/-- The associated sheaf functor preserves finite limits. -/
theorem preservesFiniteLimits_associatedSheaf (J : GrothendieckTopology C) :
    PreservesFiniteLimits (presheafToSheaf J (Type u)) :=
  inferInstance

/-- The counit isomorphism `sheafToPresheaf J (Type u) ⋙ presheafToSheaf J (Type u) ≅ 𝟭 _`. -/
noncomputable def sheafification_comp_inclusion_iso (J : GrothendieckTopology C) :
    sheafToPresheaf J (Type u) ⋙ presheafToSheaf J (Type u) ≅ 𝟭 (Sheaf J (Type u)) :=
  asIso (sheafificationAdjunction J (Type u)).counit

lemma sheafification_comp_inclusion_iso_def (J : GrothendieckTopology C) :
    sheafification_comp_inclusion_iso J = asIso (sheafificationAdjunction J (Type u)).counit :=
  rfl

@[simp]
lemma sheafification_comp_inclusion_iso_hom_app (J : GrothendieckTopology C)
    (F : Sheaf J (Type u)) :
    (sheafification_comp_inclusion_iso J).hom.app F =
      (sheafificationAdjunction J (Type u)).counit.app F :=
  rfl

@[simp]
lemma sheafification_comp_inclusion_iso_inv_app (J : GrothendieckTopology C)
    (F : Sheaf J (Type u)) :
    (sheafification_comp_inclusion_iso J).inv.app F =
      inv ((sheafificationAdjunction J (Type u)).counit.app F) := by
  simp [sheafification_comp_inclusion_iso]

/-- The canonical natural transformation `id ⟶ presheafToSheaf J ⋙ sheafToPresheaf J`
(unit of the sheafification adjunction). -/
noncomputable def toAssociatedSheaf (J : GrothendieckTopology C) :
    𝟭 (Cᵒᵖ ⥤ Type u) ⟶ presheafToSheaf J (Type u) ⋙ sheafToPresheaf J (Type u) :=
  toSheafification J (Type u)

/-- The canonical functor `ε : C ⥤ Sheaf J (Type u)` defined as `yoneda ⋙ presheafToSheaf J`. -/
noncomputable abbrev canonicalFunctor (J : GrothendieckTopology C) : C ⥤ Sheaf J (Type u) :=
  CategoryTheory.yoneda ⋙ presheafToSheaf J (Type u)

/-- The canonical functor preserves finite limits. -/
theorem preservesFiniteLimits_canonicalFunctor (J : GrothendieckTopology C) :
    PreservesFiniteLimits (canonicalFunctor J) :=
  Limits.comp_preservesFiniteLimits CategoryTheory.yoneda (presheafToSheaf J (Type u))

private noncomputable def canonicalHomEquiv {J : GrothendieckTopology C} {X : C}
    {F : Sheaf J (Type u)} :
    ((canonicalFunctor J).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((sheafificationAdjunction J (Type u)).homEquiv (CategoryTheory.yoneda.obj X) F).trans
    CategoryTheory.yonedaEquiv

private lemma canonicalHomEquiv_map {J : GrothendieckTopology C} {X Y : C}
    {F : Sheaf J (Type u)} (f : X ⟶ Y) (α : (canonicalFunctor J).obj Y ⟶ F) :
    canonicalHomEquiv ((canonicalFunctor J).map f ≫ α) =
      F.obj.map f.op (canonicalHomEquiv α) := by
  dsimp [canonicalHomEquiv]
  rw [Adjunction.homEquiv_naturality_left]
  exact (CategoryTheory.yonedaEquiv_naturality _ f).symm

/-- The canonical functor sends every `J`-covering sieve to an effective epimorphic sieve in
`Sheaf J (Type u)`. -/
theorem canonicalFunctor_sends_covering_to_effectiveEpimorphic (J : GrothendieckTopology C)
    {X : C} (S : Sieve X) (hS : S ∈ J X) :
    (S.functorPushforward (canonicalFunctor J)).EffectiveEpimorphic := by
  rw [Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro F
  rw [← S.generate_sieve, ← Sieve.generate_map_eq_functorPushforward,
    ← Presieve.isSheafFor_iff_generate]
  intro x hx
  let y : Presieve.FamilyOfElements F.obj S.arrows := fun Y f hf =>
    canonicalHomEquiv (x ((canonicalFunctor J).map f) ⟨hf⟩)
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    have hmap : (canonicalFunctor J).map g₁ ≫ (canonicalFunctor J).map f₁ =
        (canonicalFunctor J).map g₂ ≫ (canonicalFunctor J).map f₂ := by
      simp only [← Functor.map_comp, hcomm]
    have hxeq := hx ((canonicalFunctor J).map g₁) ((canonicalFunctor J).map g₂)
      ⟨hf₁⟩ ⟨hf₂⟩ hmap
    dsimp [y]
    rw [← canonicalHomEquiv_map, ← canonicalHomEquiv_map]
    exact congrArg canonicalHomEquiv hxeq
  have hF : Presieve.IsSheafFor F.obj S.arrows :=
    ((isSheaf_iff_isSheaf_of_type J F.obj).1 F.property) S hS
  obtain ⟨t, ht₁, ht₂⟩ := hF y hy
  refine ⟨canonicalHomEquiv.symm t, ?_, ?_⟩
  · rintro _ _ (@⟨Y, f, hf⟩)
    apply canonicalHomEquiv.injective
    dsimp
    change canonicalHomEquiv ((canonicalFunctor J).map f ≫ canonicalHomEquiv.symm t) =
      canonicalHomEquiv (x ((canonicalFunctor J).map f) ⟨hf⟩)
    rw [canonicalHomEquiv_map, Equiv.apply_symm_apply]
    exact ht₁ f hf
  · intro β hβ
    apply canonicalHomEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine ht₂ (canonicalHomEquiv β) fun Y f hf => ?_
    rw [← canonicalHomEquiv_map]
    exact congrArg canonicalHomEquiv (hβ ((canonicalFunctor J).map f) ⟨hf⟩)

/-- The canonical functor sends every `J`-covering sieve (viewed as a presieve of arrows) to an
effective epimorphic presieve in `Sheaf J (Type u)`. -/
theorem canonicalFunctor_sends_covering_arrows_to_effectiveEpimorphic
    (J : GrothendieckTopology C) {X : C} (S : Sieve X) (hS : S ∈ J X) :
    (Presieve.ofArrows (fun a : S.arrows.uncurry => (canonicalFunctor J).obj a.1.1)
      (fun a => (canonicalFunctor J).map a.1.2)).EffectiveEpimorphic := by
  have heq : Presieve.ofArrows (fun a : S.arrows.uncurry => (canonicalFunctor J).obj a.1.1)
      (fun a => (canonicalFunctor J).map a.1.2) = S.arrows.map (canonicalFunctor J) := by
    funext Z g
    apply propext
    constructor
    · rintro ⟨a⟩
      exact Presieve.map.of a.2
    · rintro (@⟨Y, f, hf⟩)
      exact Presieve.ofArrows.mk (i := (⟨⟨Y, f⟩, hf⟩ : S.arrows.uncurry))
  rw [Presieve.EffectiveEpimorphic, heq, Sieve.generate_map_eq_functorPushforward,
    S.generate_sieve]
  exact canonicalFunctor_sends_covering_to_effectiveEpimorphic J S hS

/-- The canonical functor sends every `K`-covering presieve to an effective epimorphic presieve in
`Sheaf K.toGrothendieck (Type u)`. -/
theorem canonicalFunctor_sends_pretopology_to_effectiveEpimorphic [HasPullbacks C]
    (K : Pretopology C) {X : C} (R : Presieve X) (hR : R ∈ K X) :
    (R.map (canonicalFunctor K.toGrothendieck)).EffectiveEpimorphic := by
  rw [Presieve.EffectiveEpimorphic, Sieve.generate_map_eq_functorPushforward]
  exact canonicalFunctor_sends_covering_to_effectiveEpimorphic K.toGrothendieck
    (Sieve.generate R) ((Pretopology.mem_toGrothendieck K X (Sieve.generate R)).mpr
      ⟨R, hR, Sieve.le_generate R⟩)

/-- When `(C, J)` is subcanonical, the canonical functor `canonicalFunctor J` is naturally
isomorphic to `J.yoneda`. -/
noncomputable def canonicalFunctorIsoYoneda (J : GrothendieckTopology C) [J.Subcanonical] :
    canonicalFunctor J ≅ J.yoneda :=
  Functor.isoWhiskerLeft J.yoneda (sheafification_comp_inclusion_iso J)

/-- When `(C, J)` is subcanonical, `canonicalFunctor J ⋙ sheafToPresheaf J (Type u)` is
naturally isomorphic to `CategoryTheory.yoneda`. -/
noncomputable def canonicalFunctorCompSheafToPresheafIso (J : GrothendieckTopology C)
    [J.Subcanonical] :
    canonicalFunctor J ⋙ sheafToPresheaf J (Type u) ≅ CategoryTheory.yoneda :=
  Functor.isoWhiskerRight (canonicalFunctorIsoYoneda J) (sheafToPresheaf J (Type u)) ≪≫
    J.yonedaCompSheafToPresheaf

/-- When `(C, J)` is subcanonical, the canonical functor `canonicalFunctor J` is fully faithful. -/
noncomputable def canonicalFunctor_fullyFaithful_of_subcanonical (J : GrothendieckTopology C)
    [J.Subcanonical] :
    (canonicalFunctor J).FullyFaithful :=
  J.yonedaFullyFaithful.ofIso (canonicalFunctorIsoYoneda J).symm

end CanonicalFunctor

/-! ## 3. Grothendieck topoi and canonical sheafification -/

section GrothendieckTopos

/-- A category `Z` (with `Type u`-small hom-sets) is a Grothendieck topos if it is equivalent to
the category of sheaves of `Type u` on some small site `(D, K)`. -/
abbrev IsGrothendieckTopos (Z : Type u') [Category.{u} Z] : Prop :=
  CategoryTheory.IsGrothendieckTopos.{u} Z

lemma isGrothendieckTopos_iff (Z : Type u') [Category.{u} Z] :
    CategoryTheory.IsGrothendieckTopos.{u} Z ↔
      ∃ (D : Type u) (_ : SmallCategory D) (K : GrothendieckTopology D),
        Nonempty (Z ≌ Sheaf K (Type u)) :=
  Iff.rfl

/-- Every Grothendieck topos has all `Type u`-small limits. -/
theorem isGrothendieckTopos_hasLimits {Z : Type u'} [Category.{u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z) :
    HasLimitsOfSize.{u, u} Z := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := hZ
  have : HasLimitsOfSize.{u, u} (Sheaf K (Type u)) := inferInstance
  exact Adjunction.has_limits_of_equivalence e.functor

/-- Every Grothendieck topos has all `Type u`-small colimits. -/
theorem isGrothendieckTopos_hasColimits {Z : Type u'} [Category.{u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z) :
    HasColimitsOfSize.{u, u} Z := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := hZ
  have : HasWeakSheafify K (Type u) := inferInstance
  have : HasColimitsOfSize.{u, u} (Type u) := inferInstance
  have : HasColimitsOfSize.{u, u} (Sheaf K (Type u)) := ⟨fun _ _ => inferInstance⟩
  exact Adjunction.has_colimits_of_equivalence e.functor

/-- Every Grothendieck topos has finite limits. -/
theorem isGrothendieckTopos_hasFiniteLimits {Z : Type u'} [Category.{u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z) :
    HasFiniteLimits Z := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := hZ
  have : HasFiniteLimits (Sheaf K (Type u)) := inferInstance
  exact ⟨fun J _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩

/-- The sheaf category on any small site is a Grothendieck topos. -/
theorem isGrothendieckTopos_of_sheaf {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) :
    CategoryTheory.IsGrothendieckTopos.{u} (Sheaf J (Type u)) :=
  CategoryTheory.isGrothendieckTopos_sheaf J

/-- Any site `(C, J)` admitting a small category of topological generators has a sheaf category
equivalent to sheaves on a small site, hence locally `Type u`-small (Corollary `ls_Sh`). -/
theorem exists_smallSite_equiv_of_topologicalGenerators {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} (hG : HasTopologicalGenerators C J) :
    ∃ (G : Type u) (_ : SmallCategory G) (K : GrothendieckTopology G),
      Nonempty (Sheaf J (Type u) ≌ Sheaf K (Type u)) := by
  obtain ⟨G, _, ι, hfull, hfaith, hcov⟩ := hG
  exact ⟨G, inferInstance, ι.inducedTopology J, ⟨sheafEquivOfTopologicalGenerators ι⟩⟩

/-- `Type u` is a Grothendieck topos. -/
theorem isGrothendieckTopos_type : CategoryTheory.IsGrothendieckTopos.{u} (Type u) :=
  CategoryTheory.Types.isGrothendieckTopos

/-- For any small category `C`, the presheaf category `Cᵒᵖ ⥤ Type u` is a Grothendieck topos. -/
theorem isGrothendieckTopos_presheaf {C : Type u} [SmallCategory C] :
    CategoryTheory.IsGrothendieckTopos.{u} (Cᵒᵖ ⥤ Type u) :=
  ⟨C, inferInstance, ⊥, ⟨(sheafBotEquivalence (Type u)).symm⟩⟩

section ToposSheafify

variable {Z : Type u'} [Category.{u} Z] {D : Type u} [SmallCategory D]
  {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u))

/-- The canonical generator functor `D ⥤ Z` induced by a site presentation
`e : Z ≌ Sheaf K (Type u)`. -/
noncomputable abbrev toposGeneratorFunctor : D ⥤ Z :=
  canonicalFunctor K ⋙ e.inverse

/-- Given a site presentation `e : Z ≌ Sheaf K (Type u)` of a Grothendieck topos `Z`,
`toposSheafify e : (Zᵒᵖ ⥤ Type u) ⥤ Z` is the left-exact left adjoint to
`yoneda : Z ⥤ Zᵒᵖ ⥤ Type u`. -/
noncomputable def toposSheafify : (Zᵒᵖ ⥤ Type u) ⥤ Z :=
  (Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj (toposGeneratorFunctor e).op ⋙
    presheafToSheaf K (Type u) ⋙ e.inverse

private noncomputable def whiskeringLeftYonedaIso :
    CategoryTheory.yoneda ⋙
        (Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj (toposGeneratorFunctor e).op ≅
      e.functor ⋙ sheafToPresheaf K (Type u) :=
  NatIso.ofComponents
    (fun z => NatIso.ofComponents
      (fun d => Equiv.toIso
        (((e.symm.toAdjunction.homEquiv ((canonicalFunctor K).obj d.unop) z).trans
          ((sheafificationAdjunction K (Type u)).homEquiv
            (CategoryTheory.yoneda.obj d.unop) (e.functor.obj z))).trans
          CategoryTheory.yonedaEquiv))
      (fun {d₁ d₂} f => by
        ext u
        change CategoryTheory.yonedaEquiv
          ((sheafificationAdjunction K (Type u)).homEquiv (CategoryTheory.yoneda.obj d₂.unop)
            (e.functor.obj z)
            (e.symm.toAdjunction.homEquiv ((canonicalFunctor K).obj d₂.unop) z
              (e.inverse.map ((canonicalFunctor K).map f.unop) ≫ u))) =
          (e.functor.obj z).obj.map f
            (CategoryTheory.yonedaEquiv
              ((sheafificationAdjunction K (Type u)).homEquiv (CategoryTheory.yoneda.obj d₁.unop)
                (e.functor.obj z)
                (e.symm.toAdjunction.homEquiv ((canonicalFunctor K).obj d₁.unop) z u)))
        change CategoryTheory.yonedaEquiv
          ((sheafificationAdjunction K (Type u)).homEquiv _ _
            (e.symm.toAdjunction.homEquiv _ _
              (e.symm.functor.map ((canonicalFunctor K).map f.unop) ≫ u))) = _
        rw [e.symm.toAdjunction.homEquiv_naturality_left]
        change CategoryTheory.yonedaEquiv
          ((sheafificationAdjunction K (Type u)).homEquiv _ _
            ((presheafToSheaf K (Type u)).map (CategoryTheory.yoneda.map f.unop) ≫
              e.symm.toAdjunction.homEquiv ((canonicalFunctor K).obj d₁.unop) z u)) = _
        rw [(sheafificationAdjunction K (Type u)).homEquiv_naturality_left]
        exact (CategoryTheory.yonedaEquiv_naturality _ f.unop).symm))
    (fun {z₁ z₂} g => by
      ext d u
      change CategoryTheory.yonedaEquiv
        ((sheafificationAdjunction K (Type u)).homEquiv (CategoryTheory.yoneda.obj d.unop)
          (e.functor.obj z₂)
          (e.symm.toAdjunction.homEquiv ((canonicalFunctor K).obj d.unop) z₂ (u ≫ g))) =
        (e.functor.map g).hom.app d
          (CategoryTheory.yonedaEquiv
            ((sheafificationAdjunction K (Type u)).homEquiv (CategoryTheory.yoneda.obj d.unop)
              (e.functor.obj z₁)
              (e.symm.toAdjunction.homEquiv ((canonicalFunctor K).obj d.unop) z₁ u)))
      change CategoryTheory.yonedaEquiv
        ((sheafificationAdjunction K (Type u)).homEquiv _ _
          (e.symm.toAdjunction.homEquiv _ _ (u ≫ g))) = _
      rw [e.symm.toAdjunction.homEquiv_naturality_right,
        (sheafificationAdjunction K (Type u)).homEquiv_naturality_right]
      rfl)

/-- `CategoryTheory.yoneda ⋙ toposSheafify e ≅ 𝟭 Z`. -/
@[no_expose]
noncomputable def yonedaCompToposSheafifyIso :
    CategoryTheory.yoneda ⋙ toposSheafify e ≅ 𝟭 Z :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (whiskeringLeftYonedaIso e)
      (presheafToSheaf K (Type u) ⋙ e.inverse) ≪≫
    Functor.associator e.functor (sheafToPresheaf K (Type u)) _ ≪≫
    Functor.isoWhiskerLeft e.functor ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (sheafification_comp_inclusion_iso K) e.inverse ≪≫
      Functor.leftUnitor e.inverse) ≪≫
    e.unitIso.symm

private noncomputable def isColimitToposSheafifyYonedaCocone (P : Zᵒᵖ ⥤ Type u) :
    IsColimit ((toposSheafify e).mapCocone (Functor.Elements.yonedaCocone P)) := by
  have hwhisker : IsColimit (((Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj
      (toposGeneratorFunctor e).op).mapCocone (Functor.Elements.yonedaCocone P)) :=
    evaluationJointlyReflectsColimits _ fun d =>
      Functor.Elements.isColimitYonedaCoconeObj P ((toposGeneratorFunctor e).op.obj d)
  have hsheaf : IsColimit ((presheafToSheaf K (Type u)).mapCocone
      (((Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj
        (toposGeneratorFunctor e).op).mapCocone (Functor.Elements.yonedaCocone P))) :=
    isColimitOfPreserves (presheafToSheaf K (Type u)) hwhisker
  exact ((Adjunction.leftAdjoint_preservesColimits
    e.symm.toAdjunction).preservesColimitsOfShape.preservesColimit.preserves hsheaf).some

/-- The sheafification adjunction `toposSheafify e ⊣ CategoryTheory.yoneda` for any Grothendieck
topos `Z`. -/
noncomputable def toposSheafifyAdj : toposSheafify e ⊣ CategoryTheory.yoneda :=
  let α := yonedaCompToposSheafifyIso e
  let unitNat : 𝟭 (Zᵒᵖ ⥤ Type u) ⟶ toposSheafify e ⋙ CategoryTheory.yoneda :=
    { app := fun P =>
        { app := fun z => TypeCat.ofHom fun (x : P.obj z) =>
            α.inv.app z.unop ≫
              (toposSheafify e).map
                ((CategoryTheory.yonedaEquiv (X := z.unop)).symm x)
          naturality := fun z₁ z₂ g => by
            ext x
            dsimp
            rw [CategoryTheory.yonedaEquiv_symm_map, Functor.map_comp, ← Category.assoc]
            have hnat : α.inv.app z₂.unop ≫
                (CategoryTheory.yoneda ⋙ toposSheafify e).map g.unop =
                g.unop ≫ α.inv.app z₁.unop := by
              simpa using (α.inv.naturality g.unop).symm
            change (α.inv.app z₂.unop ≫
                (CategoryTheory.yoneda ⋙ toposSheafify e).map g.unop) ≫ _ = _
            rw [hnat, Category.assoc] }
      naturality := fun {P Q} f => by
        ext z x
        dsimp
        rw [← CategoryTheory.yonedaEquiv_symm_naturality_right z.unop f x, Functor.map_comp,
          Category.assoc] }
  Adjunction.mkOfUnitCounit
    { unit := unitNat
      counit := α.hom
      left_triangle := by
        ext P
        refine (isColimitToposSheafifyYonedaCocone e P).hom_ext fun j => ?_
        dsimp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, whiskerLeft_app,
          Functor.id_obj, NatTrans.id_app, Functor.mapCocone_ι_app]
        have hcomp : (Functor.Elements.yonedaCocone P).ι.app j ≫ unitNat.app P =
            CategoryTheory.yoneda.map
              (α.inv.app j.unop.obj.unop ≫
                (toposSheafify e).map ((Functor.Elements.yonedaCocone P).ι.app j)) := by
          apply CategoryTheory.yonedaEquiv.injective
          rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_yoneda_map]
          dsimp [unitNat]
          rw [Equiv.symm_apply_apply]
        have h1 : (toposSheafify e).map ((Functor.Elements.yonedaCocone P).ι.app j) ≫
            (toposSheafify e).map (unitNat.app P) ≫
            𝟙 (((toposSheafify e ⋙ CategoryTheory.yoneda) ⋙ toposSheafify e).obj P) ≫
            α.hom.app ((toposSheafify e).obj P) =
            (toposSheafify e).map ((Functor.Elements.yonedaCocone P).ι.app j ≫ unitNat.app P) ≫
            α.hom.app ((toposSheafify e).obj P) := by
          rw [← Category.assoc, ← Functor.map_comp]
          congr 1
          exact Category.id_comp _
        rw [h1, hcomp, CategoryTheory.yoneda.map_comp, Functor.map_comp, Category.assoc]
        have hnat1 : (toposSheafify e).map (CategoryTheory.yoneda.map
            ((toposSheafify e).map ((Functor.Elements.yonedaCocone P).ι.app j))) ≫
            α.hom.app ((toposSheafify e).obj P) =
            α.hom.app ((toposSheafify e).obj (CategoryTheory.yoneda.obj j.unop.obj.unop)) ≫
            (toposSheafify e).map ((Functor.Elements.yonedaCocone P).ι.app j) := by
          change (CategoryTheory.yoneda ⋙ toposSheafify e).map _ ≫ α.hom.app _ = _
          rw [α.hom.naturality]
          rfl
        have hnat2 : (toposSheafify e).map (CategoryTheory.yoneda.map (α.inv.app j.unop.obj.unop)) ≫
            α.hom.app ((toposSheafify e).obj (CategoryTheory.yoneda.obj j.unop.obj.unop)) =
            α.hom.app j.unop.obj.unop ≫ α.inv.app j.unop.obj.unop := by
          change (CategoryTheory.yoneda ⋙ toposSheafify e).map _ ≫ α.hom.app _ = _
          rw [α.hom.naturality]
          rfl
        rw [hnat1, ← Category.assoc, hnat2, α.hom_inv_id_app]
        simp
      right_triangle := by
        ext X z g
        dsimp [unitNat]
        have hyon : (CategoryTheory.yonedaEquiv (X := z.unop)).symm g =
            CategoryTheory.yoneda.map g := by
          apply CategoryTheory.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, CategoryTheory.yonedaEquiv_yoneda_map]
        change (α.inv.app z.unop ≫
            (toposSheafify e).map ((CategoryTheory.yonedaEquiv (X := z.unop)).symm g)) ≫
            α.hom.app X = g
        rw [hyon]
        change (α.inv.app z.unop ≫
            (CategoryTheory.yoneda ⋙ toposSheafify e).map g) ≫ α.hom.app X = g
        rw [Category.assoc, α.hom.naturality]
        dsimp
        rw [← Category.assoc, α.inv_hom_id_app]
        simp }

/-- `toposSheafify e` preserves finite limits. -/
theorem preservesFiniteLimits_toposSheafify :
    PreservesFiniteLimits (toposSheafify e) := by
  have hwh : PreservesFiniteLimits
      ((Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj (toposGeneratorFunctor e).op) := by
    refine ⟨fun J _ _ => Limits.preservesLimitsOfShape_of_evaluation _ J fun d => ?_⟩
    rw [CategoryTheory.whiskeringLeft_comp_evaluation]
    infer_instance
  have : PreservesFiniteLimits
      (presheafToSheaf K (Type u) ⋙ e.inverse) :=
    Limits.comp_preservesFiniteLimits (presheafToSheaf K (Type u)) e.inverse
  exact Limits.comp_preservesFiniteLimits
    ((Functor.whiskeringLeft Dᵒᵖ Zᵒᵖ (Type u)).obj (toposGeneratorFunctor e).op)
    (presheafToSheaf K (Type u) ⋙ e.inverse)

end ToposSheafify

end GrothendieckTopos

/-! ## 4. Morphisms of topoi -/

section ToposMorphism

/-- A geometric morphism of topoi `u : X ⟶ Y` consists of an inverse image functor `u^* : Y ⥤ X`,
a direct image functor `u_* : X ⥤ Y`, an adjunction `u^* ⊣ u_*`, and exactness
(`PreservesFiniteLimits`) of `u^*`. -/
structure ToposMorphism (X : Type u₁) [Category.{v₁} X] (Y : Type u₂) [Category.{v₂} Y] where
  /-- The inverse image functor `u^* : Y ⥤ X`. -/
  invImage : Y ⥤ X
  /-- The direct image functor `u_* : X ⥤ Y`. -/
  dirImage : X ⥤ Y
  /-- The adjunction `u^* ⊣ u_*`. -/
  adj : invImage ⊣ dirImage
  /-- Exactness (preservation of finite limits) of the inverse image functor `u^*`. -/
  exact : PreservesFiniteLimits invImage

namespace ToposMorphism

/-- The category `TOP[X, Y]` of morphisms from `X` to `Y`, where a morphism `u ⟶ v` is a
natural transformation `u_* ⟶ v_*` between direct image functors. -/
instance instCategory (X : Type u₁) [Category.{v₁} X] (Y : Type u₂) [Category.{v₂} Y] :
    Category (ToposMorphism X Y) where
  Hom u v := u.dirImage ⟶ v.dirImage
  id u := 𝟙 u.dirImage
  comp α β := α ≫ β

@[ext]
lemma hom_ext {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v : ToposMorphism X Y} {α β : u ⟶ v} (h : ∀ x : X, α.app x = β.app x) :
    α = β :=
  NatTrans.ext (funext h)

/-- Via conjugation of adjunctions, morphisms `u ⟶ v` in `ToposMorphism X Y` correspond
contravariantly to natural transformations `v.invImage ⟶ u.invImage` (witnessing
`TOP[X, Y] = ELA[Y, X]ᵒᵖ`). -/
def homEquivInvImage {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u v : ToposMorphism X Y) :
    (u ⟶ v) ≃ (v.invImage ⟶ u.invImage) :=
  (conjugateEquiv u.adj v.adj).symm

/-- Definitional characterization of `ToposMorphism.homEquivInvImage`. -/
lemma homEquivInvImage_def {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u v : ToposMorphism X Y) :
    homEquivInvImage u v = (conjugateEquiv u.adj v.adj).symm :=
  rfl

@[simp]
lemma homEquivInvImage_id {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u : ToposMorphism X Y) :
    homEquivInvImage u u (𝟙 u) = 𝟙 u.invImage :=
  conjugateEquiv_symm_id u.adj

lemma homEquivInvImage_comp {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v w : ToposMorphism X Y} (α : u ⟶ v) (β : v ⟶ w) :
    homEquivInvImage u w (α ≫ β) = homEquivInvImage v w β ≫ homEquivInvImage u v α :=
  (conjugateEquiv_symm_comp u.adj v.adj w.adj α β).symm

/-- The identity morphism of topoi on `X`. -/
def id (X : Type u₁) [Category.{v₁} X] : ToposMorphism X X where
  invImage := 𝟭 X
  dirImage := 𝟭 X
  adj := Adjunction.id
  exact := inferInstance

/-- Composition of morphisms of topoi `u : X ⟶ Y` and `v : Y ⟶ Z`. -/
noncomputable def comp {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {Z : Type u₃} [Category.{v₃} Z] (u : ToposMorphism X Y) (v : ToposMorphism Y Z) :
    ToposMorphism X Z where
  invImage := v.invImage ⋙ u.invImage
  dirImage := u.dirImage ⋙ v.dirImage
  adj := v.adj.comp u.adj
  exact :=
    have := u.exact
    have := v.exact
    Limits.comp_preservesFiniteLimits v.invImage u.invImage

end ToposMorphism

end ToposMorphism

end Papers.arxiv_2312_04716
