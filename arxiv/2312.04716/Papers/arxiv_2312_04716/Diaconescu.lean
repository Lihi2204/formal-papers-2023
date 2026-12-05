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

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Papers.arxiv_2312_04716.CanonicalTopologyEquiv
public import Papers.arxiv_2312_04716.CocontinuousExtension
public import Papers.arxiv_2312_04716.LeftAdjointExtension
public import Papers.arxiv_2312_04716.SiteContinuity
public import Papers.arxiv_2312_04716.ToposPrelims

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Yoneda VI: Classifying Site Morphisms and Canonical Topos Equivalence

Formalization of the main equivalences in Section 9 of Eduardo J. Dubuc,
*From Yoneda to Topoi morphisms*, `arXiv:2312.04716v1`, building on site continuity and
Proposition 9.2 (`Papers.arxiv_2312_04716.SiteContinuity`):

1. **Full subcategory embedding `TOP[Z, Sh(C)] ↪ TOP[Z, Ens^{Cᵒᵖ}]` and Corollary 9.3**:
   the restricted cocontinuous extension `sheafCocontExt J p`, the lifted
   direct image `sheafDirImage J p hsh`, the adjunction `sheafCocontExtAdj J p hsh`, the
   comparison isomorphisms `cocontExtIsoSheafifyCompSheafCocontExt` and
   `sheafCocontExtCompCanonicalIso`, the fully faithful embedding
   `sheafToposMorphismToPresheaf`, and the restricted equivalence `ellSheaf` /
   `ellSheaf_isEquivalence` / `yonedaVI_preVI`.
2. **Lemma 9.4 (Yoneda VI, SGA4 IV Proposition 4.9.4)**: the precomposition
   functor `canonicalPrecomp J` (`ε^*`), the explicit unit isomorphism `yonedaVI_unitIso`, and the
   equivalence of categories
   `yonedaVI : (ContFlatFunctor J Z)ᵒᵖ ≌ ToposMorphism Z (Sheaf J (Type u))`.
3. **Proposition 9.5 (SGA4 IV Remarque 1.3)**: for any Grothendieck topos `Z`,
   the canonical functor `(Sheaf.canonicalTopology Z).yoneda` (and equivalently
   `(canonicalPretopology Z).toGrothendieck.yoneda`) from `Z` to sheaves for the canonical
   topology/pretopology is an equivalence of categories (`toposSelfSheafEquiv`,
   `isEquivalence_canonicalYoneda_of_isGrothendieckTopos`, and
   `isEquivalence_canonicalPretopologyYoneda_of_isGrothendieckTopos`), with quasi-inverse given by
   the restriction of `toposSheafify` to canonical sheaves.

## Main declarations

* `Papers.arxiv_2312_04716.sheafDirImage`,
  `Papers.arxiv_2312_04716.sheafCocontExt`,
  `Papers.arxiv_2312_04716.sheafCocontExtAdj`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_sheafCocontExt`,
  `Papers.arxiv_2312_04716.cocontExtIsoSheafifyCompSheafCocontExt`,
  `Papers.arxiv_2312_04716.sheafCocontExtCompCanonicalIso`,
  `Papers.arxiv_2312_04716.sheafToposMorphismToPresheaf`,
  `Papers.arxiv_2312_04716.sheafToposMorphismToPresheaf_fullyFaithful`,
  `Papers.arxiv_2312_04716.sheafToposMorphismToPresheaf_essImage`,
  `Papers.arxiv_2312_04716.ellSheaf`,
  `Papers.arxiv_2312_04716.ellSheaf_isEquivalence`,
  `Papers.arxiv_2312_04716.yonedaVI_preVI`.
* `Papers.arxiv_2312_04716.canonicalPrecomp`,
  `Papers.arxiv_2312_04716.yonedaVI_unitIso`,
  `Papers.arxiv_2312_04716.yonedaVI`.
* `Papers.arxiv_2312_04716.canonicalTopologyEquiv_functor_iso_yoneda`,
  `Papers.arxiv_2312_04716.toposSelfSheafEquiv`,
  `Papers.arxiv_2312_04716.isEquivalence_canonicalYoneda_of_isGrothendieckTopos`,
  `Papers.arxiv_2312_04716.isEquivalence_canonicalPretopologyYoneda_of_isGrothendieckTopos`.

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`), Section `\ref{sec_yoneda6}`:
  - Full subcategory embedding and Corollary `\label{preVI}` (lines 832–908):
    `sheafDirImage`, `sheafCocontExt`, `sheafCocontExtAdj`,
    `cocontExtIsoSheafifyCompSheafCocontExt`, `sheafCocontExtCompCanonicalIso`,
    `sheafToposMorphismToPresheaf`, `sheafToposMorphismToPresheaf_fullyFaithful`,
    `sheafToposMorphismToPresheaf_essImage`, `ellSheaf`, `ellSheaf_isEquivalence`,
    `yonedaVI_preVI`.
  - Lemma `\label{yoneda6}` (Yoneda VI, lines 914–935): `canonicalPrecomp`, `yonedaVI_unitIso`,
    `yonedaVI`.
  - Proposition `\label{itself}` (lines 940–960): `canonicalTopologyEquiv_functor_iso_yoneda`,
    `toposSelfSheafEquiv`, `isEquivalence_canonicalYoneda_of_isGrothendieckTopos`,
    `isEquivalence_canonicalPretopologyYoneda_of_isGrothendieckTopos`.

## Formalization Notes

None.
-/

public section

universe u v u' u₁ u₂ v₁ v₂

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 1. Embedding `TOP[Z, Sh(C)] ↪ TOP[Z, Ens^{Cᵒᵖ}]` and Corollary 9.3 -/

section Corollary92

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]

/-- Lifted direct image functor `h'_p : Z ⥤ Sheaf J (Type u)` when `(hp p).obj z` is a `J`-sheaf
for every `z : Z`. Satisfies `sheafDirImage J p hsh ⋙ sheafToPresheaf J (Type u) = hp p`
definitionally. -/
@[expose]
def sheafDirImage (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) : Z ⥤ Sheaf J (Type u) where
  obj z := ⟨(hp p).obj z, (isSheaf_iff_isSheaf_of_type J _).2 (hsh z)⟩
  map g := ⟨(hp p).map g⟩
  map_id z := Sheaf.hom_ext ((hp p).map_id z)
  map_comp g h := Sheaf.hom_ext ((hp p).map_comp g h)

/-- Composing `sheafDirImage J p hsh` with the sheaf inclusion recovers `hp p` strictly. -/
@[simp]
lemma sheafDirImage_comp_sheafToPresheaf (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) :
    sheafDirImage J p hsh ⋙ sheafToPresheaf J (Type u) = hp p :=
  rfl

/-- Underlying presheaf of `(sheafDirImage J p hsh).obj z`. -/
@[simp]
lemma sheafDirImage_obj_val (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) (z : Z) :
    ((sheafDirImage J p hsh).obj z).obj = (hp p).obj z :=
  rfl

/-- Underlying natural transformation of `(sheafDirImage J p hsh).map g`. -/
@[simp]
lemma sheafDirImage_map_hom (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) {z₁ z₂ : Z} (g : z₁ ⟶ z₂) :
    ((sheafDirImage J p hsh).map g).hom = (hp p).map g :=
  rfl

/-- Restriction `\widetilde{p}'` of the cocontinuous extension `cocontExt p` to the full
subcategory `Sheaf J (Type u)` of sheaves. -/
@[expose]
noncomputable def sheafCocontExt [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) : Sheaf J (Type u) ⥤ Z :=
  sheafToPresheaf J (Type u) ⋙ cocontExt p

/-- Definitional formula for `sheafCocontExt`. -/
lemma sheafCocontExt_def [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) :
    sheafCocontExt J p = sheafToPresheaf J (Type u) ⋙ cocontExt p :=
  rfl

/-- Object action of `sheafCocontExt`. -/
@[simp]
lemma sheafCocontExt_obj [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) (F : Sheaf J (Type u)) :
    (sheafCocontExt J p).obj F = (cocontExt p).obj F.obj :=
  rfl

/-- Morphism action of `sheafCocontExt`. -/
@[simp]
lemma sheafCocontExt_map [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) {F G : Sheaf J (Type u)} (f : F ⟶ G) :
    (sheafCocontExt J p).map f = (cocontExt p).map f.hom :=
  rfl

/-- The restricted adjunction `\varphi' : \widetilde{p}' ⊣ h'_p` between `Sheaf J (Type u)` and
`Z` (`main.tex` lines 863–866). -/
@[expose]
noncomputable def sheafCocontExtAdj [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) :
    sheafCocontExt J p ⊣ sheafDirImage J p hsh :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F z =>
        { toFun := fun g => ⟨(cocontExtAdj p).homEquiv F.obj z g⟩
          invFun := fun k => ((cocontExtAdj p).homEquiv F.obj z).symm k.hom
          left_inv := fun g => Equiv.symm_apply_apply _ g
          right_inv := fun k => Sheaf.hom_ext (Equiv.apply_symm_apply _ k.hom) }
      homEquiv_naturality_left_symm := fun f g =>
        (cocontExtAdj p).homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right := fun g k =>
        Sheaf.hom_ext ((cocontExtAdj p).homEquiv_naturality_right g k) }

/-- Action of `(sheafCocontExtAdj J p hsh).homEquiv` on underlying presheaf morphisms. -/
lemma sheafCocontExtAdj_homEquiv_hom [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z))
    (F : Sheaf J (Type u)) (z : Z) (g : (sheafCocontExt J p).obj F ⟶ z) :
    ((sheafCocontExtAdj J p hsh).homEquiv F z g).hom = (cocontExtAdj p).homEquiv F.obj z g := by
  simp only [sheafCocontExtAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Action of `(sheafCocontExtAdj J p hsh).homEquiv.symm`. -/
lemma sheafCocontExtAdj_homEquiv_symm [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z))
    (F : Sheaf J (Type u)) (z : Z) (k : F ⟶ (sheafDirImage J p hsh).obj z) :
    ((sheafCocontExtAdj J p hsh).homEquiv F z).symm k =
      ((cocontExtAdj p).homEquiv F.obj z).symm k.hom := by
  simp only [sheafCocontExtAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Exactness of `sheafCocontExt J p` when `p` is flat. -/
theorem preservesFiniteLimits_sheafCocontExt [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z) (hflat : IsFlatFunctor p) :
    PreservesFiniteLimits (sheafCocontExt J p) := by
  have : PreservesFiniteLimits (cocontExt p) := hflat
  have : PreservesLimitsOfSize.{0, 0} (sheafToPresheaf J (Type u)) :=
    (associatedSheafAdjunction J).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (sheafToPresheaf J (Type u)) := ⟨fun _ _ _ => inferInstance⟩
  exact Limits.comp_preservesFiniteLimits (sheafToPresheaf J (Type u)) (cocontExt p)

/-- Comparison natural isomorphism `\widetilde{p} ≅ \widetilde{p}' ∘ a` (`main.tex` line 900),
obtained from uniqueness of left adjoints to `hp p = sheafDirImage J p hsh ⋙ sheafToPresheaf J`. -/
noncomputable def cocontExtIsoSheafifyCompSheafCocontExt [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) :
    cocontExt p ≅ presheafToSheaf J (Type u) ⋙ sheafCocontExt J p :=
  let adj2 : presheafToSheaf J (Type u) ⋙ sheafCocontExt J p ⊣ hp p :=
    (associatedSheafAdjunction J).comp (sheafCocontExtAdj J p hsh)
  Adjunction.leftAdjointUniq (cocontExtAdj p) adj2

/-- Explicit formula for the components of `cocontExtIsoSheafifyCompSheafCocontExt`. -/
lemma cocontExtIsoSheafifyCompSheafCocontExt_hom_app [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) (H : Cᵒᵖ ⥤ Type u) :
    (cocontExtIsoSheafifyCompSheafCocontExt J p hsh).hom.app H =
      (cocontExt p).map ((toAssociatedSheaf J).app H) := by
  let adj2 : presheafToSheaf J (Type u) ⋙ sheafCocontExt J p ⊣ hp p :=
    (associatedSheafAdjunction J).comp (sheafCocontExtAdj J p hsh)
  let Z' : Z := (presheafToSheaf J (Type u) ⋙ sheafCocontExt J p).obj H
  have hspec : (cocontExtIsoSheafifyCompSheafCocontExt J p hsh).hom.app H =
      (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app H := rfl
  rw [hspec]
  apply ((cocontExtAdj p).homEquiv H Z').injective
  have h1 : (cocontExtAdj p).homEquiv H Z'
      ((Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app H) =
      adj2.unit.app H := by
    have h_id : ((cocontExtAdj p).homEquiv H Z').symm (adj2.unit.app H) =
        (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app H := by
      rw [Adjunction.homEquiv_counit]
      have hnat_u : (cocontExt p).map (adj2.unit.app H) ≫
          (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app ((hp p).obj Z') =
          (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app H ≫
          (presheafToSheaf J (Type u) ⋙ sheafCocontExt J p).map (adj2.unit.app H) :=
        (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.naturality (adj2.unit.app H)
      have hcomp_c := Adjunction.leftAdjointUniq_hom_app_counit (cocontExtAdj p) adj2 Z'
      have hleft := adj2.left_triangle_components H
      calc (cocontExt p).map (adj2.unit.app H) ≫ (cocontExtAdj p).counit.app Z'
          = (cocontExt p).map (adj2.unit.app H) ≫
              (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app ((hp p).obj Z') ≫
              adj2.counit.app Z' := by
            rw [hcomp_c]
        _ = ((Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app H ≫
              (presheafToSheaf J (Type u) ⋙ sheafCocontExt J p).map (adj2.unit.app H)) ≫
              adj2.counit.app Z' := by
            rw [← Category.assoc, hnat_u]
        _ = (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app H ≫ 𝟙 Z' := by
            rw [Category.assoc, hleft]
        _ = (Adjunction.leftAdjointUniq (cocontExtAdj p) adj2).hom.app H := Category.comp_id _
    have := congrArg ((cocontExtAdj p).homEquiv H Z') h_id
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have h2 : (cocontExtAdj p).homEquiv H Z'
      ((cocontExt p).map ((toAssociatedSheaf J).app H)) =
      (toAssociatedSheaf J).app H ≫
        (cocontExtAdj p).unit.app ((presheafToSheaf J (Type u)).obj H).obj := by
    change (cocontExtAdj p).homEquiv H
        ((cocontExt p).obj ((presheafToSheaf J (Type u) ⋙ sheafToPresheaf J (Type u)).obj H))
        ((cocontExt p).map ((toAssociatedSheaf J).app H)) = _
    rw [Adjunction.homEquiv_unit]
    have hnat := (cocontExtAdj p).unit.naturality ((toAssociatedSheaf J).app H)
    simpa using hnat.symm
  rw [h1, h2]
  let F : Sheaf J (Type u) := (presheafToSheaf J (Type u)).obj H
  change (associatedSheafAdjunction J).unit.app H ≫
      ((sheafCocontExtAdj J p hsh).unit.app F).hom =
    (toAssociatedSheaf J).app H ≫ (cocontExtAdj p).unit.app F.obj
  congr 1
  have hu1_raw := (sheafCocontExtAdj J p hsh).homEquiv_unit
    (X := F) (Y := (sheafCocontExt J p).obj F) (𝟙 _)
  rw [CategoryTheory.Functor.map_id] at hu1_raw
  have hu1 : ((sheafCocontExtAdj J p hsh).unit.app F).hom =
      ((sheafCocontExtAdj J p hsh).homEquiv F ((sheafCocontExt J p).obj F) (𝟙 _)).hom :=
    congrArg (fun f => f.hom) ((Category.comp_id _).symm.trans hu1_raw.symm)
  have hu2_raw := (cocontExtAdj p).homEquiv_unit
    (X := F.obj) (Y := (cocontExt p).obj F.obj) (𝟙 _)
  rw [CategoryTheory.Functor.map_id] at hu2_raw
  have hu2 : (cocontExtAdj p).unit.app F.obj =
      (cocontExtAdj p).homEquiv F.obj ((cocontExt p).obj F.obj) (𝟙 _) :=
    (Category.comp_id _).symm.trans hu2_raw.symm
  rw [hu1, hu2, sheafCocontExtAdj_homEquiv_hom]
  rfl

/-- Naturality of `cocontExtIsoSheafifyCompSheafCocontExt` with respect to `α : p ⟶ q`. -/
lemma cocontExtIsoSheafifyCompSheafCocontExt_naturality [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) {p q : C ⥤ Z}
    (hsh_p : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z))
    (hsh_q : ∀ z : Z, Presieve.IsSheaf J ((hp q).obj z)) (α : p ⟶ q) :
    cocontExtMap α ≫ (cocontExtIsoSheafifyCompSheafCocontExt J q hsh_q).hom =
      (cocontExtIsoSheafifyCompSheafCocontExt J p hsh_p).hom ≫
        Functor.whiskerLeft (presheafToSheaf J (Type u))
          (Functor.whiskerLeft (sheafToPresheaf J (Type u)) (cocontExtMap α)) := by
  ext H
  change (cocontExtMap α).app H ≫
      (cocontExtIsoSheafifyCompSheafCocontExt J q hsh_q).hom.app H =
    (cocontExtIsoSheafifyCompSheafCocontExt J p hsh_p).hom.app H ≫
      (cocontExtMap α).app ((presheafToSheaf J (Type u) ⋙ sheafToPresheaf J (Type u)).obj H)
  rw [cocontExtIsoSheafifyCompSheafCocontExt_hom_app,
    cocontExtIsoSheafifyCompSheafCocontExt_hom_app]
  exact ((cocontExtMap α).naturality ((toAssociatedSheaf J).app H)).symm

/-- Natural isomorphism `\eta' : p ≅ \varepsilon ⋙ \widetilde{p}'` (`main.tex` lines 900–903),
built as `p ≅ yoneda ⋙ cocontExt p ≅ yoneda ⋙ presheafToSheaf J ⋙ sheafCocontExt J p`. -/
noncomputable def sheafCocontExtCompCanonicalIso [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) (p : C ⥤ Z)
    (hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z)) :
    p ≅ canonicalFunctor J ⋙ sheafCocontExt J p :=
  cocontExtCompYonedaIso p ≪≫
    Functor.isoWhiskerLeft CategoryTheory.yoneda
      (cocontExtIsoSheafifyCompSheafCocontExt J p hsh) ≪≫
    (Functor.associator CategoryTheory.yoneda (presheafToSheaf J (Type u))
      (sheafCocontExt J p)).symm

/-- Naturality of `sheafCocontExtCompCanonicalIso` with respect to `α : p ⟶ q`. -/
lemma sheafCocontExtCompCanonicalIso_naturality [HasColimitsOfSize.{u, u} Z]
    (J : GrothendieckTopology C) {p q : C ⥤ Z}
    (hsh_p : ∀ z : Z, Presieve.IsSheaf J ((hp p).obj z))
    (hsh_q : ∀ z : Z, Presieve.IsSheaf J ((hp q).obj z)) (α : p ⟶ q) :
    α ≫ (sheafCocontExtCompCanonicalIso J q hsh_q).hom =
      (sheafCocontExtCompCanonicalIso J p hsh_p).hom ≫
        Functor.whiskerLeft (canonicalFunctor J)
          (Functor.whiskerLeft (sheafToPresheaf J (Type u)) (cocontExtMap α)) := by
  ext X
  change α.app X ≫ ((cocontExtCompYonedaIso q).hom.app X ≫
      (cocontExtIsoSheafifyCompSheafCocontExt J q hsh_q).hom.app (CategoryTheory.yoneda.obj X) ≫
      𝟙 _) =
    ((cocontExtCompYonedaIso p).hom.app X ≫
      (cocontExtIsoSheafifyCompSheafCocontExt J p hsh_p).hom.app (CategoryTheory.yoneda.obj X) ≫
      𝟙 _) ≫
      (cocontExtMap α).app (((canonicalFunctor J).obj X).obj)
  rw [Category.comp_id, Category.comp_id,
    cocontExtIsoSheafifyCompSheafCocontExt_hom_app,
    cocontExtIsoSheafifyCompSheafCocontExt_hom_app]
  have h1 : α.app X ≫ (cocontExtCompYonedaIso q).hom.app X =
      (cocontExtCompYonedaIso p).hom.app X ≫ (cocontExtMap α).app (CategoryTheory.yoneda.obj X) :=
    congrArg (fun η => η.app X) (cocontExtCompYonedaIso_naturality α)
  have h2 : (cocontExtMap α).app (CategoryTheory.yoneda.obj X) ≫
      (cocontExt q).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X)) =
      (cocontExt p).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X)) ≫
      (cocontExtMap α).app ((presheafToSheaf J (Type u)).obj (CategoryTheory.yoneda.obj X)).obj :=
    ((cocontExtMap α).naturality ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X))).symm
  calc α.app X ≫ (cocontExtCompYonedaIso q).hom.app X ≫
        (cocontExt q).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X))
      = (α.app X ≫ (cocontExtCompYonedaIso q).hom.app X) ≫
        (cocontExt q).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X)) :=
        (Category.assoc _ _ _).symm
    _ = ((cocontExtCompYonedaIso p).hom.app X ≫
        (cocontExtMap α).app (CategoryTheory.yoneda.obj X)) ≫
        (cocontExt q).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X)) := by
        rw [h1]
    _ = (cocontExtCompYonedaIso p).hom.app X ≫
        ((cocontExtMap α).app (CategoryTheory.yoneda.obj X) ≫
        (cocontExt q).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X))) :=
        Category.assoc _ _ _
    _ = (cocontExtCompYonedaIso p).hom.app X ≫
        ((cocontExt p).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X)) ≫
        (cocontExtMap α).app
          ((presheafToSheaf J (Type u)).obj (CategoryTheory.yoneda.obj X)).obj) := by
        rw [h2]
    _ = ((cocontExtCompYonedaIso p).hom.app X ≫
        (cocontExt p).map ((toAssociatedSheaf J).app (CategoryTheory.yoneda.obj X))) ≫
        (cocontExtMap α).app
          ((presheafToSheaf J (Type u)).obj (CategoryTheory.yoneda.obj X)).obj :=
        (Category.assoc _ _ _).symm

/-- The full subcategory embedding `TOP[Z, Sh(C)] ↪ TOP[Z, Ens^{Cᵒᵖ}]` sending a geometric morphism
`u : Z ⟶ Sh(C)` to its composite with `i : Sh(C) ↪ Ens^{Cᵒᵖ}` (`main.tex` line 834). -/
@[expose]
noncomputable def sheafToposMorphismToPresheaf (J : GrothendieckTopology C) :
    ToposMorphism Z (Sheaf J (Type u)) ⥤ ToposMorphism Z (Cᵒᵖ ⥤ Type u) where
  obj u :=
    { invImage := presheafToSheaf J (Type u) ⋙ u.invImage
      dirImage := u.dirImage ⋙ sheafToPresheaf J (Type u)
      adj := (associatedSheafAdjunction J).comp u.adj
      exact :=
        have := u.exact
        Limits.comp_preservesFiniteLimits (presheafToSheaf J (Type u)) u.invImage }
  map {u v} α := Functor.whiskerRight α (sheafToPresheaf J (Type u))

/-- Direct image of `(sheafToposMorphismToPresheaf J).obj u`. -/
@[simp]
lemma sheafToposMorphismToPresheaf_obj_dirImage (J : GrothendieckTopology C)
    (u : ToposMorphism Z (Sheaf J (Type u))) :
    ((sheafToposMorphismToPresheaf J).obj u).dirImage = u.dirImage ⋙ sheafToPresheaf J (Type u) :=
  rfl

/-- Inverse image of `(sheafToposMorphismToPresheaf J).obj u`. -/
@[simp]
lemma sheafToposMorphismToPresheaf_obj_invImage (J : GrothendieckTopology C)
    (u : ToposMorphism Z (Sheaf J (Type u))) :
    ((sheafToposMorphismToPresheaf J).obj u).invImage = presheafToSheaf J (Type u) ⋙ u.invImage :=
  rfl

/-- Morphism action of `sheafToposMorphismToPresheaf`. -/
@[simp]
lemma sheafToposMorphismToPresheaf_map (J : GrothendieckTopology C)
    {u v : ToposMorphism Z (Sheaf J (Type u))} (α : u ⟶ v) :
    (sheafToposMorphismToPresheaf J).map α =
      Functor.whiskerRight α (sheafToPresheaf J (Type u)) :=
  rfl

/-- `sheafToposMorphismToPresheaf J : TOP[Z, Sh(C)] ⥤ TOP[Z, Ens^{Cᵒᵖ}]` is fully faithful. -/
noncomputable def sheafToposMorphismToPresheaf_fullyFaithful (J : GrothendieckTopology C) :
    (sheafToposMorphismToPresheaf (Z := Z) J).FullyFaithful where
  preimage {u v} β :=
    { app := fun z => ⟨β.app z⟩
      naturality := fun {z₁ z₂} g => Sheaf.hom_ext (β.naturality g) }
  map_preimage {u v} β := rfl
  preimage_map {u v} α := by
    apply ToposMorphism.hom_ext
    intro z
    exact Sheaf.hom_ext rfl

instance instFullSheafToposMorphismToPresheaf (J : GrothendieckTopology C) :
    (sheafToposMorphismToPresheaf (Z := Z) J).Full :=
  (sheafToposMorphismToPresheaf_fullyFaithful J).full

instance instFaithfulSheafToposMorphismToPresheaf (J : GrothendieckTopology C) :
    (sheafToposMorphismToPresheaf (Z := Z) J).Faithful :=
  (sheafToposMorphismToPresheaf_fullyFaithful J).faithful

private def topMorphismDirIso {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v : ToposMorphism X Y} (e : u ≅ v) : u.dirImage ≅ v.dirImage where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The essential image of `sheafToposMorphismToPresheaf J` consists precisely of those topos
morphisms `v : ToposMorphism Z (Cᵒᵖ ⥤ Type u)` whose direct image lands in `J`-sheaves
(`main.tex` lines 834–836). -/
theorem sheafToposMorphismToPresheaf_essImage (J : GrothendieckTopology C)
    (v : ToposMorphism Z (Cᵒᵖ ⥤ Type u)) :
    (sheafToposMorphismToPresheaf J).essImage v ↔
      ∀ z : Z, Presieve.IsSheaf J (v.dirImage.obj z) := by
  constructor
  · rintro ⟨u, ⟨e⟩⟩ z
    have hsh : Presieve.IsSheaf J (u.dirImage.obj z).obj :=
      (isSheaf_iff_isSheaf_of_type J _).1 (u.dirImage.obj z).property
    exact Presieve.isSheaf_iso J ((topMorphismDirIso e).app z) hsh
  · intro hsh
    let dirLift : Z ⥤ Sheaf J (Type u) :=
      { obj := fun z => ⟨v.dirImage.obj z, (isSheaf_iff_isSheaf_of_type J _).2 (hsh z)⟩
        map := fun g => ⟨v.dirImage.map g⟩
        map_id := fun z => Sheaf.hom_ext (v.dirImage.map_id z)
        map_comp := fun g h => Sheaf.hom_ext (v.dirImage.map_comp g h) }
    let invRestr : Sheaf J (Type u) ⥤ Z := sheafToPresheaf J (Type u) ⋙ v.invImage
    let adjRestr : invRestr ⊣ dirLift :=
      Adjunction.mkOfHomEquiv
        { homEquiv := fun F z =>
            { toFun := fun g => ⟨v.adj.homEquiv F.obj z g⟩
              invFun := fun k => (v.adj.homEquiv F.obj z).symm k.hom
              left_inv := fun g => Equiv.symm_apply_apply _ g
              right_inv := fun k => Sheaf.hom_ext (Equiv.apply_symm_apply _ k.hom) }
          homEquiv_naturality_left_symm := fun f g =>
            v.adj.homEquiv_naturality_left_symm f.hom g.hom
          homEquiv_naturality_right := fun g k =>
            Sheaf.hom_ext (v.adj.homEquiv_naturality_right g k) }
    let u : ToposMorphism Z (Sheaf J (Type u)) :=
      { invImage := invRestr
        dirImage := dirLift
        adj := adjRestr
        exact :=
          have := v.exact
          have : PreservesLimitsOfSize.{0, 0} (sheafToPresheaf J (Type u)) :=
            (associatedSheafAdjunction J).rightAdjoint_preservesLimits
          have : PreservesFiniteLimits (sheafToPresheaf J (Type u)) :=
            ⟨fun _ _ _ => inferInstance⟩
          Limits.comp_preservesFiniteLimits (sheafToPresheaf J (Type u)) v.invImage }
    exact ⟨u, ⟨{ hom := 𝟙 v.dirImage, inv := 𝟙 v.dirImage }⟩⟩

section EllSheaf

variable [HasColimitsOfSize.{u, u} Z]

/-- The functor `ℓ : ContFlat[C, Z]ᵒᵖ ⥤ TOP[Z, Sh(C)]` (`main.tex` Corollary 9.3 `\label{preVI}`),
sending `op p` to the geometric morphism `(sheafCocontExt J p, sheafDirImage J p, ...)`. -/
@[expose]
noncomputable def ellSheaf (J : GrothendieckTopology C) :
    (ContFlatFunctor J Z)ᵒᵖ ⥤ ToposMorphism Z (Sheaf J (Type u)) where
  obj p :=
    have hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p.unop.obj).obj z) :=
      forall_isSheaf_hp_of_isFlat_isContinuous J p.unop.obj p.unop.property.1 p.unop.property.2
    { invImage := sheafCocontExt J p.unop.obj
      dirImage := sheafDirImage J p.unop.obj hsh
      adj := sheafCocontExtAdj J p.unop.obj hsh
      exact := preservesFiniteLimits_sheafCocontExt J p.unop.obj p.unop.property.1 }
  map {p q} α :=
    { app := fun z =>
        ⟨(flatToToposMorphism.map
          (X := op ⟨p.unop.obj, p.unop.property.1⟩)
          (Y := op ⟨q.unop.obj, q.unop.property.1⟩)
          (Quiver.Hom.op (ObjectProperty.homMk α.unop.hom))).app z⟩
      naturality := fun {z₁ z₂} g =>
        Sheaf.hom_ext
          ((flatToToposMorphism.map
            (X := op ⟨p.unop.obj, p.unop.property.1⟩)
            (Y := op ⟨q.unop.obj, q.unop.property.1⟩)
            (Quiver.Hom.op (ObjectProperty.homMk α.unop.hom))).naturality g) }
  map_id p := by
    apply ToposMorphism.hom_ext
    intro z
    apply Sheaf.hom_ext
    exact congrArg (fun η => η.app z)
      (flatToToposMorphism.map_id (op ⟨p.unop.obj, p.unop.property.1⟩))
  map_comp {p q r} α β := by
    apply ToposMorphism.hom_ext
    intro z
    apply Sheaf.hom_ext
    exact congrArg (fun η => η.app z)
      (flatToToposMorphism.map_comp
        (X := op ⟨p.unop.obj, p.unop.property.1⟩)
        (Y := op ⟨q.unop.obj, q.unop.property.1⟩)
        (Z := op ⟨r.unop.obj, r.unop.property.1⟩)
        (Quiver.Hom.op (ObjectProperty.homMk α.unop.hom))
        (Quiver.Hom.op (ObjectProperty.homMk β.unop.hom)))

/-- Inverse image of `(ellSheaf J).obj p`. -/
@[simp]
lemma ellSheaf_obj_invImage (J : GrothendieckTopology C) (p : (ContFlatFunctor J Z)ᵒᵖ) :
    ((ellSheaf J).obj p).invImage = sheafCocontExt J p.unop.obj :=
  rfl

/-- Underlying presheaf direct image of `(ellSheaf J).obj p`. -/
@[simp]
lemma ellSheaf_obj_dirImage_comp (J : GrothendieckTopology C) (p : (ContFlatFunctor J Z)ᵒᵖ) :
    ((ellSheaf J).obj p).dirImage ⋙ sheafToPresheaf J (Type u) = hp p.unop.obj :=
  rfl

/-- Inclusion of `ContFlat[C, Z]` into `Flat[C, Z]`. -/
private def contFlatToFlat (J : GrothendieckTopology C) :
    ContFlatFunctor J Z ⥤ FlatFunctor C Z where
  obj p := ⟨p.obj, p.property.1⟩
  map α := ObjectProperty.homMk α.hom

private def contFlatToFlat_fullyFaithful (J : GrothendieckTopology C) :
    (contFlatToFlat (Z := Z) J).FullyFaithful where
  preimage α := ObjectProperty.homMk α.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

private noncomputable def ellSheafCompEmbeddingIso (J : GrothendieckTopology C) :
    ellSheaf (Z := Z) J ⋙ sheafToposMorphismToPresheaf J ≅
      (contFlatToFlat J).op ⋙ flatToToposMorphism :=
  NatIso.ofComponents (fun p => { hom := 𝟙 (hp p.unop.obj), inv := 𝟙 (hp p.unop.obj) })
    fun {p q} α => by
      apply ToposMorphism.hom_ext
      intro z
      change (((ellSheaf J).map α).app z).hom ≫ 𝟙 ((hp q.unop.obj).obj z) =
        𝟙 ((hp p.unop.obj).obj z) ≫
          (((contFlatToFlat J).op ⋙ flatToToposMorphism).map α).app z
      have h1 : (((ellSheaf J).map α).app z).hom ≫ 𝟙 ((hp q.unop.obj).obj z) =
          (((ellSheaf J).map α).app z).hom := Category.comp_id _
      have h2 : 𝟙 ((hp p.unop.obj).obj z) ≫
          (((contFlatToFlat J).op ⋙ flatToToposMorphism).map α).app z =
          (((contFlatToFlat J).op ⋙ flatToToposMorphism).map α).app z := Category.id_comp _
      rw [h1, h2]
      rfl

/-- The conjugate inverse-image transformation of `(ellSheaf J).map α` is the restriction of
`cocontExtMap α.unop.hom` to sheaves. -/
lemma homEquivInvImage_ellSheaf_map (J : GrothendieckTopology C)
    {p q : (ContFlatFunctor J Z)ᵒᵖ} (α : p ⟶ q) :
    ToposMorphism.homEquivInvImage ((ellSheaf J).obj p) ((ellSheaf J).obj q)
        ((ellSheaf J).map α) =
      Functor.whiskerLeft (sheafToPresheaf J (Type u)) (cocontExtMap α.unop.hom) := by
  rw [ToposMorphism.homEquivInvImage_def]
  apply (conjugateEquiv ((ellSheaf J).obj p).adj ((ellSheaf J).obj q).adj).injective
  rw [Equiv.apply_symm_apply]
  apply ToposMorphism.hom_ext
  intro z
  apply Sheaf.hom_ext
  have hL : (((ellSheaf J).map α).app z).hom =
      (conjugateEquiv (cocontExtAdj p.unop.obj) (cocontExtAdj q.unop.obj)
        (cocontExtMap α.unop.hom)).app z := by
    change (flatToToposMorphism.map
      (X := op ⟨p.unop.obj, p.unop.property.1⟩)
      (Y := op ⟨q.unop.obj, q.unop.property.1⟩)
      (Quiver.Hom.op (ObjectProperty.homMk α.unop.hom))).app z = _
    rw [flatToToposMorphism_map]
    rfl
  rw [hL]
  have hsh_p : ∀ z : Z, Presieve.IsSheaf J ((hp p.unop.obj).obj z) :=
    forall_isSheaf_hp_of_isFlat_isContinuous J p.unop.obj p.unop.property.1 p.unop.property.2
  have hsh_q : ∀ z : Z, Presieve.IsSheaf J ((hp q.unop.obj).obj z) :=
    forall_isSheaf_hp_of_isFlat_isContinuous J q.unop.obj q.unop.property.1 q.unop.property.2
  have hR : (((conjugateEquiv ((ellSheaf J).obj p).adj ((ellSheaf J).obj q).adj)
        ((sheafToPresheaf J (Type u)).whiskerLeft (cocontExtMap α.unop.hom))).app z).hom =
      ((cocontExtAdj q.unop.obj).homEquiv ((hp p.unop.obj).obj z) z)
        ((cocontExtMap α.unop.hom).app ((hp p.unop.obj).obj z) ≫
          (cocontExtAdj p.unop.obj).counit.app z) := by
    let β : sheafCocontExt J q.unop.obj ⟶ sheafCocontExt J p.unop.obj :=
      (sheafToPresheaf J (Type u)).whiskerLeft (cocontExtMap α.unop.hom)
    change (((conjugateEquiv (sheafCocontExtAdj J p.unop.obj hsh_p)
        (sheafCocontExtAdj J q.unop.obj hsh_q)) β).app z).hom = _
    have hconj : ((conjugateEquiv (sheafCocontExtAdj J p.unop.obj hsh_p)
        (sheafCocontExtAdj J q.unop.obj hsh_q)) β).app z =
      (sheafCocontExtAdj J q.unop.obj hsh_q).homEquiv ((sheafDirImage J p.unop.obj hsh_p).obj z) z
        (β.app ((sheafDirImage J p.unop.obj hsh_p).obj z) ≫
          (sheafCocontExtAdj J p.unop.obj hsh_p).counit.app z) := by
      rw [conjugateEquiv_apply_app, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp]
    rw [hconj, sheafCocontExtAdj_homEquiv_hom]
    congr 2
    have hc : (sheafCocontExtAdj J p.unop.obj hsh_p).counit.app z =
        (cocontExtAdj p.unop.obj).counit.app z := by
      have h1 := (sheafCocontExtAdj J p.unop.obj hsh_p).homEquiv_counit
        (X := (sheafDirImage J p.unop.obj hsh_p).obj z) (Y := z) (𝟙 _)
      have h2 := (cocontExtAdj p.unop.obj).homEquiv_counit
        (X := (hp p.unop.obj).obj z) (Y := z) (𝟙 _)
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1 h2
      rw [← h1, ← h2, sheafCocontExtAdj_homEquiv_symm]
      rfl
    exact hc
  have hL2 : (conjugateEquiv (cocontExtAdj p.unop.obj) (cocontExtAdj q.unop.obj)
        (cocontExtMap α.unop.hom)).app z =
      ((cocontExtAdj q.unop.obj).homEquiv ((hp p.unop.obj).obj z) z)
        ((cocontExtMap α.unop.hom).app ((hp p.unop.obj).obj z) ≫
          (cocontExtAdj p.unop.obj).counit.app z) := by
    rw [conjugateEquiv_apply_app, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp]
  exact hL2.trans hR.symm

/-- **Corollary 9.3.** The restricted functor
`ellSheaf J : (ContFlatFunctor J Z)ᵒᵖ ⥤ ToposMorphism Z (Sheaf J (Type u))` is an equivalence of
categories. -/
theorem ellSheaf_isEquivalence (J : GrothendieckTopology C) :
    (ellSheaf (Z := Z) J).IsEquivalence := by
  have hcomp_ff : (ellSheaf (Z := Z) J ⋙ sheafToposMorphismToPresheaf J).FullyFaithful := by
    have h1 : (contFlatToFlat (Z := Z) J).op.FullyFaithful :=
      (contFlatToFlat_fullyFaithful J).op
    have h2 : (flatToToposMorphism (C := C) (Z := Z)).FullyFaithful := by
      have hf := (yonedaV_topos (C := C) (Z := Z)).fullyFaithfulFunctor
      rwa [yonedaV_topos_functor] at hf
    exact (h1.comp h2).ofIso (ellSheafCompEmbeddingIso J).symm
  have hell_ff : (ellSheaf (Z := Z) J).FullyFaithful :=
    hcomp_ff.ofCompFaithful
  have : (ellSheaf (Z := Z) J).Full := hell_ff.full
  have : (ellSheaf (Z := Z) J).Faithful := hell_ff.faithful
  have : (ellSheaf (Z := Z) J).EssSurj := by
    refine ⟨fun u => ?_⟩
    let v : ToposMorphism Z (Cᵒᵖ ⥤ Type u) := (sheafToposMorphismToPresheaf J).obj u
    let pFlat : (FlatFunctor C Z)ᵒᵖ := toposMorphismYonedaPrecomp.obj v
    let ev : flatToToposMorphism.obj pFlat ≅ v :=
      eqToIso (by simp [pFlat, ← yonedaV_topos_functor, ← yonedaV_topos_inverse]) ≪≫
        (yonedaV_topos (C := C) (Z := Z)).counitIso.app v
    have hsh_v : ∀ z : Z, Presieve.IsSheaf J (v.dirImage.obj z) :=
      (sheafToposMorphismToPresheaf_essImage J v).1 ⟨u, ⟨Iso.refl _⟩⟩
    have hsh_p : ∀ z : Z, Presieve.IsSheaf J ((hp pFlat.unop.obj).obj z) := fun z =>
      Presieve.isSheaf_iso J ((topMorphismDirIso ev.symm).app z) (hsh_v z)
    have hcont : IsContinuousToTopos J pFlat.unop.obj :=
      isContinuousToTopos_of_forall_isSheaf_hp J pFlat.unop.obj hsh_p
    let p : (ContFlatFunctor J Z)ᵒᵖ := op ⟨pFlat.unop.obj, pFlat.unop.property, hcont⟩
    have hemb : (sheafToposMorphismToPresheaf J).obj ((ellSheaf J).obj p) ≅
        (sheafToposMorphismToPresheaf J).obj u :=
      (ellSheafCompEmbeddingIso J).app p ≪≫ ev
    exact ⟨p, ⟨(sheafToposMorphismToPresheaf_fullyFaithful J).preimageIso hemb⟩⟩
  exact Functor.IsEquivalence.mk

/-- **Corollary 9.3 (`\label{preVI}`, bundled equivalence).** Equivalence of categories
`(ContFlatFunctor J Z)ᵒᵖ ≌ ToposMorphism Z (Sheaf J (Type u))` induced by `ellSheaf J`. -/
@[expose]
noncomputable def yonedaVI_preVI (J : GrothendieckTopology C) :
    (ContFlatFunctor J Z)ᵒᵖ ≌ ToposMorphism Z (Sheaf J (Type u)) :=
  have := ellSheaf_isEquivalence (Z := Z) J
  (ellSheaf J).asEquivalence

/-- The forward functor of `yonedaVI_preVI J` is `ellSheaf J`. -/
@[simp]
lemma yonedaVI_preVI_functor (J : GrothendieckTopology C) :
    (yonedaVI_preVI (C := C) (Z := Z) J).functor = ellSheaf J :=
  rfl

end EllSheaf

end Corollary92

/-! ## 4. Lemma 9.4 (Yoneda VI) -/

section YonedaVI

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
  [HasColimitsOfSize.{u, u} Z]

/-- Precomposition with the canonical functor `ε = canonicalFunctor J` as a functor
`ε^* : TOP[Z, Sh(C)] ⥤ ContFlat[C, Z]ᵒᵖ` (`main.tex` Lemma 9.4 `\label{yoneda6}`). -/
@[expose]
noncomputable def canonicalPrecomp (J : GrothendieckTopology C) :
    ToposMorphism Z (Sheaf J (Type u)) ⥤ (ContFlatFunctor J Z)ᵒᵖ where
  obj u :=
    op ⟨canonicalFunctor J ⋙ u.invImage,
      ⟨by
        have hflat : IsFlatFunctor (CategoryTheory.yoneda ⋙
            (presheafToSheaf J (Type u) ⋙ u.invImage)) :=
          (toposMorphismYonedaPrecomp.obj ((sheafToposMorphismToPresheaf J).obj u)).unop.property
        exact isFlatFunctor_of_natIso
          (Functor.associator CategoryTheory.yoneda (presheafToSheaf J (Type u)) u.invImage).symm
          hflat,
        isContinuousToTopos_canonicalCompInvImage J u⟩⟩
  map {u v} α :=
    Quiver.Hom.op
      (ObjectProperty.homMk
        (Functor.whiskerLeft (canonicalFunctor J) (ToposMorphism.homEquivInvImage u v α)))
  map_id u := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    rw [ToposMorphism.homEquivInvImage_id]
    rfl
  map_comp {u v w} α β := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    rw [ToposMorphism.homEquivInvImage_comp]
    rfl

/-- Underlying continuous flat functor of `(canonicalPrecomp J).obj u`. -/
@[simp]
lemma canonicalPrecomp_obj_unop_obj (J : GrothendieckTopology C)
    (u : ToposMorphism Z (Sheaf J (Type u))) :
    ((canonicalPrecomp (Z := Z) J).obj u).unop.obj = canonicalFunctor J ⋙ u.invImage :=
  rfl

/-- Underlying natural transformation of `(canonicalPrecomp J).map α`. -/
@[simp]
lemma canonicalPrecomp_map_unop_hom (J : GrothendieckTopology C)
    {u v : ToposMorphism Z (Sheaf J (Type u))} (α : u ⟶ v) :
    ((canonicalPrecomp (Z := Z) J).map α).unop.hom =
      Functor.whiskerLeft (canonicalFunctor J) (ToposMorphism.homEquivInvImage u v α) :=
  rfl

/-- Explicit unit isomorphism `η : 𝟭 (ContFlatFunctor J Z)ᵒᵖ ≅ ellSheaf J ⋙ canonicalPrecomp J`
built componentwise from `sheafCocontExtCompCanonicalIso` (`main.tex` lines 929–931). -/
noncomputable def yonedaVI_unitIso (J : GrothendieckTopology C) :
    𝟭 (ContFlatFunctor J Z)ᵒᵖ ≅ ellSheaf (Z := Z) J ⋙ canonicalPrecomp J :=
  NatIso.ofComponents
    (fun p =>
      have hsh : ∀ z : Z, Presieve.IsSheaf J ((hp p.unop.obj).obj z) :=
        forall_isSheaf_hp_of_isFlat_isContinuous J p.unop.obj p.unop.property.1 p.unop.property.2
      Iso.op (ObjectProperty.isoMk _ (sheafCocontExtCompCanonicalIso J p.unop.obj hsh).symm))
    (fun {p q} α => by
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      have hsh_p : ∀ z : Z, Presieve.IsSheaf J ((hp p.unop.obj).obj z) :=
        forall_isSheaf_hp_of_isFlat_isContinuous J p.unop.obj p.unop.property.1 p.unop.property.2
      have hsh_q : ∀ z : Z, Presieve.IsSheaf J ((hp q.unop.obj).obj z) :=
        forall_isSheaf_hp_of_isFlat_isContinuous J q.unop.obj q.unop.property.1 q.unop.property.2
      have hnat := sheafCocontExtCompCanonicalIso_naturality J hsh_q hsh_p α.unop.hom
      let eP := sheafCocontExtCompCanonicalIso J p.unop.obj hsh_p
      let eQ := sheafCocontExtCompCanonicalIso J q.unop.obj hsh_q
      let W : canonicalFunctor J ⋙ sheafCocontExt J q.unop.obj ⟶
          canonicalFunctor J ⋙ sheafCocontExt J p.unop.obj :=
        Functor.whiskerLeft (canonicalFunctor J)
          (Functor.whiskerLeft (sheafToPresheaf J (Type u)) (cocontExtMap α.unop.hom))
      change eQ.inv ≫ α.unop.hom =
        Functor.whiskerLeft (canonicalFunctor J)
          (ToposMorphism.homEquivInvImage ((ellSheaf J).obj p) ((ellSheaf J).obj q)
            ((ellSheaf J).map α)) ≫ eP.inv
      rw [homEquivInvImage_ellSheaf_map]
      change eQ.inv ≫ α.unop.hom = W ≫ eP.inv
      rw [Iso.inv_comp_eq, ← Category.assoc]
      have hnat' : α.unop.hom ≫ eP.hom = eQ.hom ≫ W := hnat
      calc α.unop.hom
          = (α.unop.hom ≫ eP.hom) ≫ eP.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = (eQ.hom ≫ W) ≫ eP.inv := by rw [hnat'])

/-- **Lemma 9.4 (Yoneda VI, SGA4 IV Proposition 4.9.4).** For any small site
`(C, J)` and cocomplete category `Z` (in particular any Grothendieck topos), precomposition with
the canonical functor `canonicalFunctor J` establishes an equivalence of categories
`(ContFlatFunctor J Z)ᵒᵖ ≌ ToposMorphism Z (Sheaf J (Type u))`, with quasi-inverse given by the
restricted cocontinuous extension `ellSheaf J`.

Proof follows Dubuc (`main.tex` lines 928–935): from the unit isomorphism
`η : 𝟭 ≅ ellSheaf J ⋙ canonicalPrecomp J`, applying `ellSheaf J` gives
`ellSheaf J ≅ ellSheaf J ⋙ canonicalPrecomp J ⋙ ellSheaf J`, and since `ellSheaf J` is an
equivalence by Corollary 9.3 (`ellSheaf_isEquivalence`), cancelling `ellSheaf J` yields the
counit isomorphism `canonicalPrecomp J ⋙ ellSheaf J ≅ 𝟭`. -/
@[expose]
noncomputable def yonedaVI (J : GrothendieckTopology C) :
    (ContFlatFunctor J Z)ᵒᵖ ≌ ToposMorphism Z (Sheaf J (Type u)) :=
  let ePre := yonedaVI_preVI (Z := Z) J
  let η : 𝟭 (ContFlatFunctor J Z)ᵒᵖ ≅ ellSheaf J ⋙ canonicalPrecomp J := yonedaVI_unitIso J
  let hcancel : ellSheaf (Z := Z) J ≅ (ellSheaf J ⋙ canonicalPrecomp J) ⋙ ellSheaf J :=
    (Functor.leftUnitor (ellSheaf J)).symm ≪≫ Functor.isoWhiskerRight η (ellSheaf J)
  let ε : canonicalPrecomp (Z := Z) J ⋙ ellSheaf J ≅ 𝟭 (ToposMorphism Z (Sheaf J (Type u))) :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight ePre.counitIso.symm (canonicalPrecomp J ⋙ ellSheaf J) ≪≫
      Functor.associator ePre.inverse (ellSheaf J) (canonicalPrecomp J ⋙ ellSheaf J) ≪≫
      Functor.isoWhiskerLeft ePre.inverse
        ((Functor.associator (ellSheaf J) (canonicalPrecomp J) (ellSheaf J)).symm ≪≫
          hcancel.symm) ≪≫
      ePre.counitIso
  CategoryTheory.Equivalence.mk (ellSheaf J) (canonicalPrecomp J) η ε

/-- The forward functor of `yonedaVI J` is `ellSheaf J`. -/
@[simp]
lemma yonedaVI_functor (J : GrothendieckTopology C) :
    (yonedaVI (C := C) (Z := Z) J).functor = ellSheaf J :=
  rfl

/-- The inverse functor of `yonedaVI J` is `canonicalPrecomp J`. -/
@[simp]
lemma yonedaVI_inverse (J : GrothendieckTopology C) :
    (yonedaVI (C := C) (Z := Z) J).inverse = canonicalPrecomp J :=
  rfl

end YonedaVI

/-! ## 5. Proposition 9.5 (SGA4 IV Remarque 1.3) -/

section CanonicalSelfEquivalence

private noncomputable def restrictedToposSheafifyAdj {Z : Type u'} [Category.{u} Z]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    sheafToPresheaf (Sheaf.canonicalTopology Z) (Type u) ⋙ toposSheafify e ⊣
      (Sheaf.canonicalTopology Z).yoneda :=
  let J := Sheaf.canonicalTopology Z
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F z =>
        { toFun := fun g =>
            ⟨((toposSheafifyAdj e).homEquiv F.obj z g) ≫
              J.yonedaCompSheafToPresheaf.inv.app z⟩
          invFun := fun k =>
            ((toposSheafifyAdj e).homEquiv F.obj z).symm
              (k.hom ≫ J.yonedaCompSheafToPresheaf.hom.app z)
          left_inv := fun g => by
            dsimp only
            rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Equiv.symm_apply_apply]
          right_inv := fun k => by
            apply Sheaf.hom_ext
            dsimp only
            rw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id_app]
            exact Category.comp_id _ }
      homEquiv_naturality_left_symm := fun f g => by
        change ((toposSheafifyAdj e).homEquiv _ _).symm
            ((f.hom ≫ g.hom) ≫ J.yonedaCompSheafToPresheaf.hom.app _) =
          (toposSheafify e).map f.hom ≫
            ((toposSheafifyAdj e).homEquiv _ _).symm
              (g.hom ≫ J.yonedaCompSheafToPresheaf.hom.app _)
        rw [Category.assoc, (toposSheafifyAdj e).homEquiv_naturality_left_symm]
      homEquiv_naturality_right := fun g k => by
        apply Sheaf.hom_ext
        change ((toposSheafifyAdj e).homEquiv _ _ (g ≫ k)) ≫
            J.yonedaCompSheafToPresheaf.inv.app _ =
          (((toposSheafifyAdj e).homEquiv _ _ g) ≫ J.yonedaCompSheafToPresheaf.inv.app _) ≫
            (J.yoneda.map k).hom
        rw [(toposSheafifyAdj e).homEquiv_naturality_right, Category.assoc]
        congr 1 }

/-- For any Grothendieck topos `Z` presented by `e : Z ≌ Sheaf K (Type u)`, the forward functor
of `canonicalTopologyEquiv e` is naturally isomorphic to the canonical Yoneda functor
`(Sheaf.canonicalTopology Z).yoneda : Z ⥤ Sheaf (Sheaf.canonicalTopology Z) (Type u)`. -/
noncomputable def canonicalTopologyEquiv_functor_iso_yoneda {Z : Type u'} [Category.{u} Z]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    (canonicalTopologyEquiv e).functor ≅ (Sheaf.canonicalTopology Z).yoneda :=
  let adj0 : (canonicalTopologyEquiv e).inverse ⊣ (canonicalTopologyEquiv e).functor :=
    (canonicalTopologyEquiv e).symm.toAdjunction
  let adj1 : sheafToPresheaf (Sheaf.canonicalTopology Z) (Type u) ⋙ toposSheafify e ⊣
      (canonicalTopologyEquiv e).functor :=
    adj0.ofNatIsoLeft (canonicalTopologyEquiv_inverse_iso e)
  Adjunction.rightAdjointUniq adj1 (restrictedToposSheafifyAdj e)

/-- **Proposition 9.5 (SGA4 IV Remarque 1.3, explicit equivalence).** For any
Grothendieck topos `Z` presented by `e : Z ≌ Sheaf K (Type u)`, the canonical functor
`ε = (Sheaf.canonicalTopology Z).yoneda : Z ⥤ Sheaf (Sheaf.canonicalTopology Z) (Type u)` and
the restriction of `toposSheafify e` to canonical sheaves establish an equivalence of categories
`Z ≌ Sheaf (Sheaf.canonicalTopology Z) (Type u)`. -/
@[expose]
noncomputable def toposSelfSheafEquiv {Z : Type u'} [Category.{u} Z]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    Z ≌ Sheaf (Sheaf.canonicalTopology Z) (Type u) :=
  let J := Sheaf.canonicalTopology Z
  let α : (canonicalTopologyEquiv e).functor ≅ J.yoneda :=
    canonicalTopologyEquiv_functor_iso_yoneda e
  let β : (canonicalTopologyEquiv e).inverse ≅ sheafToPresheaf J (Type u) ⋙ toposSheafify e :=
    canonicalTopologyEquiv_inverse_iso e
  CategoryTheory.Equivalence.mk J.yoneda (sheafToPresheaf J (Type u) ⋙ toposSheafify e)
    ((canonicalTopologyEquiv e).unitIso ≪≫ Functor.isoWhiskerRight α _ ≪≫
      Functor.isoWhiskerLeft J.yoneda β)
    (Functor.isoWhiskerRight β.symm _ ≪≫
      Functor.isoWhiskerLeft (canonicalTopologyEquiv e).inverse α.symm ≪≫
      (canonicalTopologyEquiv e).counitIso)

/-- The forward functor of `toposSelfSheafEquiv e` is `(Sheaf.canonicalTopology Z).yoneda`. -/
@[simp]
lemma toposSelfSheafEquiv_functor {Z : Type u'} [Category.{u} Z]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    (toposSelfSheafEquiv e).functor = (Sheaf.canonicalTopology Z).yoneda :=
  rfl

/-- The inverse functor of `toposSelfSheafEquiv e` is
`sheafToPresheaf (Sheaf.canonicalTopology Z) (Type u) ⋙ toposSheafify e`. -/
@[simp]
lemma toposSelfSheafEquiv_inverse {Z : Type u'} [Category.{u} Z]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D} (e : Z ≌ Sheaf K (Type u)) :
    (toposSelfSheafEquiv e).inverse =
      sheafToPresheaf (Sheaf.canonicalTopology Z) (Type u) ⋙ toposSheafify e :=
  rfl

/-- **Proposition 9.5 (SGA4 IV Remarque 1.3, presentation-free form).** For any
Grothendieck topos `Z`, the canonical functor
`(Sheaf.canonicalTopology Z).yoneda : Z ⥤ Sheaf (Sheaf.canonicalTopology Z) (Type u)` is an
equivalence of categories. -/
theorem isEquivalence_canonicalYoneda_of_isGrothendieckTopos {Z : Type u'} [Category.{u} Z]
    (hZ : IsGrothendieckTopos Z) :
    ((Sheaf.canonicalTopology Z).yoneda).IsEquivalence := by
  obtain ⟨D, _, K, ⟨e⟩⟩ := hZ
  exact (toposSelfSheafEquiv e).isEquivalence_functor

/-- **Proposition 9.5 (SGA4 IV Remarque 1.3, canonical pretopology form).**
For any Grothendieck topos `Z`, the canonical functor
`(canonicalPretopology Z).toGrothendieck.yoneda :`
`Z ⥤ Sheaf (canonicalPretopology Z).toGrothendieck (Type u)`
is an equivalence of categories. -/
theorem isEquivalence_canonicalPretopologyYoneda_of_isGrothendieckTopos {Z : Type u'}
    [Category.{u} Z] (hZ : IsGrothendieckTopos Z) :
    let _ : HasFiniteLimits Z := isGrothendieckTopos_hasFiniteLimits hZ
    let _ : (canonicalPretopology Z).toGrothendieck.Subcanonical :=
      (canonicalPretopology_toGrothendieck Z).symm ▸
        (inferInstance : (Sheaf.canonicalTopology Z).Subcanonical)
    ((canonicalPretopology Z).toGrothendieck.yoneda).IsEquivalence := by
  let _ : HasFiniteLimits Z := isGrothendieckTopos_hasFiniteLimits hZ
  let hsub : (canonicalPretopology Z).toGrothendieck.Subcanonical :=
    (canonicalPretopology_toGrothendieck Z).symm ▸
      (inferInstance : (Sheaf.canonicalTopology Z).Subcanonical)
  have h : ∀ (J : GrothendieckTopology Z) [J.Subcanonical],
      J = Sheaf.canonicalTopology Z → (J.yoneda).IsEquivalence := by
    rintro J _ rfl
    exact isEquivalence_canonicalYoneda_of_isGrothendieckTopos hZ
  exact @h _ hsub (canonicalPretopology_toGrothendieck Z)

end CanonicalSelfEquivalence

end Papers.arxiv_2312_04716
