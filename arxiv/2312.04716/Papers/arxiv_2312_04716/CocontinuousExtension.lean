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
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Yoneda III: Cocontinuous Extensions from Presheaves

Formalization of Section 5 of Eduardo J. Dubuc,
*From Yoneda to Topoi morphisms*, `arXiv:2312.04716v1`:

1. **Cocontinuous functors out of presheaves**: the predicate `IsCocontinuousFromPresheaves`
   (`PreservesColimitsOfSize.{u, u} G`), the full subcategory `ContFunctor C Z`, the fact that
   every cocontinuous functor `G : (Cᵒᵖ ⥤ Type u) ⥤ Z` is a pointwise left Kan extension of
   `yoneda ⋙ G` along `yoneda`, and full faithfulness of precomposition `yonedaPrecomp`.
2. **The `(Type u)ᵒᵖ` case**: for `p : C ⥤ (Type u)ᵒᵖ`, the functor
   `pHatEns p : (Cᵒᵖ ⥤ Type u) ⥤ (Type u)ᵒᵖ` sending `H ↦ op (H ⟶ unopFunctor p)`, proof that
   `pHatEns p` preserves `u`-small colimits, the natural isomorphism
   `pHatEnsCompYonedaIso p : p ≅ yoneda ⋙ pHatEns p`, and the equivalence
   `ensOpCocontEquiv : (C ⥤ (Type u)ᵒᵖ) ≌ ContFunctor C (Type u)ᵒᵖ`.
3. **General cocomplete category `Z` (Steps 1–6 and Proposition 5.1)**: the contravariant Yoneda
   embedding `contravariantYonedaOp : Z ⥤ (Z ⥤ Type v)ᵒᵖ`, proof that it is fully faithful and
   preserves `u`-small colimits, the functors `pZ`, `pHat`, and `cocontExt`, the comparison
   isomorphism `contravariantYonedaOp_comp_cocontExt_iso : cocontExt p ⋙ contravariantYonedaOp
   ≅ pHat p`, Step 6 compatibility `pHatCompYonedaIso_eq_comp`, cocontinuity of `cocontExt p`
   (for any hom-universe `v`), the extension isomorphism `cocontExtCompYonedaIso`, and the left
   Kan extension characterization `cocontExt_isLeftKanExtension`.
4. **Yoneda III (Lemma 5.2)**: the equivalence `yonedaIII : (C ⥤ Z) ≌ ContFunctor C Z`, the
   adjunction `cocontExtToFunctorAdj`, and colimit preservation
   `preservesColimits_cocontExtToFunctor` for `p ↦ cocontExt p`.

## Main declarations

* `Papers.arxiv_2312_04716.IsCocontinuousFromPresheaves`,
  `Papers.arxiv_2312_04716.ContFunctor`,
  `Papers.arxiv_2312_04716.isLeftKanExtension_self_of_preservesColimits`,
  `Papers.arxiv_2312_04716.yonedaPrecomp`,
  `Papers.arxiv_2312_04716.yonedaPrecomp_fullyFaithful`.
* `Papers.arxiv_2312_04716.unopFunctor`,
  `Papers.arxiv_2312_04716.pHatEns`,
  `Papers.arxiv_2312_04716.preservesColimits_pHatEns`,
  `Papers.arxiv_2312_04716.pHatEnsCompYonedaIso`,
  `Papers.arxiv_2312_04716.ensOpCocontEquiv`.
* `Papers.arxiv_2312_04716.contravariantYonedaOp`,
  `Papers.arxiv_2312_04716.contravariantYonedaOp_fullyFaithful`,
  `Papers.arxiv_2312_04716.preservesColimits_contravariantYonedaOp`,
  `Papers.arxiv_2312_04716.pZ`,
  `Papers.arxiv_2312_04716.pHat`,
  `Papers.arxiv_2312_04716.preservesColimits_pHat`,
  `Papers.arxiv_2312_04716.cocontExt`,
  `Papers.arxiv_2312_04716.cocontExtHomEquiv`,
  `Papers.arxiv_2312_04716.contravariantYonedaOp_comp_cocontExt_iso`,
  `Papers.arxiv_2312_04716.pHatCompYonedaIso_eq_comp`,
  `Papers.arxiv_2312_04716.preservesColimits_cocontExt`,
  `Papers.arxiv_2312_04716.cocontExtCompYonedaIso`,
  `Papers.arxiv_2312_04716.cocontExt_isLeftKanExtension`.
* `Papers.arxiv_2312_04716.cocontExtFunctor`,
  `Papers.arxiv_2312_04716.yonedaIII`,
  `Papers.arxiv_2312_04716.cocontExtToFunctorAdj`,
  `Papers.arxiv_2312_04716.preservesColimits_cocontExtToFunctor`.

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`), Section `\ref{sec_yoneda3}`:
  - `(Type u)ᵒᵖ` case (lines 421–449): `pHatEns`, `preservesColimits_pHatEns`,
    `pHatEnsCompYonedaIso`, `ensOpCocontEquiv`.
  - Steps 1–6 (lines 450–534): `contravariantYonedaOp`, `pZ`, `pHat`, `pHatCompYonedaIso`,
    `cocontExt`, `contravariantYonedaOp_comp_cocontExt_iso`, `pHatCompYonedaIso_eq_comp`,
    `preservesColimits_cocontExt`.
  - Proposition `\label{preyoneda3}` (lines 535–563): `cocontExtCompYonedaIso`,
    `cocontExt_isLeftKanExtension`.
  - Lemma `\label{yoneda3}` (Yoneda III, lines 564–580): `cocontExtFunctor`, `yonedaPrecomp`,
    `yonedaIII`, `preservesColimits_cocontExtToFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v u'

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits Opposite ConcreteCategory

/-! ## 1. Cocontinuous functors out of presheaves -/

/-- A functor `G : (Cᵒᵖ ⥤ Type u) ⥤ Z` is cocontinuous from presheaves if it preserves all
`u`-small colimits (`PreservesColimitsOfSize.{u, u} G`). -/
def IsCocontinuousFromPresheaves {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    (G : (Cᵒᵖ ⥤ Type u) ⥤ Z) : Prop :=
  PreservesColimitsOfSize.{u, u} G

@[simp]
lemma isCocontinuousFromPresheaves_def {C : Type u} [SmallCategory C] {Z : Type u'}
    [Category.{v} Z] (G : (Cᵒᵖ ⥤ Type u) ⥤ Z) :
    IsCocontinuousFromPresheaves G ↔ PreservesColimitsOfSize.{u, u} G :=
  Iff.rfl

/-- The full subcategory of `(Cᵒᵖ ⥤ Type u) ⥤ Z` consisting of functors preserving `u`-small
colimits. -/
abbrev ContFunctor (C : Type u) [SmallCategory C] (Z : Type u') [Category.{v} Z] :=
  ObjectProperty.FullSubcategory (IsCocontinuousFromPresheaves (C := C) (Z := Z))

section CocontinuousFunctors

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]

instance instPreservesColimitsContFunctorObj (G : ContFunctor C Z) :
    PreservesColimitsOfSize.{u, u} G.obj :=
  G.property

/-- Any functor `G : (Cᵒᵖ ⥤ Type u) ⥤ Z` preserving `u`-small colimits is a pointwise left Kan
extension of `yoneda ⋙ G` along `yoneda`. -/
noncomputable def isPointwiseLeftKanExtension_self_of_preservesColimits
    (G : (Cᵒᵖ ⥤ Type u) ⥤ Z) [PreservesColimitsOfSize.{u, u} G] :
    (Functor.LeftExtension.mk G (𝟙 (yoneda ⋙ G))).IsPointwiseLeftKanExtension := by
  intro H
  have hcol := isColimitOfPreserves G (denseAtYoneda H)
  refine (IsColimit.equivOfNatIsoOfIso (Functor.associator _ _ _).symm _ _ ?_).symm hcol
  exact Cocone.ext (Iso.refl _) (fun g => by simp)

/-- Any functor `G : (Cᵒᵖ ⥤ Type u) ⥤ Z` preserving `u`-small colimits is a left Kan extension of
`yoneda ⋙ G` along `yoneda`. -/
theorem isLeftKanExtension_self_of_preservesColimits
    (G : (Cᵒᵖ ⥤ Type u) ⥤ Z) [PreservesColimitsOfSize.{u, u} G] :
    G.IsLeftKanExtension (𝟙 (yoneda ⋙ G)) :=
  (isPointwiseLeftKanExtension_self_of_preservesColimits G).isLeftKanExtension

/-- If `G : (Cᵒᵖ ⥤ Type u) ⥤ Z` preserves `u`-small colimits and `α : p ⟶ yoneda ⋙ G` is an
isomorphism, then `G` is a left Kan extension of `p` along `yoneda` via `α`. -/
theorem isLeftKanExtension_of_iso_preservesColimits {p : C ⥤ Z}
    (G : (Cᵒᵖ ⥤ Type u) ⥤ Z) (α : p ⟶ yoneda ⋙ G) [IsIso α]
    [PreservesColimitsOfSize.{u, u} G] :
    G.IsLeftKanExtension α := by
  have := isLeftKanExtension_self_of_preservesColimits G
  rw [Functor.isLeftKanExtension_iff_of_iso₂ α (𝟙 _) (asIso α) (Iso.refl _) (by simp)]
  exact this

variable (C Z) in
/-- Precomposition with the Yoneda embedding `yoneda : C ⥤ (Cᵒᵖ ⥤ Type u)`, acting on the full
subcategory `ContFunctor C Z` of cocontinuous functors. -/
@[simps]
def yonedaPrecomp : ContFunctor C Z ⥤ (C ⥤ Z) where
  obj G := yoneda ⋙ G.obj
  map β := Functor.whiskerLeft yoneda β.hom

/-- Precomposition with `yoneda` on `ContFunctor C Z` is fully faithful. -/
noncomputable def yonedaPrecomp_fullyFaithful :
    (yonedaPrecomp C Z).FullyFaithful where
  preimage {G₁ G₂} α :=
    have : G₁.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G₁.obj)) :=
      isLeftKanExtension_self_of_preservesColimits G₁.obj
    ObjectProperty.homMk (G₁.obj.descOfIsLeftKanExtension (𝟙 _) G₂.obj α)
  map_preimage {G₁ G₂} α := by
    have : G₁.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G₁.obj)) :=
      isLeftKanExtension_self_of_preservesColimits G₁.obj
    dsimp [yonedaPrecomp]
    simpa using G₁.obj.descOfIsLeftKanExtension_fac (𝟙 (yoneda ⋙ G₁.obj)) G₂.obj α
  preimage_map {G₁ G₂} β := by
    have : G₁.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G₁.obj)) :=
      isLeftKanExtension_self_of_preservesColimits G₁.obj
    apply ObjectProperty.hom_ext
    apply G₁.obj.hom_ext_of_isLeftKanExtension (𝟙 (yoneda ⋙ G₁.obj))
    have hf := G₁.obj.descOfIsLeftKanExtension_fac (𝟙 (yoneda ⋙ G₁.obj)) G₂.obj
      (Functor.whiskerLeft yoneda β.hom)
    simpa [yonedaPrecomp] using hf

instance : (yonedaPrecomp C Z).Full :=
  (yonedaPrecomp_fullyFaithful (C := C) (Z := Z)).full

instance : (yonedaPrecomp C Z).Faithful :=
  (yonedaPrecomp_fullyFaithful (C := C) (Z := Z)).faithful

end CocontinuousFunctors

/-! ## 2. The `(Type u)ᵒᵖ` case -/

section EnsOpCase

variable {C : Type u} [SmallCategory C]

/-- Turn a functor `p : C ⥤ (Type u)ᵒᵖ` into the presheaf `Cᵒᵖ ⥤ Type u` sending `op X` to
`(p.obj X).unop`. -/
def unopFunctor (p : C ⥤ (Type u)ᵒᵖ) : Cᵒᵖ ⥤ Type u :=
  p.leftOp

@[simp]
lemma unopFunctor_obj (p : C ⥤ (Type u)ᵒᵖ) (X : Cᵒᵖ) :
    (unopFunctor p).obj X = (p.obj X.unop).unop :=
  rfl

@[simp]
lemma unopFunctor_map (p : C ⥤ (Type u)ᵒᵖ) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (unopFunctor p).map f = (p.map f.unop).unop :=
  rfl

/-- Contravariant functoriality of `unopFunctor` on natural transformations `α : p ⟶ q`. -/
def unopFunctorMap {p q : C ⥤ (Type u)ᵒᵖ} (α : p ⟶ q) :
    unopFunctor q ⟶ unopFunctor p :=
  α.leftOp

@[simp]
lemma unopFunctorMap_app {p q : C ⥤ (Type u)ᵒᵖ} (α : p ⟶ q) (X : Cᵒᵖ) :
    (unopFunctorMap α).app X = (α.app X.unop).unop :=
  rfl

@[simp]
lemma unopFunctorMap_id (p : C ⥤ (Type u)ᵒᵖ) :
    unopFunctorMap (𝟙 p) = 𝟙 (unopFunctor p) :=
  rfl

@[simp]
lemma unopFunctorMap_comp {p q r : C ⥤ (Type u)ᵒᵖ} (α : p ⟶ q) (β : q ⟶ r) :
    unopFunctorMap (α ≫ β) = unopFunctorMap β ≫ unopFunctorMap α :=
  rfl

/-- The cocontinuous extension `pHatEns p : (Cᵒᵖ ⥤ Type u) ⥤ (Type u)ᵒᵖ` of `p : C ⥤ (Type u)ᵒᵖ`,
sending a presheaf `H` to `op (H ⟶ unopFunctor p)`. -/
@[simps]
def pHatEns (p : C ⥤ (Type u)ᵒᵖ) : (Cᵒᵖ ⥤ Type u) ⥤ (Type u)ᵒᵖ where
  obj H := op (H ⟶ unopFunctor p)
  map α := Quiver.Hom.op (TypeCat.ofHom fun β => α ≫ β)

lemma pHatEns_eq_yoneda_rightOp (p : C ⥤ (Type u)ᵒᵖ) :
    pHatEns p = (yoneda.obj (unopFunctor p)).rightOp :=
  rfl

/-- For every `p : C ⥤ (Type u)ᵒᵖ`, `pHatEns p` preserves `u`-small colimits. -/
instance preservesColimits_pHatEns (p : C ⥤ (Type u)ᵒᵖ) :
    PreservesColimitsOfSize.{u, u} (pHatEns p) := by
  rw [pHatEns_eq_yoneda_rightOp]
  exact Limits.preservesColimitsOfSize_rightOp.{u, u} (yoneda.obj (unopFunctor p))

/-- By Yoneda's lemma (`yonedaEquiv`), `p ≅ yoneda ⋙ pHatEns p` for any `p : C ⥤ (Type u)ᵒᵖ`. -/
def pHatEnsCompYonedaIso (p : C ⥤ (Type u)ᵒᵖ) :
    p ≅ yoneda ⋙ pHatEns p :=
  NatIso.ofComponents
    (fun X => Iso.op (yonedaEquiv (F := unopFunctor p) (X := X)).toIso)
    (fun {X Y} f => Quiver.Hom.unop_inj (by
      ext θ
      change (unopFunctor p).map f.op (yonedaEquiv θ) = yonedaEquiv (yoneda.map f ≫ θ)
      exact yonedaEquiv_naturality θ f))

@[simp]
lemma pHatEnsCompYonedaIso_hom_app (p : C ⥤ (Type u)ᵒᵖ) (X : C) :
    (pHatEnsCompYonedaIso p).hom.app X =
      (TypeCat.ofHom (yonedaEquiv (F := unopFunctor p) (X := X))).op :=
  rfl

@[simp]
lemma pHatEnsCompYonedaIso_inv_app (p : C ⥤ (Type u)ᵒᵖ) (X : C) :
    (pHatEnsCompYonedaIso p).inv.app X =
      (TypeCat.ofHom (yonedaEquiv (F := unopFunctor p) (X := X)).symm).op :=
  rfl

/-- Functorial packaging of `p ↦ pHatEns p` from `C ⥤ (Type u)ᵒᵖ` into `ContFunctor C (Type u)ᵒᵖ`.
-/
@[simps obj]
def pHatEnsFunctor : (C ⥤ (Type u)ᵒᵖ) ⥤ ContFunctor C (Type u)ᵒᵖ where
  obj p := ⟨pHatEns p, preservesColimits_pHatEns p⟩
  map {p q} α := ObjectProperty.homMk
    { app H := Quiver.Hom.op (TypeCat.ofHom fun β => β ≫ unopFunctorMap α)
      naturality {H₁ H₂} f := Quiver.Hom.unop_inj (by
        ext β
        exact (Category.assoc f β (unopFunctorMap α)).symm) }
  map_id p := by
    apply ObjectProperty.hom_ext
    ext H : 2
    apply Quiver.Hom.unop_inj
    ext β
    exact Category.comp_id β
  map_comp {p q r} α β := by
    apply ObjectProperty.hom_ext
    ext H : 2
    apply Quiver.Hom.unop_inj
    ext γ
    exact (Category.assoc γ (unopFunctorMap β) (unopFunctorMap α)).symm

@[simp]
lemma pHatEnsFunctor_map_hom_app {p q : C ⥤ (Type u)ᵒᵖ} (α : p ⟶ q) (H : Cᵒᵖ ⥤ Type u) :
    (pHatEnsFunctor.map α).hom.app H =
      Quiver.Hom.op (TypeCat.ofHom fun β => β ≫ unopFunctorMap α) :=
  rfl

/-- Naturality of `pHatEnsCompYonedaIso` in `p : C ⥤ (Type u)ᵒᵖ`. -/
lemma pHatEnsCompYonedaIso_naturality {p q : C ⥤ (Type u)ᵒᵖ} (α : p ⟶ q) :
    α ≫ (pHatEnsCompYonedaIso q).hom =
      (pHatEnsCompYonedaIso p).hom ≫
        (yonedaPrecomp C (Type u)ᵒᵖ).map (pHatEnsFunctor.map α) := by
  ext X : 2
  apply Quiver.Hom.unop_inj
  ext θ
  exact (yonedaEquiv_comp θ (unopFunctorMap α)).symm

/-- Equivalence between functors `C ⥤ (Type u)ᵒᵖ` and `u`-cocontinuous functors
`(Cᵒᵖ ⥤ Type u) ⥤ (Type u)ᵒᵖ`. -/
noncomputable def ensOpCocontEquiv :
    (C ⥤ (Type u)ᵒᵖ) ≌ ContFunctor C (Type u)ᵒᵖ where
  functor := pHatEnsFunctor
  inverse := yonedaPrecomp C (Type u)ᵒᵖ
  unitIso := NatIso.ofComponents pHatEnsCompYonedaIso
    (fun α => pHatEnsCompYonedaIso_naturality α)
  counitIso := NatIso.ofComponents
    (fun G =>
      have : (pHatEns (yoneda ⋙ G.obj)).IsLeftKanExtension
          (pHatEnsCompYonedaIso (yoneda ⋙ G.obj)).hom :=
        isLeftKanExtension_of_iso_preservesColimits (pHatEns (yoneda ⋙ G.obj))
          (pHatEnsCompYonedaIso (yoneda ⋙ G.obj)).hom
      have : G.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G.obj)) :=
        isLeftKanExtension_self_of_preservesColimits G.obj
      ObjectProperty.isoMk _
        (Functor.leftKanExtensionUnique (pHatEns (yoneda ⋙ G.obj))
          (pHatEnsCompYonedaIso (yoneda ⋙ G.obj)).hom G.obj (𝟙 (yoneda ⋙ G.obj))))
    (fun {G₁ G₂} β => by
      have h1 : (pHatEns (yoneda ⋙ G₁.obj)).IsLeftKanExtension
          (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom :=
        isLeftKanExtension_of_iso_preservesColimits (pHatEns (yoneda ⋙ G₁.obj))
          (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom
      have h2 : (pHatEns (yoneda ⋙ G₂.obj)).IsLeftKanExtension
          (pHatEnsCompYonedaIso (yoneda ⋙ G₂.obj)).hom :=
        isLeftKanExtension_of_iso_preservesColimits (pHatEns (yoneda ⋙ G₂.obj))
          (pHatEnsCompYonedaIso (yoneda ⋙ G₂.obj)).hom
      have hg1 : G₁.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G₁.obj)) :=
        isLeftKanExtension_self_of_preservesColimits G₁.obj
      have hg2 : G₂.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G₂.obj)) :=
        isLeftKanExtension_self_of_preservesColimits G₂.obj
      apply ObjectProperty.hom_ext
      apply (pHatEns (yoneda ⋙ G₁.obj)).hom_ext_of_isLeftKanExtension
        (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom
      have hnat := pHatEnsCompYonedaIso_naturality (Functor.whiskerLeft yoneda β.hom)
      dsimp [yonedaPrecomp] at hnat ⊢
      let m : pHatEns (yoneda ⋙ G₁.obj) ⟶ pHatEns (yoneda ⋙ G₂.obj) :=
        (pHatEnsFunctor.map (yoneda.whiskerLeft β.hom)).hom
      change (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom ≫
          yoneda.whiskerLeft m ≫
          yoneda.whiskerLeft ((pHatEns (yoneda ⋙ G₂.obj)).descOfIsLeftKanExtension
            (pHatEnsCompYonedaIso (yoneda ⋙ G₂.obj)).hom G₂.obj (𝟙 (yoneda ⋙ G₂.obj))) =
        (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom ≫
          yoneda.whiskerLeft ((pHatEns (yoneda ⋙ G₁.obj)).descOfIsLeftKanExtension
            (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom G₁.obj (𝟙 (yoneda ⋙ G₁.obj))) ≫
          yoneda.whiskerLeft β.hom
      have hnat' : yoneda.whiskerLeft β.hom ≫ (pHatEnsCompYonedaIso (yoneda ⋙ G₂.obj)).hom =
          (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom ≫ yoneda.whiskerLeft m := hnat
      have hf2 := Functor.descOfIsLeftKanExtension_fac (pHatEns (yoneda ⋙ G₂.obj))
        (pHatEnsCompYonedaIso (yoneda ⋙ G₂.obj)).hom G₂.obj (𝟙 (yoneda ⋙ G₂.obj))
      have hf1 := Functor.descOfIsLeftKanExtension_fac (pHatEns (yoneda ⋙ G₁.obj))
        (pHatEnsCompYonedaIso (yoneda ⋙ G₁.obj)).hom G₁.obj (𝟙 (yoneda ⋙ G₁.obj))
      rw [← Category.assoc, ← hnat', Category.assoc, hf2, Category.comp_id, ← Category.assoc,
        hf1, Category.id_comp])
  functor_unitIso_comp p := by
    have h1 : (pHatEns (yoneda ⋙ pHatEns p)).IsLeftKanExtension
        (pHatEnsCompYonedaIso (yoneda ⋙ pHatEns p)).hom :=
      isLeftKanExtension_of_iso_preservesColimits (pHatEns (yoneda ⋙ pHatEns p))
        (pHatEnsCompYonedaIso (yoneda ⋙ pHatEns p)).hom
    have h2 : (pHatEns p).IsLeftKanExtension (pHatEnsCompYonedaIso p).hom :=
      isLeftKanExtension_of_iso_preservesColimits (pHatEns p) (pHatEnsCompYonedaIso p).hom
    have hg : (pHatEns p).IsLeftKanExtension (𝟙 (yoneda ⋙ pHatEns p)) :=
      isLeftKanExtension_self_of_preservesColimits (pHatEns p)
    apply ObjectProperty.hom_ext
    apply (pHatEns p).hom_ext_of_isLeftKanExtension (pHatEnsCompYonedaIso p).hom
    have hnat := pHatEnsCompYonedaIso_naturality (pHatEnsCompYonedaIso p).hom
    dsimp [yonedaPrecomp] at hnat ⊢
    let m : pHatEns p ⟶ pHatEns (yoneda ⋙ pHatEns p) :=
      (pHatEnsFunctor.map (pHatEnsCompYonedaIso p).hom).hom
    change (pHatEnsCompYonedaIso p).hom ≫
        yoneda.whiskerLeft m ≫
        yoneda.whiskerLeft ((pHatEns (yoneda ⋙ pHatEns p)).descOfIsLeftKanExtension
          (pHatEnsCompYonedaIso (yoneda ⋙ pHatEns p)).hom (pHatEns p)
          (𝟙 (yoneda ⋙ pHatEns p))) =
      (pHatEnsCompYonedaIso p).hom ≫ yoneda.whiskerLeft (𝟙 (pHatEns p))
    have hnat' : (pHatEnsCompYonedaIso p).hom ≫
          (pHatEnsCompYonedaIso (yoneda ⋙ pHatEns p)).hom =
        (pHatEnsCompYonedaIso p).hom ≫ yoneda.whiskerLeft m := hnat
    have hf := Functor.descOfIsLeftKanExtension_fac (pHatEns (yoneda ⋙ pHatEns p))
      (pHatEnsCompYonedaIso (yoneda ⋙ pHatEns p)).hom (pHatEns p) (𝟙 (yoneda ⋙ pHatEns p))
    rw [← Category.assoc, ← hnat', Category.assoc, hf, Category.comp_id,
      Functor.whiskerLeft_id', Category.comp_id]

end EnsOpCase

/-! ## 3. General cocomplete category `Z` (Steps 1–6 and Proposition 5.1) -/

section ContravariantYoneda

variable {Z : Type u'} [Category.{v} Z]

/-- Dubuc's contravariant Yoneda embedding `l : Z ⥤ (Z ⥤ Type v)ᵒᵖ`, sending `W : Z` to
`op (coyoneda.obj (op W))`. -/
@[simps!]
def contravariantYonedaOp : Z ⥤ (Z ⥤ Type v)ᵒᵖ :=
  coyoneda.rightOp

/-- The contravariant Yoneda embedding `contravariantYonedaOp` is fully faithful. -/
def contravariantYonedaOp_fullyFaithful :
    (contravariantYonedaOp (Z := Z)).FullyFaithful :=
  Coyoneda.fullyFaithful.rightOp

instance : (contravariantYonedaOp (Z := Z)).Full :=
  (contravariantYonedaOp_fullyFaithful (Z := Z)).full

instance : (contravariantYonedaOp (Z := Z)).Faithful :=
  (contravariantYonedaOp_fullyFaithful (Z := Z)).faithful

/-- `contravariantYonedaOp : Z ⥤ (Z ⥤ Type v)ᵒᵖ` preserves `u`-small colimits. -/
instance preservesColimits_contravariantYonedaOp :
    PreservesColimitsOfSize.{u, u} (contravariantYonedaOp (Z := Z)) :=
  Limits.preservesColimitsOfSize_rightOp.{u, u} (@coyoneda Z _)

/-- Evaluation at `z : Z` on `(Z ⥤ Type v)ᵒᵖ`, valued in `(Type v)ᵒᵖ`. -/
@[simps!]
def evalOp (z : Z) : (Z ⥤ Type v)ᵒᵖ ⥤ (Type v)ᵒᵖ :=
  ((evaluation Z (Type v)).obj z).op

lemma contravariantYonedaOp_comp_evalOp (z : Z) :
    contravariantYonedaOp ⋙ evalOp z = (yoneda.obj z).rightOp :=
  rfl

end ContravariantYoneda

section GeneralCocompleteSameUniverse

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]

/-- For `p : C ⥤ Z` and `z : Z`, the functor `pZ p z : C ⥤ (Type u)ᵒᵖ` sending
`X ↦ op (p.obj X ⟶ z)`. -/
@[simps]
def pZ (p : C ⥤ Z) (z : Z) : C ⥤ (Type u)ᵒᵖ where
  obj X := op (p.obj X ⟶ z)
  map f := Quiver.Hom.op (TypeCat.ofHom fun g => p.map f ≫ g)

/-- Step 2 identification: `pZ p z` agrees definitionally with
`p ⋙ contravariantYonedaOp ⋙ evalOp z`. -/
def pZIso (p : C ⥤ Z) (z : Z) :
    pZ p z ≅ p ⋙ contravariantYonedaOp ⋙ evalOp z :=
  Iso.refl _

/-- Functoriality of `unopFunctor (pZ p z)` in `z : Z`: a morphism `g : z₁ ⟶ z₂` induces
`pZMap p g : unopFunctor (pZ p z₁) ⟶ unopFunctor (pZ p z₂)` by post-composition. -/
@[simps]
def pZMap (p : C ⥤ Z) {z₁ z₂ : Z} (g : z₁ ⟶ z₂) :
    unopFunctor (pZ p z₁) ⟶ unopFunctor (pZ p z₂) where
  app _ := TypeCat.ofHom fun f => f ≫ g
  naturality _ _ h := by
    ext f
    exact Category.assoc (p.map h.unop) f g

@[simp]
lemma pZMap_id (p : C ⥤ Z) (z : Z) :
    pZMap p (𝟙 z) = 𝟙 (unopFunctor (pZ p z)) := by
  ext X f
  exact Category.comp_id f

@[simp]
lemma pZMap_comp (p : C ⥤ Z) {z₁ z₂ z₃ : Z} (g : z₁ ⟶ z₂) (h : z₂ ⟶ z₃) :
    pZMap p (g ≫ h) = pZMap p g ≫ pZMap p h := by
  ext X f
  exact (Category.assoc f g h).symm

/-- For `p : C ⥤ Z` and a presheaf `H : Cᵒᵖ ⥤ Type u`, the covariant functor `Z ⥤ Type u` sending
`z ↦ (H ⟶ unopFunctor (pZ p z))`. -/
@[simps]
def pHatObj (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) : Z ⥤ Type u where
  obj z := H ⟶ unopFunctor (pZ p z)
  map g := TypeCat.ofHom fun θ => θ ≫ pZMap p g
  map_id z := by
    ext θ
    simp
  map_comp g h := by
    ext θ
    simp [Category.assoc]

/-- Step 3 functor `pHat p : (Cᵒᵖ ⥤ Type u) ⥤ (Z ⥤ Type u)ᵒᵖ` sending `H` to `op (pHatObj p H)`.
-/
@[simps]
def pHat (p : C ⥤ Z) : (Cᵒᵖ ⥤ Type u) ⥤ (Z ⥤ Type u)ᵒᵖ where
  obj H := op (pHatObj p H)
  map α := Quiver.Hom.op
    { app _ := TypeCat.ofHom fun θ => α ≫ θ
      naturality _ _ g := by
        ext θ
        exact Category.assoc α θ (pZMap p g) }

/-- Evaluation of `pHat p` at `z : Z` equals `pHatEns (pZ p z)`. -/
def pHatCompEvalOpIso (p : C ⥤ Z) (z : Z) :
    pHat p ⋙ evalOp z ≅ pHatEns (pZ p z) :=
  Iso.refl _

/-- Step 3: `pHat p : (Cᵒᵖ ⥤ Type u) ⥤ (Z ⥤ Type u)ᵒᵖ` preserves `u`-small colimits because
`pHatEns (pZ p z)` does and limits in `Z ⥤ Type u` are computed pointwise. -/
instance preservesColimits_pHat (p : C ⥤ Z) :
    PreservesColimitsOfSize.{u, u} (pHat p) := by
  have : PreservesLimitsOfSize.{u, u} (pHat p).leftOp :=
    Limits.preservesLimits_of_evaluation (pHat p).leftOp fun z => by
      have h : (pHat p).leftOp ⋙ (evaluation Z (Type u)).obj z ≅ (pHatEns (pZ p z)).leftOp :=
        NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
      rw [Limits.preservesLimitsOfSize_iff_of_natIso h]
      exact Limits.preservesLimitsOfSize_leftOp.{u, u} (pHatEns (pZ p z))
  exact Limits.preservesColimitsOfSize_of_leftOp (pHat p)

/-- Step 4: natural isomorphism `p ⋙ contravariantYonedaOp ≅ yoneda ⋙ pHat p`, whose evaluation at
`z : Z` recovers `pHatEnsCompYonedaIso (pZ p z)`. -/
def pHatCompYonedaIso (p : C ⥤ Z) :
    p ⋙ contravariantYonedaOp ≅ yoneda ⋙ pHat p :=
  NatIso.ofComponents
    (fun X => Iso.op
      (NatIso.ofComponents
        (fun z => (yonedaEquiv (F := unopFunctor (pZ p z)) (X := X)).toIso)
        (fun {z₁ z₂} g => by
          ext θ
          change (yonedaEquiv θ : p.obj X ⟶ z₁) ≫ g = yonedaEquiv (θ ≫ pZMap p g)
          exact (yonedaEquiv_comp θ (pZMap p g)).symm)))
    (fun {X Y} f => Quiver.Hom.unop_inj (by
      ext z θ
      change (unopFunctor (pZ p z)).map f.op (yonedaEquiv θ) = yonedaEquiv (yoneda.map f ≫ θ)
      exact yonedaEquiv_naturality θ f))

end GeneralCocompleteSameUniverse

section WithColimits

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
  [HasColimitsOfSize.{u, u} Z]

/-- Step 5: the cocontinuous extension `cocontExt p : (Cᵒᵖ ⥤ Type u) ⥤ Z` of `p : C ⥤ Z`, sending
`H` to `colimit ((Functor.Elements.π H).leftOp ⋙ p)`. -/
@[simps]
noncomputable def cocontExt (p : C ⥤ Z) : (Cᵒᵖ ⥤ Type u) ⥤ Z where
  obj H := colimit ((Functor.Elements.π H).leftOp ⋙ p)
  map {H₁ H₂} f := colimit.pre ((Functor.Elements.π H₂).leftOp ⋙ p) f.mapElements.op
  map_id H := by
    apply colimit.hom_ext
    intro e
    change colimit.ι ((NatTrans.mapElements (𝟙 H)).op ⋙ (Functor.Elements.π H).leftOp ⋙ p) e ≫
        colimit.pre ((Functor.Elements.π H).leftOp ⋙ p) (NatTrans.mapElements (𝟙 H)).op =
      colimit.ι ((Functor.Elements.π H).leftOp ⋙ p) e ≫ 𝟙 _
    rw [colimit.ι_pre, Category.comp_id]
    rfl
  map_comp {H₁ H₂ H₃} f g := by
    apply colimit.hom_ext
    intro e
    change colimit.ι ((NatTrans.mapElements (f ≫ g)).op ⋙
        (Functor.Elements.π H₃).leftOp ⋙ p) e ≫
        colimit.pre ((Functor.Elements.π H₃).leftOp ⋙ p) (NatTrans.mapElements (f ≫ g)).op =
      colimit.ι ((NatTrans.mapElements f).op ⋙ (Functor.Elements.π H₂).leftOp ⋙ p) e ≫
        colimit.pre ((Functor.Elements.π H₂).leftOp ⋙ p) (NatTrans.mapElements f).op ≫
        colimit.pre ((Functor.Elements.π H₃).leftOp ⋙ p) (NatTrans.mapElements g).op
    rw [colimit.ι_pre, ← Category.assoc, colimit.ι_pre]
    exact (colimit.ι_pre ((Functor.Elements.π H₃).leftOp ⋙ p) (NatTrans.mapElements g).op
      ((NatTrans.mapElements f).op.obj e)).symm

/-- Canonical cocone inclusion `p.obj e.unop.obj.unop ⟶ (cocontExt p).obj H`. -/
noncomputable def cocontExt_ι (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) (e : H.Elementsᵒᵖ) :
    p.obj e.unop.obj.unop ⟶ (cocontExt p).obj H :=
  colimit.ι ((Functor.Elements.π H).leftOp ⋙ p) e

/-- Extensionality for morphisms out of `(cocontExt p).obj H`. -/
lemma cocontExt_hom_ext (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) {W : Z}
    {f g : (cocontExt p).obj H ⟶ W}
    (h : ∀ e : H.Elementsᵒᵖ, cocontExt_ι p H e ≫ f = cocontExt_ι p H e ≫ g) :
    f = g :=
  colimit.hom_ext h

/-- Cocone compatibility for `cocontExt_ι`. -/
@[reassoc]
lemma cocontExt_ι_w (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) {e₁ e₂ : H.Elementsᵒᵖ} (α : e₁ ⟶ e₂) :
    p.map α.unop.hom.unop ≫ cocontExt_ι p H e₂ = cocontExt_ι p H e₁ :=
  colimit.w ((Functor.Elements.π H).leftOp ⋙ p) α

/-- Universal morphism out of `(cocontExt p).obj H` induced by a cocone on
`(Functor.Elements.π H).leftOp ⋙ p`. -/
noncomputable def cocontExt_desc (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u)
    (c : Cocone ((Functor.Elements.π H).leftOp ⋙ p)) :
    (cocontExt p).obj H ⟶ c.pt :=
  colimit.desc ((Functor.Elements.π H).leftOp ⋙ p) c

@[reassoc (attr := simp)]
lemma cocontExt_ι_desc (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u)
    (c : Cocone ((Functor.Elements.π H).leftOp ⋙ p)) (e : H.Elementsᵒᵖ) :
    cocontExt_ι p H e ≫ cocontExt_desc p H c = c.ι.app e :=
  colimit.ι_desc c e

@[reassoc]
lemma cocontExt_ι_map (p : C ⥤ Z) {H₁ H₂ : Cᵒᵖ ⥤ Type u} (f : H₁ ⟶ H₂) (e : H₁.Elementsᵒᵖ) :
    cocontExt_ι p H₁ e ≫ (cocontExt p).map f = cocontExt_ι p H₂ (f.mapElements.op.obj e) :=
  colimit.ι_pre ((Functor.Elements.π H₂).leftOp ⋙ p) f.mapElements.op e

/-- `cocontExt p : (Cᵒᵖ ⥤ Type u) ⥤ Z` preserves all `u`-small colimits for any target category
`Z` with `u`-small colimits (in arbitrary hom-universe `v`). -/
instance preservesColimits_cocontExt (p : C ⥤ Z) :
    PreservesColimitsOfSize.{u, u} (cocontExt p) where
  preservesColimitsOfShape {J} _ :=
    { preservesColimit := fun {D} =>
        { preserves := fun {c} hc => Nonempty.intro <| by
            let ev (X : Cᵒᵖ) := (evaluation Cᵒᵖ (Type u)).obj X
            have hct : ∀ X : Cᵒᵖ,
                ((D ⋙ ev X).coconeTypesEquiv.symm ((ev X).mapCocone c)).IsColimit :=
              fun X => (Types.isColimit_iff_coconeTypesIsColimit ((ev X).mapCocone c)).1
                ⟨isColimitOfPreserves (ev X) hc⟩
            let eColim (X : Cᵒᵖ) : (D ⋙ ev X).ColimitType ≃ c.pt.obj X :=
              Equiv.ofBijective
                ((D ⋙ ev X).descColimitType
                  ((D ⋙ ev X).coconeTypesEquiv.symm ((ev X).mapCocone c)))
                (hct X).bijective
            have heColim_ι (X : Cᵒᵖ) (j : J) (y : (D.obj j).obj X) :
                eColim X ((D ⋙ ev X).ιColimitType j y) = (c.ι.app j).app X y := by
              dsimp [eColim]
              rfl
            have heColim_symm (X : Cᵒᵖ) (j : J) (y : (D.obj j).obj X) :
                (eColim X).symm ((c.ι.app j).app X y) = (D ⋙ ev X).ιColimitType j y := by
              rw [← heColim_ι X j y, Equiv.symm_apply_apply]
            refine
              { desc := fun s =>
                  let mkCoconeTypes (X : Cᵒᵖ) : (D ⋙ ev X).CoconeTypes.{v} :=
                    { pt := p.obj X.unop ⟶ s.pt
                      ι := fun j y =>
                        cocontExt_ι p (D.obj j) (op ((D.obj j).elementsMk X y)) ≫ s.ι.app j
                      ι_naturality := fun {j₁ j₂} f => by
                        funext y
                        have hmap := cocontExt_ι_map p (D.map f)
                          (op ((D.obj j₁).elementsMk X y))
                        have hw := s.w f
                        dsimp at hw ⊢
                        rw [← hw, ← Category.assoc]
                        exact congrArg (· ≫ s.ι.app j₂) hmap.symm }
                  cocontExt_desc p c.pt
                    { pt := s.pt
                      ι :=
                        { app := fun e =>
                            (D ⋙ ev e.unop.obj).descColimitType (mkCoconeTypes e.unop.obj)
                              ((eColim e.unop.obj).symm e.unop.val)
                          naturality := fun {e₁ e₂} α => by
                            dsimp
                            rw [Category.comp_id]
                            let q := (eColim e₂.unop.obj).symm e₂.unop.val
                            have hq : eColim e₂.unop.obj q = e₂.unop.val :=
                              Equiv.apply_symm_apply _ _
                            obtain ⟨j, y, hqy⟩ := Functor.ιColimitType_jointly_surjective _ q
                            rw [← hqy] at hq
                            have hval₂ : e₂.unop.val = (c.ι.app j).app e₂.unop.obj y := by
                              rw [← hq, heColim_ι]
                            have hval₁ : e₁.unop.val =
                                (c.ι.app j).app e₁.unop.obj ((D.obj j).map α.unop.hom y) := by
                              rw [← α.unop.map_val, hval₂]
                              exact (ConcreteCategory.congr_hom
                                ((c.ι.app j).naturality α.unop.hom) y).symm
                            rw [hval₂, hval₁, heColim_symm, heColim_symm,
                              Functor.descColimitType_ιColimitType_apply,
                              Functor.descColimitType_ιColimitType_apply]
                            dsimp [mkCoconeTypes]
                            let β : (D.obj j).elementsMk e₂.unop.obj y ⟶
                                (D.obj j).elementsMk e₁.unop.obj ((D.obj j).map α.unop.hom y) :=
                              Functor.Elements.homMk α.unop.hom rfl
                            have hw := cocontExt_ι_w p (D.obj j) β.op
                            dsimp [β] at hw
                            rw [← Category.assoc, hw] } }
                fac := fun s j => by
                  apply cocontExt_hom_ext
                  intro e
                  change cocontExt_ι p (D.obj j) e ≫ (cocontExt p).map (c.ι.app j) ≫ _ = _
                  rw [cocontExt_ι_map_assoc]
                  dsimp only [Functor.const_obj_obj]
                  rw [cocontExt_ι_desc]
                  dsimp
                  rw [heColim_symm, Functor.descColimitType_ιColimitType_apply]
                uniq := fun s m hm => by
                  apply cocontExt_hom_ext
                  intro e
                  rw [cocontExt_ι_desc]
                  let q := (eColim e.unop.obj).symm e.unop.val
                  have hq : eColim e.unop.obj q = e.unop.val := Equiv.apply_symm_apply _ _
                  obtain ⟨j, y, hqy⟩ := Functor.ιColimitType_jointly_surjective _ q
                  rw [← hqy] at hq
                  have hval : e.unop.val = (c.ι.app j).app e.unop.obj y := by
                    rw [← hq, heColim_ι]
                  dsimp
                  rw [hval, heColim_symm, Functor.descColimitType_ιColimitType_apply]
                  dsimp
                  rw [← hm j]
                  change cocontExt_ι p c.pt e ≫ m =
                    cocontExt_ι p (D.obj j) (op ((D.obj j).elementsMk e.unop.obj y)) ≫
                      (cocontExt p).map (c.ι.app j) ≫ m
                  rw [cocontExt_ι_map_assoc]
                  congr 2
                  exact congrArg Opposite.op
                    (Functor.Elements.ext _ _ rfl (by simpa using hval)) } } }

/-- Proposition 5.1: for any `p : C ⥤ Z`, `p` is naturally isomorphic
to `yoneda ⋙ cocontExt p`. -/
noncomputable def cocontExtCompYonedaIso (p : C ⥤ Z) :
    p ≅ yoneda ⋙ cocontExt p :=
  NatIso.ofComponents
    (fun X =>
      { hom := cocontExt_ι p (yoneda.obj X) (op ((yoneda.obj X).elementsMk (op X) (𝟙 X)))
        inv := cocontExt_desc p (yoneda.obj X)
          { pt := p.obj X
            ι :=
              { app e := p.map e.unop.val
                naturality {e₁ e₂} α := by
                  dsimp
                  rw [Category.comp_id, ← p.map_comp]
                  have hv : α.unop.hom.unop ≫ e₂.unop.val = e₁.unop.val := α.unop.map_val
                  rw [hv] } }
        hom_inv_id := by
          dsimp
          rw [cocontExt_ι_desc]
          exact p.map_id X
        inv_hom_id := by
          apply cocontExt_hom_ext
          intro e
          dsimp
          rw [cocontExt_ι_desc_assoc, Category.comp_id]
          let α : (yoneda.obj X).elementsMk (op X) (𝟙 X) ⟶ e.unop :=
            Functor.Elements.homMk e.unop.val.op (by simp)
          exact cocontExt_ι_w p (yoneda.obj X) α.op })
    (fun {X Y} f => by
      dsimp
      let α : (yoneda.obj Y).elementsMk (op Y) (𝟙 Y) ⟶
          (yoneda.map f).mapElements.obj ((yoneda.obj X).elementsMk (op X) (𝟙 X)) :=
        Functor.Elements.homMk f.op (by simp)
      have hw := cocontExt_ι_w p (yoneda.obj Y) α.op
      dsimp [α] at hw
      rw [cocontExt_ι_map]
      exact hw)

@[simp]
lemma cocontExtCompYonedaIso_hom_app (p : C ⥤ Z) (X : C) :
    (cocontExtCompYonedaIso p).hom.app X =
      cocontExt_ι p (yoneda.obj X) (op ((yoneda.obj X).elementsMk (op X) (𝟙 X))) :=
  rfl

/-- `cocontExt p` is a left Kan extension of `p` along `yoneda` via
`(cocontExtCompYonedaIso p).hom`. -/
theorem cocontExt_isLeftKanExtension (p : C ⥤ Z) :
    (cocontExt p).IsLeftKanExtension (cocontExtCompYonedaIso p).hom :=
  isLeftKanExtension_of_iso_preservesColimits (cocontExt p) (cocontExtCompYonedaIso p).hom

end WithColimits

section SameUniverseComparison

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
  [HasColimitsOfSize.{u, u} Z]

/-- Canonical bijection between morphisms `(cocontExt p).obj H ⟶ z` in `Z` and natural
transformations `H ⟶ unopFunctor (pZ p z)` in `Cᵒᵖ ⥤ Type u`. -/
noncomputable def cocontExtHomEquiv (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) (z : Z) :
    ((cocontExt p).obj H ⟶ z) ≃ (H ⟶ unopFunctor (pZ p z)) where
  toFun g :=
    { app X := TypeCat.ofHom fun x => cocontExt_ι p H (op (H.elementsMk X x)) ≫ g
      naturality {X Y} f := by
        ext x
        change cocontExt_ι p H (op (H.elementsMk Y (H.map f x))) ≫ g =
          p.map f.unop ≫ cocontExt_ι p H (op (H.elementsMk X x)) ≫ g
        let α : H.elementsMk X x ⟶ H.elementsMk Y (H.map f x) :=
          Functor.Elements.homMk f rfl
        have hw := cocontExt_ι_w p H α.op
        dsimp [α] at hw
        rw [← Category.assoc, hw] }
  invFun θ := cocontExt_desc p H
    { pt := z
      ι :=
        { app e := θ.app e.unop.obj e.unop.val
          naturality {e₁ e₂} α := by
            let t₁ : p.obj e₁.unop.obj.unop ⟶ z := θ.app e₁.unop.obj e₁.unop.val
            let t₂ : p.obj e₂.unop.obj.unop ⟶ z := θ.app e₂.unop.obj e₂.unop.val
            change p.map α.unop.hom.unop ≫ t₂ = t₁ ≫ 𝟙 z
            rw [Category.comp_id]
            have hnat := ConcreteCategory.congr_hom (θ.naturality α.unop.hom) e₂.unop.val
            change (θ.app e₁.unop.obj (H.map α.unop.hom e₂.unop.val) : p.obj _ ⟶ z) =
              p.map α.unop.hom.unop ≫ t₂ at hnat
            rw [α.unop.map_val] at hnat
            exact hnat.symm } }
  left_inv g := by
    apply cocontExt_hom_ext
    intro e
    dsimp only
    rw [cocontExt_ι_desc]
    rfl
  right_inv θ := by
    ext X x
    dsimp only
    change cocontExt_ι p H (op (H.elementsMk X x)) ≫ cocontExt_desc p H _ = _
    rw [cocontExt_ι_desc]
    rfl

lemma cocontExtHomEquiv_apply_app_apply (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) (z : Z)
    (g : (cocontExt p).obj H ⟶ z) (X : Cᵒᵖ) (x : H.obj X) :
    (cocontExtHomEquiv p H z g).app X x =
      cocontExt_ι p H (op (H.elementsMk X x)) ≫ g :=
  rfl

@[simp]
lemma ι_cocontExtHomEquiv_symm (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) (z : Z)
    (θ : H ⟶ unopFunctor (pZ p z)) (e : H.Elementsᵒᵖ) :
    cocontExt_ι p H e ≫ (cocontExtHomEquiv p H z).symm θ =
      θ.app e.unop.obj e.unop.val :=
  cocontExt_ι_desc p H _ e

lemma cocontExtHomEquiv_naturality_right (p : C ⥤ Z) (H : Cᵒᵖ ⥤ Type u) {z₁ z₂ : Z}
    (f : z₁ ⟶ z₂) (g : (cocontExt p).obj H ⟶ z₁) :
    cocontExtHomEquiv p H z₂ (g ≫ f) = cocontExtHomEquiv p H z₁ g ≫ pZMap p f := by
  ext X x
  exact (Category.assoc _ g f).symm

lemma cocontExtHomEquiv_naturality_left (p : C ⥤ Z) {H₁ H₂ : Cᵒᵖ ⥤ Type u} (α : H₁ ⟶ H₂)
    (z : Z) (g : (cocontExt p).obj H₂ ⟶ z) :
    cocontExtHomEquiv p H₁ z ((cocontExt p).map α ≫ g) =
      α ≫ cocontExtHomEquiv p H₂ z g := by
  ext X x
  change cocontExt_ι p H₁ (op (H₁.elementsMk X x)) ≫ (cocontExt p).map α ≫ g =
    cocontExt_ι p H₂ (op (H₂.elementsMk X (α.app X x))) ≫ g
  rw [← Category.assoc, cocontExt_ι_map]
  rfl

/-- Step 5 comparison isomorphism: `cocontExt p ⋙ contravariantYonedaOp ≅ pHat p`. -/
noncomputable def contravariantYonedaOp_comp_cocontExt_iso (p : C ⥤ Z) :
    cocontExt p ⋙ contravariantYonedaOp ≅ pHat p :=
  NatIso.ofComponents
    (fun H => Iso.op
      (NatIso.ofComponents
        (fun z => (cocontExtHomEquiv p H z).symm.toIso)
        (fun {z₁ z₂} f => by
          ext θ
          let θ' : H ⟶ unopFunctor (pZ p z₁) := θ
          apply (cocontExtHomEquiv p H z₂).injective
          change cocontExtHomEquiv p H z₂
              ((cocontExtHomEquiv p H z₂).symm (θ' ≫ pZMap p f)) =
            cocontExtHomEquiv p H z₂ ((cocontExtHomEquiv p H z₁).symm θ' ≫ f)
          rw [Equiv.apply_symm_apply, cocontExtHomEquiv_naturality_right,
            Equiv.apply_symm_apply])))
    (fun {H₁ H₂} α => Quiver.Hom.unop_inj (by
      ext z θ
      let θ' : H₂ ⟶ unopFunctor (pZ p z) := θ
      apply (cocontExtHomEquiv p H₁ z).injective
      change cocontExtHomEquiv p H₁ z
          ((cocontExt p).map α ≫ (cocontExtHomEquiv p H₂ z).symm θ') =
        cocontExtHomEquiv p H₁ z
          ((cocontExtHomEquiv p H₁ z).symm (α ≫ θ'))
      rw [cocontExtHomEquiv_naturality_left, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]))

/-- Step 6 coherence identity (`η'' = η' h ∘ l η̃`): whiskering `cocontExtCompYonedaIso p`
with `contravariantYonedaOp` and composing with `contravariantYonedaOp_comp_cocontExt_iso p`
recovers `pHatCompYonedaIso p`. -/
theorem pHatCompYonedaIso_eq_comp (p : C ⥤ Z) :
    (pHatCompYonedaIso p).hom =
      Functor.whiskerRight (cocontExtCompYonedaIso p).hom contravariantYonedaOp ≫
        Functor.whiskerLeft yoneda (contravariantYonedaOp_comp_cocontExt_iso p).hom := by
  ext X : 2
  apply Quiver.Hom.unop_inj
  ext z θ
  let θ' : yoneda.obj X ⟶ unopFunctor (pZ p z) := θ
  dsimp [pHatCompYonedaIso, contravariantYonedaOp_comp_cocontExt_iso]
  change yonedaEquiv θ' =
    cocontExt_ι p (yoneda.obj X) (op ((yoneda.obj X).elementsMk (op X) (𝟙 X))) ≫
      (cocontExtHomEquiv p (yoneda.obj X) z).symm θ'
  rw [ι_cocontExtHomEquiv_symm]
  rfl

end SameUniverseComparison

/-! ## 4. Lemma 5.2 (Yoneda III) and colimit preservation in `p` -/

section YonedaIII

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
  [HasColimitsOfSize.{u, u} Z]

/-- Natural transformation `cocontExt p ⟶ cocontExt q` induced by `α : p ⟶ q`. -/
noncomputable def cocontExtMap {p q : C ⥤ Z} (α : p ⟶ q) :
    cocontExt p ⟶ cocontExt q where
  app H := cocontExt_desc p H
    { pt := (cocontExt q).obj H
      ι :=
        { app e := α.app e.unop.obj.unop ≫ cocontExt_ι q H e
          naturality {e₁ e₂} f := by
            dsimp
            rw [Category.comp_id, ← Category.assoc, α.naturality, Category.assoc]
            rw [cocontExt_ι_w q H f] } }
  naturality {H₁ H₂} f := by
    apply cocontExt_hom_ext
    intro e
    rw [cocontExt_ι_desc_assoc, cocontExt_ι_map_assoc, cocontExt_ι_desc]
    rw [Category.assoc, cocontExt_ι_map]
    rfl

@[reassoc (attr := simp)]
lemma ι_cocontExtMap_app {p q : C ⥤ Z} (α : p ⟶ q) (H : Cᵒᵖ ⥤ Type u) (e : H.Elementsᵒᵖ) :
    cocontExt_ι p H e ≫ (cocontExtMap α).app H =
      α.app e.unop.obj.unop ≫ cocontExt_ι q H e :=
  cocontExt_ι_desc p H _ e

/-- The cocontinuous extension functor `cocontExtFunctor : (C ⥤ Z) ⥤ ContFunctor C Z`, sending
`p` to `⟨cocontExt p, preservesColimits_cocontExt p⟩`. -/
@[simps obj]
noncomputable def cocontExtFunctor : (C ⥤ Z) ⥤ ContFunctor C Z where
  obj p := ⟨cocontExt p, preservesColimits_cocontExt p⟩
  map α := ObjectProperty.homMk (cocontExtMap α)
  map_id p := by
    apply ObjectProperty.hom_ext
    ext H : 2
    apply cocontExt_hom_ext
    intro e
    simp
  map_comp {p q r} α β := by
    apply ObjectProperty.hom_ext
    ext H : 2
    apply cocontExt_hom_ext
    intro e
    simp [Category.assoc]

@[simp]
lemma cocontExtFunctor_map_hom {p q : C ⥤ Z} (α : p ⟶ q) :
    (cocontExtFunctor.map α).hom = cocontExtMap α :=
  rfl

/-- Naturality of `cocontExtCompYonedaIso` in `p : C ⥤ Z`. -/
lemma cocontExtCompYonedaIso_naturality {p q : C ⥤ Z} (α : p ⟶ q) :
    α ≫ (cocontExtCompYonedaIso q).hom =
      (cocontExtCompYonedaIso p).hom ≫
        (yonedaPrecomp C Z).map (cocontExtFunctor.map α) := by
  ext X
  dsimp [yonedaPrecomp]
  exact (ι_cocontExtMap_app α (yoneda.obj X)
    (op ((yoneda.obj X).elementsMk (op X) (𝟙 X)))).symm

/-- **Lemma 5.2 (Yoneda III).** When `Z` has `u`-small colimits, precomposition with `yoneda`
establishes an equivalence of categories `(C ⥤ Z) ≌ ContFunctor C Z`, with quasi-inverse given
by `cocontExtFunctor`. -/
noncomputable def yonedaIII : (C ⥤ Z) ≌ ContFunctor C Z where
  functor := cocontExtFunctor
  inverse := yonedaPrecomp C Z
  unitIso := NatIso.ofComponents cocontExtCompYonedaIso
    (fun α => cocontExtCompYonedaIso_naturality α)
  counitIso := NatIso.ofComponents
    (fun G =>
      have : (cocontExt (yoneda ⋙ G.obj)).IsLeftKanExtension
          (cocontExtCompYonedaIso (yoneda ⋙ G.obj)).hom :=
        cocontExt_isLeftKanExtension (yoneda ⋙ G.obj)
      have : G.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G.obj)) :=
        isLeftKanExtension_self_of_preservesColimits G.obj
      ObjectProperty.isoMk _
        (Functor.leftKanExtensionUnique (cocontExt (yoneda ⋙ G.obj))
          (cocontExtCompYonedaIso (yoneda ⋙ G.obj)).hom G.obj (𝟙 (yoneda ⋙ G.obj))))
    (fun {G₁ G₂} β => by
      have h1 : (cocontExt (yoneda ⋙ G₁.obj)).IsLeftKanExtension
          (cocontExtCompYonedaIso (yoneda ⋙ G₁.obj)).hom :=
        cocontExt_isLeftKanExtension (yoneda ⋙ G₁.obj)
      have h2 : (cocontExt (yoneda ⋙ G₂.obj)).IsLeftKanExtension
          (cocontExtCompYonedaIso (yoneda ⋙ G₂.obj)).hom :=
        cocontExt_isLeftKanExtension (yoneda ⋙ G₂.obj)
      have hg1 : G₁.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G₁.obj)) :=
        isLeftKanExtension_self_of_preservesColimits G₁.obj
      have hg2 : G₂.obj.IsLeftKanExtension (𝟙 (yoneda ⋙ G₂.obj)) :=
        isLeftKanExtension_self_of_preservesColimits G₂.obj
      apply ObjectProperty.hom_ext
      apply (cocontExt (yoneda ⋙ G₁.obj)).hom_ext_of_isLeftKanExtension
        (cocontExtCompYonedaIso (yoneda ⋙ G₁.obj)).hom
      have hnat := cocontExtCompYonedaIso_naturality (Functor.whiskerLeft yoneda β.hom)
      dsimp [yonedaPrecomp, cocontExtFunctor, ObjectProperty.isoMk, Functor.leftKanExtensionUnique,
        Functor.leftKanExtensionUniqueOfIso] at hnat ⊢
      simp only [Category.id_comp]
      have hf2 := Functor.descOfIsLeftKanExtension_fac (cocontExt (yoneda ⋙ G₂.obj))
        (cocontExtCompYonedaIso (yoneda ⋙ G₂.obj)).hom G₂.obj (𝟙 (yoneda ⋙ G₂.obj))
      have hf1 := Functor.descOfIsLeftKanExtension_fac (cocontExt (yoneda ⋙ G₁.obj))
        (cocontExtCompYonedaIso (yoneda ⋙ G₁.obj)).hom G₁.obj (𝟙 (yoneda ⋙ G₁.obj))
      rw [← Category.assoc, ← hnat, Category.assoc, hf2, Category.comp_id, ← Category.assoc,
        hf1, Category.id_comp])
  functor_unitIso_comp p := by
    have h1 : (cocontExt (yoneda ⋙ cocontExt p)).IsLeftKanExtension
        (cocontExtCompYonedaIso (yoneda ⋙ cocontExt p)).hom :=
      cocontExt_isLeftKanExtension (yoneda ⋙ cocontExt p)
    have h2 : (cocontExt p).IsLeftKanExtension (cocontExtCompYonedaIso p).hom :=
      cocontExt_isLeftKanExtension p
    have hg : (cocontExt p).IsLeftKanExtension (𝟙 (yoneda ⋙ cocontExt p)) :=
      isLeftKanExtension_self_of_preservesColimits (cocontExt p)
    apply ObjectProperty.hom_ext
    apply (cocontExt p).hom_ext_of_isLeftKanExtension (cocontExtCompYonedaIso p).hom
    have hnat := cocontExtCompYonedaIso_naturality (cocontExtCompYonedaIso p).hom
    dsimp [yonedaPrecomp, cocontExtFunctor, ObjectProperty.isoMk, Functor.leftKanExtensionUnique,
      Functor.leftKanExtensionUniqueOfIso] at hnat ⊢
    simp only [Category.id_comp]
    have hf := Functor.descOfIsLeftKanExtension_fac (cocontExt (yoneda ⋙ cocontExt p))
      (cocontExtCompYonedaIso (yoneda ⋙ cocontExt p)).hom (cocontExt p)
      (𝟙 (yoneda ⋙ cocontExt p))
    have hcomp : (cocontExtCompYonedaIso p).hom ≫
        (yoneda.whiskerLeft (cocontExtMap (cocontExtCompYonedaIso p).hom) ≫
          yoneda.whiskerLeft ((cocontExt (yoneda ⋙ cocontExt p)).descOfIsLeftKanExtension
            (cocontExtCompYonedaIso (yoneda ⋙ cocontExt p)).hom (cocontExt p)
            (𝟙 (yoneda ⋙ cocontExt p)))) =
        (cocontExtCompYonedaIso p).hom ≫ 𝟙 (yoneda ⋙ cocontExt p) := by
      rw [← Category.assoc, ← hnat, Category.assoc, hf, Category.comp_id]
    exact hcomp

/-- Adjunction showing that `cocontExtFunctor ⋙ ObjectProperty.ι _` is left adjoint to
precomposition with `yoneda` as a functor `((Cᵒᵖ ⥤ Type u) ⥤ Z) ⥤ (C ⥤ Z)`. -/
noncomputable def cocontExtToFunctorAdj :
    cocontExtFunctor (C := C) (Z := Z) ⋙ ObjectProperty.ι _ ⊣
      (Functor.whiskeringLeft C (Cᵒᵖ ⥤ Type u) Z).obj yoneda :=
  Adjunction.mkOfHomEquiv
    { homEquiv p G :=
        have : (cocontExt p).IsLeftKanExtension (cocontExtCompYonedaIso p).hom :=
          cocontExt_isLeftKanExtension p
        Functor.homEquivOfIsLeftKanExtension (cocontExt p)
          (cocontExtCompYonedaIso p).hom G
      homEquiv_naturality_left_symm {p q G} α β := by
        have hp : (cocontExt p).IsLeftKanExtension (cocontExtCompYonedaIso p).hom :=
          cocontExt_isLeftKanExtension p
        have hq : (cocontExt q).IsLeftKanExtension (cocontExtCompYonedaIso q).hom :=
          cocontExt_isLeftKanExtension q
        apply (cocontExt p).hom_ext_of_isLeftKanExtension (cocontExtCompYonedaIso p).hom
        have hf := Functor.descOfIsLeftKanExtension_fac (cocontExt p)
          (cocontExtCompYonedaIso p).hom G (α ≫ β)
        have hfq := Functor.descOfIsLeftKanExtension_fac (cocontExt q)
          (cocontExtCompYonedaIso q).hom G β
        have hnat := cocontExtCompYonedaIso_naturality α
        dsimp [yonedaPrecomp, cocontExtFunctor] at hnat
        change (cocontExtCompYonedaIso p).hom ≫
            yoneda.whiskerLeft ((cocontExt p).descOfIsLeftKanExtension
              (cocontExtCompYonedaIso p).hom G (α ≫ β)) =
          (cocontExtCompYonedaIso p).hom ≫
            yoneda.whiskerLeft (cocontExtMap α ≫
              (cocontExt q).descOfIsLeftKanExtension (cocontExtCompYonedaIso q).hom G β)
        rw [hf, Functor.whiskerLeft_comp, ← Category.assoc, ← hnat, Category.assoc, hfq]
      homEquiv_naturality_right {p G₁ G₂} β γ := by
        have hp : (cocontExt p).IsLeftKanExtension (cocontExtCompYonedaIso p).hom :=
          cocontExt_isLeftKanExtension p
        let β' : cocontExt p ⟶ G₁ := β
        change (cocontExtCompYonedaIso p).hom ≫ yoneda.whiskerLeft (β' ≫ γ) =
          ((cocontExtCompYonedaIso p).hom ≫ yoneda.whiskerLeft β') ≫ yoneda.whiskerLeft γ
        rw [Functor.whiskerLeft_comp, Category.assoc] }

/-- The functor `p ↦ cocontExt p` preserves all `u`-small colimits as a functor
`(C ⥤ Z) ⥤ ((Cᵒᵖ ⥤ Type u) ⥤ Z)`. -/
theorem preservesColimits_cocontExtToFunctor :
    PreservesColimitsOfSize.{u, u} (cocontExtFunctor (C := C) (Z := Z) ⋙ ObjectProperty.ι _) :=
  (cocontExtToFunctorAdj (C := C) (Z := Z)).leftAdjoint_preservesColimits

end YonedaIII

end Papers.arxiv_2312_04716
