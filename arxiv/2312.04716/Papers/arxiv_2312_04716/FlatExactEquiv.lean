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

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Papers.arxiv_2312_04716.CocontinuousExtension
public import Papers.arxiv_2312_04716.LeftAdjointExtension
public import Papers.arxiv_2312_04716.ToposPrelims
public import Papers.arxiv_2312_04716.YonedaBasics

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Yoneda VII: Flatness and Exactness for Sites with Finite Limits

Formalization of Section 10 (`\label{sec_yoneda7}`, Lemma `\label{yoneda7}`) of Eduardo J. Dubuc,
*From Yoneda to Topoi morphisms*, `arXiv:2312.04716v1`, under standard Lean axioms:

1. **Set-valued case (`Z = Type u`)**: filtered colimits in `Type u` commute with finite limits,
   so filtered colimits of exact `Type u`-valued functors are exact
   (`preservesFiniteLimits_of_isColimit_filtered`); the cocontinuous extension of a representable
   covariant functor `coyoneda.obj (op X)` is naturally isomorphic to evaluation at `op X`
   (`cocontExtCoyonedaIso`), hence exact (`preservesFiniteLimits_cocontExt_coyoneda`); combining
   these with the dual of Yoneda II (`isColimitCoyonedaCocone`) and colimit preservation of
   `cocontExt` in the functor variable (`preservesColimits_cocontExtToFunctor`) proves that every
   exact functor `p : C ⥤ Type u` on a category with finite limits is flat
   (`isFlatFunctor_of_preservesFiniteLimits_type`).
2. **General Grothendieck topos `Z`**: via the covariant hom-functor `pCovZ p z`, the natural
   isomorphisms `cocontExtYonedaCompEvalIso` (`≈₃`) and `cocontExtIsoCompToposSheafify` (`≈₂`),
   and left-exactness of canonical sheafification (`preservesFiniteLimits_toposSheafify`), any
   exact functor `p : C ⥤ Z` into a Grothendieck topos is flat (`yonedaVII_of_equiv`,
   `yonedaVII`, `yonedaVII_of_isGrothendieckTopos`). Conversely, every flat functor is exact
   (`preservesFiniteLimits_of_isFlatFunctor`), yielding the full equivalence
   `isFlatFunctor_iff_preservesFiniteLimits`.
3. **Counterexample and sharp repair for the Step 3 parenthetical**: in the proof of Lemma
   `\label{yoneda7}` (`main.tex`, lines 978–979), Step 3 states parenthetically that the category
   of elements `Γ_p` (`p.Elements`) "has finite colimits" when `C` has finite limits and `p` is
   exact. We exhibit `C = OrderDual ℕ` and `p = (Functor.const (OrderDual ℕ)).obj PUnit`, verify
   that `OrderDual ℕ` has finite limits and `p` preserves finite limits, and prove
   `¬ HasInitial p.Elements` and `¬ HasFiniteColimits p.Elements`, while `IsCofiltered p.Elements`
   still holds. We then prove the sharp repair: `p.Elements` has finite **limits**
   (`hasFiniteLimits_elements`), and any category with finite limits is cofiltered
   (`isCofiltered_of_hasFiniteLimits`).
4. **Nontrivial joint-hypothesis witnesses**: we instantiate all hypotheses jointly on
   `OrderDual ℕ` with the non-constant representable functor
   `coyoneda.obj (op (OrderDual.toDual 1)) : OrderDual ℕ ⥤ Type` and with the Yoneda embedding
   into the presheaf topos `(OrderDual ℕ)ᵒᵖ ⥤ Type`.

## Main declarations

* **Part 1 (Set-valued case)**:
  `Papers.arxiv_2312_04716.preservesFiniteLimits_filtered_colim`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_of_isColimit_filtered`,
  `Papers.arxiv_2312_04716.isFiltered_op_elements`,
  `Papers.arxiv_2312_04716.cocontExtCoyonedaIso`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_cocontExt_coyoneda`,
  `Papers.arxiv_2312_04716.isFlatFunctor_of_preservesFiniteLimits_type`.
* **Part 2 (General Grothendieck topos & Yoneda VII)**:
  `Papers.arxiv_2312_04716.pCovZ`,
  `Papers.arxiv_2312_04716.cocontExtYonedaCompEvalIso`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_cocontExt_comp_yoneda`,
  `Papers.arxiv_2312_04716.cocontExtIsoCompToposSheafify`,
  `Papers.arxiv_2312_04716.yonedaVII_of_equiv`,
  `Papers.arxiv_2312_04716.yonedaVII`,
  `Papers.arxiv_2312_04716.yonedaVII_of_isGrothendieckTopos`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_of_isFlatFunctor`,
  `Papers.arxiv_2312_04716.isFlatFunctor_iff_preservesFiniteLimits`.
* **Part 3 (Step 3 parenthetical counterexample and sharp repair)**:
  `Papers.arxiv_2312_04716.hasFiniteLimits_orderDualNat`,
  `Papers.arxiv_2312_04716.preservesFiniteLimits_constPUnit_orderDualNat`,
  `Papers.arxiv_2312_04716.not_hasInitial_elements_constPUnit_orderDualNat`,
  `Papers.arxiv_2312_04716.not_hasFiniteColimits_elements_constPUnit_orderDualNat`,
  `Papers.arxiv_2312_04716.isCofiltered_elements_constPUnit_orderDualNat`,
  `Papers.arxiv_2312_04716.hasLimitsOfShape_elements`,
  `Papers.arxiv_2312_04716.hasFiniteLimits_elements`,
  `Papers.arxiv_2312_04716.isCofiltered_of_hasFiniteLimits`.
* **Part 4 (Nontrivial joint-hypothesis witnesses)**:
  `Papers.arxiv_2312_04716.yonedaVII_nontrivial_type_witness`,
  `Papers.arxiv_2312_04716.yonedaVII_nontrivial_presheaf_witness`.

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`), Section `\ref{sec_yoneda7}`:
  - Lemma `\label{yoneda7}` (Steps 1–5, `Z = Type u`, lines 964–991):
    `preservesFiniteLimits_filtered_colim`, `preservesFiniteLimits_of_isColimit_filtered`,
    `isFiltered_op_elements`, `cocontExtCoyonedaIso`, `preservesFiniteLimits_cocontExt_coyoneda`,
    `isFlatFunctor_of_preservesFiniteLimits_type`.
  - Lemma `\label{yoneda7}` (general Grothendieck topos `Z`, diagram with `≈₁`–`≈₅`,
    lines 995–1056): `pCovZ`, `cocontExtYonedaCompEvalIso`,
    `preservesFiniteLimits_cocontExt_comp_yoneda`, `cocontExtIsoCompToposSheafify`,
    `yonedaVII_of_equiv`, `yonedaVII`, `yonedaVII_of_isGrothendieckTopos`,
    `preservesFiniteLimits_of_isFlatFunctor`, `isFlatFunctor_iff_preservesFiniteLimits`.

## Formalization Notes

* In the proof of Lemma `\label{yoneda7}` (`arXiv:2312.04716v1`, `main.tex`, lines 978–979),
  Step 3 asserts parenthetically that `Γ_p` has finite colimits when `C` has finite limits and
  `p` is exact. The counterexample `C = OrderDual ℕ`, `p = (Functor.const _).obj PUnit`
  disproves this parenthetical (`not_hasFiniteColimits_elements_constPUnit_orderDualNat`); the
  sharp repair is that `Γ_p` has finite **limits** (`hasFiniteLimits_elements`), which directly
  implies that `Γ_p` is cofiltered (`isCofiltered_of_hasFiniteLimits`).
-/

public section

universe u v w u' u₁ v₁

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 1. Set-valued case (`Z = Type u`) -/

section SetValuedCase

/-- Filtered colimits in `Type u` commute with finite limits, so `colim` over a small filtered
category preserves finite limits. -/
theorem preservesFiniteLimits_filtered_colim {I : Type u} [SmallCategory I] [IsFiltered I] :
    PreservesFiniteLimits (colim (J := I) (C := Type u)) :=
  filtered_colim_preservesFiniteLimits_of_types

/-- A filtered colimit of exact `Type u`-valued functors is exact. -/
theorem preservesFiniteLimits_of_isColimit_filtered {A : Type u₁} [Category.{v₁} A]
    {I : Type u} [SmallCategory I] [IsFiltered I] (F : I ⥤ (A ⥤ Type u))
    (hF : ∀ i : I, PreservesFiniteLimits (F.obj i)) {c : Cocone F} (hc : IsColimit c) :
    PreservesFiniteLimits c.pt := by
  have hflip : PreservesFiniteLimits F.flip := by
    refine ⟨fun J _ _ => Limits.preservesLimitsOfShape_of_evaluation F.flip J fun i => ?_⟩
    have := hF i
    let e : F.obj i ≅ F.flip ⋙ (evaluation I (Type u)).obj i :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp)
    exact Limits.preservesLimitsOfShape_of_natIso e
  have hcolim : PreservesFiniteLimits (colim (J := I) (C := Type u)) :=
    preservesFiniteLimits_filtered_colim
  have hcomp : PreservesFiniteLimits (F.flip ⋙ colim) :=
    Limits.comp_preservesFiniteLimits F.flip (colim (J := I) (C := Type u))
  have hiso₁ : F.flip ⋙ colim ≅ colimit F :=
    NatIso.ofComponents (fun a => (colimitObjIsoColimitCompEvaluation F a).symm) fun {a b} f => by
      apply colimit.hom_ext
      intro i
      dsimp [colim]
      rw [ι_colimMap_assoc]
      change (F.obj i).map f ≫
          colimit.ι (F ⋙ (evaluation A (Type u)).obj b) i ≫
          (colimitObjIsoColimitCompEvaluation F b).inv =
        colimit.ι (F ⋙ (evaluation A (Type u)).obj a) i ≫
          (colimitObjIsoColimitCompEvaluation F a).inv ≫ (colimit F).map f
      rw [colimitObjIsoColimitCompEvaluation_ι_inv,
        colimitObjIsoColimitCompEvaluation_ι_inv_assoc]
      exact (colimit.ι F i).naturality f
  have hiso₂ : c.pt ≅ colimit F := hc.coconePointUniqueUpToIso (colimit.isColimit F)
  exact Limits.preservesFiniteLimits_of_natIso (hiso₁ ≪≫ hiso₂.symm)

/-- If `C` has finite limits and `p : C ⥤ Type u` preserves finite limits, then `p.Elementsᵒᵖ` is
filtered. -/
theorem isFiltered_op_elements {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (p : C ⥤ Type w) [PreservesFiniteLimits p] :
    IsFiltered p.Elementsᵒᵖ := by
  have : IsCofiltered p.Elements := Functor.isCofiltered_elements p
  exact (isFiltered_op_iff_isCofiltered p.Elements).mpr this

/-- The cocontinuous extension of the representable covariant functor `coyoneda.obj (op X)` is
naturally isomorphic to evaluation at `op X`. -/
noncomputable def cocontExtCoyonedaIso {C : Type u} [SmallCategory C] (X : C) :
    cocontExt (coyoneda.obj (op X)) ≅ (evaluation Cᵒᵖ (Type u)).obj (op X) := by
  let α : coyoneda.obj (op X) ≅ yoneda ⋙ (evaluation Cᵒᵖ (Type u)).obj (op X) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  have h₁ : (cocontExt (coyoneda.obj (op X))).IsLeftKanExtension
      (cocontExtCompYonedaIso (coyoneda.obj (op X))).hom :=
    cocontExt_isLeftKanExtension (coyoneda.obj (op X))
  have h₂ : ((evaluation Cᵒᵖ (Type u)).obj (op X)).IsLeftKanExtension α.hom :=
    isLeftKanExtension_of_iso_preservesColimits
      ((evaluation Cᵒᵖ (Type u)).obj (op X)) α.hom
  exact Functor.leftKanExtensionUnique (cocontExt (coyoneda.obj (op X)))
    (cocontExtCompYonedaIso (coyoneda.obj (op X))).hom
    ((evaluation Cᵒᵖ (Type u)).obj (op X)) α.hom

/-- The cocontinuous extension of any representable covariant functor `coyoneda.obj (op X)`
preserves finite limits. -/
theorem preservesFiniteLimits_cocontExt_coyoneda {C : Type u} [SmallCategory C] (X : C) :
    PreservesFiniteLimits (cocontExt (coyoneda.obj (op X))) :=
  Limits.preservesFiniteLimits_of_natIso (cocontExtCoyonedaIso X).symm

/-- Set-valued case of Yoneda VII: if `C` is a small category with finite limits and
`p : C ⥤ Type u` preserves finite limits, then `p` is flat. -/
theorem isFlatFunctor_of_preservesFiniteLimits_type {C : Type u} [SmallCategory C]
    [HasFiniteLimits C] (p : C ⥤ Type u) [PreservesFiniteLimits p] :
    IsFlatFunctor p := by
  rw [isFlatFunctor_iff]
  have hfilt : IsFiltered p.Elementsᵒᵖ := isFiltered_op_elements p
  let E : (C ⥤ Type u) ⥤ ((Cᵒᵖ ⥤ Type u) ⥤ Type u) :=
    cocontExtFunctor (C := C) (Z := Type u) ⋙ ObjectProperty.ι _
  have hpres : PreservesColimitsOfSize.{u, u} E :=
    preservesColimits_cocontExtToFunctor (C := C) (Z := Type u)
  have hcol : IsColimit (E.mapCocone (coyonedaCocone p)) :=
    isColimitOfPreserves E (isColimitCoyonedaCocone p)
  have hobj : ∀ e : p.Elementsᵒᵖ,
      PreservesFiniteLimits ((((Functor.Elements.π p).op ⋙ coyoneda) ⋙ E).obj e) := fun e =>
    preservesFiniteLimits_cocontExt_coyoneda e.unop.obj
  exact preservesFiniteLimits_of_isColimit_filtered
    (((Functor.Elements.π p).op ⋙ coyoneda) ⋙ E) hobj hcol

end SetValuedCase

/-! ## 2. General Grothendieck topos `Z` and Yoneda VII -/

section GeneralToposCase

/-- For `p : C ⥤ Z` and `z : Z`, the covariant set-valued functor `pCovZ p z` sends `X` to
`Hom_Z(z, p(X))`, i.e., `p ⋙ coyoneda.obj (op z)`. -/
@[expose]
def pCovZ {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
    (p : C ⥤ Z) (z : Z) : C ⥤ Type u :=
  p ⋙ coyoneda.obj (op z)

/-- Definitional characterization of `pCovZ`. -/
lemma pCovZ_def {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
    (p : C ⥤ Z) (z : Z) :
    pCovZ p z = p ⋙ coyoneda.obj (op z) :=
  rfl

/-- Object action of `pCovZ`. -/
@[simp]
lemma pCovZ_obj {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
    (p : C ⥤ Z) (z : Z) (X : C) :
    (pCovZ p z).obj X = (z ⟶ p.obj X) :=
  rfl

/-- Morphism action of `pCovZ`. -/
@[simp]
lemma pCovZ_map {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
    (p : C ⥤ Z) (z : Z) {X Y : C} (f : X ⟶ Y) :
    (pCovZ p z).map f = TypeCat.ofHom (fun g : z ⟶ p.obj X => g ≫ p.map f) :=
  rfl

/-- Applied morphism action of `pCovZ`. -/
lemma pCovZ_map_apply {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
    (p : C ⥤ Z) (z : Z) {X Y : C} (f : X ⟶ Y) (g : z ⟶ p.obj X) :
    (pCovZ p z).map f g = g ≫ p.map f :=
  rfl

/-- If `p : C ⥤ Z` preserves finite limits, then so does `pCovZ p z` for every `z : Z`. -/
theorem preservesFiniteLimits_pCovZ {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
    (p : C ⥤ Z) [PreservesFiniteLimits p] (z : Z) :
    PreservesFiniteLimits (pCovZ p z) := by
  rw [pCovZ_def]
  exact Limits.comp_preservesFiniteLimits p (coyoneda.obj (op z))

/-- Natural isomorphism `≈₃`: evaluating `cocontExt (p ⋙ yoneda)` at `op z` is naturally
isomorphic to `cocontExt (p ⋙ coyoneda.obj (op z))`. -/
noncomputable def cocontExtYonedaCompEvalIso {C : Type u} [SmallCategory C]
    {Z : Type u'} [Category.{u} Z] (p : C ⥤ Z) (z : Z) :
    cocontExt (p ⋙ yoneda) ⋙ (evaluation Zᵒᵖ (Type u)).obj (op z) ≅
      cocontExt (p ⋙ coyoneda.obj (op z)) := by
  let ev : (Zᵒᵖ ⥤ Type u) ⥤ Type u := (evaluation Zᵒᵖ (Type u)).obj (op z)
  have hpres₁ : PreservesColimitsOfSize.{u, u} (cocontExt (p ⋙ yoneda)) :=
    preservesColimits_cocontExt (p ⋙ yoneda)
  have hpresComp : PreservesColimitsOfSize.{u, u} (cocontExt (p ⋙ yoneda) ⋙ ev) := inferInstance
  let iso₄ : p ⋙ coyoneda.obj (op z) ≅ (p ⋙ yoneda) ⋙ ev :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  let α : p ⋙ coyoneda.obj (op z) ≅ yoneda ⋙ (cocontExt (p ⋙ yoneda) ⋙ ev) :=
    iso₄ ≪≫ Functor.isoWhiskerRight (cocontExtCompYonedaIso (p ⋙ yoneda)) ev ≪≫
      Functor.associator yoneda (cocontExt (p ⋙ yoneda)) ev
  have h₁ : (cocontExt (p ⋙ yoneda) ⋙ ev).IsLeftKanExtension α.hom :=
    isLeftKanExtension_of_iso_preservesColimits (cocontExt (p ⋙ yoneda) ⋙ ev) α.hom
  have h₂ : (cocontExt (p ⋙ coyoneda.obj (op z))).IsLeftKanExtension
      (cocontExtCompYonedaIso (p ⋙ coyoneda.obj (op z))).hom :=
    cocontExt_isLeftKanExtension (p ⋙ coyoneda.obj (op z))
  exact Functor.leftKanExtensionUnique (cocontExt (p ⋙ yoneda) ⋙ ev) α.hom
    (cocontExt (p ⋙ coyoneda.obj (op z)))
    (cocontExtCompYonedaIso (p ⋙ coyoneda.obj (op z))).hom

/-- If `C` has finite limits and `p : C ⥤ Z` preserves finite limits, then
`cocontExt (p ⋙ yoneda)` preserves finite limits. -/
theorem preservesFiniteLimits_cocontExt_comp_yoneda {C : Type u} [SmallCategory C]
    [HasFiniteLimits C] {Z : Type u'} [Category.{u} Z] (p : C ⥤ Z)
    [PreservesFiniteLimits p] :
    PreservesFiniteLimits (cocontExt (p ⋙ yoneda)) := by
  refine ⟨fun J _ _ => Limits.preservesLimitsOfShape_of_evaluation _ J fun z => ?_⟩
  have hpz : PreservesFiniteLimits (p ⋙ coyoneda.obj z) :=
    Limits.comp_preservesFiniteLimits p (coyoneda.obj z)
  have hflat : PreservesFiniteLimits (cocontExt (p ⋙ coyoneda.obj z)) :=
    (isFlatFunctor_iff _).mp (isFlatFunctor_of_preservesFiniteLimits_type (p ⋙ coyoneda.obj z))
  have hiso : cocontExt (p ⋙ yoneda) ⋙ (evaluation Zᵒᵖ (Type u)).obj z ≅
      cocontExt (p ⋙ coyoneda.obj z) :=
    cocontExtYonedaCompEvalIso p z.unop
  exact Limits.preservesLimitsOfShape_of_natIso hiso.symm

/-- Natural isomorphism `≈₂`: given a site presentation `e : Z ≌ Sheaf K (Type u)`, the
cocontinuous extension `cocontExt p` is naturally isomorphic to
`cocontExt (p ⋙ yoneda) ⋙ toposSheafify e`. -/
noncomputable def cocontExtIsoCompToposSheafify {C : Type u} [SmallCategory C]
    {Z : Type u'} [Category.{u} Z] [HasColimitsOfSize.{u, u} Z]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    (e : Z ≌ Sheaf K (Type u)) (p : C ⥤ Z) :
    cocontExt p ≅ cocontExt (p ⋙ yoneda) ⋙ toposSheafify e := by
  have hpres₁ : PreservesColimitsOfSize.{u, u} (cocontExt (p ⋙ yoneda)) :=
    preservesColimits_cocontExt (p ⋙ yoneda)
  have hpres₂ : PreservesColimitsOfSize.{u, u} (toposSheafify e) :=
    (toposSheafifyAdj e).leftAdjoint_preservesColimits
  have hpresComp : PreservesColimitsOfSize.{u, u} (cocontExt (p ⋙ yoneda) ⋙ toposSheafify e) :=
    inferInstance
  let α : p ≅ yoneda ⋙ (cocontExt (p ⋙ yoneda) ⋙ toposSheafify e) :=
    (Functor.rightUnitor p).symm ≪≫
      Functor.isoWhiskerLeft p (yonedaCompToposSheafifyIso e).symm ≪≫
      (Functor.associator p yoneda (toposSheafify e)).symm ≪≫
      Functor.isoWhiskerRight (cocontExtCompYonedaIso (p ⋙ yoneda)) (toposSheafify e) ≪≫
      Functor.associator yoneda (cocontExt (p ⋙ yoneda)) (toposSheafify e)
  have h₁ : (cocontExt p).IsLeftKanExtension (cocontExtCompYonedaIso p).hom :=
    cocontExt_isLeftKanExtension p
  have h₂ : (cocontExt (p ⋙ yoneda) ⋙ toposSheafify e).IsLeftKanExtension α.hom :=
    isLeftKanExtension_of_iso_preservesColimits
      (cocontExt (p ⋙ yoneda) ⋙ toposSheafify e) α.hom
  exact Functor.leftKanExtensionUnique (cocontExt p) (cocontExtCompYonedaIso p).hom
    (cocontExt (p ⋙ yoneda) ⋙ toposSheafify e) α.hom

/-- **Yoneda VII (site-presentation form).** If `C` is a small category with finite limits,
`e : Z ≌ Sheaf K (Type u)` exhibits `Z` as a Grothendieck topos, and `p : C ⥤ Z` preserves finite
limits, then `p` is flat. -/
theorem yonedaVII_of_equiv {C : Type u} [SmallCategory C] [HasFiniteLimits C]
    {Z : Type u'} [Category.{u} Z] [HasColimitsOfSize.{u, u} Z]
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    (e : Z ≌ Sheaf K (Type u)) (p : C ⥤ Z) [PreservesFiniteLimits p] :
    IsFlatFunctor p := by
  rw [isFlatFunctor_iff]
  have h₁ : PreservesFiniteLimits (cocontExt (p ⋙ yoneda)) :=
    preservesFiniteLimits_cocontExt_comp_yoneda p
  have h₂ : PreservesFiniteLimits (toposSheafify e) :=
    preservesFiniteLimits_toposSheafify e
  have hcomp : PreservesFiniteLimits (cocontExt (p ⋙ yoneda) ⋙ toposSheafify e) :=
    Limits.comp_preservesFiniteLimits (cocontExt (p ⋙ yoneda)) (toposSheafify e)
  exact Limits.preservesFiniteLimits_of_natIso (cocontExtIsoCompToposSheafify e p).symm

/-- **Yoneda VII.** If `C` is a small category with finite limits and `Z` is a Grothendieck topos,
then every exact (`PreservesFiniteLimits`) functor `p : C ⥤ Z` is flat. -/
theorem yonedaVII {C : Type u} [SmallCategory C] [HasFiniteLimits C]
    {Z : Type u'} [Category.{u} Z] [HasColimitsOfSize.{u, u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z) (p : C ⥤ Z) [PreservesFiniteLimits p] :
    IsFlatFunctor p := by
  rw [isGrothendieckTopos_iff] at hZ
  obtain ⟨D, _, K, ⟨e⟩⟩ := hZ
  exact yonedaVII_of_equiv e p

/-- **Yoneda VII (colimit-free signature).** If `C` is a small category with finite limits and
`hZ : CategoryTheory.IsGrothendieckTopos.{u} Z` witnesses that `Z` is a Grothendieck topos,
then every exact (`PreservesFiniteLimits`) functor `p : C ⥤ Z` is flat with respect to the
colimits induced by `hZ`. -/
theorem yonedaVII_of_isGrothendieckTopos {C : Type u} [SmallCategory C] [HasFiniteLimits C]
    {Z : Type u'} [Category.{u} Z] (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z)
    (p : C ⥤ Z) [PreservesFiniteLimits p] :
    let _ : HasColimitsOfSize.{u, u} Z := isGrothendieckTopos_hasColimits hZ
    IsFlatFunctor p :=
  let _ : HasColimitsOfSize.{u, u} Z := isGrothendieckTopos_hasColimits hZ
  yonedaVII hZ p

/-- Every flat functor `p : C ⥤ Z` into a cocomplete category preserves finite limits, since
`p ≅ yoneda ⋙ cocontExt p` and `yoneda` preserves all limits. -/
theorem preservesFiniteLimits_of_isFlatFunctor {C : Type u} [SmallCategory C]
    {Z : Type u'} [Category.{v} Z] [HasColimitsOfSize.{u, u} Z]
    (p : C ⥤ Z) (hp : IsFlatFunctor p) :
    PreservesFiniteLimits p := by
  have hflat : PreservesFiniteLimits (cocontExt p) := (isFlatFunctor_iff p).mp hp
  have hcomp : PreservesFiniteLimits (yoneda ⋙ cocontExt p) :=
    Limits.comp_preservesFiniteLimits yoneda (cocontExt p)
  exact Limits.preservesFiniteLimits_of_natIso (cocontExtCompYonedaIso p).symm

/-- For a small category `C` with finite limits and a Grothendieck topos `Z`, a functor
`p : C ⥤ Z` is flat if and only if it preserves finite limits. -/
theorem isFlatFunctor_iff_preservesFiniteLimits {C : Type u} [SmallCategory C]
    [HasFiniteLimits C] {Z : Type u'} [Category.{u} Z] [HasColimitsOfSize.{u, u} Z]
    (hZ : CategoryTheory.IsGrothendieckTopos.{u} Z) (p : C ⥤ Z) :
    IsFlatFunctor p ↔ PreservesFiniteLimits p :=
  ⟨preservesFiniteLimits_of_isFlatFunctor p, fun _ => yonedaVII hZ p⟩

end GeneralToposCase

/-! ## 3. Counterexample and sharp repair for the Step 3 parenthetical -/

section Step3CounterexampleAndRepair

/-- The opposite of the natural numbers `(OrderDual ℕ)` has a terminal object, namely
`OrderDual.toDual 0`. -/
private theorem hasTerminal_orderDualNat : HasTerminal (OrderDual ℕ) := by
  have : ∀ x : OrderDual ℕ, Unique (x ⟶ OrderDual.toDual (0 : ℕ)) := fun x =>
    ⟨⟨homOfLE (Nat.zero_le (OrderDual.ofDual x))⟩, fun _ => Subsingleton.elim _ _⟩
  exact hasTerminal_of_unique (OrderDual.toDual (0 : ℕ))

/-- Every cospan in `OrderDual ℕ` admits a pullback, given by the maximum of the underlying natural
numbers. -/
private theorem hasPullbacks_orderDualNat : HasPullbacks (OrderDual ℕ) := by
  refine ⟨fun F => ?_⟩
  let m : ℕ := max (OrderDual.ofDual (F.obj WalkingCospan.left))
    (OrderDual.ofDual (F.obj WalkingCospan.right))
  have hleft : OrderDual.ofDual (F.obj WalkingCospan.left) ≤ m := le_max_left _ _
  have hright : OrderDual.ofDual (F.obj WalkingCospan.right) ≤ m := le_max_right _ _
  have h1 : OrderDual.ofDual (F.obj WalkingCospan.one) ≤
      OrderDual.ofDual (F.obj WalkingCospan.left) :=
    leOfHom (F.map WalkingCospan.Hom.inl)
  have hone : OrderDual.ofDual (F.obj WalkingCospan.one) ≤ m := h1.trans hleft
  let cone : Cone F :=
    { pt := OrderDual.toDual m
      π :=
        { app := fun j => match j with
            | WalkingCospan.left => homOfLE hleft
            | WalkingCospan.right => homOfLE hright
            | WalkingCospan.one => homOfLE hone
          naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  refine ⟨⟨cone,
    { lift := fun s =>
        have hl : OrderDual.ofDual (F.obj WalkingCospan.left) ≤ OrderDual.ofDual s.pt :=
          leOfHom (s.π.app WalkingCospan.left)
        have hr : OrderDual.ofDual (F.obj WalkingCospan.right) ≤ OrderDual.ofDual s.pt :=
          leOfHom (s.π.app WalkingCospan.right)
        homOfLE (max_le hl hr)
      fac := fun _ _ => Subsingleton.elim _ _
      uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩

/-- The small category `OrderDual ℕ` has all finite limits. -/
theorem hasFiniteLimits_orderDualNat : HasFiniteLimits (OrderDual ℕ) := by
  have := hasTerminal_orderDualNat
  have := hasPullbacks_orderDualNat
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The constant functor `(Functor.const (OrderDual ℕ)).obj PUnit : OrderDual ℕ ⥤ Type` preserves
all finite limits. -/
theorem preservesFiniteLimits_constPUnit_orderDualNat :
    PreservesFiniteLimits ((Functor.const (OrderDual ℕ)).obj PUnit) := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {t} _ => ⟨?_⟩⟩⟩⟩
  exact
    { lift := fun _ => TypeCat.ofHom fun _ => PUnit.unit
      fac := fun _ _ => by ext; rfl
      uniq := fun _ _ _ => by ext; rfl }

/-- The category of elements of `(Functor.const (OrderDual ℕ)).obj PUnit` has no initial object,
since for every `n : ℕ` there is no morphism `toDual n ⟶ toDual (n + 1)` in `OrderDual ℕ`. -/
theorem not_hasInitial_elements_constPUnit_orderDualNat :
    ¬ HasInitial ((Functor.const (OrderDual ℕ)).obj PUnit).Elements := by
  intro hInit
  let I := ⊥_ ((Functor.const (OrderDual ℕ)).obj PUnit).Elements
  let target : ((Functor.const (OrderDual ℕ)).obj PUnit).Elements :=
    Functor.elementsMk ((Functor.const (OrderDual ℕ)).obj PUnit)
      (OrderDual.toDual (OrderDual.ofDual I.obj + 1)) PUnit.unit
  let f : I ⟶ target := initial.to target
  have hle : OrderDual.ofDual I.obj + 1 ≤ OrderDual.ofDual I.obj := leOfHom f.hom
  omega

/-- Counterexample to the Step 3 parenthetical ("`Γ_p` has finite colimits"): although
`OrderDual ℕ` has finite limits and `p = (Functor.const (OrderDual ℕ)).obj PUnit` preserves finite
limits, `p.Elements` does not have finite colimits. -/
theorem not_hasFiniteColimits_elements_constPUnit_orderDualNat :
    ¬ HasFiniteColimits ((Functor.const (OrderDual ℕ)).obj PUnit).Elements := by
  intro hColim
  exact not_hasInitial_elements_constPUnit_orderDualNat (by infer_instance)

/-- Despite lacking finite colimits, the category of elements of
`(Functor.const (OrderDual ℕ)).obj PUnit` is cofiltered, confirming the main claim of Step 3. -/
theorem isCofiltered_elements_constPUnit_orderDualNat :
    IsCofiltered ((Functor.const (OrderDual ℕ)).obj PUnit).Elements := by
  have := hasFiniteLimits_orderDualNat
  have := preservesFiniteLimits_constPUnit_orderDualNat
  exact Functor.isCofiltered_elements ((Functor.const (OrderDual ℕ)).obj PUnit)

/-- Sharp repair (general shape): if `C` has limits of shape `J` and `p : C ⥤ Type w` preserves
limits of shape `J`, then the category of elements `p.Elements` has limits of shape `J`. -/
theorem hasLimitsOfShape_elements {C : Type u} [Category.{v} C] {J : Type u₁} [Category.{v₁} J]
    [HasLimitsOfShape J C] (p : C ⥤ Type w) [PreservesLimitsOfShape J p] :
    HasLimitsOfShape J p.Elements := by
  refine ⟨fun K => ?_⟩
  let D : J ⥤ C := K ⋙ Functor.Elements.π p
  let t : Cone D := limit.cone D
  let ht : IsLimit t := limit.isLimit D
  let htp : IsLimit (p.mapCone t) := isLimitOfPreserves p ht
  let s : Cone (D ⋙ p) :=
    { pt := PUnit.{w + 1}
      π :=
        { app := fun j => TypeCat.ofHom fun _ => (K.obj j).val
          naturality := fun {j₁ j₂} f => by
            ext _
            exact (K.map f).map_val.symm } }
  let x : p.obj (limit D) := htp.lift s PUnit.unit
  have hx : ∀ j : J, p.map (limit.π D j) x = (K.obj j).val := fun j =>
    ConcreteCategory.congr_hom (htp.fac s j) PUnit.unit
  let cL : Cone K :=
    { pt := p.elementsMk (limit D) x
      π :=
        { app := fun j => Functor.Elements.homMk (limit.π D j) (hx j)
          naturality := fun {j₁ j₂} f => by
            apply Functor.Elements.hom_ext
            simpa [D] using (limit.w D f).symm } }
  refine ⟨⟨cL,
    { lift := fun c =>
        let f : c.pt.obj ⟶ limit D := ht.lift ((Functor.Elements.π p).mapCone c)
        have hf_val : p.map f c.pt.val = x := by
          let g₁ : PUnit.{w + 1} ⟶ p.obj (limit D) := TypeCat.ofHom fun _ => p.map f c.pt.val
          let g₂ : PUnit.{w + 1} ⟶ p.obj (limit D) := htp.lift s
          have hEq : g₁ = g₂ := htp.hom_ext fun j => by
            ext _
            have hfac := ConcreteCategory.congr_hom (htp.fac s j) PUnit.unit
            have hπ : f ≫ limit.π D j = (c.π.app j).hom :=
              ht.fac ((Functor.Elements.π p).mapCone c) j
            calc p.map (limit.π D j) (p.map f c.pt.val)
                = p.map (f ≫ limit.π D j) c.pt.val := by rw [p.map_comp]; rfl
              _ = p.map (c.π.app j).hom c.pt.val := by rw [hπ]
              _ = (K.obj j).val := (c.π.app j).map_val
              _ = (htp.lift s ≫ (p.mapCone t).π.app j) PUnit.unit := hfac.symm
          exact ConcreteCategory.congr_hom hEq PUnit.unit
        Functor.Elements.homMk f hf_val
      fac := fun c j => by
        apply Functor.Elements.hom_ext
        exact ht.fac ((Functor.Elements.π p).mapCone c) j
      uniq := fun c m hm => by
        apply Functor.Elements.hom_ext
        exact ht.uniq ((Functor.Elements.π p).mapCone c) m.hom fun j =>
          congrArg Functor.Elements.Hom.hom (hm j) }⟩⟩

/-- Sharp repair for the Step 3 parenthetical: if `C` has finite limits and `p : C ⥤ Type w`
preserves finite limits, then `p.Elements` has finite **limits**. -/
theorem hasFiniteLimits_elements {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (p : C ⥤ Type w) [PreservesFiniteLimits p] :
    HasFiniteLimits p.Elements :=
  ⟨fun J _ _ => hasLimitsOfShape_elements (J := J) p⟩

/-- Any category with finite limits is cofiltered (completing the repaired Step 3 deduction). -/
theorem isCofiltered_of_hasFiniteLimits (D : Type u) [Category.{v} D] [HasFiniteLimits D] :
    IsCofiltered D where
  nonempty := ⟨⊤_ D⟩
  cone_objs X Y := ⟨X ⨯ Y, prod.fst, prod.snd, trivial⟩
  cone_maps _ _ f g := ⟨equalizer f g, equalizer.ι f g, equalizer.condition f g⟩

end Step3CounterexampleAndRepair

/-! ## 4. Nontrivial joint-hypothesis witnesses -/

section NontrivialWitnesses

/-- Nontrivial joint-hypothesis witness for Yoneda VII in `Type`: on the infinite category
`OrderDual ℕ` with finite limits, the representable functor
`p = coyoneda.obj (op (OrderDual.toDual 1)) : OrderDual ℕ ⥤ Type` is non-constant (nonempty at
`toDual 0` and empty at `toDual 2`), preserves finite limits, and is flat by `yonedaVII`. -/
theorem yonedaVII_nontrivial_type_witness :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : HasFiniteLimits C)
      (p : C ⥤ Type),
      CategoryTheory.IsGrothendieckTopos.{0} Type ∧
      PreservesFiniteLimits p ∧
      IsFlatFunctor p ∧
      (∃ X : C, Nonempty (p.obj X)) ∧
      (∃ Y : C, IsEmpty (p.obj Y)) := by
  have hlim : HasFiniteLimits (OrderDual ℕ) := hasFiniteLimits_orderDualNat
  let p : OrderDual ℕ ⥤ Type := coyoneda.obj (op (OrderDual.toDual (1 : ℕ)))
  have hpres : PreservesFiniteLimits p := inferInstance
  have htop : CategoryTheory.IsGrothendieckTopos.{0} Type := isGrothendieckTopos_type
  have hflat : IsFlatFunctor p := yonedaVII htop p
  refine ⟨OrderDual ℕ, inferInstance,
    ⟨OrderDual.toDual 0, OrderDual.toDual 1, by decide⟩,
    hlim, p, htop, hpres, hflat, ?_, ?_⟩
  · exact ⟨OrderDual.toDual 0, ⟨homOfLE (Nat.zero_le 1)⟩⟩
  · refine ⟨OrderDual.toDual 2, ⟨fun f => ?_⟩⟩
    have hle : 2 ≤ 1 := leOfHom f
    omega

/-- Nontrivial joint-hypothesis witness for Yoneda VII into a non-`Type` Grothendieck topos:
on `C = OrderDual ℕ` and the presheaf topos `Z = (OrderDual ℕ)ᵒᵖ ⥤ Type`, the Yoneda embedding
`yoneda : OrderDual ℕ ⥤ ((OrderDual ℕ)ᵒᵖ ⥤ Type)` preserves finite limits and is flat by
`yonedaVII`. -/
theorem yonedaVII_nontrivial_presheaf_witness :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (_ : HasFiniteLimits C)
      (Z : Type 1) (_ : Category.{0} Z) (_ : HasColimitsOfSize.{0, 0} Z) (p : C ⥤ Z),
      CategoryTheory.IsGrothendieckTopos.{0} Z ∧
      PreservesFiniteLimits p ∧
      IsFlatFunctor p := by
  have hlim : HasFiniteLimits (OrderDual ℕ) := hasFiniteLimits_orderDualNat
  have htop : CategoryTheory.IsGrothendieckTopos.{0} ((OrderDual ℕ)ᵒᵖ ⥤ Type) :=
    isGrothendieckTopos_presheaf
  have hpres : PreservesFiniteLimits (yoneda (C := OrderDual ℕ)) := inferInstance
  have hflat : IsFlatFunctor (yoneda (C := OrderDual ℕ)) := yonedaVII htop yoneda
  exact ⟨OrderDual ℕ, inferInstance,
    ⟨OrderDual.toDual 0, OrderDual.toDual 1, by decide⟩,
    hlim, (OrderDual ℕ)ᵒᵖ ⥤ Type, inferInstance, inferInstance,
    yoneda, htop, hpres, hflat⟩

end NontrivialWitnesses

end Papers.arxiv_2312_04716
