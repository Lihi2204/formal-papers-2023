module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.Monad.Comonadicity

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Categorical Codescent Morphisms and the Janelidze--Tholen Criterion

This module develops categorical codescent and effective codescent morphisms via the coslice
change-of-cobase adjunction `Under.pushout p ⊣ Under.map p`, establishes the opposite-category
duality bridge to slice effective descent (`CategoryTheory.IsEffectiveDescent`), proves the
Janelidze--Tholen characterization of codescent morphisms as couniversal regular monomorphisms,
provides comonadicity criteria for downstream universal-algebraic codescent arguments, and records
a concrete `Type 0` witness clarifying the comonadic versus monadic variance of `Under.pushout`.

## Main declarations
- `Papers.«arxiv-2308.04747».IsCodescentMorphism`, `isCodescentMorphism_def`,
  `isCodescentMorphism_iff`, `isCodescentMorphism_iff_nonempty_fullyFaithful`: codescent morphisms
  via full faithfulness of `Comonad.comparison (Under.mapPushoutAdj p)`.
- `Papers.«arxiv-2308.04747».IsEffectiveCodescentMorphism`, `isEffectiveCodescentMorphism_def`,
  `isEffectiveCodescentMorphism_iff`, `isEffectiveCodescentMorphism_iff_comparison_isEquivalence`,
  `IsEffectiveCodescentMorphism.isCodescentMorphism`: effective codescent morphisms via
  comonadicity of `Under.pushout p` and implication to codescent.
- `Papers.«arxiv-2308.04747».IsCodescentMorphism.reflectsIsomorphisms`,
  `IsEffectiveCodescentMorphism.of_isIso`, `IsEffectiveCodescentMorphism.of_isSplitMono`:
  conservativity of `Under.pushout p` and effective codescent of isomorphisms and split
  monomorphisms.
- `Papers.«arxiv-2308.04747».underOpEquivOverOp`, `underPushoutOpCompIso`,
  `isEffectiveCodescentMorphism_iff_isEffectiveDescent_op`,
  `isCodescentMorphism_iff_over_pullback_op_fullyFaithful`: canonical duality between
  `(Under B)ᵒᵖ` and `Over (Opposite.op B)` identifying (effective) codescent in `C` with
  (effective) descent in `Cᵒᵖ`.
- `Papers.«arxiv-2308.04747».IsCouniversalRegularMono`,
  `isCodescentMorphism_iff_isCouniversalRegularMono`, `IsCodescentMorphism.isRegularMono`,
  `IsCodescentMorphism.mono`, `IsEffectiveCodescentMorphism.isRegularMono`,
  `IsEffectiveCodescentMorphism.mono`: the Janelidze--Tholen equivalence between codescent
  morphisms and couniversal regular monomorphisms.
- `Papers.«arxiv-2308.04747».coalgebraCounitComparison`,
  `isEffectiveCodescentMorphism_of_isCodescentMorphism_of_counit_isIso`,
  `isEffectiveCodescentMorphism_of_reflectsIsomorphisms_of_preservesCosplitEqualizers`:
  coalgebraic counit-isomorphism and Beck cosplit-equalizer criteria for effective codescent.
- `Papers.«arxiv-2308.04747».isEffectiveCodescentMorphism_pempty_to_punit`,
  `not_isRightAdjoint_under_pushout_pempty_to_punit`,
  `not_monadicRightAdjoint_under_pushout_pempty_to_punit`: `Type 0` witness showing
  `PEmpty.elim : PEmpty ⟶ PUnit` is an effective codescent morphism whose cobase-change functor
  `Under.pushout` is comonadic but not a right adjoint (hence not monadic).

## Source correspondence
References `main.tex` (arXiv:2308.04747v1):
- Line 107 (effective codescent morphisms as effective descent morphisms in the dual category) ↔
  `isEffectiveCodescentMorphism_iff_isEffectiveDescent_op`,
  `isCodescentMorphism_iff_over_pullback_op_fullyFaithful`.
- Lines 166–171 (coslice cobase-change adjunction $p_* \dashv p^!$ and (effective) codescent
  morphisms) ↔ `IsCodescentMorphism`, `IsEffectiveCodescentMorphism`,
  `IsEffectiveCodescentMorphism.isCodescentMorphism`.
- Lines 174–176 (Theorem 2.3, Janelidze--Tholen characterization of codescent morphisms as
  couniversal regular monomorphisms) ↔ `IsCouniversalRegularMono`,
  `isCodescentMorphism_iff_isCouniversalRegularMono`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite

namespace Papers.arxiv_2308_04747

section CodescentDefs
universe v u
variable {C : Type u} [Category.{v} C]

private def coalgebraFunctorOfComonadHom {D : Type*} [Category.{v} D] {T₁ T₂ : Comonad D}
    (h : T₁ ⟶ T₂) : T₁.Coalgebra ⥤ T₂.Coalgebra where
  obj A :=
    { A := A.A
      a := A.a ≫ h.app A.A
      counit := by rw [assoc, h.app_ε, A.counit]
      coassoc := by
        rw [assoc, h.app_δ, ← assoc A.a, A.coassoc, assoc, Functor.map_comp, ← assoc _ (h.app _),
          h.toNatTrans.naturality A.a, assoc, assoc] }
  map {A₁ A₂} f :=
    { f := f.f
      h := by
        change (A₁.a ≫ h.app A₁.A) ≫ T₂.map f.f = f.f ≫ A₂.a ≫ h.app A₂.A
        rw [assoc, ← h.toNatTrans.naturality f.f, ← assoc, f.h, assoc] }
  map_id _ := Comonad.Coalgebra.Hom.ext rfl
  map_comp _ _ := Comonad.Coalgebra.Hom.ext rfl

private def coalgebraEquivOfIsoComonads {D : Type*} [Category.{v} D] {T₁ T₂ : Comonad D}
    (e : T₁ ≅ T₂) : T₁.Coalgebra ≌ T₂.Coalgebra where
  functor := coalgebraFunctorOfComonadHom e.hom
  inverse := coalgebraFunctorOfComonadHom e.inv
  unitIso := NatIso.ofComponents
    (fun A ↦
      have hId : e.hom.app A.A ≫ e.inv.app A.A = 𝟙 (T₁.obj A.A) :=
        congrArg (fun φ : T₁ ⟶ T₁ ↦ φ.app A.A) e.hom_inv_id
      { hom :=
          { f := 𝟙 A.A
            h := by
              change A.a ≫ T₁.map (𝟙 A.A) = 𝟙 A.A ≫ (A.a ≫ e.hom.app A.A) ≫ e.inv.app A.A
              rw [T₁.map_id, comp_id, id_comp, assoc, hId, comp_id] }
        inv :=
          { f := 𝟙 A.A
            h := by
              change ((A.a ≫ e.hom.app A.A) ≫ e.inv.app A.A) ≫ T₁.map (𝟙 A.A) = 𝟙 A.A ≫ A.a
              rw [T₁.map_id, comp_id, id_comp, assoc, hId, comp_id] }
        hom_inv_id := Comonad.Coalgebra.Hom.ext (comp_id _)
        inv_hom_id := Comonad.Coalgebra.Hom.ext (comp_id _) })
    (fun _ ↦ Comonad.Coalgebra.Hom.ext ((comp_id _).trans (id_comp _).symm))
  counitIso := NatIso.ofComponents
    (fun A ↦
      have hId : e.inv.app A.A ≫ e.hom.app A.A = 𝟙 (T₂.obj A.A) :=
        congrArg (fun φ : T₂ ⟶ T₂ ↦ φ.app A.A) e.inv_hom_id
      { hom :=
          { f := 𝟙 A.A
            h := by
              change ((A.a ≫ e.inv.app A.A) ≫ e.hom.app A.A) ≫ T₂.map (𝟙 A.A) = 𝟙 A.A ≫ A.a
              rw [T₂.map_id, comp_id, id_comp, assoc, hId, comp_id] }
        inv :=
          { f := 𝟙 A.A
            h := by
              change A.a ≫ T₂.map (𝟙 A.A) = 𝟙 A.A ≫ (A.a ≫ e.inv.app A.A) ≫ e.hom.app A.A
              rw [T₂.map_id, comp_id, id_comp, assoc, hId, comp_id] }
        hom_inv_id := Comonad.Coalgebra.Hom.ext (comp_id _)
        inv_hom_id := Comonad.Coalgebra.Hom.ext (comp_id _) })
    (fun _ ↦ Comonad.Coalgebra.Hom.ext ((comp_id _).trans (id_comp _).symm))
  functor_unitIso_comp _ := Comonad.Coalgebra.Hom.ext (comp_id _)

private noncomputable def comonadIsoOfRightAdjointUniq {D₁ D₂ : Type*} [Category.{v} D₁]
    [Category.{v} D₂] {F : D₁ ⥤ D₂} {G₁ G₂ : D₂ ⥤ D₁} (adj₁ : F ⊣ G₁) (adj₂ : F ⊣ G₂) :
    adj₁.toComonad ≅ adj₂.toComonad :=
  ComonadIso.mk (Functor.isoWhiskerRight (Adjunction.rightAdjointUniq adj₁ adj₂) F)
    (fun X ↦ Adjunction.rightAdjointUniq_hom_app_counit adj₁ adj₂ X)
    (fun X ↦ by
      let α := Adjunction.rightAdjointUniq adj₁ adj₂
      change F.map (α.hom.app X) ≫ F.map (adj₂.unit.app (G₂.obj X)) =
        F.map (adj₁.unit.app (G₁.obj X)) ≫ F.map (α.hom.app (F.obj (G₁.obj X))) ≫
          F.map (G₂.map (F.map (α.hom.app X)))
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp]
      congr 1
      rw [← assoc, Adjunction.unit_rightAdjointUniq_hom_app]
      exact adj₂.unit.naturality (α.hom.app X))

private noncomputable def comonadComparisonCompEquivIso {D₁ D₂ : Type*} [Category.{v} D₁]
    [Category.{v} D₂] {F : D₁ ⥤ D₂} {G₁ G₂ : D₂ ⥤ D₁} (adj₁ : F ⊣ G₁) (adj₂ : F ⊣ G₂) :
    Comonad.comparison adj₁ ⋙
        (coalgebraEquivOfIsoComonads (comonadIsoOfRightAdjointUniq adj₁ adj₂)).functor ≅
      Comonad.comparison adj₂ :=
  NatIso.ofComponents
    (fun X ↦
      have hMapId : F.map (G₂.map (𝟙 (F.obj X))) = 𝟙 (F.obj (G₂.obj (F.obj X))) := by
        rw [G₂.map_id]; exact F.map_id _
      { hom :=
          { f := 𝟙 (F.obj X)
            h := by
              change (F.map (adj₁.unit.app X) ≫
                  F.map ((Adjunction.rightAdjointUniq adj₁ adj₂).hom.app (F.obj X))) ≫
                F.map (G₂.map (𝟙 (F.obj X))) = 𝟙 (F.obj X) ≫ F.map (adj₂.unit.app X)
              rw [hMapId, id_comp, ← F.map_comp, Adjunction.unit_rightAdjointUniq_hom_app]
              exact comp_id _ }
        inv :=
          { f := 𝟙 (F.obj X)
            h := by
              change F.map (adj₂.unit.app X) ≫ F.map (G₂.map (𝟙 (F.obj X))) =
                𝟙 (F.obj X) ≫ F.map (adj₁.unit.app X) ≫
                  F.map ((Adjunction.rightAdjointUniq adj₁ adj₂).hom.app (F.obj X))
              rw [hMapId, id_comp, ← F.map_comp, Adjunction.unit_rightAdjointUniq_hom_app]
              exact comp_id _ }
        hom_inv_id := Comonad.Coalgebra.Hom.ext (comp_id _)
        inv_hom_id := Comonad.Coalgebra.Hom.ext (comp_id _) })
    (fun f ↦ Comonad.Coalgebra.Hom.ext ((comp_id (F.map f)).trans (id_comp (F.map f)).symm))

private lemma mapPushoutAdj_unit_app_right {B E : C} (p : B ⟶ E) [HasPushoutsAlong p]
    (X : Under B) :
    ((Under.mapPushoutAdj p).unit.app X).right = Limits.pushout.inl X.hom p :=
  congrArg CommaMorphism.right (Under.mapPushoutAdj_unit_app p X)

private lemma isPushout_mapPushoutAdj_unit {B E : C} (p : B ⟶ E) [HasPushoutsAlong p]
    (X : Under B) :
    IsPushout X.hom p ((Under.mapPushoutAdj p).unit.app X).right
      ((Under.pushout p).obj X).hom := by
  have h₁ := mapPushoutAdj_unit_app_right p X
  have h₂ : ((Under.pushout p).obj X).hom = Limits.pushout.inr X.hom p := rfl
  exact h₁ ▸ h₂ ▸ IsPushout.of_hasPushout X.hom p

private noncomputable def pushoutObjRightIsoPushout [HasPushouts C] {B E : C} (p : B ⟶ E)
    (X : Under B) :
    ((Under.pushout p).obj X).right ≅ Limits.pushout X.hom p :=
  let sq := isPushout_mapPushoutAdj_unit p X
  { hom := sq.desc (Limits.pushout.inl X.hom p) (Limits.pushout.inr X.hom p)
      Limits.pushout.condition
    inv := Limits.pushout.desc ((Under.mapPushoutAdj p).unit.app X).right
      ((Under.pushout p).obj X).hom sq.w
    hom_inv_id := sq.hom_ext
      (by rw [sq.inl_desc_assoc, Limits.pushout.inl_desc]; exact (comp_id _).symm)
      (by rw [sq.inr_desc_assoc, Limits.pushout.inr_desc]; exact (comp_id _).symm)
    inv_hom_id := Limits.pushout.hom_ext
      (by rw [Limits.pushout.inl_desc_assoc, sq.inl_desc]; exact (comp_id _).symm)
      (by rw [Limits.pushout.inr_desc_assoc, sq.inr_desc]; exact (comp_id _).symm) }

private lemma unit_comp_pushoutObjRightIsoPushout_hom [HasPushouts C] {B E : C} (p : B ⟶ E)
    (X : Under B) :
    ((Under.mapPushoutAdj p).unit.app X).right ≫ (pushoutObjRightIsoPushout p X).hom =
      Limits.pushout.inl X.hom p :=
  (isPushout_mapPushoutAdj_unit p X).inl_desc _ _ _

private lemma hom_comp_pushoutObjRightIsoPushout_hom [HasPushouts C] {B E : C} (p : B ⟶ E)
    (X : Under B) :
    ((Under.pushout p).obj X).hom ≫ (pushoutObjRightIsoPushout p X).hom =
      Limits.pushout.inr X.hom p :=
  (isPushout_mapPushoutAdj_unit p X).inr_desc _ _ _

/-- A morphism `p : B ⟶ E` with pushouts along `p` is a codescent morphism (precomonadic cobase
change) if the comonad comparison functor `Comonad.comparison (Under.mapPushoutAdj p)` is full and
faithful. -/
def IsCodescentMorphism {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] : Prop :=
  (Comonad.comparison (Under.mapPushoutAdj p)).Full ∧
    (Comonad.comparison (Under.mapPushoutAdj p)).Faithful

/-- Explicit unfolding of `IsCodescentMorphism` as conjunction of fullness and faithfulness of
`Comonad.comparison (Under.mapPushoutAdj p)`. -/
lemma isCodescentMorphism_def {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    IsCodescentMorphism p =
      ((Comonad.comparison (Under.mapPushoutAdj p)).Full ∧
        (Comonad.comparison (Under.mapPushoutAdj p)).Faithful) :=
  rfl

/-- Logical characterization of `IsCodescentMorphism` via fullness and faithfulness of the coslice
comonad comparison functor. -/
@[simp, grind =]
lemma isCodescentMorphism_iff {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    IsCodescentMorphism p ↔
      (Comonad.comparison (Under.mapPushoutAdj p)).Full ∧
        (Comonad.comparison (Under.mapPushoutAdj p)).Faithful :=
  Iff.rfl

/-- Equivalence between `IsCodescentMorphism p` and nonemptiness of a `Functor.FullyFaithful`
structure on `Comonad.comparison (Under.mapPushoutAdj p)`. -/
lemma isCodescentMorphism_iff_nonempty_fullyFaithful {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    IsCodescentMorphism p ↔
      Nonempty (Comonad.comparison (Under.mapPushoutAdj p)).FullyFaithful :=
  ⟨fun ⟨_, _⟩ ↦ ⟨Functor.FullyFaithful.ofFullyFaithful _⟩,
    fun ⟨hFF⟩ ↦ ⟨hFF.full, hFF.faithful⟩⟩

/-- A morphism `p : B ⟶ E` with pushouts along `p` is an effective codescent morphism if the
cobase-change functor `Under.pushout p : Under B ⥤ Under E` is a comonadic left adjoint. -/
def IsEffectiveCodescentMorphism {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] : Prop :=
  Nonempty (ComonadicLeftAdjoint (Under.pushout p))

/-- Explicit unfolding of `IsEffectiveCodescentMorphism` as nonemptiness of
`ComonadicLeftAdjoint (Under.pushout p)`. -/
lemma isEffectiveCodescentMorphism_def {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    IsEffectiveCodescentMorphism p = Nonempty (ComonadicLeftAdjoint (Under.pushout p)) :=
  rfl

/-- Logical characterization of `IsEffectiveCodescentMorphism` via comonadicity of
`Under.pushout p`. -/
@[simp, grind =]
lemma isEffectiveCodescentMorphism_iff {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    IsEffectiveCodescentMorphism p ↔ Nonempty (ComonadicLeftAdjoint (Under.pushout p)) :=
  Iff.rfl

/-- A morphism `p : B ⟶ E` is an effective codescent morphism if and only if the comonad comparison
functor associated to the canonical adjunction `Under.mapPushoutAdj p` is an equivalence of
categories. -/
theorem isEffectiveCodescentMorphism_iff_comparison_isEquivalence {B E : C} (p : B ⟶ E)
    [HasPushoutsAlong p] :
    IsEffectiveCodescentMorphism p ↔
      (Comonad.comparison (Under.mapPushoutAdj p)).IsEquivalence := by
  refine ⟨fun ⟨_⟩ ↦ ?_,
    fun hEqv ↦ ⟨{ R := Under.map p, adj := Under.mapPushoutAdj p, eqv := hEqv }⟩⟩
  let adj₁ := comonadicAdjunction (Under.pushout p)
  let adj₂ := Under.mapPushoutAdj p
  let eqv := coalgebraEquivOfIsoComonads (comonadIsoOfRightAdjointUniq adj₁ adj₂)
  have : eqv.functor.IsEquivalence := eqv.isEquivalence_functor
  have : (Comonad.comparison adj₁ ⋙ eqv.functor).IsEquivalence := inferInstance
  exact Functor.isEquivalence_of_iso (comonadComparisonCompEquivIso adj₁ adj₂)

/-- Every effective codescent morphism is a codescent morphism. -/
theorem IsEffectiveCodescentMorphism.isCodescentMorphism {B E : C} {p : B ⟶ E}
    [HasPushoutsAlong p] (hp : IsEffectiveCodescentMorphism p) :
    IsCodescentMorphism p := by
  have : (Comonad.comparison (Under.mapPushoutAdj p)).IsEquivalence :=
    (isEffectiveCodescentMorphism_iff_comparison_isEquivalence p).mp hp
  exact ⟨inferInstance, inferInstance⟩

/-- For any codescent morphism `p : B ⟶ E`, the cobase-change functor `Under.pushout p` is
faithful. -/
theorem IsCodescentMorphism.faithful_pushout {B E : C} {p : B ⟶ E} [HasPushoutsAlong p]
    (hp : IsCodescentMorphism p) : (Under.pushout p).Faithful := by
  obtain ⟨_, _⟩ := hp
  exact Functor.Faithful.of_iso (Comonad.comparisonForget (Under.mapPushoutAdj p))

/-- For any codescent morphism `p : B ⟶ E`, the cobase-change functor `Under.pushout p` reflects
isomorphisms. -/
theorem IsCodescentMorphism.reflectsIsomorphisms {B E : C} {p : B ⟶ E} [HasPushoutsAlong p]
    (hp : IsCodescentMorphism p) : (Under.pushout p).ReflectsIsomorphisms := by
  obtain ⟨_, _⟩ := hp
  exact reflectsIsomorphisms_of_iso (Comonad.comparisonForget (Under.mapPushoutAdj p))

/-- Every isomorphism `p : B ⟶ E` with pushouts along `p` is an effective codescent morphism. -/
theorem IsEffectiveCodescentMorphism.of_isIso {B E : C} (p : B ⟶ E) [HasPushoutsAlong p]
    [IsIso p] : IsEffectiveCodescentMorphism p := by
  let eqvMap : Under E ≌ Under B :=
    CategoryTheory.Equivalence.mk (Under.map p) (Under.map (inv p))
      ((Under.mapId E).symm ≪≫
        Under.mapCongr (𝟙 E) (inv p ≫ p) (IsIso.inv_hom_id p).symm ≪≫ Under.mapComp (inv p) p)
      ((Under.mapComp p (inv p)).symm ≪≫
        Under.mapCongr (p ≫ inv p) (𝟙 B) (IsIso.hom_inv_id p) ≪≫ Under.mapId B)
  have : (Under.map p).IsEquivalence := eqvMap.isEquivalence_functor
  have : (Under.pushout p).IsEquivalence :=
    (Under.mapPushoutAdj p).isEquivalence_left_of_isEquivalence_right
  have : Coreflective (Under.pushout p) := { R := Under.map p, adj := Under.mapPushoutAdj p }
  exact ⟨inferInstance⟩

private def isSplitEqualizerOfNatIso {D₁ D₂ : Type*} [Category.{v} D₁] [Category.{v} D₂]
    {F₁ F₂ : D₁ ⥤ D₂} (e : F₁ ≅ F₂) {X Y : D₁} (f g : X ⟶ Y) {W : D₂} {ι : W ⟶ F₁.obj X}
    (se : IsSplitEqualizer (F₁.map f) (F₁.map g) ι) :
    IsSplitEqualizer (F₂.map f) (F₂.map g) (ι ≫ e.hom.app X) where
  leftRetraction := e.inv.app X ≫ se.leftRetraction
  rightRetraction := e.inv.app Y ≫ se.rightRetraction ≫ e.hom.app X
  condition := by
    rw [assoc, ← e.hom.naturality f, ← assoc, se.condition, assoc, e.hom.naturality g, assoc]
  ι_leftRetraction := by rw [assoc, Iso.hom_inv_id_app_assoc, se.ι_leftRetraction]
  bottom_rightRetraction := by
    rw [← assoc (F₂.map g), e.inv.naturality g, assoc (e.inv.app X),
      se.bottom_rightRetraction_assoc, Iso.inv_hom_id_app]
  top_rightRetraction := by
    rw [← assoc (F₂.map f), e.inv.naturality f, assoc (e.inv.app X),
      se.top_rightRetraction_assoc, assoc]

/-- In a category with pushouts, every split monomorphism `p : B ⟶ E` is an effective codescent
morphism. -/
theorem IsEffectiveCodescentMorphism.of_isSplitMono [HasPushouts C] {B E : C} (p : B ⟶ E)
    [IsSplitMono p] : IsEffectiveCodescentMorphism p := by
  let r : E ⟶ B := retraction p
  have hr : p ≫ r = 𝟙 B := IsSplitMono.id p
  let eMap : Under.map r ⋙ Under.map p ≅ 𝟭 (Under B) :=
    (Under.mapComp p r).symm ≪≫ Under.mapCongr (p ≫ r) (𝟙 B) hr ≪≫ Under.mapId B
  let ePush : Under.pushout p ⋙ Under.pushout r ≅ 𝟭 (Under B) :=
    (conjugateIsoEquiv (Adjunction.id (C := Under B))
      ((Under.mapPushoutAdj p).comp (Under.mapPushoutAdj r))).symm eMap.symm
  have : (Under.pushout p ⋙ Under.pushout r).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso ePush.symm
  have : (Under.pushout p).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_comp (Under.pushout p) (Under.pushout r)
  have hSplit : ∀ {X Y : Under B} (f g : X ⟶ Y) [(Under.pushout p).IsCosplitPair f g],
      HasSplitEqualizer f g := fun {X Y} f g _ ↦ by
    let se₁ := HasSplitEqualizer.isSplitEqualizer ((Under.pushout p).map f)
      ((Under.pushout p).map g)
    exact ⟨⟨_, _, ⟨isSplitEqualizerOfNatIso ePush f g (se₁.map (Under.pushout r))⟩⟩⟩
  have : Comonad.HasEqualizerOfIsCosplitPair (Under.pushout p) :=
    ⟨fun f g _ ↦ by have := hSplit f g; infer_instance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (Under.pushout p) :=
    ⟨fun f g _ ↦ by
      have := hSplit f g
      let se := HasSplitEqualizer.isSplitEqualizer f g
      let seMap := se.map (Under.pushout p)
      exact preservesLimit_of_preserves_limit_cone se.isEqualizer
        ((isLimitMapConeForkEquiv (Under.pushout p) se.condition).symm seMap.isEqualizer)⟩
  exact ⟨Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (Under.mapPushoutAdj p)⟩

end CodescentDefs

section DualityBridge
universe v u
variable {C : Type u} [Category.{v} C]

private lemma full_of_op {D₁ D₂ : Type*} [Category.{v} D₁] [Category.{v} D₂] (G : D₁ ⥤ D₂)
    [h : G.op.Full] : G.Full where
  map_surjective f := ⟨(h.map_surjective f.op).choose.unop,
    Quiver.Hom.op_inj (h.map_surjective f.op).choose_spec⟩

private lemma faithful_of_op {D₁ D₂ : Type*} [Category.{v} D₁] [Category.{v} D₂] (G : D₁ ⥤ D₂)
    [h : G.op.Faithful] : G.Faithful where
  map_injective hfg := Quiver.Hom.op_inj (h.map_injective (congrArg Quiver.Hom.op hfg))

private lemma isEquivalence_of_op {D₁ D₂ : Type*} [Category.{v} D₁] [Category.{v} D₂]
    (G : D₁ ⥤ D₂) [h : G.op.IsEquivalence] : G.IsEquivalence := by
  have : G.Full := full_of_op G
  have : G.Faithful := faithful_of_op G
  have : G.EssSurj := ⟨fun Y ↦
    let ⟨X, ⟨e⟩⟩ := h.essSurj.mem_essImage (op Y)
    ⟨X.unop, ⟨e.unop.symm⟩⟩⟩
  exact {}

private lemma isEquivalence_iff_of_postcomp_equiv {X Y₁ Y₂ : Type*} [Category.{v} X]
    [Category.{v} Y₁] [Category.{v} Y₂] {K₁ : X ⥤ Y₁} {K₂ : X ⥤ Y₂} (eY : Y₁ ≌ Y₂)
    (iso : K₁ ⋙ eY.functor ≅ K₂) : K₁.IsEquivalence ↔ K₂.IsEquivalence := by
  constructor
  · intro _
    have : (K₁ ⋙ eY.functor).IsEquivalence := inferInstance
    exact Functor.isEquivalence_of_iso iso
  · intro _
    have : (K₁ ⋙ eY.functor).IsEquivalence := Functor.isEquivalence_of_iso iso.symm
    have : ((K₁ ⋙ eY.functor) ⋙ eY.inverse).IsEquivalence := inferInstance
    exact Functor.isEquivalence_of_iso
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft K₁ eY.unitIso.symm ≪≫ Functor.rightUnitor K₁)

private lemma full_faithful_iff_of_postcomp_equiv {X Y₁ Y₂ : Type*} [Category.{v} X]
    [Category.{v} Y₁] [Category.{v} Y₂] {K₁ : X ⥤ Y₁} {K₂ : X ⥤ Y₂} (eY : Y₁ ≌ Y₂)
    (iso : K₁ ⋙ eY.functor ≅ K₂) : (K₁.Full ∧ K₁.Faithful) ↔ (K₂.Full ∧ K₂.Faithful) := by
  constructor
  · rintro ⟨_, _⟩
    have : (K₁ ⋙ eY.functor).Full := inferInstance
    have : (K₁ ⋙ eY.functor).Faithful := inferInstance
    exact ⟨Functor.Full.of_iso iso, Functor.Faithful.of_iso iso⟩
  · rintro ⟨_, _⟩
    have : (K₁ ⋙ eY.functor).Full := Functor.Full.of_iso iso.symm
    have : (K₁ ⋙ eY.functor).Faithful := Functor.Faithful.of_iso iso.symm
    exact ⟨Functor.Full.of_comp_faithful K₁ eY.functor, Functor.Faithful.of_comp K₁ eY.functor⟩

private lemma isEquivalence_iff_of_equiv_square {X₁ Y₁ X₂ Y₂ : Type*} [Category.{v} X₁]
    [Category.{v} Y₁] [Category.{v} X₂] [Category.{v} Y₂] {K₁ : X₁ ⥤ Y₁} {K₂ : X₂ ⥤ Y₂}
    (eX : X₁ ≌ X₂) (eY : Y₁ ≌ Y₂) (iso : K₁ ⋙ eY.functor ≅ eX.functor ⋙ K₂) :
    K₁.IsEquivalence ↔ K₂.IsEquivalence := by
  refine (isEquivalence_iff_of_postcomp_equiv eY iso).trans ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : (eX.inverse ⋙ eX.functor ⋙ K₂).IsEquivalence := inferInstance
  exact Functor.isEquivalence_of_iso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eX.counitIso K₂ ≪≫ Functor.leftUnitor K₂)

private lemma full_faithful_iff_of_equiv_square {X₁ Y₁ X₂ Y₂ : Type*} [Category.{v} X₁]
    [Category.{v} Y₁] [Category.{v} X₂] [Category.{v} Y₂] {K₁ : X₁ ⥤ Y₁} {K₂ : X₂ ⥤ Y₂}
    (eX : X₁ ≌ X₂) (eY : Y₁ ≌ Y₂) (iso : K₁ ⋙ eY.functor ≅ eX.functor ⋙ K₂) :
    (K₁.Full ∧ K₁.Faithful) ↔ (K₂.Full ∧ K₂.Faithful) := by
  refine (full_faithful_iff_of_postcomp_equiv eY iso).trans
    ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩⟩
  have : (eX.inverse ⋙ eX.functor ⋙ K₂).Full := inferInstance
  have : (eX.inverse ⋙ eX.functor ⋙ K₂).Faithful := inferInstance
  let iCancel := (Functor.associator eX.inverse eX.functor K₂).symm ≪≫
    Functor.isoWhiskerRight eX.counitIso K₂ ≪≫ Functor.leftUnitor K₂
  exact ⟨Functor.Full.of_iso iCancel, Functor.Faithful.of_iso iCancel⟩

private def opCoalgebraEquivOpMonadAlgebra {D₁ D₂ : Type*} [Category.{v} D₁] [Category.{v} D₂]
    {L : D₁ ⥤ D₂} {R : D₂ ⥤ D₁} (adj : L ⊣ R) :
    (adj.toComonad.Coalgebra)ᵒᵖ ≌ adj.op.toMonad.Algebra where
  functor :=
    { obj A :=
        { A := op A.unop.A
          a := A.unop.a.op
          unit := Quiver.Hom.unop_inj A.unop.counit
          assoc := Quiver.Hom.unop_inj A.unop.coassoc }
      map f := { f := f.unop.f.op, h := Quiver.Hom.unop_inj f.unop.h }
      map_id _ := Monad.Algebra.Hom.ext rfl
      map_comp _ _ := Monad.Algebra.Hom.ext rfl }
  inverse :=
    { obj A := op
        { A := A.A.unop
          a := A.a.unop
          counit := Quiver.Hom.op_inj A.unit
          coassoc := Quiver.Hom.op_inj A.assoc }
      map f := op { f := f.f.unop, h := congrArg Quiver.Hom.unop f.h }
      map_id _ := Quiver.Hom.unop_inj (Comonad.Coalgebra.Hom.ext rfl)
      map_comp _ _ := Quiver.Hom.unop_inj (Comonad.Coalgebra.Hom.ext rfl) }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (comp_id _).trans (id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (comp_id _).trans (id_comp _).symm)
  functor_unitIso_comp _ := Monad.Algebra.Hom.ext (comp_id _)

private def opComonadComparisonCompIso {D₁ D₂ : Type*} [Category.{v} D₁] [Category.{v} D₂]
    {L : D₁ ⥤ D₂} {R : D₂ ⥤ D₁} (adj : L ⊣ R) :
    (Comonad.comparison adj).op ⋙ (opCoalgebraEquivOpMonadAlgebra adj).functor ≅
      Monad.comparison adj.op :=
  NatIso.ofComponents
    (fun X ↦
      { hom :=
          { f := 𝟙 (op (L.obj X.unop))
            h := by
              change (L.map (R.map (𝟙 (L.obj X.unop)))).op ≫ (L.map (adj.unit.app X.unop)).op =
                (L.map (adj.unit.app X.unop)).op ≫ 𝟙 (op (L.obj X.unop))
              rw [R.map_id, L.map_id, op_id, id_comp]
              exact (comp_id _).symm }
        inv :=
          { f := 𝟙 (op (L.obj X.unop))
            h := by
              change (L.map (R.map (𝟙 (L.obj X.unop)))).op ≫ (L.map (adj.unit.app X.unop)).op =
                (L.map (adj.unit.app X.unop)).op ≫ 𝟙 (op (L.obj X.unop))
              rw [R.map_id, L.map_id, op_id, id_comp]
              exact (comp_id _).symm }
        hom_inv_id := Monad.Algebra.Hom.ext (comp_id _)
        inv_hom_id := Monad.Algebra.Hom.ext (comp_id _) })
    (fun _ ↦ Monad.Algebra.Hom.ext ((comp_id _).trans (id_comp _).symm))

private noncomputable def monadIsoOfLeftAdjointUniq {D₁ D₂ : Type*} [Category.{v} D₁]
    [Category.{v} D₂] {F₁ F₂ : D₁ ⥤ D₂} {G : D₂ ⥤ D₁} (adj₁ : F₁ ⊣ G) (adj₂ : F₂ ⊣ G) :
    adj₁.toMonad ≅ adj₂.toMonad :=
  MonadIso.mk (Functor.isoWhiskerRight (Adjunction.leftAdjointUniq adj₁ adj₂) G)
    (fun X ↦ Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ X)
    (fun X ↦ by
      let α := Adjunction.leftAdjointUniq adj₁ adj₂
      have hnat : F₁.map (G.map (α.hom.app X)) ≫ adj₁.counit.app (F₂.obj X) =
          adj₁.counit.app (F₁.obj X) ≫ α.hom.app X :=
        adj₁.counit.naturality (α.hom.app X)
      change G.map (adj₁.counit.app (F₁.obj X)) ≫ G.map (α.hom.app X) =
        (G.map (F₁.map (G.map (α.hom.app X))) ≫ G.map (α.hom.app (G.obj (F₂.obj X)))) ≫
          G.map (adj₂.counit.app (F₂.obj X))
      rw [← G.map_comp, ← G.map_comp, ← G.map_comp, ← hnat, assoc,
        Adjunction.leftAdjointUniq_hom_app_counit])

private noncomputable def monadComparisonCompLeftAdjointUniqIso {D₁ D₂ : Type*} [Category.{v} D₁]
    [Category.{v} D₂] {F₁ F₂ : D₁ ⥤ D₂} {G : D₂ ⥤ D₁} (adj₁ : F₁ ⊣ G) (adj₂ : F₂ ⊣ G) :
    Monad.comparison adj₂ ⋙
        (Monad.algebraEquivOfIsoMonads (monadIsoOfLeftAdjointUniq adj₁ adj₂)).inverse ≅
      Monad.comparison adj₁ :=
  NatIso.ofComponents
    (fun Y ↦
      { hom :=
          { f := 𝟙 (G.obj Y)
            h := by
              change G.map (F₁.map (𝟙 (G.obj Y))) ≫ G.map (adj₁.counit.app Y) =
                (G.map ((Adjunction.leftAdjointUniq adj₁ adj₂).hom.app (G.obj Y)) ≫
                  G.map (adj₂.counit.app Y)) ≫ 𝟙 (G.obj Y)
              rw [F₁.map_id, G.map_id, id_comp, ← G.map_comp,
                Adjunction.leftAdjointUniq_hom_app_counit]
              exact (comp_id _).symm }
        inv :=
          { f := 𝟙 (G.obj Y)
            h := by
              change G.map (F₁.map (𝟙 (G.obj Y))) ≫
                  (G.map ((Adjunction.leftAdjointUniq adj₁ adj₂).hom.app (G.obj Y)) ≫
                    G.map (adj₂.counit.app Y)) =
                G.map (adj₁.counit.app Y) ≫ 𝟙 (G.obj Y)
              rw [F₁.map_id, G.map_id, id_comp, ← G.map_comp,
                Adjunction.leftAdjointUniq_hom_app_counit]
              exact (comp_id _).symm }
        hom_inv_id := Monad.Algebra.Hom.ext (comp_id _)
        inv_hom_id := Monad.Algebra.Hom.ext (comp_id _) })
    (fun _ ↦ Monad.Algebra.Hom.ext ((comp_id _).trans (id_comp _).symm))

private def monadIsoOfNatIsoRight {D₁ D₂ : Type*} [Category.{v} D₁] [Category.{v} D₂]
    {F : D₁ ⥤ D₂} {G₁ G₂ : D₂ ⥤ D₁} (adj : F ⊣ G₁) (e : G₁ ≅ G₂) :
    adj.toMonad ≅ (adj.ofNatIsoRight e).toMonad :=
  MonadIso.mk (Functor.isoWhiskerLeft F e)
    (fun _ ↦ rfl)
    (fun X ↦ by
      have h₁ : G₁.map (adj.counit.app (F.obj X)) ≫ e.hom.app (F.obj X) =
          e.hom.app (F.obj (G₁.obj (F.obj X))) ≫ G₂.map (adj.counit.app (F.obj X)) :=
        e.hom.naturality (adj.counit.app (F.obj X))
      have h₂ : G₁.map (F.map (e.hom.app (F.obj X))) ≫ e.hom.app (F.obj (G₂.obj (F.obj X))) =
          e.hom.app (F.obj (G₁.obj (F.obj X))) ≫ G₂.map (F.map (e.hom.app (F.obj X))) :=
        e.hom.naturality (F.map (e.hom.app (F.obj X)))
      change G₁.map (adj.counit.app (F.obj X)) ≫ e.hom.app (F.obj X) =
        (G₁.map (F.map (e.hom.app (F.obj X))) ≫ e.hom.app (F.obj (G₂.obj (F.obj X)))) ≫
          G₂.map (F.map (e.inv.app (F.obj X)) ≫ adj.counit.app (F.obj X))
      rw [h₁, h₂, assoc, ← G₂.map_comp, ← assoc (F.map (e.hom.app _)), ← F.map_comp,
        e.hom_inv_id_app, F.map_id, id_comp])

private def monadComparisonCompOfNatIsoRightIso {D₁ D₂ : Type*} [Category.{v} D₁]
    [Category.{v} D₂] {F : D₁ ⥤ D₂} {G₁ G₂ : D₂ ⥤ D₁} (adj : F ⊣ G₁) (e : G₁ ≅ G₂) :
    Monad.comparison (adj.ofNatIsoRight e) ⋙
        (Monad.algebraEquivOfIsoMonads (monadIsoOfNatIsoRight adj e)).inverse ≅
      Monad.comparison adj :=
  NatIso.ofComponents
    (fun Y ↦
      { hom :=
          { f := e.inv.app Y
            h := by
              have h₁ : G₁.map (F.map (e.inv.app Y)) ≫ e.hom.app (F.obj (G₁.obj Y)) =
                  e.hom.app (F.obj (G₂.obj Y)) ≫ G₂.map (F.map (e.inv.app Y)) :=
                e.hom.naturality (F.map (e.inv.app Y))
              have h₂ : e.hom.app (F.obj (G₁.obj Y)) ≫ G₂.map (adj.counit.app Y) =
                  G₁.map (adj.counit.app Y) ≫ e.hom.app Y :=
                (e.hom.naturality (adj.counit.app Y)).symm
              change G₁.map (F.map (e.inv.app Y)) ≫ G₁.map (adj.counit.app Y) =
                (e.hom.app (F.obj (G₂.obj Y)) ≫ G₂.map (F.map (e.inv.app Y) ≫ adj.counit.app Y)) ≫
                  e.inv.app Y
              rw [G₂.map_comp, ← assoc (e.hom.app _), ← h₁, assoc (G₁.map _), h₂,
                assoc (G₁.map _), assoc (G₁.map (adj.counit.app Y)), e.hom_inv_id_app]
              congr 1
              exact (comp_id _).symm }
        inv :=
          { f := e.hom.app Y
            h := by
              have h₁ : G₁.map (F.map (e.hom.app Y)) ≫ e.hom.app (F.obj (G₂.obj Y)) =
                  e.hom.app (F.obj (G₁.obj Y)) ≫ G₂.map (F.map (e.hom.app Y)) :=
                e.hom.naturality (F.map (e.hom.app Y))
              have h₂ : e.hom.app (F.obj (G₁.obj Y)) ≫ G₂.map (adj.counit.app Y) =
                  G₁.map (adj.counit.app Y) ≫ e.hom.app Y :=
                (e.hom.naturality (adj.counit.app Y)).symm
              change G₁.map (F.map (e.hom.app Y)) ≫
                  (e.hom.app (F.obj (G₂.obj Y)) ≫ G₂.map (F.map (e.inv.app Y) ≫ adj.counit.app Y)) =
                G₁.map (adj.counit.app Y) ≫ e.hom.app Y
              rw [← assoc, h₁, assoc, ← G₂.map_comp, ← assoc (F.map (e.hom.app Y)),
                ← F.map_comp, e.hom_inv_id_app, F.map_id, id_comp, h₂] }
        hom_inv_id := Monad.Algebra.Hom.ext (e.inv_hom_id_app Y)
        inv_hom_id := Monad.Algebra.Hom.ext (e.hom_inv_id_app Y) })
    (fun f ↦ Monad.Algebra.Hom.ext (by
      change G₂.map f ≫ e.inv.app _ = e.inv.app _ ≫ G₁.map f
      exact e.inv.naturality f))

/-- Canonical equivalence `(Under B)ᵒᵖ ≌ Over (op B)` reversing coslice structure morphisms into
slice structure morphisms in `Cᵒᵖ`. -/
def underOpEquivOverOp (B : C) : (Under B)ᵒᵖ ≌ Over (op B) :=
  (Over.opEquivOpUnder B).symm

private def overOpAdjOfUnderAdj {B E : C} {L : Under B ⥤ Under E} {R : Under E ⥤ Under B}
    (adj : L ⊣ R) :
    (Over.opEquivOpUnder E).functor ⋙ R.op ⋙ (Over.opEquivOpUnder B).inverse ⊣
      (Over.opEquivOpUnder B).functor ⋙ L.op ⋙ (Over.opEquivOpUnder E).inverse where
  unit :=
    { app Y := (Over.opEquivOpUnder E).inverse.map
        (adj.op.unit.app ((Over.opEquivOpUnder E).functor.obj Y))
      naturality _ _ f := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <|
        congrArg (fun g ↦ g.unop.right)
          (adj.op.unit.naturality ((Over.opEquivOpUnder E).functor.map f)) }
  counit :=
    { app Z := (Over.opEquivOpUnder B).inverse.map
        (adj.op.counit.app ((Over.opEquivOpUnder B).functor.obj Z))
      naturality _ _ f := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <|
        congrArg (fun g ↦ g.unop.right)
          (adj.op.counit.naturality ((Over.opEquivOpUnder B).functor.map f)) }
  left_triangle_components Y := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <|
    congrArg (fun g ↦ g.unop.right)
      (adj.op.left_triangle_components ((Over.opEquivOpUnder E).functor.obj Y))
  right_triangle_components Z := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <|
    congrArg (fun g ↦ g.unop.right)
      (adj.op.right_triangle_components ((Over.opEquivOpUnder B).functor.obj Z))

/-- In a category `C` with pushouts, `(Under.pushout p).op` intertwines with `Over.pullback p.op`
across `underOpEquivOverOp`. -/
@[no_expose]
noncomputable def underPushoutOpCompIso [HasPushouts C] {B E : C} (p : B ⟶ E) :
    (Under.pushout p).op ⋙ (underOpEquivOverOp E).functor ≅
      (underOpEquivOverOp B).functor ⋙ Over.pullback p.op := by
  let eE := Over.opEquivOpUnder E
  let eB := Over.opEquivOpUnder B
  let eLeft : Over.map p.op ≅ eE.functor ⋙ (Under.map p).op ⋙ eB.inverse :=
    NatIso.ofComponents
      (fun Y ↦ Over.isoMk (Iso.refl Y.left) (by dsimp [eE, eB, Over.opEquivOpUnder]; rw [id_comp]))
      (fun u ↦ Over.OverMorphism.ext ((comp_id u.left).trans (id_comp u.left).symm))
  let eRight : eB.functor ⋙ (Under.pushout p).op ⋙ eE.inverse ≅ Over.pullback p.op :=
    conjugateIsoEquiv (overOpAdjOfUnderAdj (Under.mapPushoutAdj p)) (Over.mapPullbackAdj p.op) eLeft
  exact Functor.isoWhiskerLeft eB.inverse eRight

private def overOpAdjMonadAlgebraEquiv {B E : C} {L : Under B ⥤ Under E} {R : Under E ⥤ Under B}
    (adj : L ⊣ R) :
    (overOpAdjOfUnderAdj adj).toMonad.Algebra ≌ adj.op.toMonad.Algebra := by
  let eE := Over.opEquivOpUnder E
  have hMapId₁ (Y : Over (op E)) :
      (((overOpAdjOfUnderAdj adj).toMonad.map (𝟙 Y)).left.unop) =
        𝟙 (((overOpAdjOfUnderAdj adj).toMonad.obj Y).left.unop) :=
    congrArg (fun g ↦ g.left.unop) ((overOpAdjOfUnderAdj adj).toMonad.map_id Y)
  have hMapId₂ (U : (Under E)ᵒᵖ) :
      ((adj.op.toMonad.map (𝟙 U)).unop.right) = 𝟙 ((adj.op.toMonad.obj U).unop.right) :=
    congrArg (fun g ↦ g.unop.right) (adj.op.toMonad.map_id U)
  exact
    { functor :=
        { obj A :=
            { A := eE.functor.obj A.A
              a := eE.functor.map A.a
              unit := Quiver.Hom.unop_inj <| Under.UnderMorphism.ext <|
                congrArg (fun g ↦ g.left.unop) A.unit
              assoc := Quiver.Hom.unop_inj <| Under.UnderMorphism.ext <|
                congrArg (fun g ↦ g.left.unop) A.assoc }
          map f :=
            { f := eE.functor.map f.f
              h := Quiver.Hom.unop_inj <| Under.UnderMorphism.ext <|
                congrArg (fun g ↦ g.left.unop) f.h }
          map_id A := Monad.Algebra.Hom.ext (eE.functor.map_id A.A)
          map_comp f g := Monad.Algebra.Hom.ext (eE.functor.map_comp f.f g.f) }
      inverse :=
        { obj A :=
            { A := eE.inverse.obj A.A
              a := eE.inverse.map A.a
              unit := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <|
                congrArg (fun g ↦ g.unop.right) A.unit
              assoc := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <|
                congrArg (fun g ↦ g.unop.right) A.assoc }
          map f :=
            { f := eE.inverse.map f.f
              h := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <|
                congrArg (fun g ↦ g.unop.right) f.h }
          map_id A := Monad.Algebra.Hom.ext (eE.inverse.map_id A.A)
          map_comp f g := Monad.Algebra.Hom.ext (eE.inverse.map_comp f.f g.f) }
      unitIso := NatIso.ofComponents
        (fun A ↦
          { hom :=
              { f := 𝟙 A.A
                h := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <| by
                  change A.a.left.unop ≫
                      (((overOpAdjOfUnderAdj adj).toMonad.map (𝟙 A.A)).left.unop) =
                    𝟙 A.A.left.unop ≫ A.a.left.unop
                  rw [hMapId₁, comp_id, id_comp] }
            inv :=
              { f := 𝟙 A.A
                h := Over.OverMorphism.ext <| Quiver.Hom.unop_inj <| by
                  change A.a.left.unop ≫
                      (((overOpAdjOfUnderAdj adj).toMonad.map (𝟙 A.A)).left.unop) =
                    𝟙 A.A.left.unop ≫ A.a.left.unop
                  rw [hMapId₁, comp_id, id_comp] }
            hom_inv_id := Monad.Algebra.Hom.ext (comp_id _)
            inv_hom_id := Monad.Algebra.Hom.ext (comp_id _) })
        (fun _ ↦ Monad.Algebra.Hom.ext ((comp_id _).trans (id_comp _).symm))
      counitIso := NatIso.ofComponents
        (fun A ↦
          { hom :=
              { f := 𝟙 A.A
                h := Quiver.Hom.unop_inj <| Under.UnderMorphism.ext <| by
                  change A.a.unop.right ≫ ((adj.op.toMonad.map (𝟙 A.A)).unop.right) =
                    𝟙 A.A.unop.right ≫ A.a.unop.right
                  rw [hMapId₂, comp_id, id_comp] }
            inv :=
              { f := 𝟙 A.A
                h := Quiver.Hom.unop_inj <| Under.UnderMorphism.ext <| by
                  change A.a.unop.right ≫ ((adj.op.toMonad.map (𝟙 A.A)).unop.right) =
                    𝟙 A.A.unop.right ≫ A.a.unop.right
                  rw [hMapId₂, comp_id, id_comp] }
            hom_inv_id := Monad.Algebra.Hom.ext (comp_id _)
            inv_hom_id := Monad.Algebra.Hom.ext (comp_id _) })
        (fun _ ↦ Monad.Algebra.Hom.ext ((comp_id _).trans (id_comp _).symm))
      functor_unitIso_comp A := Monad.Algebra.Hom.ext (by
        change eE.functor.map (𝟙 A.A) ≫ 𝟙 (eE.functor.obj A.A) = 𝟙 (eE.functor.obj A.A)
        rw [eE.functor.map_id, comp_id]) }

private def overOpAdjMonadComparisonCompIso {B E : C} {L : Under B ⥤ Under E}
    {R : Under E ⥤ Under B} (adj : L ⊣ R) :
    Monad.comparison (overOpAdjOfUnderAdj adj) ⋙ (overOpAdjMonadAlgebraEquiv adj).functor ≅
      (Over.opEquivOpUnder B).functor ⋙ Monad.comparison adj.op :=
  NatIso.ofComponents
    (fun Z ↦
      let U : (Under E)ᵒᵖ := op (L.obj (Under.mk Z.hom.unop))
      have hMapId : ((adj.op.toMonad.map (𝟙 U)).unop.right) =
          𝟙 ((adj.op.toMonad.obj U).unop.right) :=
        congrArg (fun g ↦ g.unop.right) (adj.op.toMonad.map_id U)
      { hom :=
          { f := 𝟙 U
            h := Quiver.Hom.unop_inj <| Under.UnderMorphism.ext <| by
              change (L.map (adj.unit.app (Under.mk Z.hom.unop))).right ≫
                  ((adj.op.toMonad.map (𝟙 U)).unop.right) =
                𝟙 U.unop.right ≫ (L.map (adj.unit.app (Under.mk Z.hom.unop))).right
              rw [hMapId]
              exact (comp_id _).trans (id_comp _).symm }
        inv :=
          { f := 𝟙 U
            h := Quiver.Hom.unop_inj <| Under.UnderMorphism.ext <| by
              change (L.map (adj.unit.app (Under.mk Z.hom.unop))).right ≫
                  ((adj.op.toMonad.map (𝟙 U)).unop.right) =
                𝟙 U.unop.right ≫ (L.map (adj.unit.app (Under.mk Z.hom.unop))).right
              rw [hMapId]
              exact (comp_id _).trans (id_comp _).symm }
        hom_inv_id := Monad.Algebra.Hom.ext (comp_id _)
        inv_hom_id := Monad.Algebra.Hom.ext (comp_id _) })
    (fun _ ↦ Monad.Algebra.Hom.ext ((comp_id _).trans (id_comp _).symm))

private theorem monadComparison_isEquivalence_iff_comonadComparison {B E : C} (p : B ⟶ E)
    {L : Under B ⥤ Under E} (adj : L ⊣ Under.map p) {G : Over (op B) ⥤ Over (op E)}
    (adjOv : Over.map p.op ⊣ G) :
    (Monad.comparison adjOv).IsEquivalence ↔ (Comonad.comparison adj).IsEquivalence := by
  let eE := Over.opEquivOpUnder E
  let eB := Over.opEquivOpUnder B
  let adjConj := overOpAdjOfUnderAdj adj
  let eLeft : eE.functor ⋙ (Under.map p).op ⋙ eB.inverse ≅ Over.map p.op :=
    NatIso.ofComponents
      (fun Y ↦ Over.isoMk (Iso.refl Y.left) (by dsimp [eE, eB, Over.opEquivOpUnder]; rw [id_comp]))
      (fun u ↦ Over.OverMorphism.ext ((comp_id u.left).trans (id_comp u.left).symm))
  let eRight : eB.functor ⋙ L.op ⋙ eE.inverse ≅ G := conjugateIsoEquiv adjConj adjOv eLeft.symm
  let adjMid := adjConj.ofNatIsoRight eRight
  have h₁ : (Monad.comparison adjOv).IsEquivalence ↔ (Monad.comparison adjMid).IsEquivalence :=
    isEquivalence_iff_of_postcomp_equiv
      (Monad.algebraEquivOfIsoMonads (monadIsoOfLeftAdjointUniq adjMid adjOv)).symm
      (monadComparisonCompLeftAdjointUniqIso adjMid adjOv)
  have h₂ : (Monad.comparison adjMid).IsEquivalence ↔ (Monad.comparison adjConj).IsEquivalence :=
    isEquivalence_iff_of_postcomp_equiv
      (Monad.algebraEquivOfIsoMonads (monadIsoOfNatIsoRight adjConj eRight)).symm
      (monadComparisonCompOfNatIsoRightIso adjConj eRight)
  have h₃ : (Monad.comparison adjConj).IsEquivalence ↔ (Monad.comparison adj.op).IsEquivalence :=
    isEquivalence_iff_of_equiv_square eB (overOpAdjMonadAlgebraEquiv adj)
      (overOpAdjMonadComparisonCompIso adj)
  have h₄ : (Monad.comparison adj.op).IsEquivalence ↔
      (Comonad.comparison adj).op.IsEquivalence :=
    (isEquivalence_iff_of_postcomp_equiv (opCoalgebraEquivOpMonadAlgebra adj)
      (opComonadComparisonCompIso adj)).symm
  have h₅ : (Comonad.comparison adj).op.IsEquivalence ↔ (Comonad.comparison adj).IsEquivalence :=
    ⟨fun _ ↦ isEquivalence_of_op (Comonad.comparison adj), fun _ ↦ inferInstance⟩
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

private theorem monadComparison_full_faithful_iff_comonadComparison {B E : C} (p : B ⟶ E)
    {L : Under B ⥤ Under E} (adj : L ⊣ Under.map p) {G : Over (op B) ⥤ Over (op E)}
    (adjOv : Over.map p.op ⊣ G) :
    ((Monad.comparison adjOv).Full ∧ (Monad.comparison adjOv).Faithful) ↔
      ((Comonad.comparison adj).Full ∧ (Comonad.comparison adj).Faithful) := by
  let eE := Over.opEquivOpUnder E
  let eB := Over.opEquivOpUnder B
  let adjConj := overOpAdjOfUnderAdj adj
  let eLeft : eE.functor ⋙ (Under.map p).op ⋙ eB.inverse ≅ Over.map p.op :=
    NatIso.ofComponents
      (fun Y ↦ Over.isoMk (Iso.refl Y.left) (by dsimp [eE, eB, Over.opEquivOpUnder]; rw [id_comp]))
      (fun u ↦ Over.OverMorphism.ext ((comp_id u.left).trans (id_comp u.left).symm))
  let eRight : eB.functor ⋙ L.op ⋙ eE.inverse ≅ G := conjugateIsoEquiv adjConj adjOv eLeft.symm
  let adjMid := adjConj.ofNatIsoRight eRight
  have h₁ := full_faithful_iff_of_postcomp_equiv
    (Monad.algebraEquivOfIsoMonads (monadIsoOfLeftAdjointUniq adjMid adjOv)).symm
    (monadComparisonCompLeftAdjointUniqIso adjMid adjOv)
  have h₂ := full_faithful_iff_of_postcomp_equiv
    (Monad.algebraEquivOfIsoMonads (monadIsoOfNatIsoRight adjConj eRight)).symm
    (monadComparisonCompOfNatIsoRightIso adjConj eRight)
  have h₃ := full_faithful_iff_of_equiv_square eB (overOpAdjMonadAlgebraEquiv adj)
    (overOpAdjMonadComparisonCompIso adj)
  have h₄ := (full_faithful_iff_of_postcomp_equiv (opCoalgebraEquivOpMonadAlgebra adj)
    (opComonadComparisonCompIso adj)).symm
  have h₅ : ((Comonad.comparison adj).op.Full ∧ (Comonad.comparison adj).op.Faithful) ↔
      ((Comonad.comparison adj).Full ∧ (Comonad.comparison adj).Faithful) :=
    ⟨fun ⟨_, _⟩ ↦ ⟨full_of_op _, faithful_of_op _⟩, fun ⟨_, _⟩ ↦ ⟨inferInstance, inferInstance⟩⟩
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))

/-- In a category `C` with pushouts, `p : B ⟶ E` is an effective codescent morphism in `C` if and
only if `p.op : op E ⟶ op B` is an effective descent morphism in `Cᵒᵖ`. -/
theorem isEffectiveCodescentMorphism_iff_isEffectiveDescent_op [HasPushouts C] {B E : C}
    (p : B ⟶ E) :
    IsEffectiveCodescentMorphism p ↔ CategoryTheory.IsEffectiveDescent p.op := by
  have hDescent : CategoryTheory.IsEffectiveDescent p.op ↔
      (Monad.comparison (Over.mapPullbackAdj p.op)).IsEquivalence := by
    refine ⟨fun ⟨_⟩ ↦ ?_, fun hEqv ↦
      ⟨{ L := Over.map p.op, adj := Over.mapPullbackAdj p.op, eqv := hEqv }⟩⟩
    let adj₁ := Over.mapPullbackAdj p.op
    let adj₂ := monadicAdjunction (Over.pullback p.op)
    exact (isEquivalence_iff_of_postcomp_equiv
      (Monad.algebraEquivOfIsoMonads (monadIsoOfLeftAdjointUniq adj₁ adj₂)).symm
      (monadComparisonCompLeftAdjointUniqIso adj₁ adj₂)).mp inferInstance
  rw [isEffectiveCodescentMorphism_iff_comparison_isEquivalence, hDescent]
  exact (monadComparison_isEquivalence_iff_comonadComparison p
    (Under.mapPushoutAdj p) (Over.mapPullbackAdj p.op)).symm

/-- In a category `C` with pushouts, `p : B ⟶ E` is a codescent morphism in `C` if and only if the
slice monad comparison functor `Monad.comparison (Over.mapPullbackAdj p.op)` in `Cᵒᵖ` is full and
faithful. -/
theorem isCodescentMorphism_iff_over_pullback_op_fullyFaithful [HasPushouts C] {B E : C}
    (p : B ⟶ E) :
    IsCodescentMorphism p ↔
      ((Monad.comparison (Over.mapPullbackAdj p.op)).Full ∧
        (Monad.comparison (Over.mapPullbackAdj p.op)).Faithful) :=
  (monadComparison_full_faithful_iff_comonadComparison p
    (Under.mapPushoutAdj p) (Over.mapPullbackAdj p.op)).symm

end DualityBridge

section JanelidzeTholenCodescent
universe v u
variable {C : Type u} [Category.{v} C]

/-- A morphism `p : B ⟶ E` with pushouts along `p` is a couniversal regular monomorphism if for
every object `Z : C` and morphism `φ : B ⟶ Z`, the cobase-change morphism
`Limits.pushout.inl φ p : Z ⟶ Limits.pushout φ p` is a regular monomorphism. -/
def IsCouniversalRegularMono {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] : Prop :=
  ∀ ⦃Z : C⦄ (φ : B ⟶ Z), IsRegularMono (Limits.pushout.inl φ p)

/-- Explicit unfolding of `IsCouniversalRegularMono`. -/
lemma isCouniversalRegularMono_def {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    IsCouniversalRegularMono p = ∀ ⦃Z : C⦄ (φ : B ⟶ Z), IsRegularMono (Limits.pushout.inl φ p) :=
  rfl

/-- Logical characterization of `IsCouniversalRegularMono`. -/
@[simp, grind =]
lemma isCouniversalRegularMono_iff {B E : C} (p : B ⟶ E) [HasPushoutsAlong p] :
    IsCouniversalRegularMono p ↔ ∀ ⦃Z : C⦄ (φ : B ⟶ Z), IsRegularMono (Limits.pushout.inl φ p) :=
  Iff.rfl

private noncomputable def isLimitOfIsIsoLimitLift {J D : Type*} [Category* J] [Category* D]
    {K : J ⥤ D} [HasLimit K] (c : Cone K) [IsIso (limit.lift K c)] : IsLimit c :=
  let iLift : c.pt ≅ limit K := asIso (limit.lift K c)
  { lift s := limit.lift K s ≫ iLift.inv
    fac s j := by
      have hπ : iLift.hom ≫ (limit.cone K).π.app j = c.π.app j := limit.lift_π c j
      rw [assoc, ← hπ, iLift.inv_hom_id_assoc]
      exact (limit.isLimit K).fac s j
    uniq s m hm := by
      rw [Iso.eq_comp_inv]
      exact (limit.isLimit K).uniq s (m ≫ iLift.hom) (fun j ↦ by
        have hπ : iLift.hom ≫ (limit.cone K).π.app j = c.π.app j := limit.lift_π c j
        rw [assoc, hπ]
        exact hm j) }

private noncomputable def isLimitUnitForkOfIsCouniversalRegularMono
    [HasPushouts C] {B E : C} {p : B ⟶ E} (hReg : IsCouniversalRegularMono p) (X : Under B) :
    IsLimit (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) X) := by
  let Y' : Under B := (Under.map p).obj ((Under.pushout p).obj X)
  let Y'' : Under B := (Under.map p).obj ((Under.pushout p).obj Y')
  let f₁ : Y' ⟶ Y'' :=
    (Under.map p).map ((Under.pushout p).map ((Under.mapPushoutAdj p).unit.app X))
  let f₂ : Y' ⟶ Y'' := (Under.mapPushoutAdj p).unit.app Y'
  let inl₁ : X.right ⟶ Y'.right := ((Under.mapPushoutAdj p).unit.app X).right
  let inr₁ : E ⟶ Y'.right := ((Under.pushout p).obj X).hom
  let sq₁ : IsPushout X.hom p inl₁ inr₁ := isPushout_mapPushoutAdj_unit p X
  let sq₂ : IsPushout Y'.hom p f₂.right ((Under.pushout p).obj Y').hom :=
    isPushout_mapPushoutAdj_unit p Y'
  let eArr₁ : Arrow.mk (Limits.pushout.inl X.hom p) ≅ Arrow.mk inl₁ :=
    Arrow.isoMk (Iso.refl X.right) (pushoutObjRightIsoPushout p X).symm (by
      change 𝟙 X.right ≫ inl₁ = Limits.pushout.inl X.hom p ≫ (pushoutObjRightIsoPushout p X).inv
      rw [id_comp, Iso.eq_comp_inv]
      exact unit_comp_pushoutObjRightIsoPushout_hom p X)
  let rm : RegularMono inl₁ := RegularMono.ofArrowIso eArr₁ (hReg X.hom).regularMono.some
  have : Mono inl₁ := rm.mono
  have hf₁_inl : inl₁ ≫ f₁.right = inl₁ ≫ f₂.right :=
    congrArg CommaMorphism.right
      (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) X).condition
  have hf₁_inr : inr₁ ≫ f₁.right = ((Under.pushout p).obj Y').hom :=
    Under.w ((Under.pushout p).map ((Under.mapPushoutAdj p).unit.app X))
  have hw_cond : Y'.hom ≫ rm.left = p ≫ (inr₁ ≫ rm.right) := by
    change (p ≫ inr₁) ≫ rm.left = p ≫ (inr₁ ≫ rm.right)
    rw [← sq₁.w, assoc, rm.w, ← assoc, sq₁.w, assoc]
  let w : Y''.right ⟶ rm.Z := sq₂.desc rm.left (inr₁ ≫ rm.right) hw_cond
  have hw₂ : f₂.right ≫ w = rm.left := sq₂.inl_desc rm.left (inr₁ ≫ rm.right) hw_cond
  have hw₁ : f₁.right ≫ w = rm.right :=
    sq₁.hom_ext
      (by rw [← assoc, hf₁_inl, assoc, sq₂.inl_desc, rm.w])
      (by rw [← assoc, hf₁_inr, sq₂.inr_desc])
  exact Fork.IsLimit.mk _
    (fun s ↦
      let hs_eq : s.ι.right ≫ rm.left = s.ι.right ≫ rm.right := by
        have hs_cond : s.ι.right ≫ f₁.right = s.ι.right ≫ f₂.right :=
          congrArg CommaMorphism.right s.condition
        rw [← hw₂, ← hw₁, ← assoc, ← assoc, hs_cond]
      let l : s.pt.right ⟶ X.right := (rm.lift' s.ι.right hs_eq).1
      have hl : l ≫ inl₁ = s.ι.right := (rm.lift' s.ι.right hs_eq).2
      have hTri : s.pt.hom ≫ l = X.hom := (cancel_mono inl₁).mp (by
        rw [assoc, hl, Under.w s.ι]
        exact sq₁.w.symm)
      Under.homMk l hTri)
    (fun s ↦ Under.UnderMorphism.ext (rm.lift' s.ι.right _).2)
    (fun s m hm ↦ Under.UnderMorphism.ext ((cancel_mono inl₁).mp
      ((congrArg CommaMorphism.right hm).trans (rm.lift' s.ι.right _).2.symm)))

/-- **Janelidze--Tholen Codescent Criterion**: in a category `C` with pushouts and equalizers, a
morphism `p : B ⟶ E` is a codescent morphism if and only if it is a couniversal regular
monomorphism. -/
theorem isCodescentMorphism_iff_isCouniversalRegularMono
    [HasPushouts C] [HasEqualizers C] {B E : C} (p : B ⟶ E) :
    IsCodescentMorphism p ↔ IsCouniversalRegularMono p := by
  constructor
  · rintro ⟨_, _⟩ Z φ
    let X : Under B := Under.mk φ
    have hIsoUnit : IsIso
        ((Comonad.ComonadicityInternal.comparisonAdjunction (Under.mapPushoutAdj p)).unit.app X) :=
      inferInstance
    rw [Comonad.ComonadicityInternal.comparisonAdjunction_unit_app] at hIsoUnit
    let hLimUf := @isLimitOfIsIsoLimitLift _ _ _ _ _ _
      (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) X) hIsoUnit
    let hLimC := isLimitForkMapOfIsLimit (Under.forget B)
      (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) X).condition hLimUf
    let rmUf : RegularMono
        ((Under.forget B).map
          (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) X).ι) :=
      { Z := _, left := _, right := _, w := _, isLimit := hLimC }
    let eArr : Arrow.mk ((Under.forget B).map
          (Comonad.ComonadicityInternal.unitFork (Under.mapPushoutAdj p) X).ι) ≅
        Arrow.mk (Limits.pushout.inl φ p) :=
      Arrow.isoMk (Iso.refl Z) (pushoutObjRightIsoPushout p X) (by
        change 𝟙 Z ≫ Limits.pushout.inl φ p =
          ((Under.mapPushoutAdj p).unit.app X).right ≫ (pushoutObjRightIsoPushout p X).hom
        rw [id_comp]
        exact (unit_comp_pushoutObjRightIsoPushout_hom p X).symm)
    exact ⟨⟨RegularMono.ofArrowIso eArr rmUf⟩⟩
  · intro hReg
    have hUnitIso : ∀ X : Under B, IsIso
        ((Comonad.ComonadicityInternal.comparisonAdjunction (Under.mapPushoutAdj p)).unit.app X) :=
      fun X ↦ by
        rw [Comonad.ComonadicityInternal.comparisonAdjunction_unit_app]
        exact (IsLimit.conePointUniqueUpToIso (limit.isLimit _)
          (isLimitUnitForkOfIsCouniversalRegularMono hReg X)).isIso_inv
    have : IsIso
        (Comonad.ComonadicityInternal.comparisonAdjunction (Under.mapPushoutAdj p)).unit :=
      NatIso.isIso_of_isIso_app _
    let hFF := (Comonad.ComonadicityInternal.comparisonAdjunction
      (Under.mapPushoutAdj p)).fullyFaithfulLOfIsIsoUnit
    exact ⟨hFF.full, hFF.faithful⟩

/-- In a category with pushouts and equalizers, every codescent morphism is a regular
monomorphism. -/
theorem IsCodescentMorphism.isRegularMono [HasPushouts C] [HasEqualizers C] {B E : C} {p : B ⟶ E}
    (hp : IsCodescentMorphism p) : IsRegularMono p := by
  have hInl : IsRegularMono (Limits.pushout.inl (𝟙 B) p) :=
    (isCodescentMorphism_iff_isCouniversalRegularMono p).mp hp (𝟙 B)
  have hEq : p ≫ Limits.pushout.inr (𝟙 B) p = Limits.pushout.inl (𝟙 B) p := by
    rw [← Limits.pushout.condition, id_comp]
  let eArrow : Arrow.mk (Limits.pushout.inl (𝟙 B) p) ≅ Arrow.mk p :=
    Arrow.isoMk (Iso.refl B) (asIso (Limits.pushout.inr (𝟙 B) p)).symm
      (by dsimp; rw [id_comp, IsIso.eq_comp_inv, hEq])
  exact ⟨⟨RegularMono.ofArrowIso eArrow hInl.regularMono.some⟩⟩

/-- In a category with pushouts and equalizers, every codescent morphism is a monomorphism. -/
theorem IsCodescentMorphism.mono [HasPushouts C] [HasEqualizers C] {B E : C} {p : B ⟶ E}
    (hp : IsCodescentMorphism p) : Mono p :=
  hp.isRegularMono.regularMono.some.mono

/-- In a category with pushouts and equalizers, every effective codescent morphism is a regular
monomorphism. -/
theorem IsEffectiveCodescentMorphism.isRegularMono [HasPushouts C] [HasEqualizers C] {B E : C}
    {p : B ⟶ E} (hp : IsEffectiveCodescentMorphism p) : IsRegularMono p :=
  hp.isCodescentMorphism.isRegularMono

/-- In a category with pushouts and equalizers, every effective codescent morphism is a
monomorphism. -/
theorem IsEffectiveCodescentMorphism.mono [HasPushouts C] [HasEqualizers C] {B E : C} {p : B ⟶ E}
    (hp : IsEffectiveCodescentMorphism p) : Mono p :=
  hp.isCodescentMorphism.mono

end JanelidzeTholenCodescent

section ComonadicityHelpers
universe v u
variable {C : Type u} [Category.{v} C]

/-- For a coalgebra `A` over `(Under.mapPushoutAdj p).toComonad`, the underlying morphism in `C`
of the counit component for the comparison adjunction, from the pushout of the coalgebra equalizer
along `p` to `A.A.right`. -/
noncomputable def coalgebraCounitComparison [HasPushouts C] [HasEqualizers C] {B E : C}
    (p : B ⟶ E) (A : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    Limits.pushout
        (equalizer ((Under.map p).map A.a)
          ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A))).hom
        p ⟶
      A.A.right :=
  Limits.pushout.desc
    (equalizer.ι ((Under.map p).map A.a)
      ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A))).right
    A.A.hom
    (Under.w _)

/-- Left pushout leg of `coalgebraCounitComparison`. -/
@[simp, reassoc]
lemma inl_coalgebraCounitComparison [HasPushouts C] [HasEqualizers C] {B E : C} (p : B ⟶ E)
    (A : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    Limits.pushout.inl _ p ≫ coalgebraCounitComparison p A =
      (equalizer.ι ((Under.map p).map A.a)
        ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A))).right :=
  Limits.pushout.inl_desc _ _ _

/-- Right pushout leg of `coalgebraCounitComparison`. -/
@[simp, reassoc]
lemma inr_coalgebraCounitComparison [HasPushouts C] [HasEqualizers C] {B E : C} (p : B ⟶ E)
    (A : (Under.mapPushoutAdj p).toComonad.Coalgebra) :
    Limits.pushout.inr _ p ≫ coalgebraCounitComparison p A = A.A.hom :=
  Limits.pushout.inr_desc _ _ _

private lemma isIso_comparisonAdjunction_counit_app [HasPushouts C] [HasEqualizers C] {B E : C}
    {p : B ⟶ E} (A : (Under.mapPushoutAdj p).toComonad.Coalgebra)
    (hIsoCmp : IsIso (Limits.pushout.desc
      (equalizer.ι ((Under.map p).map A.a)
        ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A))).right
      A.A.hom (Under.w _))) :
    IsIso ((Comonad.ComonadicityInternal.comparisonAdjunction
      (Under.mapPushoutAdj p)).counit.app A) := by
  let eqObj := equalizer ((Under.map p).map A.a)
    ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A))
  let ι := equalizer.ι ((Under.map p).map A.a)
    ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A))
  let εf : (Under.pushout p).obj eqObj ⟶ A.A :=
    ((Comonad.ComonadicityInternal.comparisonAdjunction (Under.mapPushoutAdj p)).counit.app A).f
  have hεf_eq : εf = ((Under.mapPushoutAdj p).homEquiv eqObj A.A).symm ι :=
    Comonad.ComonadicityInternal.comparisonAdjunction_counit_f_aux A
  have hAdjUnit : (Under.mapPushoutAdj p).unit.app eqObj ≫ (Under.map p).map εf = ι := by
    rw [hεf_eq]
    exact ((Under.mapPushoutAdj p).homEquiv_unit eqObj A.A
      (((Under.mapPushoutAdj p).homEquiv eqObj A.A).symm ι)).symm.trans
      (((Under.mapPushoutAdj p).homEquiv eqObj A.A).apply_symm_apply ι)
  let sq := isPushout_mapPushoutAdj_unit p eqObj
  let cmp := Limits.pushout.desc ι.right A.A.hom (Under.w ι)
  have hRight : εf.right = (pushoutObjRightIsoPushout p eqObj).hom ≫ cmp :=
    sq.hom_ext
      (by
        rw [← assoc, unit_comp_pushoutObjRightIsoPushout_hom, Limits.pushout.inl_desc]
        exact congrArg CommaMorphism.right hAdjUnit)
      (by
        rw [← assoc, hom_comp_pushoutObjRightIsoPushout_hom, Limits.pushout.inr_desc]
        exact Under.w εf)
  have : IsIso cmp := hIsoCmp
  have hIsoRight : IsIso εf.right := by rw [hRight]; infer_instance
  have : IsIso ((Under.forget E).map εf) := hIsoRight
  have hIsoεf : IsIso εf := isIso_of_reflects_iso εf (Under.forget E)
  have : IsIso ((Comonad.forget (Under.mapPushoutAdj p).toComonad).map
    ((Comonad.ComonadicityInternal.comparisonAdjunction
      (Under.mapPushoutAdj p)).counit.app A)) := hIsoεf
  exact isIso_of_reflects_iso _ (Comonad.forget (Under.mapPushoutAdj p).toComonad)

/-- If `p : B ⟶ E` is a codescent morphism in a category with pushouts and equalizers and, for
every coalgebra `A` over `(Under.mapPushoutAdj p).toComonad`, the canonical pushout comparison
morphism `Limits.pushout.desc ι.right A.A.hom _` into `A.A.right` is an isomorphism in `C`, then
`p` is an effective codescent morphism. -/
theorem isEffectiveCodescentMorphism_of_isCodescentMorphism_of_counit_isIso
    [HasPushouts C] [HasEqualizers C] {B E : C} {p : B ⟶ E} (hp : IsCodescentMorphism p)
    (hCounit : ∀ A : (Under.mapPushoutAdj p).toComonad.Coalgebra,
      IsIso (Limits.pushout.desc
        (equalizer.ι ((Under.map p).map A.a)
          ((Under.mapPushoutAdj p).unit.app ((Under.map p).obj A.A))).right
        A.A.hom
        (Under.w _))) :
    IsEffectiveCodescentMorphism p := by
  obtain ⟨_, _⟩ := hp
  have : IsIso (Comonad.ComonadicityInternal.comparisonAdjunction (Under.mapPushoutAdj p)).unit :=
    inferInstance
  have : ∀ A, IsIso ((Comonad.ComonadicityInternal.comparisonAdjunction
      (Under.mapPushoutAdj p)).counit.app A) := fun A ↦ isIso_comparisonAdjunction_counit_app A
    (hCounit A)
  have : IsIso (Comonad.ComonadicityInternal.comparisonAdjunction (Under.mapPushoutAdj p)).counit :=
    NatIso.isIso_of_isIso_app _
  have : (Comonad.comparison (Under.mapPushoutAdj p)).IsEquivalence :=
    (Comonad.ComonadicityInternal.comparisonAdjunction
      (Under.mapPushoutAdj p)).toEquivalence.isEquivalence_functor
  exact (isEffectiveCodescentMorphism_iff_comparison_isEquivalence p).mpr inferInstance

/-- **Beck Comonadicity Criterion for Effective Codescent**: in a category with pushouts and
equalizers, if `Under.pushout p` reflects isomorphisms and preserves equalizers of all
`(Under.pushout p)`-cosplit pairs, then `p` is an effective codescent morphism. -/
theorem isEffectiveCodescentMorphism_of_reflectsIsomorphisms_of_preservesCosplitEqualizers
    [HasPushouts C] [HasEqualizers C] {B E : C} (p : B ⟶ E)
    [(Under.pushout p).ReflectsIsomorphisms]
    (hPres : ∀ ⦃X Y : Under B⦄ (f g : X ⟶ Y) [(Under.pushout p).IsCosplitPair f g],
      PreservesLimit (parallelPair f g) (Under.pushout p)) :
    IsEffectiveCodescentMorphism p := by
  have : Comonad.HasEqualizerOfIsCosplitPair (Under.pushout p) := ⟨fun _ _ _ ↦ inferInstance⟩
  have : Comonad.PreservesLimitOfIsCosplitPair (Under.pushout p) := ⟨fun f g _ ↦ hPres f g⟩
  exact ⟨Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms
    (Under.mapPushoutAdj p)⟩

end ComonadicityHelpers

section ErrataDiscrepancyWitness

private abbrev pemptyToPUnit : (PEmpty : Type 0) ⟶ PUnit := TypeCat.ofHom PEmpty.elim

private noncomputable def pushoutPEmptyToPUnitIsoOption {Z : Type 0}
    (φ : (PEmpty : Type 0) ⟶ Z) :
    Limits.pushout φ pemptyToPUnit ≅ Option Z where
  hom := Limits.pushout.desc (TypeCat.ofHom some) (TypeCat.ofHom fun _ ↦ none)
    (by ext x; exact x.elim)
  inv := TypeCat.ofHom fun o ↦
    match o with
    | some z => Limits.pushout.inl φ pemptyToPUnit z
    | none => Limits.pushout.inr φ pemptyToPUnit PUnit.unit
  hom_inv_id := by
    refine Limits.pushout.hom_ext ?_ ?_
    · rw [Limits.pushout.inl_desc_assoc]
      exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    · rw [Limits.pushout.inr_desc_assoc]
      exact ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ rfl
  inv_hom_id :=
    ConcreteCategory.hom_ext _ _ fun o ↦
      match o with
      | none => ConcreteCategory.congr_hom
          (Limits.pushout.inr_desc (f := φ) (g := pemptyToPUnit)
            (TypeCat.ofHom some) (TypeCat.ofHom fun _ ↦ none) _) PUnit.unit
      | some z => ConcreteCategory.congr_hom
          (Limits.pushout.inl_desc (f := φ) (g := pemptyToPUnit)
            (TypeCat.ofHom some) (TypeCat.ofHom fun _ ↦ none) _) z

private noncomputable def underPushoutObjIsoOption (X : Under (PEmpty : Type 0)) :
    ((Under.pushout pemptyToPUnit).obj X).right ≅ Option X.right :=
  pushoutObjRightIsoPushout pemptyToPUnit X ≪≫ pushoutPEmptyToPUnitIsoOption X.hom

private lemma underPushoutObjIsoOption_unit (X : Under (PEmpty : Type 0)) (x : X.right) :
    (underPushoutObjIsoOption X).hom (((Under.mapPushoutAdj pemptyToPUnit).unit.app X).right x) =
      some x := by
  have hComp : ((Under.mapPushoutAdj pemptyToPUnit).unit.app X).right ≫
      (underPushoutObjIsoOption X).hom = TypeCat.ofHom some := by
    dsimp [underPushoutObjIsoOption]
    rw [← assoc, unit_comp_pushoutObjRightIsoPushout_hom]
    exact Limits.pushout.inl_desc _ _ _
  exact ConcreteCategory.congr_hom hComp x

private lemma underPushoutObjIsoOption_hom (X : Under (PEmpty : Type 0)) :
    (underPushoutObjIsoOption X).hom (((Under.pushout pemptyToPUnit).obj X).hom PUnit.unit) =
      none := by
  have hComp : ((Under.pushout pemptyToPUnit).obj X).hom ≫
      (underPushoutObjIsoOption X).hom = TypeCat.ofHom (fun _ ↦ none) := by
    dsimp [underPushoutObjIsoOption]
    rw [← assoc, hom_comp_pushoutObjRightIsoPushout_hom]
    exact Limits.pushout.inr_desc _ _ _
  exact ConcreteCategory.congr_hom hComp PUnit.unit

/-- In `Type 0`, the unique morphism `PEmpty.elim : PEmpty ⟶ PUnit` is a couniversal regular
monomorphism. -/
theorem isCouniversalRegularMono_pempty_to_punit :
    IsCouniversalRegularMono (TypeCat.ofHom PEmpty.elim : (PEmpty : Type 0) ⟶ PUnit) := by
  intro Z φ
  let eOpt := pushoutPEmptyToPUnitIsoOption φ
  let u₀ : Option Z ⟶ Bool := TypeCat.ofHom fun _ ↦ true
  let v₀ : Option Z ⟶ Bool := TypeCat.ofHom fun o ↦
    match o with
    | some _ => true
    | none => false
  have hSomeLim : IsLimit (Fork.ofι (TypeCat.ofHom (some : Z → Option Z))
      (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl :
        TypeCat.ofHom some ≫ u₀ = TypeCat.ofHom some ≫ v₀)) :=
    Fork.IsLimit.mk _
      (fun s ↦ TypeCat.ofHom fun w ↦
        match hw : s.ι w with
        | some z => z
        | none =>
          False.elim <| Bool.false_ne_true <| by
            have hc := ConcreteCategory.congr_hom s.condition w
            change true = v₀ (s.ι w) at hc
            rw [hw] at hc
            exact hc.symm)
      (fun s ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        dsimp
        split
        · rename_i z hw
          exact hw.symm
        · rename_i hFalse
          exact False.elim (Bool.false_ne_true (by
            have hc := ConcreteCategory.congr_hom s.condition w
            change true = v₀ (s.ι w) at hc
            rw [hFalse] at hc
            exact hc.symm)))
      (fun s m hm ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have hmw := ConcreteCategory.congr_hom hm w
        change some (m w) = s.ι w at hmw
        dsimp
        split
        · rename_i z hw
          exact Option.some.inj (hmw.trans hw)
        · rename_i hFalse
          exact False.elim (Option.some_ne_none (m w) (hmw.trans hFalse)))
  let rmSome : RegularMono (TypeCat.ofHom (some : Z → Option Z)) :=
    { Z := Bool
      left := u₀
      right := v₀
      w := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      isLimit := hSomeLim }
  let eArr : Arrow.mk (TypeCat.ofHom (some : Z → Option Z)) ≅
      Arrow.mk (Limits.pushout.inl φ pemptyToPUnit) :=
    Arrow.isoMk (Iso.refl Z) eOpt.symm (by
      dsimp [eOpt, pushoutPEmptyToPUnitIsoOption]
      rw [id_comp]
      exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  exact ⟨⟨RegularMono.ofArrowIso eArr rmSome⟩⟩

/-- In `Type 0`, the unique morphism `PEmpty.elim : PEmpty ⟶ PUnit` is a codescent morphism. -/
theorem isCodescentMorphism_pempty_to_punit :
    IsCodescentMorphism (TypeCat.ofHom PEmpty.elim : (PEmpty : Type 0) ⟶ PUnit) :=
  (isCodescentMorphism_iff_isCouniversalRegularMono _).mpr isCouniversalRegularMono_pempty_to_punit

private lemma coalgebra_structure_pempty_to_punit
    (A : (Under.mapPushoutAdj pemptyToPUnit).toComonad.Coalgebra) (y : A.A.right) :
    A.a.right y =
        ((Under.mapPushoutAdj pemptyToPUnit).unit.app ((Under.map pemptyToPUnit).obj A.A)).right
          y ↔
      y ≠ A.A.hom PUnit.unit := by
  let MY : Under (PEmpty : Type 0) := (Under.map pemptyToPUnit).obj A.A
  let eOptY := underPushoutObjIsoOption MY
  let inlY := ((Under.mapPushoutAdj pemptyToPUnit).unit.app MY).right
  let inrY := ((Under.pushout pemptyToPUnit).obj MY).hom
  let εA := (Under.mapPushoutAdj pemptyToPUnit).counit.app A.A
  have hCancel (u : ((Under.pushout pemptyToPUnit).obj MY).right) : eOptY.inv (eOptY.hom u) = u :=
    ConcreteCategory.congr_hom eOptY.hom_inv_id u
  have hεInl (z : A.A.right) : εA.right (inlY z) = z :=
    ConcreteCategory.congr_hom (congrArg CommaMorphism.right
      ((Under.mapPushoutAdj pemptyToPUnit).right_triangle_components A.A)) z
  have hεInr : εA.right (inrY PUnit.unit) = A.A.hom PUnit.unit :=
    ConcreteCategory.congr_hom (Under.w εA) PUnit.unit
  have haBase : A.a.right (A.A.hom PUnit.unit) = inrY PUnit.unit :=
    ConcreteCategory.congr_hom (Under.w A.a) PUnit.unit
  have haCounit (z : A.A.right) : εA.right (A.a.right z) = z :=
    ConcreteCategory.congr_hom (congrArg CommaMorphism.right A.counit) z
  constructor
  · intro hy hEq
    rw [hEq, haBase] at hy
    have hNone := congrArg eOptY.hom hy
    rw [underPushoutObjIsoOption_hom, underPushoutObjIsoOption_unit] at hNone
    exact Option.some_ne_none _ hNone.symm
  · intro hyNe
    rcases hCase : eOptY.hom (A.a.right y) with _ | y'
    · have hEqInr : A.a.right y = inrY PUnit.unit :=
        (hCancel (A.a.right y)).symm.trans <| (congrArg eOptY.inv hCase).trans <|
          (congrArg eOptY.inv (underPushoutObjIsoOption_hom MY).symm).trans
            (hCancel (inrY PUnit.unit))
      exact False.elim (hyNe (by rw [← haCounit y, hEqInr, hεInr]))
    · have hEqInl : A.a.right y = inlY y' :=
        (hCancel (A.a.right y)).symm.trans <| (congrArg eOptY.inv hCase).trans <|
          (congrArg eOptY.inv (underPushoutObjIsoOption_unit MY y').symm).trans
            (hCancel (inlY y'))
      have hy' : y' = y := by
        have h := haCounit y
        rwa [hEqInl, hεInl] at h
      subst hy'
      exact hEqInl

/-- In `Type 0`, the unique morphism `PEmpty.elim : PEmpty ⟶ PUnit` is an effective codescent
morphism. -/
theorem isEffectiveCodescentMorphism_pempty_to_punit :
    IsEffectiveCodescentMorphism (TypeCat.ofHom PEmpty.elim : (PEmpty : Type 0) ⟶ PUnit) := by
  classical
  refine isEffectiveCodescentMorphism_of_isCodescentMorphism_of_counit_isIso
    isCodescentMorphism_pempty_to_punit fun A ↦ ?_
  let fEq := (Under.map pemptyToPUnit).map A.a
  let gEq := (Under.mapPushoutAdj pemptyToPUnit).unit.app ((Under.map pemptyToPUnit).obj A.A)
  let eqObj := equalizer fEq gEq
  let ι := equalizer.ι fEq gEq
  let hLimEqC := isLimitForkMapOfIsLimit (Under.forget PEmpty)
    (equalizer.condition fEq gEq) (equalizerIsEqualizer fEq gEq)
  have hInjι : Function.Injective ι.right :=
    (mono_iff_injective ι.right).mp (mono_of_isLimit_fork hLimEqC)
  have hιNe (x : eqObj.right) : ι.right x ≠ A.A.hom PUnit.unit :=
    (coalgebra_structure_pempty_to_punit A (ι.right x)).mp (ConcreteCategory.congr_hom
      (congrArg CommaMorphism.right (equalizer.condition fEq gEq)) x)
  have hιSurj {y : A.A.right} (hy : y ≠ A.A.hom PUnit.unit) : ∃ x : eqObj.right, ι.right x = y := by
    let sFork : Fork ((Under.forget PEmpty).map fEq) ((Under.forget PEmpty).map gEq) :=
      Fork.ofι (TypeCat.ofHom fun _ : PUnit ↦ y)
        (ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ (coalgebra_structure_pempty_to_punit A y).mpr hy)
    exact ⟨hLimEqC.lift sFork PUnit.unit,
      ConcreteCategory.congr_hom (hLimEqC.fac sFork WalkingParallelPair.zero) PUnit.unit⟩
  let eOptEq := pushoutPEmptyToPUnitIsoOption eqObj.hom
  let cmp := Limits.pushout.desc ι.right A.A.hom (Under.w ι)
  have hFactor : eOptEq.inv ≫ cmp = TypeCat.ofHom (fun o : Option eqObj.right ↦
      match o with
      | some x => ι.right x
      | none => A.A.hom PUnit.unit) :=
    ConcreteCategory.hom_ext _ _ fun o ↦
      match o with
      | none => ConcreteCategory.congr_hom
          (Limits.pushout.inr_desc ι.right A.A.hom (Under.w ι)) PUnit.unit
      | some x => ConcreteCategory.congr_hom
          (Limits.pushout.inl_desc ι.right A.A.hom (Under.w ι)) x
  have hBij : Function.Bijective (eOptEq.inv ≫ cmp) := by
    rw [hFactor]
    refine ⟨?_, ?_⟩
    · rintro (_ | x₁) (_ | x₂) h
      · rfl
      · exact False.elim (hιNe x₂ h.symm)
      · exact False.elim (hιNe x₁ h)
      · exact congrArg some (hInjι h)
    · intro y
      by_cases hy : y = A.A.hom PUnit.unit
      · exact ⟨none, hy.symm⟩
      · obtain ⟨x, hx⟩ := hιSurj hy
        exact ⟨some x, hx⟩
  have : IsIso (eOptEq.inv ≫ cmp) := (isIso_iff_bijective _).mpr hBij
  exact IsIso.of_isIso_comp_left eOptEq.inv cmp

/-- In `Type 0`, the cobase-change functor `Under.pushout` along `PEmpty.elim : PEmpty ⟶ PUnit` is
not a right adjoint (since it sends the terminal object of `Under PEmpty` to a two-element pointed
type rather than a terminal object of `Under PUnit`). -/
theorem not_isRightAdjoint_under_pushout_pempty_to_punit :
    ¬ (Under.pushout (TypeCat.ofHom PEmpty.elim : (PEmpty : Type 0) ⟶ PUnit)).IsRightAdjoint := by
  intro hR
  let T₁ : Under (PEmpty : Type 0) := Under.mk pemptyToPUnit
  have hTerm₁ : IsTerminal T₁ :=
    IsTerminal.ofUniqueHom
      (fun X ↦ Under.homMk (TypeCat.ofHom fun _ ↦ PUnit.unit)
        (ConcreteCategory.hom_ext _ _ fun x ↦ x.elim))
      (fun _ _ ↦ Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
  have : PreservesLimitsOfSize.{0, 0} (Under.pushout pemptyToPUnit) :=
    (Adjunction.ofIsRightAdjoint (Under.pushout pemptyToPUnit)).rightAdjoint_preservesLimits
  have hTerm₂ : IsTerminal ((Under.pushout pemptyToPUnit).obj T₁) :=
    hTerm₁.isTerminalObj (Under.pushout pemptyToPUnit)
  let X₀ : Under (PUnit : Type 0) := Under.mk (TypeCat.ofHom fun _ : PUnit ↦ false)
  let inlP := ((Under.mapPushoutAdj pemptyToPUnit).unit.app T₁).right
  let inrP := ((Under.pushout pemptyToPUnit).obj T₁).hom
  let g₁ : X₀ ⟶ (Under.pushout pemptyToPUnit).obj T₁ :=
    Under.homMk (TypeCat.ofHom fun b : Bool ↦ if b then inlP PUnit.unit else inrP PUnit.unit)
      (ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ rfl)
  let g₂ : X₀ ⟶ (Under.pushout pemptyToPUnit).obj T₁ :=
    Under.homMk (TypeCat.ofHom fun _ : Bool ↦ inrP PUnit.unit)
      (ConcreteCategory.hom_ext _ _ fun ⟨⟩ ↦ rfl)
  have hVal : inlP PUnit.unit = inrP PUnit.unit :=
    ConcreteCategory.congr_hom (congrArg CommaMorphism.right (hTerm₂.hom_ext g₁ g₂)) true
  have hOptEq := congrArg (underPushoutObjIsoOption T₁).hom hVal
  rw [underPushoutObjIsoOption_unit, underPushoutObjIsoOption_hom] at hOptEq
  exact Option.some_ne_none PUnit.unit hOptEq

/-- In `Type 0`, `Under.pushout (PEmpty.elim : PEmpty ⟶ PUnit)` admits no `MonadicRightAdjoint`
structure, witnessing that effective codescent is comonadicity (not monadicity) of `Under.pushout`.
-/
theorem not_monadicRightAdjoint_under_pushout_pempty_to_punit :
    IsEmpty (MonadicRightAdjoint
      (Under.pushout (TypeCat.ofHom PEmpty.elim : (PEmpty : Type 0) ⟶ PUnit))) :=
  ⟨fun m ↦ not_isRightAdjoint_under_pushout_pempty_to_punit (by let _ := m; infer_instance)⟩

end ErrataDiscrepancyWitness

end Papers.arxiv_2308_04747
