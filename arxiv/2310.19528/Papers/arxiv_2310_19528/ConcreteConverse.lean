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

public import Papers.arxiv_2310_19528.ConcreteLimits

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.PUnit

/-!
# Categorical Converse of Remark 4 and Structure-Kind Reconstruction

Formalization of the converse direction of Appendix Remark `\label{rem:4}` (lines 598–609) of
Hans-E. Porst, *The history of the General Adjoint Functor Theorem* (`arXiv:2310.19528`): any
concrete category over `Type u` whose forgetful functor creates small limits satisfies the
categorical forms of `A₃`, `P₁`–`P₂`, `S₁`–`S₂`, and `I₁`–`I₂` for equalizers and intersections;
furthermore, under fiber-smallness and transportability along bijections, it is equivalent (over
`Type u`) to `TSet (structureKindOfConcreteCategory hSmall)` for a transportable Samuel structure
whose forgetful functor reflects isomorphisms.

## Main declarations

- `Papers.arxiv_2310_19528.isIso_iff_bijective_and_inv_hom_of_createsLimits`,
  `Papers.arxiv_2310_19528.exists_concreteProduct_of_createsLimits`,
  `Papers.arxiv_2310_19528.exists_concreteWideEqualizer_of_createsLimits`,
  `Papers.arxiv_2310_19528.exists_concreteIntersection_of_createsLimits`: categorical `A₃`,
  `P₁`–`P₂`, `S₁` + `I₁`–`I₂`, and `S₂` + `I₁`–`I₂` from limit creation.
- `Papers.arxiv_2310_19528.structureKindOfConcreteCategory`,
  `Papers.arxiv_2310_19528.isTransportable_structureKindOfConcreteCategory`,
  `Papers.arxiv_2310_19528.reflectsIsomorphisms_structureKindOfConcreteCategory`,
  `Papers.arxiv_2310_19528.isSamuelStructure_structureKindOfConcreteCategory`,
  `Papers.arxiv_2310_19528.equivalenceOfStructureKindOfConcreteCategory`,
  `Papers.arxiv_2310_19528.equivalenceOfStructureKindOfConcreteCategory_functor_comp_forget`,
  `Papers.arxiv_2310_19528.equivalenceOfStructureKindOfConcreteCategory_inverse_comp_forget`:
  reconstruction of a transportable `StructureKind` satisfying `IsSamuelStructure` and
  `ReflectsIsomorphisms` together with a concrete equivalence of categories
  `TSet (structureKindOfConcreteCategory hSmall) ≌ C`.

## Source correspondence

Anchored to `main.tex`:
- Appendix `\label{rem:4}` converse (lines 601–609):
  `isIso_iff_bijective_and_inv_hom_of_createsLimits`,
  `exists_concreteProduct_of_createsLimits`,
  `exists_concreteWideEqualizer_of_createsLimits`,
  `exists_concreteIntersection_of_createsLimits`,
  `structureKindOfConcreteCategory`,
  `isTransportable_structureKindOfConcreteCategory`,
  `reflectsIsomorphisms_structureKindOfConcreteCategory`,
  `isSamuelStructure_structureKindOfConcreteCategory`,
  `equivalenceOfStructureKindOfConcreteCategory`,
  `equivalenceOfStructureKindOfConcreteCategory_functor_comp_forget`,
  `equivalenceOfStructureKindOfConcreteCategory_inverse_comp_forget`.
-/

@[expose] public section

namespace Papers.arxiv_2310_19528

open CategoryTheory Limits PaperLib.CategoryTheory

universe w v u u'

section RemarkFourConverse

/-- Categorical `A₃` from limit creation: in a concrete category whose forgetful functor creates
small limits, a morphism is an isomorphism iff its underlying function is bijective (equivalently,
iff it is a bijection whose inverse lifts to a morphism). -/
lemma isIso_iff_bijective_and_inv_hom_of_createsLimits {C : Type u'} [Category.{v} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] [CreatesLimitsOfSize.{u, u} (forget C)]
    {X Y : C} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective ((forget C).map f) ∧
      ∃ g : Y ⟶ X, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  have : (forget C).ReflectsIsomorphisms := reflectsIsomorphisms_of_createsLimitsOfSize.{u} _
  constructor
  · intro _
    refine ⟨((isIso_iff_bijective _).1 (Functor.map_isIso (forget C) f)), inv f, ?_, ?_⟩
    · intro x
      simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
        ConcreteCategory.congr_hom (IsIso.hom_inv_id f) x
    · intro y
      simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
        ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y
  · rintro ⟨hbij, -⟩
    have : IsIso ((forget C).map f) := (isIso_iff_bijective _).2 hbij
    exact isIso_of_reflects_iso f (forget C)

/-- Categorical `P₁`–`P₂` from limit creation: any concrete category over `Type u` whose forgetful
functor creates `u`-small limits admits `u`-small products preserved by the forgetful functor. -/
lemma exists_concreteProduct_of_createsLimits {C : Type u'} [Category.{v} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] [CreatesLimitsOfSize.{u, u} (forget C)]
    {ι : Type u} (E : ι → C) :
    ∃ (P : C) (π : ∀ i, P ⟶ E i) (e : (forget C).obj P ≃ ∀ i, (forget C).obj (E i)),
      (∀ i x, (forget C).map (π i) x = e x i) ∧ Nonempty (IsLimit (Fan.mk P π)) := by
  have : HasLimitsOfSize.{u, u} C := hasLimits_of_hasLimits_createsLimits (forget C)
  have : PreservesLimitsOfSize.{u, u} (forget C) := inferInstance
  let P : C := ∏ᶜ E
  let π : ∀ i, P ⟶ E i := Pi.π E
  have hFan : IsLimit (Fan.mk P π) := productIsProduct E
  have hMap : IsLimit (Fan.mk ((forget C).obj P) (fun i ↦ (forget C).map (π i)) :
      Fan fun i ↦ (forget C).obj (E i)) := isLimitFanMkObjOfIsLimit (forget C) E π hFan
  have hSet : IsLimit (Fan.mk (∀ i, (forget C).obj (E i))
      (fun i ↦ (↾fun (x : ∀ j, (forget C).obj (E j)) ↦ x i)) :
      Fan fun i ↦ (forget C).obj (E i)) :=
    Fan.IsLimit.mk _ (fun s ↦ ↾fun x i ↦ s.proj i x) (fun _ _ ↦ rfl)
      (fun s m hm ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦
        ConcreteCategory.congr_hom (hm i) x)
  let e := (hMap.conePointUniqueUpToIso hSet).toEquiv
  refine ⟨P, π, e, fun i x ↦ ?_, ⟨hFan⟩⟩
  exact (ConcreteCategory.congr_hom (hMap.conePointUniqueUpToIso_hom_comp hSet ⟨i⟩) x).symm

/-- Categorical `S₁` + `I₁`–`I₂` for equalizers from limit creation: every `u`-small family of
parallel morphisms `f : ι → (E ⟶ Y)` admits a `(forget C)`-initial injection `m : Eq ⟶ E` whose
underlying range is `{ x | ∀ i j, f i x = f j x }`. -/
lemma exists_concreteWideEqualizer_of_createsLimits {C : Type u'} [Category.{v} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] [CreatesLimitsOfSize.{u, u} (forget C)]
    {ι : Type u} {E Y : C} (f : ι → (E ⟶ Y)) :
    ∃ (Eq : C) (m : Eq ⟶ E), IsInitialInjection (forget C) m ∧
      Set.range ((forget C).map m) = { x : (forget C).obj E | ∀ i j : ι, f i x = f j x } := by
  have : HasLimitsOfSize.{u, u} C := hasLimits_of_hasLimits_createsLimits (forget C)
  have : PreservesLimitsOfSize.{u, u} (forget C) := inferInstance
  have : HasEqualizers C := hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget C)
  have : CreatesLimitsOfShape WalkingParallelPair (forget C) :=
    createsLimitsOfShapeAsSmall (forget C) WalkingParallelPair
  have : PreservesLimitsOfShape WalkingParallelPair (forget C) := inferInstance
  let Q : C := ∏ᶜ fun _ : ι × ι ↦ Y
  let s₁ : E ⟶ Q := Pi.lift fun p ↦ f p.1
  let s₂ : E ⟶ Q := Pi.lift fun p ↦ f p.2
  let Eq : C := equalizer s₁ s₂
  let m : Eq ⟶ E := equalizer.ι s₁ s₂
  refine ⟨Eq, m, isInitialInjection_equalizer_iota (forget C) s₁ s₂, ?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩ i j
    have heq := ConcreteCategory.congr_hom (equalizer.condition s₁ s₂) w
    have hπ := congrArg (fun q ↦ (Pi.π (fun _ : ι × ι ↦ Y) (i, j)) q) heq
    have hs₁ := ConcreteCategory.congr_hom
      (Pi.lift_comp_π (fun p : ι × ι ↦ f p.1) (i, j)) (m w)
    have hs₂ := ConcreteCategory.congr_hom
      (Pi.lift_comp_π (fun p : ι × ι ↦ f p.2) (i, j)) (m w)
    simp only [CategoryTheory.comp_apply] at hπ hs₁ hs₂
    exact hs₁.symm.trans (hπ.trans hs₂)
  · intro hx
    have hcond : (forget C).map s₁ x = (forget C).map s₂ x := by
      have hFan : IsLimit (Fan.mk ((forget C).obj Q)
          (fun p : ι × ι ↦ (forget C).map (Pi.π (fun _ : ι × ι ↦ Y) p)) :
          Fan fun _ : ι × ι ↦ (forget C).obj Y) :=
        isLimitFanMkObjOfIsLimit (forget C) _ _ (productIsProduct _)
      let x₀ : PUnit.{u + 1} ⟶ (forget C).obj E := ↾fun _ ↦ x
      have hEqLift : x₀ ≫ (forget C).map s₁ = x₀ ≫ (forget C).map s₂ :=
        hFan.hom_ext fun ⟨p⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
          change (forget C).map (Pi.π _ p) ((forget C).map s₁ x) =
            (forget C).map (Pi.π _ p) ((forget C).map s₂ x)
          rw [← types_comp_apply ((forget C).map s₁), ← (forget C).map_comp,
            Pi.lift_comp_π, ← types_comp_apply ((forget C).map s₂), ← (forget C).map_comp,
            Pi.lift_comp_π]
          exact hx p.1 p.2
      exact ConcreteCategory.congr_hom hEqLift PUnit.unit
    have hfork : IsLimit (Fork.ofι ((forget C).map m) (by
        rw [← (forget C).map_comp, ← (forget C).map_comp, equalizer.condition]) :
        Fork ((forget C).map s₁) ((forget C).map s₂)) :=
      isLimitForkMapOfIsLimit (forget C) (equalizer.condition s₁ s₂) (equalizerIsEqualizer s₁ s₂)
    obtain ⟨w, hw, -⟩ := Types.unique_of_type_equalizer ((forget C).map m) _ hfork x hcond
    exact ⟨w, hw⟩

/-- Categorical `S₂` + `I₁`–`I₂` for intersections from limit creation: every `u`-small family of
`(forget C)`-initial injections `m i : A i ⟶ Y` admits a wide pullback with a `(forget C)`-initial
injection `w : W ⟶ Y` whose range is `⋂ i, Set.range ((forget C).map (m i))`. -/
lemma exists_concreteIntersection_of_createsLimits {C : Type u'} [Category.{v} C]
    {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory.{u} C FC] [CreatesLimitsOfSize.{u, u} (forget C)]
    {ι : Type u} {Y : C} {A : ι → C} (m : ∀ i, A i ⟶ Y)
    (hm : ∀ i, IsInitialInjection (forget C) (m i)) :
    ∃ (W : C) (w : W ⟶ Y), IsInitialInjection (forget C) w ∧
      Set.range ((forget C).map w) = ⋂ i, Set.range ((forget C).map (m i)) := by
  have : HasLimitsOfSize.{u, u} C := hasLimits_of_hasLimits_createsLimits (forget C)
  have : PreservesLimitsOfSize.{u, u} (forget C) := inferInstance
  have : HasWidePullback Y A m := inferInstance
  let W : C := Limits.widePullback Y A m
  let w : W ⟶ Y := WidePullback.base m
  refine ⟨W, w, isInitialInjection_widePullback_base (forget C) m hm, ?_⟩
  ext y
  simp only [Set.mem_range, Set.mem_iInter]
  constructor
  · rintro ⟨z, rfl⟩ i
    refine ⟨(forget C).map (WidePullback.π m i) z, ?_⟩
    rw [← types_comp_apply ((forget C).map (WidePullback.π m i)) ((forget C).map (m i)),
      ← (forget C).map_comp, WidePullback.π_arrow]
  · intro hy
    let hc : IsLimit ((forget C).mapCone (limit.cone (WidePullbackShape.wideCospan Y A m))) :=
      isLimitOfPreserves (forget C) (limit.isLimit _)
    let fSec : ∀ j : WidePullbackShape ι, ((WidePullbackShape.wideCospan Y A m) ⋙ forget C).obj j
      | none => y
      | some i => (hy i).choose
    have hfSec : fSec ∈ ((WidePullbackShape.wideCospan Y A m) ⋙ forget C).sections := by
      rintro j₁ j₂ k
      rcases k with j | i
      · simp only [WidePullbackShape.hom_id, CategoryTheory.Functor.map_id, types_id_apply]
      · change (forget C).map (m i) (hy i).choose = y
        exact (hy i).choose_spec
    let z := (Types.isLimitEquivSections hc).symm ⟨fSec, hfSec⟩
    exact ⟨z, Types.isLimitEquivSections_symm_apply hc ⟨fSec, hfSec⟩ none⟩

section StructureKindReconstruction

variable {C : Type (u + 1)} [LargeCategory C] {FC : C → C → Type*} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC]

/-- Chosen object in `C` with underlying set `Y` corresponding to an element of the shrunk fiber
`@Shrink.{u} { A : C // (forget C).obj A = Y } (hSmall Y)`. -/
noncomputable def fiberObj
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    {Y : Type u} (τ : @Shrink.{u} { A : C // (forget C).obj A = Y } (hSmall Y)) : C :=
  ((@equivShrink _ (hSmall Y)).symm τ).1

/-- The underlying set of `fiberObj hSmall τ` equals `Y`. -/
lemma fiberObj_car
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    {Y : Type u} (τ : @Shrink.{u} { A : C // (forget C).obj A = Y } (hSmall Y)) :
    (forget C).obj (fiberObj hSmall τ) = Y :=
  ((@equivShrink _ (hSmall Y)).symm τ).2

/-- Applying `fiberObj` to the shrunk image of `⟨A, hA⟩` recovers `A`. -/
lemma fiberObj_shrink
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    {Y : Type u} (A : C) (hA : (forget C).obj A = Y) :
    fiberObj hSmall (@equivShrink _ (hSmall Y) ⟨A, hA⟩) = A :=
  congrArg Subtype.val ((@equivShrink _ (hSmall Y)).symm_apply_apply ⟨A, hA⟩)

private lemma transport_iso_apply {A B : C} {Y₁ Y₂ : Type u}
    (eA : (forget C).obj A ≃ Y₁) (eB : (forget C).obj B ≃ Y₂) (e : Y₁ ≃ Y₂) (φ : A ≅ B)
    (hφ : ∀ x, eB ((forget C).map φ.hom x) = e (eA x)) :
    (∀ x, (forget C).map φ.hom (eA.symm x) = eB.symm (e x)) ∧
      (∀ y, (forget C).map φ.inv (eB.symm y) = eA.symm (e.symm y)) := by
  constructor
  · intro x
    apply eB.injective
    rw [hφ, eA.apply_symm_apply, eB.apply_symm_apply]
  · intro y
    apply eA.injective
    have hcomp : (forget C).map φ.hom ((forget C).map φ.inv (eB.symm y)) = eB.symm y := by
      rw [← types_comp_apply ((forget C).map φ.inv) ((forget C).map φ.hom),
        ← (forget C).map_comp, φ.inv_hom_id, (forget C).map_id, types_id_apply]
    have h2 : eB ((forget C).map φ.hom ((forget C).map φ.inv (eB.symm y))) =
        e (eA ((forget C).map φ.inv (eB.symm y))) := hφ _
    rw [hcomp, eB.apply_symm_apply] at h2
    have h3 : eA ((forget C).map φ.inv (eB.symm y)) = e.symm y :=
      e.injective (h2.symm.trans (e.apply_symm_apply y).symm)
    rw [h3, eA.apply_symm_apply]

/-- Canonical equivalence `(forget C).obj (fiberObj hSmall τ) ≃ Y` from `fiberObj_car`. -/
def fiberCast {hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y }}
    {Y : Type u} (τ : @Shrink.{u} { A : C // (forget C).obj A = Y } (hSmall Y)) :
    (forget C).obj (fiberObj hSmall τ) ≃ Y :=
  Equiv.cast (fiberObj_car hSmall τ)

private lemma cast_eq_map_eqToHom {A B : C} (h : A = B) (x : (forget C).obj A) :
    Equiv.cast (congrArg (forget C).obj h) x = (forget C).map (eqToHom h) x := by
  cases h
  simp

private lemma fiberCast_refl (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    (A : C)
    (x : (forget C).obj (fiberObj hSmall (@equivShrink _ (hSmall ((forget C).obj A)) ⟨A, rfl⟩))) :
    fiberCast (hSmall := hSmall) (@equivShrink _ (hSmall ((forget C).obj A)) ⟨A, rfl⟩) x =
      (forget C).map (eqToHom (fiberObj_shrink hSmall A rfl)) x := by
  have h := fiberObj_shrink hSmall A rfl
  have h_car : fiberObj_car hSmall (@equivShrink _ (hSmall ((forget C).obj A)) ⟨A, rfl⟩) =
      congrArg (forget C).obj h := Subsingleton.elim _ _
  change Equiv.cast (fiberObj_car hSmall _) x = (forget C).map (eqToHom h) x
  rw [h_car]
  exact cast_eq_map_eqToHom h x

private lemma eq_cast_rec {α β : Type u} (h : α = β) (y : β) :
    Equiv.cast h (h.symm ▸ y) = y := by
  cases h
  rfl

/-- Construct a Samuel `StructureKind` from a fiber-small concrete category `C` over `Type u`. -/
noncomputable def structureKindOfConcreteCategory
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y }) :
    StructureKind.{u} where
  Struct Y := @Shrink.{u} { A : C // (forget C).obj A = Y } (hSmall Y)
  Hom {Y₁ Y₂} τ₁ τ₂ :=
    { f : Y₁ → Y₂ | ∃ g : fiberObj hSmall τ₁ ⟶ fiberObj hSmall τ₂,
      ∀ x : Y₁, f x = fiberCast τ₂ ((forget C).map g ((fiberCast τ₁).symm x)) }
  Iso {Y₁ Y₂} τ₁ τ₂ :=
    { f : Y₁ → Y₂ | ∃ h : Function.Bijective f,
      (∃ g : fiberObj hSmall τ₁ ⟶ fiberObj hSmall τ₂,
        ∀ x : Y₁, f x = fiberCast τ₂ ((forget C).map g ((fiberCast τ₁).symm x))) ∧
      (∃ g' : fiberObj hSmall τ₂ ⟶ fiberObj hSmall τ₁,
        ∀ y : Y₂, Function.surjInv h.2 y =
          fiberCast τ₁ ((forget C).map g' ((fiberCast τ₂).symm y))) }
  iso_bijective hf := hf.1
  id_mem_iso τ := ⟨Function.bijective_id,
    ⟨𝟙 (fiberObj hSmall τ), fun x ↦ by
      rw [CategoryTheory.Functor.map_id, types_id_apply, Equiv.apply_symm_apply]; rfl⟩,
    ⟨𝟙 (fiberObj hSmall τ), fun y ↦ by
      rw [CategoryTheory.Functor.map_id, types_id_apply, Equiv.apply_symm_apply]
      exact Function.surjInv_eq Function.bijective_id.2 y⟩⟩
  iso_subset_hom hf := hf.2.1
  comp_mem_hom {Y₁ Y₂ Y₃ τ₁ τ₂ τ₃ f g} hf hg := by
    obtain ⟨f', hf'⟩ := hf
    obtain ⟨g', hg'⟩ := hg
    refine ⟨f' ≫ g', fun x ↦ ?_⟩
    rw [Function.comp_apply, hf' x, hg', Equiv.symm_apply_apply, Functor.map_comp,
      types_comp_apply]
  mem_iso_iff {Y₁ Y₂ τ₁ τ₂} e := by
    constructor
    · rintro ⟨h, hf, g', hg'⟩
      refine ⟨hf, g', fun y ↦ ?_⟩
      have hs : e.symm y = Function.surjInv h.2 y :=
        e.injective ((e.apply_symm_apply y).trans (Function.surjInv_eq h.2 y).symm)
      exact hs.trans (hg' y)
    · rintro ⟨hf, g', hg'⟩
      refine ⟨e.bijective, hf, g', fun y ↦ ?_⟩
      have hs : Function.surjInv e.bijective.2 y = e.symm y :=
        e.injective ((Function.surjInv_eq e.bijective.2 y).trans (e.apply_symm_apply y).symm)
      exact hs.trans (hg' y)

private lemma fiberCast_transport_eqToIso
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    {Y : Type u} {B : C} (hB : (forget C).obj B = Y)
    (τ : @Shrink.{u} { A : C // (forget C).obj A = Y } (hSmall Y))
    (hEq : fiberObj hSmall τ = B) (z : (forget C).obj B) :
    fiberCast (hSmall := hSmall) τ ((forget C).map (eqToHom hEq.symm) z) = Equiv.cast hB z := by
  have h_car : fiberObj_car hSmall τ = (congrArg (forget C).obj hEq).trans hB :=
    Subsingleton.elim _ _
  simp only [fiberCast]
  rw [h_car]
  clear h_car
  cases hEq
  simp

/-- Under transportability along bijections, `structureKindOfConcreteCategory` satisfies
`IsTransportable`. -/
lemma isTransportable_structureKindOfConcreteCategory
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    (hTrans : ∀ (A : C) {Y : Type u} (e : (forget C).obj A ≃ Y),
      ∃ (B : C) (hB : (forget C).obj B = Y) (φ : A ≅ B),
        ∀ x, (forget C).map φ.hom x = hB.symm ▸ e x) :
    IsTransportable (structureKindOfConcreteCategory hSmall) := by
  refine (isTransportable_iff _).2 fun {Y₁ Y₂} τ₁ e ↦ ?_
  let A := fiberObj hSmall τ₁
  let e' : (forget C).obj A ≃ Y₂ := (fiberCast τ₁).trans e
  obtain ⟨B, hB, φ, hφ⟩ := hTrans A e'
  let τ₂ : (structureKindOfConcreteCategory hSmall).Struct Y₂ :=
    @equivShrink _ (hSmall Y₂) ⟨B, hB⟩
  have hEq : fiberObj hSmall τ₂ = B := fiberObj_shrink hSmall B hB
  let φ' : A ≅ fiberObj hSmall τ₂ := φ ≪≫ eqToIso hEq.symm
  have hφ' : ∀ x, fiberCast τ₂ ((forget C).map φ'.hom x) = e (fiberCast τ₁ x) := fun x ↦ by
    have hcomp : (forget C).map φ'.hom x =
        (forget C).map (eqToHom hEq.symm) ((forget C).map φ.hom x) := by
      simp [φ']
    rw [hcomp, fiberCast_transport_eqToIso hSmall hB τ₂ hEq, hφ x, eq_cast_rec]
    rfl
  obtain ⟨hHom, hInv⟩ := transport_iso_apply (fiberCast τ₁) (fiberCast τ₂) e φ' hφ'
  refine ⟨τ₂, ((structureKindOfConcreteCategory hSmall).mem_iso_iff (τ₁ := τ₁) (τ₂ := τ₂) e).2
    ⟨⟨φ'.hom, fun x ↦ by rw [hHom x, Equiv.apply_symm_apply]⟩,
      ⟨φ'.inv, fun y ↦ by rw [hInv y, Equiv.apply_symm_apply]⟩⟩⟩

/-- When `forget C` creates small limits, `forget (TSet (structureKindOfConcreteCategory hSmall))`
reflects isomorphisms. -/
lemma reflectsIsomorphisms_structureKindOfConcreteCategory
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y }) :
    (forget (TSet (structureKindOfConcreteCategory hSmall))).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    have hbij : Function.Bijective (f : A.carrier → B.carrier) := (isIso_iff_bijective _).1 hf
    obtain ⟨g, hg⟩ := f.mem_hom
    have hfg_eq : ∀ y, fiberCast (hSmall := hSmall) B.struct ((forget C).map g y) =
        f (fiberCast (hSmall := hSmall) A.struct y) := fun y ↦ by
      have h1 := hg (fiberCast A.struct y)
      change f (fiberCast A.struct y) =
        fiberCast B.struct
          ((forget C).map g ((fiberCast A.struct).symm (fiberCast A.struct y))) at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    have hgbij : Function.Bijective ((forget C).map g) := by
      have heq : (forget C).map g =
          fun y ↦ (fiberCast (hSmall := hSmall) B.struct).symm
            (f (fiberCast (hSmall := hSmall) A.struct y)) := by
        funext y
        apply (fiberCast (hSmall := hSmall) B.struct).injective
        rw [Equiv.apply_symm_apply, hfg_eq y]
      rw [heq]
      exact (fiberCast (hSmall := hSmall) B.struct).symm.bijective.comp
        (hbij.comp (fiberCast (hSmall := hSmall) A.struct).bijective)
    have : (forget C).ReflectsIsomorphisms := reflectsIsomorphisms_of_createsLimitsOfSize.{u} _
    have : IsIso ((forget C).map g) := (isIso_iff_bijective _).2 hgbij
    have : IsIso g := isIso_of_reflects_iso g (forget C)
    refine (TSet.isIso_iff_mem_iso f).2 ⟨hbij, ⟨g, hg⟩, ⟨inv g, fun y ↦ ?_⟩⟩
    have hfg : f (fiberCast (hSmall := hSmall) A.struct
        ((forget C).map (inv g) ((fiberCast (hSmall := hSmall) B.struct).symm y))) = y := by
      rw [← hfg_eq, ← types_comp_apply ((forget C).map (inv g)) ((forget C).map g),
        ← (forget C).map_comp, IsIso.inv_hom_id, (forget C).map_id, types_id_apply,
        Equiv.apply_symm_apply]
    exact hbij.injective ((Function.surjInv_eq hbij.2 y).trans hfg.symm)

private lemma isTClosed_of_initialInjection
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    (hTrans : ∀ (A : C) {Y : Type u} (e : (forget C).obj A ≃ Y),
      ∃ (B : C) (hB : (forget C).obj B = Y) (φ : A ≅ B),
        ∀ x, (forget C).map φ.hom x = hB.symm ▸ e x)
    (Y : TSet (structureKindOfConcreteCategory hSmall)) (S : Set Y.carrier)
    (W : C) (w : W ⟶ fiberObj hSmall Y.struct)
    (hw_init : IsInitialInjection (forget C) w)
    (hw_range : Set.range ((forget C).map w) =
      { u : (forget C).obj (fiberObj hSmall Y.struct) |
        fiberCast (hSmall := hSmall) Y.struct u ∈ S }) :
    IsTClosed Y S := by
  have hw_set : ∀ a : (forget C).obj W,
      fiberCast (hSmall := hSmall) Y.struct ((forget C).map w a) ∈ S := fun a ↦ by
    have hmem : (forget C).map w a ∈ Set.range ((forget C).map w) := ⟨a, rfl⟩
    rwa [hw_range] at hmem
  have hsurj : Function.Surjective (fun a : (forget C).obj W ↦
      (⟨fiberCast (hSmall := hSmall) Y.struct ((forget C).map w a), hw_set a⟩ : S)) := by
    rintro ⟨y, hy⟩
    have hmem : (fiberCast (hSmall := hSmall) Y.struct).symm y ∈ Set.range ((forget C).map w) := by
      rw [hw_range]
      change fiberCast (hSmall := hSmall) Y.struct
        ((fiberCast (hSmall := hSmall) Y.struct).symm y) ∈ S
      rwa [Equiv.apply_symm_apply]
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, Subtype.ext ?_⟩
    change fiberCast (hSmall := hSmall) Y.struct ((forget C).map w a) = y
    rw [ha, Equiv.apply_symm_apply]
  have hinj : Function.Injective (fun a : (forget C).obj W ↦
      (⟨fiberCast (hSmall := hSmall) Y.struct ((forget C).map w a), hw_set a⟩ : S)) :=
    fun _ _ ha ↦
      hw_init.injective ((fiberCast (hSmall := hSmall) Y.struct).injective (Subtype.ext_iff.1 ha))
  let eW : (forget C).obj W ≃ S := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  obtain ⟨B, hB, φ, hφ⟩ := hTrans W eW
  let τ' : (structureKindOfConcreteCategory hSmall).Struct S := @equivShrink _ (hSmall S) ⟨B, hB⟩
  have hEqB : fiberObj hSmall τ' = B := fiberObj_shrink hSmall B hB
  let φ' : W ≅ fiberObj hSmall τ' := φ ≪≫ eqToIso hEqB.symm
  have hφ' : ∀ x, fiberCast (hSmall := hSmall) τ' ((forget C).map φ'.hom x) =
      eW (Equiv.refl _ x) := fun x ↦ by
    have hcomp : (forget C).map φ'.hom x =
        (forget C).map (eqToHom hEqB.symm) ((forget C).map φ.hom x) := by
      simp [φ']
    rw [hcomp, fiberCast_transport_eqToIso hSmall hB τ' hEqB, hφ x, eq_cast_rec]
    rfl
  obtain ⟨_, hInv⟩ := transport_iso_apply (Equiv.refl _) (fiberCast τ') eW φ' hφ'
  refine ⟨τ', (isInduced_iff Y S τ').2 ⟨?_, ?_⟩⟩
  · refine ⟨φ'.inv ≫ w, fun z ↦ ?_⟩
    rw [Functor.map_comp, types_comp_apply, hInv z]
    exact (congrArg Subtype.val (eW.apply_symm_apply z)).symm
  · intro F k hk
    obtain ⟨gk, hgk⟩ := k.mem_hom
    have hrange : Set.range ((forget C).map gk) ⊆ Set.range ((forget C).map w) := by
      rintro _ ⟨x, rfl⟩
      rw [hw_range]
      change fiberCast (hSmall := hSmall) Y.struct ((forget C).map gk x) ∈ S
      have hkx : fiberCast (hSmall := hSmall) Y.struct ((forget C).map gk x) =
          k (fiberCast (hSmall := hSmall) F.struct x) := by
        have hgx := hgk (fiberCast F.struct x)
        change k (fiberCast F.struct x) =
          fiberCast Y.struct
            ((forget C).map gk ((fiberCast F.struct).symm (fiberCast F.struct x))) at hgx
        rw [Equiv.symm_apply_apply] at hgx
        exact hgx.symm
      rw [hkx]
      exact hk _
    obtain ⟨l, hl, -⟩ := hw_init.existsUnique_factor gk hrange
    refine ⟨l ≫ φ'.hom, fun x ↦ Subtype.ext ?_⟩
    change (⟨k x, hk x⟩ : S).1 =
      (fiberCast τ' ((forget C).map (l ≫ φ'.hom) ((fiberCast F.struct).symm x))).1
    rw [Functor.map_comp, types_comp_apply, hφ' ((forget C).map l ((fiberCast F.struct).symm x))]
    have hhl := ConcreteCategory.congr_hom hl ((fiberCast F.struct).symm x)
    have hhl' : (forget C).map w ((forget C).map l ((fiberCast F.struct).symm x)) =
        (forget C).map gk ((fiberCast F.struct).symm x) := by
      have h1 : (forget C).map w ((forget C).map l ((fiberCast F.struct).symm x)) =
          (forget C).map (l ≫ w) ((fiberCast F.struct).symm x) := by
        rw [(forget C).map_comp, types_comp_apply]
      exact h1.trans hhl
    have hgx := hgk x
    change k x = fiberCast Y.struct ((forget C).map gk ((fiberCast F.struct).symm x)) at hgx
    have heW_val : (eW (Equiv.refl _ ((forget C).map l ((fiberCast F.struct).symm x)))).1 =
        k x := by
      change fiberCast Y.struct
        ((forget C).map w ((forget C).map l ((fiberCast F.struct).symm x))) = k x
      rw [hhl', ← hgx]
    exact heW_val.symm

/-- Under limit creation, small fibers, and transportability along bijections,
`structureKindOfConcreteCategory hSmall` satisfies Samuel's `IsSamuelStructure` axioms `S₁`–`S₂`,
`P₁`–`P₂`. -/
lemma isSamuelStructure_structureKindOfConcreteCategory
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    (hTrans : ∀ (A : C) {Y : Type u} (e : (forget C).obj A ≃ Y),
      ∃ (B : C) (hB : (forget C).obj B = Y) (φ : A ≅ B),
        ∀ x, (forget C).map φ.hom x = hB.symm ▸ e x) :
    IsSamuelStructure (structureKindOfConcreteCategory hSmall) := by
  let K := structureKindOfConcreteCategory hSmall
  have : HasLimitsOfSize.{u, u} C := hasLimits_of_hasLimits_createsLimits (forget C)
  have : PreservesLimitsOfSize.{u, u} (forget C) := inferInstance
  have : (forget C).ReflectsIsomorphisms := reflectsIsomorphisms_of_createsLimitsOfSize.{u} _
  refine ⟨?_, ?_, ?_⟩
  · intro ι E Y f
    choose g hg using fun i ↦ (f i).mem_hom
    obtain ⟨Eq, m, hm_init, hm_range⟩ := exists_concreteWideEqualizer_of_createsLimits g
    refine isTClosed_of_initialInjection hSmall hTrans E _ Eq m hm_init ?_
    rw [hm_range]
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hu i j
      have hi := hg i (fiberCast E.struct u)
      have hj := hg j (fiberCast E.struct u)
      change f i _ =
        fiberCast Y.struct
          ((forget C).map (g i) ((fiberCast E.struct).symm (fiberCast E.struct u))) at hi
      change f j _ =
        fiberCast Y.struct
          ((forget C).map (g j) ((fiberCast E.struct).symm (fiberCast E.struct u))) at hj
      rw [Equiv.symm_apply_apply] at hi hj
      rw [hi, hj]
      exact congrArg (fiberCast Y.struct) (hu i j)
    · intro hx i j
      apply (fiberCast (hSmall := hSmall) Y.struct).injective
      have hfi : fiberCast Y.struct ((forget C).map (g i) u) = f i (fiberCast E.struct u) := by
        have hi := hg i (fiberCast E.struct u)
        change f i _ =
          fiberCast Y.struct
            ((forget C).map (g i) ((fiberCast E.struct).symm (fiberCast E.struct u))) at hi
        rw [Equiv.symm_apply_apply] at hi
        exact hi.symm
      have hfj : fiberCast Y.struct ((forget C).map (g j) u) = f j (fiberCast E.struct u) := by
        have hj := hg j (fiberCast E.struct u)
        change f j _ =
          fiberCast Y.struct
            ((forget C).map (g j) ((fiberCast E.struct).symm (fiberCast E.struct u))) at hj
        rw [Equiv.symm_apply_apply] at hj
        exact hj.symm
      change fiberCast Y.struct ((forget C).map (g i) u) =
        fiberCast Y.struct ((forget C).map (g j) u)
      rw [hfi, hfj, hx i j]
  · intro ι Y Z hZ
    choose τᵢ hIndᵢ using hZ
    have hMem : ∀ i, Subtype.val ∈ K.Hom (τᵢ i) Y.struct := fun i ↦
      ((isInduced_iff Y (Z i) (τᵢ i)).1 (hIndᵢ i)).1
    choose mᵢ hmᵢ using hMem
    have hm_inj : ∀ i, Function.Injective ((forget C).map (mᵢ i)) := fun i w₁ w₂ hw ↦ by
      have h1 := hmᵢ i (fiberCast (τᵢ i) w₁)
      have h2 := hmᵢ i (fiberCast (τᵢ i) w₂)
      rw [Equiv.symm_apply_apply] at h1 h2
      have hsub : fiberCast (τᵢ i) w₁ = fiberCast (τᵢ i) w₂ :=
        Subtype.ext (h1.trans ((congrArg (fiberCast Y.struct) hw).trans h2.symm))
      exact (fiberCast (hSmall := hSmall) (τᵢ i)).injective hsub
    have hm_init : ∀ i, IsInitialInjection (forget C) (mᵢ i) := fun i ↦
      isInitialInjection_of_injective (forget C) (mᵢ i) (hm_inj i)
    obtain ⟨W, w, hw_init, hw_range⟩ := exists_concreteIntersection_of_createsLimits mᵢ hm_init
    have hm_r : ∀ i, Set.range ((forget C).map (mᵢ i)) =
        { u | fiberCast (hSmall := hSmall) Y.struct u ∈ Z i } := fun i ↦ by
      ext u
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, rfl⟩
        have ha := hmᵢ i (fiberCast (τᵢ i) a)
        rw [Equiv.symm_apply_apply] at ha
        rw [← ha]
        exact (fiberCast (τᵢ i) a).2
      · intro hu
        let zu : Z i := ⟨fiberCast Y.struct u, hu⟩
        refine ⟨(fiberCast (τᵢ i)).symm zu, ?_⟩
        apply (fiberCast (hSmall := hSmall) Y.struct).injective
        exact (hmᵢ i zu).symm
    refine isTClosed_of_initialInjection hSmall hTrans Y _ W w hw_init ?_
    rw [hw_range]
    ext u
    simp only [Set.mem_iInter, hm_r, Set.mem_ofPred_eq]
  · intro ι E
    obtain ⟨P, π, e, he, ⟨hFan⟩⟩ :=
      exists_concreteProduct_of_createsLimits (C := C) (fun i ↦ fiberObj hSmall (E i).struct)
    let eCar : (forget C).obj P ≃ ∀ i, (E i).carrier :=
      e.trans (Equiv.piCongrRight fun i ↦ fiberCast (hSmall := hSmall) (E i).struct)
    obtain ⟨B, hB, φ, hφ⟩ := hTrans P eCar
    let τ : K.Struct (∀ i, (E i).carrier) := @equivShrink _ (hSmall _) ⟨B, hB⟩
    have hEqB : fiberObj hSmall τ = B := fiberObj_shrink hSmall B hB
    let φ' : P ≅ fiberObj hSmall τ := φ ≪≫ eqToIso hEqB.symm
    have hφ' : ∀ x, fiberCast (hSmall := hSmall) τ ((forget C).map φ'.hom x) =
        eCar (Equiv.refl _ x) := fun x ↦ by
      have hcomp : (forget C).map φ'.hom x =
          (forget C).map (eqToHom hEqB.symm) ((forget C).map φ.hom x) := by
        simp [φ']
      rw [hcomp, fiberCast_transport_eqToIso hSmall hB τ hEqB, hφ x, eq_cast_rec]
      rfl
    obtain ⟨_, hInv⟩ := transport_iso_apply (Equiv.refl _) (fiberCast τ) eCar φ' hφ'
    refine ⟨τ, (isProductStruct_iff K E τ).2 ⟨?_, ?_⟩⟩
    · intro i
      refine ⟨φ'.inv ≫ π i, fun x ↦ ?_⟩
      change x i = fiberCast (E i).struct
        ((forget C).map (φ'.inv ≫ π i) ((fiberCast τ).symm x))
      rw [Functor.map_comp, types_comp_apply, hInv x]
      change x i = fiberCast (E i).struct ((forget C).map (π i) (eCar.symm x))
      rw [he i (eCar.symm x)]
      have h2 := congrFun (eCar.apply_symm_apply x) i
      simp only [eCar, Equiv.trans_apply, Equiv.piCongrRight_apply] at h2
      exact h2.symm
    · intro X f
      choose g hg using fun i ↦ (f i).mem_hom
      let u := Fan.IsLimit.lift hFan g
      refine ⟨u ≫ φ'.hom, fun x ↦ funext fun i ↦ ?_⟩
      rw [Functor.map_comp, types_comp_apply,
        hφ' ((forget C).map u ((fiberCast X.struct).symm x))]
      have hfac := ConcreteCategory.congr_hom (Fan.IsLimit.fac hFan g i)
        ((fiberCast X.struct).symm x)
      have hfac' : (forget C).map (π i) ((forget C).map u ((fiberCast X.struct).symm x)) =
          (forget C).map (g i) ((fiberCast X.struct).symm x) := by
        have h1 : (forget C).map (π i) ((forget C).map u ((fiberCast X.struct).symm x)) =
            (forget C).map (u ≫ π i) ((fiberCast X.struct).symm x) := by
          rw [(forget C).map_comp, types_comp_apply]
        exact h1.trans hfac
      change (fun j ↦ f j x) i =
        (eCar (Equiv.refl _ ((forget C).map u ((fiberCast X.struct).symm x)))) i
      simp only [Equiv.refl_apply, eCar, Equiv.trans_apply, Equiv.piCongrRight_apply,
        Pi.map_apply]
      have heu : e ((forget C).map u ((fiberCast X.struct).symm x)) i =
          (forget C).map (g i) ((fiberCast X.struct).symm x) := by
        rw [← he i, hfac']
      rw [heu]
      exact hg i x

private lemma eq_map_choose (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    {A B : TSet (structureKindOfConcreteCategory hSmall)} (f : A ⟶ B)
    (x : (forget C).obj (fiberObj hSmall A.struct)) :
    (forget C).map f.mem_hom.choose x =
      (fiberCast (hSmall := hSmall) B.struct).symm
        (f (fiberCast (hSmall := hSmall) A.struct x)) := by
  apply (fiberCast (hSmall := hSmall) B.struct).injective
  have hf := f.mem_hom.choose_spec (fiberCast A.struct x)
  change f (fiberCast A.struct x) =
    fiberCast B.struct
      ((forget C).map f.mem_hom.choose ((fiberCast A.struct).symm (fiberCast A.struct x))) at hf
  rw [Equiv.apply_symm_apply, hf, Equiv.symm_apply_apply]

/-- Helper showing `(forget C).map f` is a morphism in `structureKindOfConcreteCategory`. -/
lemma inverse_hom_mem (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    {A B : C} (f : A ⟶ B) :
    ((forget C).map f : (forget C).obj A → (forget C).obj B) ∈
      (structureKindOfConcreteCategory hSmall).Hom
        (@equivShrink _ (hSmall ((forget C).obj A)) ⟨A, rfl⟩)
        (@equivShrink _ (hSmall ((forget C).obj B)) ⟨B, rfl⟩) := by
  have hA := fiberObj_shrink hSmall A rfl
  have hB := fiberObj_shrink hSmall B rfl
  refine ⟨eqToHom hA ≫ f ≫ eqToHom hB.symm, fun x ↦ ?_⟩
  rw [Functor.map_comp, types_comp_apply, Functor.map_comp, types_comp_apply]
  have h1 : (fiberCast (hSmall := hSmall)
      (@equivShrink _ (hSmall ((forget C).obj A)) ⟨A, rfl⟩)).symm x =
      (forget C).map (eqToHom hA.symm) x := by
    apply (fiberCast (hSmall := hSmall) _).injective
    rw [Equiv.apply_symm_apply, fiberCast_refl,
      ← types_comp_apply ((forget C).map (eqToHom hA.symm)), ← (forget C).map_comp,
      eqToHom_trans, eqToHom_refl, (forget C).map_id, types_id_apply]
  have h2 : ∀ z : (forget C).obj B,
      fiberCast (hSmall := hSmall) (@equivShrink _ (hSmall ((forget C).obj B)) ⟨B, rfl⟩)
        ((forget C).map (eqToHom hB.symm) z) = z := fun z ↦ by
    rw [fiberCast_refl, ← types_comp_apply ((forget C).map (eqToHom hB.symm)),
      ← (forget C).map_comp, eqToHom_trans, eqToHom_refl, (forget C).map_id, types_id_apply]
  rw [h1, ← types_comp_apply ((forget C).map (eqToHom hA.symm)), ← (forget C).map_comp,
    eqToHom_trans, eqToHom_refl, (forget C).map_id, types_id_apply, h2]

/-- Membership proof for the unit morphism into `fiberObj hSmall A.struct`. -/
lemma unit_hom_mem (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    (A : TSet (structureKindOfConcreteCategory hSmall)) :
    (fun x : A.carrier ↦ (fiberCast (hSmall := hSmall) A.struct).symm x) ∈
      (structureKindOfConcreteCategory hSmall).Hom A.struct
        (@equivShrink _ (hSmall _) ⟨fiberObj hSmall A.struct, rfl⟩) := by
  have hRec := fiberObj_shrink hSmall (fiberObj hSmall A.struct) rfl
  refine ⟨eqToHom hRec.symm, fun x ↦ ?_⟩
  have h2 : ∀ z : (forget C).obj (fiberObj hSmall A.struct),
      fiberCast (hSmall := hSmall) (@equivShrink _ (hSmall _) ⟨fiberObj hSmall A.struct, rfl⟩)
        ((forget C).map (eqToHom hRec.symm) z) = z := fun z ↦ by
    rw [fiberCast_refl, ← types_comp_apply ((forget C).map (eqToHom hRec.symm)),
      ← (forget C).map_comp, eqToHom_trans, eqToHom_refl, (forget C).map_id, types_id_apply]
  rw [h2]

/-- Component of the unit isomorphism for `equivalenceOfStructureKindOfConcreteCategory`. -/
noncomputable def equivalenceUnitIsoComponent
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (A : TSet (structureKindOfConcreteCategory hSmall)) :
    A ≅ ⟨(forget C).obj (fiberObj hSmall A.struct),
      @equivShrink _ (hSmall _) ⟨fiberObj hSmall A.struct, rfl⟩⟩ := by
  let φ : A ⟶ ⟨(forget C).obj (fiberObj hSmall A.struct),
      @equivShrink _ (hSmall _) ⟨fiberObj hSmall A.struct, rfl⟩⟩ :=
    ⟨fun x ↦ (fiberCast (hSmall := hSmall) A.struct).symm x, unit_hom_mem hSmall A⟩
  have : (forget (TSet (structureKindOfConcreteCategory hSmall))).ReflectsIsomorphisms :=
    reflectsIsomorphisms_structureKindOfConcreteCategory hSmall
  have : IsIso ((forget (TSet (structureKindOfConcreteCategory hSmall))).map φ) :=
    (isIso_iff_bijective _).2 (fiberCast (hSmall := hSmall) A.struct).symm.bijective
  exact @asIso _ _ _ _ φ
    (isIso_of_reflects_iso φ (forget (TSet (structureKindOfConcreteCategory hSmall))))

/-- Underlying morphism of `equivalenceUnitIsoComponent hSmall A`. -/
lemma equivalenceUnitIsoComponent_hom
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (A : TSet (structureKindOfConcreteCategory hSmall)) :
    (equivalenceUnitIsoComponent hSmall A).hom =
      ⟨fun x ↦ (fiberCast (hSmall := hSmall) A.struct).symm x, unit_hom_mem hSmall A⟩ :=
  rfl

/-- Proof of the triangle identity for `equivalenceOfStructureKindOfConcreteCategory`. -/
lemma equivalence_unitIso_hom_comp_counitIso_hom
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y })
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (A : TSet (structureKindOfConcreteCategory hSmall)) :
    (equivalenceUnitIsoComponent hSmall A).hom.mem_hom.choose ≫
        eqToHom (fiberObj_shrink hSmall (fiberObj hSmall A.struct) rfl) =
      𝟙 (fiberObj hSmall A.struct) := by
  apply (forget C).map_injective
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let A₀ := fiberObj hSmall A.struct
  let τ' : (structureKindOfConcreteCategory hSmall).Struct ((forget C).obj A₀) :=
    @equivShrink _ (hSmall _) ⟨A₀, rfl⟩
  let φ : A ⟶ ⟨(forget C).obj A₀, τ'⟩ :=
    ⟨fun x ↦ (fiberCast (hSmall := hSmall) A.struct).symm x, unit_hom_mem hSmall A⟩
  have hRec := fiberObj_shrink hSmall A₀ rfl
  rw [Functor.map_comp, types_comp_apply, CategoryTheory.Functor.map_id, types_id_apply,
    equivalenceUnitIsoComponent_hom]
  have hEq := eq_map_choose hSmall φ z
  change (forget C).map φ.mem_hom.choose z = (fiberCast τ').symm
    ((fiberCast A.struct).symm (fiberCast A.struct z)) at hEq
  rw [Equiv.symm_apply_apply] at hEq
  change (forget C).map (eqToHom hRec) ((forget C).map φ.mem_hom.choose z) = z
  rw [hEq, ← fiberCast_refl (C := C) hSmall A₀, Equiv.apply_symm_apply]

/-- Concrete equivalence of categories `TSet (structureKindOfConcreteCategory hSmall) ≌ C`. -/
noncomputable def equivalenceOfStructureKindOfConcreteCategory
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y }) :
    TSet (structureKindOfConcreteCategory hSmall) ≌ C :=
  let F : TSet (structureKindOfConcreteCategory hSmall) ⥤ C :=
    { obj A := fiberObj hSmall A.struct
      map {A B} f := f.mem_hom.choose
      map_id A := by
        apply (forget C).map_injective
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        rw [eq_map_choose hSmall (𝟙 A) x, CategoryTheory.Functor.map_id, types_id_apply]
        exact (fiberCast (hSmall := hSmall) A.struct).symm_apply_apply x
      map_comp {A B D} f g := by
        apply (forget C).map_injective
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        rw [Functor.map_comp, types_comp_apply, eq_map_choose hSmall (f ≫ g) x,
          eq_map_choose hSmall f x, eq_map_choose hSmall g _, Equiv.apply_symm_apply]
        rfl }
  let G : C ⥤ TSet (structureKindOfConcreteCategory hSmall) :=
    { obj A := ⟨(forget C).obj A, @equivShrink _ (hSmall ((forget C).obj A)) ⟨A, rfl⟩⟩
      map {A B} f := ⟨(forget C).map f, inverse_hom_mem hSmall f⟩
      map_id _ := TSetHom.ext (funext fun x ↦ by
        change ((forget C).map (𝟙 _)) x = id x
        rw [CategoryTheory.Functor.map_id, types_id_apply]
        rfl)
      map_comp _ _ := TSetHom.ext (funext fun x ↦ by
        change ((forget C).map (_ ≫ _)) x = ((forget C).map _) ((forget C).map _ x)
        rw [Functor.map_comp, types_comp_apply]) }
  let η : 𝟭 (TSet (structureKindOfConcreteCategory hSmall)) ≅ F ⋙ G :=
    NatIso.ofComponents (equivalenceUnitIsoComponent hSmall) fun {A B} f ↦
      TSetHom.ext (funext fun x ↦ by
        apply (fiberCast (hSmall := hSmall) B.struct).injective
        change (fiberCast B.struct) (((equivalenceUnitIsoComponent hSmall B).hom) (f x)) =
          (fiberCast B.struct) ((forget C).map f.mem_hom.choose
            (((equivalenceUnitIsoComponent hSmall A).hom) x))
        rw [equivalenceUnitIsoComponent_hom, equivalenceUnitIsoComponent_hom]
        change (fiberCast B.struct) ((fiberCast B.struct).symm (f x)) =
          (fiberCast B.struct) ((forget C).map f.mem_hom.choose ((fiberCast A.struct).symm x))
        rw [Equiv.apply_symm_apply]
        have hf := f.mem_hom.choose_spec x
        change f x = _ at hf
        exact hf)
  let ε : G ⋙ F ≅ 𝟭 C :=
    NatIso.ofComponents (fun A ↦ eqToIso (fiberObj_shrink hSmall A rfl)) fun {A B} f ↦ by
      apply (forget C).map_injective
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      have hA := fiberObj_shrink hSmall A rfl
      have hB := fiberObj_shrink hSmall B rfl
      let A' : TSet (structureKindOfConcreteCategory hSmall) :=
        ⟨(forget C).obj A, @equivShrink _ (hSmall ((forget C).obj A)) ⟨A, rfl⟩⟩
      let B' : TSet (structureKindOfConcreteCategory hSmall) :=
        ⟨(forget C).obj B, @equivShrink _ (hSmall ((forget C).obj B)) ⟨B, rfl⟩⟩
      let m : A' ⟶ B' := ⟨(forget C).map f, inverse_hom_mem hSmall f⟩
      change (forget C).map (m.mem_hom.choose ≫ eqToHom hB) x =
        (forget C).map (eqToHom hA ≫ f) x
      rw [Functor.map_comp, Functor.map_comp, types_comp_apply, types_comp_apply,
        eq_map_choose hSmall m x, ← fiberCast_refl (C := C) hSmall B, Equiv.apply_symm_apply]
      change (forget C).map f (fiberCast A'.struct x) =
        (forget C).map f ((forget C).map (eqToHom hA) x)
      rw [fiberCast_refl (C := C) hSmall A]
  { functor := F
    inverse := G
    unitIso := η
    counitIso := ε
    functor_unitIso_comp := fun A ↦ equivalence_unitIso_hom_comp_counitIso_hom hSmall A }

/-- The forward functor of `equivalenceOfStructureKindOfConcreteCategory` commutes with forgetful
functors up to natural isomorphism. -/
noncomputable def equivalenceOfStructureKindOfConcreteCategory_functor_comp_forget
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y }) :
    (equivalenceOfStructureKindOfConcreteCategory hSmall).functor ⋙ forget C ≅
      forget (TSet (structureKindOfConcreteCategory hSmall)) :=
  NatIso.ofComponents (fun A ↦ (fiberCast (hSmall := hSmall) A.struct).toIso) fun {A B} f ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ by
      change fiberCast (hSmall := hSmall) B.struct ((forget C).map f.mem_hom.choose x) =
        f (fiberCast (hSmall := hSmall) A.struct x)
      rw [eq_map_choose hSmall f x, Equiv.apply_symm_apply]

/-- The inverse functor of `equivalenceOfStructureKindOfConcreteCategory` commutes strictly with
forgetful functors. -/
noncomputable def equivalenceOfStructureKindOfConcreteCategory_inverse_comp_forget
    [CreatesLimitsOfSize.{u, u} (forget C)]
    (hSmall : ∀ Y : Type u, Small.{u} { A : C // (forget C).obj A = Y }) :
    (equivalenceOfStructureKindOfConcreteCategory hSmall).inverse ⋙
        forget (TSet (structureKindOfConcreteCategory hSmall)) ≅
      forget C :=
  Iso.refl _

end StructureKindReconstruction

end RemarkFourConverse

end Papers.arxiv_2310_19528
