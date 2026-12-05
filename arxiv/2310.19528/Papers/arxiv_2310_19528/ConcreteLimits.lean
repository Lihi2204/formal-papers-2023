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

public import Papers.arxiv_2310_19528.SamuelStructures
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.Topology.Category.TopCat.Basic

import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Topology.Order

/-!
# Concrete Category Limits, Top Counterexample, and Remark 2

Formalization of limit creation vs. preservation and isomorphism reflection for concrete categories
and Samuel `T`-sets (Section 2.1 and Appendix `\label{rem:4}`), the `Top` counterexample
(`topStructureKind` and `TopCat`, Appendix line 545), and the characterization of concrete
functors and `(S-T)`-mappings in Remark `\label{rem:2}` (lines 366–380, Section 4.1 line 509) of
Hans-E. Porst, *The history of the General Adjoint Functor Theorem* (`arXiv:2310.19528`).

## Main declarations

- `Papers.arxiv_2310_19528.reflectsIsomorphisms_of_reflectsLimitsOfShape_punit`,
  `Papers.arxiv_2310_19528.reflectsIsomorphisms_of_createsLimitsOfSize`,
  `Papers.arxiv_2310_19528.createsLimitsOfShapeAsSmall`,
  `Papers.arxiv_2310_19528.isInitialInjection_of_injective_of_preservesPullbacks`,
  `Papers.arxiv_2310_19528.isInitialInjection_of_injective`: reflection of isomorphisms from
  limit creation and initiality of injective morphisms when pullbacks are preserved and
  isomorphisms reflected.
- `Papers.arxiv_2310_19528.TSet.hasLimitsOfSize`,
  `Papers.arxiv_2310_19528.TSet.preservesLimitsOfSize`,
  `Papers.arxiv_2310_19528.TSet.createsLimitsOfSizeOfReflectsIsomorphisms`,
  `Papers.arxiv_2310_19528.TSet.nonempty_createsLimitsOfSize_iff_reflectsIsomorphisms`: under
  `IsSamuelStructure T`, `TSet T` is small-complete, `forget (TSet T)` preserves small limits,
  and `forget (TSet T)` creates small limits iff it reflects isomorphisms.
- `Papers.arxiv_2310_19528.topStructureKind`,
  `Papers.arxiv_2310_19528.topStructureKind_not_reflectsIsomorphisms`,
  `Papers.arxiv_2310_19528.topStructureKind_not_createsLimitsOfSize`,
  `Papers.arxiv_2310_19528.topCat_not_reflectsIsomorphisms`,
  `Papers.arxiv_2310_19528.topCat_not_createsLimitsOfSize`: `topStructureKind` satisfies
  `IsTransportable`, `IsSamuelStructure`, and `HasSizeBound`, yet violates `ReflectsIsomorphisms`
  and `CreatesLimitsOfSize`, as does `TopCat`.
- `Papers.arxiv_2310_19528.concreteFunHom`,
  `Papers.arxiv_2310_19528.stMappingOfConcreteFunctor`,
  `Papers.arxiv_2310_19528.preservesLimitsOfSize_of_concrete`,
  `Papers.arxiv_2310_19528.concreteFunHom_pi_mem_iff`,
  `Papers.arxiv_2310_19528.preservesLimitsOfSize_of_concreteFunHom_two_three`,
  `Papers.arxiv_2310_19528.concreteFunHom_subobjectCorestriction_iff_map_inducedHom`,
  `Papers.arxiv_2310_19528.concreteFunHom_rem_two_iff`,
  `Papers.arxiv_2310_19528.concreteFunHom_rem_two_automatic`: characterization of concrete
  functors, limit preservation, and `(S-T)₁`–`(S-T)₃`.

## Source correspondence

Anchored to `main.tex`:
- Section 2.1, Properties of `\CT` (lines 308–315) & Appendix `\label{rem:4}` (lines 598–609):
  `TSet.hasLimitsOfSize`, `TSet.preservesLimitsOfSize`,
  `TSet.nonempty_createsLimitsOfSize_iff_reflectsIsomorphisms`,
  `topStructureKind_not_reflectsIsomorphisms`, `topStructureKind_not_createsLimitsOfSize`.
- Section 2.1, `\label{rem:2}` (lines 366–380) & Section 4.1 (line 509):
  `concreteFunHom`, `stMappingOfConcreteFunctor`, `preservesLimitsOfSize_of_concrete`,
  `concreteFunHom_pi_mem_iff`, `preservesLimitsOfSize_of_concreteFunHom_two_three`,
  `concreteFunHom_subobjectCorestriction_iff_map_inducedHom`,
  `concreteFunHom_rem_two_iff`, `concreteFunHom_rem_two_automatic`,
  `concreteFunHom_precomp_mem`.
- Appendix Example (`Top`, line 545): `topStructureKind`.

## Formalization Notes

- Appendix `\label{rem:4}` (lines 598–609) and Section 2.1 (line 314) state that Samuel's axioms
  `A₁`–`A₃`, `I₁`–`I₂`, `S₁`–`S₂`, `P₁`–`P₂` imply that `forget (TSet T)` creates limits and
  reflects isomorphisms. While `TSet T` is complete and `forget (TSet T)` preserves small limits,
  reflection of isomorphisms and creation of limits fail in general, as shown on
  `topStructureKind` (`topStructureKind_not_reflectsIsomorphisms`,
  `topStructureKind_not_createsLimitsOfSize`). Under `IsSamuelStructure T`, limit creation is
  equivalent to `(forget (TSet T)).ReflectsIsomorphisms`.
-/

@[expose] public section

namespace Papers.arxiv_2310_19528

open CategoryTheory Limits PaperLib.CategoryTheory

universe w w' v u u' u''

section ConcreteReflectionAndInitiality

/-- Any functor reflecting `Discrete PUnit.{w + 1}` limits reflects isomorphisms. -/
lemma reflectsIsomorphisms_of_reflectsLimitsOfShape_punit {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{u} D] (F : C ⥤ D)
    [ReflectsLimitsOfShape (Discrete PUnit.{w + 1}) F] : F.ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    let K : Discrete PUnit.{w + 1} ⥤ C := Functor.fromPUnit Y
    let cY : Cone K :=
      { pt := Y
        π := Discrete.natTrans fun _ ↦ 𝟙 Y }
    let cX : Cone K :=
      { pt := X
        π := Discrete.natTrans fun _ ↦ f }
    have hcY_map : IsLimit (F.mapCone cY) :=
      { lift s := s.π.app ⟨PUnit.unit⟩
        fac s j := by
          rcases j with ⟨⟨⟩⟩
          simp [cY]
        uniq s m hm := by
          simpa [cY] using hm ⟨PUnit.unit⟩ }
    let eMap : F.mapCone cX ≅ F.mapCone cY :=
      Cone.ext (asIso (F.map f)) fun j ↦ by
        rcases j with ⟨⟨⟩⟩
        simp [cX, cY]
    have hcX_map : IsLimit (F.mapCone cX) := IsLimit.ofIsoLimit hcY_map eMap.symm
    have hcX : IsLimit cX := isLimitOfReflects F hcX_map
    have hcY : IsLimit cY :=
      { lift s := s.π.app ⟨PUnit.unit⟩
        fac s j := by
          rcases j with ⟨⟨⟩⟩
          simp [cY]
        uniq s m hm := by
          simpa [cY] using hm ⟨PUnit.unit⟩ }
    let iso : X ≅ Y := hcX.conePointUniqueUpToIso hcY
    have hcomp : iso.hom ≫ cY.π.app ⟨PUnit.unit⟩ = cX.π.app ⟨PUnit.unit⟩ :=
      hcX.conePointUniqueUpToIso_hom_comp hcY ⟨PUnit.unit⟩
    have hEq : iso.hom = f := by
      simpa [cX, cY] using hcomp
    rw [← hEq]
    infer_instance

/-- Any functor creating small limits of size `.{w, w}` reflects isomorphisms. -/
lemma reflectsIsomorphisms_of_createsLimitsOfSize {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{u} D] (F : C ⥤ D) [CreatesLimitsOfSize.{w, w} F] :
    F.ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_reflectsLimitsOfShape_punit.{w} F

/-- A functor creating `u`-small limits creates limits of any `Type 0` small category `J`
by transporting along `AsSmall.equiv`. -/
@[instance_reducible]
noncomputable def createsLimitsOfShapeAsSmall {C : Type u'} [Category.{v} C]
    {D : Type u''} [Category.{u} D] (F : C ⥤ D) [CreatesLimitsOfSize.{u, u} F]
    (J : Type 0) [SmallCategory J] : CreatesLimitsOfShape J F :=
  let e : J ≌ AsSmall.{u} J := AsSmall.equiv
  createsLimitsOfShapeOfEquiv e.symm F

/-- Under a functor `U : B ⥤ Type u` that preserves pullbacks and reflects isomorphisms, every
morphism `m` with `U.map m` injective is a `U`-initial injection. -/
lemma isInitialInjection_of_injective_of_preservesPullbacks {B : Type u'} [Category.{v} B]
    (U : B ⥤ Type u) [HasPullbacks B] [PreservesLimitsOfShape WalkingCospan U]
    [U.ReflectsIsomorphisms] {A B₀ : B} (m : A ⟶ B₀) (hm : Function.Injective (U.map m)) :
    IsInitialInjection U m := by
  refine (isInitialInjection_iff U m).2 ⟨(isInitialMorphism_iff U m).2 fun Z g ↦ ?_, hm⟩
  constructor
  · rintro ⟨g₀, hg₀⟩
    exact ⟨g₀ ≫ m, fun z ↦ by simp [hg₀ z]⟩
  · rintro ⟨h, hh⟩
    let p₁ : pullback m h ⟶ A := pullback.fst m h
    let p₂ : pullback m h ⟶ Z := pullback.snd m h
    let pCone : PullbackCone (U.map m) (U.map h) :=
      PullbackCone.mk (U.map p₁) (U.map p₂)
        (by simp only [← U.map_comp, p₁, p₂, pullback.condition])
    have hpCone : IsLimit pCone :=
      (PullbackCone.isLimitMapConeEquiv (PullbackCone.mk p₁ p₂ pullback.condition) U).1
        (isLimitOfPreserves U (pullbackIsPullback m h))
    let zCone : PullbackCone (U.map m) (U.map h) :=
      PullbackCone.mk (↾g) (𝟙 (U.obj Z)) (ConcreteCategory.hom_ext _ _ fun z ↦ (hh z).symm)
    let u : U.obj Z ⟶ U.obj (pullback m h) := hpCone.lift zCone
    have hu₁ : ∀ z, U.map p₁ (u z) = g z := fun z ↦
      ConcreteCategory.congr_hom (hpCone.fac zCone WalkingCospan.left) z
    have hu₂ : ∀ z, U.map p₂ (u z) = z := fun z ↦
      ConcreteCategory.congr_hom (hpCone.fac zCone WalkingCospan.right) z
    have hp₂_bij : Function.Bijective (U.map p₂) := by
      refine ⟨fun w₁ w₂ hw ↦ ?_, fun z ↦ ⟨u z, hu₂ z⟩⟩
      have hfst : U.map p₁ w₁ = U.map p₁ w₂ := hm (by
        have hcond₁ := ConcreteCategory.congr_hom
          (congrArg U.map (pullback.condition (f := m) (g := h))) w₁
        have hcond₂ := ConcreteCategory.congr_hom
          (congrArg U.map (pullback.condition (f := m) (g := h))) w₂
        simp only [Functor.map_comp, types_comp_apply] at hcond₁ hcond₂
        exact hcond₁.trans ((congrArg (U.map h) hw).trans hcond₂.symm))
      exact PullbackCone.IsLimit.type_ext hpCone hfst hw
    have : IsIso (U.map p₂) := (isIso_iff_bijective (U.map p₂)).2 hp₂_bij
    have : IsIso p₂ := isIso_of_reflects_iso p₂ U
    refine ⟨inv p₂ ≫ p₁, fun z ↦ hm ?_⟩
    have hcomm := ConcreteCategory.congr_hom
      (congrArg U.map (pullback.condition (f := m) (g := h))) (U.map (inv p₂) z)
    simp only [Functor.map_comp, types_comp_apply] at hcomm ⊢
    have hpinv : U.map p₂ (U.map (inv p₂) z) = z := by
      rw [← types_comp_apply (U.map (inv p₂)) (U.map p₂), ← U.map_comp, IsIso.inv_hom_id,
        U.map_id, types_id_apply]
    rw [hcomm, hpinv, hh z]

/-- If a functor `U : B ⥤ Type u` creates pullbacks and reflects isomorphisms, every morphism `m`
with `U.map m` injective is a `U`-initial injection. -/
lemma isInitialInjection_of_injective_of_createsPullbacks {B : Type u'} [Category.{v} B]
    (U : B ⥤ Type u) [CreatesLimitsOfShape WalkingCospan U]
    [U.ReflectsIsomorphisms] {A B₀ : B} (m : A ⟶ B₀) (hm : Function.Injective (U.map m)) :
    IsInitialInjection U m := by
  have : HasPullbacks B := hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape U
  have : PreservesLimitsOfShape WalkingCospan U := inferInstance
  exact isInitialInjection_of_injective_of_preservesPullbacks U m hm

/-- If a functor `U : B ⥤ Type u` creates all `u`-small limits, then every morphism `m` with
`U.map m` injective is a `U`-initial injection. -/
lemma isInitialInjection_of_injective {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)
    [CreatesLimitsOfSize.{u, u} U] {A B₀ : B} (m : A ⟶ B₀)
    (hm : Function.Injective (U.map m)) : IsInitialInjection U m := by
  have : CreatesLimitsOfShape WalkingCospan U := createsLimitsOfShapeAsSmall U WalkingCospan
  have : U.ReflectsIsomorphisms := reflectsIsomorphisms_of_createsLimitsOfSize.{u} U
  exact isInitialInjection_of_injective_of_createsPullbacks U m hm

/-- Every equalizer inclusion `equalizer.ι f g` preserved by a faithful functor `U : B ⥤ Type u`
is a `U`-initial injection. -/
lemma isInitialInjection_equalizer_iota {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)
    [U.Faithful] {X Y : B} (f g : X ⟶ Y) [HasEqualizer f g]
    [PreservesLimit (parallelPair f g) U] : IsInitialInjection U (equalizer.ι f g) := by
  have hfork : IsLimit (Fork.ofι (U.map (equalizer.ι f g)) (by
      rw [← U.map_comp, ← U.map_comp, equalizer.condition]) :
      Fork (U.map f) (U.map g)) :=
    isLimitForkMapOfIsLimit U (equalizer.condition f g) (equalizerIsEqualizer f g)
  have hinj : Function.Injective (U.map (equalizer.ι f g)) := by
    have : Mono (U.map (equalizer.ι f g)) := Fork.IsLimit.mono hfork
    exact (mono_iff_injective (U.map (equalizer.ι f g))).1 inferInstance
  refine (isInitialInjection_iff U _).2 ⟨(isInitialMorphism_iff U _).2 fun Z k ↦ ?_, hinj⟩
  refine ⟨fun ⟨k₀, hk₀⟩ ↦ ⟨k₀ ≫ equalizer.ι f g, fun z ↦ by simp [hk₀ z]⟩, fun ⟨h, hh⟩ ↦ ?_⟩
  have hcond : h ≫ f = h ≫ g := U.map_injective <| ConcreteCategory.hom_ext _ _ fun z ↦ by
    have hmap := ConcreteCategory.congr_hom (congrArg U.map (equalizer.condition f g)) (k z)
    simp only [Functor.map_comp, types_comp_apply] at hmap ⊢
    rw [hh z]
    exact hmap
  refine ⟨equalizer.lift h hcond, fun z ↦ hinj ?_⟩
  have hfac := ConcreteCategory.congr_hom (congrArg U.map (equalizer.lift_ι h hcond)) z
  simp only [Functor.map_comp, types_comp_apply] at hfac
  exact hfac.trans (hh z)

/-- The base projection of a wide pullback of `U`-initial injections preserved by a faithful
functor `U : B ⥤ Type u` is a `U`-initial injection. -/
lemma isInitialInjection_widePullback_base {B : Type u'} [Category.{v} B] (U : B ⥤ Type u)
    [U.Faithful] {ι : Type w} {Y : B} {A : ι → B} (m : ∀ i, A i ⟶ Y)
    (hm : ∀ i, IsInitialInjection U (m i))
    [HasWidePullback Y A m] [PreservesLimit (WidePullbackShape.wideCospan Y A m) U] :
    IsInitialInjection U (WidePullback.base m) := by
  have hc : IsLimit (U.mapCone (limit.cone (WidePullbackShape.wideCospan Y A m))) :=
    isLimitOfPreserves U (limit.isLimit _)
  have hinj : Function.Injective (U.map (WidePullback.base m)) := by
    intro w₁ w₂ hw
    refine Types.isLimitEquivSections hc |>.injective (Subtype.ext (funext fun j ↦ ?_))
    rcases j with _ | i
    · exact hw
    · have hcom₁ := ConcreteCategory.congr_hom (congrArg U.map (WidePullback.π_arrow m i)) w₁
      have hcom₂ := ConcreteCategory.congr_hom (congrArg U.map (WidePullback.π_arrow m i)) w₂
      simp only [Functor.map_comp, types_comp_apply] at hcom₁ hcom₂
      exact (hm i).injective (hcom₁.trans (hw.trans hcom₂.symm))
  refine (isInitialInjection_iff U _).2 ⟨(isInitialMorphism_iff U _).2 fun Z k ↦ ?_, hinj⟩
  refine ⟨fun ⟨k₀, hk₀⟩ ↦ ⟨k₀ ≫ WidePullback.base m, fun z ↦ by simp [hk₀ z]⟩, fun ⟨h, hh⟩ ↦ ?_⟩
  have hlegs : ∀ i, ∃ kᵢ : Z ⟶ A i, kᵢ ≫ m i = h := fun i ↦ by
    have hi := (hm i).isInitialMorphism.exists_lift (fun z ↦ U.map (WidePullback.π m i) (k z)) h
      fun z ↦ by
        have hcom := ConcreteCategory.congr_hom
          (congrArg U.map (WidePullback.π_arrow m i)) (k z)
        simp only [Functor.map_comp, types_comp_apply] at hcom
        exact (hh z).trans hcom.symm
    exact ⟨hi.choose, U.map_injective <| ConcreteCategory.hom_ext _ _ fun z ↦ by
      have hcom := ConcreteCategory.congr_hom
        (congrArg U.map (WidePullback.π_arrow m i)) (k z)
      simp only [Functor.map_comp, types_comp_apply, hi.choose_spec z] at hcom ⊢
      exact hcom.trans (hh z).symm⟩
  choose ks hks using hlegs
  refine ⟨WidePullback.lift h ks hks, fun z ↦ hinj ?_⟩
  have hfac := ConcreteCategory.congr_hom (congrArg U.map (WidePullback.lift_base m h ks hks)) z
  simp only [Functor.map_comp, types_comp_apply] at hfac
  exact hfac.trans (hh z)

end ConcreteReflectionAndInitiality

section TSetLimits

variable {T : StructureKind.{u}} [IsSamuelStructure T]

/-- The product fan on `prodObj E` with projections `prodProj E` in `TSet T`. -/
noncomputable def TSet.productFan {ι : Type u} (E : ι → TSet T) : Fan E :=
  Fan.mk (prodObj E) (prodProj E)

/-- Under `IsSamuelStructure T`, `TSet.productFan E` is a limit fan in `TSet T`. -/
noncomputable def TSet.isLimitProductFan {ι : Type u} (E : ι → TSet T) :
    IsLimit (TSet.productFan E) :=
  Fan.IsLimit.mk _ (fun s ↦ prodLift (fun i ↦ s.proj i))
    (fun s i ↦ prodLift_comp_prodProj (fun j ↦ s.proj j) i)
    (fun s m hm ↦ TSetHom.ext (funext fun x ↦ funext fun i ↦ by
      have hmi := ConcreteCategory.congr_hom (hm i) x
      change (m ≫ prodProj E i) x = s.proj i x at hmi
      change (m x : ∀ j, (E j).carrier) i = s.proj i x at hmi
      exact hmi))

/-- Under `IsSamuelStructure T`, `forget (TSet T)` maps `TSet.productFan E` to a limit fan in
`Type u`. -/
noncomputable def TSet.isLimitMapProductFan {ι : Type u} (E : ι → TSet T) :
    IsLimit ((forget (TSet T)).mapCone (TSet.productFan E)) :=
  (isLimitMapConeFanMkEquiv (forget (TSet T)) E (prodProj E)).symm
    (Fan.IsLimit.mk _
      (fun s ↦ ↾fun x i ↦ (s.proj i x : (E i).carrier))
      (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      (fun s m hm ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦ by
        have hmi := ConcreteCategory.congr_hom (hm i) x
        change ((forget (TSet T)).map (prodProj E i)) (m x) = s.proj i x at hmi
        exact hmi))

/-- Under `IsSamuelStructure T`, `TSet T` has all `u`-small products. -/
instance TSet.hasProductsOfShape (ι : Type u) :
    HasLimitsOfShape (Discrete ι) (TSet T) where
  has_limit K :=
    have : HasLimit (Discrete.functor (K.obj ∘ Discrete.mk)) :=
      ⟨⟨⟨TSet.productFan _, TSet.isLimitProductFan _⟩⟩⟩
    hasLimit_of_iso Discrete.natIsoFunctor.symm

/-- Under `IsSamuelStructure T`, `forget (TSet T)` preserves all `u`-small products. -/
instance TSet.preservesProductsOfShape (ι : Type u) :
    PreservesLimitsOfShape (Discrete ι) (forget (TSet T)) where
  preservesLimit {K} :=
    have : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) (forget (TSet T)) :=
      preservesLimit_of_preserves_limit_cone
        (TSet.isLimitProductFan (K.obj ∘ Discrete.mk))
        (TSet.isLimitMapProductFan (K.obj ∘ Discrete.mk))
    preservesLimit_of_iso_diagram (forget (TSet T)) Discrete.natIsoFunctor.symm

/-- The equalizer fork on `tClosedObj (isTClosed_equalizer f g)` in `TSet T`. -/
noncomputable def TSet.equalizerFork {X Y : TSet T} (f g : X ⟶ Y) : Fork f g :=
  Fork.ofι (tClosedHom (isTClosed_equalizer f g)) (by
    ext z
    exact z.2)

/-- Under `IsSamuelStructure T`, `TSet.equalizerFork f g` is a limit fork in `TSet T`. -/
noncomputable def TSet.isLimitEqualizerFork {X Y : TSet T} (f g : X ⟶ Y) :
    IsLimit (TSet.equalizerFork f g) := by
  let hEq := isTClosed_equalizer f g
  have hInit := isInitialInjection_tClosedHom hEq
  let liftFn : ∀ s : Fork f g, s.pt ⟶ (TSet.equalizerFork f g).pt := fun s ↦
    hInit.isInitialMorphism.lift
      (fun z ↦ (⟨s.ι z, ConcreteCategory.congr_hom s.condition z⟩ : { x | f x = g x }))
      s.ι (fun _ ↦ rfl)
  refine Fork.IsLimit.mk _ liftFn (fun s ↦ hInit.isInitialMorphism.lift_comp _ _ _)
    (fun s m hm ↦ ConcreteCategory.ext_apply fun z ↦ hInit.injective ?_)
  have hL := ConcreteCategory.congr_hom (hInit.isInitialMorphism.lift_comp
    (fun w ↦ (⟨s.ι w, ConcreteCategory.congr_hom s.condition w⟩ : { x | f x = g x }))
    s.ι (fun _ ↦ rfl)) z
  have hM := ConcreteCategory.congr_hom hm z
  change (m ≫ tClosedHom hEq) z = s.ι z at hM
  change tClosedHom hEq (m z) = tClosedHom hEq (liftFn s z)
  exact hM.trans hL.symm

/-- Under `IsSamuelStructure T`, `forget (TSet T)` maps `TSet.equalizerFork f g` to a limit fork
in `Type u`. -/
noncomputable def TSet.isLimitMapEqualizerFork {X Y : TSet T} (f g : X ⟶ Y) :
    IsLimit ((forget (TSet T)).mapCone (TSet.equalizerFork f g)) :=
  (isLimitMapConeForkEquiv (forget (TSet T)) _).symm
    (Types.typeEqualizerOfUnique _ _ fun x hx ↦ ⟨⟨x, hx⟩, rfl, fun _ hy ↦ Subtype.ext hy⟩)

/-- Under `IsSamuelStructure T`, `TSet T` has all equalizers. -/
instance TSet.hasEqualizers : HasEqualizers (TSet T) where
  has_limit K :=
    have : HasLimit (parallelPair (K.map WalkingParallelPairHom.left)
        (K.map WalkingParallelPairHom.right)) :=
      ⟨⟨⟨TSet.equalizerFork _ _, TSet.isLimitEqualizerFork _ _⟩⟩⟩
    hasLimit_of_iso (diagramIsoParallelPair K).symm

/-- Under `IsSamuelStructure T`, `forget (TSet T)` preserves all equalizers. -/
instance TSet.preservesEqualizers :
    PreservesLimitsOfShape WalkingParallelPair (forget (TSet T)) where
  preservesLimit {K} :=
    have : PreservesLimit (parallelPair (K.map WalkingParallelPairHom.left)
        (K.map WalkingParallelPairHom.right)) (forget (TSet T)) :=
      preservesLimit_of_preserves_limit_cone
        (TSet.isLimitEqualizerFork _ _) (TSet.isLimitMapEqualizerFork _ _)
    preservesLimit_of_iso_diagram (forget (TSet T)) (diagramIsoParallelPair K).symm

/-- Under `IsSamuelStructure T`, `TSet T` is small-complete (`HasLimitsOfSize.{u, u}`). -/
instance TSet.hasLimitsOfSize : HasLimitsOfSize.{u, u} (TSet T) :=
  has_limits_of_hasEqualizers_and_products

/-- Under `IsSamuelStructure T`, `forget (TSet T)` preserves all `u`-small limits. -/
instance TSet.preservesLimitsOfSize : PreservesLimitsOfSize.{u, u} (forget (TSet T)) :=
  preservesLimits_of_preservesEqualizers_and_products (forget (TSet T))

/-- Under `IsSamuelStructure T`, the intersection `⋂ i, Z i` of `T`-closed subsets realizes the
wide pullback of `tClosedHom (hZ i)`. -/
noncomputable def TSet.isLimitWidePullbackIntersection {ι : Type w} {Y : TSet T}
    (Z : ι → Set Y.carrier) (hZ : ∀ i, IsTClosed Y (Z i)) :
    IsLimit (WidePullbackCone.mk
      (tClosedHom (isTClosed_iInter_sort Y Z hZ))
      (fun i ↦ (isInitialInjection_tClosedHom (hZ i)).isInitialMorphism.lift
        (fun x ↦ ⟨(x : ⋂ j, Z j).1, Set.mem_iInter.1 (x : ⋂ j, Z j).2 i⟩)
        (tClosedHom (isTClosed_iInter_sort Y Z hZ)) (fun _ ↦ rfl))
      (fun i ↦ (isInitialInjection_tClosedHom (hZ i)).isInitialMorphism.lift_comp _ _ _)) := by
  let hInter : IsTClosed Y (⋂ i, Z i) := isTClosed_iInter_sort Y Z hZ
  let hInit : IsInitialInjection (forget (TSet T)) (tClosedHom hInter) :=
    isInitialInjection_tClosedHom hInter
  let leg : ∀ i, tClosedObj hInter ⟶ tClosedObj (hZ i) := fun i ↦
    (isInitialInjection_tClosedHom (hZ i)).isInitialMorphism.lift
      (fun x ↦ ⟨(x : ⋂ k, Z k).1, Set.mem_iInter.1 (x : ⋂ k, Z k).2 i⟩)
      (tClosedHom hInter) (fun _ ↦ rfl)
  let c : WidePullbackCone fun i ↦ tClosedHom (hZ i) :=
    WidePullbackCone.mk (tClosedHom hInter) leg
      (fun i ↦ (isInitialInjection_tClosedHom (hZ i)).isInitialMorphism.lift_comp _ _ _)
  let baseLift : ∀ s : WidePullbackCone fun i ↦ tClosedHom (hZ i), s.pt ⟶ c.pt :=
    fun s ↦ hInit.isInitialMorphism.lift
      (fun x ↦ (⟨(s.base x : Y.carrier), Set.mem_iInter.2 fun i ↦ by
        have hc := ConcreteCategory.congr_hom (s.condition i) x
        change (s.π i x).1 = (s.base x : Y.carrier) at hc
        rw [← hc]
        exact (s.π i x).2⟩ : ⋂ j, Z j))
      s.base (fun _ ↦ rfl)
  refine WidePullbackCone.IsLimit.mk _ baseLift
    (fun s ↦ hInit.isInitialMorphism.lift_comp _ _ _)
    (fun s i ↦ ConcreteCategory.ext_apply fun x ↦ (isInitialInjection_tClosedHom (hZ i)).injective
      (by
        have hcomp := ConcreteCategory.congr_hom
          ((isInitialInjection_tClosedHom (hZ i)).isInitialMorphism.lift_comp
            (fun y ↦ ⟨(y : ⋂ k, Z k).1, Set.mem_iInter.1 (y : ⋂ k, Z k).2 i⟩)
            (tClosedHom hInter) (fun _ ↦ rfl)) (baseLift s x)
        have hbase := ConcreteCategory.congr_hom
          (hInit.isInitialMorphism.lift_comp
            (fun y ↦ (⟨(s.base y : Y.carrier), Set.mem_iInter.2 fun j ↦ by
              have hc := ConcreteCategory.congr_hom (s.condition j) y
              change (s.π j y).1 = (s.base y : Y.carrier) at hc
              rw [← hc]
              exact (s.π j y).2⟩ : ⋂ j, Z j))
            s.base (fun _ ↦ rfl)) x
        have hcond := ConcreteCategory.congr_hom (s.condition i) x
        change tClosedHom (hZ i) (leg i (baseLift s x)) = tClosedHom hInter (baseLift s x) at hcomp
        change tClosedHom hInter (baseLift s x) = s.base x at hbase
        change tClosedHom (hZ i) (s.π i x) = s.base x at hcond
        change tClosedHom (hZ i) ((baseLift s ≫ c.π i) x) = tClosedHom (hZ i) (s.π i x)
        have hleg : (baseLift s ≫ c.π i) x = leg i (baseLift s x) := rfl
        rw [hleg]
        exact hcomp.trans (hbase.trans hcond.symm)))
    (fun s m hm _ ↦ ConcreteCategory.ext_apply fun x ↦ hInit.injective (by
      have hM := ConcreteCategory.congr_hom hm x
      have hL := ConcreteCategory.congr_hom (hInit.isInitialMorphism.lift_comp
        (fun y ↦ (⟨(s.base y : Y.carrier), Set.mem_iInter.2 fun j ↦ by
          have hc := ConcreteCategory.congr_hom (s.condition j) y
          change (s.π j y).1 = (s.base y : Y.carrier) at hc
          rw [← hc]
          exact (s.π j y).2⟩ : ⋂ j, Z j))
        s.base (fun _ ↦ rfl)) x
      change tClosedHom hInter (m x) = s.base x at hM
      change tClosedHom hInter (baseLift s x) = s.base x at hL
      exact hM.trans hL.symm))

/-- If `IsSamuelStructure T` and `(forget (TSet T)).ReflectsIsomorphisms`, then `forget (TSet T)`
creates all `u`-small limits. -/
@[instance_reducible]
noncomputable def TSet.createsLimitsOfSizeOfReflectsIsomorphisms
    [(forget (TSet T)).ReflectsIsomorphisms] :
    CreatesLimitsOfSize.{u, u} (forget (TSet T)) where
  CreatesLimitsOfShape {_ _} :=
    { CreatesLimit := createsLimitOfReflectsIsomorphismsOfPreserves }

/-- Under `IsSamuelStructure T`, `forget (TSet T)` creates small limits if and only if it reflects
isomorphisms. -/
theorem TSet.nonempty_createsLimitsOfSize_iff_reflectsIsomorphisms :
    Nonempty (CreatesLimitsOfSize.{u, u} (forget (TSet T))) ↔
      (forget (TSet T)).ReflectsIsomorphisms :=
  ⟨fun ⟨_⟩ ↦ reflectsIsomorphisms_of_createsLimitsOfSize.{u} (forget (TSet T)),
    fun _ ↦ ⟨TSet.createsLimitsOfSizeOfReflectsIsomorphisms⟩⟩

end TSetLimits

section TopCounterexample

/-- The Bourbaki/Samuel `StructureKind` of topological spaces and continuous maps. -/
def topStructureKind : StructureKind.{u} where
  Struct Y := TopologicalSpace Y
  Hom τ₁ τ₂ := { f | @Continuous _ _ τ₁ τ₂ f }
  Iso τ₁ τ₂ := { f | ∃ h : Function.Bijective f,
    @Continuous _ _ τ₁ τ₂ f ∧ @Continuous _ _ τ₂ τ₁ (Function.surjInv h.2) }
  iso_bijective hf := hf.1
  id_mem_iso {Y} τ := ⟨Function.bijective_id, @continuous_id _ τ, by
    have hs : Function.surjInv (Function.bijective_id (α := Y)).2 = id :=
      funext fun y ↦ Function.surjInv_eq (Function.bijective_id (α := Y)).2 y
    rw [hs]
    exact @continuous_id _ τ⟩
  iso_subset_hom hf := hf.2.1
  comp_mem_hom {Y₁ Y₂ Y₃ τ₁ τ₂ τ₃ f g} hf hg := by
    have hcomp := @Continuous.comp Y₁ Y₂ Y₃ τ₁ τ₂ τ₃ f g
    exact hcomp hg hf
  mem_iso_iff {Y₁ Y₂ τ₁ τ₂} e := by
    constructor
    · rintro ⟨h, hc, hc'⟩
      refine ⟨hc, ?_⟩
      have hs : (e.symm : Y₂ → Y₁) = Function.surjInv h.2 := funext fun y ↦
        e.injective ((e.apply_symm_apply y).trans (Function.surjInv_eq h.2 y).symm)
      rwa [hs]
    · rintro ⟨hc, hc'⟩
      refine ⟨e.bijective, hc, ?_⟩
      have hs : Function.surjInv e.bijective.2 = e.symm := funext fun y ↦
        e.injective ((Function.surjInv_eq e.bijective.2 y).trans (e.apply_symm_apply y).symm)
      rwa [hs]

/-- `topStructureKind` satisfies Bourbaki transportability along bijections. -/
instance instIsTransportableTopStructureKind : IsTransportable topStructureKind.{u} where
  exists_transport {Y₁ Y₂} τ₁ e := by
    let τ₂ : TopologicalSpace Y₂ := TopologicalSpace.induced e.symm τ₁
    refine ⟨τ₂, ((topStructureKind.mem_iso_iff (τ₁ := τ₁) (τ₂ := τ₂) e).2 ⟨?_, ?_⟩)⟩
    · refine (@continuous_induced_rng (f := e.symm) (g := e) (t₂ := τ₁) (t₁ := τ₁)).2 ?_
      have hid : (e.symm : Y₂ → Y₁) ∘ (e : Y₁ → Y₂) = id := funext e.symm_apply_apply
      rw [hid]
      exact @continuous_id Y₁ τ₁
    · exact @continuous_induced_dom (f := e.symm) (t := τ₁)

/-- Every subset of a topological space carries the induced subspace topology (`I₁`–`I₂`). -/
lemma isTClosed_topStructureKind (Y : TSet topStructureKind.{u}) (Z : Set Y.carrier) :
    IsTClosed Y Z := by
  let τ' : TopologicalSpace Z := TopologicalSpace.induced Subtype.val Y.struct
  refine ⟨τ', (isInduced_iff Y Z τ').2
    ⟨@continuous_induced_dom (f := Subtype.val) (t := Y.struct), fun F f hf ↦ ?_⟩⟩
  exact (@continuous_induced_rng (f := Subtype.val) (g := fun x ↦ ⟨f x, hf x⟩)
    (t₂ := Y.struct) (t₁ := F.struct)).2 f.mem_hom

/-- Every subset of a topological space equals its `T`-closure under `topStructureKind`. -/
@[simp] lemma closure_topStructureKind (Y : TSet topStructureKind.{u}) (Z : Set Y.carrier) :
    closure Y Z = Z :=
  (isTClosed_topStructureKind Y Z).closure_eq

/-- `topStructureKind` satisfies Samuel's axioms `S₁`, `S₂`, `P₁`, `P₂`. -/
instance instIsSamuelStructureTopStructureKind : IsSamuelStructure topStructureKind.{u} where
  eq_isTClosed {ι} E Y f := isTClosed_topStructureKind E _
  iInter_isTClosed {ι} Y Z _ := isTClosed_topStructureKind Y _
  exists_product {ι} E := by
    let tFam : ι → TopologicalSpace (∀ i, (E i).carrier) :=
      fun i ↦ TopologicalSpace.induced (fun x ↦ x i) (E i).struct
    let τ : TopologicalSpace (∀ i, (E i).carrier) := ⨅ i, tFam i
    refine ⟨τ, (isProductStruct_iff topStructureKind E τ).2 ⟨?_, ?_⟩⟩
    · intro i
      exact @continuous_iInf_dom _ _ (fun x : ∀ j, (E j).carrier ↦ x i) ι tFam (E i).struct i
        (@continuous_induced_dom (f := fun x : ∀ j, (E j).carrier ↦ x i) (t := (E i).struct))
    · intro X f
      refine (@continuous_iInf_rng _ _ (fun x j ↦ f j x) ι X.struct tFam).2 fun i ↦ ?_
      exact (@continuous_induced_rng (f := fun x : ∀ j, (E j).carrier ↦ x i)
        (g := fun x j ↦ f j x) (t₂ := (E i).struct) (t₁ := X.struct)).2 (f i).mem_hom

/-- `topStructureKind` satisfies Axiom `S₃` with `κ = id`. -/
theorem hasSizeBound_topStructureKind : HasSizeBound topStructureKind.{u} :=
  ⟨id, monotone_id, fun Y Z ↦ by rw [closure_topStructureKind]; exact le_rfl⟩

private lemma not_top_le_bot_bool (hle : (⊤ : TopologicalSpace Bool) ≤ ⊥) : False := by
  have htop : @IsOpen Bool ⊤ {true} := hle {true} trivial
  rcases (TopologicalSpace.isOpen_top_iff {true}).1 htop with h | h
  · exact absurd (congrArg (fun s : Set Bool ↦ true ∈ s) h) (by simp)
  · exact absurd (congrArg (fun s : Set Bool ↦ false ∈ s) h) (by simp)

/-- `forget (TSet topStructureKind.{0})` does not reflect isomorphisms, witnessed by
`id : (Bool, ⊥) ⟶ (Bool, ⊤)`. -/
theorem topStructureKind_not_reflectsIsomorphisms :
    ¬ (forget (TSet topStructureKind.{0})).ReflectsIsomorphisms := by
  intro _
  let X : TSet topStructureKind.{0} := ⟨Bool, (⊥ : TopologicalSpace Bool)⟩
  let Y : TSet topStructureKind.{0} := ⟨Bool, (⊤ : TopologicalSpace Bool)⟩
  let f : X ⟶ Y := ⟨id, (@continuous_id_iff_le Bool ⊥ ⊤).2 bot_le⟩
  have : IsIso ((forget (TSet topStructureKind.{0})).map f) :=
    (isIso_iff_bijective _).2 Function.bijective_id
  have hf_iso : IsIso f := isIso_of_reflects_iso f (forget (TSet topStructureKind.{0}))
  have hcont : @Continuous Bool Bool ⊤ ⊥ id := by
    have hinv := (TSet.isIso_iff_mem_iso f).1 hf_iso
    have hid_inv : Function.surjInv hinv.1.2 = id :=
      funext fun y ↦ Function.surjInv_eq hinv.1.2 y
    have hmem := hinv.2.2
    rw [hid_inv] at hmem
    exact hmem
  exact not_top_le_bot_bool ((@continuous_id_iff_le Bool ⊤ ⊥).1 hcont)

/-- `forget (TSet topStructureKind.{0})` does not create small limits (`Discrete.{0} PUnit`
limits fail to be reflected). -/
theorem topStructureKind_not_createsLimitsOfSize :
    IsEmpty (CreatesLimitsOfSize.{0, 0} (forget (TSet topStructureKind.{0}))) :=
  ⟨fun h ↦ topStructureKind_not_reflectsIsomorphisms
    ((TSet.nonempty_createsLimitsOfSize_iff_reflectsIsomorphisms).1 ⟨h⟩)⟩

/-- Mathlib's `forget TopCat.{0}` does not reflect isomorphisms. -/
theorem topCat_not_reflectsIsomorphisms : ¬ (forget TopCat.{0}).ReflectsIsomorphisms := by
  intro _
  let X : TopCat.{0} := { carrier := Bool, str := ⊥ }
  let Y : TopCat.{0} := { carrier := Bool, str := ⊤ }
  let f : X ⟶ Y := ConcreteCategory.ofHom (C := TopCat.{0})
    (@ContinuousMap.mk X Y ⊥ ⊤ id ((@continuous_id_iff_le Bool ⊥ ⊤).2 bot_le))
  have : IsIso ((forget TopCat.{0}).map f) :=
    (isIso_iff_bijective ((forget TopCat.{0}).map f)).2 Function.bijective_id
  have hf_iso : IsIso f := isIso_of_reflects_iso f (forget TopCat.{0})
  have hcont : @Continuous Bool Bool ⊤ ⊥ (inv f) :=
    @ContinuousMap.continuous_toFun Y.carrier X.carrier ⊤ ⊥
      (ConcreteCategory.hom (C := TopCat.{0}) (inv f))
  have hinv_id : ∀ b : Bool, (inv f) b = b := fun b ↦ by
    have h := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) b
    have hfb : f b = b := rfl
    change (inv f) (f b) = b at h
    rwa [hfb] at h
  have hcont_id : @Continuous Bool Bool ⊤ ⊥ id := by
    convert hcont using 1
    funext b
    exact (hinv_id b).symm
  exact not_top_le_bot_bool ((@continuous_id_iff_le Bool ⊤ ⊥).1 hcont_id)

/-- Mathlib's `forget TopCat.{0}` does not create small limits. -/
theorem topCat_not_createsLimitsOfSize :
    IsEmpty (CreatesLimitsOfSize.{0, 0} (forget TopCat.{0})) :=
  ⟨fun _ ↦ topCat_not_reflectsIsomorphisms
    (reflectsIsomorphisms_of_createsLimitsOfSize.{0} (forget TopCat.{0}))⟩

end TopCounterexample

section RemarkTwoConcreteFunctors

/-- Given concrete categories `S` and `T` with `E : T ⥤ S` concrete (`E ⋙ forget S ≅ forget T`),
if `forget T` preserves small limits and `forget S` creates small limits, then `E` preserves
small limits. -/
lemma preservesLimitsOfSize_of_concrete {S : Type u'} [Category.{v} S]
    {FS : S → S → Type*} {CS : S → Type u} [∀ X Y, FunLike (FS X Y) (CS X) (CS Y)]
    [ConcreteCategory.{u} S FS]
    {T : Type u''} [Category.{w} T] {FT : T → T → Type*} {CT : T → Type u}
    [∀ X Y, FunLike (FT X Y) (CT X) (CT Y)] [ConcreteCategory.{u} T FT]
    (E : T ⥤ S) (hE : E ⋙ forget S ≅ forget T)
    [PreservesLimitsOfSize.{u, u} (forget T)]
    [CreatesLimitsOfSize.{u, u} (forget S)] : PreservesLimitsOfSize.{u, u} E where
  preservesLimitsOfShape {J _} :=
    { preservesLimit {K} :=
        { preserves {c} hc := ⟨by
            have hcT : IsLimit ((forget T).mapCone c) := isLimitOfPreserves (forget T) hc
            have hcPost : IsLimit ((Cone.postcompose (Functor.isoWhiskerLeft K hE).inv).obj
                ((forget T).mapCone c)) :=
              (IsLimit.postcomposeInvEquiv (Functor.isoWhiskerLeft K hE) _).symm hcT
            let eCone : (Cone.postcompose (Functor.isoWhiskerLeft K hE).inv).obj
                ((forget T).mapCone c) ≅ (forget S).mapCone (E.mapCone c) :=
              Cone.ext (hE.symm.app c.pt) fun j ↦ by
                dsimp
                exact ConcreteCategory.hom_ext _ _ fun x ↦ by
                  have h := ConcreteCategory.congr_hom (hE.inv.naturality (c.π.app j)) x
                  exact h
            exact isLimitOfReflects (forget S) (IsLimit.ofIsoLimit hcPost eCone)⟩ } }

/-- Under `IsSamuelStructure K_T` and `CreatesLimitsOfSize.{u, u} (forget (TSet K_S))`, every
concrete functor `E : TSet K_T ⥤ TSet K_S` preserves all `u`-small limits. -/
lemma TSet.preservesLimitsOfSize_of_concrete {K_S K_T : StructureKind.{u}}
    [IsSamuelStructure K_T] [CreatesLimitsOfSize.{u, u} (forget (TSet K_S))]
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) :
    PreservesLimitsOfSize.{u, u} E :=
  Papers.arxiv_2310_19528.preservesLimitsOfSize_of_concrete E hE

/-- The family of `(S-T)`-functions `X.carrier → Y.carrier` induced by hom-sets
`X ⟶ E.obj Y` along a concrete functor `E : TSet K_T ⥤ TSet K_S`
(`hE : E ⋙ forget _ ≅ forget _`). -/
def concreteFunHom {K_S K_T : StructureKind.{u}} (E : TSet K_T ⥤ TSet K_S)
    (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) (X : TSet K_S) (Y : TSet K_T) :
    Set (X.carrier → Y.carrier) :=
  { φ | ∃ f : X ⟶ E.obj Y, ∀ x, hE.hom.app Y (f x) = φ x }

/-- Unfolding characterization of `concreteFunHom`. -/
@[grind =] lemma mem_concreteFunHom_iff {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    {X : TSet K_S} {Y : TSet K_T} (φ : X.carrier → Y.carrier) :
    φ ∈ concreteFunHom E hE X Y ↔ ∃ f : X ⟶ E.obj Y, ∀ x, hE.hom.app Y (f x) = φ x :=
  Iff.rfl

/-- `concreteFunHom E hE` unconditionally satisfies Axiom `(S-T)₁`. -/
lemma concreteFunHom_comp_mem {K_S K_T : StructureKind.{u}} (E : TSet K_T ⥤ TSet K_S)
    (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) {X : TSet K_S} {Y' Y : TSet K_T}
    {φ : X.carrier → Y'.carrier} (f : Y' ⟶ Y) (hφ : φ ∈ concreteFunHom E hE X Y') :
    (f ∘ φ) ∈ concreteFunHom E hE X Y := by
  obtain ⟨g, hg⟩ := (mem_concreteFunHom_iff E hE φ).1 hφ
  refine (mem_concreteFunHom_iff E hE (f ∘ φ)).2 ⟨g ≫ E.map f, fun x ↦ ?_⟩
  have hnat := ConcreteCategory.congr_hom (hE.hom.naturality f) (g x)
  change hE.hom.app Y (E.map f (g x)) = f (hE.hom.app Y' (g x)) at hnat
  change hE.hom.app Y (E.map f (g x)) = f (φ x)
  rw [hnat, hg x]

/-- Profunctoriality on the domain: `concreteFunHom E hE` is also closed under precomposition by
`S`-morphisms `X' ⟶ X`. -/
lemma concreteFunHom_precomp_mem {K_S K_T : StructureKind.{u}} (E : TSet K_T ⥤ TSet K_S)
    (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) {X' X : TSet K_S} {Y : TSet K_T}
    (g : X' ⟶ X) {φ : X.carrier → Y.carrier} (hφ : φ ∈ concreteFunHom E hE X Y) :
    (φ ∘ g) ∈ concreteFunHom E hE X' Y := by
  obtain ⟨f, hf⟩ := (mem_concreteFunHom_iff E hE φ).1 hφ
  exact (mem_concreteFunHom_iff E hE (φ ∘ g)).2 ⟨g ≫ f, fun x ↦ hf (g x)⟩

/-- If `E : TSet K_T ⥤ TSet K_S` preserves `ι`-indexed products, then `concreteFunHom E hE`
satisfies Axiom `(S-T)₂` for index `ι`. -/
lemma concreteFunHom_pi_mem_of_preserves {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    {ι : Type u} [PreservesLimitsOfShape (Discrete ι) E]
    {X : TSet K_S} {E_fam : ι → TSet K_T}
    (τ : K_T.Struct (∀ i, (E_fam i).carrier)) (hP : IsProductStruct K_T E_fam τ)
    (φ : ∀ i, X.carrier → (E_fam i).carrier)
    (hφ : ∀ i, φ i ∈ concreteFunHom E hE X (E_fam i)) :
    (fun x i ↦ φ i x) ∈ concreteFunHom E hE X ⟨∀ i, (E_fam i).carrier, τ⟩ := by
  let P : TSet K_T := ⟨∀ i, (E_fam i).carrier, τ⟩
  let pr : ∀ i, P ⟶ E_fam i := fun i ↦ ⟨fun x ↦ x i, hP.1 i⟩
  have hFanP : IsLimit (Fan.mk P pr) :=
    Fan.IsLimit.mk _ (fun s ↦ ⟨fun x i ↦ s.proj i x, hP.2 s.pt (fun i ↦ s.proj i)⟩)
      (fun _ _ ↦ by ext _; rfl)
      (fun s m hm ↦ by
        ext x; funext i
        have hmi := ConcreteCategory.congr_hom (hm i) x
        exact hmi)
  have hFanEP : IsLimit (Fan.mk (E.obj P) (fun i ↦ E.map (pr i))) :=
    isLimitFanMkObjOfIsLimit E E_fam pr hFanP
  choose fs hfs using fun i ↦ (mem_concreteFunHom_iff E hE (φ i)).1 (hφ i)
  let liftHom : X ⟶ E.obj P := Fan.IsLimit.lift hFanEP fs
  refine (mem_concreteFunHom_iff E hE _).2 ⟨liftHom, fun x ↦ funext fun i ↦ ?_⟩
  have hnat := ConcreteCategory.congr_hom (hE.hom.naturality (pr i)) (liftHom x)
  have hfac := ConcreteCategory.congr_hom (Fan.IsLimit.fac hFanEP fs i) x
  change hE.hom.app (E_fam i) (E.map (pr i) (liftHom x)) = pr i (hE.hom.app P (liftHom x)) at hnat
  have hfac' : (E.map (pr i)) (liftHom x) = fs i x := hfac
  change (hE.hom.app P (liftHom x)) i = φ i x
  rw [show (hE.hom.app P (liftHom x)) i = pr i (hE.hom.app P (liftHom x)) from rfl, ← hnat,
    hfac', hfs i x]

/-- Under `IsSamuelStructure K_T`, `concreteFunHom E hE` satisfies Axiom `(S-T)₂` if and only if
`E` preserves all `u`-small products. -/
theorem concreteFunHom_pi_mem_iff {K_S K_T : StructureKind.{u}} [IsSamuelStructure K_T]
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) :
    (∀ {ι : Type u} {X : TSet K_S} {E_fam : ι → TSet K_T}
      (τ : K_T.Struct (∀ i, (E_fam i).carrier)), IsProductStruct K_T E_fam τ →
      ∀ (φ : ∀ i, X.carrier → (E_fam i).carrier),
        (∀ i, φ i ∈ concreteFunHom E hE X (E_fam i)) →
          (fun x i ↦ φ i x) ∈ concreteFunHom E hE X ⟨∀ i, (E_fam i).carrier, τ⟩) ↔
      ∀ ι : Type u, PreservesLimitsOfShape (Discrete ι) E := by
  constructor
  · intro hPi ι
    refine ⟨fun {K} ↦ ?_⟩
    suffices PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) E from
      preservesLimit_of_iso_diagram E Discrete.natIsoFunctor.symm
    let E_fam := K.obj ∘ Discrete.mk
    have hLift : ∀ s : Fan fun j ↦ E.obj (E_fam j),
        ∃ f : s.pt ⟶ E.obj (prodObj E_fam), ∀ x i,
          hE.hom.app (E_fam i) (E.map (prodProj E_fam i) (f x)) =
            hE.hom.app (E_fam i) (s.proj i x) := fun s ↦ by
      let φ : ∀ i, s.pt.carrier → (E_fam i).carrier :=
        fun i x ↦ hE.hom.app (E_fam i) (s.proj i x)
      have hφ : ∀ i, φ i ∈ concreteFunHom E hE s.pt (E_fam i) := fun i ↦
        (mem_concreteFunHom_iff E hE _).2 ⟨s.proj i, fun _ ↦ rfl⟩
      have hEx := hPi (prodObj E_fam).struct (isProductStruct_prodObj E_fam) φ hφ
      obtain ⟨f, hf⟩ := (mem_concreteFunHom_iff E hE _).1 hEx
      refine ⟨f, fun x i ↦ ?_⟩
      have hnat := ConcreteCategory.congr_hom (hE.hom.naturality (prodProj E_fam i)) (f x)
      change hE.hom.app (E_fam i) (E.map (prodProj E_fam i) (f x)) =
        prodProj E_fam i (hE.hom.app (prodObj E_fam) (f x)) at hnat
      have hfx : hE.hom.app (prodObj E_fam) (f x) = fun j ↦ φ j x := hf x
      have hpr : prodProj E_fam i (hE.hom.app (prodObj E_fam) (f x)) = φ i x := by
        change (hE.hom.app (prodObj E_fam) (f x)) i = φ i x
        rw [hfx]
      exact hnat.trans hpr
    refine preservesLimit_of_preserves_limit_cone (TSet.isLimitProductFan E_fam)
      ((isLimitMapConeFanMkEquiv E E_fam (prodProj E_fam)).symm
        (Fan.IsLimit.mk _ (fun s ↦ (hLift s).choose)
          (fun s i ↦ ConcreteCategory.ext_apply fun x ↦
            (asIso (hE.hom.app (E_fam i))).toEquiv.injective ((hLift s).choose_spec x i))
          (fun s m hm ↦ ConcreteCategory.ext_apply fun x ↦
            (asIso (hE.hom.app (prodObj E_fam))).toEquiv.injective (funext fun i ↦ by
              have hnatM := ConcreteCategory.congr_hom
                (hE.hom.naturality (prodProj E_fam i)) (m x)
              have hnatL := ConcreteCategory.congr_hom
                (hE.hom.naturality (prodProj E_fam i)) ((hLift s).choose x)
              change hE.hom.app (E_fam i) (E.map (prodProj E_fam i) (m x)) =
                (hE.hom.app (prodObj E_fam) (m x)) i at hnatM
              change hE.hom.app (E_fam i) (E.map (prodProj E_fam i) ((hLift s).choose x)) =
                (hE.hom.app (prodObj E_fam) ((hLift s).choose x)) i at hnatL
              have hmi : (E.map (prodProj E_fam i)) (m x) = s.proj i x :=
                ConcreteCategory.congr_hom (hm i) x
              change (hE.hom.app (prodObj E_fam) (m x)) i =
                (hE.hom.app (prodObj E_fam) ((hLift s).choose x)) i
              rw [← hnatM, ← hnatL, hmi, (hLift s).choose_spec x i]))))
  · intro _ ι X E_fam τ hP φ hφ
    exact concreteFunHom_pi_mem_of_preserves E hE τ hP φ hφ

/-- Predicate expressing Axiom `(S-T)₃` for `concreteFunHom E hE`. -/
def ConcreteFunHomHasSubobjectCorestriction {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) : Prop :=
  ∀ {X : TSet K_S} {Y : TSet K_T} {Z : Set Y.carrier} {τ' : K_T.Struct Z},
    IsInduced Y Z τ' → ∀ {φ : X.carrier → Y.carrier}, φ ∈ concreteFunHom E hE X Y →
      ∀ (hmem : ∀ x, φ x ∈ Z),
        (fun x ↦ (⟨φ x, hmem x⟩ : Z)) ∈ concreteFunHom E hE X ⟨Z, τ'⟩

/-- Unfolding characterization of `ConcreteFunHomHasSubobjectCorestriction`. -/
@[grind =] lemma concreteFunHomHasSubobjectCorestriction_iff {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) :
    ConcreteFunHomHasSubobjectCorestriction E hE ↔
      ∀ {X : TSet K_S} {Y : TSet K_T} {Z : Set Y.carrier} {τ' : K_T.Struct Z},
        IsInduced Y Z τ' → ∀ {φ : X.carrier → Y.carrier}, φ ∈ concreteFunHom E hE X Y →
          ∀ (hmem : ∀ x, φ x ∈ Z),
            (fun x ↦ (⟨φ x, hmem x⟩ : Z)) ∈ concreteFunHom E hE X ⟨Z, τ'⟩ :=
  Iff.rfl

private lemma equalizerMem_concreteFunHom {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    {X Y : TSet K_T} {f g : X ⟶ Y} (s : Fork (E.map f) (E.map g)) :
    (fun x ↦ hE.hom.app X (s.ι x)) ∈ concreteFunHom E hE s.pt X ∧
      ∀ x, hE.hom.app X (s.ι x) ∈ { z : X.carrier | f z = g z } := by
  refine ⟨(mem_concreteFunHom_iff E hE _).2 ⟨s.ι, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
  have hcond := ConcreteCategory.congr_hom s.condition x
  have hnatF := ConcreteCategory.congr_hom (hE.hom.naturality f) (s.ι x)
  have hnatG := ConcreteCategory.congr_hom (hE.hom.naturality g) (s.ι x)
  change (E.map f) (s.ι x) = (E.map g) (s.ι x) at hcond
  change hE.hom.app Y (E.map f (s.ι x)) = f (hE.hom.app X (s.ι x)) at hnatF
  change hE.hom.app Y (E.map g (s.ι x)) = g (hE.hom.app X (s.ι x)) at hnatG
  exact hnatF.symm.trans ((congrArg (hE.hom.app Y) hcond).trans hnatG)

private lemma preservesEqualizers_of_concreteFunHom_subobjectCorestriction
    {K_S K_T : StructureKind.{u}} [IsSamuelStructure K_T]
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    (h3 : ConcreteFunHomHasSubobjectCorestriction E hE) :
    PreservesLimitsOfShape WalkingParallelPair E := by
  refine ⟨fun {K} ↦ ?_⟩
  suffices PreservesLimit (parallelPair (K.map WalkingParallelPairHom.left)
      (K.map WalkingParallelPairHom.right)) E from
    preservesLimit_of_iso_diagram E (diagramIsoParallelPair K).symm
  let f : K.obj WalkingParallelPair.zero ⟶ K.obj WalkingParallelPair.one :=
    K.map WalkingParallelPairHom.left
  let g : K.obj WalkingParallelPair.zero ⟶ K.obj WalkingParallelPair.one :=
    K.map WalkingParallelPairHom.right
  let hEq := isTClosed_equalizer f g
  let eqObj := tClosedObj hEq
  let eqHom : eqObj ⟶ K.obj WalkingParallelPair.zero := tClosedHom hEq
  refine preservesLimit_of_preserves_limit_cone (TSet.isLimitEqualizerFork f g)
    ((isLimitMapConeForkEquiv E _).symm (Fork.IsLimit.mk _
      (fun s ↦ (h3 hEq.choose_spec (equalizerMem_concreteFunHom E hE s).1
        (equalizerMem_concreteFunHom E hE s).2).choose)
      (fun s ↦ by
        let hEx := h3 hEq.choose_spec (equalizerMem_concreteFunHom E hE s).1
          (equalizerMem_concreteFunHom E hE s).2
        refine ConcreteCategory.ext_apply fun x ↦
          (asIso (hE.hom.app _)).toEquiv.injective ?_
        have hnat := ConcreteCategory.congr_hom (hE.hom.naturality eqHom) (hEx.choose x)
        have hspec : hE.hom.app eqObj (hEx.choose x) =
            ⟨hE.hom.app _ (s.ι x), (equalizerMem_concreteFunHom E hE s).2 x⟩ := hEx.choose_spec x
        change hE.hom.app _ (E.map eqHom (hEx.choose x)) =
          eqHom (hE.hom.app eqObj (hEx.choose x)) at hnat
        change hE.hom.app _ (E.map eqHom (hEx.choose x)) = hE.hom.app _ (s.ι x)
        rw [hnat, hspec]
        exact tClosedHom_apply hEq _)
      (fun s m hm ↦ by
        let hEx := h3 hEq.choose_spec (equalizerMem_concreteFunHom E hE s).1
          (equalizerMem_concreteFunHom E hE s).2
        refine ConcreteCategory.ext_apply fun x ↦
          (asIso (hE.hom.app eqObj)).toEquiv.injective ?_
        have hspec : hE.hom.app eqObj (hEx.choose x) =
            ⟨hE.hom.app _ (s.ι x), (equalizerMem_concreteFunHom E hE s).2 x⟩ := hEx.choose_spec x
        change hE.hom.app eqObj (m x) = hE.hom.app eqObj (hEx.choose x)
        rw [hspec]
        apply Subtype.ext
        have hmx := ConcreteCategory.congr_hom hm x
        have hnat := ConcreteCategory.congr_hom (hE.hom.naturality eqHom) (m x)
        change (E.map eqHom) (m x) = s.ι x at hmx
        change hE.hom.app _ (E.map eqHom (m x)) = eqHom (hE.hom.app eqObj (m x)) at hnat
        have heq : (hE.hom.app eqObj (m x)).1 = eqHom (hE.hom.app eqObj (m x)) :=
          (tClosedHom_apply hEq _).symm
        exact heq.trans (hnat.symm.trans (congrArg (hE.hom.app _) hmx)))))

/-- Under `IsSamuelStructure K_T` alone (with no limit-creation hypothesis on `K_S`), if
`concreteFunHom E hE` satisfies Axioms `(S-T)₂` and `(S-T)₃`, then `E` preserves all `u`-small
limits. -/
theorem preservesLimitsOfSize_of_concreteFunHom_two_three {K_S K_T : StructureKind.{u}}
    [IsSamuelStructure K_T]
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    (h2 : ∀ {ι : Type u} {X : TSet K_S} {E_fam : ι → TSet K_T}
      (τ : K_T.Struct (∀ i, (E_fam i).carrier)), IsProductStruct K_T E_fam τ →
      ∀ (φ : ∀ i, X.carrier → (E_fam i).carrier),
        (∀ i, φ i ∈ concreteFunHom E hE X (E_fam i)) →
          (fun x i ↦ φ i x) ∈ concreteFunHom E hE X ⟨∀ i, (E_fam i).carrier, τ⟩)
    (h3 : ConcreteFunHomHasSubobjectCorestriction E hE) :
    PreservesLimitsOfSize.{u, u} E := by
  have : ∀ ι : Type u, PreservesLimitsOfShape (Discrete ι) E :=
    (concreteFunHom_pi_mem_iff E hE).1 h2
  have : PreservesLimitsOfShape WalkingParallelPair E :=
    preservesEqualizers_of_concreteFunHom_subobjectCorestriction E hE h3
  exact preservesLimits_of_preservesEqualizers_and_products E

private lemma injective_forget_map_inducedHom {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    {Y : TSet K_T} {Z : Set Y.carrier} {τ' : K_T.Struct Z} (hInd : IsInduced Y Z τ') :
    Function.Injective ((forget (TSet K_S)).map (E.map (inducedHom hInd))) := by
  let incl : (⟨Z, τ'⟩ : TSet K_T) ⟶ Y := inducedHom hInd
  intro z₁ z₂ hz
  apply (asIso (hE.hom.app ⟨Z, τ'⟩)).toEquiv.injective
  have hn₁ := ConcreteCategory.congr_hom (hE.hom.naturality incl) z₁
  have hn₂ := ConcreteCategory.congr_hom (hE.hom.naturality incl) z₂
  change hE.hom.app Y (E.map incl z₁) = incl (hE.hom.app ⟨Z, τ'⟩ z₁) at hn₁
  change hE.hom.app Y (E.map incl z₂) = incl (hE.hom.app ⟨Z, τ'⟩ z₂) at hn₂
  change (E.map incl) z₁ = (E.map incl) z₂ at hz
  have hval : (hE.hom.app ⟨Z, τ'⟩ z₁).1 = (hE.hom.app ⟨Z, τ'⟩ z₂).1 :=
    (inducedHom_apply hInd _).symm.trans
      (hn₁.symm.trans ((congrArg (hE.hom.app Y) hz).trans
        (hn₂.trans (inducedHom_apply hInd _))))
  exact Subtype.ext hval

/-- Characterization of Axiom `(S-T)₃` for a concrete functor `E : TSet K_T ⥤ TSet K_S`:
`ConcreteFunHomHasSubobjectCorestriction E hE` holds if and only if `E` sends every induced
inclusion `inducedHom hInd` in `TSet K_T` to a `(forget (TSet K_S))`-initial injection. -/
theorem concreteFunHom_subobjectCorestriction_iff_map_inducedHom
    {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) :
    ConcreteFunHomHasSubobjectCorestriction E hE ↔
      ∀ {Y : TSet K_T} {Z : Set Y.carrier} {τ' : K_T.Struct Z} (hInd : IsInduced Y Z τ'),
        IsInitialInjection (forget (TSet K_S)) (E.map (inducedHom hInd)) := by
  constructor
  · intro h3 Y Z τ' hInd
    let incl : (⟨Z, τ'⟩ : TSet K_T) ⟶ Y := inducedHom hInd
    refine (isInitialInjection_iff _ _).2 ⟨(isInitialMorphism_iff _ _).2 fun X g ↦ ?_,
      injective_forget_map_inducedHom E hE hInd⟩
    constructor
    · rintro ⟨g₀, hg₀⟩
      exact ⟨g₀ ≫ E.map incl, fun x ↦ congrArg (E.map incl) (hg₀ x)⟩
    · rintro ⟨k, hk⟩
      let φ : X.carrier → Y.carrier := fun x ↦ hE.hom.app Y (k x)
      have hφ : φ ∈ concreteFunHom E hE X Y := (mem_concreteFunHom_iff E hE φ).2 ⟨k, fun _ ↦ rfl⟩
      have hmem : ∀ x, φ x ∈ Z := fun x ↦ by
        have hkx : k x = E.map incl (g x) := hk x
        have hnat := ConcreteCategory.congr_hom (hE.hom.naturality incl) (g x)
        change hE.hom.app Y (E.map incl (g x)) = incl (hE.hom.app ⟨Z, τ'⟩ (g x)) at hnat
        have hval : φ x = (hE.hom.app ⟨Z, τ'⟩ (g x)).1 :=
          (congrArg (hE.hom.app Y) hkx).trans (hnat.trans (inducedHom_apply hInd _))
        rw [hval]
        exact (hE.hom.app ⟨Z, τ'⟩ (g x)).2
      obtain ⟨g₀, hg₀⟩ := (mem_concreteFunHom_iff E hE _).1 (h3 hInd hφ hmem)
      refine ⟨g₀, fun x ↦ (asIso (hE.hom.app ⟨Z, τ'⟩)).toEquiv.injective ?_⟩
      apply Subtype.ext
      have hnat := ConcreteCategory.congr_hom (hE.hom.naturality incl) (g x)
      change hE.hom.app Y (E.map incl (g x)) = incl (hE.hom.app ⟨Z, τ'⟩ (g x)) at hnat
      have hval : (hE.hom.app ⟨Z, τ'⟩ (g x)).1 = φ x :=
        (inducedHom_apply hInd _).symm.trans (hnat.symm.trans (congrArg (hE.hom.app Y) (hk x).symm))
      exact (congrArg Subtype.val (hg₀ x)).trans hval.symm
  · intro hInit X Y Z τ' hInd φ hφ hmem
    obtain ⟨f, hf⟩ := (mem_concreteFunHom_iff E hE φ).1 hφ
    let incl : (⟨Z, τ'⟩ : TSet K_T) ⟶ Y := inducedHom hInd
    have hrange : Set.range ((forget (TSet K_S)).map f) ⊆
        Set.range ((forget (TSet K_S)).map (E.map incl)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨hE.inv.app ⟨Z, τ'⟩ ⟨φ x, hmem x⟩, ?_⟩
      apply (asIso (hE.hom.app Y)).toEquiv.injective
      have hnat := ConcreteCategory.congr_hom (hE.hom.naturality incl)
        (hE.inv.app ⟨Z, τ'⟩ ⟨φ x, hmem x⟩)
      have hhi : hE.hom.app ⟨Z, τ'⟩ (hE.inv.app ⟨Z, τ'⟩ ⟨φ x, hmem x⟩) = ⟨φ x, hmem x⟩ :=
        ConcreteCategory.congr_hom (hE.inv_hom_id_app ⟨Z, τ'⟩) ⟨φ x, hmem x⟩
      change hE.hom.app Y (E.map incl (hE.inv.app ⟨Z, τ'⟩ ⟨φ x, hmem x⟩)) =
        incl (hE.hom.app ⟨Z, τ'⟩ (hE.inv.app ⟨Z, τ'⟩ ⟨φ x, hmem x⟩)) at hnat
      change (asIso (hE.hom.app Y)).toEquiv ((E.map incl) (hE.inv.app ⟨Z, τ'⟩ ⟨φ x, hmem x⟩)) =
        (asIso (hE.hom.app Y)).toEquiv (f x)
      exact hnat.trans (by
        change incl (hE.hom.app ⟨Z, τ'⟩ (hE.inv.app ⟨Z, τ'⟩ ⟨φ x, hmem x⟩)) = hE.hom.app Y (f x)
        rw [hhi]
        exact (hf x).symm)
    obtain ⟨g, hg, -⟩ := (hInit hInd).existsUnique_factor f hrange
    refine (mem_concreteFunHom_iff E hE _).2 ⟨g, fun x ↦ Subtype.ext ?_⟩
    have hnat := ConcreteCategory.congr_hom (hE.hom.naturality incl) (g x)
    have hgx := ConcreteCategory.congr_hom hg x
    change hE.hom.app Y (E.map incl (g x)) = incl (hE.hom.app ⟨Z, τ'⟩ (g x)) at hnat
    change (E.map incl) (g x) = f x at hgx
    have hval : incl (hE.hom.app ⟨Z, τ'⟩ (g x)) = hE.hom.app Y (f x) :=
      hnat.symm.trans (congrArg (hE.hom.app Y) hgx)
    exact (inducedHom_apply hInd _).symm.trans (hval.trans (hf x))

/-- Non-degenerate characterization of Axioms `(S-T)₂` and `(S-T)₃` for a concrete functor
`E : TSet K_T ⥤ TSet K_S` under `IsSamuelStructure K_T` alone: `concreteFunHom E hE` satisfies
`(S-T)₂` and `(S-T)₃` if and only if `E` preserves all `u`-small limits and maps every induced
inclusion in `TSet K_T` to a `(forget (TSet K_S))`-initial injection. -/
theorem concreteFunHom_rem_two_iff {K_S K_T : StructureKind.{u}} [IsSamuelStructure K_T]
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) :
    ((∀ {ι : Type u} {X : TSet K_S} {E_fam : ι → TSet K_T}
        (τ : K_T.Struct (∀ i, (E_fam i).carrier)), IsProductStruct K_T E_fam τ →
        ∀ (φ : ∀ i, X.carrier → (E_fam i).carrier),
          (∀ i, φ i ∈ concreteFunHom E hE X (E_fam i)) →
            (fun x i ↦ φ i x) ∈ concreteFunHom E hE X ⟨∀ i, (E_fam i).carrier, τ⟩) ∧
      ConcreteFunHomHasSubobjectCorestriction E hE) ↔
      (PreservesLimitsOfSize.{u, u} E ∧
        ∀ {Y : TSet K_T} {Z : Set Y.carrier} {τ' : K_T.Struct Z} (hInd : IsInduced Y Z τ'),
          IsInitialInjection (forget (TSet K_S)) (E.map (inducedHom hInd))) := by
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨preservesLimitsOfSize_of_concreteFunHom_two_three E hE h2 h3,
      (concreteFunHom_subobjectCorestriction_iff_map_inducedHom E hE).1 h3⟩
  · rintro ⟨hPres, hInit⟩
    exact ⟨(concreteFunHom_pi_mem_iff E hE).2 fun _ ↦ inferInstance,
      (concreteFunHom_subobjectCorestriction_iff_map_inducedHom E hE).2 hInit⟩

/-- Under `IsSamuelStructure K_T` and `CreatesLimitsOfSize.{u, u} (forget (TSet K_S))`, every
concrete functor `E : TSet K_T ⥤ TSet K_S` automatically preserves `u`-small limits and satisfies
both `(S-T)₂` and `(S-T)₃`. -/
theorem concreteFunHom_rem_two_automatic {K_S K_T : StructureKind.{u}}
    [IsSamuelStructure K_T] [CreatesLimitsOfSize.{u, u} (forget (TSet K_S))]
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T)) :
    PreservesLimitsOfSize.{u, u} E ∧
      (∀ {ι : Type u} {X : TSet K_S} {E_fam : ι → TSet K_T}
        (τ : K_T.Struct (∀ i, (E_fam i).carrier)), IsProductStruct K_T E_fam τ →
        ∀ (φ : ∀ i, X.carrier → (E_fam i).carrier),
          (∀ i, φ i ∈ concreteFunHom E hE X (E_fam i)) →
            (fun x i ↦ φ i x) ∈ concreteFunHom E hE X ⟨∀ i, (E_fam i).carrier, τ⟩) ∧
      ConcreteFunHomHasSubobjectCorestriction E hE := by
  have hPres : PreservesLimitsOfSize.{u, u} E := TSet.preservesLimitsOfSize_of_concrete E hE
  have hInit : ∀ {Y : TSet K_T} {Z : Set Y.carrier} {τ' : K_T.Struct Z} (hInd : IsInduced Y Z τ'),
      IsInitialInjection (forget (TSet K_S)) (E.map (inducedHom hInd)) := fun hInd ↦
    isInitialInjection_of_injective (forget (TSet K_S)) (E.map (inducedHom hInd))
      (injective_forget_map_inducedHom E hE hInd)
  obtain ⟨h2, h3⟩ := (concreteFunHom_rem_two_iff E hE).2 ⟨hPres, hInit⟩
  exact ⟨hPres, h2, h3⟩

/-- Package `concreteFunHom E hE` into an `STMapping K_S K_T` whenever `E` preserves `u`-small
products. -/
def stMappingOfConcreteFunctor {K_S K_T : StructureKind.{u}}
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    [∀ ι : Type u, PreservesLimitsOfShape (Discrete ι) E] : STMapping K_S K_T where
  Hom := concreteFunHom E hE
  comp_mem f hφ := concreteFunHom_comp_mem E hE f hφ
  pi_mem τ hP φ hφ := concreteFunHom_pi_mem_of_preserves E hE τ hP φ hφ

/-- When `IsSamuelStructure K_T` and `CreatesLimitsOfSize.{u, u} (forget (TSet K_S))`,
`stMappingOfConcreteFunctor E hE` satisfies Axiom `(S-T)₃` for every concrete functor `E`. -/
lemma stMappingOfConcreteFunctor_hasSubobjectCorestriction {K_S K_T : StructureKind.{u}}
    [IsSamuelStructure K_T] [CreatesLimitsOfSize.{u, u} (forget (TSet K_S))]
    (E : TSet K_T ⥤ TSet K_S) (hE : E ⋙ forget (TSet K_S) ≅ forget (TSet K_T))
    [PreservesLimitsOfSize.{u, u} E] :
    (stMappingOfConcreteFunctor E hE).HasSubobjectCorestriction := by
  rw [STMapping.hasSubobjectCorestriction_iff]
  exact (concreteFunHom_rem_two_automatic E hE).2.2

end RemarkTwoConcreteFunctors

end Papers.arxiv_2310_19528
