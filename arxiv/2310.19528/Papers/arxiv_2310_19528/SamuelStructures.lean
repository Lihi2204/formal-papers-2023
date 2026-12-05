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

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.InitialLift
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Rat.Cast.Defs

/-!
# Samuel's Axioms for Structures, T-Sets, and (S-T)-Mappings

Formalization of Samuel's Bourbaki-style axioms for kinds of structures, induced structures,
`T`-closures, and `(S-T)`-mappings from Section 2.1 and the Appendix of Hans-E. Porst,
*The history of the General Adjoint Functor Theorem* (`arXiv:2310.19528`).

## Main declarations

- `Papers.arxiv_2310_19528.StructureKind`, `Papers.arxiv_2310_19528.TSet`,
  `Papers.arxiv_2310_19528.TSetHom`: Bourbaki/Samuel kind of structure (axioms `A₁`–`A₃`) and its
  concrete category over `Type u`, with `u`-small fibers over any base type (`TSet.small_fiber`).
- `Papers.arxiv_2310_19528.IsInduced`, `Papers.arxiv_2310_19528.IsTClosed`,
  `Papers.arxiv_2310_19528.closure`, `Papers.arxiv_2310_19528.IsSamuelStructure`,
  `Papers.arxiv_2310_19528.HasSizeBound`: induced structures (`I₁`–`I₂`), `T`-closed subsets,
  `T`-closure, Samuel's equalizer/intersection/product axioms (`S₁`–`S₂`, `P₁`–`P₂`), and
  Axiom `S₃`, together with the cardinality chain and smallness facts (`fact_card_closure_le`,
  `fact_hasSizeBound`, `fact_hasSizeBound_isoClassOver`).
- `Papers.arxiv_2310_19528.STMapping`,
  `Papers.arxiv_2310_19528.STMapping.HasSubobjectCorestriction`,
  `Papers.arxiv_2310_19528.STMapping.HasIntersectionCorestriction`,
  `Papers.arxiv_2310_19528.STMapping.hasSubobjectCorestriction_iff_hasIntersectionCorestriction`,
  `Papers.arxiv_2310_19528.STMapping.closure_corestriction_mem`: `(S-T)`-mappings
  (`(S-T)₁`–`(S-T)₂`), equivalence of `(S-T)₃` and `(S-T)₃'`, closure-of-image corestriction, and
  the `ℤ ↪ ℚ` independence witness (`exists_stMapping_not_hasSubobjectCorestriction`).

## Source correspondence

Anchored to `main.tex`:
- Section 2.1, items 1–5 (lines 281–288) & Appendix `T`-mappings (`A₁`–`A₃`, lines 537–543):
  `StructureKind`, `TSet`, `TSetHom`.
- Appendix, Induced structures (`I₁`–`I₂`, lines 549–557) & `S₁`–`S₂` (lines 558–563) & `P₁`–`P₂`
  (lines 565–570): `IsInduced`, `IsTClosed`, `closure`, `IsSamuelStructure`.
- Section 2.1, Axiom `S₃` & `\label{fact:}` (lines 318–326): `HasSizeBound`,
  `fact_card_closure_le`, `fact_hasSizeBound`, `fact_hasSizeBound_isoClassOver`,
  `TSet.small_fiber`, `IsTransportable.small_isoClassOver`.
- Section 2.1 & Appendix, `(S-T)`-mappings (`(S-T)₁`, `(S-T)₂`, `Fact`,
  `(S-T)₃`, `(S-T)₃'`, lines 331–364, 572–580): `STMapping`, `STMapping.HasSubobjectCorestriction`,
  `STMapping.HasIntersectionCorestriction`,
  `STMapping.hasSubobjectCorestriction_iff_hasIntersectionCorestriction`,
  `STMapping.closure_corestriction_mem`, `exists_stMapping_not_hasSubobjectCorestriction`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2310_19528

open CategoryTheory PaperLib.CategoryTheory
open scoped Cardinal

universe u v w u'

section StructureKinds

/-- A Samuel/Bourbaki kind of structure over `Type u`: assigns to every set `Y : Type u` a set
`Struct Y : Type u` of `T`-structures, `T`-mappings `Hom τ₁ τ₂`, and `T`-isomorphisms
`Iso τ₁ τ₂` satisfying Samuel's axioms `A₁`, `A₂`, `A₃` and the identity/bijectivity conditions. -/
structure StructureKind : Type (u + 1) where
  /-- The set `T(Y)` of `T`-structures on a set `Y : Type u`. -/
  Struct : Type u → Type u
  /-- The family `Hom τ₁ τ₂` of `T`-mappings from `(Y₁, τ₁)` to `(Y₂, τ₂)`. -/
  Hom : ∀ {Y₁ Y₂ : Type u}, Struct Y₁ → Struct Y₂ → Set (Y₁ → Y₂)
  /-- The family `Iso τ₁ τ₂` of `T`-isomorphisms from `(Y₁, τ₁)` to `(Y₂, τ₂)`. -/
  Iso : ∀ {Y₁ Y₂ : Type u}, Struct Y₁ → Struct Y₂ → Set (Y₁ → Y₂)
  /-- Every `T`-isomorphism is bijective. -/
  iso_bijective : ∀ {Y₁ Y₂ : Type u} {τ₁ : Struct Y₁} {τ₂ : Struct Y₂} {f : Y₁ → Y₂},
    f ∈ Iso τ₁ τ₂ → Function.Bijective f
  /-- For every `T`-set `(Y, τ)`, `id` is a `T`-isomorphism. -/
  id_mem_iso : ∀ {Y : Type u} (τ : Struct Y), id ∈ Iso τ τ
  /-- Axiom `A₁`: every `T`-isomorphism is a `T`-mapping. -/
  iso_subset_hom : ∀ {Y₁ Y₂ : Type u} {τ₁ : Struct Y₁} {τ₂ : Struct Y₂} {f : Y₁ → Y₂},
    f ∈ Iso τ₁ τ₂ → f ∈ Hom τ₁ τ₂
  /-- Axiom `A₂`: composites of `T`-mappings are `T`-mappings. -/
  comp_mem_hom : ∀ {Y₁ Y₂ Y₃ : Type u} {τ₁ : Struct Y₁} {τ₂ : Struct Y₂} {τ₃ : Struct Y₃}
    {f : Y₁ → Y₂} {g : Y₂ → Y₃}, f ∈ Hom τ₁ τ₂ → g ∈ Hom τ₂ τ₃ → g ∘ f ∈ Hom τ₁ τ₃
  /-- Axiom `A₃`: a bijection `e : Y₁ ≃ Y₂` is a `T`-isomorphism iff `e` and `e.symm` are
  `T`-mappings. -/
  mem_iso_iff : ∀ {Y₁ Y₂ : Type u} {τ₁ : Struct Y₁} {τ₂ : Struct Y₂} (e : Y₁ ≃ Y₂),
    (e : Y₁ → Y₂) ∈ Iso τ₁ τ₂ ↔ (e : Y₁ → Y₂) ∈ Hom τ₁ τ₂ ∧ (e.symm : Y₂ → Y₁) ∈ Hom τ₂ τ₁

namespace StructureKind

/-- In any `StructureKind`, `id` is a `T`-mapping. -/
lemma id_mem_hom (T : StructureKind.{u}) {Y : Type u} (τ : T.Struct Y) : id ∈ T.Hom τ τ :=
  T.iso_subset_hom (T.id_mem_iso τ)

/-- Axiom `A₃` in unbundled bijection form. -/
lemma mem_iso_iff_bijective (T : StructureKind.{u}) {Y₁ Y₂ : Type u} {τ₁ : T.Struct Y₁}
    {τ₂ : T.Struct Y₂} {f : Y₁ → Y₂} (hf : Function.Bijective f) :
    f ∈ T.Iso τ₁ τ₂ ↔ f ∈ T.Hom τ₁ τ₂ ∧ Function.surjInv hf.2 ∈ T.Hom τ₂ τ₁ := by
  let e : Y₁ ≃ Y₂ := Equiv.ofBijective f hf
  have he : (e : Y₁ → Y₂) = f := rfl
  have he_symm : (e.symm : Y₂ → Y₁) = Function.surjInv hf.2 := by
    funext y
    exact hf.injective ((e.apply_symm_apply y).trans (Function.surjInv_eq hf.2 y).symm)
  simpa only [he, he_symm] using T.mem_iso_iff e

end StructureKind

/-- A `T`-set `(carrier, struct)` for a kind of structure `T : StructureKind.{u}`. -/
structure TSet (T : StructureKind.{u}) : Type (u + 1) where
  /-- The underlying carrier set of the `T`-set. -/
  carrier : Type u
  /-- The `T`-structure on `carrier`. -/
  struct : T.Struct carrier

/-- Extensionality for `TSet` with matching carrier and `HEq` structures. -/
@[ext] lemma TSet.ext {T : StructureKind.{u}} {A B : TSet T} (hcar : A.carrier = B.carrier)
    (hstr : HEq A.struct B.struct) : A = B := by
  cases A; cases B; cases hcar; cases hstr; rfl

/-- A `T`-mapping `(A, τ₁) ⟶ (B, τ₂)` for `A, B : TSet T`. -/
@[ext] structure TSetHom {T : StructureKind.{u}} (A B : TSet T) : Type u where
  /-- The underlying function between carrier types. -/
  toFun : A.carrier → B.carrier
  /-- Proof that `toFun` belongs to `T.Hom A.struct B.struct`. -/
  mem_hom : toFun ∈ T.Hom A.struct B.struct

namespace TSetHom

variable {T : StructureKind.{u}}

instance {A B : TSet T} : FunLike (TSetHom A B) A.carrier B.carrier where
  coe := TSetHom.toFun
  coe_injective f g h := by cases f; cases g; simp_all

/-- Definitional evaluation of `TSetHom.mk`. -/
@[simp, grind =] lemma coe_mk {A B : TSet T} (f : A.carrier → B.carrier)
    (hf : f ∈ T.Hom A.struct B.struct) :
    ((⟨f, hf⟩ : TSetHom A B) : A.carrier → B.carrier) = f := rfl

/-- Underlying `toFun` equals coercion to function. -/
lemma toFun_eq_coe {A B : TSet T} (f : TSetHom A B) : f.toFun = f := rfl

end TSetHom

/-- Category structure on `TSet T` induced by `id` and composition of `T`-mappings (`A₁`, `A₂`). -/
instance instLargeCategoryTSet {T : StructureKind.{u}} : LargeCategory (TSet T) where
  Hom := TSetHom
  id A := ⟨id, T.id_mem_hom A.struct⟩
  comp f g := ⟨g.toFun ∘ f.toFun, T.comp_mem_hom f.mem_hom g.mem_hom⟩

/-- Concrete category structure on `TSet T` over `Type u`. -/
instance instConcreteCategoryTSet {T : StructureKind.{u}} :
    ConcreteCategory (TSet T) (TSetHom (T := T)) where
  hom f := f
  ofHom f := f

namespace TSet

variable {T : StructureKind.{u}}

/-- The forgetful functor on `TSet T` sends `A` to `A.carrier`. -/
@[simp, grind =] lemma forget_obj (A : TSet T) :
    (forget (TSet T)).obj A = A.carrier := rfl

/-- Evaluating a `TSetHom` via the forgetful functor agrees with function application. -/
@[simp, grind =] lemma forget_map_apply {A B : TSet T} (f : A ⟶ B) (x : A.carrier) :
    (forget (TSet T)).map f x = f x := rfl

/-- Categorical isomorphisms in `TSet T` correspond exactly to `T`-isomorphisms (`A₃`). -/
theorem isIso_iff_mem_iso {A B : TSet T} (f : A ⟶ B) :
    IsIso f ↔ (f : A.carrier → B.carrier) ∈ T.Iso A.struct B.struct := by
  constructor
  · intro _
    let g := inv f
    have hleft : ∀ x : A.carrier, g (f x) = x := fun x ↦ by
      have h := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) x
      simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using h
    have hright : ∀ y : B.carrier, f (g y) = y := fun y ↦ by
      have h := ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y
      simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using h
    let e : A.carrier ≃ B.carrier := ⟨f, g, hleft, hright⟩
    exact (T.mem_iso_iff e).2 ⟨f.mem_hom, g.mem_hom⟩
  · intro hf
    have hbij : Function.Bijective (f : A.carrier → B.carrier) := T.iso_bijective hf
    let e : A.carrier ≃ B.carrier := Equiv.ofBijective f hbij
    have hg : (e.symm : B.carrier → A.carrier) ∈ T.Hom B.struct A.struct :=
      ((T.mem_iso_iff e).1 hf).2
    refine ⟨⟨⟨e.symm, hg⟩, ?_, ?_⟩⟩
    · ext x; exact e.symm_apply_apply x
    · ext y; exact e.apply_symm_apply y

/-- For any `T : StructureKind.{u}` and any set `Y : Type u`, the fiber of `T`-objects over `Y`
is `u`-small (via `T.Struct Y : Type u`). -/
lemma small_fiber (T : StructureKind.{u}) (Y : Type u) :
    Small.{u} { A : TSet T // (forget (TSet T)).obj A = Y } := by
  let equiv : { A : TSet T // (forget (TSet T)).obj A = Y } ≃ T.Struct Y :=
    { toFun A := A.2 ▸ A.1.struct
      invFun τ := ⟨⟨Y, τ⟩, rfl⟩
      left_inv A := by
        rcases A with ⟨⟨X, τ⟩, rfl⟩
        rfl
      right_inv _ := rfl }
  exact ⟨⟨T.Struct Y, ⟨equiv⟩⟩⟩

end TSet

/-- Setoid identifying objects in a concrete category `C` over `Type u` whose underlying sets are
in bijection with `Y` whenever they are isomorphic in `C`. -/
def IsoClassOverSetoid {C : Type u'} [Category.{v} C] (U : C ⥤ Type u) (Y : Type u) :
    Setoid { A : C // Nonempty (U.obj A ≃ Y) } where
  r A B := Nonempty (A.1 ≅ B.1)
  iseqv :=
    ⟨fun A ↦ ⟨Iso.refl A.1⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

/-- Isomorphism classes of `C`-objects with underlying set equivalent to `Y`. -/
abbrev IsoClassOver {C : Type u'} [Category.{v} C] (U : C ⥤ Type u) (Y : Type u) :
    Type u' :=
  Quotient (IsoClassOverSetoid U Y)

/-- Fiber-smallness of a concrete functor `U : C ⥤ Type u`: for every `Y : Type u`, the type of
isomorphism classes of objects over `Y` is `u`-small. -/
class FiberSmall {C : Type u'} [Category.{v} C] (U : C ⥤ Type u) : Prop where
  /-- For every set `Y : Type u`, isomorphism classes of objects over `Y` form a `u`-small
  type. -/
  small_isoClassOver : ∀ Y : Type u, Small.{u} (IsoClassOver U Y)

attribute [instance] FiberSmall.small_isoClassOver

/-- Unfolding characterization of `FiberSmall`. -/
@[grind =] lemma fiberSmall_iff {C : Type u'} [Category.{v} C] (U : C ⥤ Type u) :
    FiberSmall U ↔ ∀ Y : Type u, Small.{u} (IsoClassOver U Y) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Bourbaki transport of structure: every structure on `Y₁` transports along any bijection
`e : Y₁ ≃ Y₂` to a structure on `Y₂` making `e` a `T`-isomorphism. -/
class IsTransportable (T : StructureKind.{u}) : Prop where
  /-- Transport of structure along any bijection `e : Y₁ ≃ Y₂`. -/
  exists_transport : ∀ {Y₁ Y₂ : Type u} (τ₁ : T.Struct Y₁) (e : Y₁ ≃ Y₂),
    ∃ τ₂ : T.Struct Y₂, (e : Y₁ → Y₂) ∈ T.Iso τ₁ τ₂

/-- Unfolding characterization of `IsTransportable`. -/
@[grind =] lemma isTransportable_iff (T : StructureKind.{u}) :
    IsTransportable T ↔ ∀ {Y₁ Y₂ : Type u} (τ₁ : T.Struct Y₁) (e : Y₁ ≃ Y₂),
      ∃ τ₂ : T.Struct Y₂, (e : Y₁ → Y₂) ∈ T.Iso τ₁ τ₂ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every transportable `StructureKind` gives rise to a fiber-small concrete category `TSet T`. -/
instance IsTransportable.fiberSmall (T : StructureKind.{u}) [IsTransportable T] :
    FiberSmall (forget (TSet T)) where
  small_isoClassOver Y := by
    classical
    let liftObj : { A : TSet T // Nonempty (A.carrier ≃ Y) } → T.Struct Y := fun A ↦
      (IsTransportable.exists_transport A.1.struct A.2.some).choose
    have hIso : ∀ A : { A : TSet T // Nonempty (A.carrier ≃ Y) },
        Nonempty (A.1 ≅ ⟨Y, liftObj A⟩) := fun A ↦ by
      have hmem := (IsTransportable.exists_transport A.1.struct A.2.some).choose_spec
      let φ : A.1 ⟶ ⟨Y, liftObj A⟩ := ⟨A.2.some, T.iso_subset_hom hmem⟩
      have : IsIso φ := (TSet.isIso_iff_mem_iso φ).2 hmem
      exact ⟨asIso φ⟩
    let toClass : T.Struct Y → IsoClassOver (forget (TSet T)) Y := fun τ ↦
      Quotient.mk (IsoClassOverSetoid (forget (TSet T)) Y) ⟨⟨Y, τ⟩, ⟨Equiv.refl Y⟩⟩
    have hsurj : Function.Surjective toClass := by
      intro q
      induction q using Quotient.ind with
      | _ A =>
        refine ⟨liftObj A, Quotient.sound ?_⟩
        exact ⟨(hIso A).some.symm⟩
    exact small_of_surjective hsurj

/-- Unbundled corollary of `IsTransportable.fiberSmall`: isomorphism classes of `T`-sets over any
set `Y` form a `u`-small type. -/
lemma IsTransportable.small_isoClassOver (T : StructureKind.{u}) [IsTransportable T]
    (Y : Type u) : Small.{u} (IsoClassOver (forget (TSet T)) Y) :=
  inferInstance

end StructureKinds

section InducedAndSamuelAxioms

variable {T : StructureKind.{u}}

/-- Samuel's axioms `I₁`–`I₂`: a structure `τ'` on `Z ⊆ Y.carrier` is *induced* by `Y` when
`Subtype.val : Z → Y.carrier` is a `T`-mapping (`I₁`) and any `T`-mapping `F ⟶ Y` factoring through
`Z` factors as a `T`-mapping into `(Z, τ')` (`I₂`). -/
def IsInduced (Y : TSet T) (Z : Set Y.carrier) (τ' : T.Struct Z) : Prop :=
  (Subtype.val ∈ T.Hom τ' Y.struct) ∧
    ∀ ⦃F : TSet T⦄ (f : F ⟶ Y) (hf : ∀ x, f x ∈ Z),
      (fun x ↦ (⟨f x, hf x⟩ : Z)) ∈ T.Hom F.struct τ'

/-- Unfolding characterization of `IsInduced`. -/
@[grind =] lemma isInduced_iff (Y : TSet T) (Z : Set Y.carrier) (τ' : T.Struct Z) :
    IsInduced Y Z τ' ↔
      (Subtype.val ∈ T.Hom τ' Y.struct) ∧
        ∀ ⦃F : TSet T⦄ (f : F ⟶ Y) (hf : ∀ x, f x ∈ Z),
          (fun x ↦ (⟨f x, hf x⟩ : Z)) ∈ T.Hom F.struct τ' :=
  Iff.rfl

/-- Canonical `TSet` inclusion morphism `(Z, τ') ⟶ Y` for an induced structure `τ'`. -/
def inducedHom {Y : TSet T} {Z : Set Y.carrier} {τ' : T.Struct Z} (h : IsInduced Y Z τ') :
    (⟨Z, τ'⟩ : TSet T) ⟶ Y :=
  ⟨Subtype.val, h.1⟩

/-- Evaluating `inducedHom` gives `Subtype.val`. -/
@[simp, grind =] lemma inducedHom_apply {Y : TSet T} {Z : Set Y.carrier} {τ' : T.Struct Z}
    (h : IsInduced Y Z τ') (z : Z) : inducedHom h z = z.1 := rfl

/-- An induced inclusion `inducedHom h` is an initial injection for `forget (TSet T)`. -/
lemma isInitialInjection_inducedHom {Y : TSet T} {Z : Set Y.carrier} {τ' : T.Struct Z}
    (h : IsInduced Y Z τ') : IsInitialInjection (forget (TSet T)) (inducedHom h) := by
  refine (isInitialInjection_iff _ _).2 ⟨(isInitialMorphism_iff _ _).2 fun F g ↦ ?_,
    Subtype.coe_injective⟩
  constructor
  · rintro ⟨g₀, hg₀⟩
    refine ⟨g₀ ≫ inducedHom h, fun x ↦ ?_⟩
    change (inducedHom h) (g₀ x) = (inducedHom h) (g x)
    exact congrArg (inducedHom h) (hg₀ x)
  · rintro ⟨k, hk⟩
    have hmem : ∀ x : F.carrier, k x ∈ Z := fun x ↦ by
      have hkx : k x = (g x).1 := hk x
      rw [hkx]
      exact (g x).2
    refine ⟨⟨fun x ↦ ⟨k x, hmem x⟩, h.2 k hmem⟩, fun x ↦ Subtype.ext ?_⟩
    exact hk x

/-- Any two structures induced by `Y` on the same subset `Z` yield isomorphic subobjects over
`Y`. -/
noncomputable def inducedIso {Y : TSet T} {Z : Set Y.carrier} {τ₁ τ₂ : T.Struct Z}
    (h₁ : IsInduced Y Z τ₁) (h₂ : IsInduced Y Z τ₂) :
    (⟨Z, τ₁⟩ : TSet T) ≅ ⟨Z, τ₂⟩ := by
  have h12 : id ∈ T.Hom τ₁ τ₂ := h₂.2 (inducedHom h₁) (fun z ↦ z.2)
  have h21 : id ∈ T.Hom τ₂ τ₁ := h₁.2 (inducedHom h₂) (fun z ↦ z.2)
  let φ : (⟨Z, τ₁⟩ : TSet T) ⟶ ⟨Z, τ₂⟩ := ⟨id, h12⟩
  have hIso : IsIso φ :=
    (TSet.isIso_iff_mem_iso φ).2 ((T.mem_iso_iff (Equiv.refl Z)).2 ⟨h12, h21⟩)
  exact asIso φ

/-- A subset `Z ⊆ Y.carrier` is `T`-closed if it admits an induced `T`-structure (`I₁`–`I₂`). -/
def IsTClosed (Y : TSet T) (Z : Set Y.carrier) : Prop :=
  ∃ τ' : T.Struct Z, IsInduced Y Z τ'

/-- Unfolding characterization of `IsTClosed`. -/
@[grind =] lemma isTClosed_iff (Y : TSet T) (Z : Set Y.carrier) :
    IsTClosed Y Z ↔ ∃ τ' : T.Struct Z, IsInduced Y Z τ' := Iff.rfl

/-- For a `T`-closed subset `Z`, pick a `TSet` representative `(Z, τ')` with induced inclusion. -/
noncomputable def tClosedObj {Y : TSet T} {Z : Set Y.carrier} (hZ : IsTClosed Y Z) : TSet T :=
  ⟨Z, hZ.choose⟩

/-- Underlying carrier of `tClosedObj hZ` is `Z` (not `@[simp]` to avoid rewriting `DFunLike.coe`
argument types). -/
@[grind =] lemma tClosedObj_carrier {Y : TSet T} {Z : Set Y.carrier}
    (hZ : IsTClosed Y Z) : (tClosedObj hZ).carrier = Z := rfl

/-- Canonical inclusion morphism from `tClosedObj hZ` into `Y`. -/
noncomputable def tClosedHom {Y : TSet T} {Z : Set Y.carrier} (hZ : IsTClosed Y Z) :
    tClosedObj hZ ⟶ Y :=
  inducedHom hZ.choose_spec

/-- Evaluating `tClosedHom hZ` yields `Subtype.val`. -/
@[simp, grind =] lemma tClosedHom_apply {Y : TSet T} {Z : Set Y.carrier}
    (hZ : IsTClosed Y Z) (z : Z) : tClosedHom hZ z = z.1 := rfl

/-- `tClosedHom hZ` is an initial injection for `forget (TSet T)`. -/
lemma isInitialInjection_tClosedHom {Y : TSet T} {Z : Set Y.carrier} (hZ : IsTClosed Y Z) :
    IsInitialInjection (forget (TSet T)) (tClosedHom hZ) :=
  isInitialInjection_inducedHom hZ.choose_spec

/-- The `T`-closure `closure Y Z` of a subset `Z ⊆ Y.carrier` is the intersection of all
`T`-closed subsets of `Y` containing `Z`. -/
def closure (Y : TSet T) (Z : Set Y.carrier) : Set Y.carrier :=
  ⋂₀ { S : Set Y.carrier | IsTClosed Y S ∧ Z ⊆ S }

/-- Unfolding characterization of `closure`. -/
lemma closure_def (Y : TSet T) (Z : Set Y.carrier) :
    closure Y Z = ⋂₀ { S : Set Y.carrier | IsTClosed Y S ∧ Z ⊆ S } := rfl

/-- Any subset `Z` is contained in its `T`-closure `closure Y Z`. -/
lemma subset_closure (Y : TSet T) (Z : Set Y.carrier) : Z ⊆ closure Y Z := by
  intro x hx S hS
  exact hS.2 hx

/-- Any `T`-closed subset `S` containing `Z` contains `closure Y Z`. -/
lemma closure_minimal {Y : TSet T} {Z S : Set Y.carrier} (hZ : Z ⊆ S) (hS : IsTClosed Y S) :
    closure Y Z ⊆ S :=
  Set.sInter_subset_of_mem ⟨hS, hZ⟩

/-- Monotonicity of `T`-closure. -/
lemma closure_mono {Y : TSet T} {Z₁ Z₂ : Set Y.carrier} (h : Z₁ ⊆ Z₂) :
    closure Y Z₁ ⊆ closure Y Z₂ := by
  intro x hx S hS
  exact hx S ⟨hS.1, h.trans hS.2⟩

/-- The `T`-closure of `Set.univ` is `Set.univ`. -/
@[simp] lemma closure_univ (Y : TSet T) : closure Y Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_closure Y Set.univ)

/-- Predicate stating Samuel's product axioms `P₁`–`P₂` on a `T`-structure `τ` on
`∀ i, (E i).carrier`. -/
def IsProductStruct (T : StructureKind.{u}) {ι : Type u} (E : ι → TSet T)
    (τ : T.Struct (∀ i, (E i).carrier)) : Prop :=
  (∀ i : ι, (fun x : ∀ j, (E j).carrier ↦ x i) ∈ T.Hom τ (E i).struct) ∧
    ∀ (X : TSet T) (f : ∀ i : ι, X ⟶ E i),
      (fun x : X.carrier ↦ fun i ↦ f i x) ∈ T.Hom X.struct τ

/-- Unfolding characterization of `IsProductStruct`. -/
@[grind =] lemma isProductStruct_iff (T : StructureKind.{u}) {ι : Type u} (E : ι → TSet T)
    (τ : T.Struct (∀ i, (E i).carrier)) :
    IsProductStruct T E τ ↔
      (∀ i : ι, (fun x : ∀ j, (E j).carrier ↦ x i) ∈ T.Hom τ (E i).struct) ∧
        ∀ (X : TSet T) (f : ∀ i : ι, X ⟶ E i),
          (fun x : X.carrier ↦ fun i ↦ f i x) ∈ T.Hom X.struct τ :=
  Iff.rfl

/-- Samuel's axioms `S₁`, `S₂`, `P₁`, `P₂` for a kind of structure `T : StructureKind.{u}`
(with `A₁`–`A₃` built into `StructureKind` and `I₁`–`I₂` into `IsTClosed`). -/
class IsSamuelStructure (T : StructureKind.{u}) : Prop where
  /-- Axiom `S₁`: the locus where a `u`-small family of `T`-mappings agrees is `T`-closed. -/
  eq_isTClosed : ∀ {ι : Type u} {E Y : TSet T} (f : ι → (E ⟶ Y)),
    IsTClosed E { x : E.carrier | ∀ i j : ι, f i x = f j x }
  /-- Axiom `S₂`: any `u`-small intersection of `T`-closed subsets is `T`-closed. -/
  iInter_isTClosed : ∀ {ι : Type u} (Y : TSet T) (Z : ι → Set Y.carrier),
    (∀ i, IsTClosed Y (Z i)) → IsTClosed Y (⋂ i, Z i)
  /-- Axioms `P₁`–`P₂`: every `u`-small family of `T`-sets admits a categorical product structure
  on the Cartesian product. -/
  exists_product : ∀ {ι : Type u} (E : ι → TSet T),
    ∃ τ : T.Struct (∀ i, (E i).carrier), IsProductStruct T E τ

section SamuelConsequences

variable [IsSamuelStructure T]

/-- Under Axiom `S₁`, the equalizer `{ x | f x = g x }` of a pair of `T`-mappings is `T`-closed. -/
lemma isTClosed_equalizer {E Y : TSet T} (f g : E ⟶ Y) :
    IsTClosed E { x : E.carrier | f x = g x } := by
  have h := IsSamuelStructure.eq_isTClosed (T := T) (ι := ULift.{u} Bool) (E := E) (Y := Y)
    (fun b ↦ cond b.down f g)
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, ULift.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true]
  exact ⟨fun hfg ↦ ⟨⟨trivial, hfg.symm⟩, ⟨hfg, trivial⟩⟩, fun hfg ↦ hfg.2.1⟩

/-- Under Axiom `S₂`, `Set.univ` is `T`-closed (empty intersection). -/
lemma isTClosed_univ (Y : TSet T) : IsTClosed Y Set.univ := by
  have h := IsSamuelStructure.iInter_isTClosed (T := T) (ι := PEmpty.{u + 1}) Y
    (fun i ↦ PEmpty.elim i) (fun i ↦ i.elim)
  simpa using h

/-- Under Axiom `S₂`, `closure Y Z` is `T`-closed. -/
lemma isTClosed_closure (Y : TSet T) (Z : Set Y.carrier) : IsTClosed Y (closure Y Z) := by
  let S : Set (Set Y.carrier) := { A : Set Y.carrier | IsTClosed Y A ∧ Z ⊆ A }
  have h := IsSamuelStructure.iInter_isTClosed (T := T) (ι := S) Y (fun s ↦ s.1)
    (fun s ↦ s.2.1)
  have heq : (⋂ s : S, s.1) = closure Y Z := by
    ext x
    simp [closure, S]
  rwa [heq] at h

omit [IsSamuelStructure T] in
/-- For any `T`-closed subset `Z ⊆ Y.carrier`, `closure Y Z = Z`. -/
lemma IsTClosed.closure_eq {Y : TSet T} {Z : Set Y.carrier} (hZ : IsTClosed Y Z) :
    closure Y Z = Z :=
  le_antisymm (closure_minimal Set.Subset.rfl hZ) (subset_closure Y Z)

/-- Under Axiom `S₂`, `closure Y (closure Y Z) = closure Y Z`. -/
@[simp] lemma closure_closure (Y : TSet T) (Z : Set Y.carrier) :
    closure Y (closure Y Z) = closure Y Z :=
  (isTClosed_closure Y Z).closure_eq

/-- Under Axiom `S₂`, any `Sort w`-indexed intersection of `T`-closed sets is `T`-closed. -/
lemma isTClosed_iInter_sort {ι : Sort w} (Y : TSet T) (Z : ι → Set Y.carrier)
    (hZ : ∀ i, IsTClosed Y (Z i)) : IsTClosed Y (⋂ i, Z i) := by
  let S : Set (Set Y.carrier) := { A : Set Y.carrier | ∃ i : ι, Z i = A }
  have h := IsSamuelStructure.iInter_isTClosed (T := T) (ι := S) Y (fun s ↦ s.1)
    (fun s ↦ by rcases s.2 with ⟨i, hi⟩; rw [← hi]; exact hZ i)
  have heq : (⋂ s : S, s.1) = ⋂ i, Z i := by
    ext x
    simp [S]
  rwa [heq] at h

/-- Chosen product `T`-set for a `u`-small family `E : ι → TSet T`. -/
noncomputable def prodObj {ι : Type u} (E : ι → TSet T) : TSet T :=
  ⟨∀ i, (E i).carrier, (IsSamuelStructure.exists_product E).choose⟩

/-- Carrier of `prodObj E` is `∀ i, (E i).carrier` (not `@[simp]` to avoid rewriting `DFunLike.coe`
argument types). -/
@[grind =] lemma prodObj_carrier {ι : Type u} (E : ι → TSet T) :
    (prodObj E).carrier = ∀ i, (E i).carrier := rfl

/-- `prodObj E` satisfies `IsProductStruct`. -/
lemma isProductStruct_prodObj {ι : Type u} (E : ι → TSet T) :
    IsProductStruct T E (prodObj E).struct :=
  (IsSamuelStructure.exists_product E).choose_spec

/-- Canonical `i`-th projection out of `prodObj E`. -/
noncomputable def prodProj {ι : Type u} (E : ι → TSet T) (i : ι) : prodObj E ⟶ E i :=
  ⟨fun x ↦ x i, (isProductStruct_prodObj E).1 i⟩

/-- Evaluating `prodProj E i` at `x` gives `x i`. -/
@[simp, grind =] lemma prodProj_apply {ι : Type u} (E : ι → TSet T) (i : ι)
    (x : ∀ j, (E j).carrier) : prodProj E i x = x i := rfl

/-- Product tupling morphism into `prodObj E`. -/
noncomputable def prodLift {ι : Type u} {X : TSet T} {E : ι → TSet T} (f : ∀ i, X ⟶ E i) :
    X ⟶ prodObj E :=
  ⟨fun x i ↦ f i x, (isProductStruct_prodObj E).2 X f⟩

/-- Evaluating `prodLift f` at `x` gives `fun i ↦ f i x`. -/
@[simp, grind =] lemma prodLift_apply {ι : Type u} {X : TSet T} {E : ι → TSet T}
    (f : ∀ i, X ⟶ E i) (x : X.carrier) : prodLift f x = fun i ↦ f i x := rfl

/-- `prodLift f ≫ prodProj E i = f i`. -/
@[reassoc (attr := simp)] lemma prodLift_comp_prodProj {ι : Type u} {X : TSet T}
    {E : ι → TSet T} (f : ∀ i, X ⟶ E i) (i : ι) :
    prodLift f ≫ prodProj E i = f i := by
  ext x; rfl

end SamuelConsequences

/-- Samuel's Axiom `S₃`: there exists a monotone cardinal function `κ` bounding the cardinality
of the `T`-closure of any subset `Z` of any `T`-set `Y`. -/
def HasSizeBound (T : StructureKind.{u}) : Prop :=
  ∃ κ : Cardinal.{u} → Cardinal.{u}, Monotone κ ∧
    ∀ (Y : TSet T) (Z : Set Y.carrier), #(closure Y Z) ≤ κ (#Z)

/-- Unfolding characterization of `HasSizeBound`. -/
@[grind =] lemma hasSizeBound_iff (T : StructureKind.{u}) :
    HasSizeBound T ↔ ∃ κ : Cardinal.{u} → Cardinal.{u}, Monotone κ ∧
      ∀ (Y : TSet T) (Z : Set Y.carrier), #(closure Y Z) ≤ κ (#Z) :=
  Iff.rfl

/-- For any `T`-object `Y`, subset `Z ⊆ Y.carrier`, and cardinal bound `κ` witnessing Axiom `S₃`,
one has `#(closure Y Z) ≤ #Y.carrier = #((forget _).obj Y) ≤ κ (#Y.carrier)`. -/
theorem fact_card_closure_le {T : StructureKind.{u}} {κ : Cardinal.{u} → Cardinal.{u}}
    (hκ : ∀ (Y : TSet T) (Z : Set Y.carrier), #(closure Y Z) ≤ κ (#Z))
    (Y : TSet T) (Z : Set Y.carrier) :
    #(closure Y Z) ≤ #Y.carrier ∧
      #Y.carrier = #((forget (TSet T)).obj Y) ∧
      #Y.carrier ≤ κ (#Y.carrier) := by
  refine ⟨Cardinal.mk_set_le (closure Y Z), rfl, ?_⟩
  have hUniv := hκ Y (Set.univ : Set Y.carrier)
  rw [closure_univ] at hUniv
  have heq : #(Set.univ : Set Y.carrier) = #Y.carrier := by simp
  rwa [heq] at hUniv

/-- Under `HasSizeBound T`, there exists a single monotone cardinal function `κ` satisfying
`#(closure Y Z) ≤ κ (#Z)` for every `T`-object `Y` and subset `Z ⊆ Y.carrier`, such that
`#(closure Y Z) ≤ #Y.carrier = #((forget _).obj Y) ≤ κ (#Y.carrier)` and the strict fiber
`{ A : TSet T // (forget (TSet T)).obj A = Y.carrier }` is `u`-small. -/
theorem fact_hasSizeBound {T : StructureKind.{u}} (hS3 : HasSizeBound T) :
    ∃ κ : Cardinal.{u} → Cardinal.{u}, Monotone κ ∧
      (∀ (Y : TSet T) (Z : Set Y.carrier), #(closure Y Z) ≤ κ (#Z)) ∧
      (∀ (Y : TSet T) (Z : Set Y.carrier),
        (#(closure Y Z) ≤ #Y.carrier ∧
          #Y.carrier = #((forget (TSet T)).obj Y) ∧
          #Y.carrier ≤ κ (#Y.carrier)) ∧
        Small.{u} { A : TSet T // (forget (TSet T)).obj A = Y.carrier }) := by
  obtain ⟨κ, hmono, hκ⟩ := hS3
  exact ⟨κ, hmono, hκ, fun Y Z ↦ ⟨fact_card_closure_le hκ Y Z, TSet.small_fiber T Y.carrier⟩⟩

/-- Under `IsTransportable T` and `HasSizeBound T`, there exists a single monotone cardinal
function `κ` satisfying `#(closure Y Z) ≤ κ (#Z)` for every `T`-object `Y` and `Z ⊆ Y.carrier`,
together with `#(closure Y Z) ≤ #Y.carrier = #((forget _).obj Y) ≤ κ (#Y.carrier)` and `u`-smallness
of both the strict fiber over `Y.carrier` and `IsoClassOver (forget (TSet T)) Y.carrier`. -/
theorem fact_hasSizeBound_isoClassOver {T : StructureKind.{u}} [IsTransportable T]
    (hS3 : HasSizeBound T) :
    ∃ κ : Cardinal.{u} → Cardinal.{u}, Monotone κ ∧
      (∀ (Y : TSet T) (Z : Set Y.carrier), #(closure Y Z) ≤ κ (#Z)) ∧
      (∀ (Y : TSet T) (Z : Set Y.carrier),
        (#(closure Y Z) ≤ #Y.carrier ∧
          #Y.carrier = #((forget (TSet T)).obj Y) ∧
          #Y.carrier ≤ κ (#Y.carrier)) ∧
        Small.{u} { A : TSet T // (forget (TSet T)).obj A = Y.carrier } ∧
        Small.{u} (IsoClassOver (forget (TSet T)) Y.carrier)) := by
  obtain ⟨κ, hmono, hκ⟩ := hS3
  exact ⟨κ, hmono, hκ, fun Y Z ↦ ⟨fact_card_closure_le hκ Y Z,
    TSet.small_fiber T Y.carrier, IsTransportable.small_isoClassOver T Y.carrier⟩⟩

end InducedAndSamuelAxioms

section STMappings

/-- Samuel's `(S-T)`-mappings satisfying `(S-T)₁` and `(S-T)₂`: a family of sets of functions
`X.carrier → Y.carrier` closed under postcomposition by `T`-mappings and under `T`-products. -/
structure STMapping (S T : StructureKind.{u}) : Type (u + 1) where
  /-- The set `M((X, σ), (Y, τ))` of `(S-T)`-mappings from `X : TSet S` to `Y : TSet T`. -/
  Hom : ∀ (X : TSet S) (Y : TSet T), Set (X.carrier → Y.carrier)
  /-- Axiom `(S-T)₁`: postcomposing an `(S-T)`-mapping by a `T`-mapping gives an `(S-T)`-mapping. -/
  comp_mem : ∀ {X : TSet S} {Y' Y : TSet T} {φ : X.carrier → Y'.carrier} (f : Y' ⟶ Y),
    φ ∈ Hom X Y' → (f ∘ φ) ∈ Hom X Y
  /-- Axiom `(S-T)₂`: the product map `fun x i ↦ φ i x` of any `u`-small family of
  `(S-T)`-mappings into a `T`-product structure is an `(S-T)`-mapping. -/
  pi_mem : ∀ {ι : Type u} {X : TSet S} {E : ι → TSet T}
    (τ : T.Struct (∀ i, (E i).carrier)), IsProductStruct T E τ →
    ∀ (φ : ∀ i, X.carrier → (E i).carrier), (∀ i, φ i ∈ Hom X (E i)) →
      (fun x i ↦ φ i x) ∈ Hom X ⟨∀ i, (E i).carrier, τ⟩

namespace STMapping

variable {S T : StructureKind.{u}}

/-- Axiom `(S-T)₃`: corestriction of an `(S-T)`-mapping along any `T`-subobject inclusion
`(Z, τ') ⟶ Y` (an induced structure) is an `(S-T)`-mapping. -/
def HasSubobjectCorestriction (M : STMapping S T) : Prop :=
  ∀ {X : TSet S} {Y : TSet T} {Z : Set Y.carrier} {τ' : T.Struct Z},
    IsInduced Y Z τ' → ∀ {φ : X.carrier → Y.carrier}, φ ∈ M.Hom X Y →
      ∀ (hmem : ∀ x, φ x ∈ Z), (fun x ↦ (⟨φ x, hmem x⟩ : Z)) ∈ M.Hom X ⟨Z, τ'⟩

/-- Unfolding characterization of `HasSubobjectCorestriction`. -/
@[grind =] lemma hasSubobjectCorestriction_iff (M : STMapping S T) :
    M.HasSubobjectCorestriction ↔
      ∀ {X : TSet S} {Y : TSet T} {Z : Set Y.carrier} {τ' : T.Struct Z},
        IsInduced Y Z τ' → ∀ {φ : X.carrier → Y.carrier}, φ ∈ M.Hom X Y →
          ∀ (hmem : ∀ x, φ x ∈ Z), (fun x ↦ (⟨φ x, hmem x⟩ : Z)) ∈ M.Hom X ⟨Z, τ'⟩ :=
  Iff.rfl

/-- Axiom `(S-T)₃'`: corestriction of an `(S-T)`-mapping factoring through a family of
`T`-subobject embeddings `(Z i, τᵢ)` to the intersection `⋂ i, Z i` is an `(S-T)`-mapping. -/
def HasIntersectionCorestriction (M : STMapping S T) : Prop :=
  ∀ {ι : Type u} {X : TSet S} {Y : TSet T} {Z : ι → Set Y.carrier}
    {τᵢ : ∀ i, T.Struct (Z i)}, (∀ i, IsInduced Y (Z i) (τᵢ i)) →
    ∀ {τ_inter : T.Struct (⋂ i, Z i)}, IsInduced Y (⋂ i, Z i) τ_inter →
    ∀ {φ : X.carrier → Y.carrier}, φ ∈ M.Hom X Y →
    ∀ (φᵢ : ∀ i, X.carrier → Z i) (hfac : ∀ i x, (φᵢ i x).1 = φ x),
    (fun x ↦ (⟨φ x, Set.mem_iInter.2 fun i ↦ by
      rw [← hfac i x]
      exact (φᵢ i x).2⟩ : ⋂ i, Z i)) ∈ M.Hom X ⟨⋂ i, Z i, τ_inter⟩

private lemma isInduced_congr {Y : TSet T} {Z₁ Z₂ : Set Y.carrier} (h : Z₁ = Z₂)
    {τ₁ : T.Struct Z₁} (h₁ : IsInduced Y Z₁ τ₁) : IsInduced Y Z₂ (h ▸ τ₁) := by
  subst h; exact h₁

private lemma mem_hom_of_eq (M : STMapping S T) {X : TSet S} {Y : TSet T}
    {Z₁ Z₂ : Set Y.carrier} (h : Z₁ = Z₂) {τ₁ : T.Struct Z₁} {τ₂ : T.Struct Z₂}
    (hτ : HEq τ₁ τ₂) {φ : X.carrier → Y.carrier} (hmem₁ : ∀ x, φ x ∈ Z₁)
    (hmem₂ : ∀ x, φ x ∈ Z₂) (hres : (fun x ↦ (⟨φ x, hmem₁ x⟩ : Z₁)) ∈ M.Hom X ⟨Z₁, τ₁⟩) :
    (fun x ↦ (⟨φ x, hmem₂ x⟩ : Z₂)) ∈ M.Hom X ⟨Z₂, τ₂⟩ := by
  subst h
  cases hτ
  exact hres

private lemma mem_hom_of_iInter_const (M : STMapping S T) (h3p : M.HasIntersectionCorestriction)
    {X : TSet S} {Y : TSet T} {Z : Set Y.carrier} {τ' : T.Struct Z}
    (h_ind : IsInduced Y Z τ') {φ : X.carrier → Y.carrier} (hφ : φ ∈ M.Hom X Y)
    (hmem : ∀ x, φ x ∈ Z) :
    (fun x ↦ (⟨φ x, hmem x⟩ : Z)) ∈ M.Hom X ⟨Z, τ'⟩ := by
  let Z' : PUnit.{u + 1} → Set Y.carrier := fun _ ↦ Z
  have heq : (⋂ i : PUnit.{u + 1}, Z' i) = Z := Set.iInter_const Z
  exact mem_hom_of_eq M heq (eqRec_heq (φ := fun s : Set Y.carrier ↦ T.Struct s) heq.symm τ')
    (fun x ↦ Set.mem_iInter.2 fun _ ↦ hmem x) hmem
    (h3p (Z := Z') (τᵢ := fun _ ↦ τ') (fun _ ↦ h_ind) (τ_inter := heq.symm ▸ τ')
      (isInduced_congr heq.symm h_ind) hφ (fun _ x ↦ ⟨φ x, hmem x⟩) (fun _ _ ↦ rfl))

/-- Axiom `(S-T)₃` and Axiom `(S-T)₃'` are equivalent for any `STMapping S T`. -/
theorem hasSubobjectCorestriction_iff_hasIntersectionCorestriction (M : STMapping S T) :
    M.HasSubobjectCorestriction ↔ M.HasIntersectionCorestriction := by
  constructor
  · intro h3 ι X Y Z τᵢ _ τ_inter h_inter φ hφ φᵢ hfac
    have hmem : ∀ x, φ x ∈ ⋂ i, Z i := fun x ↦
      Set.mem_iInter.2 fun i ↦ (hfac i x) ▸ (φᵢ i x).2
    exact h3 h_inter hφ hmem
  · intro h3p X Y Z τ' h_ind φ hφ hmem
    exact mem_hom_of_iInter_const M h3p h_ind hφ hmem

/-- Assuming `(S-T)₃` (equivalently `(S-T)₃'`) and `IsSamuelStructure T`, every `(S-T)`-mapping
`φ ∈ M.Hom X Y` corestricts to an `(S-T)`-mapping into the `T`-closure `closure Y (Set.range φ)`
of its image. -/
theorem closure_corestriction_mem (M : STMapping S T) [IsSamuelStructure T]
    (h3 : M.HasSubobjectCorestriction) {X : TSet S} {Y : TSet T} {φ : X.carrier → Y.carrier}
    (hφ : φ ∈ M.Hom X Y) :
    (fun x ↦ (⟨φ x, subset_closure Y (Set.range φ) ⟨x, rfl⟩⟩ : closure Y (Set.range φ))) ∈
      M.Hom X (tClosedObj (isTClosed_closure Y (Set.range φ))) :=
  h3 (isTClosed_closure Y (Set.range φ)).choose_spec hφ
    (fun x ↦ subset_closure Y (Set.range φ) ⟨x, rfl⟩)

end STMapping

section MissingAxiomWitness

private def trivialSetStructureKind : StructureKind.{0} where
  Struct _ := PUnit
  Hom _ _ := Set.univ
  Iso _ _ := { f | Function.Bijective f }
  iso_bijective hf := hf
  id_mem_iso _ := Function.bijective_id
  iso_subset_hom _ := Set.mem_univ _
  comp_mem_hom _ _ := Set.mem_univ _
  mem_iso_iff e := ⟨fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩, fun _ ↦ e.bijective⟩

private def addCommGrpStructureKind : StructureKind.{0} where
  Struct Y := AddCommGroup Y
  Hom τ₁ τ₂ := { f | ∀ x y, f (τ₁.add x y) = τ₂.add (f x) (f y) }
  Iso τ₁ τ₂ := { f | Function.Bijective f ∧ ∀ x y, f (τ₁.add x y) = τ₂.add (f x) (f y) }
  iso_bijective hf := hf.1
  id_mem_iso _ := ⟨Function.bijective_id, fun _ _ ↦ rfl⟩
  iso_subset_hom hf := hf.2
  comp_mem_hom {Y₁ Y₂ Y₃ τ₁ τ₂ τ₃ f g} hf hg x y := by
    change g (f (τ₁.add x y)) = τ₃.add (g (f x)) (g (f y))
    rw [hf x y, hg (f x) (f y)]
  mem_iso_iff {Y₁ Y₂ τ₁ τ₂} e := by
    constructor
    · intro h
      refine ⟨h.2, fun y₁ y₂ ↦ e.injective ?_⟩
      rw [e.apply_symm_apply, h.2, e.apply_symm_apply, e.apply_symm_apply]
    · rintro ⟨hf, _⟩
      exact ⟨e.bijective, hf⟩

private lemma addCommGrp_hom_add {Y₁ Y₂ : TSet addCommGrpStructureKind} (f : Y₁ ⟶ Y₂)
    (x y : Y₁.carrier) : f (Y₁.struct.add x y) = Y₂.struct.add (f x) (f y) :=
  f.mem_hom x y

private def evenDivisibleSTMapping :
    STMapping trivialSetStructureKind addCommGrpStructureKind where
  Hom X Y :=
    { φ : X.carrier → Y.carrier | ∀ x : X.carrier, ∃ y : Y.carrier, Y.struct.add y y = φ x }
  comp_mem {X Y' Y φ} f hφ x := by
    obtain ⟨y, hy⟩ := hφ x
    refine ⟨f y, ?_⟩
    rw [← addCommGrp_hom_add f y y, hy]
    rfl
  pi_mem {ι X E} τ hP φ hφ x := by
    choose y hy using fun i ↦ hφ i x
    refine ⟨fun i ↦ y i, ?_⟩
    funext i
    have hadd := hP.1 i y y
    change (τ.add y y) i = φ i x
    exact hadd.trans (hy i)

private instance instIsSamuelStructureTrivialSet :
    IsSamuelStructure trivialSetStructureKind where
  eq_isTClosed _ := ⟨PUnit.unit, Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _⟩
  iInter_isTClosed _ _ _ := ⟨PUnit.unit, Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _⟩
  exists_product _ := ⟨PUnit.unit, fun _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩

private lemma isTClosed_addCommGrpStructureKind_iff {G : Type} [inst : AddCommGroup G]
    (Z : Set G) :
    IsTClosed (⟨G, inst⟩ : TSet addCommGrpStructureKind) Z ↔
      ∃ H : AddSubgroup G, (H : Set G) = Z := by
  constructor
  · rintro ⟨τ', hInd⟩
    let : AddCommGroup Z := τ'
    let incl : Z →+ G := AddMonoidHom.mk' Subtype.val hInd.1
    let H : AddSubgroup G :=
      { carrier := Z
        zero_mem' := by
          have h0 : incl 0 = 0 := map_zero incl
          exact h0 ▸ (0 : Z).2
        add_mem' := fun {a b} ha hb ↦ by
          have hab : incl (⟨a, ha⟩ + ⟨b, hb⟩) = a + b := map_add incl ⟨a, ha⟩ ⟨b, hb⟩
          exact hab ▸ (⟨a, ha⟩ + ⟨b, hb⟩ : Z).2
        neg_mem' := fun {a} ha ↦ by
          have hneg : incl (-⟨a, ha⟩) = -a := map_neg incl ⟨a, ha⟩
          exact hneg ▸ (-⟨a, ha⟩ : Z).2 }
    exact ⟨H, rfl⟩
  · rintro ⟨H, rfl⟩
    refine ⟨H.toAddCommGroup, (isInduced_iff (⟨G, inst⟩ : TSet addCommGrpStructureKind) H
      H.toAddCommGroup).2 ⟨fun _ _ ↦ rfl, fun F f hf x y ↦ Subtype.ext (addCommGrp_hom_add f x y)⟩⟩

private instance instIsSamuelStructureAddCommGrp :
    IsSamuelStructure addCommGrpStructureKind where
  eq_isTClosed {ι} E Y f := by
    let : AddCommGroup E.carrier := E.struct
    let : AddCommGroup Y.carrier := Y.struct
    let hom : ι → (E.carrier →+ Y.carrier) := fun i ↦ AddMonoidHom.mk' (f i) (f i).mem_hom
    let H : AddSubgroup E.carrier :=
      { carrier := { x : E.carrier | ∀ i j : ι, f i x = f j x }
        zero_mem' := fun i j ↦ by
          change hom i 0 = hom j 0
          rw [map_zero, map_zero]
        add_mem' := fun {a b} ha hb i j ↦ by
          change hom i (a + b) = hom j (a + b)
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) (ha i j) (hb i j)
        neg_mem' := fun {a} ha i j ↦ by
          change hom i (-a) = hom j (-a)
          rw [map_neg, map_neg]
          exact congrArg Neg.neg (ha i j) }
    exact (isTClosed_addCommGrpStructureKind_iff (G := E.carrier) _).2 ⟨H, rfl⟩
  iInter_isTClosed {ι} Y Z hZ := by
    let : AddCommGroup Y.carrier := Y.struct
    choose H hH using fun i ↦
      (isTClosed_addCommGrpStructureKind_iff (G := Y.carrier) (Z i)).1 (hZ i)
    let HInt : AddSubgroup Y.carrier :=
      { carrier := ⋂ i, Z i
        zero_mem' := Set.mem_iInter.2 fun i ↦ hH i ▸ (H i).zero_mem
        add_mem' := fun {a b} ha hb ↦ Set.mem_iInter.2 fun i ↦ by
          have ha' : a ∈ H i := by rw [← SetLike.mem_coe, hH i]; exact Set.mem_iInter.1 ha i
          have hb' : b ∈ H i := by rw [← SetLike.mem_coe, hH i]; exact Set.mem_iInter.1 hb i
          rw [← hH i]
          exact (H i).add_mem ha' hb'
        neg_mem' := fun {a} ha ↦ Set.mem_iInter.2 fun i ↦ by
          have ha' : a ∈ H i := by rw [← SetLike.mem_coe, hH i]; exact Set.mem_iInter.1 ha i
          rw [← hH i]
          exact (H i).neg_mem ha' }
    exact (isTClosed_addCommGrpStructureKind_iff (G := Y.carrier) _).2 ⟨HInt, rfl⟩
  exists_product {ι} E := by
    let : ∀ i, AddCommGroup (E i).carrier := fun i ↦ (E i).struct
    refine ⟨Pi.addCommGroup, (isProductStruct_iff addCommGrpStructureKind E Pi.addCommGroup).2
      ⟨fun _ _ _ ↦ rfl, fun _ f _ _ ↦ funext fun i ↦ (f i).mem_hom _ _⟩⟩

/-- Independence of `(S-T)₃`: axioms `(S-T)₁` and `(S-T)₂` alone do not imply `(S-T)₃`, even when
both `S` and `T` satisfy `IsSamuelStructure`. Taking `S`-sets to be sets, `T`-sets to be abelian
groups, and `(S-T)`-mappings to be functions taking `2`-divisible values satisfies `(S-T)₁` and
`(S-T)₂`, yet `() ↦ (1 : ℚ)` cannot corestrict to `ℤ ↪ ℚ`. -/
theorem exists_stMapping_not_hasSubobjectCorestriction :
    ∃ (S T : StructureKind.{0}) (_ : IsSamuelStructure S) (_ : IsSamuelStructure T)
      (M : STMapping S T), ¬ M.HasSubobjectCorestriction := by
  refine ⟨trivialSetStructureKind, addCommGrpStructureKind, inferInstance, inferInstance,
    evenDivisibleSTMapping, fun h3 ↦ ?_⟩
  let QStruct : addCommGrpStructureKind.Struct ℚ := (inferInstance : AddCommGroup ℚ)
  let QObj : TSet addCommGrpStructureKind := ⟨ℚ, QStruct⟩
  let ZGrp : AddSubgroup ℚ :=
    { carrier := Set.range (Int.cast : ℤ → ℚ)
      zero_mem' := ⟨0, Int.cast_zero⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, Int.cast_add a b⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, Int.cast_neg a⟩ }
  let ZSub : Set ℚ := ZGrp
  let ZStruct : addCommGrpStructureKind.Struct ZSub := ZGrp.toAddCommGroup
  have hInd : IsInduced QObj ZSub ZStruct := by
    refine ⟨fun x y ↦ rfl, fun F f hf x y ↦ ?_⟩
    apply Subtype.ext
    exact addCommGrp_hom_add f x y
  let XObj : TSet trivialSetStructureKind := ⟨Unit, PUnit.unit⟩
  let φ : XObj.carrier → QObj.carrier := fun _ ↦ (1 : ℚ)
  have hφ : φ ∈ evenDivisibleSTMapping.Hom XObj QObj := fun _ ↦ ⟨(1 / 2 : ℚ), by
    change (1 / 2 : ℚ) + 1 / 2 = 1
    rw [← add_div, one_add_one_eq_two, div_self two_ne_zero]⟩
  have hmem : ∀ x, φ x ∈ ZSub := fun _ ↦ ⟨(1 : ℤ), by simp [φ]⟩
  obtain ⟨⟨y, k, hk⟩, hy⟩ := h3 hInd hφ hmem ()
  have hyQ : y + y = (1 : ℚ) := congrArg Subtype.val hy
  have hkQ : ((k + k : ℤ) : ℚ) = (1 : ℚ) := by
    rw [Int.cast_add, hk, hyQ]
  have hkZ : k + k = (1 : ℤ) := by
    have hnum := congrArg Rat.num hkQ
    rwa [Rat.num_intCast, Rat.num_one] at hnum
  omega

end MissingAxiomWitness

end STMappings

end Papers.arxiv_2310_19528
