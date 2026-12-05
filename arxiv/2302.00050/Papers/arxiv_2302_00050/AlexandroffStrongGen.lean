module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, Miroslav Husek, Jiri Rosicky,
   Walter Tholen, "Smallness in Topology", arXiv:2302.00050 (arXiv:2302.00050v1),
   https://arxiv.org/abs/2302.00050v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Generator.StrongGenerator
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Category.Preord
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Specialization
public import Papers.arxiv_2302_00050.Defs
public import Papers.arxiv_2302_00050.ReflectiveSubcat

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Alexandroff-Discrete Spaces and Non-Existence of Small Strong Generators

This module formalizes the coreflective full subcategory `Alex` (`AlexCat`) of Alexandroff-discrete
spaces in `TopCat.{u}`, its `T₀` full subcategory `Alex₀` (`Alex0Cat`), their equivalences with the
categories `Preord.{u}` and `PartOrd.{u}` via down-closed set topologies and dual specialization
orders, the characterization of finitely presentable, finitely generated, and continuous-chain
finitely small objects in `AlexCat.{u}` and `Alex0Cat.{u}` as precisely the finite spaces, and the
non-existence of small strong generators in `TopCat.{u}`, `Top0Cat.{u}`, `Top1Cat.{u}`, and
`HausCat.{u}` via Hušek's regular Hausdorff space `Y*`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_00050.isAlex`, `Papers.arxiv_2302_00050.AlexCat`,
  `Papers.arxiv_2302_00050.isAlex0`, `Papers.arxiv_2302_00050.Alex0Cat`: full subcategories of
  Alexandroff-discrete and Alexandroff-discrete `T₀` spaces in `TopCat.{u}`.
- `Papers.arxiv_2302_00050.instCoreflectiveIsAlex`,
  `Papers.arxiv_2302_00050.preordToTop`, `Papers.arxiv_2302_00050.preordToTopAdjunction`,
  `Papers.arxiv_2302_00050.alexEquivPreord`, `Papers.arxiv_2302_00050.alex0EquivPartOrd`:
  coreflectivity of `AlexCat.{u}` in `TopCat.{u}` and categorical equivalences with `Preord.{u}`
  and `PartOrd.{u}`.
- `Papers.arxiv_2302_00050.alexCat_isFinitelyGeneratedObj_iff`,
  `Papers.arxiv_2302_00050.alexCat_isFinitelyPresentableObj_iff`,
  `Papers.arxiv_2302_00050.alexCat_isFinitelyPresentable_iff`,
  `Papers.arxiv_2302_00050.alexCat_isFinitelySmallWRT_monomorphisms_iff`,
  `Papers.arxiv_2302_00050.alex0Cat_isFinitelyGeneratedObj_iff`,
  `Papers.arxiv_2302_00050.alex0Cat_isFinitelyPresentableObj_iff`,
  `Papers.arxiv_2302_00050.alex0Cat_isFinitelyPresentable_iff`,
  `Papers.arxiv_2302_00050.alex0Cat_isFinitelySmallWRT_monomorphisms_iff`: finite carrier
  characterization of smallness in `AlexCat.{u}` and `Alex0Cat.{u}`.
- `Papers.arxiv_2302_00050.topCat_no_small_strongGenerator`,
  `Papers.arxiv_2302_00050.top0Cat_no_small_strongGenerator`,
  `Papers.arxiv_2302_00050.top1Cat_no_small_strongGenerator`,
  `Papers.arxiv_2302_00050.hausCat_no_small_strongGenerator`: non-existence of small strong
  generators in `TopCat.{u}`, `Top0Cat.{u}`, `Top1Cat.{u}`, and `HausCat.{u}`.

## Source correspondence

- `arXiv:2302.00050v1`, Section 8.1, Proposition 8.1 (`main.tex:1071-1082`): `isAlex`, `AlexCat`,
  `isAlex0`, `Alex0Cat`, `instCoreflectiveIsAlex`, `preordToTop`, `preordToTopAdjunction`,
  `preordToTop_essImage_iff`, `partOrdToTop_essImage_iff`, `alexEquivPreord`, `alex0EquivPartOrd`,
  `alexCat_isFinitelyGeneratedObj_iff`, `alexCat_isFinitelyPresentableObj_iff`,
  `alexCat_isFinitelyPresentable_iff`, `alexCat_isFinitelySmallWRT_monomorphisms_iff`,
  `alex0Cat_isFinitelyGeneratedObj_iff`, `alex0Cat_isFinitelyPresentableObj_iff`,
  `alex0Cat_isFinitelyPresentable_iff`, `alex0Cat_isFinitelySmallWRT_monomorphisms_iff`,
  `preord_isFinitelyPresentable_iff`, `preord_isFinitelyGeneratedObj_iff`,
  `partOrd_isFinitelyPresentable_iff`, `partOrd_isFinitelyGeneratedObj_iff`.
- `arXiv:2302.00050v1`, Section 8.2, Proposition 8.2 (,
  `main.tex:1084-1115`): `not_exists_small_strongGenerator_of_isHaus_le`,
  `topCat_no_small_strongGenerator`, `top0Cat_no_small_strongGenerator`,
  `top1Cat_no_small_strongGenerator`, `hausCat_no_small_strongGenerator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Topology TopologicalSpace Cardinal

universe u

section AlexandrovSubcategories

/-- The object property on `TopCat.{u}` cutting out Alexandroff-discrete spaces. -/
def isAlex : ObjectProperty TopCat.{u} := fun X ↦ AlexandrovDiscrete X

theorem isAlex_def : isAlex.{u} = fun X : TopCat.{u} ↦ AlexandrovDiscrete X := by rfl

@[simp, grind =]
theorem isAlex_iff {X : TopCat.{u}} : isAlex X ↔ AlexandrovDiscrete X := Iff.rfl

/-- The object property on `TopCat.{u}` cutting out Alexandroff-discrete `T₀` spaces. -/
def isAlex0 : ObjectProperty TopCat.{u} := fun X ↦ AlexandrovDiscrete X ∧ T0Space X

theorem isAlex0_def : isAlex0.{u} = fun X : TopCat.{u} ↦ AlexandrovDiscrete X ∧ T0Space X := by rfl

@[simp, grind =]
theorem isAlex0_iff {X : TopCat.{u}} : isAlex0 X ↔ AlexandrovDiscrete X ∧ T0Space X := Iff.rfl

/-- The full subcategory `Alex` of Alexandroff-discrete topological spaces. -/
abbrev AlexCat := isAlex.{u}.FullSubcategory

/-- The full subcategory `Alex₀` of Alexandroff-discrete `T₀` topological spaces. -/
abbrev Alex0Cat := isAlex0.{u}.FullSubcategory

/-- Every object of `AlexCat` carries an `AlexandrovDiscrete` instance. -/
instance instAlexandrovDiscreteObj (X : AlexCat.{u}) : AlexandrovDiscrete X.obj :=
  isAlex_iff.mp X.property

/-- Every object of `Alex0Cat` carries an `AlexandrovDiscrete` instance. -/
instance instAlexandrovDiscreteAlex0Obj (X : Alex0Cat.{u}) : AlexandrovDiscrete X.obj :=
  (isAlex0_iff.mp X.property).1

/-- Every object of `Alex0Cat` carries a `T0Space` instance. -/
instance instT0SpaceAlex0Obj (X : Alex0Cat.{u}) : T0Space X.obj :=
  (isAlex0_iff.mp X.property).2

/-- `isAlex` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsAlex : isAlex.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    have : AlexandrovDiscrete _ := isAlex_iff.mp hX
    exact isAlex_iff.mpr (TopCat.homeoOfIso e).symm.isInducing.alexandrovDiscrete

/-- `isAlex0` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsAlex0 : isAlex0.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    obtain ⟨hA, hT⟩ := isAlex0_iff.mp hX
    exact isAlex0_iff.mpr
      ⟨(TopCat.homeoOfIso e).symm.isInducing.alexandrovDiscrete, (TopCat.homeoOfIso e).t0Space⟩

/-- Inclusion `isAlex0 ≤ isAlex`: every Alexandroff-discrete `T₀` space is Alexandroff-discrete. -/
theorem isAlex0_le_isAlex : isAlex0.{u} ≤ isAlex.{u} :=
  fun _ h ↦ isAlex_iff.mpr (isAlex0_iff.mp h).1

/-- Inclusion `isAlex0 ≤ isTop0`: every Alexandroff-discrete `T₀` space is `T₀`. -/
theorem isAlex0_le_isTop0 : isAlex0.{u} ≤ isTop0.{u} :=
  fun _ h ↦ isTop0_iff.mpr (isAlex0_iff.mp h).2

private theorem continuous_iff_specializes {α β : Type*} [TopologicalSpace α]
    [AlexandrovDiscrete α] [TopologicalSpace β] {f : α → β} :
    Continuous f ↔ ∀ ⦃x y : α⦄, x ⤳ y → f x ⤳ f y :=
  ⟨fun hf _ _ hxy ↦ hxy.map hf, fun h ↦
    continuous_def.mpr fun U hU ↦
      isOpen_iff_forall_specializes.mpr fun _ _ hxy hy ↦
        specializes_iff_forall_open.mp (h hxy) U hU hy⟩

/-- `AlexCat` (`Alexandroff-discrete` spaces) is a coreflective full subcategory of `TopCat.{u}`. -/
noncomputable instance instCoreflectiveIsAlex : Coreflective isAlex.{u}.ι := by
  have hcont : ∀ {α β : Type u} [TopologicalSpace α] [AlexandrovDiscrete α] [TopologicalSpace β]
      {f : α → β}, (∀ ⦃x y : α⦄, x ⤳ y → f x ⤳ f y) → Continuous f :=
    fun h ↦ continuous_def.mpr fun U hU ↦
      isOpen_iff_forall_specializes.mpr fun _ _ hxy hy ↦
        specializes_iff_forall_open.mp (h hxy) U hU hy
  let C₀ (X : TopCat.{u}) : AlexCat.{u} :=
    ⟨TopCat.of (Topology.WithUpperSet (Specialization X)),
      isAlex_iff.mpr
        (inferInstanceAs (AlexandrovDiscrete (Topology.WithUpperSet (Specialization X))))⟩
  let ε (X : TopCat.{u}) : isAlex.{u}.ι.obj (C₀ X) ⟶ X :=
    TopCat.ofHom ⟨fun w ↦ Specialization.ofEquiv (Topology.WithUpperSet.ofUpperSet w),
      hcont fun _ _ h ↦
        Specialization.ofEquiv_specializes_ofEquiv.mpr
          (Topology.WithUpperSet.ofUpperSet_le_iff.mpr
            (Topology.IsUpperSet.specializes_iff_le.mp h))⟩
  let e (A : AlexCat.{u}) (X : TopCat.{u}) : (isAlex.{u}.ι.obj A ⟶ X) ≃ (A ⟶ C₀ X) :=
    { toFun := fun g ↦ ObjectProperty.homMk <| TopCat.ofHom
        ⟨fun a ↦ Topology.WithUpperSet.toUpperSet (Specialization.toEquiv (g a)),
          hcont fun _ _ h ↦
            Topology.IsUpperSet.specializes_iff_le.mpr
              (Topology.WithUpperSet.toUpperSet_le_iff.mpr
                (Specialization.toEquiv_le_toEquiv.mpr (h.map g.hom.continuous)))⟩
      invFun := fun u ↦ u.hom ≫ ε X
      left_inv := fun _ ↦ TopCat.ext fun _ ↦ rfl
      right_inv := fun _ ↦ isAlex.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have he : ∀ (A' A : AlexCat.{u}) (X : TopCat.{u}) (f : A' ⟶ A) (g : isAlex.{u}.ι.obj A ⟶ X),
      e A' X (isAlex.{u}.ι.map f ≫ g) = f ≫ e A X g :=
    fun _ _ _ _ _ ↦ isAlex.hom_ext <| TopCat.ext fun _ ↦ rfl
  exact ⟨Adjunction.rightAdjointOfEquiv e he, Adjunction.adjunctionOfEquivRight e he⟩

/-- The functor equipping a preordered set with the Alexandroff topology of down-closed sets as
opens. -/
def preordToTop : Preord.{u} ⥤ TopCat.{u} where
  obj P := TopCat.of (Topology.WithLowerSet P)
  map f := TopCat.ofHom (Topology.WithLowerSet.map f.hom)
  map_id _ := TopCat.ext fun _ ↦ rfl
  map_comp _ _ := TopCat.ext fun _ ↦ rfl

/-- Action of `preordToTop` on objects. -/
@[simp]
theorem preordToTop_obj (P : Preord.{u}) :
    preordToTop.{u}.obj P = TopCat.of (Topology.WithLowerSet P) := by rfl

/-- `preordToTop` is left adjoint to the dual specialization-preorder functor
`topToPreord ⋙ Preord.dual`. -/
def preordToTopAdjunction : preordToTop.{u} ⊣ topToPreord.{u} ⋙ Preord.dual.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun g ↦ Preord.ofHom
            ⟨fun p ↦ OrderDual.toDual
                (Specialization.toEquiv (g (Topology.WithLowerSet.toLowerSet p))),
              fun _ _ hp ↦ Specialization.toEquiv_le_toEquiv.mpr <|
                (Topology.IsLowerSet.specializes_iff_le.mpr
                  (Topology.WithLowerSet.toLowerSet_le_iff.mpr hp)).map g.hom.continuous⟩
          invFun := fun h ↦ TopCat.ofHom
            ⟨fun q ↦ Specialization.ofEquiv
                (OrderDual.ofDual (h (Topology.WithLowerSet.ofLowerSet q))),
              continuous_iff_specializes.mpr fun _ _ hq ↦
                Specialization.ofEquiv_specializes_ofEquiv.mpr <|
                  h.hom.monotone (Topology.WithLowerSet.ofLowerSet_le_iff.mpr
                    (Topology.IsLowerSet.specializes_iff_le.mp hq))⟩
          left_inv := fun _ ↦ TopCat.ext fun _ ↦ rfl
          right_inv := fun _ ↦ Preord.ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ TopCat.ext fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ Preord.ext fun _ ↦ rfl }

/-- `preordToTop` is a full functor. -/
instance instFullPreordToTop : preordToTop.{u}.Full where
  map_surjective {P Q} g := by
    let g' : C(Topology.WithLowerSet P, Topology.WithLowerSet Q) := g.hom
    refine ⟨Preord.ofHom
      ⟨fun p ↦ Topology.WithLowerSet.ofLowerSet (g' (Topology.WithLowerSet.toLowerSet p)),
        fun _ _ hp ↦ Topology.WithLowerSet.ofLowerSet_le_iff.mpr <|
          Topology.IsLowerSet.specializes_iff_le.mp <|
            (Topology.IsLowerSet.specializes_iff_le.mpr
              (Topology.WithLowerSet.toLowerSet_le_iff.mpr hp)).map g'.continuous⟩,
      TopCat.ext fun _ ↦ rfl⟩

/-- `preordToTop` is a faithful functor. -/
instance instFaithfulPreordToTop : preordToTop.{u}.Faithful where
  map_injective h := Preord.ext fun p ↦ congr(($h) p)

/-- `preordToTop : Preord.{u} ⥤ TopCat.{u}` is a full coreflective embedding. -/
instance instCoreflectivePreordToTop : Coreflective preordToTop.{u} where
  R := topToPreord.{u} ⋙ Preord.dual.{u}
  adj := preordToTopAdjunction.{u}

private theorem t0Space_withLowerSet {P : Type*} [PartialOrder P] :
    T0Space (Topology.WithLowerSet P) :=
  (t0Space_iff_inseparable _).mpr fun x y h ↦
    Topology.WithLowerSet.ofLowerSet_inj.mp <|
      le_antisymm
        ((Topology.WithLowerSet.ofLowerSet_le_iff (a := x) (b := y)).mpr
          (Topology.IsLowerSet.specializes_iff_le.mp h.specializes))
        ((Topology.WithLowerSet.ofLowerSet_le_iff (a := y) (b := x)).mpr
          (Topology.IsLowerSet.specializes_iff_le.mp h.specializes'))

/-- The essential image of `preordToTop` in `TopCat.{u}` is precisely `isAlex`. -/
theorem preordToTop_essImage_iff (X : TopCat.{u}) :
    preordToTop.{u}.essImage X ↔ isAlex X := by
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e
      (isAlex_iff.mpr (inferInstanceAs (AlexandrovDiscrete (Topology.WithLowerSet P))))
  · intro hX
    have : AlexandrovDiscrete X := isAlex_iff.mp hX
    refine ⟨(topToPreord.{u} ⋙ Preord.dual.{u}).obj X, ⟨TopCat.isoOfHomeo ?_⟩⟩
    exact (Topology.WithUpperSet.toDualHomeomorph (α := Specialization X)).symm.trans
      (homeoWithUpperSetTopologyorderIso X).symm

/-- Restriction of `preordToTop` to partially ordered sets `PartOrd.{u}`. -/
abbrev partOrdToTop : PartOrd.{u} ⥤ TopCat.{u} :=
  forget₂ PartOrd.{u} Preord.{u} ⋙ preordToTop.{u}

/-- The essential image of `partOrdToTop` in `TopCat.{u}` is precisely `isAlex0`. -/
theorem partOrdToTop_essImage_iff (X : TopCat.{u}) :
    partOrdToTop.{u}.essImage X ↔ isAlex0 X := by
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e
      (isAlex0_iff.mpr
        ⟨inferInstanceAs (AlexandrovDiscrete (Topology.WithLowerSet P)),
          t0Space_withLowerSet (P := P)⟩)
  · intro hX
    obtain ⟨hA, hT⟩ := isAlex0_iff.mp hX
    refine ⟨PartOrd.of (Specialization X)ᵒᵈ, ⟨TopCat.isoOfHomeo ?_⟩⟩
    exact (Topology.WithUpperSet.toDualHomeomorph (α := Specialization X)).symm.trans
      (homeoWithUpperSetTopologyorderIso X).symm

private def preordDualSpecOrderIso (P : Type u) [Preorder P] :
    (Specialization (Topology.WithLowerSet P))ᵒᵈ ≃o P where
  toEquiv := OrderDual.ofDual.trans
    (Specialization.ofEquiv.trans Topology.WithLowerSet.ofLowerSet)
  map_rel_iff' := by
    intro a b
    dsimp
    rw [Topology.WithLowerSet.ofLowerSet_le_iff, ← Topology.IsLowerSet.specializes_iff_le]
    exact Specialization.ofEquiv_specializes_ofEquiv

/-- Categorical equivalence between `AlexCat.{u}` and `Preord.{u}` via dual specialization and the
topology of down-closed sets. -/
def alexEquivPreord : AlexCat.{u} ≌ Preord.{u} where
  functor := isAlex.{u}.ι ⋙ topToPreord.{u} ⋙ Preord.dual.{u}
  inverse :=
    { obj := fun P ↦
        ⟨preordToTop.{u}.obj P,
          isAlex_iff.mpr (inferInstanceAs (AlexandrovDiscrete (Topology.WithLowerSet P)))⟩
      map := fun f ↦ ObjectProperty.homMk (preordToTop.{u}.map f)
      map_id := fun _ ↦ isAlex.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ isAlex.hom_ext <| TopCat.ext fun _ ↦ rfl }
  unitIso := NatIso.ofComponents
    (fun A ↦ isAlex.isoMk <| TopCat.isoOfHomeo <|
      (homeoWithUpperSetTopologyorderIso A.obj).trans
        (Topology.WithUpperSet.toDualHomeomorph (α := Specialization A.obj)))
    (fun _ ↦ isAlex.hom_ext <| TopCat.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun P ↦ Preord.Iso.mk (preordDualSpecOrderIso P))
    (fun _ ↦ Preord.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := Preord.ext fun _ ↦ rfl

/-- Categorical equivalence between `Alex0Cat.{u}` and `PartOrd.{u}` via dual specialization and
the topology of down-closed sets. -/
def alex0EquivPartOrd : Alex0Cat.{u} ≌ PartOrd.{u} where
  functor :=
    { obj := fun A ↦ PartOrd.of (Specialization A.obj)ᵒᵈ
      map := fun f ↦ PartOrd.ofHom (Specialization.map f.hom.hom).dual
      map_id := fun _ ↦ PartOrd.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ PartOrd.ext fun _ ↦ rfl }
  inverse :=
    { obj := fun P ↦
        ⟨partOrdToTop.{u}.obj P,
          isAlex0_iff.mpr
            ⟨inferInstanceAs (AlexandrovDiscrete (Topology.WithLowerSet P)),
              t0Space_withLowerSet (P := P)⟩⟩
      map := fun f ↦ ObjectProperty.homMk (partOrdToTop.{u}.map f)
      map_id := fun _ ↦ isAlex0.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ isAlex0.hom_ext <| TopCat.ext fun _ ↦ rfl }
  unitIso := NatIso.ofComponents
    (fun A ↦ isAlex0.isoMk <| TopCat.isoOfHomeo <|
      (homeoWithUpperSetTopologyorderIso A.obj).trans
        (Topology.WithUpperSet.toDualHomeomorph (α := Specialization A.obj)))
    (fun _ ↦ isAlex0.hom_ext <| TopCat.ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun P ↦ PartOrd.Iso.mk (preordDualSpecOrderIso P))
    (fun _ ↦ PartOrd.ext fun _ ↦ rfl)
  functor_unitIso_comp _ := PartOrd.ext fun _ ↦ rfl

end AlexandrovSubcategories

section AlexandrovSmallness

private def isColimitFullSubcategory {P : ObjectProperty TopCat.{u}} {J : Type*} [Category* J]
    {D : J ⥤ P.FullSubcategory} (c : Cocone D) (hc : IsColimit (P.ι.mapCocone c)) :
    IsColimit c where
  desc s := ObjectProperty.homMk (hc.desc (P.ι.mapCocone s))
  fac s j := P.hom_ext (hc.fac (P.ι.mapCocone s) j)
  uniq s m hm := P.hom_ext (hc.uniq (P.ι.mapCocone s) m.hom fun j ↦ congrArg (·.hom) (hm j))

private def filteredColimitSpecRel {J : Type u} [SmallCategory J] (F : J ⥤ TopCat.{u})
    (c : Cocone F) (z₁ z₂ : c.pt) : Prop :=
  ∃ (j : J) (a b : F.obj j), c.ι.app j a = z₁ ∧ c.ι.app j b = z₂ ∧ a ⤳ b

private theorem filteredColimitSpecRel_refl {J : Type u} [SmallCategory J] {F : J ⥤ TopCat.{u}}
    {c : Cocone F} (hc : IsColimit c) (z : c.pt) :
    filteredColimitSpecRel F c z z := by
  have hcType : IsColimit ((forget TopCat).mapCocone c) :=
    isColimitOfPreserves (forget TopCat) hc
  obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit hcType z
  exact ⟨j, a, a, rfl, rfl, specializes_rfl⟩

private theorem filteredColimitSpecRel_trans {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c) {z₁ z₂ z₃ : c.pt}
    (h₁₂ : filteredColimitSpecRel F c z₁ z₂) (h₂₃ : filteredColimitSpecRel F c z₂ z₃) :
    filteredColimitSpecRel F c z₁ z₃ := by
  have hcType : IsColimit ((forget TopCat).mapCocone c) :=
    isColimitOfPreserves (forget TopCat) hc
  obtain ⟨j₁, a₁, b₁, ha₁, hb₁, hab₁⟩ := h₁₂
  obtain ⟨j₂, b₂, d₂, hb₂, hd₂, hbd₂⟩ := h₂₃
  have hbeq : ((forget TopCat).mapCocone c).ι.app j₁ b₁ =
      ((forget TopCat).mapCocone c).ι.app j₂ b₂ := hb₁.trans hb₂.symm
  obtain ⟨k, u₁, u₂, huv⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff (F := F ⋙ forget TopCat) hcType).mp hbeq
  refine ⟨k, F.map u₁ a₁, F.map u₂ d₂, ?_, ?_, ?_⟩
  · exact (congr($(c.w u₁) a₁)).trans ha₁
  · exact (congr($(c.w u₂) d₂)).trans hd₂
  · have h₁ : F.map u₁ a₁ ⤳ F.map u₁ b₁ := hab₁.map (F.map u₁).hom.continuous
    have h₂ : F.map u₂ b₂ ⤳ F.map u₂ d₂ := hbd₂.map (F.map u₂).hom.continuous
    have heq : F.map u₁ b₁ = F.map u₂ b₂ := huv
    exact h₁.trans (heq ▸ h₂)

private theorem specializes_iff_filteredColimitSpecRel {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ TopCat.{u}} (hAlex : ∀ j, AlexandrovDiscrete (F.obj j))
    {c : Cocone F} (hc : IsColimit c) {z₁ z₂ : c.pt} :
    z₁ ⤳ z₂ ↔ filteredColimitSpecRel F c z₁ z₂ := by
  constructor
  · intro hz
    let S : Set c.pt := { z | filteredColimitSpecRel F c z z₂ }
    have hOpen : IsOpen S := by
      rw [TopCat.isOpen_iff_of_isColimit c hc]
      intro j
      have : AlexandrovDiscrete (F.obj j) := hAlex j
      rw [isOpen_iff_forall_specializes]
      intro a b hab hb
      exact filteredColimitSpecRel_trans hc ⟨j, a, b, rfl, rfl, hab⟩ hb
    exact specializes_iff_forall_open.mp hz S hOpen (filteredColimitSpecRel_refl hc z₂)
  · rintro ⟨j, a, b, rfl, rfl, hab⟩
    exact hab.map (c.ι.app j).hom.continuous

private theorem alexandrovDiscrete_of_isColimit {J : Type u} [SmallCategory J]
    {F : J ⥤ TopCat.{u}} (hAlex : ∀ j, AlexandrovDiscrete (F.obj j))
    {c : Cocone F} (hc : IsColimit c) : AlexandrovDiscrete c.pt := by
  have hstr := TopCat.coinduced_of_isColimit c hc
  change @AlexandrovDiscrete (↑c.pt) (TopCat.str c.pt)
  rw [hstr]
  exact alexandrovDiscrete_iSup fun j ↦ by
    have : AlexandrovDiscrete (F.obj j) := hAlex j
    exact alexandrovDiscrete_coinduced

private theorem t0Space_of_filtered_isColimit_alex0 {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ TopCat.{u}} (hAlex : ∀ j, AlexandrovDiscrete (F.obj j))
    (hT0 : ∀ j, T0Space (F.obj j)) {c : Cocone F} (hc : IsColimit c) :
    T0Space c.pt := by
  have hcType : IsColimit ((forget TopCat).mapCocone c) :=
    isColimitOfPreserves (forget TopCat) hc
  rw [t0Space_iff_inseparable]
  intro z₁ z₂ hz
  obtain ⟨j₁, a₁, b₁, ha₁, hb₁, hab₁⟩ :=
    (specializes_iff_filteredColimitSpecRel hAlex hc).mp hz.specializes
  obtain ⟨j₂, b₂, a₂, hb₂, ha₂, hba₂⟩ :=
    (specializes_iff_filteredColimitSpecRel hAlex hc).mp hz.specializes'
  obtain ⟨m, u₁, u₂, hua⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff (F := F ⋙ forget TopCat) hcType).mp
      (ha₁.trans ha₂.symm)
  have hbm : ((forget TopCat).mapCocone c).ι.app m (F.map u₁ b₁) =
      ((forget TopCat).mapCocone c).ι.app m (F.map u₂ b₂) := by
    change c.ι.app m (F.map u₁ b₁) = c.ι.app m (F.map u₂ b₂)
    exact ((congr($(c.w u₁) b₁)).trans hb₁).trans ((congr($(c.w u₂) b₂)).trans hb₂).symm
  obtain ⟨k, w, hw⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' (F := F ⋙ forget TopCat) hcType _ _).mp hbm
  have ha_eq : F.map (u₁ ≫ w) a₁ = F.map (u₂ ≫ w) a₂ := by
    simp only [Functor.map_comp, TopCat.comp_app]
    exact congrArg (F.map w) hua
  have hw' : F.map w (F.map u₁ b₁) = F.map w (F.map u₂ b₂) := hw
  have hb_eq : F.map (u₁ ≫ w) b₁ = F.map (u₂ ≫ w) b₂ := by
    simpa only [Functor.map_comp, TopCat.comp_app] using hw'
  have hspec₁ : F.map (u₁ ≫ w) a₁ ⤳ F.map (u₁ ≫ w) b₁ :=
    hab₁.map (F.map (u₁ ≫ w)).hom.continuous
  have hspec₂ : F.map (u₁ ≫ w) b₁ ⤳ F.map (u₁ ≫ w) a₁ := by
    rw [hb_eq, ha_eq]
    exact hba₂.map (F.map (u₂ ≫ w)).hom.continuous
  have : T0Space (F.obj k) := hT0 k
  have habk : F.map (u₁ ≫ w) a₁ = F.map (u₁ ≫ w) b₁ :=
    (inseparable_iff_specializes_and.mpr ⟨hspec₁, hspec₂⟩).eq
  calc
    z₁ = c.ι.app k (F.map (u₁ ≫ w) a₁) := ((congr($(c.w (u₁ ≫ w)) a₁)).trans ha₁).symm
    _ = c.ι.app k (F.map (u₁ ≫ w) b₁) := congrArg (c.ι.app k) habk
    _ = z₂ := (congr($(c.w (u₁ ≫ w)) b₁)).trans hb₁

private theorem alexCat_isFinitelyPresentable_of_finite (X : AlexCat.{u}) [Finite X.obj] :
    CategoryTheory.IsFinitelyPresentable.{u} X := by
  have : Fact (ℵ₀ : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ?_
  have : IsFiltered J := (isCardinalFiltered_aleph0_iff J).mp inferInstance
  let F : J ⥤ TopCat.{u} := D ⋙ isAlex.{u}.ι
  let cTop : Cocone F := isAlex.{u}.ι.mapCocone c
  have hcTop : IsColimit cTop := isColimitOfPreserves isAlex.{u}.ι hc
  have hcType : IsColimit ((forget TopCat).mapCocone cTop) :=
    isColimitOfPreserves (forget TopCat) hcTop
  have hXlt : HasCardinalLT X.obj ℵ₀ := (hasCardinalLT_aleph0_iff X.obj).mpr inferInstance
  refine ⟨fun f ↦ ?_, fun i g₁ g₂ hgg ↦ ?_⟩
  · have hsurj : ∀ x : X.obj, ∃ (jx : J) (px : (D.obj jx).obj),
        (c.ι.app jx).hom px = f.hom x :=
      fun x ↦ by
        obtain ⟨jx, px, hpx⟩ := Types.jointly_surjective_of_isColimit hcType (f.hom x)
        exact ⟨jx, px, hpx⟩
    choose jx px hpx using hsurj
    obtain ⟨j₀, ⟨vx⟩⟩ := IsCardinalFiltered.exists_max (κ := ℵ₀) jx hXlt
    let q : X.obj → (D.obj j₀).obj := fun x ↦ (D.map (vx x)).hom (px x)
    have hq : ∀ x : X.obj, (c.ι.app j₀).hom (q x) = f.hom x := fun x ↦ by
      change ((D.map (vx x) ≫ c.ι.app j₀).hom) (px x) = f.hom x
      rw [c.w (vx x)]
      exact hpx x
    let Pairs := { p : X.obj × X.obj // p.1 ⤳ p.2 }
    have hPlt : HasCardinalLT Pairs ℵ₀ := (hasCardinalLT_aleph0_iff Pairs).mpr inferInstance
    have hpair : ∀ p : Pairs, ∃ (lp : J) (wp : j₀ ⟶ lp),
        (D.map wp).hom (q p.1.1) ⤳ (D.map wp).hom (q p.1.2) := by
      intro p
      have hfspec : f.hom p.1.1 ⤳ f.hom p.1.2 := p.2.map f.hom.hom.continuous
      obtain ⟨kp, ap, bp, hap, hbp, habp⟩ :=
        (specializes_iff_filteredColimitSpecRel
          (fun j ↦ instAlexandrovDiscreteObj (D.obj j)) hcTop).mp hfspec
      obtain ⟨m₁, r₁, s₁, hrs₁⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff (F := F ⋙ forget TopCat) hcType).mp
          ((hq p.1.1).trans hap.symm)
      have hrs₂ : ((forget TopCat).mapCocone cTop).ι.app m₁ ((D.map r₁).hom (q p.1.2)) =
          ((forget TopCat).mapCocone cTop).ι.app m₁ ((D.map s₁).hom bp) := by
        change (cTop.ι.app m₁) ((F.map r₁) (q p.1.2)) = (cTop.ι.app m₁) ((F.map s₁) bp)
        exact ((congr($(cTop.w r₁) (q p.1.2))).trans (hq p.1.2)).trans
          ((congr($(cTop.w s₁) bp)).trans hbp).symm
      obtain ⟨lp, t, ht⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff' (F := F ⋙ forget TopCat) hcType _ _).mp hrs₂
      refine ⟨lp, r₁ ≫ t, ?_⟩
      have heq₁ : (D.map (r₁ ≫ t)).hom (q p.1.1) = (D.map (s₁ ≫ t)).hom ap := by
        simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, TopCat.comp_app]
        exact congrArg (D.map t).hom hrs₁
      have ht' : (D.map t).hom ((D.map r₁).hom (q p.1.2)) =
          (D.map t).hom ((D.map s₁).hom bp) := ht
      have heq₂ : (D.map (r₁ ≫ t)).hom (q p.1.2) = (D.map (s₁ ≫ t)).hom bp := by
        simpa only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
          TopCat.comp_app] using ht'
      rw [heq₁, heq₂]
      exact habp.map (D.map (s₁ ≫ t)).hom.hom.continuous
    choose lp wp hwp using hpair
    obtain ⟨j, a, b, hab⟩ := IsCardinalFiltered.wideSpan (κ := ℵ₀) wp hPlt
    have hg_cont : Continuous (fun x : X.obj ↦ (D.map b).hom (q x)) := by
      rw [continuous_iff_specializes]
      intro x₁ x₂ hx
      let p : Pairs := ⟨(x₁, x₂), hx⟩
      have hb_eq : b = wp p ≫ a p := (hab p).symm
      rw [hb_eq]
      simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, TopCat.comp_app]
      exact (hwp p).map (D.map (a p)).hom.hom.continuous
    refine ⟨j, ObjectProperty.homMk (TopCat.ofHom ⟨fun x ↦ (D.map b).hom (q x), hg_cont⟩), ?_⟩
    apply isAlex.hom_ext
    ext x
    change ((D.map b ≫ c.ι.app j).hom) (q x) = f.hom x
    rw [c.w b]
    exact hq x
  · have hpt : ∀ x : X.obj, ∃ (jx : J) (ux : i ⟶ jx),
        (D.map ux).hom (g₁.hom x) = (D.map ux).hom (g₂.hom x) := fun x ↦
      (Types.FilteredColimit.isColimit_eq_iff' (F := F ⋙ forget TopCat) hcType _ _).mp
        congr(($hgg).hom x)
    choose jx ux hux using hpt
    obtain ⟨m, a, b, hab⟩ := IsCardinalFiltered.wideSpan (κ := ℵ₀) ux hXlt
    refine ⟨m, b, isAlex.hom_ext <| TopCat.ext fun x ↦ ?_⟩
    have hb_eq : b = ux x ≫ a x := (hab x).symm
    change (D.map b).hom (g₁.hom x) = (D.map b).hom (g₂.hom x)
    rw [hb_eq]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, TopCat.comp_app]
    exact congrArg (D.map (a x)).hom (hux x)

private theorem alex0Cat_isFinitelyPresentable_of_finite (X : Alex0Cat.{u}) [Finite X.obj] :
    CategoryTheory.IsFinitelyPresentable.{u} X := by
  have : Fact (ℵ₀ : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  let inc0 : Alex0Cat.{u} ⥤ AlexCat.{u} := ObjectProperty.ιOfLE isAlex0_le_isAlex
  have : Finite (inc0.obj X).obj := by
    change Finite X.obj
    infer_instance
  have hX' : CategoryTheory.IsFinitelyPresentable.{u} (inc0.obj X) :=
    alexCat_isFinitelyPresentable_of_finite (inc0.obj X)
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ?_
  have : IsFiltered J := (isCardinalFiltered_aleph0_iff J).mp inferInstance
  let F : J ⥤ TopCat.{u} := D ⋙ isAlex0.{u}.ι
  let cTop : Cocone F := colimit.cocone F
  have hcTop : IsColimit cTop := colimit.isColimit F
  have hcTopAlex : AlexandrovDiscrete cTop.pt :=
    alexandrovDiscrete_of_isColimit (fun j ↦ instAlexandrovDiscreteAlex0Obj (D.obj j)) hcTop
  have hcTopT0 : T0Space cTop.pt :=
    t0Space_of_filtered_isColimit_alex0 (fun j ↦ instAlexandrovDiscreteAlex0Obj (D.obj j))
      (fun j ↦ instT0SpaceAlex0Obj (D.obj j)) hcTop
  let c₀ : Cocone D :=
    { pt := ⟨cTop.pt, isAlex0_iff.mpr ⟨hcTopAlex, hcTopT0⟩⟩
      ι :=
        { app := fun j ↦ ObjectProperty.homMk (cTop.ι.app j)
          naturality := fun _ _ u ↦ isAlex0.hom_ext (cTop.w u) } }
  have hc₀ : IsColimit c₀ := isColimitFullSubcategory c₀ hcTop
  let cAlex₀ : Cocone (D ⋙ inc0) := inc0.mapCocone c₀
  have hcAlex₀ : IsColimit cAlex₀ := isColimitFullSubcategory cAlex₀ hcTop
  let eAlex : cAlex₀ ≅ inc0.mapCocone c :=
    Cocone.ext (inc0.mapIso (hc₀.coconePointUniqueUpToIso hc)) fun j ↦ by
      change inc0.map (c₀.ι.app j) ≫ inc0.map (hc₀.coconePointUniqueUpToIso hc).hom =
        inc0.map (c.ι.app j)
      rw [← inc0.map_comp]
      exact congrArg inc0.map (hc₀.comp_coconePointUniqueUpToIso_hom hc j)
  have hcAlex : IsColimit (inc0.mapCocone c) := IsColimit.ofIsoColimit hcAlex₀ eAlex
  refine ⟨fun f ↦ ?_, fun i g₁ g₂ hgg ↦ ?_⟩
  · obtain ⟨j, g', hg'⟩ :=
      IsCardinalPresentable.exists_hom_of_isColimit (κ := ℵ₀) hcAlex (inc0.map f)
    exact ⟨j, ObjectProperty.homMk g'.hom, isAlex0.hom_ext <| congrArg (·.hom) hg'⟩
  · have hgg' : inc0.map g₁ ≫ (inc0.mapCocone c).ι.app i =
        inc0.map g₂ ≫ (inc0.mapCocone c).ι.app i :=
      isAlex.hom_ext <| congrArg (·.hom) hgg
    obtain ⟨j, u, hu⟩ :=
      IsCardinalPresentable.exists_eq_of_isColimit' (κ := ℵ₀) hcAlex (inc0.map g₁)
        (inc0.map g₂) hgg'
    exact ⟨j, u, isAlex0.hom_ext <| congrArg (·.hom) hu⟩

private def subspaceDiagramTop {Z : Type u} [TopologicalSpace Z] {J : Type*} [Preorder J]
    (S : J → Set Z) (hS : Monotone S) : J ⥤ TopCat.{u} where
  obj j := TopCat.of (S j)
  map u := TopCat.ofHom ⟨Set.inclusion (hS (leOfHom u)), continuous_inclusion (hS (leOfHom u))⟩
  map_id _ := TopCat.ext fun _ ↦ rfl
  map_comp _ := fun _ ↦ TopCat.ext fun _ ↦ rfl

private def subspaceCoconeTop {Z : Type u} [TopologicalSpace Z] {J : Type*} [Preorder J]
    (S : J → Set Z) (hS : Monotone S) : Cocone (subspaceDiagramTop S hS) where
  pt := TopCat.of Z
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

private noncomputable def isColimitSubspaceCoconeTop {Z : Type u} [TopologicalSpace Z]
    [AlexandrovDiscrete Z] {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)]
    (S : J → Set Z) (hS : Monotone S) (hcov : ∀ z : Z, ∃ j : J, z ∈ S j) :
    IsColimit (subspaceCoconeTop S hS) := by
  have hwell : ∀ (z : Z) (j₁ j₂ : J) (hz₁ : z ∈ S j₁) (hz₂ : z ∈ S j₂)
      (s : Cocone (subspaceDiagramTop S hS)),
      s.ι.app j₁ ⟨z, hz₁⟩ = s.ι.app j₂ ⟨z, hz₂⟩ := by
    intro z j₁ j₂ hz₁ hz₂ s
    obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge j₁ j₂
    have hw₁ := congr($(s.w (homOfLE hk₁)) ⟨z, hz₁⟩)
    have hw₂ := congr($(s.w (homOfLE hk₂)) ⟨z, hz₂⟩)
    exact hw₁.symm.trans hw₂
  refine
    { desc := fun s ↦ TopCat.ofHom
        ⟨fun z ↦ s.ι.app (hcov z).choose ⟨z, (hcov z).choose_spec⟩, ?_⟩
      fac := fun s j ↦ TopCat.ext fun x ↦
        hwell x.1 (hcov x.1).choose j (hcov x.1).choose_spec x.2 s
      uniq := fun s m hm ↦ TopCat.ext fun z ↦ by
        have hmz := congr($(hm (hcov z).choose) ⟨z, (hcov z).choose_spec⟩)
        exact hmz }
  rw [continuous_iff_specializes]
  intro x y hxy
  obtain ⟨k, hkx, hky⟩ := exists_ge_ge (hcov x).choose (hcov y).choose
  have hxS : x ∈ S k := hS hkx (hcov x).choose_spec
  have hyS : y ∈ S k := hS hky (hcov y).choose_spec
  have hxyS : (⟨x, hxS⟩ : S k) ⤳ ⟨y, hyS⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp hxy
  rw [hwell x _ k _ hxS s, hwell y _ k _ hyS s]
  exact hxyS.map (s.ι.app k).hom.continuous

private theorem finite_of_isFinitelySmallWRT_embeddings {P : ObjectProperty TopCat.{u}}
    (hSub : ∀ (X : P.FullSubcategory) (S : Set X.obj), P (TopCat.of S))
    {X : P.FullSubcategory} [AlexandrovDiscrete X.obj]
    (hX : IsFinitelySmallWRT.{u} (subcatEmbeddings P) X) : Finite X.obj := by
  by_contra hInf
  have : Infinite X.obj := not_finite_iff_infinite.mp hInf
  let κ : Cardinal.{u} := #X.obj
  have hκ : ℵ₀ ≤ κ := Cardinal.aleph0_le_mk X.obj
  let J : Type u := κ.ord.ToType
  have hJcard : #J = #X.obj := (Cardinal.mk_toType κ.ord).trans (Cardinal.card_ord κ)
  obtain ⟨e⟩ := Cardinal.eq.mp hJcard
  have : Nonempty J := let ⟨x₀⟩ := (inferInstance : Nonempty X.obj); ⟨e.symm x₀⟩
  have : NoMaxOrder J := Cardinal.noMaxOrder hκ
  let S : J → Set X.obj := fun j ↦ e '' Set.Iio j
  have hS : Monotone S := fun _ _ hij ↦ Set.image_mono (Set.Iio_subset_Iio hij)
  let D : J ⥤ P.FullSubcategory :=
    { obj := fun j ↦ ⟨TopCat.of (S j), hSub X (S j)⟩
      map := fun u ↦ ObjectProperty.homMk ((subspaceDiagramTop S hS).map u)
      map_id := fun _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have hDemb : DiagramIn (subcatEmbeddings P) D := by
    rw [diagramIn_iff]
    intro i j u
    rw [subcatEmbeddings_iff]
    exact Topology.IsEmbedding.inclusion (hS (leOfHom u))
  have : D.IsWellOrderContinuous :=
    { nonempty_isColimit := fun m hm ↦ by
        let S' : Set.Iio m → Set (S m) := fun i ↦ Subtype.val ⁻¹' S i.1
        have hS' : Monotone S' := fun _ _ hij ↦ Set.preimage_mono (hS hij)
        have hcov' : ∀ z : S m, ∃ i : Set.Iio m, z ∈ S' i := by
          rintro ⟨_, ⟨k, hkm, rfl⟩⟩
          obtain ⟨i, hki, him⟩ := hm.lt_iff_nonempty_Ioo.mp hkm
          exact ⟨⟨i, him⟩, k, hki, rfl⟩
        let hc' := isColimitSubspaceCoconeTop S' hS' hcov'
        let isoD : ((Set.principalSegIio m).monotone.functor ⋙ D) ⋙ P.ι ≅
            subspaceDiagramTop S' hS' :=
          NatIso.ofComponents
            (fun i ↦ TopCat.isoOfHomeo
              { toFun := fun (x : S i.1) ↦ (⟨⟨x.1, hS i.2.le x.2⟩, x.2⟩ : S' i)
                invFun := fun (y : S' i) ↦ (⟨y.1.1, y.2⟩ : S i.1)
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr
                  (Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val)
                continuous_invFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr
                  (show Continuous ((Subtype.val : S m → X.obj) ∘ (Subtype.val : S' i → S m)) from
                    continuous_subtype_val.comp continuous_subtype_val) })
            (fun _ ↦ TopCat.ext fun _ ↦ rfl)
        let cP : Cocone (((Set.principalSegIio m).monotone.functor ⋙ D) ⋙ P.ι) :=
          P.ι.mapCocone ((Set.principalSegIio m).cocone D)
        have hc'P : IsColimit ((Cocone.precompose isoD.inv).obj cP) :=
          IsColimit.ofIsoColimit hc' (Cocone.ext (Iso.refl _) fun _ ↦ TopCat.ext fun _ ↦ rfl)
        have hcTopm : IsColimit cP := (IsColimit.precomposeInvEquiv isoD cP) hc'P
        exact ⟨isColimitFullSubcategory ((Set.principalSegIio m).cocone D) hcTopm⟩ }
  let c : Cocone D :=
    { pt := X
      ι :=
        { app := fun j ↦ ObjectProperty.homMk ((subspaceCoconeTop S hS).ι.app j)
          naturality := fun _ _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl } }
  have hcov : ∀ z : X.obj, ∃ j : J, z ∈ S j := fun z ↦ by
    obtain ⟨j, hj⟩ := exists_gt (e.symm z)
    exact ⟨j, e.symm z, hj, e.apply_symm_apply z⟩
  have hc : IsColimit c := isColimitFullSubcategory c (isColimitSubspaceCoconeTop S hS hcov)
  have hfac := isFinitelySmallWRT_iff.mp hX J D hDemb c hc
  obtain ⟨j, g, hg⟩ := hfac.exists_hom (𝟙 X)
  have hmem : e j ∈ S j := by
    have hgj : (g ≫ c.ι.app j).hom (e j) = e j := congr(($hg).hom (e j))
    exact hgj ▸ (g.hom (e j)).2
  obtain ⟨k, hkj, hkeq⟩ := hmem
  exact lt_irrefl j (e.injective hkeq ▸ hkj)

/-- In `AlexCat.{u}`, an object is categorically finitely presentable if and only if its underlying
carrier set is finite. -/
theorem alexCat_isFinitelyPresentable_iff (X : AlexCat.{u}) :
    CategoryTheory.IsFinitelyPresentable.{u} X ↔ Finite X.obj :=
  ⟨fun h ↦
    have : CategoryTheory.IsFinitelyPresentable.{u} X := h
    finite_of_isFinitelySmallWRT_embeddings (fun _ _ ↦ isAlex_iff.mpr inferInstance)
      ((isFinitelyPresentableObj_of_isFinitelyPresentable
        |>.isFinitelyGeneratedWRT (subcatEmbeddings isAlex)).isFinitelySmallWRT),
    fun h ↦ @alexCat_isFinitelyPresentable_of_finite X h⟩

/-- In `AlexCat.{u}`, an object is finitely presentable with respect to directed poset colimits if
and only if its underlying carrier set is finite. -/
theorem alexCat_isFinitelyPresentableObj_iff (X : AlexCat.{u}) :
    IsFinitelyPresentableObj.{u} X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings (fun _ _ ↦ isAlex_iff.mpr inferInstance)
      ((h.isFinitelyGeneratedWRT (subcatEmbeddings isAlex)).isFinitelySmallWRT),
    fun h ↦
      have : CategoryTheory.IsFinitelyPresentable.{u} X :=
        (alexCat_isFinitelyPresentable_iff X).mpr h
      isFinitelyPresentableObj_of_isFinitelyPresentable⟩

/-- In `AlexCat.{u}`, an object is finitely generated if and only if its underlying carrier set is
finite. -/
theorem alexCat_isFinitelyGeneratedObj_iff (X : AlexCat.{u}) :
    IsFinitelyGeneratedObj.{u} X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings (fun _ _ ↦ isAlex_iff.mpr inferInstance)
      (((isFinitelyGeneratedObj_iff.mp h).antitone
        (subcatEmbeddings_le_monomorphisms isAlex)).isFinitelySmallWRT),
    fun h ↦ ((alexCat_isFinitelyPresentableObj_iff X).mpr h).isFinitelyGeneratedObj⟩

/-- In `AlexCat.{u}`, an object is finitely small with respect to monomorphisms if and only if its
underlying carrier set is finite. -/
theorem alexCat_isFinitelySmallWRT_monomorphisms_iff (X : AlexCat.{u}) :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms _) X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings (fun _ _ ↦ isAlex_iff.mpr inferInstance)
      (h.antitone (subcatEmbeddings_le_monomorphisms isAlex)),
    fun h ↦ (isFinitelyGeneratedObj_iff.mp
      ((alexCat_isFinitelyGeneratedObj_iff X).mpr h)).isFinitelySmallWRT⟩

/-- In `AlexCat.{u}`, an object is finitely generated with respect to embeddings if and only if its
underlying carrier set is finite. -/
theorem alexCat_isFinitelyGeneratedWRT_embeddings_iff (X : AlexCat.{u}) :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isAlex) X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings (fun _ _ ↦ isAlex_iff.mpr inferInstance)
      h.isFinitelySmallWRT,
    fun h ↦ ((alexCat_isFinitelyPresentableObj_iff X).mpr h).isFinitelyGeneratedWRT _⟩

/-- In `AlexCat.{u}`, an object is finitely small with respect to embeddings if and only if its
underlying carrier set is finite. -/
theorem alexCat_isFinitelySmallWRT_embeddings_iff (X : AlexCat.{u}) :
    IsFinitelySmallWRT.{u} (subcatEmbeddings isAlex) X ↔ Finite X.obj :=
  ⟨finite_of_isFinitelySmallWRT_embeddings (fun _ _ ↦ isAlex_iff.mpr inferInstance),
    fun h ↦ ((alexCat_isFinitelyGeneratedWRT_embeddings_iff X).mpr h).isFinitelySmallWRT⟩

/-- In `Alex0Cat.{u}`, an object is categorically finitely presentable if and only if its
underlying carrier set is finite. -/
theorem alex0Cat_isFinitelyPresentable_iff (X : Alex0Cat.{u}) :
    CategoryTheory.IsFinitelyPresentable.{u} X ↔ Finite X.obj :=
  ⟨fun h ↦
    have : CategoryTheory.IsFinitelyPresentable.{u} X := h
    finite_of_isFinitelySmallWRT_embeddings
      (fun _ _ ↦ isAlex0_iff.mpr ⟨inferInstance, inferInstance⟩)
      ((isFinitelyPresentableObj_of_isFinitelyPresentable
        |>.isFinitelyGeneratedWRT (subcatEmbeddings isAlex0)).isFinitelySmallWRT),
    fun h ↦ @alex0Cat_isFinitelyPresentable_of_finite X h⟩

/-- In `Alex0Cat.{u}`, an object is finitely presentable with respect to directed poset colimits if
and only if its underlying carrier set is finite. -/
theorem alex0Cat_isFinitelyPresentableObj_iff (X : Alex0Cat.{u}) :
    IsFinitelyPresentableObj.{u} X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings
      (fun _ _ ↦ isAlex0_iff.mpr ⟨inferInstance, inferInstance⟩)
      ((h.isFinitelyGeneratedWRT (subcatEmbeddings isAlex0)).isFinitelySmallWRT),
    fun h ↦
      have : CategoryTheory.IsFinitelyPresentable.{u} X :=
        (alex0Cat_isFinitelyPresentable_iff X).mpr h
      isFinitelyPresentableObj_of_isFinitelyPresentable⟩

/-- In `Alex0Cat.{u}`, an object is finitely generated if and only if its underlying carrier set is
finite. -/
theorem alex0Cat_isFinitelyGeneratedObj_iff (X : Alex0Cat.{u}) :
    IsFinitelyGeneratedObj.{u} X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings
      (fun _ _ ↦ isAlex0_iff.mpr ⟨inferInstance, inferInstance⟩)
      (((isFinitelyGeneratedObj_iff.mp h).antitone
        (subcatEmbeddings_le_monomorphisms isAlex0)).isFinitelySmallWRT),
    fun h ↦ ((alex0Cat_isFinitelyPresentableObj_iff X).mpr h).isFinitelyGeneratedObj⟩

/-- In `Alex0Cat.{u}`, an object is finitely small with respect to monomorphisms if and only if its
underlying carrier set is finite. -/
theorem alex0Cat_isFinitelySmallWRT_monomorphisms_iff (X : Alex0Cat.{u}) :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms _) X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings
      (fun _ _ ↦ isAlex0_iff.mpr ⟨inferInstance, inferInstance⟩)
      (h.antitone (subcatEmbeddings_le_monomorphisms isAlex0)),
    fun h ↦ (isFinitelyGeneratedObj_iff.mp
      ((alex0Cat_isFinitelyGeneratedObj_iff X).mpr h)).isFinitelySmallWRT⟩

/-- In `Alex0Cat.{u}`, an object is finitely generated with respect to embeddings if and only if
its underlying carrier set is finite. -/
theorem alex0Cat_isFinitelyGeneratedWRT_embeddings_iff (X : Alex0Cat.{u}) :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isAlex0) X ↔ Finite X.obj :=
  ⟨fun h ↦ finite_of_isFinitelySmallWRT_embeddings
      (fun _ _ ↦ isAlex0_iff.mpr ⟨inferInstance, inferInstance⟩) h.isFinitelySmallWRT,
    fun h ↦ ((alex0Cat_isFinitelyPresentableObj_iff X).mpr h).isFinitelyGeneratedWRT _⟩

/-- In `Alex0Cat.{u}`, an object is finitely small with respect to embeddings if and only if its
underlying carrier set is finite. -/
theorem alex0Cat_isFinitelySmallWRT_embeddings_iff (X : Alex0Cat.{u}) :
    IsFinitelySmallWRT.{u} (subcatEmbeddings isAlex0) X ↔ Finite X.obj :=
  ⟨finite_of_isFinitelySmallWRT_embeddings
      (fun _ _ ↦ isAlex0_iff.mpr ⟨inferInstance, inferInstance⟩),
    fun h ↦ ((alex0Cat_isFinitelyGeneratedWRT_embeddings_iff X).mpr h).isFinitelySmallWRT⟩

private theorem isFinitelyGeneratedObj_of_equivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {X : C} (hX : IsFinitelyGeneratedObj.{u} X) :
    IsFinitelyGeneratedObj.{u} (E.functor.obj X) := by
  rw [isFinitelyGeneratedObj_iff, isFinitelyGeneratedWRT_iff] at hX ⊢
  intro I _ _ _ F hF c hc
  have hFE : DiagramIn (MorphismProperty.monomorphisms C) (F ⋙ E.inverse) := by
    rw [diagramIn_iff] at hF ⊢
    intro i j u
    have : Mono (F.map u) := hF u
    exact inferInstanceAs (Mono (E.inverse.map (F.map u)))
  have hcE : IsColimit (E.inverse.mapCocone c) := isColimitOfPreserves E.inverse hc
  have hfac := hX I (F ⋙ E.inverse) hFE (E.inverse.mapCocone c) hcE
  let adj := E.toAdjunction
  rw [preservesColimitFactorization_iff]
  refine ⟨fun f ↦ ?_, fun i g₁ g₂ hgg ↦ ?_⟩
  · obtain ⟨i, g, hg⟩ := hfac.exists_hom (adj.homEquiv X c.pt f)
    refine ⟨i, (adj.homEquiv X (F.obj i)).symm g, ?_⟩
    apply (adj.homEquiv X c.pt).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hg
  · have hgg' : adj.homEquiv X (F.obj i) g₁ ≫ (E.inverse.mapCocone c).ι.app i =
        adj.homEquiv X (F.obj i) g₂ ≫ (E.inverse.mapCocone c).ι.app i := by
      dsimp only [Functor.mapCocone_ι_app]
      rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right, hgg]
    obtain ⟨j, u, hu⟩ := hfac.exists_eq _ _ hgg'
    refine ⟨j, u, (adj.homEquiv X (F.obj j)).injective ?_⟩
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
    exact hu

private theorem alexEquivPreord_inverse_finite_iff (P : Preord.{u}) :
    Finite (alexEquivPreord.{u}.inverse.obj P).obj ↔ Finite P := by
  change Finite (Topology.WithLowerSet P) ↔ Finite P
  exact (Topology.WithLowerSet.toLowerSet (α := P)).finite_iff.symm

private theorem alex0EquivPartOrd_inverse_finite_iff (P : PartOrd.{u}) :
    Finite (alex0EquivPartOrd.{u}.inverse.obj P).obj ↔ Finite P := by
  change Finite (Topology.WithLowerSet P) ↔ Finite P
  exact (Topology.WithLowerSet.toLowerSet (α := P)).finite_iff.symm

/-- In `Preord.{u}`, a preordered set is categorically finitely presentable if and only if its
carrier is finite. -/
theorem preord_isFinitelyPresentable_iff (P : Preord.{u}) :
    CategoryTheory.IsFinitelyPresentable.{u} P ↔ Finite P := by
  have : Fact (ℵ₀ : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have heq := (isCardinalPresentable_iff_of_isEquivalence (κ := ℵ₀) alexEquivPreord.{u}.inverse
    (X := P)).symm
  exact heq.trans ((alexCat_isFinitelyPresentable_iff _).trans
    (alexEquivPreord_inverse_finite_iff P))

/-- In `Preord.{u}`, a preordered set is finitely generated if and only if its carrier is
finite. -/
theorem preord_isFinitelyGeneratedObj_iff (P : Preord.{u}) :
    IsFinitelyGeneratedObj.{u} P ↔ Finite P := by
  constructor
  · intro hP
    have hA : IsFinitelyGeneratedObj.{u} (alexEquivPreord.{u}.inverse.obj P) :=
      isFinitelyGeneratedObj_of_equivalence alexEquivPreord.{u}.symm hP
    exact (alexEquivPreord_inverse_finite_iff P).mp
      ((alexCat_isFinitelyGeneratedObj_iff _).mp hA)
  · intro hfin
    have : CategoryTheory.IsFinitelyPresentable.{u} P :=
      (preord_isFinitelyPresentable_iff P).mpr hfin
    exact isFinitelyPresentableObj_of_isFinitelyPresentable.isFinitelyGeneratedObj

/-- In `PartOrd.{u}`, a partially ordered set is categorically finitely presentable if and only if
its carrier is finite. -/
theorem partOrd_isFinitelyPresentable_iff (P : PartOrd.{u}) :
    CategoryTheory.IsFinitelyPresentable.{u} P ↔ Finite P := by
  have : Fact (ℵ₀ : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have heq := (isCardinalPresentable_iff_of_isEquivalence (κ := ℵ₀) alex0EquivPartOrd.{u}.inverse
    (X := P)).symm
  exact heq.trans ((alex0Cat_isFinitelyPresentable_iff _).trans
    (alex0EquivPartOrd_inverse_finite_iff P))

/-- In `PartOrd.{u}`, a partially ordered set is finitely generated if and only if its carrier is
finite. -/
theorem partOrd_isFinitelyGeneratedObj_iff (P : PartOrd.{u}) :
    IsFinitelyGeneratedObj.{u} P ↔ Finite P := by
  constructor
  · intro hP
    have hA : IsFinitelyGeneratedObj.{u} (alex0EquivPartOrd.{u}.inverse.obj P) :=
      isFinitelyGeneratedObj_of_equivalence alex0EquivPartOrd.{u}.symm hP
    exact (alex0EquivPartOrd_inverse_finite_iff P).mp
      ((alex0Cat_isFinitelyGeneratedObj_iff _).mp hA)
  · intro hfin
    have : CategoryTheory.IsFinitelyPresentable.{u} P :=
      (partOrd_isFinitelyPresentable_iff P).mpr hfin
    exact isFinitelyPresentableObj_of_isFinitelyPresentable.isFinitelyGeneratedObj

end AlexandrovSmallness

section NoStrongGenerator

private def HusekDisc (Y : Type u) : Type u := Option Y

private local instance instTopologicalSpaceHusekDisc (Y : Type u) :
    TopologicalSpace (HusekDisc Y) := ⊥

private local instance instDiscreteTopologyHusekDisc (Y : Type u) :
    DiscreteTopology (HusekDisc Y) := ⟨rfl⟩

private def HusekSpace (Y : Type u) : Type u := Option Y

private local instance instTopologicalSpaceHusekSpace (Y : Type u) [Infinite Y] :
    TopologicalSpace (HusekSpace Y) where
  IsOpen W := (none : HusekSpace Y) ∈ W →
    #({ y : Y | (some y : HusekSpace Y) ∉ W } : Set Y) < #Y
  isOpen_univ _ := by
    let E : Set Y := { y : Y | (some y : HusekSpace Y) ∉ (Set.univ : Set (HusekSpace Y)) }
    have : IsEmpty E := ⟨fun ⟨_, h⟩ ↦ h trivial⟩
    change #E < #Y
    rw [Cardinal.mk_eq_zero E]
    exact Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk Y)
  isOpen_inter U V hU hV := by
    rintro ⟨hUn, hVn⟩
    let A : Set Y := { y : Y | (some y : HusekSpace Y) ∉ U }
    let B : Set Y := { y : Y | (some y : HusekSpace Y) ∉ V }
    have hsub : ({ y : Y | (some y : HusekSpace Y) ∉ U ∩ V } : Set Y) ⊆ A ∪ B := by
      intro y hy
      change ¬ ((some y : HusekSpace Y) ∈ U ∧ (some y : HusekSpace Y) ∈ V) at hy
      exact not_and_or.mp hy
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le A B).trans_lt
        (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk Y) (hU hUn) (hV hVn)))
  isOpen_sUnion S hS := by
    rintro ⟨U, hUS, hUn⟩
    have hsub : ({ y : Y | (some y : HusekSpace Y) ∉ ⋃₀ S } : Set Y) ⊆
        { y : Y | (some y : HusekSpace Y) ∉ U } :=
      fun _ hy hyU ↦ hy ⟨U, hUS, hyU⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (hS U hUS hUn)

private theorem isOpen_husekSpace_iff {Y : Type u} [Infinite Y] {W : Set (HusekSpace Y)} :
    IsOpen W ↔
      ((none : HusekSpace Y) ∈ W → #({ y : Y | (some y : HusekSpace Y) ∉ W } : Set Y) < #Y) :=
  Iff.rfl

private theorem isOpen_singleton_some_husekSpace {Y : Type u} [Infinite Y] (y : Y) :
    IsOpen ({(some y : HusekSpace Y)} : Set (HusekSpace Y)) := by
  rw [isOpen_husekSpace_iff]
  rintro ⟨⟩

private theorem isClopen_singleton_some_husekSpace {Y : Type u} [Infinite Y] (y : Y) :
    IsClopen ({(some y : HusekSpace Y)} : Set (HusekSpace Y)) := by
  refine ⟨?_, isOpen_singleton_some_husekSpace y⟩
  rw [← isOpen_compl_iff, isOpen_husekSpace_iff]
  intro _
  have heq : ({ z : Y | (some z : HusekSpace Y) ∉
      ({(some y : HusekSpace Y)} : Set (HusekSpace Y))ᶜ } : Set Y) = {y} := by
    ext z
    change ¬ ((some z : Option Y) ≠ some y) ↔ z = y
    simp
  rw [heq, Cardinal.mk_singleton]
  exact (Nat.cast_lt.mpr (by omega : 1 < 2)).trans_le
    ((by norm_num : (2 : Cardinal.{u}) ≤ ℵ₀).trans (Cardinal.aleph0_le_mk Y))

private local instance instT2SpaceHusekSpace (Y : Type u) [Infinite Y] :
    T2Space (HusekSpace Y) where
  t2 x₁ x₂ hne := by
    rcases x₁ with (_ | y₁)
    · rcases x₂ with (_ | y₂)
      · exact (hne rfl).elim
      · exact ⟨({(some y₂ : HusekSpace Y)} : Set (HusekSpace Y))ᶜ, {(some y₂ : HusekSpace Y)},
          (isClopen_singleton_some_husekSpace y₂).1.isOpen_compl,
          isOpen_singleton_some_husekSpace y₂, hne, rfl, disjoint_compl_left⟩
    · exact ⟨{(some y₁ : HusekSpace Y)}, ({(some y₁ : HusekSpace Y)} : Set (HusekSpace Y))ᶜ,
        isOpen_singleton_some_husekSpace y₁,
        (isClopen_singleton_some_husekSpace y₁).1.isOpen_compl, rfl, hne.symm,
        disjoint_compl_right⟩

private local instance instRegularSpaceHusekSpace (Y : Type u) [Infinite Y] :
    RegularSpace (HusekSpace Y) := by
  refine RegularSpace.of_hasBasis
    (ι := fun x ↦ { V : Set (HusekSpace Y) // x ∈ V ∧ IsClopen V })
    (p := fun _ _ ↦ True) (s := fun _ V ↦ V.1)
    (fun x ↦ ⟨fun U ↦ ⟨fun hU ↦ ?_,
      fun ⟨V, _, hVU⟩ ↦ Filter.mem_of_superset (V.2.2.2.mem_nhds V.2.1) hVU⟩⟩)
    (fun _ V _ ↦ V.2.2.1)
  rw [mem_nhds_iff] at hU
  obtain ⟨W, hWU, hWopen, hxW⟩ := hU
  rcases x with (_ | y)
  · have hWclopen : IsClopen W := by
      refine ⟨?_, hWopen⟩
      rw [← isOpen_compl_iff, isOpen_husekSpace_iff]
      exact fun hn ↦ (hn hxW).elim
    exact ⟨⟨W, hxW, hWclopen⟩, trivial, hWU⟩
  · exact ⟨⟨{(some y : HusekSpace Y)}, rfl, isClopen_singleton_some_husekSpace y⟩, trivial,
      (Set.singleton_subset_iff.mpr hxW).trans hWU⟩

private def husekHom (Y : Type u) [Infinite Y] :
    TopCat.of (HusekDisc Y) ⟶ TopCat.of (HusekSpace Y) :=
  TopCat.ofHom ⟨id, continuous_bot⟩

private theorem not_isOpen_singleton_none_husekSpace (Y : Type u) [Infinite Y] :
    ¬ IsOpen ({(none : HusekSpace Y)} : Set (HusekSpace Y)) := by
  rw [isOpen_husekSpace_iff]
  intro h
  have huniv : ({ y : Y | (some y : HusekSpace Y) ∉
      ({(none : HusekSpace Y)} : Set (HusekSpace Y)) } : Set Y) = Set.univ := by
    ext y
    change (some y : Option Y) ≠ none ↔ True
    simp
  have hlt := h rfl
  rw [huniv, Cardinal.mk_univ] at hlt
  exact lt_irrefl #Y hlt

private theorem not_isIso_husekHom (Y : Type u) [Infinite Y] : ¬ IsIso (husekHom Y) := by
  intro hIso
  let r : TopCat.of (HusekSpace Y) ⟶ TopCat.of (HusekDisc Y) := inv (husekHom Y)
  have hpre : r ⁻¹' ({(none : HusekDisc Y)} : Set (HusekDisc Y)) =
      ({(none : HusekSpace Y)} : Set (HusekSpace Y)) := by
    ext x
    have hrx : (r x : Option Y) = (x : Option Y) := congr($(IsIso.inv_hom_id (husekHom Y)) x)
    change (r x : Option Y) = none ↔ (x : Option Y) = none
    rw [hrx]
    exact Iff.rfl
  have hopen : IsOpen (r ⁻¹' ({(none : HusekDisc Y)} : Set (HusekDisc Y))) :=
    (isOpen_discrete ({(none : HusekDisc Y)} : Set (HusekDisc Y))).preimage r.hom.continuous
  rw [hpre] at hopen
  exact not_isOpen_singleton_none_husekSpace Y hopen

private theorem factors_husekHom {Y : Type u} [Infinite Y] {Z : TopCat.{u}} (hZ : #Z < #Y)
    (g : Z ⟶ TopCat.of (HusekSpace Y)) :
    ∃ f : Z ⟶ TopCat.of (HusekDisc Y), f ≫ husekHom Y = g := by
  let f₀ : Z → HusekDisc Y := g
  have hf₀ : Continuous f₀ := by
    rw [continuous_def]
    intro U _
    have hU : f₀ ⁻¹' U = ⋃ p ∈ U, f₀ ⁻¹' {p} := by
      ext z
      simp
    rw [hU]
    refine isOpen_biUnion fun p _ ↦ ?_
    rcases p with (_ | y)
    · let S : Set Y := { y : Y | ∃ z : Z, g z = (some y : HusekSpace Y) }
      have hSlt : #S < #Y := by
        have hinj : Function.Injective (fun s : S ↦ s.2.choose) := fun s₁ s₂ hs ↦ by
          apply Subtype.ext
          have h₁ : g s₁.2.choose = (some s₁.1 : HusekSpace Y) := s₁.2.choose_spec
          have h₂ : g s₂.2.choose = (some s₂.1 : HusekSpace Y) := s₂.2.choose_spec
          exact Option.some.inj (h₁.symm.trans ((congrArg g hs).trans h₂))
        exact (Cardinal.mk_le_of_injective hinj).trans_lt hZ
      let W : Set (HusekSpace Y) :=
        { x | x = (none : HusekSpace Y) ∨ ∃ y ∉ S, x = (some y : HusekSpace Y) }
      have hWopen : IsOpen W := by
        rw [isOpen_husekSpace_iff]
        intro _
        have hsub : ({ y : Y | (some y : HusekSpace Y) ∉ W } : Set Y) ⊆ S := fun y hy ↦ by
          by_contra hyS
          exact hy (Or.inr ⟨y, hyS, rfl⟩)
        exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hSlt
      have hpre : f₀ ⁻¹' ({(Option.none : HusekDisc Y)} : Set (HusekDisc Y)) = g ⁻¹' W := by
        ext z
        change g z = (none : HusekSpace Y) ↔
          g z = (none : HusekSpace Y) ∨ ∃ y ∉ S, g z = (some y : HusekSpace Y)
        exact ⟨fun hz ↦ Or.inl hz, fun h ↦ h.elim id fun ⟨y, hyS, hy⟩ ↦ (hyS ⟨z, hy⟩).elim⟩
      change IsOpen (f₀ ⁻¹' ({(Option.none : HusekDisc Y)} : Set (HusekDisc Y)))
      rw [hpre]
      exact hWopen.preimage g.hom.continuous
    · exact (isOpen_singleton_some_husekSpace y).preimage g.hom.continuous
  exact ⟨TopCat.ofHom ⟨f₀, hf₀⟩, TopCat.ext fun _ ↦ rfl⟩

/-- No full subcategory `Q` of `TopCat.{u}` containing all Hausdorff spaces admits a small strong
generator. -/
theorem not_exists_small_strongGenerator_of_isHaus_le {Q : ObjectProperty TopCat.{u}}
    (hQ : isHaus.{u} ≤ Q) :
    ¬ ∃ P : ObjectProperty Q.FullSubcategory, ObjectProperty.Small.{u} P ∧ P.IsStrongGenerator := by
  rintro ⟨P, hPsmall, hSG⟩
  have : ObjectProperty.Small.{u} P := hPsmall
  obtain ⟨ι, G, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj P
  let κ : Cardinal.{u} := Order.succ (max ℵ₀ (Cardinal.sum fun k : ι ↦ #(G k).obj))
  let Y : Type u := κ.out
  have hYcard : #Y = κ := Cardinal.mk_out κ
  have : Infinite Y :=
    Cardinal.infinite_iff.mpr (hYcard ▸ (le_max_left _ _).trans (Order.le_succ _))
  have _ : RegularSpace (HusekSpace Y) := instRegularSpaceHusekSpace Y
  let Xdisc : Q.FullSubcategory :=
    ⟨TopCat.of (HusekDisc Y), hQ _ (isHaus_iff.mpr inferInstance)⟩
  let Xstar : Q.FullSubcategory :=
    ⟨TopCat.of (HusekSpace Y), hQ _ (isHaus_iff.mpr inferInstance)⟩
  let i : Xdisc ⟶ Xstar := ObjectProperty.homMk (husekHom Y)
  have : Mono i := mono_of_injective i fun _ _ h ↦ h
  have hIso : IsIso i := by
    refine hSG.isIso_of_mono i fun Z hZ g ↦ ?_
    rcases hZ with ⟨k⟩
    have hZlt : #(G k).obj < #Y := by
      rw [hYcard]
      exact ((Cardinal.le_sum (fun k : ι ↦ #(G k).obj) k).trans (le_max_right _ _)).trans_lt
        (Order.lt_succ _)
    obtain ⟨f, hf⟩ := factors_husekHom hZlt g.hom
    exact ⟨ObjectProperty.homMk f, Q.hom_ext hf⟩
  have hIsoTop : IsIso (husekHom Y) := inferInstanceAs (IsIso (Q.ι.map i))
  exact not_isIso_husekHom Y hIsoTop

/-- `TopCat.{u}` has no small strong generator. -/
theorem topCat_no_small_strongGenerator :
    ¬ ∃ P : ObjectProperty TopCat.{u}, ObjectProperty.Small.{u} P ∧ P.IsStrongGenerator := by
  rintro ⟨P, hPsmall, hSG⟩
  have : ObjectProperty.Small.{u} P := hPsmall
  obtain ⟨ι, G, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj P
  let κ : Cardinal.{u} := Order.succ (max ℵ₀ (Cardinal.sum fun k : ι ↦ #(G k)))
  let Y : Type u := κ.out
  have hYcard : #Y = κ := Cardinal.mk_out κ
  have : Infinite Y :=
    Cardinal.infinite_iff.mpr (hYcard ▸ (le_max_left _ _).trans (Order.le_succ _))
  have : Mono (husekHom Y) := (TopCat.mono_iff_injective (husekHom Y)).mpr fun _ _ h ↦ h
  have hIso : IsIso (husekHom Y) := by
    refine hSG.isIso_of_mono (husekHom Y) fun Z hZ g ↦ ?_
    rcases hZ with ⟨k⟩
    have hZlt : #(G k) < #Y := by
      rw [hYcard]
      exact ((Cardinal.le_sum (fun k : ι ↦ #(G k)) k).trans (le_max_right _ _)).trans_lt
        (Order.lt_succ _)
    exact factors_husekHom hZlt g
  exact not_isIso_husekHom Y hIso

/-- `Top0Cat.{u}` (`T₀` spaces) has no small strong generator. -/
theorem top0Cat_no_small_strongGenerator :
    ¬ ∃ P : ObjectProperty Top0Cat.{u}, ObjectProperty.Small.{u} P ∧ P.IsStrongGenerator :=
  not_exists_small_strongGenerator_of_isHaus_le (isHaus_le_isTop1.trans isTop1_le_isTop0)

/-- `Top1Cat.{u}` (`T₁` spaces) has no small strong generator. -/
theorem top1Cat_no_small_strongGenerator :
    ¬ ∃ P : ObjectProperty Top1Cat.{u}, ObjectProperty.Small.{u} P ∧ P.IsStrongGenerator :=
  not_exists_small_strongGenerator_of_isHaus_le isHaus_le_isTop1

/-- `HausCat.{u}` (Hausdorff spaces) has no small strong generator. -/
theorem hausCat_no_small_strongGenerator :
    ¬ ∃ P : ObjectProperty HausCat.{u}, ObjectProperty.Small.{u} P ∧ P.IsStrongGenerator :=
  not_exists_small_strongGenerator_of_isHaus_le le_rfl

end NoStrongGenerator

end Papers.arxiv_2302_00050
