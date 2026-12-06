module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Wheeler, "Unlimited Category
   Theories for Mathematics are Inconsistent: A Discussion of Michael Ernst's "The Prospects for
   Unlimited Category Theory: Doing What Remains to be Done"", arXiv:2301.10952,
   https://arxiv.org/abs/2301.10952v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Papers.arxiv_2301_10952.ErnstContradiction
public import Papers.arxiv_2301_10952.SetParadoxAndFeferman

/-!
# Inconsistency of Unlimited Category Theories Fulfilling Feferman's Requirements (R1)–(R3)

This module formalizes Solomon Feferman's categorical requirements `(R1)` and `(R2)` alongside
requirement `(R3)` (`HasFefermanR3`), establishes concrete non-vacuity and independence models
showing that `(R2) + (R3)` and `(R1) + (R2)` are each consistent on their own, and proves the main
Ernst–Wheeler inconsistency theorem (`noUnlimitedCategoryTheory`) under standard Lean axioms: no
system of collections and categories with a full and faithful internal-category realization functor
can simultaneously satisfy `(R1)`, `(R2)`, and `(R3)`.

## Main declarations

* `Papers.arxiv_2301_10952.HasFefermanR2`, `Papers.arxiv_2301_10952.hasFefermanR2_iff`:
  Feferman's requirement `(R2)` asserting finite products and right adjoints (exponential functor
  categories $B^A$) for all Cartesian product functors $A \times -$.
* `Papers.arxiv_2301_10952.HasFefermanR1`, `Papers.arxiv_2301_10952.hasFefermanR1_iff`:
  Feferman's unlimited category-formation requirement `(R1)` asserting essential surjectivity of
  internal category realization together with internal categories representing all categories of the
  theory and all internal reflexive directed graphs.
* `Papers.arxiv_2301_10952.instHasFefermanR2Cat`,
  `Papers.arxiv_2301_10952.zfSet_cat_satisfies_R2_and_R3`: standard small-category foundations
  `(ZFSet.{u}, Cat.{u + 1, u + 1}, InternalCat.toCatFunctor)` satisfy `(R2)` and `(R3)`
  simultaneously.
* `Papers.arxiv_2301_10952.UnitCollection`, `Papers.arxiv_2301_10952.unitRealizeCat`,
  `Papers.arxiv_2301_10952.instHasFefermanR1UnitCollection`,
  `Papers.arxiv_2301_10952.instHasFefermanR2DiscreteUnit`,
  `Papers.arxiv_2301_10952.not_hasFefermanR3_unitCollection`,
  `Papers.arxiv_2301_10952.unitCollection_satisfies_R1_and_R2_not_R3`: singleton self-membered
  foundation satisfying `(R1)` and `(R2)` simultaneously while refuting `(R3)`, demonstrating that
  `(R3)` is load-bearing.
* `Papers.arxiv_2301_10952.terminalInternalCat`, `Papers.arxiv_2301_10952.prodInternalCat`,
  `Papers.arxiv_2301_10952.chaoticK2InternalCat`, `Papers.arxiv_2301_10952.swapChaoticK2`,
  `Papers.arxiv_2301_10952.subInternalRGraph`, `Papers.arxiv_2301_10952.expK2InternalRGraph`,
  `Papers.arxiv_2301_10952.expK2VertEquiv`: internal terminal and binary-product categories, the
  two-object chaotic category $K_2$ with fixed-point-free involution, internal sub-rgraphs, and
  internal complete exponential rgraphs constructed purely from `HasFefermanR3`.
* `Papers.arxiv_2301_10952.feferman_step1_not_exists_onto`,
  `Papers.arxiv_2301_10952.feferman_step2_exists_onto`,
  `Papers.arxiv_2301_10952.feferman_contradiction`,
  `Papers.arxiv_2301_10952.noUnlimitedCategoryTheory`,
  `Papers.arxiv_2301_10952.not_hasFefermanR1_zfSet_cat`: derivation of $\neg \varphi \wedge
  \varphi$ and `False` from `(R1)`–`(R3)`, and the resulting impossibility of `(R1)` for
  `(ZFSet.{u}, Cat.{u + 1, u + 1}, InternalCat.toCatFunctor)`.

## Source correspondence

* `Ernst.tex`, Section 1 (lines 117–149):
  * Requirements `(R1)` and `(R2)` (lines 120–125): `HasFefermanR1`, `HasFefermanR2`.
  * Standard limited category foundations failing `(R1)` while satisfying `(R2)` and `(R3)`
    (lines 140–146): `instHasFefermanR2Cat`, `zfSet_cat_satisfies_R2_and_R3`,
    `not_hasFefermanR1_zfSet_cat`, together with the `(R1) + (R2)` independence witness
    `UnitCollection` / `unitCollection_satisfies_R1_and_R2_not_R3`.
* `Ernst.tex`, Section 2, Theorem 2.1 (lines 156–162) and
  Theorem 2.23 (lines 416–425): `feferman_step1_not_exists_onto`,
  `feferman_step2_exists_onto`, `feferman_contradiction`, `noUnlimitedCategoryTheory`.

## Formalization Notes

Because `Ernst.tex` (`arXiv:2301.10952v1`, lines 117–138, 156–158, 416–425) states Feferman's
requirements `(R1)`–`(R3)` and Theorems 2.1 and 2.23 informally for an unspecified axiomatic
theory of categories, this module formulates `(R1)`–`(R3)` semantically over a collection universe
`(V : Type u) [SetLike V V]`, a category of categories `(CatUniv : Type u₂) [Category.{v₂}
CatUniv]`, and a full and faithful internal-category realization functor `realizeCat :
InternalCat V ⥤ CatUniv`. Non-vacuity and load-bearingness of `(R1)` and `(R3)` are witnessed
by `zfSet_cat_satisfies_R2_and_R3` and `unitCollection_satisfies_R1_and_R2_not_R3`.
-/

public section

namespace Papers.arxiv_2301_10952

open CategoryTheory CategoryTheory.Limits

universe u v₁ u₁ v₂ u₂

/-! ### 1. Feferman's Categorical Requirements `(R2)` and `(R1)` -/

/-- Solomon Feferman's requirement `(R2)` on a category of categories `CatUniv`: `CatUniv` possesses
finite products and every Cartesian product functor `Limits.prod.functor.obj A` is a left adjoint,
providing functor-category exponentials $B^A$ for any two objects $A$ and $B$ of `CatUniv`. -/
class HasFefermanR2 (CatUniv : Type u₂) [Category.{v₂} CatUniv] : Prop extends
    CategoryTheory.Limits.HasFiniteProducts CatUniv where
  /-- Every binary product functor `A ⨯ -` admits a right adjoint forming exponential objects. -/
  isLeftAdjoint_prod : ∀ A : CatUniv, (CategoryTheory.Limits.prod.functor.obj A).IsLeftAdjoint

attribute [instance] HasFefermanR2.isLeftAdjoint_prod

/-- Characterization of `HasFefermanR2 CatUniv` as finite products together with right adjoints for
all binary product functors `Limits.prod.functor.obj A`. -/
theorem hasFefermanR2_iff (CatUniv : Type u₂) [Category.{v₂} CatUniv] :
    HasFefermanR2 CatUniv ↔
      ∃ (_ : Limits.HasFiniteProducts CatUniv),
        ∀ A : CatUniv, (Limits.prod.functor.obj A).IsLeftAdjoint :=
  ⟨fun h ↦ ⟨h.toHasFiniteProducts, h.isLeftAdjoint_prod⟩,
    fun ⟨_, h⟩ ↦ { isLeftAdjoint_prod := h }⟩

/-- Solomon Feferman's unlimited category-formation requirement `(R1)` on an extensional universe of
collections `(V : Type u) [SetLike V V]`, a category of categories `CatUniv`, and a realization
functor `realizeCat : InternalCat V ⥤ CatUniv`: every category in `CatUniv` is realized up to
isomorphism by an internal category in `V`, and both the category `CatUniv` of all categories and
the category `InternalRGraph V` of all internal reflexive directed graphs are represented up to
categorical equivalence by internal categories in `V`. -/
class HasFefermanR1 (V : Type u) [SetLike V V] (CatUniv : Type u₂) [Category.{v₂} CatUniv]
    (realizeCat : InternalCat V ⥤ CatUniv) : Prop where
  /-- Every category in `CatUniv` is isomorphic to the realization of an internal category in
  `V`. -/
  essSurj_realizeCat : ∀ X : CatUniv, ∃ C : InternalCat V, Nonempty (realizeCat.obj C ≅ X)
  /-- Existence of an internal category representing the category `CatUniv` of all categories. -/
  exists_allCat : ∃ C : InternalCat V, Nonempty (CatUniv ≌ InternalCat.Obj C)
  /-- Existence of an internal category representing the category `InternalRGraph V` of all internal
  reflexive directed graphs in `V`. -/
  exists_rgraphCat : ∃ R : InternalCat V, Nonempty (InternalRGraph V ≌ InternalCat.Obj R)

/-- Characterization of `HasFefermanR1 V CatUniv realizeCat` as essential surjectivity of
`realizeCat` together with internal categorical representations of `CatUniv` and
`InternalRGraph V`. -/
theorem hasFefermanR1_iff (V : Type u) [SetLike V V] (CatUniv : Type u₂) [Category.{v₂} CatUniv]
    (realizeCat : InternalCat V ⥤ CatUniv) :
    HasFefermanR1 V CatUniv realizeCat ↔
      (∀ X : CatUniv, ∃ C : InternalCat V, Nonempty (realizeCat.obj C ≅ X)) ∧
      (∃ C : InternalCat V, Nonempty (CatUniv ≌ InternalCat.Obj C)) ∧
      (∃ R : InternalCat V, Nonempty (InternalRGraph V ≌ InternalCat.Obj R)) :=
  ⟨fun h ↦ ⟨h.essSurj_realizeCat, h.exists_allCat, h.exists_rgraphCat⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-! ### 2. Pairwise Consistency Models for `(R2) + (R3)` and `(R1) + (R2)` -/

/-- Mathlib's category `Cat.{u, u}` of small categories satisfies Feferman's requirement `(R2)` via
its small limits and Cartesian closed structure. -/
scoped instance instHasFefermanR2Cat : HasFefermanR2 Cat.{u, u} where
  isLeftAdjoint_prod A := CartesianMonoidalCategory.isLeftAdjoint_prod_functor A

/-- Standard small-category foundations `(ZFSet.{u}, Cat.{u + 1, u + 1}, InternalCat.toCatFunctor)`
satisfy Feferman's requirements `(R2)` and `(R3)` simultaneously with a full and faithful
realization functor. -/
theorem zfSet_cat_satisfies_R2_and_R3 :
    HasFefermanR2 Cat.{u + 1, u + 1} ∧ HasFefermanR3 ZFSet.{u} ∧
      (InternalCat.toCatFunctor (V := ZFSet.{u})).Full ∧
      (InternalCat.toCatFunctor (V := ZFSet.{u})).Faithful :=
  ⟨instHasFefermanR2Cat, instHasFefermanR3ZFSet, inferInstance, inferInstance⟩

/-- Singleton universe of collections with a unique self-membered element, used to witness the
simultaneous consistency of `(R1)` and `(R2)` when `(R3)` is omitted. -/
@[ext]
structure UnitCollection : Type u where
  /-- Underlying `ULift Unit` witness of the unique collection. -/
  val : ULift.{u} Unit

/-- Canonical unique element of `UnitCollection.{u}`. -/
@[expose]
def unitCollectionPt : UnitCollection.{u} := ⟨ULift.up ()⟩

/-- `UnitCollection.{u}` has `unitCollectionPt` as its unique inhabitant. -/
instance instUniqueUnitCollection : Unique UnitCollection.{u} where
  default := unitCollectionPt
  uniq x := UnitCollection.ext (Subsingleton.elim x.val (ULift.up ()))

/-- Self-membered extensional `SetLike` structure on `UnitCollection.{u}` in which the unique
collection contains itself (`coe _ = Set.univ`). -/
instance instSetLikeUnitCollection : SetLike UnitCollection.{u} UnitCollection.{u} where
  coe _ := Set.univ
  coe_injective _ _ _ := Subsingleton.elim _ _

/-- Every element of `UnitCollection.{u}` belongs to every collection in `UnitCollection.{u}`. -/
@[simp]
theorem mem_unitCollection (x A : UnitCollection.{u}) : x ∈ A := trivial

/-- Every collection `A : UnitCollection.{u}` has `⟨unitCollectionPt, trivial⟩` as its unique
member. -/
instance instUniqueElemUnitCollection (A : UnitCollection.{u}) : Unique ↥A where
  default := ⟨unitCollectionPt, trivial⟩
  uniq x := Subtype.ext (Subsingleton.elim x.1 unitCollectionPt)

/-- Canonical one-object, one-morphism internal category in `UnitCollection.{u}`. -/
@[expose]
def defaultUnitInternalCat : InternalCat UnitCollection.{u} where
  objs := unitCollectionPt
  mors := unitCollectionPt
  src _ := ⟨unitCollectionPt, trivial⟩
  tgt _ := ⟨unitCollectionPt, trivial⟩
  idMor _ := ⟨unitCollectionPt, trivial⟩
  compMor _ := ⟨unitCollectionPt, trivial⟩
  src_idMor _ := by exact Subsingleton.elim _ _
  tgt_idMor _ := by exact Subsingleton.elim _ _
  src_compMor _ := by exact Subsingleton.elim _ _
  tgt_compMor _ := by exact Subsingleton.elim _ _
  idMor_compMor _ := by exact Subsingleton.elim _ _
  compMor_idMor _ := by exact Subsingleton.elim _ _
  compMor_assoc _ _ := by exact Subsingleton.elim _ _

/-- `InternalCat UnitCollection.{u}` has a unique inhabitant `defaultUnitInternalCat`. -/
instance instUniqueInternalCatUnitCollection : Unique (InternalCat UnitCollection.{u}) where
  default := defaultUnitInternalCat
  uniq C := by
    cases C with | mk objs mors src tgt idMor compMor _ _ _ _ _ _ _ =>
    obtain rfl : objs = unitCollectionPt := Subsingleton.elim _ _
    obtain rfl : mors = unitCollectionPt := Subsingleton.elim _ _
    obtain rfl : src = fun _ ↦ ⟨unitCollectionPt, trivial⟩ := funext fun _ ↦ Subsingleton.elim _ _
    obtain rfl : tgt = fun _ ↦ ⟨unitCollectionPt, trivial⟩ := funext fun _ ↦ Subsingleton.elim _ _
    obtain rfl : idMor = fun _ ↦ ⟨unitCollectionPt, trivial⟩ :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hcomp : @compMor = fun {_ _} _ ↦ (⟨unitCollectionPt, trivial⟩ : ↥unitCollectionPt) :=
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
    cases hcomp; rfl

/-- Between any two internal categories in `UnitCollection.{u}` there is a unique internal
functor. -/
instance instUniqueInternalFunctorUnitCollection (C D : InternalCat UnitCollection.{u}) :
    Unique (C ⟶ D) where
  default :=
    { mapObj := fun _ ↦ ⟨unitCollectionPt, trivial⟩
      mapMor := fun _ ↦ ⟨unitCollectionPt, trivial⟩
      src_mapMor := fun _ ↦ by exact Subsingleton.elim _ _
      tgt_mapMor := fun _ ↦ by exact Subsingleton.elim _ _
      mapMor_idMor := fun _ ↦ by exact Subsingleton.elim _ _
      mapMor_compMor := fun _ ↦ by exact Subsingleton.elim _ _ }
  uniq _ := InternalFunctor.ext (funext fun _ ↦ Subsingleton.elim _ _)
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- Canonical one-vertex, one-edge internal reflexive directed graph in `UnitCollection.{u}`. -/
@[expose]
def defaultUnitInternalRGraph : InternalRGraph UnitCollection.{u} where
  verts := unitCollectionPt
  edges := unitCollectionPt
  src _ := ⟨unitCollectionPt, trivial⟩
  tgt _ := ⟨unitCollectionPt, trivial⟩
  loop _ := ⟨unitCollectionPt, trivial⟩
  src_loop _ := by exact Subsingleton.elim _ _
  tgt_loop _ := by exact Subsingleton.elim _ _

/-- `InternalRGraph UnitCollection.{u}` has a unique inhabitant `defaultUnitInternalRGraph`. -/
instance instUniqueInternalRGraphUnitCollection : Unique (InternalRGraph UnitCollection.{u}) where
  default := defaultUnitInternalRGraph
  uniq G := by
    cases G with | mk verts edges src tgt loop _ _ =>
    obtain rfl : verts = unitCollectionPt := Subsingleton.elim _ _
    obtain rfl : edges = unitCollectionPt := Subsingleton.elim _ _
    obtain rfl : src = fun _ ↦ ⟨unitCollectionPt, trivial⟩ := funext fun _ ↦ Subsingleton.elim _ _
    obtain rfl : tgt = fun _ ↦ ⟨unitCollectionPt, trivial⟩ := funext fun _ ↦ Subsingleton.elim _ _
    obtain rfl : loop = fun _ ↦ ⟨unitCollectionPt, trivial⟩ := funext fun _ ↦ Subsingleton.elim _ _
    rfl

/-- Between any two internal rgraphs in `UnitCollection.{u}` there is a unique morphism. -/
instance instUniqueInternalRGraphHomUnitCollection (G H : InternalRGraph UnitCollection.{u}) :
    Unique (G ⟶ H) where
  default :=
    { mapVert := fun _ ↦ ⟨unitCollectionPt, trivial⟩
      mapEdge := fun _ ↦ ⟨unitCollectionPt, trivial⟩
      src_mapEdge := fun _ ↦ by exact Subsingleton.elim _ _
      tgt_mapEdge := fun _ ↦ by exact Subsingleton.elim _ _
      mapEdge_loop := fun _ ↦ by exact Subsingleton.elim _ _ }
  uniq _ := InternalRGraphHom.ext (funext fun _ ↦ Subsingleton.elim _ _)
    (funext fun _ ↦ Subsingleton.elim _ _)

/-- Between any two objects of `Discrete (ULift.{u} Unit)` there is a unique morphism. -/
scoped instance instUniqueDiscreteULiftUnitHom (X Y : Discrete (ULift.{u} Unit)) :
    Unique (X ⟶ Y) where
  default := ⟨Subsingleton.elim X.as Y.as⟩
  uniq _ := Subsingleton.elim _ _

private instance instUniqueDiscreteULiftUnit : Unique (Discrete (ULift.{u} Unit)) where
  default := Discrete.mk (ULift.up ())
  uniq X := Discrete.ext (Subsingleton.elim X.as (ULift.up ()))

private instance instUniqueObjDefaultUnitInternalCat :
    Unique (InternalCat.Obj defaultUnitInternalCat.{u}) where
  default := ⟨⟨unitCollectionPt, trivial⟩⟩
  uniq x := InternalCat.Obj.ext (Subsingleton.elim x.val _)

private instance instUniqueHomDefaultUnitInternalCat
    (x y : InternalCat.Obj defaultUnitInternalCat.{u}) : Unique (x ⟶ y) where
  default := ⟨⟨unitCollectionPt, trivial⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  uniq f := InternalCat.HomObj.ext (Subsingleton.elim f.mor _)

/-- Realization functor from `InternalCat UnitCollection.{u}` to the one-object discrete category
`Discrete (ULift.{u} Unit)`. -/
@[expose]
def unitRealizeCat : InternalCat UnitCollection.{u} ⥤ Discrete (ULift.{u} Unit) where
  obj _ := Discrete.mk (ULift.up ())
  map _ := ⟨rfl⟩
  map_id _ := by exact Subsingleton.elim _ _
  map_comp _ _ := by exact Subsingleton.elim _ _

/-- `unitRealizeCat` is a full functor. -/
instance instFullUnitRealizeCat : unitRealizeCat.{u}.Full where
  map_surjective _ := ⟨default, Subsingleton.elim _ _⟩

/-- `unitRealizeCat` is a faithful functor. -/
instance instFaithfulUnitRealizeCat : unitRealizeCat.{u}.Faithful where
  map_injective _ := Subsingleton.elim _ _

private def equivOfUniqueCategory {C₁ : Type u₁} [Category.{v₁} C₁] [Unique C₁]
    [∀ x y : C₁, Unique (x ⟶ y)] {C₂ : Type u₂} [Category.{v₂} C₂] [Unique C₂]
    [∀ x y : C₂, Unique (x ⟶ y)] : C₁ ≌ C₂ where
  functor := { obj := fun _ ↦ default, map := fun _ ↦ default,
               map_id := fun _ ↦ Subsingleton.elim _ _,
               map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  inverse := { obj := fun _ ↦ default, map := fun _ ↦ default,
               map_id := fun _ ↦ Subsingleton.elim _ _,
               map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents
    (fun _ ↦ { hom := default, inv := default,
               hom_inv_id := Subsingleton.elim _ _, inv_hom_id := Subsingleton.elim _ _ })
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun _ ↦ { hom := default, inv := default,
               hom_inv_id := Subsingleton.elim _ _, inv_hom_id := Subsingleton.elim _ _ })
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The singleton self-membered model `(UnitCollection.{u}, Discrete (ULift.{u} Unit),
unitRealizeCat)` satisfies Feferman's requirement `(R1)`. -/
instance instHasFefermanR1UnitCollection :
    HasFefermanR1 UnitCollection.{u} (Discrete (ULift.{u} Unit)) unitRealizeCat.{u} where
  essSurj_realizeCat X := by exact ⟨defaultUnitInternalCat, ⟨eqToIso (Subsingleton.elim _ X)⟩⟩
  exists_allCat := by exact ⟨defaultUnitInternalCat, ⟨equivOfUniqueCategory⟩⟩
  exists_rgraphCat := by exact ⟨defaultUnitInternalCat, ⟨equivOfUniqueCategory⟩⟩

/-- The one-object discrete category `Discrete (ULift.{u} Unit)` has all finite products. -/
scoped instance instHasFiniteProductsDiscreteUnit :
    Limits.HasFiniteProducts (Discrete (ULift.{u} Unit)) where
  out _ :=
    { has_limit := fun _ ↦ ⟨⟨{
        cone :=
          { pt := Discrete.mk (ULift.up ())
            π := { app := fun _ ↦ ⟨Subsingleton.elim _ _⟩
                   naturality := fun _ _ _ ↦ by exact Subsingleton.elim _ _ } }
        isLimit :=
          { lift := fun _ ↦ ⟨Subsingleton.elim _ _⟩
            fac := fun _ _ ↦ by exact Subsingleton.elim _ _
            uniq := fun _ _ _ ↦ by exact Subsingleton.elim _ _ } }⟩⟩ }

/-- The one-object discrete category `Discrete (ULift.{u} Unit)` satisfies Feferman's requirement
`(R2)`. -/
scoped instance instHasFefermanR2DiscreteUnit : HasFefermanR2 (Discrete (ULift.{u} Unit)) where
  isLeftAdjoint_prod _ :=
    { exists_rightAdjoint := ⟨𝟭 (Discrete (ULift.{u} Unit)), ⟨Adjunction.mkOfHomEquiv
        { homEquiv := fun _ _ ↦ Equiv.ofUnique _ _
          homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
          homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩ }

/-- `UnitCollection.{u}` refutes Feferman's requirement `(R3)` because `(R3)` forces two distinct
elements `zeroV` and `oneV` via Peano successor axioms, whereas `UnitCollection.{u}` is a
subsingleton. -/
theorem not_hasFefermanR3_unitCollection : ¬ HasFefermanR3 UnitCollection.{u} :=
  fun hR3 ↦ @zeroV_ne_oneV UnitCollection.{u} _ hR3 (Subsingleton.elim _ _)

/-- Summary independence theorem: `(UnitCollection.{u}, Discrete (ULift.{u} Unit), unitRealizeCat)`
simultaneously satisfies `(R1)`, `(R2)`, fullness, and faithfulness while failing `(R3)`, proving
that `(R3)` is genuinely non-redundant in `noUnlimitedCategoryTheory`. -/
theorem unitCollection_satisfies_R1_and_R2_not_R3 :
    HasFefermanR1 UnitCollection.{u} (Discrete (ULift.{u} Unit)) unitRealizeCat.{u} ∧
      HasFefermanR2 (Discrete (ULift.{u} Unit)) ∧
      unitRealizeCat.{u}.Full ∧ unitRealizeCat.{u}.Faithful ∧
      ¬ HasFefermanR3 UnitCollection.{u} :=
  ⟨instHasFefermanR1UnitCollection, instHasFefermanR2DiscreteUnit,
    inferInstance, inferInstance, not_hasFefermanR3_unitCollection⟩

/-! ### 3. Internal Categories and Internal RGraphs Constructed Under `HasFefermanR3` -/

private theorem singletonZeroPt_subsingleton {V : Type u} [SetLike V V] [HasFefermanR3 V]
    (x y : ↥(singletonV (zeroV V))) : x = y :=
  Subtype.ext ((mem_singletonV.mp x.2).trans (mem_singletonV.mp y.2).symm)

section InternalConstructionsExplicit

variable (V : Type u) [SetLike V V] [HasFefermanR3 V]

/-- Canonical element `⟨zeroV V, _⟩` of `↥(singletonV (zeroV V))`. -/
@[expose]
noncomputable def singletonZeroPt : ↥(singletonV (zeroV V)) :=
  ⟨zeroV V, mem_singletonV.mpr rfl⟩

/-- Terminal internal category in `V`, having `singletonV (zeroV V)` as both its object collection
and its morphism collection. -/
@[expose]
noncomputable def terminalInternalCat : InternalCat V where
  objs := singletonV (zeroV V)
  mors := singletonV (zeroV V)
  src _ := singletonZeroPt V
  tgt _ := singletonZeroPt V
  idMor _ := singletonZeroPt V
  compMor _ := singletonZeroPt V
  src_idMor _ := by exact singletonZeroPt_subsingleton _ _
  tgt_idMor _ := by exact singletonZeroPt_subsingleton _ _
  src_compMor _ := by exact singletonZeroPt_subsingleton _ _
  tgt_compMor _ := by exact singletonZeroPt_subsingleton _ _
  idMor_compMor _ := by exact singletonZeroPt_subsingleton _ _
  compMor_idMor _ := by exact singletonZeroPt_subsingleton _ _
  compMor_assoc _ _ := by exact singletonZeroPt_subsingleton _ _

/-- Two-element collection `{zeroV V, oneV V}` of objects of the chaotic category $K_2$ in `V`. -/
@[expose]
noncomputable def twoObjV : V := upairV (zeroV V) (oneV V)

/-- First distinguished object `zeroV V` of `twoObjV V`. -/
@[expose]
noncomputable def k2ZeroObj : ↥(twoObjV V) := ⟨zeroV V, mem_upairV.mpr (Or.inl rfl)⟩

/-- Second distinguished object `oneV V` of `twoObjV V`. -/
@[expose]
noncomputable def k2OneObj : ↥(twoObjV V) := ⟨oneV V, mem_upairV.mpr (Or.inr rfl)⟩

end InternalConstructionsExplicit

section InternalConstructionsImplicit

variable {V : Type u} [SetLike V V] [HasFefermanR3 V]

/-- Unique internal functor from `C : InternalCat V` to `terminalInternalCat V`. -/
@[expose]
noncomputable def toTerminalInternalCat (C : InternalCat V) : C ⟶ terminalInternalCat V where
  mapObj _ := singletonZeroPt V
  mapMor _ := singletonZeroPt V
  src_mapMor _ := by exact singletonZeroPt_subsingleton _ _
  tgt_mapMor _ := by exact singletonZeroPt_subsingleton _ _
  mapMor_idMor _ := by exact singletonZeroPt_subsingleton _ _
  mapMor_compMor _ := by exact singletonZeroPt_subsingleton _ _

/-- Every `C : InternalCat V` admits a unique morphism to `terminalInternalCat V`. -/
noncomputable scoped instance instUniqueToTerminalInternalCat (C : InternalCat V) :
    Unique (C ⟶ terminalInternalCat V) where
  default := toTerminalInternalCat C
  uniq _ := by
    exact InternalFunctor.ext (funext fun _ ↦ singletonZeroPt_subsingleton _ _)
      (funext fun _ ↦ singletonZeroPt_subsingleton _ _)

/-- Global element `terminalInternalCat V ⟶ C` picking out an object `x : ↥C.objs` and its identity
morphism `C.idMor x`. -/
@[expose]
noncomputable def globalElemInternalCat {C : InternalCat V} (x : ↥C.objs) :
    terminalInternalCat V ⟶ C where
  mapObj _ := x
  mapMor _ := C.idMor x
  src_mapMor _ := C.src_idMor x
  tgt_mapMor _ := C.tgt_idMor x
  mapMor_idMor _ := rfl
  mapMor_compMor _ := by
    exact ((InternalCat.compMor_congr (congrArg C.idMor (C.src_idMor x).symm) rfl _
      (C.tgt_idMor (C.src (C.idMor x)))).trans (C.idMor_compMor (C.idMor x))).symm

/-- Evaluating `globalElemInternalCat x` on the unique object of `terminalInternalCat V` recovers
`x`. -/
@[simp, grind =]
theorem globalElemInternalCat_mapObj {C : InternalCat V} (x : ↥C.objs)
    (u : ↥(terminalInternalCat V).objs) :
    (globalElemInternalCat x).mapObj u = x := rfl

/-- Constant internal endofunctor `C ⟶ C` sending every object to `x` and every morphism to
`C.idMor x`. -/
@[expose]
noncomputable def constInternalCat (C : InternalCat V) (x : ↥C.objs) : C ⟶ C :=
  toTerminalInternalCat C ≫ globalElemInternalCat x

/-- `constInternalCat C x` sends every object of `C` to `x`. -/
@[simp, grind =]
theorem constInternalCat_mapObj (C : InternalCat V) (x z : ↥C.objs) :
    (constInternalCat C x).mapObj z = x := rfl

/-- Canonical equivalence `↥(prodV A B) ≃ ↥A × ↥B` induced by Kuratowski ordered pairing `kpairV`
and its injectivity `kpairV_inj`. -/
@[expose]
noncomputable def prodVEquiv (A B : V) : ↥(prodV A B) ≃ ↥A × ↥B where
  toFun z :=
    let ha := mem_prodV.mp z.2
    let hb := ha.choose_spec.2
    (⟨ha.choose, ha.choose_spec.1⟩, ⟨hb.choose, hb.choose_spec.1⟩)
  invFun ab := ⟨kpairV ab.1.1 ab.2.1, mem_prodV.mpr ⟨ab.1.1, ab.1.2, ab.2.1, ab.2.2, rfl⟩⟩
  left_inv z := Subtype.ext (mem_prodV.mp z.2).choose_spec.2.choose_spec.2.symm
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let hex := mem_prodV.mp (mem_prodV.mpr ⟨a, ha, b, hb, rfl⟩)
    obtain ⟨haEq, hbEq⟩ := kpairV_inj.mp hex.choose_spec.2.choose_spec.2.symm
    exact Prod.ext (Subtype.ext haEq) (Subtype.ext hbEq)

/-- Binary product internal category `C × D` in `InternalCat V` with object collection
`prodV C.objs D.objs` and morphism collection `prodV C.mors D.mors`. -/
@[expose]
noncomputable def prodInternalCat (C D : InternalCat V) : InternalCat V where
  objs := prodV C.objs D.objs
  mors := prodV C.mors D.mors
  src m := (prodVEquiv C.objs D.objs).symm
    (C.src (prodVEquiv C.mors D.mors m).1, D.src (prodVEquiv C.mors D.mors m).2)
  tgt m := (prodVEquiv C.objs D.objs).symm
    (C.tgt (prodVEquiv C.mors D.mors m).1, D.tgt (prodVEquiv C.mors D.mors m).2)
  idMor x := (prodVEquiv C.mors D.mors).symm
    (C.idMor (prodVEquiv C.objs D.objs x).1, D.idMor (prodVEquiv C.objs D.objs x).2)
  compMor {_ _} h := (prodVEquiv C.mors D.mors).symm
    (C.compMor (congrArg Prod.fst ((prodVEquiv C.objs D.objs).symm.injective h)),
      D.compMor (congrArg Prod.snd ((prodVEquiv C.objs D.objs).symm.injective h)))
  src_idMor _ := by simp [C.src_idMor, D.src_idMor]
  tgt_idMor _ := by simp [C.tgt_idMor, D.tgt_idMor]
  src_compMor _ := by simp [C.src_compMor, D.src_compMor]
  tgt_compMor _ := by simp [C.tgt_compMor, D.tgt_compMor]
  idMor_compMor f := by
    apply (prodVEquiv C.mors D.mors).injective; rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · exact (InternalCat.compMor_congr (by simp) rfl _
        (C.tgt_idMor (C.src (prodVEquiv C.mors D.mors f).1))).trans
        (C.idMor_compMor (prodVEquiv C.mors D.mors f).1)
    · exact (InternalCat.compMor_congr (by simp) rfl _
        (D.tgt_idMor (D.src (prodVEquiv C.mors D.mors f).2))).trans
        (D.idMor_compMor (prodVEquiv C.mors D.mors f).2)
  compMor_idMor f := by
    apply (prodVEquiv C.mors D.mors).injective; rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · exact (InternalCat.compMor_congr rfl (by simp) _
        (C.src_idMor (C.tgt (prodVEquiv C.mors D.mors f).1)).symm).trans
        (C.compMor_idMor (prodVEquiv C.mors D.mors f).1)
    · exact (InternalCat.compMor_congr rfl (by simp) _
        (D.src_idMor (D.tgt (prodVEquiv C.mors D.mors f).2)).symm).trans
        (D.compMor_idMor (prodVEquiv C.mors D.mors f).2)
  compMor_assoc hfg hgk := by
    have hpfg := (prodVEquiv C.objs D.objs).symm.injective hfg
    have hpgk := (prodVEquiv C.objs D.objs).symm.injective hgk
    congr 1; refine Prod.ext ?_ ?_
    · exact (InternalCat.compMor_congr (by simp) rfl _
        ((C.tgt_compMor (congrArg Prod.fst hpfg)).trans (congrArg Prod.fst hpgk))).trans
        ((C.compMor_assoc (congrArg Prod.fst hpfg) (congrArg Prod.fst hpgk)).trans
          (InternalCat.compMor_congr rfl (by simp) _ _))
    · exact (InternalCat.compMor_congr (by simp) rfl _
        ((D.tgt_compMor (congrArg Prod.snd hpfg)).trans (congrArg Prod.snd hpgk))).trans
        ((D.compMor_assoc (congrArg Prod.snd hpfg) (congrArg Prod.snd hpgk)).trans
          (InternalCat.compMor_congr rfl (by simp) _ _))

/-- First projection internal functor `prodInternalCat C D ⟶ C`. -/
@[expose]
noncomputable def prodInternalCatFst (C D : InternalCat V) : prodInternalCat C D ⟶ C where
  mapObj x := (prodVEquiv C.objs D.objs x).1
  mapMor m := (prodVEquiv C.mors D.mors m).1
  src_mapMor _ := by dsimp [prodInternalCat]; simp
  tgt_mapMor _ := by dsimp [prodInternalCat]; simp
  mapMor_idMor _ := by dsimp [prodInternalCat]; simp
  mapMor_compMor _ := by dsimp [prodInternalCat]; rw [Equiv.apply_symm_apply]

/-- Second projection internal functor `prodInternalCat C D ⟶ D`. -/
@[expose]
noncomputable def prodInternalCatSnd (C D : InternalCat V) : prodInternalCat C D ⟶ D where
  mapObj x := (prodVEquiv C.objs D.objs x).2
  mapMor m := (prodVEquiv C.mors D.mors m).2
  src_mapMor _ := by dsimp [prodInternalCat]; simp
  tgt_mapMor _ := by dsimp [prodInternalCat]; simp
  mapMor_idMor _ := by dsimp [prodInternalCat]; simp
  mapMor_compMor _ := by dsimp [prodInternalCat]; rw [Equiv.apply_symm_apply]

/-- Pairing morphism `W ⟶ prodInternalCat C D` of two internal functors `F : W ⟶ C` and
`G : W ⟶ D`. -/
@[expose]
noncomputable def prodInternalCatLift {W C D : InternalCat V} (F : W ⟶ C) (G : W ⟶ D) :
    W ⟶ prodInternalCat C D where
  mapObj w := (prodVEquiv C.objs D.objs).symm (F.mapObj w, G.mapObj w)
  mapMor m := (prodVEquiv C.mors D.mors).symm (F.mapMor m, G.mapMor m)
  src_mapMor m := by dsimp [prodInternalCat]; simp [F.src_mapMor, G.src_mapMor]
  tgt_mapMor m := by dsimp [prodInternalCat]; simp [F.tgt_mapMor, G.tgt_mapMor]
  mapMor_idMor w := by dsimp [prodInternalCat]; simp [F.mapMor_idMor, G.mapMor_idMor]
  mapMor_compMor h := by
    dsimp [prodInternalCat]; rw [F.mapMor_compMor h, G.mapMor_compMor h]; congr 1
    exact Prod.ext (InternalCat.compMor_congr (by simp) (by simp) _ _)
      (InternalCat.compMor_congr (by simp) (by simp) _ _)

/-- Action of `prodInternalCatLift F G` on objects. -/
@[simp, grind =]
theorem prodInternalCatLift_mapObj {W C D : InternalCat V} (F : W ⟶ C) (G : W ⟶ D)
    (w : ↥W.objs) :
    (prodInternalCatLift F G).mapObj w =
      (prodVEquiv C.objs D.objs).symm (F.mapObj w, G.mapObj w) := rfl

/-- First projection law for `prodInternalCatLift`. -/
@[simp, grind =]
theorem prodInternalCatLift_fst {W C D : InternalCat V} (F : W ⟶ C) (G : W ⟶ D) :
    prodInternalCatLift F G ≫ prodInternalCatFst C D = F := by
  refine InternalFunctor.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;>
    (change (prodVEquiv _ _ ((prodVEquiv _ _).symm _)).1 = _; simp)

/-- Second projection law for `prodInternalCatLift`. -/
@[simp, grind =]
theorem prodInternalCatLift_snd {W C D : InternalCat V} (F : W ⟶ C) (G : W ⟶ D) :
    prodInternalCatLift F G ≫ prodInternalCatSnd C D = G := by
  refine InternalFunctor.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;>
    (change (prodVEquiv _ _ ((prodVEquiv _ _).symm _)).2 = _; simp)

/-- Uniqueness of morphisms into `prodInternalCat C D` with prescribed projections. -/
theorem prodInternalCat_hom_ext {W C D : InternalCat V} {H₁ H₂ : W ⟶ prodInternalCat C D}
    (h₁ : H₁ ≫ prodInternalCatFst C D = H₂ ≫ prodInternalCatFst C D)
    (h₂ : H₁ ≫ prodInternalCatSnd C D = H₂ ≫ prodInternalCatSnd C D) :
    H₁ = H₂ := by
  refine InternalFunctor.ext (funext fun w ↦ ?_) (funext fun m ↦ ?_)
  · exact (prodVEquiv C.objs D.objs).injective (Prod.ext
      (congrFun (congrArg InternalFunctor.mapObj h₁) w)
      (congrFun (congrArg InternalFunctor.mapObj h₂) w))
  · exact (prodVEquiv C.mors D.mors).injective (Prod.ext
      (congrFun (congrArg InternalFunctor.mapMor h₁) m)
      (congrFun (congrArg InternalFunctor.mapMor h₂) m))

/-- Binary product cone for `C` and `D` in `InternalCat V`. -/
noncomputable def prodInternalCatFan (C D : InternalCat V) : Limits.BinaryFan C D :=
  Limits.BinaryFan.mk (prodInternalCatFst C D) (prodInternalCatSnd C D)

/-- Limit witness confirming that `prodInternalCat C D` is the categorical binary product of `C`
and `D` in `InternalCat V`. -/
noncomputable def isLimitProdInternalCatFan (C D : InternalCat V) :
    Limits.IsLimit (prodInternalCatFan C D) :=
  Limits.BinaryFan.isLimitMk
    (fun s ↦ prodInternalCatLift s.fst s.snd)
    (fun s ↦ prodInternalCatLift_fst s.fst s.snd)
    (fun s ↦ prodInternalCatLift_snd s.fst s.snd)
    (fun s _ hm₁ hm₂ ↦ by
      exact prodInternalCat_hom_ext
        (hm₁.trans (prodInternalCatLift_fst s.fst s.snd).symm)
        (hm₂.trans (prodInternalCatLift_snd s.fst s.snd).symm))

/-- The two distinguished objects `k2ZeroObj V` and `k2OneObj V` are distinct. -/
theorem k2ZeroObj_ne_k2OneObj : k2ZeroObj V ≠ k2OneObj V :=
  fun h ↦ zeroV_ne_oneV V (congrArg Subtype.val h)

/-- Every element of `↥(twoObjV V)` equals either `k2ZeroObj V` or `k2OneObj V`. -/
theorem twoObjV_cases (x : ↥(twoObjV V)) : x = k2ZeroObj V ∨ x = k2OneObj V := by
  rcases mem_upairV.mp x.2 with h0 | h1
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext h1)

/-- Fixed-point-free involution on `↥(twoObjV V)` swapping `k2ZeroObj V` and `k2OneObj V`. -/
noncomputable def swapTwoObj (x : ↥(twoObjV V)) : ↥(twoObjV V) := by
  classical
  exact if x = k2ZeroObj V then k2OneObj V else k2ZeroObj V

/-- `swapTwoObj` has no fixed points on `↥(twoObjV V)`. -/
theorem swapTwoObj_ne_self (x : ↥(twoObjV V)) : swapTwoObj x ≠ x := by
  classical
  change (if x = k2ZeroObj V then k2OneObj V else k2ZeroObj V) ≠ x
  rcases twoObjV_cases x with rfl | rfl
  · rw [ite_eq_left rfl]; exact k2ZeroObj_ne_k2OneObj.symm
  · rw [ite_eq_right k2ZeroObj_ne_k2OneObj.symm]; exact k2ZeroObj_ne_k2OneObj

end InternalConstructionsImplicit

section InternalChaoticAndTerminal

variable (V : Type u) [SetLike V V] [HasFefermanR3 V]

/-- `terminalInternalCat V` is a terminal object in `InternalCat V`. -/
noncomputable def isTerminalTerminalInternalCat : Limits.IsTerminal (terminalInternalCat V) :=
  Limits.IsTerminal.ofUnique (terminalInternalCat V)

/-- Two-object chaotic (indiscrete) internal category $K_2$ in `V`, having object collection
`twoObjV V = {zeroV V, oneV V}` and a unique morphism `kpairV x y` from `x` to `y` for every pair
of objects. -/
@[expose]
noncomputable def chaoticK2InternalCat : InternalCat V where
  objs := twoObjV V
  mors := prodV (twoObjV V) (twoObjV V)
  src m := (prodVEquiv (twoObjV V) (twoObjV V) m).1
  tgt m := (prodVEquiv (twoObjV V) (twoObjV V) m).2
  idMor x := (prodVEquiv (twoObjV V) (twoObjV V)).symm (x, x)
  compMor {f g} _ := (prodVEquiv (twoObjV V) (twoObjV V)).symm
    ((prodVEquiv (twoObjV V) (twoObjV V) f).1, (prodVEquiv (twoObjV V) (twoObjV V) g).2)
  src_idMor _ := by simp
  tgt_idMor _ := by simp
  src_compMor _ := by simp
  tgt_compMor _ := by simp
  idMor_compMor _ := by simp
  compMor_idMor _ := by simp
  compMor_assoc _ _ := by simp

end InternalChaoticAndTerminal

section InternalRGraphConstructions

variable {V : Type u} [SetLike V V] [HasFefermanR3 V]

/-- Canonical equivalence `(C ⟶ chaoticK2InternalCat V) ≃ (↥C.objs → ↥(twoObjV V))`: because
`chaoticK2InternalCat V` is indiscrete, internal functors into it correspond bijectively to
arbitrary object maps. -/
@[expose]
noncomputable def homChaoticK2Equiv (C : InternalCat V) :
    (C ⟶ chaoticK2InternalCat V) ≃ (↥C.objs → ↥(twoObjV V)) where
  toFun F := F.mapObj
  invFun φ :=
    { mapObj := φ
      mapMor := fun m ↦ (prodVEquiv (twoObjV V) (twoObjV V)).symm (φ (C.src m), φ (C.tgt m))
      src_mapMor := fun _ ↦ by dsimp [chaoticK2InternalCat]; simp
      tgt_mapMor := fun _ ↦ by dsimp [chaoticK2InternalCat]; simp
      mapMor_idMor := fun x ↦ by dsimp [chaoticK2InternalCat]; rw [C.src_idMor, C.tgt_idMor]
      mapMor_compMor := fun _ ↦ by
        dsimp [chaoticK2InternalCat]; rw [C.src_compMor, C.tgt_compMor]; simp }
  left_inv F := by
    refine InternalFunctor.ext rfl (funext fun m ↦ ?_)
    apply (prodVEquiv (twoObjV V) (twoObjV V)).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (F.src_mapMor m).symm (F.tgt_mapMor m).symm
  right_inv _ := rfl

/-- Evaluating `(homChaoticK2Equiv C).symm φ` on objects recovers `φ`. -/
@[simp, grind =]
theorem homChaoticK2Equiv_symm_mapObj (C : InternalCat V) (φ : ↥C.objs → ↥(twoObjV V))
    (x : ↥C.objs) :
    ((homChaoticK2Equiv C).symm φ).mapObj x = φ x := rfl

end InternalRGraphConstructions

/-- Object-swapping internal endofunctor $p_{K_2} : K_2 \to K_2$ on `chaoticK2InternalCat V`. -/
noncomputable def swapChaoticK2 (V : Type u) [SetLike V V] [HasFefermanR3 V] :
    chaoticK2InternalCat V ⟶ chaoticK2InternalCat V :=
  (homChaoticK2Equiv (chaoticK2InternalCat V)).symm swapTwoObj

private theorem edge_mem_subrgraph_congr {V : Type u} [SetLike V V] {H : InternalRGraph V}
    (S : Subrgraph (InternalRGraph.toReflQuivFunctor.obj H))
    {e : ↥H.edges} {u₁ u₂ v₁ v₂ : InternalRGraph.Vertex H}
    (hu₁ : H.src e = u₁.val) (hv₁ : H.tgt e = v₁.val)
    (hu₂ : H.src e = u₂.val) (hv₂ : H.tgt e = v₂.val) :
    (⟨e, hu₁, hv₁⟩ : u₁ ⟶ v₁) ∈ S.edges ↔ (⟨e, hu₂, hv₂⟩ : u₂ ⟶ v₂) ∈ S.edges := by
  have eu : u₁ = u₂ := InternalRGraph.Vertex.ext (hu₁.symm.trans hu₂)
  have ev : v₁ = v₂ := InternalRGraph.Vertex.ext (hv₁.symm.trans hv₂)
  subst eu; subst ev; rfl

section InternalSubAndExpRGraph

variable {V : Type u} [SetLike V V] [HasFefermanR3 V]

/-- `swapChaoticK2 V` fixes no internal global element `terminalInternalCat V ⟶
chaoticK2InternalCat V`. -/
theorem swapChaoticK2_no_fixed_internalGlobal :
    ∀ b : terminalInternalCat V ⟶ chaoticK2InternalCat V, b ≫ swapChaoticK2 V ≠ b := by
  intro b hb
  have h : swapTwoObj (b.mapObj (singletonZeroPt V)) = b.mapObj (singletonZeroPt V) :=
    congrFun (congrArg InternalFunctor.mapObj hb) (singletonZeroPt V)
  exact swapTwoObj_ne_self (b.mapObj (singletonZeroPt V)) h

/-- Internal reflexive directed graph in `V` cutting out a `Subrgraph S` of the realization of
`H : InternalRGraph V` via subset separation `sepV`. -/
noncomputable def subInternalRGraph (H : InternalRGraph V)
    (S : Subrgraph (InternalRGraph.toReflQuivFunctor.obj H)) : InternalRGraph V where
  verts := sepV H.verts fun x ↦
    ∃ hx : x ∈ H.verts, (⟨⟨x, hx⟩⟩ : InternalRGraph.Vertex H) ∈ S.verts
  edges := sepV H.edges fun y ↦
    ∃ hy : y ∈ H.edges,
      (⟨⟨y, hy⟩, rfl, rfl⟩ :
        (⟨H.src ⟨y, hy⟩⟩ : InternalRGraph.Vertex H) ⟶ ⟨H.tgt ⟨y, hy⟩⟩) ∈ S.edges
  src e :=
    let he := mem_sepV.mp e.2; let hy := he.2.choose
    ⟨(H.src ⟨e.1, hy⟩).1, by
      exact mem_sepV.mpr ⟨(H.src ⟨e.1, hy⟩).2, (H.src ⟨e.1, hy⟩).2, S.src_mem he.2.choose_spec⟩⟩
  tgt e :=
    let he := mem_sepV.mp e.2; let hy := he.2.choose
    ⟨(H.tgt ⟨e.1, hy⟩).1, by
      exact mem_sepV.mpr ⟨(H.tgt ⟨e.1, hy⟩).2, (H.tgt ⟨e.1, hy⟩).2, S.tgt_mem he.2.choose_spec⟩⟩
  loop v :=
    let hv := mem_sepV.mp v.2; let vH : ↥H.verts := ⟨v.1, hv.2.choose⟩
    ⟨(H.loop vH).1, by
      exact mem_sepV.mpr ⟨(H.loop vH).2, (H.loop vH).2,
        (edge_mem_subrgraph_congr S rfl rfl (H.src_loop vH) (H.tgt_loop vH)).mpr
          (S.id_mem hv.2.choose_spec)⟩⟩
  src_loop v := by
    exact Subtype.ext (congrArg (Subtype.val : ↥H.verts → V)
      (H.src_loop ⟨v.1, (mem_sepV.mp v.2).2.choose⟩))
  tgt_loop v := by
    exact Subtype.ext (congrArg (Subtype.val : ↥H.verts → V)
      (H.tgt_loop ⟨v.1, (mem_sepV.mp v.2).2.choose⟩))

/-- The realization in `RGraph.{u}` of `subInternalRGraph H S` is canonically isomorphic to
`S.toRGraph`. -/
noncomputable def subInternalRGraphIso (H : InternalRGraph V)
    (S : Subrgraph (InternalRGraph.toReflQuivFunctor.obj H)) :
    InternalRGraph.toReflQuivFunctor.obj (subInternalRGraph H S) ≅ S.toRGraph where
  hom :=
    { obj := fun u ↦
        let hu := mem_sepV.mp u.val.2
        ⟨⟨⟨u.val.1, hu.2.choose⟩⟩, by exact hu.2.choose_spec⟩
      map := fun {u v} φ ↦
        let hφ := mem_sepV.mp φ.1.2
        let eH : ↥H.edges := ⟨φ.1.1, hφ.2.choose⟩
        ⟨⟨eH,
          by
            exact Subtype.ext
              (congrArg (Subtype.val : ↥(subInternalRGraph H S).verts → V) φ.2.1),
          by
            exact Subtype.ext
              (congrArg (Subtype.val : ↥(subInternalRGraph H S).verts → V) φ.2.2)⟩,
          by
            have hs : H.src eH = ⟨u.val.1, (mem_sepV.mp u.val.2).2.choose⟩ :=
              Subtype.ext (congrArg (Subtype.val : ↥(subInternalRGraph H S).verts → V) φ.2.1)
            have ht : H.tgt eH = ⟨v.val.1, (mem_sepV.mp v.val.2).2.choose⟩ :=
              Subtype.ext (congrArg (Subtype.val : ↥(subInternalRGraph H S).verts → V) φ.2.2)
            exact (edge_mem_subrgraph_congr S rfl rfl hs ht).mp hφ.2.choose_spec⟩
      map_id := fun _ ↦ by exact Subtype.ext (Subtype.ext rfl) }
  inv :=
    { obj := fun w ↦ ⟨⟨w.1.val.1, by exact mem_sepV.mpr ⟨w.1.val.2, w.1.val.2, w.2⟩⟩⟩
      map := fun ψ ↦
        ⟨⟨ψ.1.1.1, by
            exact mem_sepV.mpr ⟨ψ.1.1.2, ψ.1.1.2,
              (edge_mem_subrgraph_congr S ψ.1.2.1 ψ.1.2.2 rfl rfl).mp ψ.2⟩⟩,
          by exact Subtype.ext (congrArg (Subtype.val : ↥H.verts → V) ψ.1.2.1),
          by exact Subtype.ext (congrArg (Subtype.val : ↥H.verts → V) ψ.1.2.2)⟩
      map_id := fun _ ↦ by exact Subtype.ext (Subtype.ext rfl) }
  hom_inv_id := by
    exact ReflPrefunctor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subtype.ext (Subtype.ext rfl))
  inv_hom_id := by
    exact ReflPrefunctor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subtype.ext (Subtype.ext rfl))

private theorem isKpairPred_iff_eq_kpairV {z a b : V} :
    (∀ x : V, x ∈ z ↔
      (∀ w : V, w ∈ x ↔ w = a) ∨ (∀ w : V, w ∈ x ↔ w = a ∨ w = b)) ↔ z = kpairV a b := by
  rw [SetLike.ext_iff]; refine forall_congr' fun _ ↦ ?_; rw [mem_kpairV_raw]

/-- Collection of exact Kuratowski function graphs `f ⊆ A × B` representing functions `↥A → ↥B`,
cut out from `HasFefermanR3.exists_funs` via `sepV`. -/
@[expose]
noncomputable def funsV (A B : V) : V :=
  sepV (HasFefermanR3.exists_funs A B).choose fun f ↦
    ∃ g : ↥A → ↥B, ∀ z : V, z ∈ f ↔ ∃ a : ↥A, z = kpairV a.1 (g a).1

/-- Every function `g : ↥A → ↥B` is represented by a unique Kuratowski function graph in
`funsV A B`. -/
theorem existsUnique_graph_mem_funsV {A B : V} (g : ↥A → ↥B) :
    ∃! f : V, f ∈ funsV A B ∧ ∀ z : V, z ∈ f ↔ ∃ a : ↥A, z = kpairV a.1 (g a).1 := by
  let hSpec := (HasFefermanR3.exists_funs A B).choose_spec
  obtain ⟨f, hfF, hfg⟩ := hSpec.2 g
  have hiff : ∀ z : V, z ∈ f ↔ ∃ a : ↥A, z = kpairV a.1 (g a).1 := fun z ↦
    ⟨fun hz ↦ by
      obtain ⟨a, haA, b, _, hzp⟩ := hSpec.1 f hfF z hz
      exact ⟨⟨a, haA⟩, (isKpairPred_iff_eq_kpairV.mp hzp).trans
        (((hfg ⟨a, haA⟩ b).mp ⟨z, hz, hzp⟩) ▸ rfl)⟩,
     fun ⟨a, hz⟩ ↦ by
      obtain ⟨p, hpf, hp⟩ := (hfg a (g a).1).mpr rfl
      exact hz ▸ isKpairPred_iff_eq_kpairV.mp hp ▸ hpf⟩
  refine ⟨f, ⟨mem_sepV.mpr ⟨hfF, g, hiff⟩, hiff⟩, fun f' ⟨_, hiff'⟩ ↦ ?_⟩
  exact SetLike.ext fun z ↦ (hiff' z).trans (hiff z).symm

private theorem fun_eq_of_same_graph {A B : V} {f : V} {g₁ g₂ : ↥A → ↥B}
    (hg₁ : ∀ z : V, z ∈ f ↔ ∃ a : ↥A, z = kpairV a.1 (g₁ a).1)
    (hg₂ : ∀ z : V, z ∈ f ↔ ∃ a : ↥A, z = kpairV a.1 (g₂ a).1) : g₁ = g₂ := by
  funext a
  obtain ⟨a', ha'⟩ := (hg₂ _).mp ((hg₁ _).mpr ⟨a, rfl⟩)
  obtain ⟨haEq, hbEq⟩ := kpairV_inj.mp ha'
  obtain rfl : a = a' := Subtype.ext haEq
  exact Subtype.ext hbEq

/-- Canonical bijection `↥(funsV A B) ≃ (↥A → ↥B)` between internal function graphs in `funsV A B`
and functions `↥A → ↥B`. -/
noncomputable def funsVEquiv (A B : V) : ↥(funsV A B) ≃ (↥A → ↥B) where
  toFun f := (mem_sepV.mp f.2).2.choose
  invFun g :=
    let hex := existsUnique_graph_mem_funsV g
    ⟨hex.choose, hex.choose_spec.1.1⟩
  left_inv f := by
    let g := (mem_sepV.mp f.2).2.choose
    let hex := existsUnique_graph_mem_funsV g
    exact Subtype.ext (hex.unique hex.choose_spec.1 ⟨f.2, (mem_sepV.mp f.2).2.choose_spec⟩)
  right_inv g := by
    let hex := existsUnique_graph_mem_funsV g
    exact fun_eq_of_same_graph (mem_sepV.mp hex.choose_spec.1.1).2.choose_spec hex.choose_spec.1.2

/-- Complete internal reflexive directed graph `expK2InternalRGraph C` whose vertices are internal
function graphs `funsV C.objs (twoObjV V)` and whose directed edges are all ordered pairs of
vertices `prodV verts verts`. -/
@[expose]
noncomputable def expK2InternalRGraph (C : InternalCat V) : InternalRGraph V where
  verts := funsV C.objs (twoObjV V)
  edges := prodV (funsV C.objs (twoObjV V)) (funsV C.objs (twoObjV V))
  src e := (prodVEquiv _ _ e).1
  tgt e := (prodVEquiv _ _ e).2
  loop v := (prodVEquiv _ _).symm (v, v)
  src_loop _ := by simp
  tgt_loop _ := by simp

/-- Canonical bijection `↥(expK2InternalRGraph C).verts ≃ (C ⟶ chaoticK2InternalCat V)` identifying
vertices of `expK2InternalRGraph C` with internal functors from `C` into `chaoticK2InternalCat V`.
-/
noncomputable def expK2VertEquiv (C : InternalCat V) :
    ↥(expK2InternalRGraph C).verts ≃ (C ⟶ chaoticK2InternalCat V) :=
  (funsVEquiv C.objs (twoObjV V)).trans (homChaoticK2Equiv C).symm

/-- The realization in `RGraph.{u}` of `expK2InternalRGraph C` is a complete rgraph. -/
theorem isComplete_expK2InternalRGraph (C : InternalCat V) :
    IsComplete (InternalRGraph.toReflQuivFunctor.obj (expK2InternalRGraph C)) := by
  rw [isComplete_def]; intro u v
  let ePair := prodVEquiv (funsV C.objs (twoObjV V)) (funsV C.objs (twoObjV V))
  exact ⟨{
    default := ⟨ePair.symm (u.val, v.val),
      congrArg Prod.fst (ePair.apply_symm_apply (u.val, v.val)),
      congrArg Prod.snd (ePair.apply_symm_apply (u.val, v.val))⟩
    uniq := fun φ ↦ Subtype.ext <| ePair.injective <| by
      rw [Equiv.apply_symm_apply]; exact Prod.ext φ.2.1 φ.2.2 }⟩

end InternalSubAndExpRGraph

/-! ### 4. Derivation of the Contradiction and Inconsistency of `(R1)`–`(R3)` -/

section InconsistencyProof

variable {V : Type u} [SetLike V V]
variable {CatUniv : Type u₂} [Category.{v₂} CatUniv]
variable (realizeCat : InternalCat V ⥤ CatUniv) [realizeCat.Full] [realizeCat.Faithful]
variable [HasFefermanR1 V CatUniv realizeCat] [HasFefermanR2 CatUniv] [HasFefermanR3 V]

/-- Under `(R1)`, `(R3)`, and full/faithful `realizeCat`, the realization
`realizeCat.obj (terminalInternalCat V)` is a terminal object in `CatUniv`. -/
noncomputable def isTerminalRealizeTerminalInternalCat :
    Limits.IsTerminal (realizeCat.obj (terminalInternalCat V)) := by
  refine Limits.IsTerminal.ofUniqueHom
    (fun X ↦
      let hX := HasFefermanR1.essSurj_realizeCat (V := V) (realizeCat := realizeCat) X
      hX.choose_spec.some.inv ≫ realizeCat.map (toTerminalInternalCat hX.choose))
    (fun X m ↦ ?_)
  let hX := HasFefermanR1.essSurj_realizeCat (V := V) (realizeCat := realizeCat) X
  let e : realizeCat.obj hX.choose ≅ X := hX.choose_spec.some
  rw [← Iso.cancel_iso_hom_left e, Iso.hom_inv_id_assoc]
  have hpre : realizeCat.preimage (e.hom ≫ m) = toTerminalInternalCat hX.choose :=
    Subsingleton.elim _ _
  simpa using congrArg realizeCat.map hpre

/-- Under `(R1)`, `(R3)`, and full/faithful `realizeCat`, `realizeCat` maps `prodInternalCat C D`
to a categorical binary product of `realizeCat.obj C` and `realizeCat.obj D` in `CatUniv`. -/
noncomputable def isLimitRealizeProdInternalCatFan (C D : InternalCat V) :
    Limits.IsLimit
      (Limits.BinaryFan.mk (realizeCat.map (prodInternalCatFst C D))
        (realizeCat.map (prodInternalCatSnd C D))) := by
  refine Limits.BinaryFan.isLimitMk
    (fun s ↦
      let hX := HasFefermanR1.essSurj_realizeCat (V := V) (realizeCat := realizeCat) s.pt
      let e : realizeCat.obj hX.choose ≅ s.pt := hX.choose_spec.some
      e.inv ≫ realizeCat.map
        (prodInternalCatLift (realizeCat.preimage (e.hom ≫ s.fst))
          (realizeCat.preimage (e.hom ≫ s.snd))))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · dsimp; rw [Category.assoc, ← realizeCat.map_comp, prodInternalCatLift_fst,
      realizeCat.map_preimage, Iso.inv_hom_id_assoc]
  · dsimp; rw [Category.assoc, ← realizeCat.map_comp, prodInternalCatLift_snd,
      realizeCat.map_preimage, Iso.inv_hom_id_assoc]
  · let hX := HasFefermanR1.essSurj_realizeCat (V := V) (realizeCat := realizeCat) s.pt
    let e : realizeCat.obj hX.choose ≅ s.pt := hX.choose_spec.some
    dsimp; rw [← Iso.cancel_iso_hom_left e, Iso.hom_inv_id_assoc]
    have hEq : realizeCat.preimage (e.hom ≫ m) =
        prodInternalCatLift (realizeCat.preimage (e.hom ≫ s.fst))
          (realizeCat.preimage (e.hom ≫ s.snd)) := by
      refine prodInternalCat_hom_ext ?_ ?_ <;> apply realizeCat.map_injective
      · rw [realizeCat.map_comp, realizeCat.map_preimage, Category.assoc, hm₁,
          prodInternalCatLift_fst, realizeCat.map_preimage]
      · rw [realizeCat.map_comp, realizeCat.map_preimage, Category.assoc, hm₂,
          prodInternalCatLift_snd, realizeCat.map_preimage]
    simpa using congrArg realizeCat.map hEq

/-- Canonical isomorphism `realizeCat.obj (prodInternalCat C D) ≅
Limits.prod (realizeCat.obj C) (realizeCat.obj D)` in `CatUniv`. -/
noncomputable def realizeProdInternalCatIso (C D : InternalCat V) :
    realizeCat.obj (prodInternalCat C D) ≅
      Limits.prod (realizeCat.obj C) (realizeCat.obj D) where
  hom := Limits.prod.lift (realizeCat.map (prodInternalCatFst C D))
    (realizeCat.map (prodInternalCatSnd C D))
  inv := (isLimitRealizeProdInternalCatFan realizeCat C D).lift
    (Limits.BinaryFan.mk Limits.prod.fst Limits.prod.snd)
  hom_inv_id := by
    let hLim := isLimitRealizeProdInternalCatFan realizeCat C D
    refine hLim.hom_ext fun ⟨j⟩ ↦ ?_
    cases j
    · rw [Category.assoc, hLim.fac, Category.id_comp]; exact Limits.prod.lift_fst _ _
    · rw [Category.assoc, hLim.fac, Category.id_comp]; exact Limits.prod.lift_snd _ _
  inv_hom_id := by
    let hLim := isLimitRealizeProdInternalCatFan realizeCat C D
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.prod.lift_fst, Category.id_comp]
      exact hLim.fac (Limits.BinaryFan.mk Limits.prod.fst Limits.prod.snd) ⟨WalkingPair.left⟩
    · rw [Category.assoc, Limits.prod.lift_snd, Category.id_comp]
      exact hLim.fac (Limits.BinaryFan.mk Limits.prod.fst Limits.prod.snd) ⟨WalkingPair.right⟩

private theorem realizeProdInternalCatIso_hom_fst (C D : InternalCat V) :
    (realizeProdInternalCatIso realizeCat C D).hom ≫ Limits.prod.fst =
      realizeCat.map (prodInternalCatFst C D) := Limits.prod.lift_fst _ _

private theorem realizeProdInternalCatIso_hom_snd (C D : InternalCat V) :
    (realizeProdInternalCatIso realizeCat C D).hom ≫ Limits.prod.snd =
      realizeCat.map (prodInternalCatSnd C D) := Limits.prod.lift_snd _ _

/-- No global element `b : ⊤_ CatUniv ⟶ realizeCat.obj (chaoticK2InternalCat V)` in `CatUniv` is
fixed by `realizeCat.map (swapChaoticK2 V)`. -/
theorem swapChaoticK2_no_fixed_globalElement :
    ∀ b : ⊤_ CatUniv ⟶ realizeCat.obj (chaoticK2InternalCat V),
      b ≫ realizeCat.map (swapChaoticK2 V) ≠ b := by
  intro b hb
  let eTerm : realizeCat.obj (terminalInternalCat V) ≅ ⊤_ CatUniv :=
    (isTerminalRealizeTerminalInternalCat realizeCat).uniqueUpToIso Limits.terminalIsTerminal
  apply swapChaoticK2_no_fixed_internalGlobal (realizeCat.preimage (eTerm.hom ≫ b))
  apply realizeCat.map_injective
  rw [realizeCat.map_comp, realizeCat.map_preimage, Category.assoc, hb]

/-- Chosen internal category in `V` representing `InternalRGraph V` via `HasFefermanR1`. -/
noncomputable def rgraphInternalCat : InternalCat V :=
  (HasFefermanR1.exists_rgraphCat (V := V) (CatUniv := CatUniv) (realizeCat := realizeCat)).choose

/-- Categorical equivalence `InternalRGraph V ≌ InternalCat.Obj (rgraphInternalCat realizeCat)`
supplied by `HasFefermanR1`. -/
noncomputable def rgraphInternalCatEquiv :
    InternalRGraph V ≌ InternalCat.Obj (rgraphInternalCat realizeCat) :=
  (HasFefermanR1.exists_rgraphCat (V := V) (CatUniv := CatUniv)
    (realizeCat := realizeCat)).choose_spec.some

/-- Realized object $U$ in `CatUniv` representing the category of all reflexive directed graphs. -/
@[expose]
noncomputable def univRGraphObj : CatUniv := realizeCat.obj (rgraphInternalCat realizeCat)

/-- Realized chaotic two-object category $K_2$ in `CatUniv`. -/
@[expose]
noncomputable def chaoticK2Obj : CatUniv := realizeCat.obj (chaoticK2InternalCat V)

/-- Exponential object $K_2^U$ in `CatUniv` formed via `HasFefermanR2`. -/
@[expose]
noncomputable def expChaoticK2Obj : CatUniv :=
  ((Limits.prod.functor.obj (univRGraphObj realizeCat)).rightAdjoint).obj (chaoticK2Obj realizeCat)

/-- Step 1 of the unlimited category-theory contradiction: by Lawvere's diagonal theorem applied to
`realizeCat.map (swapChaoticK2 V)`, no morphism `F : univRGraphObj ⟶ expChaoticK2Obj` in `CatUniv`
is onto for global elements. -/
theorem feferman_step1_not_exists_onto :
    ¬ ∃ F : univRGraphObj realizeCat ⟶ expChaoticK2Obj realizeCat, IsOntoForGlobalElements F :=
  lawvere_no_onto_global_elements_of_isLeftAdjoint_prod
    ⟨realizeCat.map (swapChaoticK2 V), swapChaoticK2_no_fixed_globalElement realizeCat⟩
    (univRGraphObj realizeCat)

/-- Step 2 of the unlimited category-theory contradiction: realizing closed-initial-segment
tournaments of `expK2InternalRGraph (rgraphInternalCat realizeCat)` via `subInternalRGraph`,
encoding them injectively into objects of `rgraphInternalCat realizeCat` via
`rgraphInternalCatEquiv`, and currying the resulting two-variable evaluation functor produces a
morphism `F : univRGraphObj ⟶ expChaoticK2Obj` in `CatUniv` that is onto for global elements. -/
theorem feferman_step2_exists_onto :
    ∃ F : univRGraphObj realizeCat ⟶ expChaoticK2Obj realizeCat, IsOntoForGlobalElements F := by
  classical
  let R_cat : InternalCat V := rgraphInternalCat realizeCat
  let equivRG : InternalRGraph V ≌ InternalCat.Obj R_cat := rgraphInternalCatEquiv realizeCat
  let K_int : InternalRGraph V := expK2InternalRGraph R_cat
  have hK : IsComplete (InternalRGraph.toReflQuivFunctor.obj K_int) :=
    isComplete_expK2InternalRGraph R_cat
  let Q_int : ↥K_int.verts → InternalRGraph V := fun v ↦
    subInternalRGraph K_int (closedInitialTournament hK ⟨v⟩)
  have hQ_not_iso : ∀ {v₁ v₂ : ↥K_int.verts}, v₁ ≠ v₂ → IsEmpty (Q_int v₁ ≅ Q_int v₂) := by
    intro v₁ v₂ hv
    refine ⟨fun isoInt ↦ ?_⟩
    have hvVertex : (⟨v₁⟩ : InternalRGraph.Vertex K_int) ≠ ⟨v₂⟩ :=
      fun h ↦ hv (congrArg InternalRGraph.Vertex.val h)
    exact (closedInitialTournament_not_iso hK hvVertex).false
      ((subInternalRGraphIso K_int (closedInitialTournament hK ⟨v₁⟩)).symm ≪≫
        InternalRGraph.toReflQuivFunctor.mapIso isoInt ≪≫
        subInternalRGraphIso K_int (closedInitialTournament hK ⟨v₂⟩))
  let encodeVert : ↥K_int.verts → ↥R_cat.objs := fun v ↦ (equivRG.functor.obj (Q_int v)).val
  have hencode_inj : Function.Injective encodeVert := fun v₁ v₂ heq ↦ by
    by_contra hne
    exact (hQ_not_iso hne).false (equivRG.functor.preimageIso (eqToIso (InternalCat.Obj.ext heq)))
  let J_fun : (R_cat ⟶ chaoticK2InternalCat V) → ↥R_cat.objs :=
    fun y ↦ encodeVert ((expK2VertEquiv R_cat).symm y)
  have hJ_inj : Function.Injective J_fun := hencode_inj.comp (expK2VertEquiv R_cat).symm.injective
  let Φ_int : prodInternalCat R_cat R_cat ⟶ chaoticK2InternalCat V :=
    (homChaoticK2Equiv (prodInternalCat R_cat R_cat)).symm fun p ↦
      let zx := prodVEquiv R_cat.objs R_cat.objs p
      if hx : ∃ y : R_cat ⟶ chaoticK2InternalCat V, zx.2 = J_fun y then
        homChaoticK2Equiv R_cat hx.choose zx.1
      else k2ZeroObj V
  let U_cat : CatUniv := realizeCat.obj R_cat
  let B_cat : CatUniv := realizeCat.obj (chaoticK2InternalCat V)
  let Exp_cat : CatUniv := ((Limits.prod.functor.obj U_cat).rightAdjoint).obj B_cat
  let eProd : realizeCat.obj (prodInternalCat R_cat R_cat) ≅ Limits.prod U_cat U_cat :=
    realizeProdInternalCatIso realizeCat R_cat R_cat
  let uF : Limits.prod U_cat U_cat ⟶ B_cat := eProd.inv ≫ realizeCat.map Φ_int
  let adj : Limits.prod.functor.obj U_cat ⊣ (Limits.prod.functor.obj U_cat).rightAdjoint :=
    Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj U_cat)
  let F : U_cat ⟶ Exp_cat := adj.homEquiv U_cat B_cat uF
  refine ⟨F, (isOntoForGlobalElements_def F).mpr fun (g : ⊤_ CatUniv ⟶ Exp_cat) ↦ ?_⟩
  let ug : Limits.prod U_cat (⊤_ CatUniv) ⟶ B_cat := (adj.homEquiv (⊤_ CatUniv) B_cat).symm g
  let p₁ : Limits.prod U_cat (⊤_ CatUniv) ⟶ U_cat := Limits.prod.fst
  let q₁ : U_cat ⟶ Limits.prod U_cat (⊤_ CatUniv) :=
    Limits.prod.lift (𝟙 U_cat) (Limits.terminal.from U_cat)
  have hp₁q₁ : p₁ ≫ q₁ = 𝟙 (Limits.prod U_cat (⊤_ CatUniv)) :=
    Limits.prod.hom_ext (by simp [p₁, q₁]) (Limits.terminal.hom_ext _ _)
  let y : R_cat ⟶ chaoticK2InternalCat V := realizeCat.preimage (q₁ ≫ ug)
  let x₀ : ↥R_cat.objs := J_fun y
  let hTermR : Limits.IsTerminal (realizeCat.obj (terminalInternalCat V)) :=
    isTerminalRealizeTerminalInternalCat realizeCat
  let eTerm : realizeCat.obj (terminalInternalCat V) ≅ ⊤_ CatUniv :=
    hTermR.uniqueUpToIso Limits.terminalIsTerminal
  let x_glob : ⊤_ CatUniv ⟶ U_cat := eTerm.inv ≫ realizeCat.map (globalElemInternalCat x₀)
  refine ⟨x_glob, (adj.homEquiv (⊤_ CatUniv) B_cat).symm.injective ?_⟩
  have hnat : (adj.homEquiv (⊤_ CatUniv) B_cat).symm (x_glob ≫ F) =
      Limits.prod.map (𝟙 U_cat) x_glob ≫ uF :=
    (adj.homEquiv_naturality_left_symm x_glob F).trans
      (congrArg ((Limits.prod.functor.obj U_cat).map x_glob ≫ ·)
        ((adj.homEquiv U_cat B_cat).symm_apply_apply uF))
  have hconst : Limits.terminal.from U_cat ≫ x_glob =
      realizeCat.map (constInternalCat R_cat x₀) := by
    have hTermEq : Limits.terminal.from U_cat ≫ eTerm.inv =
        realizeCat.map (toTerminalInternalCat R_cat) := hTermR.hom_ext _ _
    change Limits.terminal.from U_cat ≫ eTerm.inv ≫ realizeCat.map (globalElemInternalCat x₀) =
      realizeCat.map (toTerminalInternalCat R_cat ≫ globalElemInternalCat x₀)
    rw [← Category.assoc, hTermEq, ← realizeCat.map_comp]
  have hliftEq : Limits.prod.lift (𝟙 U_cat) (realizeCat.map (constInternalCat R_cat x₀)) =
      realizeCat.map (prodInternalCatLift (𝟙 R_cat) (constInternalCat R_cat x₀)) ≫ eProd.hom := by
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Limits.prod.lift_fst, Category.assoc, realizeProdInternalCatIso_hom_fst,
        ← realizeCat.map_comp, prodInternalCatLift_fst, realizeCat.map_id]
    · rw [Limits.prod.lift_snd, Category.assoc, realizeProdInternalCatIso_hom_snd,
        ← realizeCat.map_comp, prodInternalCatLift_snd]
  have hΦeval : prodInternalCatLift (𝟙 R_cat) (constInternalCat R_cat x₀) ≫ Φ_int = y := by
    apply (homChaoticK2Equiv R_cat).injective; funext z
    let p₀ : ↥(prodInternalCat R_cat R_cat).objs :=
      (prodInternalCatLift (𝟙 R_cat) (constInternalCat R_cat x₀)).mapObj z
    have hp₀ : prodVEquiv R_cat.objs R_cat.objs p₀ = (z, x₀) :=
      (prodVEquiv R_cat.objs R_cat.objs).apply_symm_apply (z, x₀)
    change (let zx := prodVEquiv R_cat.objs R_cat.objs p₀
      if hx : ∃ y : R_cat ⟶ chaoticK2InternalCat V, zx.2 = J_fun y then
        homChaoticK2Equiv R_cat hx.choose zx.1
      else k2ZeroObj V) = homChaoticK2Equiv R_cat y z
    rw [hp₀]; dsimp
    have hx : ∃ y' : R_cat ⟶ chaoticK2InternalCat V, x₀ = J_fun y' := ⟨y, rfl⟩
    exact (dite_eq_left hx).trans
      (congrFun (congrArg (homChaoticK2Equiv R_cat) (hJ_inj hx.choose_spec).symm) z)
  have hq : q₁ ≫ Limits.prod.map (𝟙 U_cat) x_glob ≫ uF = q₁ ≫ ug := by
    calc
      q₁ ≫ Limits.prod.map (𝟙 U_cat) x_glob ≫ uF
        = (q₁ ≫ Limits.prod.map (𝟙 U_cat) x_glob) ≫ uF := (Category.assoc _ _ _).symm
      _ = Limits.prod.lift (𝟙 U_cat) (Limits.terminal.from U_cat ≫ x_glob) ≫ uF := by simp [q₁]
      _ = Limits.prod.lift (𝟙 U_cat) (realizeCat.map (constInternalCat R_cat x₀)) ≫ uF := by
          rw [hconst]
      _ = (realizeCat.map (prodInternalCatLift (𝟙 R_cat) (constInternalCat R_cat x₀)) ≫
            eProd.hom) ≫ (eProd.inv ≫ realizeCat.map Φ_int) := congrArg (· ≫ uF) hliftEq
      _ = realizeCat.map (prodInternalCatLift (𝟙 R_cat) (constInternalCat R_cat x₀) ≫ Φ_int) := by
          rw [Category.assoc, Iso.hom_inv_id_assoc, ← realizeCat.map_comp]
      _ = realizeCat.map y := by rw [hΦeval]
      _ = q₁ ≫ ug := realizeCat.map_preimage (q₁ ≫ ug)
  refine hnat.trans ?_
  calc
    Limits.prod.map (𝟙 U_cat) x_glob ≫ uF
      = (p₁ ≫ q₁) ≫ Limits.prod.map (𝟙 U_cat) x_glob ≫ uF := by rw [hp₁q₁, Category.id_comp]
    _ = p₁ ≫ q₁ ≫ Limits.prod.map (𝟙 U_cat) x_glob ≫ uF := Category.assoc _ _ _
    _ = p₁ ≫ q₁ ≫ ug := by rw [hq]
    _ = (p₁ ≫ q₁) ≫ ug := (Category.assoc _ _ _).symm
    _ = ug := by rw [hp₁q₁, Category.id_comp]

/-- Explicit `¬ φ ∧ φ` contradiction derived from Feferman's requirements `(R1)`, `(R2)`, and
`(R3)`, where `φ` asserts the existence of a morphism `F : univRGraphObj ⟶ expChaoticK2Obj` in
`CatUniv` that is onto for global elements. -/
theorem feferman_contradiction :
    (¬ ∃ F : univRGraphObj realizeCat ⟶ expChaoticK2Obj realizeCat, IsOntoForGlobalElements F) ∧
      (∃ F : univRGraphObj realizeCat ⟶ expChaoticK2Obj realizeCat, IsOntoForGlobalElements F) :=
  ⟨feferman_step1_not_exists_onto realizeCat, feferman_step2_exists_onto realizeCat⟩

end InconsistencyProof

/-- Any axiomatic system of collections and categories equipped with a full and faithful
internal-category realization functor and simultaneously fulfilling Feferman's requirements `(R1)`,
`(R2)`, and `(R3)` is inconsistent (`False`). -/
theorem noUnlimitedCategoryTheory
    {V : Type u} [SetLike V V]
    {CatUniv : Type u₂} [Category.{v₂} CatUniv]
    (realizeCat : InternalCat V ⥤ CatUniv) [realizeCat.Full] [realizeCat.Faithful]
    [HasFefermanR1 V CatUniv realizeCat]
    [HasFefermanR2 CatUniv]
    [HasFefermanR3 V] :
    False := by
  obtain ⟨h₁, h₂⟩ := feferman_contradiction realizeCat
  exact h₁ h₂

/-- Standard small-category foundations `(ZFSet.{u}, Cat.{u + 1, u + 1}, InternalCat.toCatFunctor)`
cannot satisfy Feferman's unlimited category-formation requirement `(R1)`. -/
theorem not_hasFefermanR1_zfSet_cat :
    ¬ HasFefermanR1 ZFSet.{u} Cat.{u + 1, u + 1} InternalCat.toCatFunctor :=
  fun hR1 ↦ @noUnlimitedCategoryTheory ZFSet.{u} _ Cat.{u + 1, u + 1} _
    InternalCat.toCatFunctor _ _ hR1 instHasFefermanR2Cat instHasFefermanR3ZFSet

attribute [nolint defsWithUnderscore] UnitCollection.val chaoticK2InternalCat chaoticK2Obj
attribute [nolint defsWithUnderscore] constInternalCat defaultUnitInternalCat
attribute [nolint defsWithUnderscore] defaultUnitInternalRGraph expChaoticK2Obj expK2InternalRGraph
attribute [nolint defsWithUnderscore] expK2VertEquiv funsV funsVEquiv globalElemInternalCat
attribute [nolint defsWithUnderscore] homChaoticK2Equiv instSetLikeUnitCollection
attribute [nolint defsWithUnderscore] instUniqueDiscreteULiftUnitHom instUniqueElemUnitCollection
attribute [nolint defsWithUnderscore] instUniqueInternalCatUnitCollection
attribute [nolint defsWithUnderscore] instUniqueInternalFunctorUnitCollection
attribute [nolint defsWithUnderscore] instUniqueInternalRGraphHomUnitCollection
attribute [nolint defsWithUnderscore] instUniqueInternalRGraphUnitCollection
attribute [nolint defsWithUnderscore] instUniqueToTerminalInternalCat instUniqueUnitCollection
attribute [nolint defsWithUnderscore] isLimitProdInternalCatFan isLimitRealizeProdInternalCatFan
attribute [nolint defsWithUnderscore] isTerminalRealizeTerminalInternalCat
attribute [nolint defsWithUnderscore] isTerminalTerminalInternalCat k2OneObj k2ZeroObj
attribute [nolint defsWithUnderscore] prodInternalCat prodInternalCatFan prodInternalCatFst
attribute [nolint defsWithUnderscore] prodInternalCatLift prodInternalCatSnd prodVEquiv
attribute [nolint defsWithUnderscore] realizeProdInternalCatIso rgraphInternalCat
attribute [nolint defsWithUnderscore] rgraphInternalCatEquiv singletonZeroPt subInternalRGraph
attribute [nolint defsWithUnderscore] subInternalRGraphIso swapChaoticK2 swapTwoObj
attribute [nolint defsWithUnderscore] toTerminalInternalCat twoObjV unitCollectionPt unitRealizeCat
attribute [nolint defsWithUnderscore] univRGraphObj

end Papers.arxiv_2301_10952
