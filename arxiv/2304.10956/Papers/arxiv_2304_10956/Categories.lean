module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import PaperLib.Order.Frame.Regular
public import PaperLib.Topology.Order.Nachbin
public import Mathlib.Order.ScottContinuity.Complete
public import Mathlib.Topology.Order.Category.FrameAdjunction
public import Papers.arxiv_2304_10956.Appendix

/-!
# Auxiliary Topological and Order Categories, Ideal-Frame Functoriality, and Coherent Locales

Bundled order-theoretic, topological, and point-free categorical foundations for
`arXiv:2304.10956v1`:

1. **Compact ordered spaces and Priestley spaces (`CompOrd`, `PriestleyCat`)**:
   Nachbin compact ordered spaces ($\mathbf{CompOrd}$) and compact Priestley spaces
   ($\mathbf{Pries}$) with continuous monotone morphisms (`ContinuousOrderHom`), pointwise hom-poset
   order, and the full-and-faithful embedding `PriestleyCat.toCompOrd`.
2. **Scott-continuous morphisms and complete lattices (`ScottHom`, `CPos`)**:
   bundled Scott-continuous maps `ScottHom α β`, pointwise `CompleteLattice` structure when
   `β` is a complete lattice, and the category `CPos.{u}` ($\mathbf{CPos}$).
3. **Compact topological spaces and closed maps (`CompTop`, `CompTopClosed`)**:
   compact spaces ($\mathbf{CTop}$) and the wide subcategory $\mathbf{CTop}_c$ of continuous closed
   maps with faithful wide forgetful functor `CompTopClosed.toCompTop`.
4. **Ideal-frame functoriality, coherent locales, and points (`idealMapFrameHom`,
   `CoherentLocale`, `idlFunctor`,
   `idealPtOrderIsoModProp`)**:
   the generated-ideal frame homomorphism `idealMapFrameHom`, its injectivity and
   principal-ideal characterization, the category `CoherentLocale.{u}` ($\mathbf{CLoc}$)
   with full-and-faithful embedding into `Locale.{u}`, the faithful essentially surjective functor
   `idlFunctor : BddDistLat.{u}ᵒᵖ ⥤ CoherentLocale.{u}`, and the canonical order
   isomorphism `Locale.PT (Order.Ideal D) ≃o BoundedLatticeHom D Prop`.

## Main declarations

- `CompOrd`, `PriestleyCat`, `PriestleyCat.toCompOrd`
- `ScottHom`, `ScottHom.instCompleteLattice`, `CPos`,
  `CPos.Hom.instCompleteLattice`
- `CompTop`, `CompTop.toTop`, `CompTopClosed`, `CompTopClosed.toCompTop`
- `idealMapFrameHom`, `idealMapFrameHom_injective`,
  `Order.Ideal.exists_idealMapFrameHom_eq_iff`
- `CoherentLocale`, `CoherentLocale.toLocale`,
  `CoherentLocale.isoOfOrderIso`, `CoherentLocale.idlCompactIso`,
  `CoherentLocale.exists_iso_idlFunctor`, `idlFunctor`
- `idealPtOrderIsoModProp`

## Source correspondence

- `ultrposet.tex` (`arXiv:2304.10956v1`):
  - Section 2 (`\label{sec:basic}`, lines 196–198, 259–264): `CompOrd`, `ScottHom`,
    `CPos`.
  - Section 3 (`\label{sec:top}`, lines 370–371, 424–425): `CompTop`, `CompTopClosed`,
    `CompTopClosed.toCompTop`.
  - Sections 1, 4, 6, 8 (lines 53–64, 597–606, 818–838, 995–996): `idealMapFrameHom`,
    `idealMapFrameHom_injective`, `CoherentLocale`, `idlFunctor`,
    `CoherentLocale.exists_iso_idlFunctor`, `idealPtOrderIsoModProp`.
  - Section 7 (`\label{sec:sep}`, lines 947–959): `PriestleyCat`,
    `PriestleyCat.toCompOrd`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Opposite

namespace Papers.arxiv_2304_10956

universe u

/-! ### 1. Compact ordered spaces (`CompOrd`) and Priestley spaces (`PriestleyCat`) -/


/-- Bundled compact ordered spaces (Nachbin compact pospaces): compact Hausdorff spaces equipped
with a partial order that is closed in the product topology. -/
structure CompOrd : Type (u + 1) where
  /-- Construct a bundled compact ordered space from its underlying carrier and typeclasses. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying topology on `carrier`. -/
  [toTopologicalSpace : TopologicalSpace carrier]
  /-- The underlying partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- Compactness of `carrier`. -/
  [isCompact : CompactSpace carrier]
  /-- Hausdorff separation on `carrier`. -/
  [isT2 : T2Space carrier]
  /-- Closedness of the order relation in `carrier × carrier`. -/
  [isOrderClosed : OrderClosedTopology carrier]

namespace CompOrd
/-- Coercion from `CompOrd` to its underlying carrier type. -/
instance instCoeSort : CoeSort CompOrd.{u} (Type u) := ⟨CompOrd.carrier⟩
attribute [coe] CompOrd.carrier
/-- Topological space instance on a bundled compact ordered space. -/
instance instTopologicalSpace (X : CompOrd.{u}) : TopologicalSpace X := X.toTopologicalSpace
/-- Partial order instance on a bundled compact ordered space. -/
instance instPartialOrder (X : CompOrd.{u}) : PartialOrder X := X.toPartialOrder
/-- Compactness instance on a bundled compact ordered space. -/
instance instCompactSpace (X : CompOrd.{u}) : CompactSpace X := X.isCompact
/-- Hausdorff separation instance on a bundled compact ordered space. -/
instance instT2Space (X : CompOrd.{u}) : T2Space X := X.isT2
/-- Order-closed topology instance on a bundled compact ordered space. -/
instance instOrderClosedTopology (X : CompOrd.{u}) : OrderClosedTopology X := X.isOrderClosed
/-- Default bundled compact ordered space on `PUnit`. -/
instance instInhabited : Inhabited CompOrd.{u} := ⟨CompOrd.of PUnit⟩
/-- Underlying carrier of `CompOrd.of X` is `X`. -/
theorem coe_of (X : Type u) [TopologicalSpace X] [PartialOrder X] [CompactSpace X] [T2Space X]
    [OrderClosedTopology X] : (CompOrd.of X : Type u) = X := rfl
/-- Eta identity `CompOrd.of X = X` for bundled compact ordered spaces. -/
theorem of_carrier (X : CompOrd.{u}) : CompOrd.of X = X := rfl

/-- Morphisms between compact ordered spaces: bundled continuous monotone maps `X →Co Y`. -/
@[ext] structure Hom (X Y : CompOrd.{u}) : Type u where
  /-- Construct a morphism in `CompOrd` from a continuous monotone map. -/
  ofContinuousOrderHom ::
  /-- The underlying continuous monotone map `X →Co Y`. -/
  hom : X →Co Y

/-- Category structure on `CompOrd.{u}` with continuous monotone morphisms. -/
instance instCategory : Category CompOrd.{u} where
  Hom := Hom
  id X := ⟨ContinuousOrderHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Function-like coercion for morphisms in `CompOrd.{u}`. -/
instance Hom.instFunLike (X Y : CompOrd.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

/-- Morphisms in `CompOrd.{u}` are continuous monotone maps. -/
instance Hom.instContinuousOrderHomClass (X Y : CompOrd.{u}) :
    ContinuousOrderHomClass (X ⟶ Y) X Y where
  map_monotone f := f.hom.monotone'
  map_continuous f := f.hom.continuous_toFun

/-- Pointwise extensionality for morphisms in `CompOrd.{u}`. -/
@[ext] theorem ext {X Y : CompOrd.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

section OfHom
variable {X Y Z : Type u} [TopologicalSpace X] [PartialOrder X] [CompactSpace X] [T2Space X]
  [OrderClosedTopology X] [TopologicalSpace Y] [PartialOrder Y] [CompactSpace Y] [T2Space Y]
  [OrderClosedTopology Y] [TopologicalSpace Z] [PartialOrder Z] [CompactSpace Z] [T2Space Z]
  [OrderClosedTopology Z]

/-- Typecheck a `ContinuousOrderHom` as a morphism in `CompOrd.{u}`. -/
def ofHom (f : X →Co Y) : CompOrd.of X ⟶ CompOrd.of Y := ⟨f⟩
/-- Unfolding equation for `CompOrd.ofHom`. -/
theorem ofHom_def (f : X →Co Y) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma hom_ofHom (f : X →Co Y) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : X →Co Y) (g : Y →Co Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
@[simp, grind =] lemma ofHom_apply (f : X →Co Y) (x : X) : ofHom f x = f x := rfl
end OfHom

@[simp, grind =] lemma coe_hom {X Y : CompOrd.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : CompOrd.{u}) : (𝟙 X : X ⟶ X).hom = ContinuousOrderHom.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : CompOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma ofHom_hom {X Y : CompOrd.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp, grind =] lemma ofHom_id (X : Type u) [TopologicalSpace X] [PartialOrder X] [CompactSpace X]
    [T2Space X] [OrderClosedTopology X] : ofHom (ContinuousOrderHom.id X) = 𝟙 (CompOrd.of X) := rfl
@[simp, grind =] lemma id_apply (X : CompOrd.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : CompOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Pointwise partial order on `X ⟶ Y` in `CompOrd.{u}`, making `CompOrd` `Pos`-enriched. -/
instance Hom.instPartialOrder (X Y : CompOrd.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift (fun f : X ⟶ Y ↦ (f : X → Y)) DFunLike.coe_injective
/-- Pointwise characterization of the order on morphisms in `CompOrd.{u}`. -/
@[grind =] theorem Hom.le_iff {X Y : CompOrd.{u}} {f g : X ⟶ Y} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

/-- Construct an isomorphism in `CompOrd.{u}` from a bicontinuous order isomorphism. -/
def isoOfOrderIsoHomeo {X Y : CompOrd.{u}} (e : X ≃o Y) (hc : Continuous e)
    (hcs : Continuous e.symm) : X ≅ Y where
  hom := ⟨⟨(e : X →o Y), hc⟩⟩
  inv := ⟨⟨(e.symm : Y →o X), hcs⟩⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfOrderIsoHomeo_hom_apply {X Y : CompOrd.{u}} (e : X ≃o Y)
    (hc : Continuous e) (hcs : Continuous e.symm) (x : X) :
    (isoOfOrderIsoHomeo e hc hcs).hom x = e x := rfl
@[simp, grind =] lemma isoOfOrderIsoHomeo_inv_apply {X Y : CompOrd.{u}} (e : X ≃o Y)
    (hc : Continuous e) (hcs : Continuous e.symm) (y : Y) :
    (isoOfOrderIsoHomeo e hc hcs).inv y = e.symm y := rfl
end CompOrd

/-- Bundled compact Priestley spaces: compact partially ordered spaces satisfying the Priestley
clopen upper-set separation axiom. -/
structure PriestleyCat : Type (u + 1) where
  /-- Construct a bundled compact Priestley space from its underlying carrier and typeclasses. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying topology on `carrier`. -/
  [toTopologicalSpace : TopologicalSpace carrier]
  /-- The underlying partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- Compactness of `carrier`. -/
  [isCompact : CompactSpace carrier]
  /-- Priestley clopen upper-set separation on `carrier`. -/
  [isPriestley : PriestleySpace carrier]

namespace PriestleyCat
/-- Coercion from `PriestleyCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort PriestleyCat.{u} (Type u) := ⟨PriestleyCat.carrier⟩
attribute [coe] PriestleyCat.carrier
/-- Topological space instance on a bundled Priestley space. -/
instance instTopologicalSpace (X : PriestleyCat.{u}) : TopologicalSpace X := X.toTopologicalSpace
/-- Partial order instance on a bundled Priestley space. -/
instance instPartialOrder (X : PriestleyCat.{u}) : PartialOrder X := X.toPartialOrder
/-- Compactness instance on a bundled Priestley space. -/
instance instCompactSpace (X : PriestleyCat.{u}) : CompactSpace X := X.isCompact
/-- Priestley separation instance on a bundled Priestley space. -/
instance instPriestleySpace (X : PriestleyCat.{u}) : PriestleySpace X := X.isPriestley
/-- Default bundled Priestley space on `PUnit`. -/
instance instInhabited : Inhabited PriestleyCat.{u} := ⟨PriestleyCat.of PUnit⟩
/-- Underlying carrier of `PriestleyCat.of X` is `X`. -/
theorem coe_of (X : Type u) [TopologicalSpace X] [PartialOrder X] [CompactSpace X]
    [PriestleySpace X] : (PriestleyCat.of X : Type u) = X := rfl
/-- Eta identity `PriestleyCat.of X = X` for bundled Priestley spaces. -/
theorem of_carrier (X : PriestleyCat.{u}) : PriestleyCat.of X = X := rfl

/-- Morphisms between Priestley spaces: bundled continuous monotone maps `X →Co Y`. -/
@[ext] structure Hom (X Y : PriestleyCat.{u}) : Type u where
  /-- Construct a morphism in `PriestleyCat` from a continuous monotone map. -/
  ofContinuousOrderHom ::
  /-- The underlying continuous monotone map `X →Co Y`. -/
  hom : X →Co Y

/-- Category structure on `PriestleyCat.{u}` with continuous monotone morphisms. -/
instance instCategory : Category PriestleyCat.{u} where
  Hom := Hom
  id X := ⟨ContinuousOrderHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩

/-- Function-like coercion for morphisms in `PriestleyCat.{u}`. -/
instance Hom.instFunLike (X Y : PriestleyCat.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

/-- Morphisms in `PriestleyCat.{u}` are continuous monotone maps. -/
instance Hom.instContinuousOrderHomClass (X Y : PriestleyCat.{u}) :
    ContinuousOrderHomClass (X ⟶ Y) X Y where
  map_monotone f := f.hom.monotone'
  map_continuous f := f.hom.continuous_toFun

/-- Pointwise extensionality for morphisms in `PriestleyCat.{u}`. -/
@[ext] theorem ext {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

section OfHom
variable {X Y Z : Type u} [TopologicalSpace X] [PartialOrder X] [CompactSpace X] [PriestleySpace X]
  [TopologicalSpace Y] [PartialOrder Y] [CompactSpace Y] [PriestleySpace Y]
  [TopologicalSpace Z] [PartialOrder Z] [CompactSpace Z] [PriestleySpace Z]

/-- Typecheck a `ContinuousOrderHom` as a morphism in `PriestleyCat.{u}`. -/
def ofHom (f : X →Co Y) : PriestleyCat.of X ⟶ PriestleyCat.of Y := ⟨f⟩
/-- Unfolding equation for `PriestleyCat.ofHom`. -/
theorem ofHom_def (f : X →Co Y) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma hom_ofHom (f : X →Co Y) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : X →Co Y) (g : Y →Co Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
@[simp, grind =] lemma ofHom_apply (f : X →Co Y) (x : X) : ofHom f x = f x := rfl
end OfHom

@[simp, grind =] lemma coe_hom {X Y : PriestleyCat.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : PriestleyCat.{u}) :
    (𝟙 X : X ⟶ X).hom = ContinuousOrderHom.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : PriestleyCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma ofHom_hom {X Y : PriestleyCat.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp, grind =] lemma ofHom_id (X : Type u) [TopologicalSpace X] [PartialOrder X] [CompactSpace X]
    [PriestleySpace X] : ofHom (ContinuousOrderHom.id X) = 𝟙 (PriestleyCat.of X) := rfl
@[simp, grind =] lemma id_apply (X : PriestleyCat.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : PriestleyCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Pointwise partial order on `X ⟶ Y` in `PriestleyCat.{u}`. -/
instance Hom.instPartialOrder (X Y : PriestleyCat.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift (fun f : X ⟶ Y ↦ (f : X → Y)) DFunLike.coe_injective
/-- Pointwise characterization of the order on morphisms in `PriestleyCat.{u}`. -/
@[grind =] theorem Hom.le_iff {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} :
    f ≤ g ↔ ∀ x : X, f x ≤ g x := Iff.rfl

/-- Construct an isomorphism in `PriestleyCat.{u}` from a bicontinuous order isomorphism. -/
def isoOfOrderIsoHomeo {X Y : PriestleyCat.{u}} (e : X ≃o Y) (hc : Continuous e)
    (hcs : Continuous e.symm) : X ≅ Y where
  hom := ⟨⟨(e : X →o Y), hc⟩⟩
  inv := ⟨⟨(e.symm : Y →o X), hcs⟩⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfOrderIsoHomeo_hom_apply {X Y : PriestleyCat.{u}} (e : X ≃o Y)
    (hc : Continuous e) (hcs : Continuous e.symm) (x : X) :
    (isoOfOrderIsoHomeo e hc hcs).hom x = e x := rfl
@[simp, grind =] lemma isoOfOrderIsoHomeo_inv_apply {X Y : PriestleyCat.{u}} (e : X ≃o Y)
    (hc : Continuous e) (hcs : Continuous e.symm) (y : Y) :
    (isoOfOrderIsoHomeo e hc hcs).inv y = e.symm y := rfl

/-- Full-and-faithful forgetful functor embedding compact Priestley spaces `PriestleyCat.{u}`
into compact ordered spaces `CompOrd.{u}`. -/
def toCompOrd : PriestleyCat.{u} ⥤ CompOrd.{u} where
  obj X := CompOrd.of X
  map f := ⟨f.hom⟩
@[simp, grind =] lemma toCompOrd_obj (X : PriestleyCat.{u}) : toCompOrd.obj X = CompOrd.of X := rfl
@[simp, grind =] lemma toCompOrd_map_hom {X Y : PriestleyCat.{u}} (f : X ⟶ Y) :
    (toCompOrd.map f).hom = f.hom := rfl
/-- Pointwise evaluation of `PriestleyCat.toCompOrd` on a morphism. -/
@[grind =] lemma toCompOrd_map_apply {X Y : PriestleyCat.{u}} (f : X ⟶ Y) (x : X) :
    toCompOrd.map f x = f x := rfl
/-- `PriestleyCat.toCompOrd` preserves and reflects the pointwise order on morphisms. -/
@[simp, grind =] theorem toCompOrd_map_le_iff {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} :
    toCompOrd.map f ≤ toCompOrd.map g ↔ f ≤ g := Iff.rfl
/-- Bundled full-faithfulness witness for `PriestleyCat.toCompOrd`. -/
def fullyFaithfulToCompOrd : toCompOrd.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
/-- `PriestleyCat.toCompOrd` is a full functor. -/
instance instFullToCompOrd : toCompOrd.{u}.Full := fullyFaithfulToCompOrd.full
/-- `PriestleyCat.toCompOrd` is a faithful functor. -/
instance instFaithfulToCompOrd : toCompOrd.{u}.Faithful := fullyFaithfulToCompOrd.faithful
end PriestleyCat

/-! ### 2. Scott-continuous morphisms (`ScottHom`) and `CPos` -/

/-- Bundled Scott-continuous morphism between preorders: a function preserving least upper bounds
of all nonempty upward-directed subsets. -/
structure ScottHom (α β : Type*) [Preorder α] [Preorder β] where
  /-- The underlying function of a Scott-continuous morphism. -/
  toFun : α → β
  /-- Proof that `toFun` is Scott-continuous (`ScottContinuous toFun`). -/
  scottContinuous' : ScottContinuous toFun

namespace ScottHom
section Preorder
variable {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]

/-- Function-like coercion for `ScottHom α β`. -/
instance instFunLike : FunLike (ScottHom α β) α β where
  coe := ScottHom.toFun
  coe_injective f g h := by cases f; cases g; congr
/-- Every `ScottHom` is monotone (`OrderHomClass`), via `ScottContinuous.monotone`. -/
instance instOrderHomClass : OrderHomClass (ScottHom α β) α β where
  map_rel f _ _ hab := f.scottContinuous'.monotone hab
/-- Every `f : ScottHom α β` satisfies `ScottContinuous f`. -/
@[fun_prop] theorem scottContinuous (f : ScottHom α β) : ScottContinuous f := f.scottContinuous'
/-- Every `f : ScottHom α β` is monotone. -/
theorem monotone (f : ScottHom α β) : Monotone f := f.scottContinuous.monotone
@[simp, grind =] lemma toFun_eq_coe (f : ScottHom α β) : f.toFun = ⇑f := rfl
@[simp, grind =] lemma coe_mk (f : α → β) (hf : ScottContinuous f) : ⇑(mk f hf) = f := rfl
/-- Pointwise extensionality for `ScottHom`. -/
@[ext] theorem ext {f g : ScottHom α β} (h : ∀ a : α, f a = g a) : f = g := DFunLike.ext f g h
/-- Reinterpret a Scott-continuous morphism as a bundled `OrderHom`. -/
def toOrderHom (f : ScottHom α β) : α →o β := ⟨f, f.monotone⟩
/-- Unfolding equation for `ScottHom.toOrderHom`. -/
theorem toOrderHom_def (f : ScottHom α β) : f.toOrderHom = ⟨f, f.monotone⟩ := rfl
@[simp, grind =] lemma coe_toOrderHom (f : ScottHom α β) : ⇑f.toOrderHom = ⇑f := rfl

variable (α) in
/-- Identity map as a bundled `ScottHom`. -/
protected def id : ScottHom α α := ⟨_root_.id, ScottContinuous.id⟩
variable (α) in
/-- Unfolding equation for `ScottHom.id`. -/
theorem id_def : ScottHom.id α = ⟨_root_.id, ScottContinuous.id⟩ := rfl
/-- Default inhabitant of `ScottHom α α`. -/
instance instInhabited : Inhabited (ScottHom α α) := ⟨ScottHom.id α⟩
@[simp, norm_cast, grind =] lemma coe_id : ⇑(ScottHom.id α) = _root_.id := rfl
@[simp, grind =] lemma id_apply (a : α) : ScottHom.id α a = a := rfl

variable (α) in
/-- Constant function as a bundled `ScottHom`. -/
def const (b : β) : ScottHom α β := ⟨Function.const α b, ScottContinuous.const b⟩
variable (α) in
/-- Unfolding equation for `ScottHom.const`. -/
theorem const_def (b : β) : const α b = ⟨Function.const α b, ScottContinuous.const b⟩ := rfl
@[simp, grind =] lemma coe_const (b : β) : ⇑(const α b) = Function.const α b := rfl
@[simp, grind =] lemma const_apply (b : β) (a : α) : const α b a = b := rfl

/-- Composition of Scott-continuous morphisms as a bundled `ScottHom`. -/
def comp (g : ScottHom β γ) (f : ScottHom α β) : ScottHom α γ :=
  ⟨g ∘ f, f.scottContinuous.comp g.scottContinuous⟩
/-- Unfolding equation for `ScottHom.comp`. -/
theorem comp_def (g : ScottHom β γ) (f : ScottHom α β) :
    g.comp f = ⟨g ∘ f, f.scottContinuous.comp g.scottContinuous⟩ := rfl
@[simp, grind =] lemma coe_comp (g : ScottHom β γ) (f : ScottHom α β) : ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] lemma comp_apply (g : ScottHom β γ) (f : ScottHom α β) (a : α) :
    (g.comp f) a = g (f a) := rfl
@[simp] lemma comp_assoc (h : ScottHom γ δ) (g : ScottHom β γ) (f : ScottHom α β) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp] lemma comp_id (f : ScottHom α β) : f.comp (ScottHom.id α) = f := rfl
@[simp] lemma id_comp (f : ScottHom α β) : (ScottHom.id β).comp f = f := rfl

/-- Pointwise preorder on `ScottHom α β`. -/
instance instPreorder : Preorder (ScottHom α β) :=
  Preorder.lift (fun f : ScottHom α β ↦ (f : α → β))
/-- Pointwise characterization of `≤` on `ScottHom α β`. -/
@[grind =] theorem le_iff {f g : ScottHom α β} : f ≤ g ↔ ∀ a : α, f a ≤ g a := Iff.rfl

/-- Reinterpret an order isomorphism `α ≃o β` as a Scott-continuous morphism. -/
def ofOrderIso (e : α ≃o β) : ScottHom α β where
  toFun := e
  scottContinuous' _ _ _ _ ha :=
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.monotone (ha.1 hx),
      fun _ hb ↦ e.le_symm_apply.mp <|
        ha.2 fun _ hx ↦ e.le_symm_apply.mpr (hb (Set.mem_image_of_mem e hx))⟩
@[simp, grind =] lemma coe_ofOrderIso (e : α ≃o β) : ⇑(ofOrderIso e) = ⇑e := rfl
end Preorder

section PartialOrder
variable {α β : Type*} [Preorder α] [PartialOrder β]
/-- Pointwise partial order on `ScottHom α β`. -/
instance instPartialOrder : PartialOrder (ScottHom α β) :=
  PartialOrder.lift (fun f : ScottHom α β ↦ (f : α → β)) DFunLike.coe_injective
end PartialOrder

section PointwiseJoinsAndBounds
variable {α β : Type*} [Preorder α]
/-- Pointwise bottom Scott-continuous morphism when `β` has a bottom element. -/
instance instBot [Preorder β] [OrderBot β] : Bot (ScottHom α β) := ⟨const α ⊥⟩
@[simp, grind =] lemma coe_bot [Preorder β] [OrderBot β] : ⇑(⊥ : ScottHom α β) = ⊥ := rfl
@[simp, grind =] lemma bot_apply [Preorder β] [OrderBot β] (a : α) : (⊥ : ScottHom α β) a = ⊥ := rfl
/-- `OrderBot` structure on `ScottHom α β`. -/
instance instOrderBot [Preorder β] [OrderBot β] : OrderBot (ScottHom α β) where bot_le _ _ := bot_le
/-- Pointwise top Scott-continuous morphism when `β` has a top element. -/
instance instTop [Preorder β] [OrderTop β] : Top (ScottHom α β) := ⟨const α ⊤⟩
@[simp, grind =] lemma coe_top [Preorder β] [OrderTop β] : ⇑(⊤ : ScottHom α β) = ⊤ := rfl
@[simp, grind =] lemma top_apply [Preorder β] [OrderTop β] (a : α) : (⊤ : ScottHom α β) a = ⊤ := rfl
/-- `OrderTop` structure on `ScottHom α β`. -/
instance instOrderTop [Preorder β] [OrderTop β] : OrderTop (ScottHom α β) where le_top _ _ := le_top
/-- Pointwise binary join of Scott-continuous morphisms when `β` is a join-semilattice. -/
instance instMax [SemilatticeSup β] : Max (ScottHom α β) where
  max f g := ⟨fun a ↦ f a ⊔ g a, (f.scottContinuous.prodMk g.scottContinuous).comp .sup₂⟩
@[simp, grind =] lemma coe_sup [SemilatticeSup β] (f g : ScottHom α β) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl
@[simp, grind =] lemma sup_apply [SemilatticeSup β] (f g : ScottHom α β) (a : α) :
    (f ⊔ g) a = f a ⊔ g a := rfl
/-- Join-semilattice structure on `ScottHom α β` with pointwise binary joins. -/
instance instSemilatticeSup [SemilatticeSup β] : SemilatticeSup (ScottHom α β) :=
  DFunLike.coe_injective.semilatticeSup _ .rfl .rfl coe_sup
end PointwiseJoinsAndBounds

section CompleteLatticeCodomain
variable {α β : Type*} [Preorder α] [CompleteLattice β]
/-- Pointwise supremum `sSup` on `ScottHom α β` when `β` is a complete lattice. -/
instance instSupSet : SupSet (ScottHom α β) where
  sSup S :=
    ⟨fun a ↦ ⨆ f ∈ S, f a, fun _ hne hdir _ hu ↦
      ⟨by rintro _ ⟨x, hxd, rfl⟩; exact iSup₂_mono fun f _ ↦ f.monotone (hu.1 hxd),
        fun _ hb ↦ iSup₂_le fun f hfS ↦ (f.scottContinuous hne hdir hu).2 <| by
          rintro _ ⟨x, hxd, rfl⟩
          exact (le_iSup₂ (f := fun (g : ScottHom α β) (_ : g ∈ S) ↦ g x) f hfS).trans
            (hb ⟨x, hxd, rfl⟩)⟩⟩
@[simp, grind =] lemma sSup_apply (S : Set (ScottHom α β)) (a : α) : sSup S a = ⨆ f ∈ S, f a := rfl
/-- Complete lattice structure on `ScottHom α β` when `β` is a complete lattice, with
pointwise joins (`sSup`, `⊔`, `⊥`) and pointwise `⊤`. -/
instance instCompleteLattice : CompleteLattice (ScottHom α β) where
  __ := instSemilatticeSup
  __ := instOrderBot
  __ := instOrderTop
  __ := completeLatticeOfSup (ScottHom α β) fun S ↦
    ⟨fun f hf a ↦ le_iSup₂ (f := fun (g : ScottHom α β) (_ : g ∈ S) ↦ g a) f hf,
      fun _ hg a ↦ iSup₂_le fun _ hf ↦ hg hf a⟩
@[simp, grind =] lemma iSup_apply {ι : Sort*} (f : ι → ScottHom α β) (a : α) :
    (⨆ i, f i) a = ⨆ i, f i a := by rw [iSup, sSup_apply, iSup_range]
end CompleteLatticeCodomain

section CompleteLatticeBoth
variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]
/-- On complete lattices, a `ScottHom` commutes with `sSup` of nonempty upward-directed sets. -/
theorem map_sSup_of_directedOn (f : ScottHom α β) {d : Set α} (hne : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) : f (sSup d) = sSup (f '' d) :=
  f.scottContinuous.map_sSup hne hdir
/-- Construct an `ScottHom` between complete lattices from directed `sSup` preservation. -/
def ofMapDirectedSup (f : α → β)
    (hf : ∀ ⦃d : Set α⦄, d.Nonempty → DirectedOn (· ≤ ·) d → f (sSup d) = sSup (f '' d)) :
    ScottHom α β := ⟨f, ScottContinuous.of_map_sSup hf⟩
/-- Unfolding equation for `ScottHom.ofMapDirectedSup`. -/
theorem ofMapDirectedSup_def (f : α → β)
    (hf : ∀ ⦃d : Set α⦄, d.Nonempty → DirectedOn (· ≤ ·) d → f (sSup d) = sSup (f '' d)) :
    ofMapDirectedSup f hf = ⟨f, ScottContinuous.of_map_sSup hf⟩ := rfl
@[simp, grind =] lemma coe_ofMapDirectedSup (f : α → β)
    (hf : ∀ ⦃d : Set α⦄, d.Nonempty → DirectedOn (· ≤ ·) d → f (sSup d) = sSup (f '' d)) :
    ⇑(ofMapDirectedSup f hf) = f := rfl
end CompleteLatticeBoth
end ScottHom

/-- Bundled category $\mathbf{CPos}$ of complete lattices with Scott-continuous morphisms. -/
structure CPos : Type (u + 1) where
  /-- Construct a bundled object of `CPos` from a complete lattice. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The complete lattice structure on `carrier`. -/
  [str : CompleteLattice carrier]

namespace CPos
/-- Coercion from `CPos` to its underlying carrier type. -/
instance instCoeSort : CoeSort CPos.{u} (Type u) := ⟨CPos.carrier⟩
attribute [coe] CPos.carrier
/-- Complete lattice instance on an object of `CPos`. -/
instance instCompleteLattice (X : CPos.{u}) : CompleteLattice X := X.str
/-- Default object of `CPos` on `PUnit`. -/
instance instInhabited : Inhabited CPos.{u} := ⟨CPos.of PUnit⟩
/-- Underlying carrier of `CPos.of X` is `X`. -/
theorem coe_of (X : Type u) [CompleteLattice X] : (CPos.of X : Type u) = X := rfl
/-- Eta identity `CPos.of X = X` for bundled objects of `CPos`. -/
theorem of_carrier (X : CPos.{u}) : CPos.of X = X := rfl

/-- Morphisms in `CPos.{u}`: bundled Scott-continuous maps `ScottHom X Y`. -/
@[ext] structure Hom (X Y : CPos.{u}) : Type u where
  /-- Construct a morphism in `CPos` from a `ScottHom`. -/
  ofScottHom ::
  /-- The underlying `ScottHom X Y`. -/
  hom : ScottHom X Y

/-- Category structure on `CPos.{u}` with Scott-continuous morphisms. -/
instance instCategory : Category CPos.{u} where
  Hom := Hom
  id X := ⟨ScottHom.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩
/-- Function-like coercion for morphisms in `CPos.{u}`. -/
instance Hom.instFunLike (X Y : CPos.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
/-- Morphisms in `CPos.{u}` are monotone (`OrderHomClass`). -/
instance Hom.instOrderHomClass (X Y : CPos.{u}) : OrderHomClass (X ⟶ Y) X Y where
  map_rel f _ _ hab := f.hom.monotone hab
/-- Every morphism `f : X ⟶ Y` in `CPos.{u}` is Scott-continuous. -/
@[fun_prop] theorem Hom.scottContinuous {X Y : CPos.{u}} (f : X ⟶ Y) : ScottContinuous f :=
  f.hom.scottContinuous
/-- Pointwise extensionality for morphisms in `CPos.{u}`. -/
@[ext] theorem ext {X Y : CPos.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

section OfHom
variable {X Y Z : Type u} [CompleteLattice X] [CompleteLattice Y] [CompleteLattice Z]
/-- Typecheck an `ScottHom` as a morphism in `CPos.{u}`. -/
def ofHom (f : ScottHom X Y) : CPos.of X ⟶ CPos.of Y := ⟨f⟩
/-- Unfolding equation for `CPos.ofHom`. -/
theorem ofHom_def (f : ScottHom X Y) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma hom_ofHom (f : ScottHom X Y) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : ScottHom X Y) (g : ScottHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
@[simp, grind =] lemma ofHom_apply (f : ScottHom X Y) (x : X) : ofHom f x = f x := rfl
end OfHom

@[simp, grind =] lemma coe_hom {X Y : CPos.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : CPos.{u}) : (𝟙 X : X ⟶ X).hom = ScottHom.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : CPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma ofHom_hom {X Y : CPos.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp, grind =] lemma ofHom_id (X : Type u) [CompleteLattice X] :
    ofHom (ScottHom.id X) = 𝟙 (CPos.of X) := rfl
@[simp, grind =] lemma id_apply (X : CPos.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : CPos.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Pointwise partial order on morphisms `X ⟶ Y` in `CPos.{u}`. -/
instance Hom.instPartialOrder (X Y : CPos.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift (fun f : X ⟶ Y ↦ (f : X → Y)) DFunLike.coe_injective
/-- Pointwise binary join on morphisms `X ⟶ Y` in `CPos.{u}`. -/
instance Hom.instMax (X Y : CPos.{u}) : Max (X ⟶ Y) := ⟨fun f g ↦ ⟨f.hom ⊔ g.hom⟩⟩
/-- Join-semilattice structure on `X ⟶ Y` in `CPos.{u}`. -/
instance Hom.instSemilatticeSup (X Y : CPos.{u}) : SemilatticeSup (X ⟶ Y) :=
  DFunLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl
/-- Bottom morphism on `X ⟶ Y` in `CPos.{u}`. -/
instance Hom.instOrderBot (X Y : CPos.{u}) : OrderBot (X ⟶ Y) where bot := ⟨⊥⟩; bot_le _ _ := bot_le
/-- Top morphism on `X ⟶ Y` in `CPos.{u}`. -/
instance Hom.instOrderTop (X Y : CPos.{u}) : OrderTop (X ⟶ Y) where top := ⟨⊤⟩; le_top _ _ := le_top
/-- Pointwise supremum `sSup` on `X ⟶ Y` in `CPos.{u}`. -/
instance Hom.instSupSet (X Y : CPos.{u}) : SupSet (X ⟶ Y) where
  sSup S := ⟨sSup ((Hom.hom : (X ⟶ Y) → ScottHom X Y) '' S)⟩
/-- Complete lattice structure on `X ⟶ Y` in `CPos.{u}`, with joins (`sSup`, `⊔`, `⊥`) and
`⊤` computed pointwise in `Y`. -/
instance Hom.instCompleteLattice (X Y : CPos.{u}) : CompleteLattice (X ⟶ Y) where
  __ := Hom.instSemilatticeSup X Y
  __ := Hom.instOrderBot X Y
  __ := Hom.instOrderTop X Y
  __ := completeLatticeOfSup (X ⟶ Y) fun S ↦
    ⟨fun f hf x ↦ (le_sSup (s := (Hom.hom : (X ⟶ Y) → ScottHom X Y) '' S) ⟨f, hf, rfl⟩) x,
     fun _ hg x ↦ by
      change sSup ((Hom.hom : (X ⟶ Y) → ScottHom X Y) '' S) x ≤ _
      rw [ScottHom.sSup_apply]; exact iSup₂_le <| by rintro _ ⟨f, hf, rfl⟩; exact hg hf x⟩

/-- Pointwise characterization of `≤` on morphisms in `CPos.{u}`. -/
@[grind =] theorem Hom.le_iff {X Y : CPos.{u}} {f g : X ⟶ Y} : f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl
@[simp, grind =] lemma Hom.hom_bot (X Y : CPos.{u}) : (⊥ : X ⟶ Y).hom = ⊥ := rfl
@[simp, grind =] lemma Hom.hom_top (X Y : CPos.{u}) : (⊤ : X ⟶ Y).hom = ⊤ := rfl
@[simp, grind =] lemma Hom.hom_sup {X Y : CPos.{u}} (f g : X ⟶ Y) :
    (f ⊔ g).hom = f.hom ⊔ g.hom := rfl
/-- Pointwise evaluation of the bottom morphism in `CPos.{u}`. -/
lemma Hom.bot_apply {X Y : CPos.{u}} (x : X) : (⊥ : X ⟶ Y) x = ⊥ := rfl
/-- Pointwise evaluation of the top morphism in `CPos.{u}`. -/
lemma Hom.top_apply {X Y : CPos.{u}} (x : X) : (⊤ : X ⟶ Y) x = ⊤ := rfl
@[simp, grind =] lemma Hom.sup_apply {X Y : CPos.{u}} (f g : X ⟶ Y) (x : X) :
    (f ⊔ g) x = f x ⊔ g x := rfl
@[simp, grind =] lemma Hom.sSup_apply {X Y : CPos.{u}} (S : Set (X ⟶ Y)) (x : X) :
    sSup S x = ⨆ f ∈ S, f x := by
  change sSup ((Hom.hom : (X ⟶ Y) → ScottHom X Y) '' S) x = ⨆ f ∈ S, f x
  rw [ScottHom.sSup_apply, iSup_image]; rfl
@[simp, grind =] lemma Hom.iSup_apply {X Y : CPos.{u}} {ι : Sort*} (f : ι → (X ⟶ Y)) (x : X) :
    (⨆ i, f i) x = ⨆ i, f i x := by rw [iSup, Hom.sSup_apply, iSup_range]

/-- Construct an isomorphism in `CPos.{u}` from an order isomorphism. -/
def Iso.mk {X Y : CPos.{u}} (e : X ≃o Y) : X ≅ Y where
  hom := ⟨ScottHom.ofOrderIso e⟩
  inv := ⟨ScottHom.ofOrderIso e.symm⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma Iso.mk_hom_apply {X Y : CPos.{u}} (e : X ≃o Y) (x : X) :
    (Iso.mk e).hom x = e x := rfl
@[simp, grind =] lemma Iso.mk_inv_apply {X Y : CPos.{u}} (e : X ≃o Y) (y : Y) :
    (Iso.mk e).inv y = e.symm y := rfl
end CPos

/-! ### 3. Compact spaces (`CompTop`) and closed continuous maps (`CompTopClosed`) -/


/-- Bundled compact topological spaces $\mathbf{CTop}$ (without Hausdorff separation assumptions),
with continuous maps as morphisms. -/
structure CompTop : Type (u + 1) where
  /-- Construct a bundled compact topological space from its carrier and typeclasses. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying topology on `carrier`. -/
  [toTopologicalSpace : TopologicalSpace carrier]
  /-- Compactness of `carrier`. -/
  [isCompact : CompactSpace carrier]

namespace CompTop
/-- Coercion from `CompTop` to its underlying carrier type. -/
instance instCoeSort : CoeSort CompTop.{u} (Type u) := ⟨CompTop.carrier⟩
attribute [coe] CompTop.carrier
/-- Topological space instance on a bundled compact topological space. -/
instance instTopologicalSpace (X : CompTop.{u}) : TopologicalSpace X := X.toTopologicalSpace
/-- Compactness instance on a bundled compact topological space. -/
instance instCompactSpace (X : CompTop.{u}) : CompactSpace X := X.isCompact
/-- Default bundled compact topological space on `PEmpty`. -/
instance instInhabited : Inhabited CompTop.{u} := ⟨CompTop.of PEmpty⟩
/-- Underlying carrier of `CompTop.of X` is `X`. -/
theorem coe_of (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    (CompTop.of X : Type u) = X := rfl
/-- Eta identity `CompTop.of X = X` for bundled compact topological spaces. -/
theorem of_carrier (X : CompTop.{u}) : CompTop.of X = X := rfl

/-- Morphisms in `CompTop.{u}`: bundled continuous maps `C(X, Y)`. -/
@[ext] structure Hom (X Y : CompTop.{u}) : Type u where
  /-- Construct a morphism in `CompTop` from a `ContinuousMap`. -/
  ofContinuousMap ::
  /-- The underlying continuous map `C(X, Y)`. -/
  hom : C(X, Y)

/-- Category structure on `CompTop.{u}` with continuous maps. -/
instance instCategory : Category CompTop.{u} where
  Hom := Hom
  id X := ⟨ContinuousMap.id X⟩
  comp f g := ⟨g.hom.comp f.hom⟩
/-- Function-like coercion for morphisms in `CompTop.{u}`. -/
instance Hom.instFunLike (X Y : CompTop.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
/-- Morphisms in `CompTop.{u}` are continuous (`ContinuousMapClass`). -/
instance Hom.instContinuousMapClass (X Y : CompTop.{u}) : ContinuousMapClass (X ⟶ Y) X Y where
  map_continuous f := f.hom.continuous
/-- Pointwise extensionality for morphisms in `CompTop.{u}`. -/
@[ext] theorem ext {X Y : CompTop.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

section OfHom
variable {X Y Z : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
  [CompactSpace Y] [TopologicalSpace Z] [CompactSpace Z]
/-- Typecheck a `ContinuousMap` as a morphism in `CompTop.{u}`. -/
def ofHom (f : C(X, Y)) : CompTop.of X ⟶ CompTop.of Y := ⟨f⟩
/-- Unfolding equation for `CompTop.ofHom`. -/
theorem ofHom_def (f : C(X, Y)) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma hom_ofHom (f : C(X, Y)) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : C(X, Y)) (g : C(Y, Z)) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
@[simp, grind =] lemma ofHom_apply (f : C(X, Y)) (x : X) : ofHom f x = f x := rfl
end OfHom

@[simp, grind =] lemma coe_hom {X Y : CompTop.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := rfl
@[simp, grind =] lemma hom_id (X : CompTop.{u}) : (𝟙 X : X ⟶ X).hom = ContinuousMap.id X := rfl
@[simp, grind =] lemma hom_comp {X Y Z : CompTop.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma ofHom_hom {X Y : CompTop.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp, grind =] lemma ofHom_id (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    ofHom (ContinuousMap.id X) = 𝟙 (CompTop.of X) := rfl
@[simp, grind =] lemma id_apply (X : CompTop.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : CompTop.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Construct an isomorphism in `CompTop.{u}` from a homeomorphism. -/
def isoOfHomeo {X Y : CompTop.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ⟨e⟩
  inv := ⟨e.symm⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfHomeo_hom_apply {X Y : CompTop.{u}} (e : X ≃ₜ Y) (x : X) :
    (isoOfHomeo e).hom x = e x := rfl
@[simp, grind =] lemma isoOfHomeo_inv_apply {X Y : CompTop.{u}} (e : X ≃ₜ Y) (y : Y) :
    (isoOfHomeo e).inv y = e.symm y := rfl

/-- Full-and-faithful forgetful functor `CompTop.{u} ⥤ TopCat.{u}`. -/
def toTop : CompTop.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of X
  map f := TopCat.ofHom f.hom
@[simp, grind =] lemma toTop_obj (X : CompTop.{u}) : toTop.obj X = TopCat.of X := rfl
@[simp, grind =] lemma toTop_map {X Y : CompTop.{u}} (f : X ⟶ Y) :
    toTop.map f = TopCat.ofHom f.hom := rfl
/-- Bundled full-faithfulness witness for `CompTop.toTop`. -/
def fullyFaithfulToTop : toTop.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
/-- `CompTop.toTop` is a full functor. -/
instance instFullToTop : toTop.{u}.Full := fullyFaithfulToTop.full
/-- `CompTop.toTop` is a faithful functor. -/
instance instFaithfulToTop : toTop.{u}.Faithful := fullyFaithfulToTop.faithful
end CompTop

/-- Wide subcategory $\mathbf{CTop}_c$ of compact topological spaces whose morphisms are continuous
closed maps. -/
structure CompTopClosed : Type (u + 1) where
  /-- Construct a bundled object of `CompTopClosed` from its carrier and typeclasses. -/
  of ::
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The underlying topology on `carrier`. -/
  [toTopologicalSpace : TopologicalSpace carrier]
  /-- Compactness of `carrier`. -/
  [isCompact : CompactSpace carrier]

namespace CompTopClosed
/-- Coercion from `CompTopClosed` to its underlying carrier type. -/
instance instCoeSort : CoeSort CompTopClosed.{u} (Type u) := ⟨CompTopClosed.carrier⟩
attribute [coe] CompTopClosed.carrier
/-- Topological space instance on an object of `CompTopClosed`. -/
instance instTopologicalSpace (X : CompTopClosed.{u}) : TopologicalSpace X := X.toTopologicalSpace
/-- Compactness instance on an object of `CompTopClosed`. -/
instance instCompactSpace (X : CompTopClosed.{u}) : CompactSpace X := X.isCompact
/-- Default object of `CompTopClosed` on `PEmpty`. -/
instance instInhabited : Inhabited CompTopClosed.{u} := ⟨CompTopClosed.of PEmpty⟩
/-- Underlying carrier of `CompTopClosed.of X` is `X`. -/
theorem coe_of (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    (CompTopClosed.of X : Type u) = X := rfl
/-- Eta identity `CompTopClosed.of X = X` for objects of `CompTopClosed`. -/
theorem of_carrier (X : CompTopClosed.{u}) : CompTopClosed.of X = X := rfl

/-- Morphisms in `CompTopClosed.{u}`: continuous closed maps between compact spaces. -/
@[ext] structure Hom (X Y : CompTopClosed.{u}) : Type u where
  /-- Construct a morphism in `CompTopClosed` from a continuous map and closedness proof. -/
  mk ::
  /-- The underlying continuous map `C(X, Y)`. -/
  toContinuousMap : C(X, Y)
  /-- Proof that `toContinuousMap` sends closed subsets of `X` to closed subsets of `Y`. -/
  isClosedMap' : IsClosedMap toContinuousMap

/-- Category structure on `CompTopClosed.{u}` via `IsClosedMap.id` and `IsClosedMap.comp`. -/
instance instCategory : Category CompTopClosed.{u} where
  Hom := Hom
  id X := ⟨ContinuousMap.id X, IsClosedMap.id⟩
  comp f g := ⟨g.toContinuousMap.comp f.toContinuousMap, g.isClosedMap'.comp f.isClosedMap'⟩
/-- Function-like coercion for morphisms in `CompTopClosed.{u}`. -/
instance Hom.instFunLike (X Y : CompTopClosed.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.toContinuousMap
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
/-- Morphisms in `CompTopClosed.{u}` are continuous (`ContinuousMapClass`). -/
instance Hom.instContinuousMapClass (X Y : CompTopClosed.{u}) :
    ContinuousMapClass (X ⟶ Y) X Y where map_continuous f := f.toContinuousMap.continuous
/-- Every morphism `f : X ⟶ Y` in `CompTopClosed.{u}` is a closed map. -/
theorem Hom.isClosedMap {X Y : CompTopClosed.{u}} (f : X ⟶ Y) : IsClosedMap f := f.isClosedMap'
/-- Pointwise extensionality for morphisms in `CompTopClosed.{u}`. -/
@[ext] theorem ext {X Y : CompTopClosed.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

section OfHom
variable {X Y Z : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
  [CompactSpace Y] [TopologicalSpace Z] [CompactSpace Z]
/-- Construct a morphism in `CompTopClosed.{u}` from `f : C(X, Y)` and `IsClosedMap f`. -/
def ofHom (f : C(X, Y)) (hf : IsClosedMap f) : CompTopClosed.of X ⟶ CompTopClosed.of Y := ⟨f, hf⟩
/-- Unfolding equation for `CompTopClosed.ofHom`. -/
theorem ofHom_def (f : C(X, Y)) (hf : IsClosedMap f) : ofHom f hf = ⟨f, hf⟩ := rfl
@[simp, grind =] lemma toContinuousMap_ofHom (f : C(X, Y)) (hf : IsClosedMap f) :
    (ofHom f hf).toContinuousMap = f := rfl
@[simp, grind =] lemma ofHom_comp (f : C(X, Y)) (hf : IsClosedMap f) (g : C(Y, Z))
    (hg : IsClosedMap g) : ofHom (g.comp f) (hg.comp hf) = ofHom f hf ≫ ofHom g hg := rfl
@[simp, grind =] lemma ofHom_apply (f : C(X, Y)) (hf : IsClosedMap f) (x : X) :
    ofHom f hf x = f x := rfl
end OfHom

@[simp, grind =] lemma coe_toContinuousMap {X Y : CompTopClosed.{u}} (f : X ⟶ Y) :
    ⇑f.toContinuousMap = ⇑f := rfl
@[simp, grind =] lemma toContinuousMap_id (X : CompTopClosed.{u}) :
    (𝟙 X : X ⟶ X).toContinuousMap = ContinuousMap.id X := rfl
@[simp, grind =] lemma toContinuousMap_comp {X Y Z : CompTopClosed.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap := rfl
@[simp, grind =] lemma ofHom_id (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    ofHom (ContinuousMap.id X) IsClosedMap.id = 𝟙 (CompTopClosed.of X) := rfl
@[simp, grind =] lemma id_apply (X : CompTopClosed.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp, grind =] lemma comp_apply {X Y Z : CompTopClosed.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Construct an isomorphism in `CompTopClosed.{u}` from a homeomorphism. -/
def isoOfHomeo {X Y : CompTopClosed.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ⟨e, e.isClosedMap⟩
  inv := ⟨e.symm, e.symm.isClosedMap⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfHomeo_hom_apply {X Y : CompTopClosed.{u}} (e : X ≃ₜ Y) (x : X) :
    (isoOfHomeo e).hom x = e x := rfl
@[simp, grind =] lemma isoOfHomeo_inv_apply {X Y : CompTopClosed.{u}} (e : X ≃ₜ Y) (y : Y) :
    (isoOfHomeo e).inv y = e.symm y := rfl

/-- Wide faithful forgetful functor from `CompTopClosed.{u}` to `CompTop.{u}`
forgetting closedness of morphisms. -/
def toCompTop : CompTopClosed.{u} ⥤ CompTop.{u} where
  obj X := CompTop.of X
  map f := ⟨f.toContinuousMap⟩
@[simp, grind =] lemma toCompTop_obj (X : CompTopClosed.{u}) :
    toCompTop.obj X = CompTop.of X := rfl
@[simp, grind =] lemma toCompTop_map_hom {X Y : CompTopClosed.{u}} (f : X ⟶ Y) :
    (toCompTop.map f).hom = f.toContinuousMap := rfl
/-- Pointwise evaluation of `CompTopClosed.toCompTop` on a morphism. -/
@[grind =] lemma toCompTop_map_apply {X Y : CompTopClosed.{u}} (f : X ⟶ Y) (x : X) :
    toCompTop.map f x = f x := rfl
/-- `CompTopClosed.toCompTop` is a faithful wide inclusion functor. -/
instance instFaithfulToCompTop : toCompTop.{u}.Faithful where
  map_injective h := Hom.ext (congrArg CompTop.Hom.hom h)
end CompTopClosed

/-! ### 4. Ideal-frame functoriality (`idealMapFrameHom`) -/

section IdealMapFrameHom

open Order.Ideal

section PrincipalHelpers
private lemma principal_inf {L : Type*} [Lattice L] (a b : L) :
    principal (a ⊓ b) = principal a ⊓ principal b := SetLike.ext fun _ ↦ le_inf_iff

private lemma principal_sup {L : Type*} [SemilatticeSup L] [IsCodirectedOrder L] (a b : L) :
    principal (a ⊔ b) = principal a ⊔ principal b :=
  le_antisymm
    (principal_le_iff.mpr <|
      sup_mem (mem_of_mem_of_le mem_principal_self le_sup_left)
        (mem_of_mem_of_le mem_principal_self le_sup_right))
    (sup_le (principal_le_iff.mpr (mem_principal.mpr le_sup_left))
      (principal_le_iff.mpr (mem_principal.mpr le_sup_right)))

private lemma eq_biSup_principal {L : Type*} [SemilatticeSup L] [OrderBot L] (I : Order.Ideal L) :
    I = ⨆ c ∈ I, principal c :=
  le_antisymm
    (fun _ hc ↦ mem_of_mem_of_le mem_principal_self (le_biSup (fun x ↦ principal x) hc))
    (iSup₂_le fun _ hc ↦ principal_le_iff.mpr hc)
end PrincipalHelpers

section MapFrameHom
variable {C D E : Type*} [DistribLattice C] [BoundedOrder C] [DistribLattice D] [BoundedOrder D]
  [DistribLattice E] [BoundedOrder E]

/-- Generated-ideal frame homomorphism `FrameHom (Order.Ideal C) (Order.Ideal D)` induced by a
bounded distributive lattice homomorphism `σ : BoundedLatticeHom C D`, sending `I` to the ideal
`{d : D | ∃ c ∈ I, d ≤ σ c}` generated by `σ '' I`. -/
def idealMapFrameHom (σ : BoundedLatticeHom C D) : FrameHom (Order.Ideal C) (Order.Ideal D) where
  toFun I :=
    { carrier := {d : D | ∃ c ∈ I, d ≤ σ c}
      lower' := fun _ _ hd ⟨c, hcI, hle⟩ ↦ ⟨c, hcI, hd.trans hle⟩
      nonempty' := ⟨⊥, ⊥, I.bot_mem, bot_le⟩
      directed' := by
        rintro d₁ ⟨c₁, hc₁, hd₁⟩ d₂ ⟨c₂, hc₂, hd₂⟩
        exact ⟨d₁ ⊔ d₂,
          ⟨c₁ ⊔ c₂, I.sup_mem hc₁ hc₂, (sup_le_sup hd₁ hd₂).trans_eq (map_sup σ c₁ c₂).symm⟩,
          le_sup_left, le_sup_right⟩ }
  map_inf' I J := SetLike.ext fun d ↦ by
    change (∃ c ∈ I ⊓ J, d ≤ σ c) ↔ (∃ c ∈ I, d ≤ σ c) ∧ (∃ c ∈ J, d ≤ σ c)
    exact ⟨fun ⟨c, ⟨hcI, hcJ⟩, hd⟩ ↦ ⟨⟨c, hcI, hd⟩, ⟨c, hcJ, hd⟩⟩,
      fun ⟨⟨c₁, hc₁, hd₁⟩, ⟨c₂, hc₂, hd₂⟩⟩ ↦
        ⟨c₁ ⊓ c₂, ⟨I.lower inf_le_left hc₁, J.lower inf_le_right hc₂⟩,
          (le_inf hd₁ hd₂).trans_eq (map_inf σ c₁ c₂).symm⟩⟩
  map_top' := eq_top_iff.mpr fun _ _ ↦ ⟨⊤, trivial, le_top.trans_eq (map_top σ).symm⟩
  map_sSup' S := by
    let g : Order.Ideal D → Order.Ideal C := fun J ↦
      { carrier := {c : C | σ c ∈ J}
        lower' := fun _ _ hle hc ↦ J.lower (OrderHomClass.mono σ hle) hc
        nonempty' := ⟨⊥, by simpa only [Set.mem_ofPred_eq, map_bot] using J.bot_mem⟩
        directed' := fun c₁ hc₁ c₂ hc₂ ↦
          ⟨c₁ ⊔ c₂, by simpa only [Set.mem_ofPred_eq, map_sup] using J.sup_mem hc₁ hc₂,
            le_sup_left, le_sup_right⟩ }
    have hgc : GaloisConnection
        (fun I : Order.Ideal C ↦
          ({ carrier := {d : D | ∃ c ∈ I, d ≤ σ c}
             lower' := fun _ _ hd ⟨c, hcI, hle⟩ ↦ ⟨c, hcI, hd.trans hle⟩
             nonempty' := ⟨⊥, ⊥, I.bot_mem, bot_le⟩
             directed' := by
               rintro d₁ ⟨c₁, hc₁, hd₁⟩ d₂ ⟨c₂, hc₂, hd₂⟩
               exact ⟨d₁ ⊔ d₂, ⟨c₁ ⊔ c₂, I.sup_mem hc₁ hc₂,
                 (sup_le_sup hd₁ hd₂).trans_eq (map_sup σ c₁ c₂).symm⟩,
                 le_sup_left, le_sup_right⟩ } : Order.Ideal D)) g :=
      fun _ J ↦ ⟨fun h _ hcI ↦ h ⟨_, hcI, le_rfl⟩, fun h _ ⟨_, hcI, hd⟩ ↦ J.lower hd (h hcI)⟩
    rw [hgc.l_sSup, sSup_image]

/-- Carrier-set characterization of `idealMapFrameHom σ I`. -/
theorem coe_idealMapFrameHom (σ : BoundedLatticeHom C D) (I : Order.Ideal C) :
    (idealMapFrameHom σ I : Set D) = {d : D | ∃ c ∈ I, d ≤ σ c} := rfl
/-- Membership characterization for `idealMapFrameHom`: `d ∈ idealMapFrameHom σ I` holds if and
only if `d ≤ σ c` for some `c ∈ I`. -/
@[simp, grind =] theorem mem_idealMapFrameHom_iff {σ : BoundedLatticeHom C D} {I : Order.Ideal C}
    {d : D} : d ∈ idealMapFrameHom σ I ↔ ∃ c ∈ I, d ≤ σ c := Iff.rfl

/-- `idealMapFrameHom σ` maps the principal ideal of `c` to the principal ideal of `σ c`. -/
@[simp, grind =] theorem idealMapFrameHom_principal (σ : BoundedLatticeHom C D) (c : C) :
    idealMapFrameHom σ (principal c) = principal (σ c) :=
  SetLike.ext fun d ↦ by
    rw [mem_idealMapFrameHom_iff, mem_principal]
    exact ⟨fun ⟨_, hc', hd⟩ ↦ hd.trans (OrderHomClass.mono σ hc'), fun hd ↦ ⟨c, le_rfl, hd⟩⟩

/-- `idealMapFrameHom` sends the identity bounded lattice morphism to `FrameHom.id`. -/
@[simp, grind =] theorem idealMapFrameHom_id :
    idealMapFrameHom (BoundedLatticeHom.id C) = FrameHom.id (Order.Ideal C) :=
  FrameHom.ext fun I ↦ SetLike.ext fun c ↦ by
    rw [mem_idealMapFrameHom_iff, FrameHom.id_apply]
    exact ⟨fun ⟨_, hc', hle⟩ ↦ I.lower hle hc', fun hc ↦ ⟨c, hc, le_rfl⟩⟩

/-- `idealMapFrameHom` is covariantly functorial under composition. -/
@[simp, grind =] theorem idealMapFrameHom_comp (τ : BoundedLatticeHom D E)
    (σ : BoundedLatticeHom C D) :
    idealMapFrameHom (τ.comp σ) = (idealMapFrameHom τ).comp (idealMapFrameHom σ) :=
  FrameHom.ext fun I ↦ SetLike.ext fun e ↦ by
    rw [mem_idealMapFrameHom_iff, FrameHom.comp_apply, mem_idealMapFrameHom_iff]
    exact ⟨fun ⟨c, hcI, he⟩ ↦ ⟨σ c, mem_idealMapFrameHom_iff.mpr ⟨c, hcI, le_rfl⟩, he⟩,
      fun ⟨_, hd, he⟩ ↦
        let ⟨c, hcI, hdc⟩ := mem_idealMapFrameHom_iff.mp hd
        ⟨c, hcI, he.trans (OrderHomClass.mono τ hdc)⟩⟩

/-- `idealMapFrameHom` is injective: distinct bounded lattice homomorphisms induce distinct
frame homomorphisms on ideal frames. -/
theorem idealMapFrameHom_injective : Function.Injective (idealMapFrameHom (C := C) (D := D)) := by
  intro σ₁ σ₂ h; ext c
  have hp : idealMapFrameHom σ₁ (principal c) = idealMapFrameHom σ₂ (principal c) :=
    congrArg (fun f : FrameHom (Order.Ideal C) (Order.Ideal D) ↦ f (principal c)) h
  rw [idealMapFrameHom_principal, idealMapFrameHom_principal] at hp
  exact le_antisymm (mem_principal.mp (principal_le_iff.mp hp.le))
    (mem_principal.mp (principal_le_iff.mp hp.ge))

/-- A frame homomorphism `g : FrameHom (Order.Ideal C) (Order.Ideal D)` is induced via
`idealMapFrameHom` by a bounded lattice homomorphism `σ : BoundedLatticeHom C D` if and only
if `g` preserves principal ideals. -/
theorem exists_idealMapFrameHom_eq_iff {g : FrameHom (Order.Ideal C) (Order.Ideal D)} :
    (∃ σ : BoundedLatticeHom C D, idealMapFrameHom σ = g) ↔
      ∀ c : C, ∃ d : D, g (principal c) = principal d := by
  refine ⟨fun ⟨σ, hσ⟩ c ↦ ⟨σ c, hσ ▸ idealMapFrameHom_principal σ c⟩, fun hg ↦ ?_⟩
  have hcompact : ∀ c : C, IsCompactElement (g (principal c)) := fun c ↦
    isCompactElement_iff_exists_principal.mpr (hg c)
  let f : C → D := fun c ↦
    (principalOrderIsoCompact D).symm (.ofIsCompactElement (g (principal c)) (hcompact c))
  have hf_prin : ∀ c : C, principal (f c) = g (principal c) := fun _ ↦
    principal_principalOrderIsoCompact_symm_apply _
  have prin_inj : ∀ {d₁ d₂ : D}, principal d₁ = principal d₂ → d₁ = d₂ := fun heq ↦
    le_antisymm (mem_principal.mp (principal_le_iff.mp heq.le))
      (mem_principal.mp (principal_le_iff.mp heq.ge))
  let σ : BoundedLatticeHom C D :=
    { toFun := f
      map_sup' := fun c₁ c₂ ↦ prin_inj <| by
        rw [hf_prin (c₁ ⊔ c₂), principal_sup, map_sup, ← hf_prin c₁, ← hf_prin c₂, principal_sup]
      map_inf' := fun c₁ c₂ ↦ prin_inj <| by
        rw [hf_prin (c₁ ⊓ c₂), principal_inf, map_inf, ← hf_prin c₁, ← hf_prin c₂, principal_inf]
      map_top' := prin_inj <| by rw [hf_prin ⊤, principal_top, map_top, principal_top]
      map_bot' := prin_inj <| by rw [hf_prin ⊥, principal_bot, map_bot, principal_bot] }
  refine ⟨σ, FrameHom.ext fun I ↦ ?_⟩
  conv_lhs => rw [eq_biSup_principal I]
  conv_rhs => rw [eq_biSup_principal I]
  simp_rw [map_iSup, idealMapFrameHom_principal]
  exact iSup_congr fun c ↦ iSup_congr fun _ ↦ hf_prin c
end MapFrameHom
end IdealMapFrameHom

/-! ### 5. Coherent locales (`CoherentLocale`) and `idlFunctor` -/


/-- Bundled category $\mathbf{CLoc}$ of coherent locales, wrapping coherent frames with
contravariant locale morphisms (`FrameHom L₂ L₁`). -/
structure CoherentLocale : Type (u + 1) where
  /-- Construct a bundled coherent locale from its underlying frame and coherence instance. -/
  of ::
  /-- The underlying frame of opens of the coherent locale. -/
  carrier : Type u
  /-- The frame structure on `carrier`. -/
  [toFrame : Order.Frame carrier]
  /-- Coherence of the underlying frame. -/
  [isCoherent : Order.IsCoherentFrame carrier]

namespace CoherentLocale
/-- Coercion from `CoherentLocale` to its underlying frame of opens. -/
instance instCoeSort : CoeSort CoherentLocale.{u} (Type u) := ⟨CoherentLocale.carrier⟩
attribute [coe] CoherentLocale.carrier
/-- Frame instance on the opens of a bundled coherent locale. -/
instance instFrame (L : CoherentLocale.{u}) : Order.Frame L := L.toFrame
/-- Coherent frame instance on the opens of a bundled coherent locale. -/
instance instIsCoherentFrame (L : CoherentLocale.{u}) : Order.IsCoherentFrame L := L.isCoherent
/-- Default bundled coherent locale on `Order.Ideal PUnit`. -/
instance instInhabited : Inhabited CoherentLocale.{u} := ⟨CoherentLocale.of (Order.Ideal PUnit)⟩
/-- Underlying frame carrier of `CoherentLocale.of A` is `A`. -/
theorem coe_of (A : Type u) [Order.Frame A] [Order.IsCoherentFrame A] :
    (CoherentLocale.of A : Type u) = A := rfl
/-- Eta identity `CoherentLocale.of L = L` for bundled coherent locales. -/
theorem of_carrier (L : CoherentLocale.{u}) : CoherentLocale.of L = L := rfl

/-- Morphisms `L₁ ⟶ L₂` between coherent locales: contravariant inverse-image frame homomorphisms
`FrameHom L₂ L₁`. -/
@[ext] structure Hom (L₁ L₂ : CoherentLocale.{u}) : Type u where
  /-- Construct a coherent locale morphism from its inverse-image frame homomorphism. -/
  mk ::
  /-- The contravariant inverse-image frame homomorphism `FrameHom L₂ L₁`. -/
  unopHom : FrameHom L₂ L₁

/-- Category structure on `CoherentLocale.{u}` matching `Locale = Frmᵒᵖ`: for `f : L₁ ⟶ L₂`
and `g : L₂ ⟶ L₃`, `(f ≫ g).unopHom = f.unopHom.comp g.unopHom : FrameHom L₃ L₁`. -/
instance instCategory : Category CoherentLocale.{u} where
  Hom := Hom
  id L := ⟨FrameHom.id L⟩
  comp f g := ⟨f.unopHom.comp g.unopHom⟩

/-- Pointwise extensionality on the inverse-image frame homomorphisms of `L₁ ⟶ L₂`. -/
@[ext] theorem ext {L₁ L₂ : CoherentLocale.{u}} {f g : L₁ ⟶ L₂}
    (h : ∀ u : L₂, f.unopHom u = g.unopHom u) : f = g := Hom.ext (FrameHom.ext h)

section OfHom
variable {A B C : Type u} [Order.Frame A] [Order.IsCoherentFrame A] [Order.Frame B]
  [Order.IsCoherentFrame B] [Order.Frame C] [Order.IsCoherentFrame C]
/-- Construct a morphism `CoherentLocale.of A ⟶ CoherentLocale.of B` from `FrameHom B A`. -/
def ofHom (f : FrameHom B A) : CoherentLocale.of A ⟶ CoherentLocale.of B := ⟨f⟩
/-- Unfolding equation for `CoherentLocale.ofHom`. -/
theorem ofHom_def (f : FrameHom B A) : ofHom f = ⟨f⟩ := rfl
@[simp, grind =] lemma unopHom_ofHom (f : FrameHom B A) : (ofHom f).unopHom = f := rfl
@[simp, grind =] lemma ofHom_comp (f : FrameHom B A) (g : FrameHom C B) :
    ofHom (f.comp g) = ofHom f ≫ ofHom g := rfl
end OfHom

@[simp, grind =] lemma unopHom_id (L : CoherentLocale.{u}) :
    (𝟙 L : L ⟶ L).unopHom = FrameHom.id L := rfl
@[simp, grind =] lemma unopHom_comp {L₁ L₂ L₃ : CoherentLocale.{u}} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    (f ≫ g).unopHom = f.unopHom.comp g.unopHom := rfl
@[simp, grind =] lemma unopHom_id_apply (L : CoherentLocale.{u}) (u : L) :
    (𝟙 L : L ⟶ L).unopHom u = u := rfl
@[simp, grind =] lemma unopHom_comp_apply {L₁ L₂ L₃ : CoherentLocale.{u}} (f : L₁ ⟶ L₂)
    (g : L₂ ⟶ L₃) (u : L₃) : (f ≫ g).unopHom u = f.unopHom (g.unopHom u) := rfl
@[simp, grind =] lemma ofHom_unopHom {L₁ L₂ : CoherentLocale.{u}} (f : L₁ ⟶ L₂) :
    ofHom f.unopHom = f := rfl
@[simp, grind =] lemma ofHom_id (A : Type u) [Order.Frame A] [Order.IsCoherentFrame A] :
    ofHom (FrameHom.id A) = 𝟙 (CoherentLocale.of A) := rfl

/-- Pointwise partial order on locale morphisms `L₁ ⟶ L₂` induced by `FrameHom L₂ L₁`. -/
instance Hom.instPartialOrder (L₁ L₂ : CoherentLocale.{u}) : PartialOrder (L₁ ⟶ L₂) :=
  PartialOrder.lift (fun f : L₁ ⟶ L₂ ↦ (f.unopHom : L₂ → L₁))
    fun _ _ h ↦ Hom.ext (DFunLike.coe_injective h)
/-- Pointwise characterization of `≤` on morphisms in `CoherentLocale.{u}`. -/
@[grind =] theorem Hom.le_iff {L₁ L₂ : CoherentLocale.{u}} {f g : L₁ ⟶ L₂} :
    f ≤ g ↔ ∀ u : L₂, f.unopHom u ≤ g.unopHom u := Iff.rfl

/-- Full-and-faithful forgetful functor embedding `CoherentLocale.{u}` into `Locale.{u}`. -/
def toLocale : CoherentLocale.{u} ⥤ Locale.{u} where
  obj L := Locale.of L
  map f := (Frm.ofHom f.unopHom).op
@[simp, grind =] lemma toLocale_obj (L : CoherentLocale.{u}) : toLocale.obj L = Locale.of L := rfl
@[simp, grind =] lemma toLocale_map {L₁ L₂ : CoherentLocale.{u}} (f : L₁ ⟶ L₂) :
    toLocale.map f = (Frm.ofHom f.unopHom).op := rfl
/-- Bundled full-faithfulness witness for `CoherentLocale.toLocale`. -/
def fullyFaithfulToLocale : toLocale.{u}.FullyFaithful where preimage g := ⟨g.unop.hom⟩
/-- `CoherentLocale.toLocale` is a full functor. -/
instance instFullToLocale : toLocale.{u}.Full := fullyFaithfulToLocale.full
/-- `CoherentLocale.toLocale` is a faithful functor. -/
instance instFaithfulToLocale : toLocale.{u}.Faithful := fullyFaithfulToLocale.faithful

/-- Construct an isomorphism `L₁ ≅ L₂` in `CoherentLocale.{u}` from a contravariant order
isomorphism `e : L₂ ≃o L₁` between their underlying frames. -/
def isoOfOrderIso {L₁ L₂ : CoherentLocale.{u}} (e : L₂ ≃o L₁) : L₁ ≅ L₂ where
  hom := ⟨e⟩
  inv := ⟨e.symm⟩
  hom_inv_id := by ext u; exact e.apply_symm_apply u
  inv_hom_id := by ext v; exact e.symm_apply_apply v
@[simp, grind =] lemma isoOfOrderIso_hom_unopHom {L₁ L₂ : CoherentLocale.{u}} (e : L₂ ≃o L₁) :
    (isoOfOrderIso e).hom.unopHom = (e : FrameHom L₂ L₁) := rfl
@[simp, grind =] lemma isoOfOrderIso_inv_unopHom {L₁ L₂ : CoherentLocale.{u}} (e : L₂ ≃o L₁) :
    (isoOfOrderIso e).inv.unopHom = (e.symm : FrameHom L₁ L₂) := rfl
@[simp, grind =] lemma isoOfOrderIso_hom_unopHom_apply {L₁ L₂ : CoherentLocale.{u}}
    (e : L₂ ≃o L₁) (u : L₂) : (isoOfOrderIso e).hom.unopHom u = e u := rfl
@[simp, grind =] lemma isoOfOrderIso_inv_unopHom_apply {L₁ L₂ : CoherentLocale.{u}}
    (e : L₂ ≃o L₁) (v : L₁) : (isoOfOrderIso e).inv.unopHom v = e.symm v := rfl

/-- Extract the contravariant frame order isomorphism `L₂ ≃o L₁` from an isomorphism `L₁ ≅ L₂` in
`CoherentLocale.{u}`. -/
def orderIsoOfIso {L₁ L₂ : CoherentLocale.{u}} (i : L₁ ≅ L₂) : L₂ ≃o L₁ where
  toFun := i.hom.unopHom
  invFun := i.inv.unopHom
  left_inv u := congrArg (fun h : L₂ ⟶ L₂ ↦ h.unopHom u) i.inv_hom_id
  right_inv v := congrArg (fun h : L₁ ⟶ L₁ ↦ h.unopHom v) i.hom_inv_id
  map_rel_iff' {a b} :=
    ⟨fun (h : i.hom.unopHom a ≤ i.hom.unopHom b) ↦ by
      have h' := OrderHomClass.mono i.inv.unopHom h
      rwa [← unopHom_comp_apply, ← unopHom_comp_apply, i.inv_hom_id, unopHom_id_apply,
        unopHom_id_apply] at h',
     fun h ↦ OrderHomClass.mono i.hom.unopHom h⟩
@[simp, grind =] lemma orderIsoOfIso_apply {L₁ L₂ : CoherentLocale.{u}} (i : L₁ ≅ L₂) (u : L₂) :
    orderIsoOfIso i u = i.hom.unopHom u := rfl
@[simp, grind =] lemma orderIsoOfIso_symm_apply {L₁ L₂ : CoherentLocale.{u}} (i : L₁ ≅ L₂)
    (v : L₁) : (orderIsoOfIso i).symm v = i.inv.unopHom v := rfl
end CoherentLocale

section IdlFunctor
/-- Contravariant ideal-locale functor $\mathrm{Idl} : \mathbf{DL}^{\mathrm{op}} \to \mathbf{CLoc}$
sending `op D` to `CoherentLocale.of (Order.Ideal D)` and `f : op C ⟶ op D`
(`f.unop.hom : BoundedLatticeHom D C`) to `⟨idealMapFrameHom f.unop.hom⟩`. -/
def idlFunctor : BddDistLat.{u}ᵒᵖ ⥤ CoherentLocale.{u} where
  obj D := CoherentLocale.of (Order.Ideal D.unop)
  map f := ⟨idealMapFrameHom f.unop.hom⟩
  map_id D := CoherentLocale.Hom.ext (idealMapFrameHom_id (C := D.unop))
  map_comp f g :=
    CoherentLocale.Hom.ext (idealMapFrameHom_comp f.unop.hom g.unop.hom)
@[simp, grind =] lemma idlFunctor_obj (D : BddDistLat.{u}ᵒᵖ) :
    idlFunctor.obj D = CoherentLocale.of (Order.Ideal D.unop) := rfl
@[simp, grind =] lemma idlFunctor_map_unopHom {C D : BddDistLat.{u}ᵒᵖ} (f : C ⟶ D) :
    (idlFunctor.map f).unopHom = idealMapFrameHom f.unop.hom := rfl
/-- `idlFunctor` is faithful ($\mathbf{DL}^{\mathrm{op}} \rightarrowtail \mathbf{CLoc}$),
via `idealMapFrameHom_injective`. -/
instance instFaithfulIdlFunctor : idlFunctor.{u}.Faithful where
  map_injective h := Quiver.Hom.unop_inj <| BddDistLat.hom_ext <|
    idealMapFrameHom_injective (congrArg CoherentLocale.Hom.unopHom h)
end IdlFunctor

namespace CoherentLocale
/-- Canonical Stone–coherent isomorphism identifying any coherent locale `L` with the ideal locale
`idlFunctor.obj (Opposite.op (BddDistLat.of (Order.CompactElements L)))` of its compact
elements, induced by `Order.CoherentFrame.orderIsoIdealCompact L`. -/
def idlCompactIso (L : CoherentLocale.{u}) :
    idlFunctor.obj (Opposite.op (BddDistLat.of (Order.CompactElements L))) ≅ L :=
  isoOfOrderIso (Order.CoherentFrame.orderIsoIdealCompact L)
/-- Forward frame evaluation of `CoherentLocale.idlCompactIso`. -/
@[grind =] lemma idlCompactIso_hom_unopHom_apply (L : CoherentLocale.{u}) (u : L) :
    (idlCompactIso L).hom.unopHom u = Order.CoherentFrame.orderIsoIdealCompact L u := rfl
/-- Inverse frame evaluation of `CoherentLocale.idlCompactIso`. -/
@[grind =] lemma idlCompactIso_inv_unopHom_apply (L : CoherentLocale.{u})
    (I : Order.Ideal (Order.CompactElements L)) :
    (idlCompactIso L).inv.unopHom I = (Order.CoherentFrame.orderIsoIdealCompact L).symm I := rfl

/-- Every coherent locale `L` is isomorphic in `CoherentLocale.{u}` to the ideal locale
`idlFunctor.obj (Opposite.op D)` of a bounded distributive lattice `D`. -/
theorem exists_iso_idlFunctor (L : CoherentLocale.{u}) :
    ∃ D : BddDistLat.{u}, Nonempty (idlFunctor.obj (Opposite.op D) ≅ L) :=
  ⟨BddDistLat.of (Order.CompactElements L), ⟨idlCompactIso L⟩⟩

/-- `idlFunctor` is essentially surjective onto `CoherentLocale.{u}`. -/
instance instEssSurjIdlFunctor : idlFunctor.{u}.EssSurj where
  mem_essImage L := ⟨Opposite.op (BddDistLat.of (Order.CompactElements L)), ⟨idlCompactIso L⟩⟩
end CoherentLocale

/-! ### 6. Localic points of `Order.Ideal D` (`idealPtOrderIsoModProp`) -/

section IdealPoints
open Order.Ideal
section Points
variable (D : Type*) [DistribLattice D] [BoundedOrder D]

/-- Canonical order isomorphism $\mathrm{pt}(\mathrm{Idl}(D)) \cong \mathrm{Mod}(D)$ between the
poset `Locale.PT (Order.Ideal D)` of localic points of `Order.Ideal D` and the poset
`BoundedLatticeHom D Prop` of `Prop`-valued models of `D`, sending `ξ` to `p ↦ ξ (principal p)`
and `x` to `I ↦ ∃ p ∈ I, x p`. -/
def idealPtOrderIsoModProp :
    Locale.PT (Order.Ideal D) ≃o BoundedLatticeHom D Prop where
  toFun ξ :=
    { toFun := fun p ↦ ξ (principal p)
      map_sup' := fun p q ↦ by rw [principal_sup, map_sup]
      map_inf' := fun p q ↦ by rw [principal_inf, map_inf]
      map_top' := by rw [principal_top, map_top]
      map_bot' := by rw [principal_bot, map_bot] }
  invFun x :=
    { toFun := fun I ↦ ∃ p ∈ I, x p
      map_inf' := fun I J ↦ propext <|
        ⟨fun ⟨p, ⟨hpI, hpJ⟩, hxp⟩ ↦ ⟨⟨p, hpI, hxp⟩, ⟨p, hpJ, hxp⟩⟩,
          fun ⟨⟨p, hpI, hxp⟩, ⟨q, hqJ, hxq⟩⟩ ↦
            ⟨p ⊓ q, ⟨I.lower inf_le_left hpI, J.lower inf_le_right hqJ⟩, by
              rw [map_inf]; exact ⟨hxp, hxq⟩⟩⟩
      map_top' := eq_true ⟨⊤, trivial, by rw [map_top]; trivial⟩
      map_sSup' := fun S ↦ by
        let r : Prop → Order.Ideal D := fun P ↦
          { carrier := {d : D | x d → P}
            lower' := fun _ _ hle hd hxd' ↦ hd (OrderHomClass.mono x hle hxd')
            nonempty' := ⟨⊥, fun hxbot ↦ False.elim <| by rwa [map_bot] at hxbot⟩
            directed' := fun d₁ hd₁ d₂ hd₂ ↦
              ⟨d₁ ⊔ d₂, fun hxsup ↦ by rw [map_sup] at hxsup; exact hxsup.elim hd₁ hd₂,
                le_sup_left, le_sup_right⟩ }
        have hgc : GaloisConnection (fun I : Order.Ideal D ↦ ∃ p ∈ I, x p) r :=
          fun _ _ ↦ ⟨fun h _ hpI hxp ↦ h ⟨_, hpI, hxp⟩, fun h ⟨_, hpI, hxp⟩ ↦ h hpI hxp⟩
        rw [hgc.l_sSup, sSup_image] }
  left_inv ξ := FrameHom.ext fun I ↦ propext <| by
    change (∃ p ∈ I, ξ (principal p)) ↔ ξ I
    conv_rhs => rw [eq_biSup_principal I]
    simp only [map_iSup, iSup_Prop_eq, exists_prop]
  right_inv x := BoundedLatticeHom.ext fun d ↦ propext <| by
    change (∃ p ∈ principal d, x p) ↔ x d
    simp only [mem_principal]
    exact ⟨fun ⟨p, hpd, hxp⟩ ↦ OrderHomClass.mono x hpd hxp, fun hxd ↦ ⟨d, le_rfl, hxd⟩⟩
  map_rel_iff' {ξ₁ ξ₂} := by
    refine ⟨fun h I hξ₁ ↦ ?_, fun h p ↦ h (principal p)⟩
    have h₁ : ξ₁ (⨆ p ∈ I, principal p) := by rwa [← eq_biSup_principal I]
    simp only [map_iSup, iSup_Prop_eq, exists_prop] at h₁
    obtain ⟨p, hpI, hξ₁p⟩ := h₁
    exact OrderHomClass.mono ξ₂ (principal_le_iff.mpr hpI) (h p hξ₁p)
end Points

section PointsAPI
variable {C D : Type*} [DistribLattice C] [BoundedOrder C] [DistribLattice D] [BoundedOrder D]

@[simp, grind =] theorem idealPtOrderIsoModProp_apply
    (ξ : Locale.PT (Order.Ideal D)) (p : D) :
    idealPtOrderIsoModProp D ξ p ↔ ξ (principal p) := Iff.rfl
@[simp, grind =] theorem idealPtOrderIsoModProp_symm_apply
    (x : BoundedLatticeHom D Prop) (I : Order.Ideal D) :
    (idealPtOrderIsoModProp D).symm x I ↔ ∃ p ∈ I, x p := Iff.rfl

/-- Naturality of `idealPtOrderIsoModProp` along a bounded lattice homomorphism
`σ : BoundedLatticeHom C D` and its induced ideal-frame morphism `idealMapFrameHom σ`. -/
@[simp, grind =] theorem idealPtOrderIsoModProp_comp_idealMapFrameHom
    (σ : BoundedLatticeHom C D) (ξ : Locale.PT (Order.Ideal D)) :
    idealPtOrderIsoModProp C (ξ.comp (idealMapFrameHom σ)) =
      (idealPtOrderIsoModProp D ξ).comp σ := by
  ext c
  simp only [BoundedLatticeHom.comp_apply, idealPtOrderIsoModProp_apply,
    FrameHom.comp_apply, idealMapFrameHom_principal]

/-- Inverse naturality of `(idealPtOrderIsoModProp _).symm` along a bounded
lattice homomorphism `σ : BoundedLatticeHom C D`. -/
@[simp, grind =] theorem idealPtOrderIsoModProp_symm_comp_idealMapFrameHom
    (σ : BoundedLatticeHom C D) (x : BoundedLatticeHom D Prop) :
    ((idealPtOrderIsoModProp D).symm x).comp (idealMapFrameHom σ) =
      (idealPtOrderIsoModProp C).symm (x.comp σ) := by
  apply (idealPtOrderIsoModProp C).injective
  rw [idealPtOrderIsoModProp_comp_idealMapFrameHom, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]
end PointsAPI
end IdealPoints

end Papers.arxiv_2304_10956
