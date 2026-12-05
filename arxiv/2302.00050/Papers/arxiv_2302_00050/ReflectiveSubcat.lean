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

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Category.TopCat.GrothendieckTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Papers.arxiv_2302_00050.Defs
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding

import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Separation Subcategories, Epireflections, and Reflection-Unit Bijectivity in `TopCat`

This module defines the canonical separation full subcategories `Top₀`, `Top₁`, `Haus`, and `Tych`
of `TopCat.{u}`, equips them with subspace/open/closed embedding morphism classes, establishes a
general epireflection theorem for hereditary small-product-closed full subcategories of
`TopCat.{u}`, constructs reflected colimit cocones, and proves the bijectivity criterion for
reflection units of directed and continuous-chain colimits in full reflective subcategories
containing a nonempty small space, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_00050.isTop0`, `Papers.arxiv_2302_00050.isTop1`,
  `Papers.arxiv_2302_00050.isHaus`, `Papers.arxiv_2302_00050.isTych`,
  `Papers.arxiv_2302_00050.Top0Cat`, `Papers.arxiv_2302_00050.Top1Cat`,
  `Papers.arxiv_2302_00050.HausCat`, `Papers.arxiv_2302_00050.TychCat`: canonical separation
  subcategories of `TopCat.{u}`.
- `Papers.arxiv_2302_00050.subcatEmbeddings`,
  `Papers.arxiv_2302_00050.subcatOpenEmbeddings`,
  `Papers.arxiv_2302_00050.subcatClosedEmbeddings`: embedding morphism classes on full
  subcategories of `TopCat.{u}`.
- `Papers.arxiv_2302_00050.reflective_of_closed_products_embeddings`: general epireflection
  constructor for full subcategories of `TopCat.{u}` closed under small products and embeddings,
  instantiating `Reflective` for `Top0Cat`, `Top1Cat`, `HausCat`, and `TychCat`.
- `Papers.arxiv_2302_00050.reflectorCocone`,
  `Papers.arxiv_2302_00050.isColimitReflectorCocone`: colimit cocones in reflective full
  subcategories of `TopCat.{u}`.
- `Papers.arxiv_2302_00050.bijective_unit_of_isFinitelyGeneratedWRT`,
  `Papers.arxiv_2302_00050.bijective_unit_of_isFinitelySmallWRT`,
  `Papers.arxiv_2302_00050.bijective_unit_of_isFinitelyGeneratedObj`,
  `Papers.arxiv_2302_00050.bijective_unit_of_isFinitelyGeneratedWRT_embeddings`,
  `Papers.arxiv_2302_00050.bijective_unit_of_isFinitelyGeneratedWRT_openEmbeddings`:
  bijectivity of reflection maps on directed and continuous-chain colimits.

## Source correspondence

- `arXiv:2302.00050v1`, Section 1 (`main.tex:119-145`): separation subcategories `Top₀`, `Top₁`,
  `Haus`, `Tych` and embedding morphism classes.
- `arXiv:2302.00050v1`, Proposition 3.10 (, `main.tex:530-541`) and Remark 3.11
  (, `main.tex:543-547`): `bijective_unit_of_isFinitelyGeneratedObj`,
  `bijective_unit_of_isFinitelyGeneratedWRT`, `bijective_unit_of_isFinitelySmallWRT`,
  `bijective_unit_of_isFinitelyGeneratedWRT_embeddings`,
  `bijective_unit_of_isFinitelyGeneratedWRT_openEmbeddings`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Topology TopologicalSpace

universe u

section SeparationSubcategories

/-- The object property on `TopCat.{u}` cutting out `T₀` spaces. -/
def isTop0 : ObjectProperty TopCat.{u} := fun X ↦ T0Space X

theorem isTop0_def : isTop0.{u} = fun X : TopCat.{u} ↦ T0Space X := by rfl

@[simp, grind =]
theorem isTop0_iff {X : TopCat.{u}} : isTop0 X ↔ T0Space X := Iff.rfl

/-- The object property on `TopCat.{u}` cutting out `T₁` spaces. -/
def isTop1 : ObjectProperty TopCat.{u} := fun X ↦ T1Space X

theorem isTop1_def : isTop1.{u} = fun X : TopCat.{u} ↦ T1Space X := by rfl

@[simp, grind =]
theorem isTop1_iff {X : TopCat.{u}} : isTop1 X ↔ T1Space X := Iff.rfl

/-- The object property on `TopCat.{u}` cutting out Hausdorff (`T₂`) spaces. -/
def isHaus : ObjectProperty TopCat.{u} := fun X ↦ T2Space X

theorem isHaus_def : isHaus.{u} = fun X : TopCat.{u} ↦ T2Space X := by rfl

@[simp, grind =]
theorem isHaus_iff {X : TopCat.{u}} : isHaus X ↔ T2Space X := Iff.rfl

/-- The object property on `TopCat.{u}` cutting out Tychonoff (`T₃.₅`) spaces. -/
def isTych : ObjectProperty TopCat.{u} := fun X ↦ T35Space X

theorem isTych_def : isTych.{u} = fun X : TopCat.{u} ↦ T35Space X := by rfl

@[simp, grind =]
theorem isTych_iff {X : TopCat.{u}} : isTych X ↔ T35Space X := Iff.rfl

/-- The full subcategory `Top₀` of `T₀` topological spaces. -/
abbrev Top0Cat := isTop0.{u}.FullSubcategory

/-- The full subcategory `Top₁` of `T₁` topological spaces. -/
abbrev Top1Cat := isTop1.{u}.FullSubcategory

/-- The full subcategory `Haus` of Hausdorff topological spaces. -/
abbrev HausCat := isHaus.{u}.FullSubcategory

/-- The full subcategory `Tych` of Tychonoff topological spaces. -/
abbrev TychCat := isTych.{u}.FullSubcategory

/-- Every object of `Top0Cat` carries a `T0Space` instance. -/
instance instT0SpaceObj (X : Top0Cat.{u}) : T0Space X.obj := isTop0_iff.mp X.property

/-- Every object of `Top1Cat` carries a `T1Space` instance. -/
instance instT1SpaceObj (X : Top1Cat.{u}) : T1Space X.obj := isTop1_iff.mp X.property

/-- Every object of `HausCat` carries a `T2Space` instance. -/
instance instT2SpaceObj (X : HausCat.{u}) : T2Space X.obj := isHaus_iff.mp X.property

/-- Every object of `TychCat` carries a `T35Space` instance. -/
instance instT35SpaceObj (X : TychCat.{u}) : T35Space X.obj := isTych_iff.mp X.property

/-- `isTop0` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsTop0 : isTop0.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    have : T0Space _ := isTop0_iff.mp hX
    exact isTop0_iff.mpr (TopCat.homeoOfIso e).t0Space

/-- `isTop1` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsTop1 : isTop1.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    have : T1Space _ := isTop1_iff.mp hX
    exact isTop1_iff.mpr (TopCat.homeoOfIso e).t1Space

/-- `isHaus` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsHaus : isHaus.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    have : T2Space _ := isHaus_iff.mp hX
    exact isHaus_iff.mpr (TopCat.homeoOfIso e).t2Space

/-- `isTych` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsTych : isTych.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := by
    have : T35Space _ := isTych_iff.mp hX
    exact isTych_iff.mpr (TopCat.homeoOfIso e).symm.isEmbedding.t35Space

/-- Inclusion `isTych ≤ isHaus`: every Tychonoff space is Hausdorff. -/
theorem isTych_le_isHaus : isTych.{u} ≤ isHaus.{u} := by
  intro X hX
  have : T35Space X := isTych_iff.mp hX
  exact isHaus_iff.mpr inferInstance

/-- Inclusion `isHaus ≤ isTop1`: every Hausdorff space is `T₁`. -/
theorem isHaus_le_isTop1 : isHaus.{u} ≤ isTop1.{u} := by
  intro X hX
  have : T2Space X := isHaus_iff.mp hX
  exact isTop1_iff.mpr inferInstance

/-- Inclusion `isTop1 ≤ isTop0`: every `T₁` space is `T₀`. -/
theorem isTop1_le_isTop0 : isTop1.{u} ≤ isTop0.{u} := by
  intro X hX
  have : T1Space X := isTop1_iff.mp hX
  exact isTop0_iff.mpr inferInstance

/-- Subspace embeddings in a full subcategory `P.FullSubcategory` of `TopCat.{u}`. -/
def subcatEmbeddings (P : ObjectProperty TopCat.{u}) : MorphismProperty P.FullSubcategory :=
  TopCat.isEmbedding.inverseImage P.ι

theorem subcatEmbeddings_def (P : ObjectProperty TopCat.{u}) :
    subcatEmbeddings P = TopCat.isEmbedding.inverseImage P.ι := by
  rfl

@[simp, grind =]
theorem subcatEmbeddings_iff {P : ObjectProperty TopCat.{u}} {X Y : P.FullSubcategory}
    {f : X ⟶ Y} : subcatEmbeddings P f ↔ Topology.IsEmbedding f.hom :=
  Iff.rfl

/-- Open embeddings in a full subcategory `P.FullSubcategory` of `TopCat.{u}`. -/
def subcatOpenEmbeddings (P : ObjectProperty TopCat.{u}) : MorphismProperty P.FullSubcategory :=
  TopCat.isOpenEmbedding.inverseImage P.ι

theorem subcatOpenEmbeddings_def (P : ObjectProperty TopCat.{u}) :
    subcatOpenEmbeddings P = TopCat.isOpenEmbedding.inverseImage P.ι := by
  rfl

@[simp, grind =]
theorem subcatOpenEmbeddings_iff {P : ObjectProperty TopCat.{u}} {X Y : P.FullSubcategory}
    {f : X ⟶ Y} : subcatOpenEmbeddings P f ↔ Topology.IsOpenEmbedding f.hom :=
  Iff.rfl

/-- Closed embeddings in a full subcategory `P.FullSubcategory` of `TopCat.{u}`. -/
def subcatClosedEmbeddings (P : ObjectProperty TopCat.{u}) : MorphismProperty P.FullSubcategory :=
  TauCeti.TopCat.isClosedEmbedding.inverseImage P.ι

theorem subcatClosedEmbeddings_def (P : ObjectProperty TopCat.{u}) :
    subcatClosedEmbeddings P = TauCeti.TopCat.isClosedEmbedding.inverseImage P.ι := by
  rfl

@[simp, grind =]
theorem subcatClosedEmbeddings_iff {P : ObjectProperty TopCat.{u}} {X Y : P.FullSubcategory}
    {f : X ⟶ Y} : subcatClosedEmbeddings P f ↔ Topology.IsClosedEmbedding f.hom :=
  TauCeti.TopCat.isClosedEmbedding_iff f.hom

/-- `subcatEmbeddings P` contains identities and is closed under composition. -/
instance instIsMultiplicativeSubcatEmbeddings (P : ObjectProperty TopCat.{u}) :
    (subcatEmbeddings P).IsMultiplicative where
  id_mem _ := Topology.IsEmbedding.id
  comp_mem _ _ hf hg := hg.comp hf

/-- `subcatEmbeddings P` respects isomorphisms. -/
instance instRespectsIsoSubcatEmbeddings (P : ObjectProperty TopCat.{u}) :
    (subcatEmbeddings P).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    (TopCat.homeoOfIso (asIso f.hom)).isEmbedding

/-- `subcatOpenEmbeddings P` contains identities and is closed under composition. -/
instance instIsMultiplicativeSubcatOpenEmbeddings (P : ObjectProperty TopCat.{u}) :
    (subcatOpenEmbeddings P).IsMultiplicative where
  id_mem _ := Topology.IsOpenEmbedding.id
  comp_mem _ _ hf hg := hg.comp hf

/-- `subcatOpenEmbeddings P` respects isomorphisms. -/
instance instRespectsIsoSubcatOpenEmbeddings (P : ObjectProperty TopCat.{u}) :
    (subcatOpenEmbeddings P).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    (TopCat.homeoOfIso (asIso f.hom)).isOpenEmbedding

/-- `subcatClosedEmbeddings P` contains identities and is closed under composition. -/
instance instIsMultiplicativeSubcatClosedEmbeddings (P : ObjectProperty TopCat.{u}) :
    (subcatClosedEmbeddings P).IsMultiplicative where
  id_mem _ := (subcatClosedEmbeddings_iff).mpr Topology.IsClosedEmbedding.id
  comp_mem _ _ hf hg :=
    (subcatClosedEmbeddings_iff).mpr
      ((subcatClosedEmbeddings_iff.mp hg).comp (subcatClosedEmbeddings_iff.mp hf))

/-- `subcatClosedEmbeddings P` respects isomorphisms. -/
instance instRespectsIsoSubcatClosedEmbeddings (P : ObjectProperty TopCat.{u}) :
    (subcatClosedEmbeddings P).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    (subcatClosedEmbeddings_iff).mpr (TopCat.homeoOfIso (asIso f.hom)).isClosedEmbedding

/-- Every injective morphism in a full subcategory of `TopCat.{u}` is a categorical
monomorphism. -/
theorem mono_of_injective {P : ObjectProperty TopCat.{u}} {X Y : P.FullSubcategory}
    (f : X ⟶ Y) (hf : Function.Injective f.hom) : Mono f :=
  ⟨fun _ _ hgh ↦ P.hom_ext <| TopCat.ext fun w ↦ hf <| congr(($hgh).hom w)⟩

/-- Every open embedding in `P.FullSubcategory` is an embedding. -/
theorem subcatOpenEmbeddings_le_subcatEmbeddings (P : ObjectProperty TopCat.{u}) :
    subcatOpenEmbeddings P ≤ subcatEmbeddings P :=
  fun _ _ _ hf ↦ (subcatOpenEmbeddings_iff.mp hf).isEmbedding

/-- Every closed embedding in `P.FullSubcategory` is an embedding. -/
theorem subcatClosedEmbeddings_le_subcatEmbeddings (P : ObjectProperty TopCat.{u}) :
    subcatClosedEmbeddings P ≤ subcatEmbeddings P :=
  fun _ _ _ hf ↦ (subcatClosedEmbeddings_iff.mp hf).isEmbedding

/-- Every embedding in `P.FullSubcategory` is a categorical monomorphism. -/
theorem subcatEmbeddings_le_monomorphisms (P : ObjectProperty TopCat.{u}) :
    subcatEmbeddings P ≤ MorphismProperty.monomorphisms P.FullSubcategory :=
  fun _ _ f hf ↦ mono_of_injective f (subcatEmbeddings_iff.mp hf).injective

end SeparationSubcategories

section Epireflections

private structure QuotRaw (X : TopCat.{u}) : Type u where
  rel : X → X → Prop
  top : TopologicalSpace (Quot rel)

private structure QuotSpace {X : TopCat.{u}} (q : QuotRaw X) : Type u where
  val : Quot q.rel

private local instance instTopologicalSpaceQuotSpace {X : TopCat.{u}} (q : QuotRaw X) :
    TopologicalSpace (QuotSpace q) :=
  q.top.induced QuotSpace.val

private def QuotIdx (P : ObjectProperty TopCat.{u}) (X : TopCat.{u}) : Type u :=
  { q : QuotRaw X //
      Continuous (fun x : X ↦ (⟨Quot.mk q.rel x⟩ : QuotSpace q)) ∧ P (TopCat.of (QuotSpace q)) }

private def diagToQuotProd (P : ObjectProperty TopCat.{u}) (X : TopCat.{u}) :
    C(X, ∀ i : QuotIdx P X, QuotSpace i.1) :=
  ⟨fun x i ↦ ⟨Quot.mk i.1.rel x⟩, continuous_pi fun i ↦ i.2.1⟩

private def epireflectionTop (P : ObjectProperty TopCat.{u}) (X : TopCat.{u}) : TopCat.{u} :=
  TopCat.of (Set.range (diagToQuotProd P X))

private theorem prop_epireflectionTop (P : ObjectProperty TopCat.{u})
    (hProd : ∀ (I : Type u) (Y : I → TopCat.{u}), (∀ i, P (Y i)) → P (TopCat.of (∀ i, Y i)))
    (hEmb : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), Topology.IsEmbedding f → P Y → P X)
    (X : TopCat.{u}) : P (epireflectionTop P X) := by
  have hPprod : P (TopCat.of (∀ i : QuotIdx P X, TopCat.of (QuotSpace i.1))) :=
    hProd (QuotIdx P X) (fun i ↦ TopCat.of (QuotSpace i.1)) (fun i ↦ i.2.2)
  exact hEmb (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    Topology.IsEmbedding.subtypeVal hPprod

private def epireflectionUnit (P : ObjectProperty TopCat.{u}) (X : TopCat.{u}) :
    X ⟶ epireflectionTop P X :=
  TopCat.ofHom ⟨Set.rangeFactorization (diagToQuotProd P X),
    (diagToQuotProd P X).continuous.rangeFactorization⟩

private theorem surjective_epireflectionUnit (P : ObjectProperty TopCat.{u}) (X : TopCat.{u}) :
    Function.Surjective (epireflectionUnit P X) :=
  Set.rangeFactorization_surjective

private theorem exists_factor_epireflectionUnit (P : ObjectProperty TopCat.{u})
    (hEmb : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), Topology.IsEmbedding f → P Y → P X)
    {X Y : TopCat.{u}} (hY : P Y) (g : X ⟶ Y) :
    ∃ u : epireflectionTop P X ⟶ Y, epireflectionUnit P X ≫ u = g := by
  let r : X → X → Prop := fun x₁ x₂ ↦ g x₁ = g x₂
  let e : Quot r → Y := Quot.lift g (fun _ _ h ↦ h)
  have he_inj : Function.Injective e := by
    intro q₁ q₂ hq
    induction q₁ using Quot.ind with | mk x₁ => ?_
    induction q₂ using Quot.ind with | mk x₂ => ?_
    exact Quot.sound hq
  let q₀ : QuotRaw X := ⟨r, Y.str.induced e⟩
  have he_emb : Topology.IsEmbedding (fun p : QuotSpace q₀ ↦ e p.val) :=
    { eq_induced := by
        exact induced_compose (tγ := Y.str) (f := (QuotSpace.val : QuotSpace q₀ → Quot r)) (g := e)
      injective := fun a b hab ↦ by cases a; cases b; congr 1; exact he_inj hab }
  have hPq : P (TopCat.of (QuotSpace q₀)) :=
    hEmb (TopCat.ofHom ⟨fun p : QuotSpace q₀ ↦ e p.val, he_emb.continuous⟩) he_emb hY
  have hmk_cont : Continuous (fun x : X ↦ (⟨Quot.mk q₀.rel x⟩ : QuotSpace q₀)) :=
    he_emb.continuous_iff.mpr g.hom.continuous
  let i₀ : QuotIdx P X := ⟨q₀, hmk_cont, hPq⟩
  have hu_cont : Continuous (fun z : Set.range (diagToQuotProd P X) ↦ e (z.1 i₀).val) :=
    he_emb.continuous.comp ((continuous_apply i₀).comp continuous_subtype_val)
  refine ⟨TopCat.ofHom ⟨fun z ↦ e (z.1 i₀).val, hu_cont⟩, ?_⟩
  ext x
  rfl

/-- Every full subcategory `P` of `TopCat.{u}` closed under small products and topological
embeddings is reflective in `TopCat.{u}`. -/
@[instance_reducible]
noncomputable def reflective_of_closed_products_embeddings (P : ObjectProperty TopCat.{u})
    (hProd : ∀ (I : Type u) (Y : I → TopCat.{u}), (∀ i, P (Y i)) → P (TopCat.of (∀ i, Y i)))
    (hEmb : ∀ ⦃X Y : TopCat.{u}⦄ (f : X ⟶ Y), Topology.IsEmbedding f → P Y → P X) :
    Reflective P.ι := by
  let R₀ (X : TopCat.{u}) : P.FullSubcategory :=
    ⟨epireflectionTop P X, prop_epireflectionTop P hProd hEmb X⟩
  let η (X : TopCat.{u}) : X ⟶ P.ι.obj (R₀ X) := epireflectionUnit P X
  let e (X : TopCat.{u}) (Y : P.FullSubcategory) : (R₀ X ⟶ Y) ≃ (X ⟶ P.ι.obj Y) :=
    { toFun := fun u ↦ η X ≫ u.hom
      invFun := fun g ↦
        ObjectProperty.homMk (exists_factor_epireflectionUnit P hEmb Y.property g).choose
      left_inv := fun u ↦ by
        apply P.hom_ext
        ext z
        obtain ⟨x, rfl⟩ := surjective_epireflectionUnit P X z
        have hspec := (exists_factor_epireflectionUnit P hEmb Y.property (η X ≫ u.hom)).choose_spec
        exact congr(($hspec) x)
      right_inv := fun g ↦
        (exists_factor_epireflectionUnit P hEmb Y.property g).choose_spec }
  have he : ∀ (X : TopCat.{u}) (Y Z : P.FullSubcategory) (f : Y ⟶ Z) (u : R₀ X ⟶ Y),
      e X Z (u ≫ f) = e X Y u ≫ P.ι.map f :=
    fun X _ _ f u ↦ (Category.assoc (η X) u.hom f.hom).symm
  exact ⟨Adjunction.leftAdjointOfEquiv e he, Adjunction.adjunctionOfEquivLeft e he⟩

/-- `Top0Cat` (`T₀` spaces) is a reflective full subcategory of `TopCat.{u}`. -/
noncomputable instance instReflectiveIsTop0 : Reflective isTop0.{u}.ι :=
  reflective_of_closed_products_embeddings isTop0
    (fun _ Y hY ↦ by
      have : ∀ i, T0Space (Y i) := fun i ↦ isTop0_iff.mp (hY i)
      exact isTop0_iff.mpr inferInstance)
    (fun _ _ _ hf hY ↦ by
      have : T0Space _ := isTop0_iff.mp hY
      exact isTop0_iff.mpr hf.t0Space)

/-- `Top1Cat` (`T₁` spaces) is a reflective full subcategory of `TopCat.{u}`. -/
noncomputable instance instReflectiveIsTop1 : Reflective isTop1.{u}.ι :=
  reflective_of_closed_products_embeddings isTop1
    (fun _ Y hY ↦ by
      have : ∀ i, T1Space (Y i) := fun i ↦ isTop1_iff.mp (hY i)
      exact isTop1_iff.mpr inferInstance)
    (fun _ _ _ hf hY ↦ by
      have : T1Space _ := isTop1_iff.mp hY
      exact isTop1_iff.mpr hf.t1Space)

/-- `HausCat` (`T₂` spaces) is a reflective full subcategory of `TopCat.{u}`. -/
noncomputable instance instReflectiveIsHaus : Reflective isHaus.{u}.ι :=
  reflective_of_closed_products_embeddings isHaus
    (fun _ Y hY ↦ by
      have : ∀ i, T2Space (Y i) := fun i ↦ isHaus_iff.mp (hY i)
      exact isHaus_iff.mpr inferInstance)
    (fun _ _ _ hf hY ↦ by
      have : T2Space _ := isHaus_iff.mp hY
      exact isHaus_iff.mpr hf.t2Space)

/-- `TychCat` (`T₃.₅` spaces) is a reflective full subcategory of `TopCat.{u}`. -/
noncomputable instance instReflectiveIsTych : Reflective isTych.{u}.ι :=
  reflective_of_closed_products_embeddings isTych
    (fun _ Y hY ↦ by
      have : ∀ i, T35Space (Y i) := fun i ↦ isTych_iff.mp (hY i)
      exact isTych_iff.mpr inferInstance)
    (fun _ _ _ hf hY ↦ by
      have : T35Space _ := isTych_iff.mp hY
      exact isTych_iff.mpr hf.t35Space)

/-- In any full reflective subcategory of `TopCat.{u}`, every categorical monomorphism is
injective on underlying points. -/
theorem mono_imp_injective_of_reflective {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) [Mono f] : Function.Injective f.hom := by
  let T : P.FullSubcategory := (reflector P.ι).obj (TopCat.of PUnit.{u + 1})
  let t₀ : T.obj := ((reflectorAdjunction P.ι).unit.app (TopCat.of PUnit.{u + 1})) PUnit.unit
  intro x₁ x₂ hx
  let g₁ : T ⟶ X := ObjectProperty.homMk (TopCat.const x₁)
  let g₂ : T ⟶ X := ObjectProperty.homMk (TopCat.const x₂)
  have hgf : g₁ ≫ f = g₂ ≫ f := P.hom_ext <| TopCat.ext fun _ ↦ hx
  have hg : g₁ = g₂ := (cancel_mono f).mp hgf
  exact congr(($hg).hom t₀)

/-- In any full reflective subcategory of `TopCat.{u}`, a morphism is monic if and only if its
underlying continuous map is injective. -/
theorem mono_iff_injective_of_reflective {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : Mono f ↔ Function.Injective f.hom :=
  ⟨fun _ ↦ mono_imp_injective_of_reflective f, mono_of_injective f⟩

/-- For a diagram `D : J ⥤ P.FullSubcategory` in a full reflective subcategory of `TopCat.{u}` and
a cocone `c` of `D ⋙ P.ι` in `TopCat.{u}`, `reflectorCocone` is the cocone of `D` with point
`(reflector P.ι).obj c.pt` and legs `c.ι.app j ≫ η_{c.pt}`. -/
noncomputable abbrev reflectorCocone {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {J : Type*} [Category* J] (D : J ⥤ P.FullSubcategory) (c : Cocone (D ⋙ P.ι)) : Cocone D where
  pt := (reflector P.ι).obj c.pt
  ι :=
    { app := fun j ↦ ObjectProperty.homMk (c.ι.app j ≫ (reflectorAdjunction P.ι).unit.app c.pt)
      naturality := fun _ _ u ↦ by
        apply P.hom_ext
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk]
        rw [← Category.assoc]
        exact congrArg (· ≫ (reflectorAdjunction P.ι).unit.app c.pt) (c.w u) }

theorem reflectorCocone_pt {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {J : Type*} [Category* J] (D : J ⥤ P.FullSubcategory) (c : Cocone (D ⋙ P.ι)) :
    (reflectorCocone D c).pt = (reflector P.ι).obj c.pt :=
  rfl

theorem reflectorCocone_ι_app_hom {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {J : Type*} [Category* J] (D : J ⥤ P.FullSubcategory) (c : Cocone (D ⋙ P.ι)) (j : J) :
    ((reflectorCocone D c).ι.app j).hom =
      c.ι.app j ≫ (reflectorAdjunction P.ι).unit.app c.pt :=
  rfl

/-- If `c` is a colimit cocone of `D ⋙ P.ι` in `TopCat.{u}`, then `reflectorCocone D c` is a
colimit cocone of `D` in `P.FullSubcategory`. -/
noncomputable def isColimitReflectorCocone {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {J : Type*} [Category* J] (D : J ⥤ P.FullSubcategory) {c : Cocone (D ⋙ P.ι)}
    (hc : IsColimit c) : IsColimit (reflectorCocone D c) where
  desc s := ((reflectorAdjunction P.ι).homEquiv c.pt s.pt).symm (hc.desc (P.ι.mapCocone s))
  fac s j := by
    apply P.hom_ext
    let v := ((reflectorAdjunction P.ι).homEquiv c.pt s.pt).symm (hc.desc (P.ι.mapCocone s))
    have hunit : (reflectorAdjunction P.ι).unit.app c.pt ≫ P.ι.map v =
        hc.desc (P.ι.mapCocone s) := by
      simpa only [(reflectorAdjunction P.ι).homEquiv_unit] using
        ((reflectorAdjunction P.ι).homEquiv c.pt s.pt).apply_symm_apply (hc.desc (P.ι.mapCocone s))
    change c.ι.app j ≫ ((reflectorAdjunction P.ι).unit.app c.pt ≫ P.ι.map v) = (s.ι.app j).hom
    rw [hunit]
    exact hc.fac (P.ι.mapCocone s) j
  uniq s m hm := by
    apply ((reflectorAdjunction P.ι).homEquiv c.pt s.pt).injective
    rw [Equiv.apply_symm_apply, (reflectorAdjunction P.ι).homEquiv_unit]
    refine hc.uniq (P.ι.mapCocone s) _ fun j ↦ ?_
    have hmj := congrArg InducedCategory.Hom.hom (hm j)
    dsimp [ObjectProperty.homMk] at hmj ⊢
    rwa [Category.assoc] at hmj

end Epireflections

section ReflectionUnitBijectivity

private theorem bijective_unit_of_preservesColimitFactorization
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {J : Type u} [Preorder J] [IsDirected J (· ≤ ·)]
    {D : J ⥤ P.FullSubcategory} {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c)
    {X : P.FullSubcategory} (hXne : Nonempty X.obj)
    (hfac : PreservesColimitFactorization D (reflectorCocone D c) X) :
    Function.Bijective ((reflectorAdjunction P.ι).unit.app c.pt) := by
  obtain ⟨x₀⟩ := hXne
  let ηZ := (reflectorAdjunction P.ι).unit.app c.pt
  constructor
  · intro z₁ z₂ hz
    have hc_type : IsColimit ((forget TopCat).mapCocone c) :=
      isColimitOfPreserves (forget TopCat) hc
    obtain ⟨i₁, a₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₁
    obtain ⟨i₂, a₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₂
    dsimp at a₁ a₂ hz ⊢
    obtain ⟨i, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
    let b₁ : (D.obj i).obj := (D.map (homOfLE hi₁)).hom a₁
    let b₂ : (D.obj i).obj := (D.map (homOfLE hi₂)).hom a₂
    have hb₁ : c.ι.app i b₁ = c.ι.app i₁ a₁ := congr($(c.w (homOfLE hi₁)) a₁)
    have hb₂ : c.ι.app i b₂ = c.ι.app i₂ a₂ := congr($(c.w (homOfLE hi₂)) a₂)
    let g₁ : X ⟶ D.obj i := ObjectProperty.homMk (TopCat.const b₁)
    let g₂ : X ⟶ D.obj i := ObjectProperty.homMk (TopCat.const b₂)
    have hgg : g₁ ≫ (reflectorCocone D c).ι.app i = g₂ ≫ (reflectorCocone D c).ι.app i := by
      apply P.hom_ext
      ext x
      change ηZ (c.ι.app i b₁) = ηZ (c.ι.app i b₂)
      rw [hb₁, hb₂]
      exact hz
    obtain ⟨j, hij, heq⟩ := hfac.exists_eq g₁ g₂ hgg
    have hmap : (D.map hij).hom b₁ = (D.map hij).hom b₂ := congr(($heq).hom x₀)
    have hw₁ : c.ι.app j ((D.map hij).hom b₁) = c.ι.app i b₁ := congr($(c.w hij) b₁)
    have hw₂ : c.ι.app j ((D.map hij).hom b₂) = c.ι.app i b₂ := congr($(c.w hij) b₂)
    rw [← hb₁, ← hw₁, hmap, hw₂, hb₂]
  · intro y
    let f : X ⟶ (reflector P.ι).obj c.pt := ObjectProperty.homMk (TopCat.const y)
    obtain ⟨i, g, hg⟩ := hfac.exists_hom f
    exact ⟨c.ι.app i (g.hom x₀), congr(($hg).hom x₀)⟩

/-- If a full reflective subcategory `P` of `TopCat.{u}` contains a nonempty space `X` that is
finitely generated relative to `M`, then for every directed poset diagram `D` in `P` with
connecting morphisms in `M` and colimit `(c, hc)` in `TopCat.{u}`, the reflection unit
`η_{c.pt} : c.pt ⟶ R(c.pt)` is bijective. -/
theorem bijective_unit_of_isFinitelyGeneratedWRT {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {M : MorphismProperty P.FullSubcategory} {X : P.FullSubcategory}
    (hXne : Nonempty X.obj) (hX : IsFinitelyGeneratedWRT.{u} M X)
    {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {D : I ⥤ P.FullSubcategory} (hD : DiagramIn M D)
    {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c) :
    Function.Bijective ((reflectorAdjunction P.ι).unit.app c.pt) :=
  bijective_unit_of_preservesColimitFactorization hc hXne
    (isFinitelyGeneratedWRT_iff.mp hX I D hD (reflectorCocone D c) (isColimitReflectorCocone D hc))

/-- Continuous-chain analogue of `bijective_unit_of_isFinitelyGeneratedWRT`: if `P` contains a
nonempty space `X` that is finitely small relative to `M`, then for every continuous chain `D` in
`P` with connecting maps in `M` and colimit `(c, hc)` in `TopCat.{u}`, the reflection unit
`η_{c.pt}` is bijective. -/
theorem bijective_unit_of_isFinitelySmallWRT {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {M : MorphismProperty P.FullSubcategory} {X : P.FullSubcategory}
    (hXne : Nonempty X.obj) (hX : IsFinitelySmallWRT.{u} M X)
    {J : Type u} [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
    {D : J ⥤ P.FullSubcategory} [D.IsWellOrderContinuous] (hD : DiagramIn M D)
    {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c) :
    Function.Bijective ((reflectorAdjunction P.ι).unit.app c.pt) :=
  bijective_unit_of_preservesColimitFactorization hc hXne
    (isFinitelySmallWRT_iff.mp hX J D hD (reflectorCocone D c) (isColimitReflectorCocone D hc))

/-- If a full reflective subcategory `P` of `TopCat.{u}` contains a nonempty finitely generated
object, then for every directed diagram of monomorphisms in `P` with colimit `(c, hc)` in
`TopCat.{u}`, the reflection unit `η_{c.pt}` is bijective. -/
theorem bijective_unit_of_isFinitelyGeneratedObj {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {X : P.FullSubcategory} (hXne : Nonempty X.obj) (hX : IsFinitelyGeneratedObj.{u} X)
    {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {D : I ⥤ P.FullSubcategory} (hD : DiagramIn (MorphismProperty.monomorphisms _) D)
    {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c) :
    Function.Bijective ((reflectorAdjunction P.ι).unit.app c.pt) :=
  bijective_unit_of_isFinitelyGeneratedWRT hXne (isFinitelyGeneratedObj_iff.mp hX) hD hc

/-- Reflection-unit bijectivity for directed diagrams of embeddings in a full reflective
subcategory `P` of `TopCat.{u}` containing a nonempty space finitely generated relative to
embeddings. -/
theorem bijective_unit_of_isFinitelyGeneratedWRT_embeddings
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] {X : P.FullSubcategory}
    (hXne : Nonempty X.obj) (hX : IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X)
    {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {D : I ⥤ P.FullSubcategory} (hD : DiagramIn (subcatEmbeddings P) D)
    {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c) :
    Function.Bijective ((reflectorAdjunction P.ι).unit.app c.pt) :=
  bijective_unit_of_isFinitelyGeneratedWRT hXne hX hD hc

/-- Reflection-unit bijectivity for directed diagrams of open embeddings in a full reflective
subcategory `P` of `TopCat.{u}` containing a nonempty space finitely generated relative to open
embeddings. -/
theorem bijective_unit_of_isFinitelyGeneratedWRT_openEmbeddings
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] {X : P.FullSubcategory}
    (hXne : Nonempty X.obj) (hX : IsFinitelyGeneratedWRT.{u} (subcatOpenEmbeddings P) X)
    {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {D : I ⥤ P.FullSubcategory} (hD : DiagramIn (subcatOpenEmbeddings P) D)
    {c : Cocone (D ⋙ P.ι)} (hc : IsColimit c) :
    Function.Bijective ((reflectorAdjunction P.ι).unit.app c.pt) :=
  bijective_unit_of_isFinitelyGeneratedWRT hXne hX hD hc

end ReflectionUnitBijectivity

end Papers.arxiv_2302_00050
