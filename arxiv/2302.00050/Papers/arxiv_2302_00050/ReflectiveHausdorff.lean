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

public import PaperLib.Topology.Separation.Ultraspace
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2302_00050.Defs
public import Papers.arxiv_2302_00050.ReflectiveSubcat
public import Papers.arxiv_2302_00050.SmoothnessTop

import PaperLib.Order.Domain.ChainComplete
import Mathlib.Basic.Denumerable
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Set
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.RelClasses
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Smallness in Reflective Subcategories Below `Top₁` and `Haus`

Formalization of Section 7.1 of Adámek–Hušek–Rosický–Tholen, *Smallness in Topology*
(`arXiv:2302.00050v1`, `main.tex:910-1018`), under standard Lean axioms:

1. **Standing closure properties of full reflective subcategories of `TopCat.{u}`**: limits, small
   and binary products, equalizers, retracts, terminal spaces; and, when containing
   `ULift.{u} Bool`, empty spaces, finite discrete spaces, binary coproducts, and reflection-unit
   embeddings (`ReflectiveClosure`).
2. **Theorem 7.1 & `TotDiscCat` witness**: in any reflective
   `P < isTop1` containing finite infima (`sSup`) of free ultraspaces, only the empty space is
   finitely generated; instantiated on `TotDiscCat` (`Theorem71`).
3. **Lemma 7.2**: omitting a discrete space forces only empty finitely
   generated/small objects w.r.t. embeddings; otherwise `P` contains every Hausdorff space with
   finitely many accumulation points (`Lemma72`).
4. **Lemma 7.3**: cofinite dense-cover lemma on `NatStar` and construction of
   two uncountable disjoint dense subsets `P, Q ⊆ NatStar` (`Lemma73`).
5. **Theorem 7.4**: for `P ≤ isHaus` containing `ULift.{u} Bool`, an object is finitely generated
   w.r.t. embeddings iff empty (`Theorem74`).

## Source correspondence

- `arXiv:2302.00050v1`, Section 7 (`main.tex:916-923`): reflective closure lemmas.
- `arXiv:2302.00050v1`, Theorem 7.1 (, `main.tex:933-944`):
  `isFinitelyGeneratedObj_iff_isEmpty_of_lt_isTop1`, `isTotDisc`, `TotDiscCat`,
  `isFinitelyGeneratedObj_totDiscCat_iff`.
- `arXiv:2302.00050v1`, Lemma 7.2 (, `main.tex:953-968`):
  `isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_not_discrete`,
  `isFinitelySmallWRT_embeddings_iff_isEmpty_of_not_discrete`, `accPt_top_iff_not_isOpen_singleton`,
  `prop_of_t2Space_finite_accPt`.
- `arXiv:2302.00050v1`, Lemma 7.3 (, `main.tex:975-987`): `NatStar`,
  `finite_compl_biUnion_of_dense_natStar`, `exists_uncountable_disjoint_dense_natStar`.
- `arXiv:2302.00050v1`, Theorem 7.4 (`main.tex:992-1018`):
  `isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_le_isHaus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Topology TopologicalSpace Cardinal

universe u

private noncomputable def isInitial_of_isEmpty_subcat {P : ObjectProperty TopCat.{u}}
    {X : P.FullSubcategory} (hX : IsEmpty X.obj) : IsInitial X where
  desc _ := ObjectProperty.homMk
    (TopCat.ofHom ⟨hX.elim, continuous_iff_continuousAt.mpr hX.elim⟩)
  fac _ j := j.as.elim
  uniq _ _ _ := P.hom_ext <| TopCat.ext fun x ↦ hX.elim x

/-! ### Standing Closure Lemmas for Full Reflective Subcategories of `TopCat` -/

section ReflectiveClosure

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` is closed under limits
of every shape `J` for which `TopCat.{u}` has limits. -/
theorem isClosedUnderLimitsOfShape_of_reflective (P : ObjectProperty TopCat.{u})
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (J : Type*) [Category* J] [HasLimitsOfShape J TopCat.{u}] :
    P.IsClosedUnderLimitsOfShape J :=
  have : HasLimitsOfShape J P.FullSubcategory := hasLimitsOfShape_of_reflective P.ι
  ObjectProperty.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι P J

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` contains the vertex of
any limit cone whose diagram takes values in `P`. -/
theorem prop_of_isLimit_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {J : Type*} [Category* J] [HasLimitsOfShape J TopCat.{u}]
    {F : J ⥤ TopCat.{u}} {c : Cone F} (hc : IsLimit c) (hF : ∀ j, P (F.obj j)) :
    P c.pt :=
  have := isClosedUnderLimitsOfShape_of_reflective P J
  P.prop_of_isLimit hc hF

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` is closed under limits
of diagrams in `P`. -/
theorem prop_limit_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {J : Type*} [Category* J] [HasLimitsOfShape J TopCat.{u}]
    (F : J ⥤ TopCat.{u}) (hF : ∀ j, P (F.obj j)) : P (limit F) :=
  have := isClosedUnderLimitsOfShape_of_reflective P J
  P.prop_limit F hF

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` is closed under small
products. -/
theorem prop_pi_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {I : Type u} (Y : I → TopCat.{u}) (hY : ∀ i, P (Y i)) :
    P (TopCat.of (∀ i, Y i)) :=
  prop_of_isLimit_of_reflective (TopCat.piFanIsLimit Y) fun j ↦ hY j.as

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` is closed under binary
products. -/
theorem prop_prod_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {X Y : TopCat.{u}} (hX : P X) (hY : P Y) : P (TopCat.of (X × Y)) :=
  prop_of_isLimit_of_reflective (TopCat.prodBinaryFanIsLimit X Y) fun j ↦ by
    rcases j with ⟨_ | _⟩ <;> assumption

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` is closed under
equalizers. -/
theorem prop_equalizer_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {X Y : TopCat.{u}} (f g : X ⟶ Y) (hX : P X) (hY : P Y) : P (equalizer f g) :=
  prop_limit_of_reflective (parallelPair f g) fun j ↦ by cases j <;> assumption

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` is closed under
retracts. -/
theorem prop_of_retract_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {X Y : TopCat.{u}} (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X) (hY : P Y) : P X := by
  let t : IsSplitEqualizer (r ≫ s) (𝟙 Y) s :=
    { leftRetraction := r, rightRetraction := 𝟙 Y,
      condition := by rw [← Category.assoc, hsr, Category.id_comp, Category.comp_id],
      ι_leftRetraction := hsr, bottom_rightRetraction := Category.id_comp _,
      top_rightRetraction := Category.comp_id _ }
  exact prop_of_isLimit_of_reflective t.isEqualizer fun j ↦ by cases j <;> exact hY

/-- Any isomorphism-closed full reflective subcategory of `TopCat.{u}` contains every singleton
(`Unique`) space. -/
theorem prop_unique_of_reflective (P : ObjectProperty TopCat.{u})
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (X : Type u) [TopologicalSpace X] [Unique X] : P (TopCat.of X) := by
  let c : Cone (Functor.empty.{0} TopCat.{u}) :=
    { pt := TopCat.of X, π := { app := fun j ↦ j.as.elim, naturality := fun j _ _ ↦ j.as.elim } }
  let hc : IsLimit c :=
    { lift := fun _ ↦ TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩,
      fac := fun _ j ↦ j.as.elim, uniq := fun _ _ _ ↦ TopCat.ext fun _ ↦ Subsingleton.elim _ _ }
  exact prop_of_isLimit_of_reflective hc fun j ↦ j.as.elim

/-- If a full reflective subcategory `P` of `TopCat.{u}` contains the two-point discrete space
`ULift.{u} Bool`, then `P` contains every empty space. -/
theorem prop_isEmpty_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hD : P (TopCat.of (ULift.{u} Bool))) (X : TopCat.{u}) [IsEmpty X] : P X := by
  let R := (reflector P.ι).obj X; let η := (reflectorAdjunction P.ι).unit.app X
  have hREmp : IsEmpty R.obj := ⟨fun y ↦ by
    let D : P.FullSubcategory := ⟨TopCat.of (ULift.{u} Bool), hD⟩
    let f₀ : R ⟶ D := ObjectProperty.homMk (TopCat.const (ULift.up false))
    let f₁ : R ⟶ D := ObjectProperty.homMk (TopCat.const (ULift.up true))
    have heq : f₀ = f₁ := ((reflectorAdjunction P.ι).homEquiv X D).injective <| by
      simpa only [(reflectorAdjunction P.ι).homEquiv_unit] using
        (TopCat.ext fun x ↦ IsEmpty.elim ‹IsEmpty X› x : η ≫ P.ι.map f₀ = η ≫ P.ι.map f₁)
    exact Bool.false_ne_true (congrArg ULift.down (congr(($heq).hom y)))⟩
  exact P.prop_of_iso (TopCat.isoOfHomeo (Homeomorph.empty : X ≃ₜ R.obj)).symm R.property

/-- If a full reflective subcategory `P` of `TopCat.{u}` contains `ULift.{u} Bool`, then `P`
contains every finite discrete space. -/
theorem prop_finite_discrete_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hD : P (TopCat.of (ULift.{u} Bool)))
    (X : Type u) [TopologicalSpace X] [Finite X] [DiscreteTopology X] : P (TopCat.of X) := by
  by_cases hEmp : IsEmpty X
  · exact prop_isEmpty_of_reflective hD (TopCat.of X)
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hEmp; classical
    let s : TopCat.of X ⟶ TopCat.of (X → ULift.{u} Bool) :=
      TopCat.ofHom ⟨fun x y ↦ ULift.up (decide (x = y)), continuous_of_discreteTopology⟩
    let r : TopCat.of (X → ULift.{u} Bool) ⟶ TopCat.of X := TopCat.ofHom
      ⟨fun f ↦ if h : ∃ x : X, (f x).down = true then h.choose else x₀,
        continuous_of_discreteTopology⟩
    have hsr : s ≫ r = 𝟙 (TopCat.of X) := by
      ext x; have hex : ∃ z : X, (s x z).down = true := ⟨x, by simp [s]⟩
      change (if h : ∃ z : X, (s x z).down = true then h.choose else x₀) = x
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (decide_eq_true_iff.mp hex.choose_spec).symm
    exact prop_of_retract_of_reflective s r hsr (prop_pi_of_reflective _ fun _ ↦ hD)

/-- If a full reflective subcategory `P` of `TopCat.{u}` contains `ULift.{u} Bool`, then `P` is
closed under binary coproducts `X ⊕ Y`. -/
theorem prop_sum_of_reflective {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hD : P (TopCat.of (ULift.{u} Bool)))
    {X Y : TopCat.{u}} (hX : P X) (hY : P Y) : P (TopCat.of (X ⊕ Y)) := by
  by_cases hXe : IsEmpty X
  · exact P.prop_of_iso (TopCat.isoOfHomeo (Homeomorph.emptySum Y X)).symm hY
  by_cases hYe : IsEmpty Y
  · exact P.prop_of_iso (TopCat.isoOfHomeo (Homeomorph.sumEmpty X Y)).symm hX
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hXe; obtain ⟨y₀⟩ := not_isEmpty_iff.mp hYe
  let Z := TopCat.of (X ⊕ Y); let R := (reflector P.ι).obj Z
  let η := (reflectorAdjunction P.ι).unit.app Z
  let D : P.FullSubcategory := ⟨TopCat.of (ULift.{u} Bool), hD⟩
  let chi₀ : Z ⟶ P.ι.obj D := TopCat.ofHom ⟨Sum.elim (fun _ ↦ ULift.up false)
    (fun _ ↦ ULift.up true), continuous_const.sumElim continuous_const⟩
  let pX₀ : Z ⟶ X := TopCat.ofHom ⟨Sum.elim id (fun _ ↦ x₀), continuous_id.sumElim continuous_const⟩
  let pY₀ : Z ⟶ Y := TopCat.ofHom ⟨Sum.elim (fun _ ↦ y₀) id, continuous_const.sumElim continuous_id⟩
  let chi : R ⟶ D := ((reflectorAdjunction P.ι).homEquiv Z D).symm chi₀
  let pX : R ⟶ ⟨X, hX⟩ := ((reflectorAdjunction P.ι).homEquiv Z ⟨X, hX⟩).symm pX₀
  let pY : R ⟶ ⟨Y, hY⟩ := ((reflectorAdjunction P.ι).homEquiv Z ⟨Y, hY⟩).symm pY₀
  have hunit : ∀ (W : P.FullSubcategory) (f : Z ⟶ P.ι.obj W),
      η ≫ P.ι.map (((reflectorAdjunction P.ι).homEquiv Z W).symm f) = f := fun W f ↦ by
    simpa only [(reflectorAdjunction P.ι).homEquiv_unit] using
      ((reflectorAdjunction P.ι).homEquiv Z W).apply_symm_apply f
  have hchi : η ≫ P.ι.map chi = chi₀ := hunit D chi₀
  have hpX : η ≫ P.ι.map pX = pX₀ := hunit ⟨X, hX⟩ pX₀
  have hpY : η ≫ P.ι.map pY = pY₀ := hunit ⟨Y, hY⟩ pY₀
  let rFun : R.obj → X ⊕ Y :=
    fun z ↦ if (chi.hom z).down = false then Sum.inl (pX.hom z) else Sum.inr (pY.hom z)
  have hrCont : Continuous rFun := continuous_def.mpr fun W hW ↦ by
    have hpre : rFun ⁻¹' W =
        (((fun z ↦ (chi.hom z).down) ⁻¹' {false}) ∩ pX.hom ⁻¹' (Sum.inl ⁻¹' W)) ∪
        (((fun z ↦ (chi.hom z).down) ⁻¹' {true}) ∩ pY.hom ⁻¹' (Sum.inr ⁻¹' W)) := by
      ext z; rcases hcz : (chi.hom z).down with _ | _ <;> simp [rFun, hcz]
    have hCD : Continuous fun z : R.obj ↦ (chi.hom z).down :=
      continuous_uliftDown.comp chi.hom.hom.continuous
    rw [hpre]
    exact (((isOpen_discrete _).preimage hCD).inter
      ((hW.preimage continuous_inl).preimage pX.hom.hom.continuous)).union
      (((isOpen_discrete _).preimage hCD).inter
        ((hW.preimage continuous_inr).preimage pY.hom.hom.continuous))
  have hret : η ≫ TopCat.ofHom ⟨rFun, hrCont⟩ = 𝟙 Z := by
    ext w; rcases w with x | y
    · have hc : (chi.hom (η (Sum.inl x))).down = false :=
        congrArg ULift.down (congr($hchi (Sum.inl x)))
      have hx : pX.hom (η (Sum.inl x)) = x := congr($hpX (Sum.inl x))
      change rFun (η (Sum.inl x)) = Sum.inl x; simp [rFun, hc, hx]
    · have hc : (chi.hom (η (Sum.inr y))).down = true :=
        congrArg ULift.down (congr($hchi (Sum.inr y)))
      have hy : pY.hom (η (Sum.inr y)) = y := congr($hpY (Sum.inr y))
      change rFun (η (Sum.inr y)) = Sum.inr y; simp [rFun, hc, hy]
  exact prop_of_retract_of_reflective η (TopCat.ofHom ⟨rFun, hrCont⟩) hret R.property

/-- If `X` admits a topological embedding into a space `Y` lying in a reflective subcategory `P`,
then the reflection unit `η_X : X ⟶ P.ι.obj ((reflector P.ι).obj X)` is a topological
embedding. -/
theorem isEmbedding_unit_of_isEmbedding {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    {X Y : TopCat.{u}} (e : X ⟶ Y) (he : Topology.IsEmbedding e) (hY : P Y) :
    Topology.IsEmbedding ((reflectorAdjunction P.ι).unit.app X) := by
  let g : (reflector P.ι).obj X ⟶ ⟨Y, hY⟩ := ((reflectorAdjunction P.ι).homEquiv X ⟨Y, hY⟩).symm e
  have hg : (reflectorAdjunction P.ι).unit.app X ≫ P.ι.map g = e := by
    simpa only [(reflectorAdjunction P.ι).homEquiv_unit] using
      ((reflectorAdjunction P.ι).homEquiv X ⟨Y, hY⟩).apply_symm_apply e
  exact Topology.IsEmbedding.of_comp
    ((reflectorAdjunction P.ι).unit.app X).hom.continuous g.hom.hom.continuous
    ((by simpa only [← TopCat.coe_comp] using congrArg (fun (f : X ⟶ Y) ↦ (f : X → Y)) hg :
      (P.ι.map g : ((reflector P.ι).obj X).obj → Y) ∘
        ((reflectorAdjunction P.ι).unit.app X) = e) ▸ he)

/-- If `X` embeds into a space in an isomorphism-closed reflective subcategory `P` and the
reflection unit `η_X` is bijective, then `X` lies in `P`. -/
theorem prop_of_bijective_unit_of_isEmbedding {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    {X Y : TopCat.{u}} (e : X ⟶ Y) (he : Topology.IsEmbedding e) (hY : P Y)
    (hbij : Function.Bijective ((reflectorAdjunction P.ι).unit.app X)) : P X :=
  P.prop_of_iso (TopCat.isoOfHomeo
    ((isEmbedding_unit_of_isEmbedding e he hY).toHomeomorphOfSurjective hbij.surjective)).symm
    ((reflector P.ι).obj X).property

end ReflectiveClosure

/-! ### Section 7.1: Theorem 7.1 and Totally Disconnected Non-Vacuity Witness -/

section Theorem71

private theorem bijective_unit_of_isFinitelyGeneratedObj_top1
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι]
    (hfinSup : ∀ (Y : Type u) (M : Set (TopologicalSpace Y)),
      M.Finite → (∀ u ∈ M, TopologicalSpace.IsFreeUltraspace u) → P (@TopCat.of Y (sSup M)))
    {X : P.FullSubcategory} (hXne : Nonempty X.obj) (hX : IsFinitelyGeneratedObj.{u} X)
    (Z : TopCat.{u}) [T1Space Z] :
    Function.Bijective ((reflectorAdjunction P.ι).unit.app Z) := by
  let U := {u : TopologicalSpace Z // TopologicalSpace.IsFreeUltraspace u ∧ u ≤ Z.str}
  let topOf (F : Finset U) : TopologicalSpace Z := sSup (Subtype.val '' (F : Set U))
  let D : Finset U ⥤ P.FullSubcategory :=
    { obj := fun F ↦ ⟨@TopCat.of Z (topOf F), hfinSup Z _ (F.finite_toSet.image _)
        (by rintro _ ⟨u, _, rfl⟩; exact u.2.1)⟩
      map := fun h ↦ ObjectProperty.homMk (@TopCat.ofHom Z Z (topOf _) (topOf _)
        (@ContinuousMap.mk Z Z (topOf _) (topOf _) id
          ((@continuous_id_iff_le Z (topOf _) (topOf _)).mpr
            (sSup_le_sSup (Set.image_mono (leOfHom h))))))
      map_id := fun _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have hD : DiagramIn (MorphismProperty.monomorphisms P.FullSubcategory) D :=
    diagramIn_iff.mpr fun _ _ _ ↦ mono_of_injective _ fun _ _ h ↦ h
  let c : Cocone (D ⋙ P.ι) :=
    { pt := Z
      ι := { app := fun F ↦ @TopCat.ofHom Z Z (topOf F) Z.str
                (@ContinuousMap.mk Z Z (topOf F) Z.str id ((@continuous_id_iff_le Z (topOf F)
                  Z.str).mpr (sSup_le fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2.2))),
              naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
  have hc : IsColimit c :=
    { desc := fun s ↦ TopCat.ofHom ⟨(s.ι.app ∅ : Z → s.pt), by
        have hs_eq : ∀ F : Finset U, ((s.ι.app F : Z → s.pt)) = (s.ι.app ∅ : Z → s.pt) :=
          fun F ↦ funext fun z ↦ congr($(s.w (homOfLE (Finset.empty_subset F))) z)
        refine continuous_def.mpr fun V hV ↦ ?_
        have hZ : Z.str = sSup {u : TopologicalSpace Z |
            TopologicalSpace.IsFreeUltraspace u ∧ u ≤ Z.str} :=
          TopologicalSpace.eq_sSup_isFreeUltraspace_of_t1Space Z.str inferInstance
        change @IsOpen Z Z.str ((s.ι.app ∅ : Z → s.pt) ⁻¹' V)
        rw [hZ, @isOpen_sSup_iff]; intro u hu
        let F₀ : Finset U := {⟨u, hu⟩}
        have htopF₀ : topOf F₀ = u := by
          simp only [topOf, F₀, Finset.coe_singleton, Set.image_singleton, sSup_singleton]
        have hOpenF₀ : (topOf F₀).IsOpen ((s.ι.app F₀ : Z → s.pt) ⁻¹' V) :=
          hV.preimage (s.ι.app F₀).hom.continuous
        rwa [htopF₀, hs_eq F₀] at hOpenF₀⟩
      fac := fun s F ↦ TopCat.ext fun z ↦ (congr($(s.w (homOfLE (Finset.empty_subset F))) z)).symm
      uniq := fun s m hm ↦ TopCat.ext fun z ↦ congr($(hm ∅) z) }
  exact bijective_unit_of_isFinitelyGeneratedObj hXne hX hD hc

/-- **Theorem 7.1** (, `main.tex:933-944`): Let `P` be an
isomorphism-closed full reflective subcategory of `TopCat.{u}` strictly contained in `isTop1`
that contains every space whose topology is a finite infimum (`sSup` in Mathlib's lattice order)
of free ultraspace topologies on its underlying set. Then an object of `P.FullSubcategory` is
finitely generated if and only if it is empty. -/
theorem isFinitelyGeneratedObj_iff_isEmpty_of_lt_isTop1
    (P : ObjectProperty TopCat.{u}) [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hlt : P < isTop1.{u})
    (hfinSup : ∀ (Y : Type u) (M : Set (TopologicalSpace Y)),
      M.Finite → (∀ u ∈ M, TopologicalSpace.IsFreeUltraspace u) → P (@TopCat.of Y (sSup M)))
    (X : P.FullSubcategory) :
    IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj := by
  refine ⟨fun hfg ↦ ?_, fun hEmp ↦
    isFinitelyGeneratedObj_iff.mpr (isFinitelyGeneratedWRT_of_isInitial _
      (isInitial_of_isEmpty_subcat hEmp))⟩
  classical
  by_contra hne
  have hXne : Nonempty X.obj := not_isEmpty_iff.mp hne
  have hbij : ∀ Z : TopCat.{u}, T1Space Z →
      Function.Bijective ((reflectorAdjunction P.ι).unit.app Z) := fun Z _ ↦
    bijective_unit_of_isFinitelyGeneratedObj_top1 hfinSup hXne hfg Z
  by_cases hCof : ∀ Y : Type u, P (TopCat.of (CofiniteTopology Y))
  · have hnotLe : ¬ isTop1.{u} ≤ P := hlt.not_ge
    simp only [ObjectProperty.le_def, not_forall] at hnotLe
    obtain ⟨Z, hZT1, hZnotP⟩ := hnotLe; have : T1Space Z := isTop1_iff.mp hZT1
    let I : Type u := Option {F : Set Z // IsClosed F}
    let Y : I → TopCat.{u} := fun i ↦ match i with
      | none => TopCat.of (CofiniteTopology Z) | some _ => TopCat.of (CofiniteTopology (Option Z))
    let ProdObj : TopCat.{u} := TopCat.of (∀ i : I, Y i)
    have hPProd : P ProdObj := prop_pi_of_reflective Y fun i ↦ by cases i <;> exact hCof _
    let eFun : Z → ProdObj := fun z i ↦ match i with
      | none => CofiniteTopology.of z
      | some F => CofiniteTopology.of (if z ∈ F.1 then none else some z)
    have heCont : Continuous eFun := continuous_pi fun i ↦ by
      cases i with
      | none => exact CofiniteTopology.continuous_of
      | some F =>
        refine continuous_iff_isClosed.mpr fun S hS ↦ ?_
        rcases CofiniteTopology.isClosed_iff.mp hS with hUniv | hFin
        · simp [hUniv]
        · let S₀ : Set (Option Z) := CofiniteTopology.of ⁻¹' S
          have hPreSub : (some ⁻¹' S₀ : Set Z).Finite :=
            (hFin.preimage CofiniteTopology.of.injective.injOn).preimage
              (Option.some_injective Z).injOn
          by_cases hnone : none ∈ S₀
          · rw [show (fun z : Z ↦ CofiniteTopology.of (if z ∈ F.1 then none else some z)) ⁻¹' S =
                F.1 ∪ (some ⁻¹' S₀) from by
              ext z; by_cases hz : z ∈ F.1
              · simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_union, true_or, iff_true]
                exact hnone
              · simp [S₀, hz]]
            exact F.2.union hPreSub.isClosed
          · refine (hPreSub.subset fun z hz ↦ ?_).isClosed
            simp only [Set.mem_preimage, eFun] at hz
            by_cases hzf : z ∈ F.1 <;> simp only [hzf, ↓reduceIte] at hz
            · exact absurd hz hnone
            · exact hz
    have heInd : Topology.IsInducing eFun :=
      ⟨le_antisymm (continuous_iff_le_induced.mp heCont) (TopologicalSpace.le_def.mpr fun U hU ↦
        isOpen_induced_iff.mpr ⟨(fun g : ProdObj ↦ g (some ⟨Uᶜ, hU.isClosed_compl⟩)) ⁻¹'
          ({CofiniteTopology.of none}ᶜ),
          isOpen_compl_singleton.preimage (continuous_apply _), by
            ext z; by_cases hz : z ∈ U <;> simp [eFun, hz]⟩)⟩
    exact hZnotP (prop_of_bijective_unit_of_isEmbedding (TopCat.ofHom ⟨eFun, heCont⟩)
      ⟨heInd, fun _ _ h ↦ CofiniteTopology.of.injective (congrFun h none)⟩ hPProd
      (hbij Z inferInstance))
  · push Not at hCof; obtain ⟨Y, hYnotP⟩ := hCof
    let Z := TopCat.of (CofiniteTopology Y)
    let η := (reflectorAdjunction P.ι).unit.app Z; let R := (reflector P.ι).obj Z
    have : T1Space R.obj := isTop1_iff.mp (hlt.le _ R.property)
    let e : Z ≃ R.obj := Equiv.ofBijective η (hbij Z inferInstance)
    have heInv : Continuous e.symm := continuous_iff_isClosed.mpr fun F hF ↦ by
      rcases CofiniteTopology.isClosed_iff.mp hF with hUniv | hFin
      · simp [hUniv]
      · rw [show e.symm ⁻¹' F = e '' F from by
          ext w; exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩,
            fun ⟨z, hz, hzw⟩ ↦ by simpa [Set.mem_preimage, ← hzw] using hz⟩]
        exact (hFin.image e).isClosed
    exact hYnotP (P.prop_of_iso (TopCat.isoOfHomeo ⟨e, η.hom.continuous, heInv⟩).symm R.property)

/-- The object property on `TopCat.{u}` cutting out totally disconnected spaces. -/
def isTotDisc : ObjectProperty TopCat.{u} := fun X ↦ TotallyDisconnectedSpace X

/-- Definitional equality for `isTotDisc`. -/
theorem isTotDisc_def :
    isTotDisc.{u} = fun X : TopCat.{u} ↦ TotallyDisconnectedSpace X := by rfl

/-- Membership characterization for `isTotDisc`. -/
@[simp, grind =]
theorem isTotDisc_iff {X : TopCat.{u}} : isTotDisc X ↔ TotallyDisconnectedSpace X := Iff.rfl

/-- The full subcategory of `TopCat.{u}` on totally disconnected spaces (`TotDiscCat`). -/
abbrev TotDiscCat := isTotDisc.{u}.FullSubcategory

/-- Every object of `TotDiscCat` carries a `TotallyDisconnectedSpace` instance. -/
instance instTotallyDisconnectedSpaceObj (X : TotDiscCat.{u}) :
    TotallyDisconnectedSpace X.obj := isTotDisc_iff.mp X.property

/-- `isTotDisc` is closed under isomorphisms in `TopCat`. -/
instance instIsClosedUnderIsomorphismsIsTotDisc :
    isTotDisc.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX :=
    have : TotallyDisconnectedSpace _ := isTotDisc_iff.mp hX
    isTotDisc_iff.mpr (TopCat.homeoOfIso e).totallyDisconnectedSpace

/-- `TotDiscCat` (`isTotDisc.{u}`) is a reflective full subcategory of `TopCat.{u}`. -/
noncomputable instance instReflectiveIsTotDisc : Reflective isTotDisc.{u}.ι :=
  reflective_of_closed_products_embeddings isTotDisc
    (fun _ Y hY ↦ have : ∀ i, TotallyDisconnectedSpace (Y i) := fun i ↦ isTotDisc_iff.mp (hY i)
      isTotDisc_iff.mpr inferInstance)
    (fun _ _ _ hf hY ↦ have : TotallyDisconnectedSpace _ := isTotDisc_iff.mp hY
      isTotDisc_iff.mpr
        (hf.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)))

/-- Every totally disconnected space is `T₁`, and `CofiniteTopology (ULift.{u} ℕ)` witnesses
strict inclusion `isTotDisc.{u} < isTop1.{u}`. -/
theorem isTotDisc_lt_isTop1 : isTotDisc.{u} < isTop1.{u} := by
  refine lt_of_le_of_ne (fun X hX ↦ ?_) (fun heq ↦ ?_)
  · have : TotallyDisconnectedSpace X := isTotDisc_iff.mp hX
    exact isTop1_iff.mpr ⟨fun x ↦ closure_eq_iff_isClosed.mp
      ((isPreconnected_singleton.closure.subsingleton).eq_singleton_of_mem
        (subset_closure (Set.mem_singleton x)))⟩
  · let Z := TopCat.of (CofiniteTopology (ULift.{u} ℕ))
    have : TotallyDisconnectedSpace Z := isTotDisc_iff.mp (heq ▸ (isTop1_iff.mpr inferInstance))
    have hPre : PreconnectedSpace Z := preconnectedSpace_iff_clopen.mpr fun s ⟨hsCl, hsOp⟩ ↦ by
      rcases CofiniteTopology.isOpen_iff'.mp hsOp with rfl | hCF
      · exact Or.inl rfl
      · rcases CofiniteTopology.isClosed_iff.mp hsCl with hU | hSF
        · exact Or.inr hU
        · have : Finite Z := Set.finite_univ_iff.mp
            ((hSF.union hCF).subset (by rw [Set.union_compl_self]))
          have : Infinite Z := Infinite.of_injective (fun n : ℕ ↦ CofiniteTopology.of (ULift.up n))
            fun _ _ h ↦ ULift.up_injective (CofiniteTopology.of.injective h)
          exact False.elim (not_finite Z)
    have hsub : Subsingleton Z := subsingleton_of_preconnected_totallyDisconnected
    exact (ULift.up_injective.ne Nat.zero_ne_one) (CofiniteTopology.of.injective
      (Subsingleton.elim (CofiniteTopology.of (ULift.up 0) : Z) (CofiniteTopology.of (ULift.up 1))))

/-- Every finite supremum `sSup M` of free ultraspace topologies on `Y` is totally
disconnected. -/
theorem totallyDisconnectedSpace_sSup_finite_isFreeUltraspace
    (Y : Type u) (M : Set (TopologicalSpace Y)) (hM : M.Finite)
    (hfree : ∀ u ∈ M, TopologicalSpace.IsFreeUltraspace u) :
    @TotallyDisconnectedSpace Y (sSup M) := by
  let _ : TopologicalSpace Y := sSup M
  have hT1 : T1Space Y := ⟨fun y ↦ isClosed_sSup_iff.mpr fun u hu ↦
    @T1Space.t1 Y u (TopologicalSpace.T1Space.of_isFreeUltraspace (hfree u hu)) y⟩
  have hSfin : {x : Y | ¬ IsOpen ({x} : Set Y)}.Finite :=
    TopologicalSpace.finite_not_isOpen_singleton_of_sSup_finite_isFreeUltraspace hM hfree
  refine ⟨fun s _ hs a ha b hb ↦ ?_⟩; by_contra hab
  have hsSub : s ⊆ {x : Y | ¬ IsOpen ({x} : Set Y)} := fun y hy hyOpen ↦ by
    rcases disjoint_or_subset_of_isClopen hs ⟨isClosed_singleton, hyOpen⟩ with hdisj | hsub
    · exact hdisj.notMem_of_mem_left hy rfl
    · exact hab ((Set.mem_singleton_iff.mp (hsub ha)).trans
        (Set.mem_singleton_iff.mp (hsub hb)).symm)
  rcases isPreconnected_iff_subset_of_disjoint.mp hs ({x : Y | ¬ IsOpen ({x} : Set Y)} \ {a})ᶜ
      ({a} : Set Y)ᶜ (hSfin.sdiff (t := {a})).isClosed.isOpen_compl isOpen_compl_singleton
      (fun y _ ↦ by by_cases hya : y = a <;> simp [hya])
      (Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hys, hyU, hyV⟩ ↦ hyU ⟨hsSub hys, hyV⟩) with
    hsu | hsv
  · exact (hsu hb) ⟨hsSub hb, Ne.symm hab⟩
  · exact hsv ha rfl

/-- Non-vacuity witness for Theorem 7.1: in `TotDiscCat.{u}`, an object is finitely generated if
and only if it is empty. -/
theorem isFinitelyGeneratedObj_totDiscCat_iff (X : TotDiscCat.{u}) :
    IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj :=
  isFinitelyGeneratedObj_iff_isEmpty_of_lt_isTop1 isTotDisc isTotDisc_lt_isTop1
    (fun Y M hM hfree ↦
      isTotDisc_iff.mpr (totallyDisconnectedSpace_sSup_finite_isFreeUltraspace Y M hM hfree))
    X

end Theorem71

/-! ### Section 7.1: Lemma 7.2 -/

section Lemma72

private theorem discrete_embeds_in_bool_pow {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] (hD : P (TopCat.of (ULift.{u} Bool)))
    (Y : Type u) [TopologicalSpace Y] [DiscreteTopology Y] :
    ∃ (Z : TopCat.{u}) (e : TopCat.of Y ⟶ Z), Topology.IsEmbedding e ∧ P Z := by
  classical
  let Z := TopCat.of (Y → ULift.{u} Bool)
  let eFun : Y → Z := fun y y' ↦ ULift.up (decide (y = y'))
  have heInj : Function.Injective eFun := fun y₁ y₂ h ↦
    (by simpa [eFun] using congrArg ULift.down (congrFun h y₁) : y₂ = y₁).symm
  have heInd : Topology.IsInducing eFun := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp continuous_of_discreteTopology)
      (TopologicalSpace.le_def.mpr fun U _ ↦ ?_)⟩
    rw [show U = ⋃ y ∈ U, ({y} : Set Y) from by ext y; simp]
    let _ : TopologicalSpace Y := TopologicalSpace.induced eFun Z.str
    refine isOpen_biUnion fun y _ ↦ isOpen_induced_iff.mpr
      ⟨(fun g : Z ↦ g y) ⁻¹' {ULift.up true},
        (isOpen_discrete _).preimage (continuous_apply y), by ext y'; simp [eFun, eq_comm]⟩
  exact ⟨Z, TopCat.ofHom ⟨eFun, continuous_of_discreteTopology⟩, ⟨heInd, heInj⟩,
    prop_pi_of_reflective _ fun _ ↦ hD⟩

private noncomputable def leastExcludedDiscreteCard (P : ObjectProperty TopCat.{u})
    [P.IsClosedUnderIsomorphisms] (hnot : ∃ Y : Type u, ¬ P (@TopCat.of Y ⊥)) : Cardinal.{u} :=
  wellFounded_lt.min {κ : Cardinal.{u} | ¬ P (@TopCat.of κ.out ⊥)} (by
    obtain ⟨Y, hY⟩ := hnot; refine ⟨#Y, fun hP ↦ hY ?_⟩
    let _ : TopologicalSpace Y := ⊥; let _ : TopologicalSpace (#Y).out := ⊥
    exact P.prop_of_iso (TopCat.isoOfHomeo ⟨(Cardinal.eq.mp (Cardinal.mk_out (#Y)).symm).some,
      continuous_bot, continuous_bot⟩).symm hP)

private theorem not_prop_leastExcludedDiscreteCard (P : ObjectProperty TopCat.{u})
    [P.IsClosedUnderIsomorphisms] (hnot : ∃ Y : Type u, ¬ P (@TopCat.of Y ⊥)) :
    ¬ P (@TopCat.of (leastExcludedDiscreteCard P hnot).out ⊥) :=
  wellFounded_lt.min_mem {κ : Cardinal.{u} | ¬ P (@TopCat.of κ.out ⊥)} _

private theorem prop_of_card_lt_leastExcludedDiscreteCard (P : ObjectProperty TopCat.{u})
    [P.IsClosedUnderIsomorphisms] (hnot : ∃ Y : Type u, ¬ P (@TopCat.of Y ⊥))
    {Y : Type u} (hY : #Y < leastExcludedDiscreteCard P hnot) : P (@TopCat.of Y ⊥) := by
  by_contra hnotY
  refine wellFounded_lt.not_lt_min {κ : Cardinal.{u} | ¬ P (@TopCat.of κ.out ⊥)} (fun hP ↦ ?_) hY
  let _ : TopologicalSpace Y := ⊥; let _ : TopologicalSpace (#Y).out := ⊥
  exact hnotY (P.prop_of_iso (TopCat.isoOfHomeo
    ⟨(Cardinal.eq.mp (Cardinal.mk_out (#Y)).symm).some, continuous_bot, continuous_bot⟩).symm hP)

private theorem isFinitelySmallWRT_embeddings_imp_isEmpty_of_not_discrete
    {P : ObjectProperty TopCat.{u}} [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hD : P (TopCat.of (ULift.{u} Bool))) (hnot : ∃ Y : Type u, ¬ P (@TopCat.of Y ⊥))
    {X : P.FullSubcategory} (hSmall : IsFinitelySmallWRT.{u} (subcatEmbeddings P) X) :
    IsEmpty X.obj := by
  by_contra hne; have hXne : Nonempty X.obj := not_isEmpty_iff.mp hne
  let κ := leastExcludedDiscreteCard P hnot
  have hInf : Infinite κ.out := by
    rw [← not_finite_iff_infinite]; intro hfin
    let _ : TopologicalSpace κ.out := ⊥; have : DiscreteTopology κ.out := ⟨rfl⟩
    exact not_prop_leastExcludedDiscreteCard P hnot (prop_finite_discrete_of_reflective hD _)
  obtain ⟨hneJ, hnomax, S, hmono, hcont, hunion, hcard⟩ :=
    exists_continuous_chain_subsets_card_lt κ.out
  let J := (#κ.out).ord.ToType
  let D : J ⥤ P.FullSubcategory :=
    { obj := fun k ↦ ⟨@TopCat.of (S k) ⊥, prop_of_card_lt_leastExcludedDiscreteCard P hnot
        ((hcard k).trans_eq (Cardinal.mk_out κ))⟩
      map := fun u ↦ ObjectProperty.homMk (@TopCat.ofHom (S _) (S _) ⊥ ⊥
        (@ContinuousMap.mk (S _) (S _) ⊥ ⊥ (Set.inclusion (hmono (leOfHom u))) continuous_bot))
      map_id := fun _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl }
  have hD_emb : DiagramIn (subcatEmbeddings P) D := diagramIn_iff.mpr fun i j u ↦ by
    rw [subcatEmbeddings_iff]
    let f : S i → S j := Set.inclusion (hmono (leOfHom u))
    have hinj : Function.Injective f := Set.inclusion_injective (hmono (leOfHom u))
    let _ : TopologicalSpace (S i) := ⊥; let _ : TopologicalSpace (S j) := ⊥
    refine @Topology.IsEmbedding.mk (S i) (S j) ⊥ ⊥ f ⟨le_antisymm bot_le fun U _ ↦ ?_⟩ hinj
    exact isOpen_induced_iff.mpr
      ⟨f '' U, @isOpen_discrete (S j) ⊥ ⟨rfl⟩ _, Set.preimage_image_eq U hinj⟩
  let c : Cocone (D ⋙ P.ι) :=
    { pt := @TopCat.of κ.out ⊥
      ι := { app := fun _ ↦ @TopCat.ofHom (S _) κ.out ⊥ ⊥
                (@ContinuousMap.mk (S _) κ.out ⊥ ⊥ Subtype.val continuous_bot),
              naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
  have hmemU : ∀ x : κ.out, ∃ k : J, x ∈ S k := fun x ↦ Set.mem_iUnion.mp (hunion ▸ Set.mem_univ x)
  have hc : IsColimit c :=
    { desc := fun s ↦ @TopCat.ofHom κ.out s.pt ⊥ s.pt.str (@ContinuousMap.mk κ.out s.pt ⊥ s.pt.str
        (fun x ↦ s.ι.app (hmemU x).choose ⟨x, (hmemU x).choose_spec⟩) continuous_bot)
      fac := fun s k ↦ TopCat.ext fun p ↦
        (congr($(s.w (homOfLE (le_max_left (hmemU p.1).choose k)))
          ⟨p.1, (hmemU p.1).choose_spec⟩)).symm.trans
          (congr($(s.w (homOfLE (le_max_right (hmemU p.1).choose k))) p))
      uniq := fun s m hm ↦ TopCat.ext fun x ↦
        congr($(hm (hmemU x).choose) ⟨x, (hmemU x).choose_spec⟩) }
  have : D.IsWellOrderContinuous :=
    { nonempty_isColimit := fun m hm ↦ ⟨by
        have hmem_m : ∀ x : S m, ∃ j : Set.Iio m, x.1 ∈ S j.1 := fun x ↦
          Set.mem_iUnion.mp (hcont m hm ▸ x.2)
        exact
          { desc := fun s ↦ ObjectProperty.homMk (@TopCat.ofHom (S m) s.pt.obj ⊥ s.pt.obj.str
              (@ContinuousMap.mk (S m) s.pt.obj ⊥ s.pt.obj.str
                (fun x ↦ s.ι.app (hmem_m x).choose ⟨x.1, (hmem_m x).choose_spec⟩) continuous_bot))
            fac := fun s j ↦ P.hom_ext <| TopCat.ext fun p ↦ by
              let p' : S m := ⟨p.1, hmono (j.2.le.trans_eq (Set.principalSegIio_top m).symm) p.2⟩
              exact (congr($(s.w (homOfLE (le_max_left (hmem_m p').choose j)))
                ⟨p.1, (hmem_m p').choose_spec⟩)).symm.trans
                (congr($(s.w (homOfLE (le_max_right (hmem_m p').choose j))) p))
            uniq := fun s v hv ↦ P.hom_ext <| TopCat.ext fun x ↦
              congr($(hv (hmem_m x).choose) ⟨x.1, (hmem_m x).choose_spec⟩) }⟩ }
  have hbij := bijective_unit_of_isFinitelySmallWRT hXne hSmall hD_emb hc
  let _ : TopologicalSpace κ.out := ⊥; have : DiscreteTopology κ.out := ⟨rfl⟩
  obtain ⟨Z, e, heEmb, hPZ⟩ := discrete_embeds_in_bool_pow hD κ.out
  exact not_prop_leastExcludedDiscreteCard P hnot
    (prop_of_bijective_unit_of_isEmbedding e heEmb hPZ hbij)

/-- **Lemma 7.2(1)** (, `main.tex:953-963`): If a full reflective subcategory
`P` of `TopCat.{u}` contains `ULift.{u} Bool` and omits at least one discrete space, then an object
of `P.FullSubcategory` is finitely generated with respect to embeddings if and only if it is
empty. -/
theorem isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_not_discrete
    (P : ObjectProperty TopCat.{u}) [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hD : P (TopCat.of (ULift.{u} Bool))) (hnot : ∃ Y : Type u, ¬ P (@TopCat.of Y ⊥))
    (X : P.FullSubcategory) :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X ↔ IsEmpty X.obj :=
  ⟨fun hfg ↦ isFinitelySmallWRT_embeddings_imp_isEmpty_of_not_discrete hD hnot
      hfg.isFinitelySmallWRT,
    fun hEmp ↦ isFinitelyGeneratedWRT_of_isInitial _ (isInitial_of_isEmpty_subcat hEmp)⟩

/-- **Lemma 7.2(2), continuous-chain companion**: If `P` omits at least one discrete space, then an
object of `P.FullSubcategory` is finitely small with respect to embeddings if and only if it is
empty. -/
theorem isFinitelySmallWRT_embeddings_iff_isEmpty_of_not_discrete
    (P : ObjectProperty TopCat.{u}) [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hD : P (TopCat.of (ULift.{u} Bool))) (hnot : ∃ Y : Type u, ¬ P (@TopCat.of Y ⊥))
    (X : P.FullSubcategory) :
    IsFinitelySmallWRT.{u} (subcatEmbeddings P) X ↔ IsEmpty X.obj :=
  ⟨fun hSmall ↦ isFinitelySmallWRT_embeddings_imp_isEmpty_of_not_discrete hD hnot hSmall,
    fun hEmp ↦ (isFinitelyGeneratedWRT_of_isInitial _
      (isInitial_of_isEmpty_subcat hEmp)).isFinitelySmallWRT⟩

/-- In any topological space, `x` is an accumulation point of `⊤` (`AccPt x ⊤`) if and only
if the singleton `{x}` is not open. -/
theorem accPt_top_iff_not_isOpen_singleton {X : Type*} [TopologicalSpace X]
    {x : X} : AccPt x ⊤ ↔ ¬ IsOpen ({x} : Set X) := by
  rw [← Filter.principal_univ, accPt_iff_nhds, isOpen_singleton_iff_punctured_nhds]
  constructor
  · intro h hbot; rw [← Filter.empty_mem_iff_bot, mem_nhdsWithin] at hbot
    obtain ⟨U, hUopen, hxU, hUsub⟩ := hbot
    obtain ⟨y, ⟨hyU, _⟩, hyne⟩ := h U (hUopen.mem_nhds hxU)
    exact Set.notMem_empty y (hUsub ⟨hyU, hyne⟩)
  · intro hne U hU; have : (𝓝[≠] x).NeBot := Filter.neBot_iff.mpr hne
    obtain ⟨y, hyU, hyne⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin ({x}ᶜ : Set X) hU)
    exact ⟨y, ⟨hyne, Set.mem_univ y⟩, hyU⟩

private theorem prop_of_t2Space_atMostOne_nonIsolated {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms] (hDisc : ∀ Y : Type u, P (@TopCat.of Y ⊥))
    (X : TopCat.{u}) [T2Space X] (hx₀ : ∃ x₀ : X, ∀ y : X, y ≠ x₀ → IsOpen ({y} : Set X)) :
    P X := by
  classical
  obtain ⟨x₀, hIso⟩ := hx₀
  let Idx := {U : Set X // IsOpen U ∧ x₀ ∈ U}
  let X_U (U : Idx) : Type u := ({y : X // y ∉ U.1}) ⊕ PUnit.{u + 1}
  let f_U (U : Idx) (x : X) : X_U U :=
    if hx : x ∈ U.1 then Sum.inr PUnit.unit else Sum.inl ⟨x, hx⟩
  have hf_cont : ∀ U : Idx, @Continuous X (X_U U) X.str ⊥ (f_U U) := fun U ↦
    @continuous_def _ _ X.str ⊥ _ |>.mpr fun S _ ↦ by
      let E : Set X := {y : X | ∃ hy : y ∉ U.1, Sum.inl ⟨y, hy⟩ ∈ S}
      have hEopen : IsOpen E := by
        rw [show E = ⋃ y ∈ E, ({y} : Set X) from by ext y; simp]
        exact isOpen_biUnion fun y hy ↦ hIso y fun hyx₀ ↦ hy.choose (hyx₀ ▸ U.2.2)
      by_cases hunit : Sum.inr PUnit.unit ∈ S
      · rw [show f_U U ⁻¹' S = U.1 ∪ E from by
          ext x; by_cases hx : x ∈ U.1 <;> simp [f_U, E, hx, hunit]]
        exact U.2.1.union hEopen
      · rw [show f_U U ⁻¹' S = E from by
          ext x; by_cases hx : x ∈ U.1 <;> simp [f_U, E, hx, hunit]]
        exact hEopen
  let t_UV {U V : Idx} (_ : U ≤ V) : X_U U → X_U V
    | Sum.inl y => if hy : y.1 ∈ V.1 then Sum.inr PUnit.unit else Sum.inl ⟨y.1, hy⟩
    | Sum.inr u => Sum.inr u
  let F : Idx ⥤ TopCat.{u} :=
    { obj := fun U ↦ @TopCat.of (X_U U) ⊥
      map := fun h ↦ @TopCat.ofHom (X_U _) (X_U _) ⊥ ⊥
        (@ContinuousMap.mk (X_U _) (X_U _) ⊥ ⊥ (t_UV (leOfHom h)) continuous_bot)
      map_id := fun _ ↦ TopCat.ext fun w ↦ by rcases w with y | ⟨⟩ <;> [simp [t_UV, y.2]; rfl]
      map_comp := fun {U V W} _ hVW ↦ TopCat.ext fun w ↦ by
        rcases w with ⟨y, hy⟩ | ⟨⟩
        · by_cases hyV : y ∈ V.1
          · simp [t_UV, hyV, leOfHom hVW hyV]
          · by_cases hyW : y ∈ W.1 <;> simp [t_UV, hyV, hyW]
        · rfl }
  let c : Cone F :=
    { pt := X
      π := { app := fun U ↦ @TopCat.ofHom X (X_U U) X.str ⊥
                (@ContinuousMap.mk X (X_U U) X.str ⊥ (f_U U) (hf_cont U)),
              naturality := fun {U V} h ↦ TopCat.ext fun x ↦ by
                change f_U V x = t_UV (leOfHom h) (f_U U x)
                by_cases hxU : x ∈ U.1
                · simp [f_U, t_UV, hxU, leOfHom h hxU]
                · by_cases hxV : x ∈ V.1 <;> simp [f_U, t_UV, hxU, hxV] } }
  have hx₀_sep : ∀ x : X, x ≠ x₀ → ∃ U : Idx, x ∉ U.1 := fun x hx ↦
    let ⟨U, _, hUo, _, hx₀U, hxV, hUV⟩ := t2_separation hx.symm
    ⟨⟨U, hUo, hx₀U⟩, fun hxU ↦ hUV.notMem_of_mem_left hxU hxV⟩
  have hCone_type : IsLimit ((forget TopCat).mapCone c) :=
    ((CategoryTheory.Limits.Types.isLimit_iff _).mpr fun s hs ↦ by
      have hs_nat : ∀ {U V : Idx} (hUV : U ≤ V), t_UV hUV (s U) = s V := fun hUV ↦ hs (homOfLE hUV)
      by_cases hAll : ∀ U : Idx, s U = Sum.inr PUnit.unit
      · refine ⟨x₀, fun U ↦ by simp [c, f_U, U.2.2, hAll U], fun y hy ↦ ?_⟩
        by_contra hyne; obtain ⟨U, hyU⟩ := hx₀_sep y hyne
        exact Sum.inl_ne_inr ((show f_U U y = Sum.inl ⟨y, hyU⟩ by simp [f_U, hyU]).symm.trans
          ((hy U).trans (hAll U)))
      · push Not at hAll; obtain ⟨U₁, hU₁⟩ := hAll
        rcases hsu : s U₁ with ⟨y, hyU₁⟩ | ⟨⟩
        · refine ⟨y, fun V ↦ ?_, fun z hz ↦ ?_⟩
          · let W : Idx := ⟨U₁.1 ∩ V.1, U₁.2.1.inter V.2.1, ⟨U₁.2.2, V.2.2⟩⟩
            have h1 := (hs_nat (show W ≤ U₁ from Set.inter_subset_left)).symm
            have h2 := (hs_nat (show W ≤ V from Set.inter_subset_right)).symm
            rcases hsw : s W with ⟨w, hwW⟩ | _
            · rw [hsw, hsu] at h1
              have hwU₁ : w ∉ U₁.1 := fun hw ↦ by simp [t_UV, hw] at h1
              simp only [t_UV, hwU₁, ↓reduceDIte] at h1
              have hwy : w = y := (congrArg Subtype.val (Sum.inl.inj h1)).symm
              rw [hsw] at h2; subst hwy; change f_U V w = s V
              by_cases hwV : w ∈ V.1 <;>
                [rw [show f_U V w = Sum.inr PUnit.unit from dite_eq_left hwV];
                  rw [show f_U V w = Sum.inl ⟨w, hwV⟩ from dite_eq_right hwV]] <;>
                simpa [t_UV, hwV] using h2.symm
            · rw [hsw, hsu] at h1; exact False.elim (Sum.inl_ne_inr h1)
          · have hzU₁ : f_U U₁ z = Sum.inl ⟨y, hyU₁⟩ := (hz U₁).trans hsu
            by_cases hzm : z ∈ U₁.1
            · simp [f_U, hzm] at hzU₁
            · rw [show f_U U₁ z = Sum.inl ⟨z, hzm⟩ from dite_eq_right hzm] at hzU₁
              exact congrArg Subtype.val (Sum.inl.inj hzU₁)
        · exact False.elim (hU₁ hsu)).some
  let tInd : TopologicalSpace X := ⨅ U : Idx, (⊥ : TopologicalSpace (X_U U)).induced (f_U U)
  have hStrEq : X.str = tInd := by
    refine le_antisymm (le_iInf fun U ↦ continuous_iff_le_induced.mp (hf_cont U))
      (TopologicalSpace.le_def.mpr fun W hW ↦ (@isOpen_iff_mem_nhds X tInd).mpr fun x hxW ↦ ?_)
    by_cases hxx₀ : x = x₀
    · subst hxx₀; let U₀ : Idx := ⟨W, hW, hxW⟩
      have hPreW : f_U U₀ ⁻¹' {Sum.inr PUnit.unit} = W := by
        ext z; by_cases hz : z ∈ W <;> simp [f_U, U₀, hz]
      exact @IsOpen.mem_nhds _ tInd _ _ (TopologicalSpace.le_def.mp (iInf_le _ U₀) W
        (hPreW ▸ (@isOpen_induced _ _ ⊥ (f_U U₀) {Sum.inr PUnit.unit} (by trivial)))) hxW
    · obtain ⟨U, hxU⟩ := hx₀_sep x hxx₀
      have hPreX : f_U U ⁻¹' {Sum.inl ⟨x, hxU⟩} = {x} := by
        ext z; by_cases hz : z ∈ U.1
        · simp [f_U, hz, show z ≠ x from fun h ↦ hxU (h ▸ hz)]
        · simp only [Set.mem_preimage, f_U, hz, ↓reduceDIte, Set.mem_singleton_iff]
          exact ⟨fun h ↦ congrArg Subtype.val (Sum.inl.inj h), fun h ↦ by subst h; rfl⟩
      exact @Filter.mem_of_superset _ (@nhds _ tInd x) _ _
        (@IsOpen.mem_nhds _ tInd _ _ (TopologicalSpace.le_def.mp (iInf_le _ U) {x}
          (hPreX ▸ (@isOpen_induced _ _ ⊥ (f_U U) {Sum.inl ⟨x, hxU⟩} (by trivial)))) rfl)
        (Set.singleton_subset_iff.mpr hxW)
  have ⟨hcLim⟩ := (TopCat.nonempty_isLimit_iff_eq_induced c hCone_type).mpr hStrEq
  exact prop_of_isLimit_of_reflective hcLim fun U ↦ hDisc (X_U U)

/-- **Lemma 7.2(2)** (, `main.tex:953-968`): If a full reflective subcategory
`P` of `TopCat.{u}` contains all discrete spaces, then `P` contains every Hausdorff space with
only finitely many accumulation points (`{x : X | AccPt x ⊤}.Finite`). -/
theorem prop_of_t2Space_finite_accPt {P : ObjectProperty TopCat.{u}}
    [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hDisc : ∀ Y : Type u, P (@TopCat.of Y ⊥))
    (X : TopCat.{u}) [T2Space X] (hfin : {x : X | AccPt x ⊤}.Finite) : P X := by
  classical
  let SFin : Finset X := hfin.toFinset
  suffices h : ∀ (n : ℕ) (Y : TopCat.{u}) [T2Space Y] (F : Finset Y),
      F.card ≤ n → (∀ y : Y, y ∉ F → IsOpen ({y} : Set Y)) → P Y from
    h SFin.card X SFin le_rfl fun x hx ↦ by
      by_contra hnot; exact hx (hfin.mem_toFinset.mpr (accPt_top_iff_not_isOpen_singleton.mpr hnot))
  intro n; induction n with
  | zero =>
    intro Y _ F hF hIso
    have hBot : Y.str = ⊥ := eq_bot_of_singletons_open fun y ↦
      hIso y (Finset.card_eq_zero.mp (Nat.le_zero.mp hF) ▸ Finset.notMem_empty y)
    exact P.prop_of_iso (TopCat.isoOfHomeo (X := Y) (Y := @TopCat.of Y ⊥)
      (@Homeomorph.mk Y Y Y.str ⊥ (Equiv.refl Y) ((@continuous_id_iff_le Y Y.str ⊥).mpr hBot.le)
        (@continuous_def Y Y ⊥ Y.str id |>.mpr fun _ _ ↦ trivial))).symm (hDisc Y)
  | succ n ih =>
    intro Y _ F hF hIso
    rcases Nat.lt_or_eq_of_le hF with hlt | heq
    · exact ih Y F (Nat.lt_succ_iff.mp hlt) hIso
    · obtain ⟨x₀, hx₀F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      let F' := F.erase x₀
      have hF'card : F'.card = n := by rw [Finset.card_erase_of_mem hx₀F, heq, Nat.add_sub_cancel]
      by_cases hF'emp : F' = ∅
      · refine prop_of_t2Space_atMostOne_nonIsolated hDisc Y ⟨x₀, fun y hy ↦ hIso y fun hyF ↦ ?_⟩
        exact Finset.notMem_empty y (hF'emp ▸ Finset.mem_erase.mpr ⟨hy, hyF⟩)
      · obtain ⟨U, hUo, hpd⟩ := (F.finite_toSet).t2_separation
        let G₁ : Set Y := U x₀; have hG₁open : IsOpen G₁ := (hUo x₀).2
        have hx₀G₁ : x₀ ∈ G₁ := (hUo x₀).1
        have hG₁disj : ∀ y ∈ F', y ∉ G₁ := fun y hy hyG₁ ↦
          (hpd hx₀F (Finset.mem_of_mem_erase hy)
            (Finset.mem_erase.mp hy).1.symm).notMem_of_mem_left hyG₁ (hUo y).1
        have hG₁c_open : IsOpen G₁ᶜ := isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
          by_cases hyF : y ∈ F
          · refine ⟨U y, fun z hzU hzG₁ ↦ ?_, (hUo y).2, (hUo y).1⟩
            exact (hpd hx₀F hyF (fun h ↦ hy (h ▸ hx₀G₁))).notMem_of_mem_left hzG₁ hzU
          · exact ⟨{y}, Set.singleton_subset_iff.mpr hy, hIso y hyF, rfl⟩
        let eHomeo : (G₁ ⊕ (G₁ᶜ : Set Y)) ≃ₜ Y :=
          { toEquiv := Equiv.Set.sumCompl G₁
            continuous_toFun := continuous_subtype_val.sumElim continuous_subtype_val
            continuous_invFun := continuous_def.mpr fun W hW ↦ by
              change IsOpen ((Equiv.Set.sumCompl G₁).symm ⁻¹' W)
              rw [show (Equiv.Set.sumCompl G₁).symm ⁻¹' W =
                  (Subtype.val '' (Sum.inl ⁻¹' W : Set G₁)) ∪
                  (Subtype.val '' (Sum.inr ⁻¹' W : Set (G₁ᶜ : Set Y))) from by
                ext y; by_cases hy : y ∈ G₁ <;> [simp [Equiv.Set.sumCompl_symm_apply_of_mem hy, hy];
                  simp [Equiv.Set.sumCompl_symm_apply_of_notMem hy, hy]]]
              exact (hG₁open.isOpenMap_subtype_val _ (hW.preimage continuous_inl)).union
                (hG₁c_open.isOpenMap_subtype_val _ (hW.preimage continuous_inr)) }
        have hP₁ : P (TopCat.of G₁) := prop_of_t2Space_atMostOne_nonIsolated hDisc (TopCat.of G₁)
          ⟨⟨x₀, hx₀G₁⟩, fun y hy ↦ by
            rw [show ({y} : Set G₁) = Subtype.val ⁻¹' {y.1} from by ext z; simp [Subtype.ext_iff]]
            exact (hIso y.1 fun hyF ↦ (eq_or_ne y.1 x₀).elim (fun h ↦ hy (Subtype.ext h)) fun h ↦
              hG₁disj y.1 (Finset.mem_erase.mpr ⟨h, hyF⟩) y.2).preimage continuous_subtype_val⟩
        have hP₂ : P (TopCat.of (G₁ᶜ : Set Y)) := ih (TopCat.of (G₁ᶜ : Set Y))
          (F'.subtype (· ∈ G₁ᶜ))
          ((Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _) |>.trans hF'card.le)
          fun y hy ↦ by
            rw [show ({y} : Set (G₁ᶜ : Set Y)) = Subtype.val ⁻¹' {y.1} from by
              ext z; simp [Subtype.ext_iff]]
            exact (hIso y.1 fun h ↦ hy (Finset.mem_subtype.mpr
              (Finset.mem_erase.mpr ⟨fun h' ↦ y.2 (h' ▸ hx₀G₁), h⟩))).preimage
                continuous_subtype_val
        have hD : P (TopCat.of (ULift.{u} Bool)) := by
          have := hDisc (ULift.{u} Bool)
          rwa [show (@TopCat.of (ULift.{u} Bool) ⊥) = TopCat.of (ULift.{u} Bool) from by
            congr 1; exact (eq_bot_of_singletons_open fun _ ↦ isOpen_discrete _).symm] at this
        exact P.prop_of_iso (TopCat.isoOfHomeo eHomeo) (prop_sum_of_reflective hD hP₁ hP₂)

end Lemma72

/-! ### Section 7.1: Lemma 7.3 -/

section Lemma73

/-- The Stone–Čech remainder `ℕ* = βℕ \ ℕ`, realized as the subspace of free ultrafilters on
`ℕ` inside `Ultrafilter ℕ`. -/
def NatStar : Set (Ultrafilter ℕ) :=
  {u : Ultrafilter ℕ | (u : Filter ℕ) ≤ Filter.cofinite}

/-- Membership characterization for `NatStar`. -/
@[simp, grind =]
theorem mem_natStar_iff {u : Ultrafilter ℕ} :
    u ∈ NatStar ↔ (u : Filter ℕ) ≤ Filter.cofinite := Iff.rfl

private theorem dense_mem_open_natStar (A : Set ℕ) (hA : A.Infinite) : ∃ u : NatStar, A ∈ u.1 :=
  have : (Filter.cofinite ⊓ Filter.principal A).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.mpr hA
  let u := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal A)
  have hu : (u : Filter ℕ) ≤ Filter.cofinite ⊓ Filter.principal A := Ultrafilter.of_le _
  ⟨⟨u, hu.trans inf_le_left⟩, (hu.trans inf_le_right) (Filter.mem_principal_self A)⟩

/-- **Lemma 7.3(1)** (, `main.tex:975-984`): If `P_set : Set NatStar` is dense
in `NatStar` and `U : P_set → Set ℕ` picks `U p ∈ p.1` for every `p : P_set`, then the
complement `Set.univ \ ⋃ p : P_set, U p` is finite. -/
theorem finite_compl_biUnion_of_dense_natStar {P_set : Set NatStar} (hP : Dense P_set)
    (U : P_set → Set ℕ) (hU : ∀ p : P_set, U p ∈ (p.1 : Ultrafilter ℕ)) :
    (Set.univ \ ⋃ p : P_set, U p).Finite := by
  by_contra hInf
  obtain ⟨q, hq⟩ := dense_mem_open_natStar _ hInf
  let V : Set NatStar := Subtype.val ⁻¹' {u : Ultrafilter ℕ | (Set.univ \ ⋃ p : P_set, U p) ∈ u}
  obtain ⟨p, hpV, hpP⟩ := hP.inter_open_nonempty V
    ((ultrafilter_isOpen_basic _).preimage continuous_subtype_val) ⟨q, hq⟩
  have hemp : (Set.univ \ ⋃ r : P_set, U r) ∩ U ⟨p, hpP⟩ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hn1, hn2⟩ ↦ hn1.2 (Set.mem_iUnion.mpr ⟨⟨p, hpP⟩, hn2⟩)
  exact Filter.empty_notMem _ (hemp ▸ Filter.inter_mem hpV (hU ⟨p, hpP⟩))

private noncomputable def branchPrefix (f : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n ↦ f i

private theorem branchPrefix_inj {f g : ℕ → Bool} {m n : ℕ}
    (h : branchPrefix f m = branchPrefix g n) : m = n ∧ ∀ i : Fin m, f i = g i := by
  have hlen : m = n := by simpa [branchPrefix, List.length_ofFn] using congrArg List.length h
  subst hlen
  exact ⟨rfl, fun i ↦ by simpa [branchPrefix, i.2] using congrArg (fun l : List Bool ↦ l[i.1]?) h⟩

/-- **Lemma 7.3(2)** (, `main.tex:975-987`): There exist two uncountable disjoint
dense subsets `P, Q` of `NatStar`. -/
theorem exists_uncountable_disjoint_dense_natStar :
    ∃ P Q : Set NatStar, ¬ P.Countable ∧ ¬ Q.Countable ∧ Disjoint P Q ∧ Dense P ∧ Dense Q := by
  classical
  obtain ⟨eListNat⟩ := nonempty_denumerable (List Bool); let eL : List Bool ≃ ℕ := eListNat.eqv
  have hPi : #(ℕ → Bool) = 𝔠 := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat]
    simp [Cardinal.two_power_aleph0]
  have hCardSet : ∀ A : Set ℕ, A.Infinite → 𝔠 ≤ #{u : NatStar | A ∈ u.1} := fun A hA ↦ by
    have : Countable A := inferInstance; have : Infinite A := hA.to_subtype
    obtain ⟨eA⟩ := nonempty_denumerable A; let eLA : List Bool ≃ A := eL.trans eA.eqv.symm
    let B (f : ℕ → Bool) : Set ℕ := Subtype.val '' (eLA '' Set.range (branchPrefix f))
    have hB_inf : ∀ f, (B f).Infinite := fun f ↦
      Set.infinite_of_injective_forall_mem
        (Subtype.val_injective.comp (eLA.injective.comp fun _ _ h ↦ (branchPrefix_inj h).1))
        fun n ↦ ⟨eLA (branchPrefix f n), ⟨branchPrefix f n, ⟨n, rfl⟩, rfl⟩, rfl⟩
    have hB_disj : ∀ f g, f ≠ g → (B f ∩ B g).Finite := fun f g hfg ↦ by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, f k ≠ g k := by by_contra h; push Not at h; exact hfg (funext h)
      refine (((Set.finite_range fun m : Fin (k + 1) ↦ branchPrefix f m.1).image eLA).image
        Subtype.val).subset ?_
      rintro x ⟨⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, hxa₁⟩, ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hxa₂⟩⟩
      obtain ⟨rfl, hEq⟩ := branchPrefix_inj (eLA.injective (Subtype.ext (hxa₁.trans hxa₂.symm)))
      have hm : m < k + 1 := by
        by_contra hge
        exact hk (hEq ⟨k, Nat.lt_of_not_le fun hle ↦ hge (Nat.lt_succ_of_le hle)⟩)
      exact ⟨eLA (branchPrefix f m), ⟨branchPrefix f m, ⟨⟨m, hm⟩, rfl⟩, rfl⟩, hxa₁⟩
    let uOf (f : ℕ → Bool) : NatStar := (dense_mem_open_natStar (B f) (hB_inf f)).choose
    have huOf_mem : ∀ f, B f ∈ (uOf f).1.1 := fun f ↦
      (dense_mem_open_natStar (B f) (hB_inf f)).choose_spec
    have huOf_inj : Function.Injective uOf := fun f g h ↦ by
      by_contra hfg
      exact Filter.empty_notMem _ ((Set.inter_compl_self _).symm ▸ Filter.inter_mem
        (Filter.inter_mem (huOf_mem f) (h ▸ huOf_mem g))
        ((uOf f).2 (hB_disj f g hfg).compl_mem_cofinite))
    rw [← hPi]
    exact Cardinal.mk_le_of_injective
      (f := fun f ↦ (⟨uOf f, Filter.mem_of_superset (huOf_mem f) fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩ :
        {u : NatStar | A ∈ u.1})) fun _ _ h ↦ huOf_inj (congrArg Subtype.val h)
  let InfSets := {A : Set ℕ // A.Infinite}
  have hCardInf : #InfSets ≤ 𝔠 := (Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_set_nat
  have hCardInfGe : 𝔠 ≤ #InfSets := by
    rw [← hPi]
    refine Cardinal.mk_le_of_injective (f := fun f : ℕ → Bool ↦ (⟨eL '' Set.range (branchPrefix f),
      Set.infinite_of_injective_forall_mem (eL.injective.comp fun _ _ h ↦ (branchPrefix_inj h).1)
        fun _ ↦ ⟨branchPrefix _ _, ⟨_, rfl⟩, rfl⟩⟩ : InfSets)) fun f g h ↦ funext fun k ↦ by
      obtain ⟨_, hm⟩ : branchPrefix f (k + 1) ∈ Set.range (branchPrefix g) :=
        (Set.image_injective.mpr eL.injective (congrArg Subtype.val h)) ▸ ⟨k + 1, rfl⟩
      exact (branchPrefix_inj hm.symm).2 ⟨k, Nat.lt_succ_self k⟩
  let I := (#InfSets).ord.ToType
  have heqI : #I = #InfSets := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  let eI : I ≃ InfSets := (Cardinal.eq.mp heqI).some
  have hI_lt : ∀ α : I, #(Set.Iio α) < 𝔠 := fun α ↦
    (Cardinal.card_Iio_ord_toType_lt α).trans_le hCardInf
  let StepPred (α : I) (prev : ∀ β : I, β < α → NatStar × NatStar) (pr : NatStar × NatStar) :=
    (eI α).1 ∈ pr.1.1 ∧ (eI α).1 ∈ pr.2.1 ∧ pr.1 ≠ pr.2 ∧
      (∀ β (hβ : β < α), pr.1 ≠ (prev β hβ).1 ∧ pr.1 ≠ (prev β hβ).2) ∧
      (∀ β (hβ : β < α), pr.2 ≠ (prev β hβ).1 ∧ pr.2 ≠ (prev β hβ).2)
  let mkStep : ∀ α : I, (prev : ∀ β : I, β < α → NatStar × NatStar) →
      {pr : NatStar × NatStar // StepPred α prev pr} := fun α prev ↦ by
    let used : Set NatStar :=
      (⋃ β : Set.Iio α, {(prev β.1 β.2).1}) ∪ (⋃ β : Set.Iio α, {(prev β.1 β.2).2})
    have hSurj : ∀ f : Set.Iio α → NatStar, #(⋃ β : Set.Iio α, {f β}) ≤ #(Set.Iio α) := fun f ↦
      Cardinal.mk_le_of_surjective (f := fun β ↦ ⟨f β, Set.mem_iUnion.mpr ⟨β, rfl⟩⟩) fun ⟨_, hu⟩ ↦
        let ⟨β, hβ⟩ := Set.mem_iUnion.mp hu; ⟨β, Subtype.ext hβ.symm⟩
    have hused_card : #used < 𝔠 :=
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        ((hSurj _).trans_lt (hI_lt α)) ((hSurj _).trans_lt (hI_lt α)))
    let S := {u : NatStar | (eI α).1 ∈ u.1}; have hS : 𝔠 ≤ #S := hCardSet (eI α).1 (eI α).2
    have hNeOf : ∀ T : Set NatStar, #T < 𝔠 → (S \ T).Nonempty := fun T hT ↦ by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact (hS.trans (Cardinal.mk_le_of_injective (Set.inclusion_injective hemp))).not_gt hT
    have hex1 := hNeOf used hused_card
    let p₀ : NatStar := hex1.choose; have hpU : p₀ ∉ used := hex1.choose_spec.2
    have hused'_card : #(insert p₀ used : Set NatStar) < 𝔠 := by
      rw [Cardinal.mk_insert hpU]
      exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hused_card
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
    have hex2 := hNeOf (insert p₀ used) hused'_card
    let q₀ : NatStar := hex2.choose; have hq₀ : q₀ ∈ S \ insert p₀ used := hex2.choose_spec
    exact ⟨(p₀, q₀), hex1.choose_spec.1, hq₀.1,
      fun (h : p₀ = q₀) ↦ hq₀.2 (h ▸ Set.mem_insert p₀ used),
      fun β hβ ↦ ⟨fun h ↦ hpU (Or.inl (Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, h⟩)),
        fun h ↦ hpU (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, h⟩))⟩,
      fun β hβ ↦ ⟨fun h ↦ hq₀.2 (Set.mem_insert_of_mem _
          (Or.inl (Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, h⟩))),
        fun h ↦ hq₀.2 (Set.mem_insert_of_mem _
          (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, h⟩)))⟩⟩
  let pq : I → NatStar × NatStar := WellFounded.fix' (· < ·) fun α prev ↦ (mkStep α prev).1
  have hpq_spec : ∀ α : I, StepPred α (fun β _ ↦ pq β) (pq α) := fun α ↦ by
    have hfix : pq α = (mkStep α fun β _ ↦ pq β).1 :=
      WellFounded.fix'_eq (r := (· < ·)) (fun α prev ↦ (mkStep α prev).1) α
    have hsub := (mkStep α fun β _ ↦ pq β).2; rwa [← hfix] at hsub
  let P : Set NatStar := Set.range fun α : I ↦ (pq α).1
  let Q : Set NatStar := Set.range fun α : I ↦ (pq α).2
  have hp_inj : Function.Injective fun α : I ↦ (pq α).1 := fun α β h ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (((hpq_spec β).2.2.2.1 α hlt).1 h.symm)
    · rfl
    · exact False.elim (((hpq_spec α).2.2.2.1 β hgt).1 h)
  have hq_inj : Function.Injective fun α : I ↦ (pq α).2 := fun α β h ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (((hpq_spec β).2.2.2.2 α hlt).2 h.symm)
    · rfl
    · exact False.elim (((hpq_spec α).2.2.2.2 β hgt).2 h)
  have hDisj : Disjoint P Q := Set.disjoint_iff.mpr fun _ ⟨⟨α, ha⟩, ⟨β, hb⟩⟩ ↦ by
    have heq : (pq α).1 = (pq β).2 := ha.trans hb.symm
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact ((hpq_spec β).2.2.2.2 α hlt).1 heq.symm
    · exact (hpq_spec α).2.2.1 heq
    · exact ((hpq_spec α).2.2.2.1 β hgt).2 heq
  have hUncOf : ∀ {R : Set NatStar} (f : I → R), Function.Injective f → ¬ R.Countable :=
    fun f hf hC ↦ ((Cardinal.aleph0_lt_continuum.trans_le hCardInfGe).trans_eq heqI.symm).not_ge
      ((Cardinal.mk_le_of_injective hf).trans hC.le_aleph0)
  have hDenseOf : ∀ R : Set NatStar, (∀ α : I, ∃ r ∈ R, (eI α).1 ∈ r.1) → Dense R := fun R hR ↦
    dense_iff_inter_open.mpr fun U hU ⟨u₀, hu₀U⟩ ↦ by
      obtain ⟨V, hVopen, hVsub⟩ := isOpen_induced_iff.mp hU
      obtain ⟨B, ⟨s, rfl⟩, hu₀B, hBV⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp
        (hVopen.mem_nhds (hVsub ▸ hu₀U))
      have hsInf : s.Infinite := fun hsFin ↦ Filter.empty_notMem _
        ((Set.inter_compl_self s).symm ▸ Filter.inter_mem hu₀B (u₀.2 hsFin.compl_mem_cofinite))
      obtain ⟨r, hrR, hsr⟩ := hR (eI.symm ⟨s, hsInf⟩); rw [eI.apply_symm_apply] at hsr
      exact ⟨r, hVsub ▸ hBV hsr, hrR⟩
  exact ⟨P, Q,
    hUncOf (fun α : I ↦ (⟨(pq α).1, α, rfl⟩ : P)) (fun _ _ h ↦ hp_inj (congrArg Subtype.val h)),
    hUncOf (fun α : I ↦ (⟨(pq α).2, α, rfl⟩ : Q)) (fun _ _ h ↦ hq_inj (congrArg Subtype.val h)),
    hDisj, hDenseOf P fun α ↦ ⟨(pq α).1, ⟨α, rfl⟩, (hpq_spec α).1⟩,
    hDenseOf Q fun α ↦ ⟨(pq α).2, ⟨α, rfl⟩, (hpq_spec α).2.1⟩⟩

end Lemma73

/-! ### Section 7.1: Theorem 7.4 -/

section Theorem74

private inductive KatetovPiece (P_set Q_set : Set NatStar) : Type
  | left (φ : ℕ → P_set) : KatetovPiece P_set Q_set
  | right (ψ : ℕ → Q_set) : KatetovPiece P_set Q_set
  | fan (n : ℕ) (u : P_set ⊕ Q_set) : KatetovPiece P_set Q_set

private def katetovBase {P_set Q_set : Set NatStar} :
    KatetovPiece P_set Q_set → Set ((ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool)
  | .left φ => {Sum.inr false} ∪ Set.range fun n : ℕ ↦ Sum.inl (n, Sum.inr (Sum.inl (φ n)))
  | .right ψ => {Sum.inr true} ∪ Set.range fun n : ℕ ↦ Sum.inl (n, Sum.inr (Sum.inr (ψ n)))
  | .fan n u => Set.range (fun j : ℕ ↦ Sum.inl (n, Sum.inl j)) ∪ {Sum.inl (n, Sum.inr u)}

@[instance_reducible]
private noncomputable def katetovTopS (P_set Q_set : Set NatStar) :
    TopologicalSpace (ℕ ⊕ P_set ⊕ Q_set) where
  IsOpen W :=
    (∀ p : P_set, Sum.inr (Sum.inl p) ∈ W → {n : ℕ | Sum.inl n ∈ W} ∈ (p.1 : Ultrafilter ℕ)) ∧
    (∀ q : Q_set, Sum.inr (Sum.inr q) ∈ W → {n : ℕ | Sum.inl n ∈ W} ∈ (q.1 : Ultrafilter ℕ))
  isOpen_univ := ⟨fun _ _ ↦ Filter.univ_mem, fun _ _ ↦ Filter.univ_mem⟩
  isOpen_inter _ _ hs ht := ⟨fun p hp ↦ Filter.inter_mem (hs.1 p hp.1) (ht.1 p hp.2),
    fun q hq ↦ Filter.inter_mem (hs.2 q hq.1) (ht.2 q hq.2)⟩
  isOpen_sUnion _ hF :=
    ⟨fun p ⟨W, hWF, hpW⟩ ↦ Filter.mem_of_superset ((hF W hWF).1 p hpW) fun _ hn ↦ ⟨W, hWF, hn⟩,
     fun q ⟨W, hWF, hqW⟩ ↦ Filter.mem_of_superset ((hF W hWF).2 q hqW) fun _ hn ↦ ⟨W, hWF, hn⟩⟩

@[instance_reducible]
private noncomputable def katetovTopX (P_set Q_set : Set NatStar) :
    TopologicalSpace ((ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool) where
  IsOpen W :=
    (Sum.inr false ∈ W → ∃ k : ℕ, ∀ n > k, (∀ j : ℕ, Sum.inl (n, Sum.inl j) ∈ W) ∧
      (∀ p : P_set, Sum.inl (n, Sum.inr (Sum.inl p)) ∈ W)) ∧
    (Sum.inr true ∈ W → ∃ k : ℕ, ∀ n > k, (∀ j : ℕ, Sum.inl (n, Sum.inl j) ∈ W) ∧
      (∀ q : Q_set, Sum.inl (n, Sum.inr (Sum.inr q)) ∈ W)) ∧
    (∀ n : ℕ, (katetovTopS P_set Q_set).IsOpen {s | Sum.inl (n, s) ∈ W})
  isOpen_univ := ⟨fun _ ↦ ⟨0, fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩⟩,
    fun _ ↦ ⟨0, fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩⟩,
    fun _ ↦ (katetovTopS P_set Q_set).isOpen_univ⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun h ↦ let ⟨k₁, hk₁⟩ := hs.1 h.1; let ⟨k₂, hk₂⟩ := ht.1 h.2
      ⟨max k₁ k₂, fun n hn ↦ ⟨fun j ↦ ⟨(hk₁ n (lt_of_le_of_lt (le_max_left _ _) hn)).1 j,
          (hk₂ n (lt_of_le_of_lt (le_max_right _ _) hn)).1 j⟩,
        fun p ↦ ⟨(hk₁ n (lt_of_le_of_lt (le_max_left _ _) hn)).2 p,
          (hk₂ n (lt_of_le_of_lt (le_max_right _ _) hn)).2 p⟩⟩⟩,
      fun h ↦ let ⟨k₁, hk₁⟩ := hs.2.1 h.1; let ⟨k₂, hk₂⟩ := ht.2.1 h.2
        ⟨max k₁ k₂, fun n hn ↦ ⟨fun j ↦ ⟨(hk₁ n (lt_of_le_of_lt (le_max_left _ _) hn)).1 j,
            (hk₂ n (lt_of_le_of_lt (le_max_right _ _) hn)).1 j⟩,
          fun q ↦ ⟨(hk₁ n (lt_of_le_of_lt (le_max_left _ _) hn)).2 q,
            (hk₂ n (lt_of_le_of_lt (le_max_right _ _) hn)).2 q⟩⟩⟩,
      fun n ↦ (katetovTopS P_set Q_set).isOpen_inter _ _ (hs.2.2 n) (ht.2.2 n)⟩
  isOpen_sUnion ℱ hF :=
    ⟨fun ⟨W, hWF, hW⟩ ↦ let ⟨k, hk⟩ := (hF W hWF).1 hW
      ⟨k, fun n hn ↦ ⟨fun j ↦ ⟨W, hWF, (hk n hn).1 j⟩, fun p ↦ ⟨W, hWF, (hk n hn).2 p⟩⟩⟩,
      fun ⟨W, hWF, hW⟩ ↦ let ⟨k, hk⟩ := (hF W hWF).2.1 hW
        ⟨k, fun n hn ↦ ⟨fun j ↦ ⟨W, hWF, (hk n hn).1 j⟩, fun q ↦ ⟨W, hWF, (hk n hn).2 q⟩⟩⟩,
      fun n ↦ by
        rw [show {s | Sum.inl (n, s) ∈ ⋃₀ ℱ} =
            ⋃₀ {U : Set _ | ∃ W ∈ ℱ, {s | Sum.inl (n, s) ∈ W} = U} from by
          ext s; exact ⟨fun ⟨W, hW, hs⟩ ↦ ⟨_, ⟨W, hW, rfl⟩, hs⟩,
            fun ⟨_, ⟨W, hW, rfl⟩, hs⟩ ↦ ⟨W, hW, hs⟩⟩]
        exact (katetovTopS P_set Q_set).isOpen_sUnion _ fun _ ⟨W, hWF, hEq⟩ ↦
          hEq ▸ (hF W hWF).2.2 n⟩

private theorem t2Space_katetovS (P_set Q_set : Set NatStar) (hPQ : Disjoint P_set Q_set) :
    @T2Space (ℕ ⊕ P_set ⊕ Q_set) (katetovTopS P_set Q_set) := by
  let _ := katetovTopS P_set Q_set
  have hSepN : ∀ j : ℕ, (katetovTopS P_set Q_set).IsOpen {Sum.inl j} ∧
      (katetovTopS P_set Q_set).IsOpen ({Sum.inl j}ᶜ) := fun j ↦
    ⟨⟨(fun _ h ↦ by simp at h), (fun _ h ↦ by simp at h)⟩,
     ⟨fun p _ ↦ Filter.mem_of_superset (p.1.2 (Set.finite_singleton j).compl_mem_cofinite)
        fun _ hm h ↦ hm (Sum.inl.inj h),
      fun q _ ↦ Filter.mem_of_superset (q.1.2 (Set.finite_singleton j).compl_mem_cofinite)
        fun _ hm h ↦ hm (Sum.inl.inj h)⟩⟩
  have hSepU : ∀ u₁ u₂ : P_set ⊕ Q_set, u₁ ≠ u₂ →
      ∃ U V : Set (ℕ ⊕ P_set ⊕ Q_set), (katetovTopS P_set Q_set).IsOpen U ∧
        (katetovTopS P_set Q_set).IsOpen V ∧ Sum.inr u₁ ∈ U ∧ Sum.inr u₂ ∈ V ∧ Disjoint U V := by
    intro u₁ u₂ hu; let f : P_set ⊕ Q_set → NatStar := Sum.elim Subtype.val Subtype.val
    have hne : (f u₁).1 ≠ (f u₂).1 := fun h ↦ by
      rcases u₁ with p₁ | q₁ <;> rcases u₂ with p₂ | q₂
      · exact hu (congrArg Sum.inl (Subtype.ext (Subtype.ext h)))
      · exact hPQ.notMem_of_mem_left p₁.2 ((Subtype.ext h : p₁.1 = q₂.1) ▸ q₂.2)
      · exact hPQ.notMem_of_mem_left p₂.2 ((Subtype.ext h : q₁.1 = p₂.1).symm ▸ q₁.2)
      · exact hu (congrArg Sum.inr (Subtype.ext (Subtype.ext h)))
    obtain ⟨A, hA₁, hA₂⟩ : ∃ A : Set ℕ, A ∈ (f u₁).1.1 ∧ A ∉ (f u₂).1.1 := by
      by_contra hAll; push Not at hAll
      exact hne (Ultrafilter.eq_of_le fun A hA ↦ hAll A hA).symm
    have hOpenOf : ∀ (B : Set ℕ) (u : P_set ⊕ Q_set), B ∈ (f u).1.1 →
        @IsOpen _ (katetovTopS P_set Q_set) (Sum.inl '' B ∪ {Sum.inr u}) := fun B u hBu ↦
      ⟨fun p hp ↦ by
          rcases hp with ⟨_, _, h⟩ | h; · cases h
          rcases u with p' | q' <;> cases Set.mem_singleton_iff.mp h
          exact Filter.mem_of_superset hBu fun n hn ↦ Or.inl ⟨n, hn, rfl⟩,
       fun q hq ↦ by
          rcases hq with ⟨_, _, h⟩ | h; · cases h
          rcases u with p' | q' <;> cases Set.mem_singleton_iff.mp h
          exact Filter.mem_of_superset hBu fun n hn ↦ Or.inl ⟨n, hn, rfl⟩⟩
    refine ⟨Sum.inl '' A ∪ {Sum.inr u₁}, Sum.inl '' Aᶜ ∪ {Sum.inr u₂},
      hOpenOf A u₁ hA₁, hOpenOf Aᶜ u₂ (Ultrafilter.compl_mem_iff_notMem.mpr hA₂),
      Or.inr rfl, Or.inr rfl, Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
    rcases hz₁ with ⟨n, hn, rfl⟩ | rfl <;> rcases hz₂ with ⟨_, hm, hm'⟩ | h' <;> simp_all
  refine ⟨fun {x y} hxy ↦ ?_⟩
  rcases x with j | ux <;> rcases y with j' | uy
  · exact ⟨{Sum.inl j}, {Sum.inl j'}, (hSepN j).1, (hSepN j').1, rfl, rfl,
      Set.disjoint_singleton.mpr fun h ↦ hxy (congrArg Sum.inl (Sum.inl.inj h))⟩
  · exact ⟨{Sum.inl j}, {Sum.inl j}ᶜ, (hSepN j).1, (hSepN j).2, rfl, by simp, disjoint_compl_right⟩
  · exact ⟨{Sum.inl j'}ᶜ, {Sum.inl j'}, (hSepN j').2, (hSepN j').1, by simp, rfl,
      disjoint_compl_left⟩
  · exact hSepU ux uy fun h ↦ hxy (congrArg Sum.inr h)

private theorem katetovSliceOpen {P_set Q_set : Set NatStar} (n : ℕ)
    {U : Set (ℕ ⊕ P_set ⊕ Q_set)} (hU : @IsOpen _ (katetovTopS P_set Q_set) U) :
    @IsOpen _ (katetovTopX P_set Q_set) {z | ∃ s ∈ U, z = Sum.inl (n, s)} :=
  ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun ⟨_, _, h⟩ ↦ by cases h), fun m ↦ by
    by_cases hmn : m = n
    · subst hmn
      rwa [show {s | Sum.inl (m, s) ∈ {z | ∃ s' ∈ U, z = Sum.inl (m, s')}} = U from by
        ext s; exact ⟨fun ⟨_, hs, h⟩ ↦ (Prod.mk.inj (Sum.inl.inj h)).2 ▸ hs, fun hs ↦ ⟨s, hs, rfl⟩⟩]
    · rw [show {s | Sum.inl (m, s) ∈ {z | ∃ s' ∈ U, z = Sum.inl (n, s')}} = ∅ from by
        ext _; simp [hmn]]
      exact @isOpen_empty _ (katetovTopS P_set Q_set)⟩

private theorem t2Space_katetovFinset {P_set Q_set : Set NatStar} (hPQ : Disjoint P_set Q_set)
    (E : Finset (KatetovPiece P_set Q_set)) :
    @T2Space (⋃ B ∈ E, katetovBase B : Set _) ((katetovTopX P_set Q_set).induced Subtype.val) := by
  classical
  have _ := t2Space_katetovS P_set Q_set hPQ; let _ := katetovTopX P_set Q_set
  let Y : Set ((ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool) := ⋃ B ∈ E, katetovBase B
  let pieceBound : KatetovPiece P_set Q_set → ℕ | .fan n _ => n + 1 | _ => 0
  let k : ℕ := E.sup pieceBound
  have hNoNat : ∀ n ≥ k, ∀ j : ℕ, Sum.inl (n, Sum.inl j) ∉ Y := fun n hn j hmem ↦ by
    rcases Set.mem_iUnion₂.mp hmem with ⟨B, hBE, hB⟩
    cases B with
    | left _ => rcases hB with h | ⟨_, h⟩ <;> cases h
    | right _ => rcases hB with h | ⟨_, h⟩ <;> cases h
    | fan m _ => rcases hB with ⟨_, hm⟩ | h <;> [cases hm; cases h]
                 exact Nat.not_lt_of_ge hn (Finset.le_sup (f := pieceBound) hBE)
  let Nb (m : ℕ) (b : Bool) : Set ((ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool) :=
    {z | z = Sum.inr b ∨ ∃ n > m, (∃ j, z = Sum.inl (n, Sum.inl j)) ∨
      match b with
      | false => ∃ p, z = Sum.inl (n, Sum.inr (Sum.inl p))
      | true => ∃ q, z = Sum.inl (n, Sum.inr (Sum.inr q))}
  have hNbOpen : ∀ m b, @IsOpen _ (katetovTopX P_set Q_set) (Nb m b) := fun m b ↦ by
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_, fun n ↦ ?_⟩
    · cases b with
      | false => exact ⟨m, fun n hn ↦ ⟨fun j ↦ Or.inr ⟨n, hn, Or.inl ⟨j, rfl⟩⟩,
          fun p ↦ Or.inr ⟨n, hn, Or.inr ⟨p, rfl⟩⟩⟩⟩
      | true => rcases hb with h | ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
    · cases b with
      | false => rcases hb with h | ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
      | true => exact ⟨m, fun n hn ↦ ⟨fun j ↦ Or.inr ⟨n, hn, Or.inl ⟨j, rfl⟩⟩,
          fun q ↦ Or.inr ⟨n, hn, Or.inr ⟨q, rfl⟩⟩⟩⟩
    · by_cases hn : n > m
      · cases b
        · refine ⟨fun _ _ ↦ Filter.mem_of_superset Filter.univ_mem fun j _ ↦
              Or.inr ⟨n, hn, Or.inl ⟨j, rfl⟩⟩, fun _ h ↦ ?_⟩
          rcases h with h | ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
        · refine ⟨fun _ h ↦ ?_, fun _ _ ↦ Filter.mem_of_superset Filter.univ_mem fun j _ ↦
              Or.inr ⟨n, hn, Or.inl ⟨j, rfl⟩⟩⟩
          rcases h with h | ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
      · rw [show {s | Sum.inl (n, s) ∈ Nb m b} = ∅ from by
          ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Nb]
          rintro (h | ⟨n', hn', h'⟩)
          · cases h
          · rcases h' with ⟨_, h⟩ | h
            · cases h; exact hn hn'
            · cases b <;> obtain ⟨_, h⟩ := h <;> cases h <;> exact hn hn']
        exact @isOpen_empty _ (katetovTopS P_set Q_set)
  have hSepSB : ∀ (na : ℕ) (bb : Bool),
      Disjoint (Subtype.val ⁻¹' {z | ∃ s ∈ Set.univ, z = Sum.inl (na, s)} : Set Y)
        (Subtype.val ⁻¹' Nb na bb) :=
    fun na bb ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, _, hz⟩ hnb ↦ by
      subst hz; rcases hnb with h | ⟨_, hn, ⟨_, h⟩ | h⟩
      · cases h
      · cases h; exact hn.ne rfl
      · cases bb <;> obtain ⟨_, h⟩ := h <;> cases h <;> exact hn.ne rfl
  have hSepBB : Disjoint (Subtype.val ⁻¹' Nb k false : Set Y) (Subtype.val ⁻¹' Nb k true) :=
    Set.disjoint_left.mpr fun ⟨_, hzY⟩ h₁ h₂ ↦ by
      rcases h₁ with rfl | ⟨n₁, hn₁, ⟨j₁, rfl⟩ | ⟨_, h₁⟩⟩
      · rcases h₂ with h | ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
      · exact hNoNat n₁ hn₁.le j₁ hzY
      · rcases h₂ with h | ⟨_, _, ⟨_, h⟩ | ⟨_, h₂⟩⟩ <;> cases h₁.symm.trans (by assumption)
  have hOpenSlice : ∀ (n : ℕ) {U : Set _}, @IsOpen _ (katetovTopS P_set Q_set) U →
      @IsOpen Y ((katetovTopX P_set Q_set).induced Subtype.val)
        (Subtype.val ⁻¹' {z | ∃ s ∈ U, z = Sum.inl (n, s)}) :=
    fun n {_} hU ↦ (katetovSliceOpen n hU).preimage_val
  have hOpenUnivSlice : ∀ n : ℕ, @IsOpen Y ((katetovTopX P_set Q_set).induced Subtype.val)
      (Subtype.val ⁻¹' {z | ∃ s ∈ Set.univ, z = Sum.inl (n, s)}) :=
    fun n ↦ hOpenSlice n (@isOpen_univ _ (katetovTopS P_set Q_set))
  refine ⟨fun {a b} hab ↦ ?_⟩
  rcases a with ⟨xa, hxa⟩; rcases b with ⟨xb, hxb⟩
  have hxab : xa ≠ xb := fun h ↦ hab (Subtype.ext h)
  rcases xa with ⟨na, sa⟩ | ba <;> rcases xb with ⟨nb, sb⟩ | bb
  · by_cases hnab : na = nb
    · subst hnab
      obtain ⟨U, V, hUo, hVo, hUa, hVb, hUV⟩ := @t2_separation _ (katetovTopS P_set Q_set) _ sa sb
        fun h ↦ hxab (congrArg Sum.inl (congrArg (na, ·) h))
      exact ⟨Subtype.val ⁻¹' {z | ∃ s ∈ U, z = Sum.inl (na, s)},
        Subtype.val ⁻¹' {z | ∃ s ∈ V, z = Sum.inl (na, s)},
        hOpenSlice na hUo, hOpenSlice na hVo, ⟨sa, hUa, rfl⟩, ⟨sb, hVb, rfl⟩,
        Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, hs₁, hz₁⟩ ⟨_, hs₂, hz₂⟩ ↦
          hUV.notMem_of_mem_left hs₁ ((Prod.mk.inj (Sum.inl.inj (hz₁.symm.trans hz₂))).2 ▸ hs₂)⟩
    · exact ⟨Subtype.val ⁻¹' {z | ∃ s ∈ Set.univ, z = Sum.inl (na, s)},
        Subtype.val ⁻¹' {z | ∃ s ∈ Set.univ, z = Sum.inl (nb, s)},
        hOpenUnivSlice na, hOpenUnivSlice nb, ⟨sa, trivial, rfl⟩, ⟨sb, trivial, rfl⟩,
        Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, _, hz₁⟩ ⟨_, _, hz₂⟩ ↦
          hnab (Prod.mk.inj (Sum.inl.inj (hz₁.symm.trans hz₂))).1⟩
  · exact ⟨Subtype.val ⁻¹' {z | ∃ s ∈ Set.univ, z = Sum.inl (na, s)}, Subtype.val ⁻¹' Nb na bb,
      hOpenUnivSlice na, (hNbOpen na bb).preimage_val, ⟨sa, trivial, rfl⟩, Or.inl rfl, hSepSB na bb⟩
  · exact ⟨Subtype.val ⁻¹' Nb nb ba, Subtype.val ⁻¹' {z | ∃ s ∈ Set.univ, z = Sum.inl (nb, s)},
      (hNbOpen nb ba).preimage_val, hOpenUnivSlice nb, Or.inl rfl, ⟨sb, trivial, rfl⟩,
      (hSepSB nb ba).symm⟩
  · have hne : ba ≠ bb := fun h ↦ hxab (congrArg Sum.inr h)
    refine ⟨Subtype.val ⁻¹' Nb k ba, Subtype.val ⁻¹' Nb k bb,
      (hNbOpen k ba).preimage_val, (hNbOpen k bb).preimage_val, Or.inl rfl, Or.inl rfl, ?_⟩
    cases ba <;> cases bb <;> first | exact absurd rfl hne | exact hSepBB | exact hSepBB.symm

private theorem finite_nonIsolated_katetovFinset {P_set Q_set : Set NatStar}
    (E : Finset (KatetovPiece P_set Q_set)) :
    @Finite {x : (⋃ B ∈ E, katetovBase B : Set _) |
      ¬ @IsOpen _ ((katetovTopX P_set Q_set).induced Subtype.val) ({x} : Set _)} := by
  classical
  let Y : Set ((ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool) := ⋃ B ∈ E, katetovBase B
  let pairPt (B C : KatetovPiece P_set Q_set) : Set ((ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool) :=
    match B, C with
    | .fan n _, .left φ => {Sum.inl (n, Sum.inr (Sum.inl (φ n)))}
    | .fan n _, .right ψ => {Sum.inl (n, Sum.inr (Sum.inr (ψ n)))}
    | .fan n _, .fan m u => if m = n then {Sum.inl (n, Sum.inr u)} else ∅
    | _, _ => ∅
  have hPairFin : ∀ B C, (pairPt B C).Finite := fun B C ↦ by
    cases B <;> cases C <;> dsimp only [pairPt]
    all_goals first | exact Set.finite_empty | exact Set.finite_singleton _ |
      (split_ifs <;> [exact Set.finite_singleton _; exact Set.finite_empty])
  let Fset : Set ((ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool) :=
    {Sum.inr false, Sum.inr true} ∪ ⋃ (B ∈ E) (C ∈ E), pairPt B C
  have hFfin : Fset.Finite := ((Set.finite_singleton _).insert _).union
    (E.finite_toSet.biUnion fun B _ ↦ E.finite_toSet.biUnion fun C _ ↦ hPairFin B C)
  refine ((hFfin.preimage Subtype.val_injective.injOn).subset fun ⟨x, hxY⟩ hxNot ↦ ?_).to_subtype
  by_contra hxNF; apply hxNot
  rcases x with ⟨n, s⟩ | b
  · rcases s with j | u
    · have hS : @IsOpen _ (katetovTopS P_set Q_set) {Sum.inl j} :=
        ⟨(fun _ h ↦ by simp at h), (fun _ h ↦ by simp at h)⟩
      have hPre : (Subtype.val ⁻¹' {z | ∃ s ∈ ({Sum.inl j} : Set _), z = Sum.inl (n, s)} : Set Y) =
          {⟨Sum.inl (n, Sum.inl j), hxY⟩} := by ext ⟨_, _⟩; simp [Subtype.ext_iff]
      rw [← hPre]; let _ := katetovTopX P_set Q_set
      exact (katetovSliceOpen n hS).preimage continuous_subtype_val
    · have hNoFan : ∀ u', KatetovPiece.fan n u' ∉ E := fun u' hu' ↦ by
        rcases Set.mem_iUnion₂.mp hxY with ⟨C, hCE, hxC⟩
        apply hxNF (Or.inr (Set.mem_iUnion₂.mpr ⟨.fan n u', hu', Set.mem_iUnion₂.mpr ⟨C, hCE, ?_⟩⟩))
        cases C with
        | left _ | right _ =>
          rcases hxC with h | ⟨_, h⟩
          · cases h
          · obtain ⟨hm, hu⟩ := Prod.mk.inj (Sum.inl.inj h); cases hm; cases hu; rfl
        | fan m v =>
          rcases hxC with ⟨_, h⟩ | h
          · cases h
          · obtain ⟨hm, hv⟩ := Prod.mk.inj (Sum.inl.inj (Set.mem_singleton_iff.mp h))
            cases hm; cases hv; simp [pairPt]
      have hS : @IsOpen _ (katetovTopS P_set Q_set) (Set.range Sum.inl ∪ {Sum.inr u}) :=
        ⟨fun _ _ ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ Or.inl ⟨_, rfl⟩,
          fun _ _ ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ Or.inl ⟨_, rfl⟩⟩
      have hPre : (Subtype.val ⁻¹' {z | ∃ s ∈ Set.range Sum.inl ∪ {Sum.inr u}, z = Sum.inl (n, s)} :
          Set Y) = {⟨Sum.inl (n, Sum.inr u), hxY⟩} := by
        ext ⟨z, hzY⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range,
          Set.mem_singleton_iff, Subtype.ext_iff]
        refine ⟨fun ⟨s, hs, hzs⟩ ↦ ?_, fun hz ↦ ⟨Sum.inr u, Or.inr rfl, hz⟩⟩
        rcases hs with ⟨j, rfl⟩ | rfl
        · subst hzs; exfalso; rcases Set.mem_iUnion₂.mp hzY with ⟨C, hCE, hzC⟩
          cases C with
          | left _ | right _ => rcases hzC with h | ⟨_, h⟩ <;> cases h
          | fan m v => rcases hzC with ⟨_, h⟩ | h <;> [cases h; cases h]; exact hNoFan v hCE
        · exact hzs
      rw [← hPre]; let _ := katetovTopX P_set Q_set
      exact (katetovSliceOpen n hS).preimage continuous_subtype_val
  · exfalso; apply hxNF; cases b <;> simp [Fset]

/-- **Theorem 7.4** (`main.tex:992-1018`): Let `P` be a full reflective subcategory of
`TopCat.{u}` closed under isomorphisms, contained in `isHaus` (Hausdorff spaces), and containing
the two-point discrete space `ULift.{u} Bool`. Then an object of `P.FullSubcategory` is finitely
generated with respect to embeddings if and only if it is empty. -/
theorem isFinitelyGeneratedWRT_embeddings_iff_isEmpty_of_le_isHaus
    (P : ObjectProperty TopCat.{u}) [Reflective P.ι] [P.IsClosedUnderIsomorphisms]
    (hle : P ≤ isHaus.{u}) (hD : P (TopCat.of (ULift.{u} Bool)))
    (X : P.FullSubcategory) :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings P) X ↔ IsEmpty X.obj := by
  refine ⟨fun hfg ↦ ?_, fun hEmp ↦
    isFinitelyGeneratedWRT_of_isInitial _ (isInitial_of_isEmpty_subcat hEmp)⟩
  classical
  by_cases hnot : ∃ Y : Type u, ¬ P (@TopCat.of Y ⊥)
  · exact isFinitelySmallWRT_embeddings_imp_isEmpty_of_not_discrete hD hnot hfg.isFinitelySmallWRT
  · push Not at hnot; by_contra hne; have hXne : Nonempty X.obj := not_isEmpty_iff.mp hne
    obtain ⟨P_set, Q_set, _, _, hPQ, hDenseP, hDenseQ⟩ := exists_uncountable_disjoint_dense_natStar
    have hNeOfDense : ∀ {R : Set NatStar}, Dense R → R.Nonempty := fun hR ↦
      let ⟨u, _⟩ := dense_mem_open_natStar Set.univ Set.infinite_univ
      let ⟨r, _, hr⟩ := hR.inter_open_nonempty Set.univ isOpen_univ ⟨u, trivial⟩; ⟨r, hr⟩
    let p₀ : P_set := ⟨(hNeOfDense hDenseP).some, (hNeOfDense hDenseP).some_mem⟩
    let q₀ : Q_set := ⟨(hNeOfDense hDenseQ).some, (hNeOfDense hDenseQ).some_mem⟩
    let X₀Type := (ℕ × (ℕ ⊕ P_set ⊕ Q_set)) ⊕ Bool; let t₀ := katetovTopX P_set Q_set
    let Y (E : Finset (KatetovPiece P_set Q_set)) : Set X₀Type := ⋃ B ∈ E, katetovBase B
    let tY (E : Finset (KatetovPiece P_set Q_set)) : TopologicalSpace (ULift.{u} (Y E)) :=
      @ULift.topologicalSpace _ (t₀.induced (Subtype.val : Y E → X₀Type))
    have hPY : ∀ E : Finset (KatetovPiece P_set Q_set),
        P (@TopCat.of (ULift.{u} (Y E)) (tY E)) := fun E ↦ by
      let _ : TopologicalSpace (Y E) := t₀.induced Subtype.val
      have _ : T2Space (Y E) := t2Space_katetovFinset hPQ E
      have _ : T2Space (ULift.{u} (Y E)) := Homeomorph.ulift.symm.t2Space
      refine prop_of_t2Space_finite_accPt hnot (TopCat.of (ULift.{u} (Y E)))
        (((Set.finite_coe_iff.mp (finite_nonIsolated_katetovFinset E)).preimage
          ULift.down_injective.injOn).subset fun z hz ↦ ?_)
      rw [Set.mem_ofPred_eq, accPt_top_iff_not_isOpen_singleton] at hz; intro hOpen; apply hz
      rw [show ({z} : Set (ULift.{u} (Y E))) = ULift.down ⁻¹' {z.down} from by
        ext w; exact ⟨fun h ↦ h ▸ rfl, fun h ↦ ULift.ext h⟩]
      exact hOpen.preimage Homeomorph.ulift.continuous
    let Idx := ULift.{u} (Finset (KatetovPiece P_set Q_set))
    let : PartialOrder Idx :=
      { le := fun a b ↦ a.down ≤ b.down, le_refl := fun _ ↦ le_rfl,
        le_trans := fun _ _ _ hab hbc ↦ hab.trans hbc,
        le_antisymm := fun _ _ hab hba ↦ ULift.ext (hab.antisymm hba) }
    have : IsDirected Idx (· ≤ ·) := ⟨fun a b ↦ ⟨ULift.up (a.down ∪ b.down),
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
    have : Nonempty Idx := ⟨ULift.up ∅⟩
    let incl {E₁ E₂ : Idx} (h : E₁ ≤ E₂) : ULift.{u} (Y E₁.down) → ULift.{u} (Y E₂.down) :=
      fun x ↦ ULift.up ⟨x.down.1, Set.biUnion_subset_biUnion_left h x.down.2⟩
    have hEmb : ∀ {E₁ E₂ : Idx} (h : E₁ ≤ E₂),
        @Topology.IsEmbedding _ _ (tY E₁.down) (tY E₂.down) (incl h) := fun h ↦ by
      let _ := t₀
      exact (Homeomorph.ulift.symm.isEmbedding.comp
        (Topology.IsEmbedding.inclusion (Set.biUnion_subset_biUnion_left h))).comp
        Homeomorph.ulift.isEmbedding
    let D : Idx ⥤ P.FullSubcategory :=
      { obj := fun E ↦ ⟨@TopCat.of (ULift.{u} (Y E.down)) (tY E.down), hPY E.down⟩
        map := fun h ↦ ObjectProperty.homMk (@TopCat.ofHom (ULift.{u} (Y _)) (ULift.{u} (Y _))
          (tY _) (tY _) (@ContinuousMap.mk _ _ (tY _) (tY _)
            (incl (leOfHom h)) (hEmb (leOfHom h)).continuous))
        map_id := fun _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl
        map_comp := fun _ _ ↦ P.hom_ext <| TopCat.ext fun _ ↦ rfl }
    have hD_emb : DiagramIn (subcatEmbeddings P) D := diagramIn_iff.mpr fun _ _ h ↦ by
      rw [subcatEmbeddings_iff]; exact hEmb (leOfHom h)
    have hCov : ∀ x : X₀Type, ∃ B : KatetovPiece P_set Q_set, x ∈ katetovBase B := fun x ↦ by
      rcases x with ⟨n, j | p | q⟩ | _ | _
      · exact ⟨.fan n (Sum.inl p₀), Or.inl ⟨j, rfl⟩⟩
      · exact ⟨.fan n (Sum.inl p), Or.inr rfl⟩
      · exact ⟨.fan n (Sum.inr q), Or.inr rfl⟩
      · exact ⟨.left fun _ ↦ p₀, Or.inl rfl⟩
      · exact ⟨.right fun _ ↦ q₀, Or.inl rfl⟩
    let Z_top : TopologicalSpace (ULift.{u} X₀Type) :=
      ⨆ E : Idx, (tY E.down).coinduced fun z : ULift.{u} (Y E.down) ↦ ULift.up z.down.1
    let Z : TopCat.{u} := @TopCat.of (ULift.{u} X₀Type) Z_top
    let c : Cocone (D ⋙ P.ι) :=
      { pt := Z
        ι := { app := fun E ↦ @TopCat.ofHom (ULift.{u} (Y E.down)) Z (tY E.down) Z_top
                (@ContinuousMap.mk _ _ (tY E.down) Z_top (fun z ↦ ULift.up z.down.1)
                  (continuous_iff_coinduced_le.mpr (le_iSup (fun E : Idx ↦
                    (tY E.down).coinduced fun z ↦ ULift.up z.down.1) E)))
               naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl } }
    let descFun (s : Cocone (D ⋙ P.ι)) (x : Z) : s.pt := let B := (hCov x.down).choose
      s.ι.app (ULift.up {B}) (ULift.up ⟨x.down,
        Set.mem_biUnion (Finset.mem_singleton_self B) (hCov x.down).choose_spec⟩)
    have hFac : ∀ (s : Cocone (D ⋙ P.ι)) (E : Idx) (z : ULift.{u} (Y E.down)),
        descFun s (ULift.up z.down.1) = s.ι.app E z := fun s E z ↦ by
      dsimp only [descFun]; let B := (hCov z.down.1).choose
      exact (congr($(s.w (homOfLE (Finset.subset_union_left : {B} ⊆ {B} ∪ E.down)))
        (ULift.up ⟨z.down.1, Set.mem_biUnion (Finset.mem_singleton_self B)
          (hCov z.down.1).choose_spec⟩))).symm.trans
        (congr($(s.w (homOfLE (Finset.subset_union_right : E.down ⊆ {B} ∪ E.down))) z))
    have hc : IsColimit c :=
      { desc := fun s ↦ @TopCat.ofHom Z s.pt Z_top s.pt.str (@ContinuousMap.mk _ _ Z_top s.pt.str
          (descFun s) (@continuous_def _ _ Z_top s.pt.str _ |>.mpr fun U hU ↦ by
            rw [@isOpen_iSup_iff]; intro E; rw [isOpen_coinduced]
            have hPre : (fun z : ULift.{u} (Y E.down) ↦ ULift.up z.down.1) ⁻¹'
                (descFun s ⁻¹' U) = (s.ι.app E : ULift.{u} (Y E.down) → s.pt) ⁻¹' U := by
              ext z; simp [hFac s E z]
            exact hPre ▸ hU.preimage (s.ι.app E).hom.continuous))
        fac := fun s E ↦ TopCat.ext fun z ↦ hFac s E z
        uniq := fun s m hm ↦ TopCat.ext fun x ↦ congr($(hm (ULift.up {(hCov x.down).choose}))
          (ULift.up ⟨x.down, Set.mem_biUnion (Finset.mem_singleton_self _)
            (hCov x.down).choose_spec⟩)) }
    have hbij := bijective_unit_of_isFinitelyGeneratedWRT_embeddings hXne hfg hD_emb hc
    let R := (reflector P.ι).obj Z; let η := (reflectorAdjunction P.ι).unit.app Z
    have hT2R : T2Space (P.ι.obj R) := isHaus_iff.mp (hle _ R.property)
    have hEq_pq : η (ULift.up (Sum.inr false)) = η (ULift.up (Sum.inr true)) := by
      by_contra hne_pq
      obtain ⟨Gp, Gq, hGpOp, hGqOp, hpGp, hqGq, hGpGq⟩ := @t2_separation _ _ hT2R _ _ hne_pq
      let Up : Set X₀Type := ULift.up ⁻¹' (η ⁻¹' Gp); let Uq : Set X₀Type := ULift.up ⁻¹' (η ⁻¹' Gq)
      have hOpenPiece : ∀ {G : Set (P.ι.obj R)}, IsOpen G →
          ∀ B : KatetovPiece P_set Q_set, ∃ W : Set X₀Type,
            t₀.IsOpen W ∧ ∀ z ∈ katetovBase B, (z ∈ W ↔ z ∈ ULift.up ⁻¹' (η ⁻¹' G)) := by
        intro G hG B
        have hInd : (t₀.induced (Subtype.val : Y {B} → X₀Type)).IsOpen
            (Subtype.val ⁻¹' (ULift.up ⁻¹' (η ⁻¹' G))) :=
          ((hG.preimage η.hom.continuous).preimage
            (c.ι.app (ULift.up {B})).hom.continuous).preimage
              (@continuous_uliftUp (Y {B}) (t₀.induced Subtype.val))
        obtain ⟨W, hWOp, hWpre⟩ := (isOpen_induced_iff (t := t₀) (f := Subtype.val)).mp hInd
        exact ⟨W, hWOp, fun z hz ↦ (congrArg (fun S : Set (Y {B}) ↦
          (⟨z, Set.mem_biUnion (Finset.mem_singleton_self B) hz⟩ : Y {B}) ∈ S) hWpre).to_iff⟩
      have hTailP : ∃ k₁ : ℕ, ∀ n > k₁, ∀ p : P_set, Sum.inl (n, Sum.inr (Sum.inl p)) ∈ Up := by
        by_contra hNo; push Not at hNo
        let φ (n : ℕ) : P_set :=
          if h : ∃ p : P_set, Sum.inl (n, Sum.inr (Sum.inl p)) ∉ Up then h.choose else p₀
        obtain ⟨W, hWOp, hWmem⟩ := hOpenPiece hGpOp (.left φ)
        obtain ⟨k₁, hk₁⟩ := hWOp.1 ((hWmem _ (Or.inl rfl)).mpr hpGp)
        obtain ⟨n, hn, p, hp⟩ := hNo k₁
        have hex : ∃ q : P_set, Sum.inl (n, Sum.inr (Sum.inl q)) ∉ Up := ⟨p, hp⟩
        have hφ : Sum.inl (n, Sum.inr (Sum.inl (φ n))) ∉ Up := by
          dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
        exact hφ ((hWmem _ (Or.inr ⟨n, rfl⟩)).mp ((hk₁ n hn).2 (φ n)))
      have hTailQ : ∃ k₂ : ℕ, ∀ n > k₂, ∀ q : Q_set, Sum.inl (n, Sum.inr (Sum.inr q)) ∈ Uq := by
        by_contra hNo; push Not at hNo
        let ψ (n : ℕ) : Q_set :=
          if h : ∃ q : Q_set, Sum.inl (n, Sum.inr (Sum.inr q)) ∉ Uq then h.choose else q₀
        obtain ⟨W, hWOp, hWmem⟩ := hOpenPiece hGqOp (.right ψ)
        obtain ⟨k₂, hk₂⟩ := hWOp.2.1 ((hWmem _ (Or.inl rfl)).mpr hqGq)
        obtain ⟨n, hn, q, hq⟩ := hNo k₂
        have hex : ∃ r : Q_set, Sum.inl (n, Sum.inr (Sum.inr r)) ∉ Uq := ⟨q, hq⟩
        have hψ : Sum.inl (n, Sum.inr (Sum.inr (ψ n))) ∉ Uq := by
          dsimp only [ψ]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec
        exact hψ ((hWmem _ (Or.inr ⟨n, rfl⟩)).mp ((hk₂ n hn).2 (ψ n)))
      obtain ⟨k₁, hk₁⟩ := hTailP; obtain ⟨k₂, hk₂⟩ := hTailQ; let n := max k₁ k₂ + 1
      let Ap : Set ℕ := {j : ℕ | Sum.inl (n, Sum.inl j) ∈ Up}
      let Aq : Set ℕ := {j : ℕ | Sum.inl (n, Sum.inl j) ∈ Uq}
      have hFinSet : ∀ {R : Set NatStar} {A : Set ℕ}, Dense R →
          (∀ r : R, A ∈ (r.1 : Ultrafilter ℕ)) → (Set.univ \ A).Finite := fun hR hA ↦
        (finite_compl_biUnion_of_dense_natStar hR (fun _ ↦ _) hA).subset
          fun j ⟨hU, hj⟩ ↦ ⟨hU, fun h ↦ hj (let ⟨_, hm⟩ := Set.mem_iUnion.mp h; hm)⟩
      have hFinP : (Set.univ \ Ap).Finite := hFinSet hDenseP fun p ↦ by
        obtain ⟨W, hWOp, hWmem⟩ := hOpenPiece hGpOp (.fan n (Sum.inl p))
        exact Filter.mem_of_superset ((hWOp.2.2 n).1 p ((hWmem _ (Or.inr rfl)).mpr
          (hk₁ n (Nat.lt_succ_of_le (le_max_left _ _)) p))) fun j hj ↦
            (hWmem _ (Or.inl ⟨j, rfl⟩)).mp hj
      have hFinQ : (Set.univ \ Aq).Finite := hFinSet hDenseQ fun q ↦ by
        obtain ⟨W, hWOp, hWmem⟩ := hOpenPiece hGqOp (.fan n (Sum.inr q))
        exact Filter.mem_of_superset ((hWOp.2.2 n).2 q ((hWmem _ (Or.inr rfl)).mpr
          (hk₂ n (Nat.lt_succ_of_le (le_max_right _ _)) q))) fun j hj ↦
            (hWmem _ (Or.inl ⟨j, rfl⟩)).mp hj
      have hInf : (Ap ∩ Aq).Infinite := fun hFin ↦ Set.infinite_univ
        ((hFin.union (hFinP.union hFinQ)).subset fun j _ ↦ by
          by_cases h1 : j ∈ Ap <;> by_cases h2 : j ∈ Aq <;> simp [h1, h2])
      obtain ⟨j, hjP, hjQ⟩ := hInf.nonempty; exact hGpGq.notMem_of_mem_left hjP hjQ
    exact Bool.false_ne_true (Sum.inr.inj (congrArg ULift.down (hbij.injective hEq_pq)))

end Theorem74

end Papers.arxiv_2302_00050
