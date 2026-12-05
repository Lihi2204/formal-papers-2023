/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Bicategory.Span.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Papers.arxiv_2310_18673.BimoduleBicategory
public import Papers.arxiv_2310_18673.CylinderDehnTwist
public import Papers.arxiv_2310_18673.PiTwo

import Mathlib.Tactic.FinCases

/-!
# Examples and Counterexamples of `π₂`-Indexings

This module formalizes the suite of six examples and counterexamples of `π₂`-indexings and
`π₂`-opindexings on decorated bicategories:

1. **Deloopings of groups and abelian groups**:
   `TwoSingleObj` constructs the strict 2-category `2Ω A` with one `0`-cell, one `1`-cell, and
   `2`-cells `A` for a commutative group `A`, identifies `PiTwo (TwoSingleObj A) ()` with `A`
   (`twoSingleObjPiTwoEquiv`), and equates `π₂`-indexings and `π₂`-opindexings on
   `(SingleObj G, TwoSingleObj A)` with group actions `G →* MulAut A` and `Gᵐᵒᵖ →* MulAut A`
   (`abelianGroupPiTwoIndexingEquiv`, `abelianGroupPiTwoOpindexingEquiv`).
2. **Monoidal categories and linear counterexamples**:
   `monoidalSingleObjPiTwoEquiv` identifies `π₂` of the single-object bicategory
   `MonoidalSingleObj C` with `End (𝟙_ C)`, and `tensorCatPiTwoIndexingEquiv` and
   `tensorCatPiTwoOpindexingEquiv` give the sharp equivalences between `π₂`-indexings and
   `π₂`-opindexings on `(SingleObj G, MonoidalSingleObj C)` and homomorphisms
   `G →* MulAut (End (𝟙_ C))` and `Gᵐᵒᵖ →* MulAut (End (𝟙_ C))`. Over `K = ZMod 3` and
   `G = Multiplicative (ZMod 2)`, `moduleCatEndUnitEquiv`,
   `subsingleton_piTwoIndexing_zmod2_zmod3`, `signChar`, `one_ne_signChar`,
   `not_equiv_char_zmod3`, and `rat_mul_two_not_monoidHom` show that monoid automorphisms of `K`
   need not coincide with units `Kˣ`.
3. **Rings, surjective morphisms, center-preserving morphisms, and bimodules**:
   `ringBimodPiTwoEquivCenter` identifies `PiTwo RingBimod R` with `Submonoid.center R.ring`;
   `RingCenter`, `RingSurj`, and `ringSurjToRingCenter` build the categories of center-preserving
   and surjective ring morphisms and their canonical `π₂`-indexings
   `ringCenterPiTwoIndexing` and `ringSurjPiTwoIndexing`.
4. **Spans and cospans**:
   `subsingleton_piTwo_spanBicat`, `unique_piTwoIndexing_spanBicat`,
   `unique_piTwoOpindexing_spanBicat`, and their duals `subsingleton_piTwo_cospanBicat`,
   `unique_piTwoIndexing_cospanBicat`, `unique_piTwoOpindexing_cospanBicat` prove triviality of
   `π₂` and uniqueness of `π₂`-indexings and `π₂`-opindexings on spans and cospans.
5. **Cobordisms, cylinder Dehn twist counterexample, and interval homotopy**:
   Exports `Manifold.cylinderDehnTwist_eq_left`, `Manifold.cylinderDehnTwist_eq_right`,
   `Manifold.cylinderDehnTwist_ne_id`, and `Manifold.not_homotopicRelBoundary_cylinderDehnTwist` as
   the `n = 1`, `X = Circle` counterexample, packages `cylinderDehnTwist_refutation`, and proves
   the 0-dimensional endpoint-fixing straight-line homotopy theorem
   `interval_homotopicRel_id_of_eq_boundary`.
6. **Nonexistence on distinct `π₂` fibers**:
   `WalkingIso` and `TwoObjDistinctPiTwo`, with `piTwo_twoObjDistinct_false_subsingleton`,
   `piTwo_twoObjDistinct_true_nontrivial`, `isEmpty_piTwoIndexing_walkingIso`, and
   `isEmpty_piTwoOpindexing_walkingIso`, construct a decorated 2-category admitting neither
   `π₂`-indexings nor `π₂`-opindexings.

## Main declarations

- `TwoSingleObj`, `twoSingleObjPiTwoEquiv`, `singleObjPiTwoIndexingEquiv`,
  `singleObjPiTwoOpindexingEquiv`, `abelianGroupPiTwoIndexingEquiv`,
  `abelianGroupPiTwoOpindexingEquiv`
- `monoidalSingleObjPiTwoEquiv`, `tensorCatPiTwoIndexingEquiv`,
  `tensorCatPiTwoOpindexingEquiv`, `moduleCatEndUnitEquiv`,
  `subsingleton_piTwoIndexing_zmod2_zmod3`, `signChar`, `one_ne_signChar`,
  `not_equiv_char_zmod3`, `rat_mul_two_not_monoidHom`
- `ringBimodPiTwoEquivCenter`, `RingCenter`, `RingSurj`, `ringSurjToRingCenter`,
  `ringCenterPiTwoIndexing`, `ringSurjPiTwoIndexing`
- `spanBicatObjEquiv`, `subsingleton_piTwo_spanBicat`, `unique_piTwoIndexing_spanBicat`,
  `unique_piTwoOpindexing_spanBicat`, `cospanBicatObjEquiv`, `subsingleton_piTwo_cospanBicat`,
  `unique_piTwoIndexing_cospanBicat`, `unique_piTwoOpindexing_cospanBicat`
- `cylinderDehnTwist_refutation`, `interval_homotopicRel_id_of_eq_boundary`
- `WalkingIso`, `TwoObjDistinctPiTwo`, `piTwo_twoObjDistinct_false_subsingleton`,
  `piTwo_twoObjDistinct_true_nontrivial`, `isEmpty_piTwoIndexing_walkingIso`,
  `isEmpty_piTwoOpindexing_walkingIso`

## Source correspondence

Formalization of Subsection `\label{ss:endindexings}` examples from Juan Orendain and José Rubén
Maldonado-Herrera, *Internalizations of decorated bicategories via $\pi_2$-indexings*
(`main.tex`, `arXiv:2310.18673`):

- `\label{ex:abeliangroups}`: `TwoSingleObj`, `twoSingleObjPiTwoEquiv`,
  `abelianGroupPiTwoIndexingEquiv`, `abelianGroupPiTwoOpindexingEquiv`.
- `\label{ex:tensorcats}`: `monoidalSingleObjPiTwoEquiv`, `tensorCatPiTwoIndexingEquiv`,
  `tensorCatPiTwoOpindexingEquiv`, and the counterexample/sharp-repair family over `ZMod 3` and
  `ℚ`.
- `\label{ex:spanscospansindexing}` ($\mathbf{Mod}$, $\mathbf{Ring}^{\mathrm{surj}}$,
  $\mathbf{Ring}^Z$, $\mathbf{Span}$, and $\mathbf{coSpan}$): `ringBimodPiTwoEquivCenter`,
  `RingCenter`, `RingSurj`, `ringSurjToRingCenter`, `ringCenterPiTwoIndexing`,
  `ringSurjPiTwoIndexing`, `subsingleton_piTwo_spanBicat`, `unique_piTwoIndexing_spanBicat`,
  `unique_piTwoOpindexing_spanBicat`, `subsingleton_piTwo_cospanBicat`,
  `unique_piTwoIndexing_cospanBicat`, `unique_piTwoOpindexing_cospanBicat`.
- `\label{ex:bordismsindexings}`: `Manifold.cylinderDehnTwist_eq_left`,
  `Manifold.cylinderDehnTwist_eq_right`, `Manifold.cylinderDehnTwist_ne_id`,
  `Manifold.not_homotopicRelBoundary_cylinderDehnTwist`, `cylinderDehnTwist_refutation`,
  `interval_homotopicRel_id_of_eq_boundary`.
- `\label{ex:noindexing}`: `WalkingIso`, `TwoObjDistinctPiTwo`,
  `piTwo_twoObjDistinct_false_subsingleton`, `piTwo_twoObjDistinct_true_nontrivial`,
  `isEmpty_piTwoIndexing_walkingIso`, `isEmpty_piTwoOpindexing_walkingIso`.

## Formalization Notes

- Statement discrepancy in `\label{ex:tensorcats}` (`arXiv:2310.18673`): a `π₂`-indexing on
  `(SingleObj G, MonoidalSingleObj C)` sends morphisms of `G` to monoid automorphisms
  `MulAut (End (𝟙_ C))` rather than characters `G →* Kˣ`. Over `K = ZMod 3` and
  `G = Multiplicative (ZMod 2)`, `PiTwoIndexing` is subsingleton whereas `G →* (ZMod 3)ˣ` has
  at least two distinct elements (`1 ≠ signChar`), witnessed by `not_equiv_char_zmod3`, while
  `tensorCatPiTwoIndexingEquiv` and `tensorCatPiTwoOpindexingEquiv` establish the sharp
  equivalences with `G →* MulAut (End (𝟙_ C))` and `Gᵐᵒᵖ →* MulAut (End (𝟙_ C))`.
- Statement discrepancy in `\label{ex:bordismsindexings}` (`arXiv:2310.18673`): for `n = 1` and
  `X = Circle`, `Manifold.cylinderDehnTwist` fixes boundary collars yet is not homotopic to the
  identity relative to the boundary (`Manifold.not_homotopicRelBoundary_cylinderDehnTwist`),
  while the claim holds for `n = 0` on the unit interval
  (`interval_homotopicRel_id_of_eq_boundary`).
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory

universe v v₁ v₂ u u₁ u₂

section AbelianGroups

/-! ### Example 3.2: Deloopings of Groups and Abelian Groups -/

/-- Single-object strict 2-category `2Ω A` associated to a commutative group `A`, having one
object `Unit.unit`, one 1-cell `Unit.unit`, and `2`-cells `A` with vertical composition given by
multiplication on `A`. -/
@[nolint unusedArguments, implicit_reducible]
def TwoSingleObj (_A : Type u₂) : Type :=
  Unit
deriving Inhabited, Unique

namespace TwoSingleObj

variable {A : Type u₂} [CommGroup A]

/-- `CategoryStruct` on `TwoSingleObj A` with `1`-cells `Unit`. -/
instance instCategoryStruct : CategoryStruct.{0} (TwoSingleObj A) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

/-- Vertical category structure on `1`-cells of `TwoSingleObj A`, with `2`-cells `A` and
composition given by multiplication in `A`. -/
instance instCategoryHom (a b : TwoSingleObj A) : Category.{u₂} (a ⟶ b) where
  Hom _ _ := A
  id _ := 1
  comp x y := x * y
  id_comp x := one_mul x
  comp_id x := mul_one x
  assoc x y z := mul_assoc x y z

/-- Bicategory structure on `TwoSingleObj A` with `1`-cells `Unit` and `2`-cells `A`. -/
instance instBicategory : Bicategory.{u₂, 0} (TwoSingleObj A) where
  toCategoryStruct := instCategoryStruct
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator f g h := Iso.refl (f ≫ g ≫ h)
  leftUnitor f := Iso.refl f
  rightUnitor f := Iso.refl f
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft η := by
    change η = (1 : A) * (η * (1 : A))
    simp
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ η
    change η = (1 : A) * (η * (1 : A))
    simp
  id_whiskerRight _ _ := rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id η := by
    change η = (1 : A) * (η * (1 : A))
    simp
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η _ _
    change η = (1 : A) * (η * (1 : A))
    simp
  whisker_assoc := by
    intro _ _ _ _ _ _ _ η _
    change η = (1 : A) * (η * (1 : A))
    simp
  whisker_exchange η θ := mul_comm θ η
  pentagon := by
    intros
    change (1 : A) * ((1 : A) * (1 : A)) = (1 : A) * (1 : A)
    simp
  triangle := by
    intros
    change (1 : A) * (1 : A) = (1 : A)
    simp

/-- `TwoSingleObj A` is a strict bicategory. -/
instance instStrict : Bicategory.Strict (TwoSingleObj A) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end TwoSingleObj

/-- Canonical multiplicative isomorphism identifying `PiTwo (TwoSingleObj A) ()` with `A`. -/
def twoSingleObjPiTwoEquiv (A : Type u₂) [CommGroup A] :
    PiTwo (TwoSingleObj A) () ≃* A where
  toFun x := x.val
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma twoSingleObjPiTwoEquiv_apply (A : Type u₂) [CommGroup A]
    (x : PiTwo (TwoSingleObj A) ()) :
    twoSingleObjPiTwoEquiv A x = x.val :=
  rfl

@[simp, grind =]
lemma twoSingleObjPiTwoEquiv_symm_apply (A : Type u₂) [CommGroup A] (a : A) :
    (twoSingleObjPiTwoEquiv A).symm a = ⟨a⟩ :=
  rfl

/-- Equivalence between `π₂`-indexings on `(SingleObj G, B)` and group homomorphisms
`G →* MulAut M`, given a multiplicative isomorphism `h : PiTwo B b ≃* M` for
`b = e (SingleObj.star G)`. -/
def singleObjPiTwoIndexingEquiv
    (G : Type u₁) [Group G] {B : Type u₂} [Bicategory.{v, u} B]
    (e : SingleObj G ≃ B) {b : B} (hb : e (SingleObj.star G) = b)
    {M : Type*} [Monoid M] (h : PiTwo B b ≃* M) :
    PiTwoIndexing (SingleObj G) B e ≃ (G →* MulAut M) where
  toFun Φ :=
    { toFun := fun g ↦
        h.symm.trans
          (({ toFun := fun x ↦
                hb ▸ Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g (hb.symm ▸ x)
              invFun := fun x ↦
                hb ▸ Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g⁻¹ (hb.symm ▸ x)
              left_inv := fun x ↦ by
                subst hb
                have hc : (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g⁻¹).comp
                    (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g) =
                    MonoidHom.id _ := by
                  rw [← Φ.map_comp]
                  change Φ.map (a := SingleObj.star G) (b := SingleObj.star G) (g⁻¹ * g) = _
                  rw [inv_mul_cancel]
                  exact Φ.map_id (SingleObj.star G)
                exact DFunLike.congr_fun hc x
              right_inv := fun x ↦ by
                subst hb
                have hc : (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g).comp
                    (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g⁻¹) =
                    MonoidHom.id _ := by
                  rw [← Φ.map_comp]
                  change Φ.map (a := SingleObj.star G) (b := SingleObj.star G) (g * g⁻¹) = _
                  rw [mul_inv_cancel]
                  exact Φ.map_id (SingleObj.star G)
                exact DFunLike.congr_fun hc x
              map_mul' := fun x y ↦ by
                subst hb
                exact (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g).map_mul x y } :
            PiTwo B b ≃* PiTwo B b).trans h)
      map_one' := by
        subst hb
        ext m
        have hid : Φ.map (a := SingleObj.star G) (b := SingleObj.star G) (1 : G) =
            MonoidHom.id _ :=
          Φ.map_id (SingleObj.star G)
        change h (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) (1 : G) (h.symm m)) = m
        rw [hid]
        simp
      map_mul' := fun g₁ g₂ ↦ by
        subst hb
        ext m
        let f₁ : SingleObj.star G ⟶ SingleObj.star G := g₁
        let f₂ : SingleObj.star G ⟶ SingleObj.star G := g₂
        have hcomp : Φ.map (a := SingleObj.star G) (b := SingleObj.star G) (g₁ * g₂) =
            (Φ.map f₁).comp (Φ.map f₂) := by
          rw [← Φ.map_comp]
          rfl
        change h (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) (g₁ * g₂) (h.symm m)) =
          h (Φ.map f₁ (h.symm (h (Φ.map f₂ (h.symm m)))))
        rw [hcomp]
        simp }
  invFun φ :=
    { map := fun {a c} g ↦
        { toFun := fun x ↦
            hb.symm ▸ (h.symm (φ g (h (hb ▸ x))))
          map_one' := by
            subst hb
            have hc : e a = e (SingleObj.star G) :=
              congrArg e (Subsingleton.elim a (SingleObj.star G))
            cases hc
            apply PiTwo.ext
            simp
          map_mul' := fun x y ↦ by
            subst hb
            have hc : e a = e (SingleObj.star G) :=
              congrArg e (Subsingleton.elim a (SingleObj.star G))
            have hc' : e c = e (SingleObj.star G) :=
              congrArg e (Subsingleton.elim c (SingleObj.star G))
            cases hc
            cases hc'
            simp }
      map_id := fun a ↦ by
        subst hb
        ext x
        have hc : e a = e (SingleObj.star G) :=
          congrArg e (Subsingleton.elim a (SingleObj.star G))
        cases hc
        have h1 : φ (𝟙 a) = 1 := φ.map_one
        change (h.symm (φ (𝟙 a) (h x))).val = x.val
        rw [h1]
        simp
      map_comp := fun {a c d} g₁ g₂ ↦ by
        subst hb
        ext x
        have hc : e a = e (SingleObj.star G) :=
          congrArg e (Subsingleton.elim a (SingleObj.star G))
        have hc' : e c = e (SingleObj.star G) :=
          congrArg e (Subsingleton.elim c (SingleObj.star G))
        have hc'' : e d = e (SingleObj.star G) :=
          congrArg e (Subsingleton.elim d (SingleObj.star G))
        cases hc
        cases hc'
        cases hc''
        have hm : φ (g₁ ≫ g₂) = φ g₂ * φ g₁ := by
          change φ (g₂ * g₁) = _
          exact φ.map_mul g₂ g₁
        change (h.symm (φ (g₁ ≫ g₂) (h x))).val =
          (h.symm (φ g₂ (h (h.symm (φ g₁ (h x)))))).val
        rw [hm]
        simp }
  left_inv Φ := by
    subst hb
    ext a c g x
    have hc : e a = e (SingleObj.star G) :=
      congrArg e (Subsingleton.elim a (SingleObj.star G))
    have hc' : e c = e (SingleObj.star G) :=
      congrArg e (Subsingleton.elim c (SingleObj.star G))
    cases hc
    cases hc'
    change (h.symm (h (Φ.map (a := a) (b := c) g (h.symm (h x))))).val =
      (Φ.map (a := a) (b := c) g x).val
    simp
  right_inv φ := by
    subst hb
    ext g m
    change h (h.symm (φ g (h (h.symm m)))) = φ g m
    simp

@[simp, grind =]
lemma singleObjPiTwoIndexingEquiv_apply
    (G : Type u₁) [Group G] {B : Type u₂} [Bicategory.{v, u} B]
    (e : SingleObj G ≃ B) {b : B} (hb : e (SingleObj.star G) = b)
    {M : Type*} [Monoid M] (h : PiTwo B b ≃* M) (Φ : PiTwoIndexing (SingleObj G) B e)
    (g : G) (m : M) :
    singleObjPiTwoIndexingEquiv G e hb h Φ g m =
      h (hb ▸ Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g (hb.symm ▸ h.symm m)) :=
  rfl

@[simp, grind =]
lemma singleObjPiTwoIndexingEquiv_symm_apply_map
    (G : Type u₁) [Group G] {B : Type u₂} [Bicategory.{v, u} B]
    (e : SingleObj G ≃ B) {b : B} (hb : e (SingleObj.star G) = b)
    {M : Type*} [Monoid M] (h : PiTwo B b ≃* M) (φ : G →* MulAut M)
    {a c : SingleObj G} (g : a ⟶ c) (x : PiTwo B (e a)) :
    ((singleObjPiTwoIndexingEquiv G e hb h).symm φ).map g x =
      hb.symm ▸ h.symm (φ g (h (hb ▸ x))) :=
  rfl

/-- Equivalence between `π₂`-opindexings on `(SingleObj G, B)` and contravariant group
homomorphisms `Gᵐᵒᵖ →* MulAut M`, given a multiplicative isomorphism `h : PiTwo B b ≃* M` for
`b = e (SingleObj.star G)`. -/
def singleObjPiTwoOpindexingEquiv
    (G : Type u₁) [Group G] {B : Type u₂} [Bicategory.{v, u} B]
    (e : SingleObj G ≃ B) {b : B} (hb : e (SingleObj.star G) = b)
    {M : Type*} [Monoid M] (h : PiTwo B b ≃* M) :
    PiTwoOpindexing (SingleObj G) B e ≃ (Gᵐᵒᵖ →* MulAut M) where
  toFun Φ :=
    { toFun := fun g ↦
        h.symm.trans
          (({ toFun := fun x ↦
                hb ▸ Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop (hb.symm ▸ x)
              invFun := fun x ↦
                hb ▸ Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop⁻¹
                  (hb.symm ▸ x)
              left_inv := fun x ↦ by
                subst hb
                have hc :
                    (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop⁻¹).comp
                      (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop) =
                    MonoidHom.id _ := by
                  rw [← Φ.mapOp_comp]
                  change Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G)
                    (g.unop * g.unop⁻¹) = _
                  rw [mul_inv_cancel]
                  exact Φ.mapOp_id (SingleObj.star G)
                exact DFunLike.congr_fun hc x
              right_inv := fun x ↦ by
                subst hb
                have hc :
                    (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop).comp
                      (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop⁻¹) =
                    MonoidHom.id _ := by
                  rw [← Φ.mapOp_comp]
                  change Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G)
                    (g.unop⁻¹ * g.unop) = _
                  rw [inv_mul_cancel]
                  exact Φ.mapOp_id (SingleObj.star G)
                exact DFunLike.congr_fun hc x
              map_mul' := fun x y ↦ by
                subst hb
                exact (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop).map_mul
                  x y } :
            PiTwo B b ≃* PiTwo B b).trans h)
      map_one' := by
        subst hb
        ext m
        have hid : Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) (1 : G) =
            MonoidHom.id _ :=
          Φ.mapOp_id (SingleObj.star G)
        change h (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) (1 : G) (h.symm m)) = m
        rw [hid]
        simp
      map_mul' := fun g₁ g₂ ↦ by
        subst hb
        ext m
        let f₁ : SingleObj.star G ⟶ SingleObj.star G := g₁.unop
        let f₂ : SingleObj.star G ⟶ SingleObj.star G := g₂.unop
        have hcomp : Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) (g₁ * g₂).unop =
            (Φ.mapOp f₁).comp (Φ.mapOp f₂) := by
          rw [← Φ.mapOp_comp]
          rfl
        change h (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) (g₁ * g₂).unop
            (h.symm m)) =
          h (Φ.mapOp f₁ (h.symm (h (Φ.mapOp f₂ (h.symm m)))))
        rw [hcomp]
        simp }
  invFun φ :=
    { map := fun {a c} g ↦
        { toFun := fun x ↦
            hb.symm ▸ (h.symm (φ (MulOpposite.op g.unop) (h (hb ▸ x))))
          map_one' := by
            subst hb
            obtain rfl : a = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
            obtain rfl : c = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
            apply PiTwo.ext
            change (h.symm (φ (MulOpposite.op g.unop)
              (h (1 : PiTwo B (e (SingleObj.star G)))))).val =
              (1 : PiTwo B (e (SingleObj.star G))).val
            rw [map_one, map_one, map_one, PiTwo.val_one]
          map_mul' := fun x y ↦ by
            subst hb
            obtain rfl : a = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
            obtain rfl : c = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
            let x' : PiTwo B (e (SingleObj.star G)) := x
            let y' : PiTwo B (e (SingleObj.star G)) := y
            change h.symm (φ (MulOpposite.op g.unop) (h (x' * y'))) =
              h.symm (φ (MulOpposite.op g.unop) (h x')) *
                h.symm (φ (MulOpposite.op g.unop) (h y'))
            simp }
      map_id := fun a ↦ by
        subst hb
        obtain rfl : a = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
        ext x
        let x' : PiTwo B (e (SingleObj.star G)) := x
        have h1 : φ (MulOpposite.op (𝟙 (SingleObj.star G))) = 1 := φ.map_one
        change (h.symm (φ (MulOpposite.op (𝟙 (SingleObj.star G))) (h x'))).val = x'.val
        rw [h1]
        simp
      map_comp := fun {a c d} g₁ g₂ ↦ by
        subst hb
        obtain rfl : a = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
        obtain rfl : c = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
        obtain rfl : d = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
        ext x
        let x' : PiTwo B (e (SingleObj.star G)) := x
        have hm : φ (MulOpposite.op (g₁ ≫ g₂).unop) =
            φ (MulOpposite.op g₂.unop) * φ (MulOpposite.op g₁.unop) := by
          change φ (MulOpposite.op (g₁.unop * g₂.unop)) = _
          rw [MulOpposite.op_mul, φ.map_mul]
        change (h.symm (φ (MulOpposite.op (g₁ ≫ g₂).unop) (h x'))).val =
          (h.symm (φ (MulOpposite.op g₂.unop) (h (h.symm (φ (MulOpposite.op g₁.unop)
            (h x')))))).val
        rw [hm]
        simp }
  left_inv Φ := by
    subst hb
    ext a c g x
    obtain rfl : a = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
    obtain rfl : c = Opposite.op (SingleObj.star G) := Subsingleton.elim _ _
    let x' : PiTwo B (e (SingleObj.star G)) := x
    change (h.symm (h (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop
        (h.symm (h x'))))).val =
      (Φ.map g x').val
    rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    have hg : g.unop.op = g := Quiver.Hom.op_unop g
    exact congrArg PiTwo.val (congrArg (fun k ↦ Φ.map k x') hg)
  right_inv φ := by
    subst hb
    ext g m
    change h (h.symm (φ g (h (h.symm m)))) = φ g m
    simp

@[simp, grind =]
lemma singleObjPiTwoOpindexingEquiv_apply
    (G : Type u₁) [Group G] {B : Type u₂} [Bicategory.{v, u} B]
    (e : SingleObj G ≃ B) {b : B} (hb : e (SingleObj.star G) = b)
    {M : Type*} [Monoid M] (h : PiTwo B b ≃* M) (Φ : PiTwoOpindexing (SingleObj G) B e)
    (g : Gᵐᵒᵖ) (m : M) :
    singleObjPiTwoOpindexingEquiv G e hb h Φ g m =
      h (hb ▸ Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop
        (hb.symm ▸ h.symm m)) :=
  rfl

/-- Pointwise evaluation of `((singleObjPiTwoOpindexingEquiv G e hb h).symm φ).map g`. -/
lemma singleObjPiTwoOpindexingEquiv_symm_apply_map
    (G : Type u₁) [Group G] {B : Type u₂} [Bicategory.{v, u} B]
    (e : SingleObj G ≃ B) {b : B} (hb : e (SingleObj.star G) = b)
    {M : Type*} [Monoid M] (h : PiTwo B b ≃* M) (φ : Gᵐᵒᵖ →* MulAut M)
    {a c : (SingleObj G)ᵒᵖ} (g : a ⟶ c) (x : PiTwo B (e a.unop)) :
    ((singleObjPiTwoOpindexingEquiv G e hb h).symm φ).map g x =
      hb.symm ▸ h.symm (φ (MulOpposite.op g.unop) (h (hb ▸ x))) :=
  rfl

@[simp, grind =]
lemma singleObjPiTwoOpindexingEquiv_symm_apply_mapOp
    (G : Type u₁) [Group G] {B : Type u₂} [Bicategory.{v, u} B]
    (e : SingleObj G ≃ B) {b : B} (hb : e (SingleObj.star G) = b)
    {M : Type*} [Monoid M] (h : PiTwo B b ≃* M) (φ : Gᵐᵒᵖ →* MulAut M)
    {a c : SingleObj G} (g : a ⟶ c) (x : PiTwo B (e c)) :
    ((singleObjPiTwoOpindexingEquiv G e hb h).symm φ).mapOp g x =
      hb.symm ▸ h.symm (φ (MulOpposite.op g) (h (hb ▸ x))) :=
  rfl

/-- Equivalence between `π₂`-indexings on `(SingleObj G, TwoSingleObj A)` and group actions
`G →* MulAut A` by automorphisms on `A`. -/
def abelianGroupPiTwoIndexingEquiv (G : Type u₁) [Group G] (A : Type u₂) [CommGroup A] :
    PiTwoIndexing (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit) ≃ (G →* MulAut A) :=
  singleObjPiTwoIndexingEquiv G (B := TwoSingleObj A) (Equiv.refl Unit) rfl
    (twoSingleObjPiTwoEquiv A)

@[simp, grind =]
lemma abelianGroupPiTwoIndexingEquiv_apply (G : Type u₁) [Group G] (A : Type u₂) [CommGroup A]
    (Φ : PiTwoIndexing (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)) (g : G) (a : A) :
    abelianGroupPiTwoIndexingEquiv G A Φ g a =
      twoSingleObjPiTwoEquiv A
        (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g
          ((twoSingleObjPiTwoEquiv A).symm a)) :=
  rfl

@[simp, grind =]
lemma abelianGroupPiTwoIndexingEquiv_symm_apply_map
    (G : Type u₁) [Group G] (A : Type u₂) [CommGroup A]
    (φ : G →* MulAut A) {a b : SingleObj G} (g : a ⟶ b) (x : PiTwo (TwoSingleObj A) ()) :
    ((abelianGroupPiTwoIndexingEquiv G A).symm φ).map g x =
      (twoSingleObjPiTwoEquiv A).symm (φ g (twoSingleObjPiTwoEquiv A x)) :=
  rfl

/-- Equivalence between `π₂`-opindexings on `(SingleObj G, TwoSingleObj A)` and contravariant
group actions `Gᵐᵒᵖ →* MulAut A` by automorphisms on `A`. -/
def abelianGroupPiTwoOpindexingEquiv (G : Type u₁) [Group G] (A : Type u₂) [CommGroup A] :
    PiTwoOpindexing (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit) ≃ (Gᵐᵒᵖ →* MulAut A) :=
  singleObjPiTwoOpindexingEquiv G (B := TwoSingleObj A) (Equiv.refl Unit) rfl
    (twoSingleObjPiTwoEquiv A)

@[simp, grind =]
lemma abelianGroupPiTwoOpindexingEquiv_apply
    (G : Type u₁) [Group G] (A : Type u₂) [CommGroup A]
    (Φ : PiTwoOpindexing (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit))
    (g : Gᵐᵒᵖ) (a : A) :
    abelianGroupPiTwoOpindexingEquiv G A Φ g a =
      twoSingleObjPiTwoEquiv A
        (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop
          ((twoSingleObjPiTwoEquiv A).symm a)) :=
  rfl

/-- Pointwise evaluation of `((abelianGroupPiTwoOpindexingEquiv G A).symm φ).map g`. -/
lemma abelianGroupPiTwoOpindexingEquiv_symm_apply_map
    (G : Type u₁) [Group G] (A : Type u₂) [CommGroup A]
    (φ : Gᵐᵒᵖ →* MulAut A) {a b : (SingleObj G)ᵒᵖ} (g : a ⟶ b)
    (x : PiTwo (TwoSingleObj A) ()) :
    ((abelianGroupPiTwoOpindexingEquiv G A).symm φ).map g x =
      (twoSingleObjPiTwoEquiv A).symm (φ (MulOpposite.op g.unop) (twoSingleObjPiTwoEquiv A x)) :=
  rfl

@[simp, grind =]
lemma abelianGroupPiTwoOpindexingEquiv_symm_apply_mapOp
    (G : Type u₁) [Group G] (A : Type u₂) [CommGroup A]
    (φ : Gᵐᵒᵖ →* MulAut A) {a b : SingleObj G} (g : a ⟶ b)
    (x : PiTwo (TwoSingleObj A) ()) :
    ((abelianGroupPiTwoOpindexingEquiv G A).symm φ).mapOp g x =
      (twoSingleObjPiTwoEquiv A).symm (φ (MulOpposite.op g) (twoSingleObjPiTwoEquiv A x)) :=
  rfl

end AbelianGroups

section TensorCategories

open scoped MonoidalCategory

/-! ### Example 3.3: Monoidal Categories, Sharp Repair, and Linear Counterexamples -/

/-- Canonical multiplicative isomorphism identifying `PiTwo (MonoidalSingleObj C)
(MonoidalSingleObj.star C)` with `End (𝟙_ C)` for any monoidal category `C`. -/
def monoidalSingleObjPiTwoEquiv (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    PiTwo (MonoidalSingleObj C) (MonoidalSingleObj.star C) ≃* End (𝟙_ C) where
  toFun x := End.of x.val
  invFun f := ⟨f.asHom⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply End.ext
    exact congrArg PiTwo.val (mul_comm x y)

@[simp, grind =]
lemma monoidalSingleObjPiTwoEquiv_apply (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (x : PiTwo (MonoidalSingleObj C) (MonoidalSingleObj.star C)) :
    monoidalSingleObjPiTwoEquiv C x = End.of x.val :=
  rfl

@[simp, grind =]
lemma monoidalSingleObjPiTwoEquiv_symm_apply (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (f : End (𝟙_ C)) :
    (monoidalSingleObjPiTwoEquiv C).symm f = ⟨f.asHom⟩ :=
  rfl

/-- Sharp classification of `π₂`-indexings on `(SingleObj G, MonoidalSingleObj C)`: they
correspond bijectively to group homomorphisms `G →* MulAut (End (𝟙_ C))` into multiplicative
monoid automorphisms of `End (𝟙_ C)`. -/
def tensorCatPiTwoIndexingEquiv (G : Type u₁) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    PiTwoIndexing (SingleObj G) (MonoidalSingleObj C) (Equiv.refl Unit) ≃
      (G →* MulAut (End (𝟙_ C))) :=
  singleObjPiTwoIndexingEquiv G (B := MonoidalSingleObj C) (Equiv.refl Unit)
    (b := MonoidalSingleObj.star C) rfl (monoidalSingleObjPiTwoEquiv C)

@[simp, grind =]
lemma tensorCatPiTwoIndexingEquiv_apply (G : Type u₁) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (Φ : PiTwoIndexing (SingleObj G) (MonoidalSingleObj C) (Equiv.refl Unit))
    (g : G) (f : End (𝟙_ C)) :
    tensorCatPiTwoIndexingEquiv G C Φ g f =
      monoidalSingleObjPiTwoEquiv C
        (Φ.map (a := SingleObj.star G) (b := SingleObj.star G) g
          ((monoidalSingleObjPiTwoEquiv C).symm f)) :=
  rfl

@[simp, grind =]
lemma tensorCatPiTwoIndexingEquiv_symm_apply_map (G : Type u₁) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (φ : G →* MulAut (End (𝟙_ C))) {a b : SingleObj G} (g : a ⟶ b)
    (x : PiTwo (MonoidalSingleObj C) (MonoidalSingleObj.star C)) :
    ((tensorCatPiTwoIndexingEquiv G C).symm φ).map g x =
      (monoidalSingleObjPiTwoEquiv C).symm (φ g (monoidalSingleObjPiTwoEquiv C x)) :=
  rfl

/-- Sharp classification of `π₂`-opindexings on `(SingleObj G, MonoidalSingleObj C)`: they
correspond bijectively to contravariant group homomorphisms `Gᵐᵒᵖ →* MulAut (End (𝟙_ C))` into
multiplicative monoid automorphisms of `End (𝟙_ C)`. -/
def tensorCatPiTwoOpindexingEquiv (G : Type u₁) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    PiTwoOpindexing (SingleObj G) (MonoidalSingleObj C) (Equiv.refl Unit) ≃
      (Gᵐᵒᵖ →* MulAut (End (𝟙_ C))) :=
  singleObjPiTwoOpindexingEquiv G (B := MonoidalSingleObj C) (Equiv.refl Unit)
    (b := MonoidalSingleObj.star C) rfl (monoidalSingleObjPiTwoEquiv C)

@[simp, grind =]
lemma tensorCatPiTwoOpindexingEquiv_apply (G : Type u₁) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (Φ : PiTwoOpindexing (SingleObj G) (MonoidalSingleObj C) (Equiv.refl Unit))
    (g : Gᵐᵒᵖ) (f : End (𝟙_ C)) :
    tensorCatPiTwoOpindexingEquiv G C Φ g f =
      monoidalSingleObjPiTwoEquiv C
        (Φ.mapOp (a := SingleObj.star G) (b := SingleObj.star G) g.unop
          ((monoidalSingleObjPiTwoEquiv C).symm f)) :=
  rfl

/-- Pointwise evaluation of `((tensorCatPiTwoOpindexingEquiv G C).symm φ).map g`. -/
lemma tensorCatPiTwoOpindexingEquiv_symm_apply_map (G : Type u₁) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (φ : Gᵐᵒᵖ →* MulAut (End (𝟙_ C))) {a b : (SingleObj G)ᵒᵖ} (g : a ⟶ b)
    (x : PiTwo (MonoidalSingleObj C) (MonoidalSingleObj.star C)) :
    ((tensorCatPiTwoOpindexingEquiv G C).symm φ).map g x =
      (monoidalSingleObjPiTwoEquiv C).symm
        (φ (MulOpposite.op g.unop) (monoidalSingleObjPiTwoEquiv C x)) :=
  rfl

@[simp, grind =]
lemma tensorCatPiTwoOpindexingEquiv_symm_apply_mapOp (G : Type u₁) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (φ : Gᵐᵒᵖ →* MulAut (End (𝟙_ C))) {a b : SingleObj G} (g : a ⟶ b)
    (x : PiTwo (MonoidalSingleObj C) (MonoidalSingleObj.star C)) :
    ((tensorCatPiTwoOpindexingEquiv G C).symm φ).mapOp g x =
      (monoidalSingleObjPiTwoEquiv C).symm
        (φ (MulOpposite.op g) (monoidalSingleObjPiTwoEquiv C x)) :=
  rfl

/-- Multiplicative equivalence identifying `End (𝟙_ (ModuleCat.{u} K))` with the ground
commutative ring `K`. -/
def moduleCatEndUnitEquiv (K : Type u) [CommRing K] :
    End (𝟙_ (ModuleCat.{u} K)) ≃* K where
  toFun f := f.asHom (1 : K)
  invFun k := End.of (k • 𝟙 (𝟙_ (ModuleCat.{u} K)))
  left_inv f := by
    refine End.ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    have hlin : f.asHom.hom (x • (1 : K)) = x • f.asHom.hom (1 : K) :=
      f.asHom.hom.map_smul x 1
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul] at hlin ⊢
    rw [mul_comm, ← hlin, mul_one]
  right_inv k := by
    simp [smul_eq_mul]
  map_mul' f g := by
    change f.asHom (g.asHom (1 : K)) = f.asHom (1 : K) * g.asHom (1 : K)
    have hg : f.asHom.hom (g.asHom.hom (1 : K) • (1 : K)) =
        g.asHom.hom (1 : K) • f.asHom.hom (1 : K) :=
      f.asHom.hom.map_smul (g.asHom.hom (1 : K)) 1
    simp only [smul_eq_mul, mul_one] at hg
    change f.asHom.hom (g.asHom.hom 1) = f.asHom.hom 1 * g.asHom.hom 1
    rw [hg, mul_comm]

@[simp, grind =]
lemma moduleCatEndUnitEquiv_apply (K : Type u) [CommRing K] (f : End (𝟙_ (ModuleCat.{u} K))) :
    moduleCatEndUnitEquiv K f = f.asHom (1 : K) :=
  rfl

@[simp, grind =]
lemma moduleCatEndUnitEquiv_symm_apply (K : Type u) [CommRing K] (k : K) :
    (moduleCatEndUnitEquiv K).symm k = End.of (k • 𝟙 (𝟙_ (ModuleCat.{u} K))) :=
  rfl

private lemma subsingleton_mulAut_zmod3 : Subsingleton (MulAut (ZMod 3)) := by
  have h0_cases : ∀ y : ZMod 3, y * y = y → y ≠ 1 → y = 0 := by decide
  have h2_cases : ∀ y : ZMod 3, y * y = 1 → y ≠ 1 → y = 2 := by decide
  refine ⟨fun φ ψ ↦ ?_⟩
  have hid : ∀ χ : MulAut (ZMod 3), ∀ x : ZMod 3, χ x = x := by
    intro χ x
    have h1 : χ 1 = 1 := map_one χ
    fin_cases x
    · have h0mul : χ 0 * χ 0 = χ 0 := by
        rw [← map_mul, zero_mul]
      have h0ne1 : χ 0 ≠ 1 := by
        intro h
        exact absurd (χ.injective (h.trans h1.symm)) (by decide)
      exact h0_cases (χ 0) h0mul h0ne1
    · exact h1
    · have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      have h2mul : χ 2 * χ 2 = 1 := by
        rw [← map_mul, h22, h1]
      have h2ne1 : χ 2 ≠ 1 := by
        intro h
        exact absurd (χ.injective (h.trans h1.symm)) (by decide)
      exact h2_cases (χ 2) h2mul h2ne1
  exact MulEquiv.ext fun x ↦ (hid φ x).trans (hid ψ x).symm

/-- There is at most one `π₂`-indexing on
`(SingleObj (Multiplicative (ZMod 2)), MonoidalSingleObj (ModuleCat.{0} (ZMod 3)))`, because
every monoid automorphism of `ZMod 3` is the identity. -/
theorem subsingleton_piTwoIndexing_zmod2_zmod3 :
    Subsingleton
      (PiTwoIndexing (SingleObj (Multiplicative (ZMod 2)))
        (MonoidalSingleObj (ModuleCat.{0} (ZMod 3))) (Equiv.refl Unit)) := by
  let eEnd := moduleCatEndUnitEquiv (ZMod 3)
  let emb : MulAut (End (𝟙_ (ModuleCat.{0} (ZMod 3)))) → MulAut (ZMod 3) :=
    fun φ ↦ eEnd.symm.trans (φ.trans eEnd)
  have hemb : Function.Injective emb := fun φ ψ h ↦ by
    apply MulEquiv.ext
    intro x
    apply eEnd.injective
    have hx := DFunLike.congr_fun h (eEnd x)
    simpa [emb] using hx
  have hAutSub : Subsingleton (MulAut (End (𝟙_ (ModuleCat.{0} (ZMod 3))))) := by
    have := subsingleton_mulAut_zmod3
    exact hemb.subsingleton
  have hHomSub :
      Subsingleton
        (Multiplicative (ZMod 2) →* MulAut (End (𝟙_ (ModuleCat.{0} (ZMod 3))))) :=
    ⟨fun f g ↦ MonoidHom.ext fun x ↦ hAutSub.elim (f x) (g x)⟩
  exact (tensorCatPiTwoIndexingEquiv (Multiplicative (ZMod 2))
    (ModuleCat.{0} (ZMod 3))).injective.subsingleton

/-- The nontrivial sign character `Multiplicative (ZMod 2) →* (ZMod 3)ˣ` sending the generator
`ofAdd 1` to `-1 : (ZMod 3)ˣ`. -/
def signChar : Multiplicative (ZMod 2) →* (ZMod 3)ˣ where
  toFun x := (-1 : (ZMod 3)ˣ) ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    have hmod : ∀ a b : ZMod 2,
        (-1 : (ZMod 3)ˣ) ^ (a + b).val =
          (-1 : (ZMod 3)ˣ) ^ a.val * (-1 : (ZMod 3)ˣ) ^ b.val := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    exact hmod x.toAdd y.toAdd

@[simp]
lemma signChar_apply (x : Multiplicative (ZMod 2)) :
    signChar x = (-1 : (ZMod 3)ˣ) ^ x.toAdd.val :=
  rfl

/-- The trivial character `1` and `signChar` are distinct elements of
`Multiplicative (ZMod 2) →* (ZMod 3)ˣ`. -/
theorem one_ne_signChar :
    (1 : Multiplicative (ZMod 2) →* (ZMod 3)ˣ) ≠ signChar := by
  intro h
  have hval := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 2))
  simp only [MonoidHom.one_apply, signChar_apply, toAdd_ofAdd] at hval
  exact absurd hval (by decide)

/-- Refutes the claim that `π₂`-indexings on `(SingleObj G, MonoidalSingleObj C)` correspond to
characters `G →* Kˣ`, witnessed on `G = Multiplicative (ZMod 2)` and `C = ModuleCat.{0} (ZMod 3)`.
-/
theorem not_equiv_char_zmod3 :
    IsEmpty
      (PiTwoIndexing (SingleObj (Multiplicative (ZMod 2)))
        (MonoidalSingleObj (ModuleCat.{0} (ZMod 3))) (Equiv.refl Unit) ≃
        (Multiplicative (ZMod 2) →* (ZMod 3)ˣ)) :=
  ⟨fun e ↦ one_ne_signChar
    (e.symm.injective (subsingleton_piTwoIndexing_zmod2_zmod3.elim _ _))⟩

/-- Scalar multiplication by `2` on `ℚ` is not a multiplicative monoid homomorphism `ℚ →* ℚ`. -/
theorem rat_mul_two_not_monoidHom :
    ¬ ∃ f : ℚ →* ℚ, ∀ x : ℚ, f x = 2 * x := by
  rintro ⟨f, hf⟩
  have h1 := hf 1
  rw [map_one, mul_one] at h1
  norm_num at h1

end TensorCategories

section RingsAndBimodules

/-! ### Example 3.4: Bimodules `RingBimod`, Center-Preserving Morphisms, and Surjective Morphisms -/

/-- Canonical multiplicative isomorphism identifying `PiTwo RingBimod R` with the multiplicative
center `Submonoid.center R.ring`. -/
def ringBimodPiTwoEquivCenter (R : RingBimod.{u}) :
    PiTwo RingBimod R ≃* Submonoid.center R.ring where
  toFun x := bimodEndIdEquivCenter R x.val
  invFun z := ⟨(bimodEndIdEquivCenter R).symm z⟩
  left_inv x := PiTwo.ext ((bimodEndIdEquivCenter R).left_inv x.val)
  right_inv z := (bimodEndIdEquivCenter R).right_inv z
  map_mul' x y := bimodEndIdEquivCenter_comp R x.val y.val

@[simp, grind =]
lemma ringBimodPiTwoEquivCenter_apply (R : RingBimod.{u}) (x : PiTwo RingBimod R) :
    ringBimodPiTwoEquivCenter R x = bimodEndIdEquivCenter R x.val :=
  rfl

@[simp, grind =]
lemma ringBimodPiTwoEquivCenter_symm_apply (R : RingBimod.{u})
    (z : Submonoid.center R.ring) :
    (ringBimodPiTwoEquivCenter R).symm z = ⟨(bimodEndIdEquivCenter R).symm z⟩ :=
  rfl

/-- Objects of the category `RingCenter` (`Ring^Z`) of unital rings and center-preserving ring
morphisms, sharing the underlying objects `RingBimod.{u}`. -/
@[implicit_reducible]
def RingCenter : Type (u + 1) :=
  RingBimod.{u}

namespace RingCenter

/-- Default object of `RingCenter`, inherited from `RingBimod`. -/
instance instInhabited : Inhabited RingCenter.{u} :=
  inferInstanceAs (Inhabited RingBimod.{u})

/-- Category structure on `RingCenter` with center-preserving ring homomorphisms
`R.ring ⟶ S.ring` as morphisms. -/
instance instCategory : Category.{u} RingCenter.{u} where
  Hom R S :=
    { hom : RingBimod.ring R ⟶ RingBimod.ring S //
      ∀ z ∈ Submonoid.center (RingBimod.ring R), hom z ∈ Submonoid.center (RingBimod.ring S) }
  id R := ⟨𝟙 (RingBimod.ring R), fun _ hz ↦ hz⟩
  comp f g := ⟨f.1 ≫ g.1, fun z hz ↦ g.2 (f.1 z) (f.2 z hz)⟩

/-- Extensionality for morphisms in `RingCenter`. -/
@[ext]
theorem hom_ext {R S : RingCenter.{u}} {f g : R ⟶ S} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

@[simp, grind =]
lemma id_val (R : RingCenter.{u}) : (𝟙 R : R ⟶ R).1 = 𝟙 (RingBimod.ring R) :=
  rfl

@[simp, grind =]
lemma comp_val {R S T : RingCenter.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

end RingCenter

/-- Objects of the category `RingSurj` (`Ring^surj`) of unital rings and surjective ring
morphisms, sharing the underlying objects `RingBimod.{u}`. -/
@[implicit_reducible]
def RingSurj : Type (u + 1) :=
  RingBimod.{u}

namespace RingSurj

/-- Default object of `RingSurj`, inherited from `RingBimod`. -/
instance instInhabited : Inhabited RingSurj.{u} :=
  inferInstanceAs (Inhabited RingBimod.{u})

/-- Category structure on `RingSurj` with surjective ring homomorphisms `R.ring ⟶ S.ring` as
morphisms. -/
instance instCategory : Category.{u} RingSurj.{u} where
  Hom R S := { hom : RingBimod.ring R ⟶ RingBimod.ring S // Function.Surjective hom }
  id R := ⟨𝟙 (RingBimod.ring R), fun x ↦ ⟨x, rfl⟩⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.comp f.2⟩

/-- Extensionality for morphisms in `RingSurj`. -/
@[ext]
theorem hom_ext {R S : RingSurj.{u}} {f g : R ⟶ S} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

@[simp, grind =]
lemma id_val (R : RingSurj.{u}) : (𝟙 R : R ⟶ R).1 = 𝟙 (RingBimod.ring R) :=
  rfl

@[simp, grind =]
lemma comp_val {R S T : RingSurj.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).1 = f.1 ≫ g.1 :=
  rfl

end RingSurj

/-- Every surjective ring homomorphism preserves centers, giving a faithful inclusion functor
`RingSurj.{u} ⥤ RingCenter.{u}`. -/
def ringSurjToRingCenter : RingSurj.{u} ⥤ RingCenter.{u} where
  obj R := R
  map f :=
    ⟨f.1, fun z hz ↦ (Submonoid.mem_center_iff (M := RingBimod.ring _)).mpr fun y ↦ by
      obtain ⟨x, rfl⟩ := f.2 y
      change f.1.hom x * f.1.hom z = f.1.hom z * f.1.hom x
      rw [← map_mul, ← map_mul, hz.comm x]⟩

@[simp, grind =]
lemma ringSurjToRingCenter_obj (R : RingSurj.{u}) :
    ringSurjToRingCenter.obj R = R :=
  rfl

@[simp, grind =]
lemma ringSurjToRingCenter_map_val {R S : RingSurj.{u}} (f : R ⟶ S) :
    (ringSurjToRingCenter.map f).1 = f.1 :=
  rfl

/-- Functor `RingCenter.{u} ⥤ CommMonCat.{u}` assigning to each ring its multiplicative center
and restricting center-preserving ring morphisms. -/
def ringCenterToCommMon : RingCenter.{u} ⥤ CommMonCat.{u} where
  obj R := CommMonCat.of (Submonoid.center (RingBimod.ring R))
  map f := CommMonCat.ofHom
    { toFun := fun z ↦ ⟨f.1 z.1, f.2 z.1 z.2⟩
      map_one' := Subtype.ext (map_one f.1.hom)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f.1.hom x.1 y.1) }
  map_id R := by
    apply CommMonCat.hom_ext
    ext x
    rfl
  map_comp f g := by
    apply CommMonCat.hom_ext
    ext x
    rfl

/-- Canonical `π₂`-indexing on `(RingCenter.{u}, RingBimod.{u})` given by restricting
center-preserving ring morphisms to centers and transporting along `ringBimodPiTwoEquivCenter`. -/
noncomputable def ringCenterPiTwoIndexing :
    PiTwoIndexing RingCenter.{u} RingBimod.{u} (Equiv.refl _) :=
  PiTwoIndexing.ofIsoFunctor ringCenterToCommMon fun R ↦ by
    let R' : RingBimod.{u} := R
    exact (ringBimodPiTwoEquivCenter R').symm

/-- Evaluating `ringCenterPiTwoIndexing.map f` under `ringBimodPiTwoEquivCenter`. -/
lemma ringCenterPiTwoIndexing_map_apply {R S : RingCenter.{u}} (f : R ⟶ S)
    (x : PiTwo RingBimod.{u} R) :
    ringBimodPiTwoEquivCenter S (ringCenterPiTwoIndexing.map f x) =
      ⟨f.1 (ringBimodPiTwoEquivCenter R x).1, f.2 _ (ringBimodPiTwoEquivCenter R x).2⟩ := by
  let R' : RingBimod.{u} := R
  let S' : RingBimod.{u} := S
  have h1 : (ringCenterPiTwoIndexing.map f x : PiTwo RingBimod.{u} S') =
      (ringBimodPiTwoEquivCenter S').symm
        ⟨f.1 (ringBimodPiTwoEquivCenter R' x).1, f.2 _ (ringBimodPiTwoEquivCenter R' x).2⟩ :=
    rfl
  rw [h1, MulEquiv.apply_symm_apply]

/-- Canonical `π₂`-indexing on `(RingSurj.{u}, RingBimod.{u})` obtained by pulling back
`ringCenterToCommMon` along `ringSurjToRingCenter`. -/
noncomputable def ringSurjPiTwoIndexing :
    PiTwoIndexing RingSurj.{u} RingBimod.{u} (Equiv.refl _) :=
  PiTwoIndexing.ofIsoFunctor (ringSurjToRingCenter ⋙ ringCenterToCommMon) fun R ↦ by
    let R' : RingBimod.{u} := R
    exact (ringBimodPiTwoEquivCenter R').symm

/-- Evaluating `ringSurjPiTwoIndexing.map f` under `ringBimodPiTwoEquivCenter`. -/
lemma ringSurjPiTwoIndexing_map_apply {R S : RingSurj.{u}} (f : R ⟶ S)
    (x : PiTwo RingBimod.{u} R) :
    ringBimodPiTwoEquivCenter S (ringSurjPiTwoIndexing.map f x) =
      ⟨f.1 (ringBimodPiTwoEquivCenter R x).1,
        (ringSurjToRingCenter.map f).2 _ (ringBimodPiTwoEquivCenter R x).2⟩ := by
  let R' : RingBimod.{u} := R
  let S' : RingBimod.{u} := S
  have h1 : (ringSurjPiTwoIndexing.map f x : PiTwo RingBimod.{u} S') =
      (ringBimodPiTwoEquivCenter S').symm
        ⟨f.1 (ringBimodPiTwoEquivCenter R' x).1,
          (ringSurjToRingCenter.map f).2 _ (ringBimodPiTwoEquivCenter R' x).2⟩ :=
    rfl
  rw [h1, MulEquiv.apply_symm_apply]

end RingsAndBimodules

section SpansAndCospans

/-! ### Example 3.5: Spans and Cospans -/

private theorem unique_piTwoIndexing_of_forall_subsingleton
    {V : Type u₁} [Category.{v} V] {B : Type u₂} [Bicategory.{v₁, v₂} B]
    (e : V ≃ B) (h : ∀ b : B, Subsingleton (PiTwo B b)) :
    Nonempty (Unique (PiTwoIndexing V B e)) := by
  refine ⟨⟨⟨fun _ ↦ 1, fun _ ↦ MonoidHom.ext fun _ ↦ (h _).elim _ _,
    fun _ _ ↦ MonoidHom.ext fun _ ↦ (h _).elim _ _⟩, fun Φ ↦ ?_⟩⟩
  refine PiTwoIndexing.ext (funext fun a ↦ funext fun b ↦ funext fun f ↦ MonoidHom.ext fun x ↦ ?_)
  exact (h (e b)).elim _ _

private theorem unique_piTwoOpindexing_of_forall_subsingleton
    {V : Type u₁} [Category.{v} V] {B : Type u₂} [Bicategory.{v₁, v₂} B]
    (e : V ≃ B) (h : ∀ b : B, Subsingleton (PiTwo B b)) :
    Nonempty (Unique (PiTwoOpindexing V B e)) :=
  unique_piTwoIndexing_of_forall_subsingleton (V := Vᵒᵖ)
    (Opposite.equivToOpposite.symm.trans e) h

/-- Canonical object bijection between `C` and `Span.SpanBicat C ⊤ ⊤`. -/
def spanBicatObjEquiv (C : Type u) [Category.{v} C] : C ≃ Span.SpanBicat C ⊤ ⊤ where
  toFun c := ⟨c⟩
  invFun X := X.of
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma spanBicatObjEquiv_apply {C : Type u} [Category.{v} C] (c : C) :
    spanBicatObjEquiv C c = ⟨c⟩ :=
  rfl

@[simp, grind =]
lemma spanBicatObjEquiv_symm_apply {C : Type u} [Category.{v} C] (X : Span.SpanBicat C ⊤ ⊤) :
    (spanBicatObjEquiv C).symm X = X.of :=
  rfl

/-- For any category `C` with pullbacks, `PiTwo (Span.SpanBicat C ⊤ ⊤) X` is subsingleton at
every object `X`. -/
theorem subsingleton_piTwo_spanBicat {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    (X : Span.SpanBicat C ⊤ ⊤) :
    Subsingleton (PiTwo (Span.SpanBicat C ⊤ ⊤) X) := by
  refine ⟨fun x y ↦ PiTwo.ext (Span.SpanBicat.hom₂_ext ?_)⟩
  have hx : x.val.hom = 𝟙 X.of := by
    have hl := x.val.hom_l
    rw [Span.SpanBicat.id_l] at hl
    simpa [Span.SpanBicat.id_apex] using hl
  have hy : y.val.hom = 𝟙 X.of := by
    have hl := y.val.hom_l
    rw [Span.SpanBicat.id_l] at hl
    simpa [Span.SpanBicat.id_apex] using hl
  exact hx.trans hy.symm

/-- There is a unique `π₂`-indexing on `(C, Span.SpanBicat C ⊤ ⊤)` for any category `C` with
pullbacks. -/
theorem unique_piTwoIndexing_spanBicat (C : Type u) [Category.{v} C] [Limits.HasPullbacks C] :
    Nonempty (Unique (PiTwoIndexing C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C))) :=
  unique_piTwoIndexing_of_forall_subsingleton (spanBicatObjEquiv C) subsingleton_piTwo_spanBicat

/-- There is a unique `π₂`-opindexing on `(C, Span.SpanBicat C ⊤ ⊤)` for any category `C` with
pullbacks. -/
theorem unique_piTwoOpindexing_spanBicat (C : Type u) [Category.{v} C] [Limits.HasPullbacks C] :
    Nonempty (Unique (PiTwoOpindexing C (Span.SpanBicat C ⊤ ⊤) (spanBicatObjEquiv C))) :=
  unique_piTwoOpindexing_of_forall_subsingleton (spanBicatObjEquiv C) subsingleton_piTwo_spanBicat

/-- Canonical object bijection between `D` and the cospan bicategory `Span.SpanBicat Dᵒᵖ ⊤ ⊤`. -/
def cospanBicatObjEquiv (D : Type u) [Category.{v} D] : D ≃ Span.SpanBicat Dᵒᵖ ⊤ ⊤ where
  toFun d := ⟨Opposite.op d⟩
  invFun X := X.of.unop
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma cospanBicatObjEquiv_apply {D : Type u} [Category.{v} D] (d : D) :
    cospanBicatObjEquiv D d = ⟨Opposite.op d⟩ :=
  rfl

@[simp, grind =]
lemma cospanBicatObjEquiv_symm_apply {D : Type u} [Category.{v} D]
    (X : Span.SpanBicat Dᵒᵖ ⊤ ⊤) :
    (cospanBicatObjEquiv D).symm X = X.of.unop :=
  rfl

/-- For any category `D` with pushouts, `PiTwo (Span.SpanBicat Dᵒᵖ ⊤ ⊤) X` is subsingleton at
every object `X`. -/
theorem subsingleton_piTwo_cospanBicat {D : Type u} [Category.{v} D] [Limits.HasPushouts D]
    (X : Span.SpanBicat Dᵒᵖ ⊤ ⊤) :
    Subsingleton (PiTwo (Span.SpanBicat Dᵒᵖ ⊤ ⊤) X) :=
  subsingleton_piTwo_spanBicat X

/-- There is a unique `π₂`-indexing on `(D, Span.SpanBicat Dᵒᵖ ⊤ ⊤)` for any category `D` with
pushouts. -/
theorem unique_piTwoIndexing_cospanBicat (D : Type u) [Category.{v} D] [Limits.HasPushouts D] :
    Nonempty (Unique (PiTwoIndexing D (Span.SpanBicat Dᵒᵖ ⊤ ⊤) (cospanBicatObjEquiv D))) :=
  unique_piTwoIndexing_of_forall_subsingleton (cospanBicatObjEquiv D)
    subsingleton_piTwo_cospanBicat

/-- There is a unique `π₂`-opindexing on `(D, Span.SpanBicat Dᵒᵖ ⊤ ⊤)` for any category `D` with
pushouts. -/
theorem unique_piTwoOpindexing_cospanBicat (D : Type u) [Category.{v} D] [Limits.HasPushouts D] :
    Nonempty (Unique (PiTwoOpindexing D (Span.SpanBicat Dᵒᵖ ⊤ ⊤) (cospanBicatObjEquiv D))) :=
  unique_piTwoOpindexing_of_forall_subsingleton (cospanBicatObjEquiv D)
    subsingleton_piTwo_cospanBicat

end SpansAndCospans

section Bordisms

/-! ### Example 3.6: Bordisms, Cylinder Dehn Twist, and 0-Dimensional Interval Homotopy -/

open scoped _root_.Manifold ContDiff

/-- Summary refutation of the bordisms claim at `n = 1`, `X = Circle`: `Manifold.cylinderDehnTwist`
is a smooth diffeomorphism of `Circle × Set.Icc (0 : ℝ) 1` fixing collar neighborhoods of both
boundary components, yet is neither the identity diffeomorphism nor continuously homotopic to the
identity relative to `Circle × {0, 1}`. -/
theorem cylinderDehnTwist_refutation :
    ∃ φ : (Circle × Set.Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
      (Circle × Set.Icc (0 : ℝ) 1),
      (∀ (z : Circle) (t : Set.Icc (0 : ℝ) 1), (t : ℝ) ≤ 1 / 4 → φ (z, t) = (z, t)) ∧
      (∀ (z : Circle) (t : Set.Icc (0 : ℝ) 1), 3 / 4 ≤ (t : ℝ) → φ (z, t) = (z, t)) ∧
      φ ≠ Diffeomorph.refl ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) ∞ ∧
      ¬ ContinuousMap.HomotopicRel
        (φ : C(Circle × Set.Icc (0 : ℝ) 1, Circle × Set.Icc (0 : ℝ) 1))
        (ContinuousMap.id _)
        ((Set.univ : Set Circle) ×ˢ {(0 : Set.Icc (0 : ℝ) 1), 1}) :=
  ⟨Manifold.cylinderDehnTwist,
    Manifold.cylinderDehnTwist_eq_left,
    Manifold.cylinderDehnTwist_eq_right,
    Manifold.cylinderDehnTwist_ne_id,
    Manifold.not_homotopicRelBoundary_cylinderDehnTwist⟩

/-- Sharp 0-dimensional positive result: any continuous self-map of `[0, 1]` fixing the endpoints
`0` and `1` is continuously homotopic to the identity relative to `{0, 1}` via straight-line
convex interpolation. -/
theorem interval_homotopicRel_id_of_eq_boundary
    (f : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    ContinuousMap.HomotopicRel f (ContinuousMap.id _) {0, 1} := by
  refine ⟨{
    toFun := fun p ↦ Set.Icc.convexComb (f p.2) p.2 p.1
    continuous_toFun := Set.Icc.continuous_convexComb_prod.comp
      ((f.continuous.comp continuous_snd).prodMk (continuous_snd.prodMk continuous_fst))
    map_zero_left := fun x ↦ Set.Icc.convexComb_zero (f x) x
    map_one_left := fun x ↦ Set.Icc.convexComb_one (f x) x
    prop' := fun s x hx ↦ by
      rcases hx with rfl | rfl
      · simp [hf0]
      · simp [hf1]
  }⟩

end Bordisms

section NoIndexing

/-! ### Example 3.7: Nonexistence of `π₂`-Indexings and `π₂`-Opindexings -/

/-- Free-living isomorphism category on `Bool`, with a unique morphism between any two objects. -/
@[implicit_reducible]
def WalkingIso : Type :=
  Bool
deriving DecidableEq, Inhabited

namespace WalkingIso

/-- Groupoid (and category) structure on `WalkingIso` with unique morphisms between any two
objects. -/
instance instGroupoid : Groupoid.{0} WalkingIso where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  inv _ := ()

/-- The unique morphism from `a` to `b` in `WalkingIso`. -/
def hom (a b : WalkingIso) : a ⟶ b :=
  ()

end WalkingIso

/-- Strict 2-category on `Bool` with only identity `1`-cells (`PLift (a = b)`), and `2`-cells on
`𝟙 b` given by `Multiplicative ℤ` at `true` and `PUnit` at `false`. -/
@[implicit_reducible]
def TwoObjDistinctPiTwo : Type :=
  Bool
deriving DecidableEq, Inhabited

namespace TwoObjDistinctPiTwo

/-- `CategoryStruct` on `TwoObjDistinctPiTwo` with only identity `1`-morphisms `PLift (a = b)`. -/
instance instCategoryStruct : CategoryStruct.{0} TwoObjDistinctPiTwo where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

/-- Vertical category structure on `1`-morphisms of `TwoObjDistinctPiTwo`: `Multiplicative ℤ`
over `true` and `PUnit` over `false`. -/
instance instCategoryHom (a b : TwoObjDistinctPiTwo) : Category.{0} (a ⟶ b) :=
  match a with
  | true =>
    { Hom := fun _ _ ↦ Multiplicative ℤ
      id := fun _ ↦ 1
      comp := fun x y ↦ x * y
      id_comp := fun x ↦ one_mul x
      comp_id := fun x ↦ mul_one x
      assoc := fun x y z ↦ mul_assoc x y z }
  | false =>
    { Hom := fun _ _ ↦ PUnit
      id := fun _ ↦ PUnit.unit
      comp := fun _ _ ↦ PUnit.unit }

/-- Bicategory structure on `TwoObjDistinctPiTwo`. -/
instance instBicategory : Bicategory.{0, 0} TwoObjDistinctPiTwo where
  toCategoryStruct := instCategoryStruct
  homCategory _ _ := inferInstance
  whiskerLeft {a b _} f _ _ η :=
    match a, b, f with
    | true, true, _ => η
    | false, false, _ => η
    | true, false, ⟨h⟩ => Bool.noConfusion h
    | false, true, ⟨h⟩ => Bool.noConfusion h
  whiskerRight {_ b c} _ _ η h :=
    match b, c, h with
    | true, true, _ => η
    | false, false, _ => η
    | true, false, ⟨h'⟩ => Bool.noConfusion h'
    | false, true, ⟨h'⟩ => Bool.noConfusion h'
  associator f g h := Iso.refl (f ≫ g ≫ h)
  leftUnitor f := Iso.refl f
  rightUnitor f := Iso.refl f
  whiskerLeft_id {a b c} f g := by
    rcases f with ⟨hf⟩
    subst hf
    cases a <;> rfl
  whiskerLeft_comp {a b c} f g h i η θ := by
    rcases f with ⟨hf⟩
    subst hf
    cases a <;> rfl
  id_whiskerLeft {a b} f g η := by
    rcases f with ⟨hf⟩
    subst hf
    cases a
    · rfl
    · let η' : Multiplicative ℤ := η
      change η' = 1 * (η' * 1)
      simp
  comp_whiskerLeft {a b c d} f g h h' η := by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    rcases h with ⟨hh⟩
    subst hf hg hh
    cases a
    · rfl
    · let η' : Multiplicative ℤ := η
      change η' = 1 * (η' * 1)
      simp
  id_whiskerRight {a b c} f g := by
    rcases g with ⟨hg⟩
    subst hg
    cases b <;> rfl
  comp_whiskerRight {a b c} f g h η θ i := by
    rcases i with ⟨hi⟩
    subst hi
    cases b <;> rfl
  whiskerRight_id {a b} f g η := by
    rcases f with ⟨hf⟩
    subst hf
    cases a
    · rfl
    · let η' : Multiplicative ℤ := η
      change η' = 1 * (η' * 1)
      simp
  whiskerRight_comp {a b c d} f f' η g h := by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    rcases h with ⟨hh⟩
    subst hf hg hh
    cases a
    · rfl
    · let η' : Multiplicative ℤ := η
      change η' = 1 * (η' * 1)
      simp
  whisker_assoc {a b c d} f g g' η h := by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    rcases h with ⟨hh⟩
    subst hf hg hh
    cases a
    · rfl
    · let η' : Multiplicative ℤ := η
      change η' = 1 * (η' * 1)
      simp
  whisker_exchange {a b c} f g h i η θ := by
    rcases f with ⟨hf⟩
    rcases h with ⟨hh⟩
    subst hf hh
    cases a
    · rfl
    · let η' : Multiplicative ℤ := η
      let θ' : Multiplicative ℤ := θ
      exact mul_comm θ' η'
  pentagon {a b c d e} f g h i := by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    rcases h with ⟨hh⟩
    rcases i with ⟨hi⟩
    subst hf hg hh hi
    cases a <;> rfl
  triangle {a b c} f g := by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    subst hf hg
    cases a <;> rfl

/-- `TwoObjDistinctPiTwo` is a strict bicategory. -/
instance instStrict : Bicategory.Strict TwoObjDistinctPiTwo where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end TwoObjDistinctPiTwo

/-- At `false`, `PiTwo TwoObjDistinctPiTwo false` is subsingleton (`PUnit`). -/
theorem piTwo_twoObjDistinct_false_subsingleton :
    Subsingleton (PiTwo TwoObjDistinctPiTwo false) := by
  refine ⟨fun x y ↦ PiTwo.ext ?_⟩
  cases x.val
  cases y.val
  rfl

/-- At `true`, `PiTwo TwoObjDistinctPiTwo true` is nontrivial (`Multiplicative ℤ`). -/
theorem piTwo_twoObjDistinct_true_nontrivial :
    Nontrivial (PiTwo TwoObjDistinctPiTwo true) := by
  refine ⟨⟨1, ⟨Multiplicative.ofAdd (1 : ℤ)⟩, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun x : PiTwo TwoObjDistinctPiTwo true ↦ Multiplicative.toAdd x.val) h
  have h01 : (0 : ℤ) = 1 := hval
  exact zero_ne_one h01

/-- The decorated 2-category `(WalkingIso, TwoObjDistinctPiTwo)` admits no `π₂`-indexing. -/
theorem isEmpty_piTwoIndexing_walkingIso :
    IsEmpty (PiTwoIndexing WalkingIso TwoObjDistinctPiTwo (Equiv.refl Bool)) := by
  refine ⟨fun Φ ↦ ?_⟩
  let wf : WalkingIso := false
  let wt : WalkingIso := true
  let α : wf ⟶ wt := WalkingIso.hom wf wt
  let β : wt ⟶ wf := WalkingIso.hom wt wf
  have hcomp : Φ.map (β ≫ α) = Φ.map (𝟙 wt) := rfl
  rw [Φ.map_comp, Φ.map_id] at hcomp
  have hinj : ∀ x y : PiTwo TwoObjDistinctPiTwo ((Equiv.refl Bool) wt), x = y := fun x y ↦ by
    have hx := DFunLike.congr_fun hcomp x
    have hy := DFunLike.congr_fun hcomp y
    rw [MonoidHom.comp_apply, MonoidHom.id_apply] at hx hy
    have hsub : (Φ.map β x : PiTwo TwoObjDistinctPiTwo false) = Φ.map β y :=
      piTwo_twoObjDistinct_false_subsingleton.elim _ _
    rw [hsub] at hx
    exact hx.symm.trans hy
  obtain ⟨a, b, hab⟩ := piTwo_twoObjDistinct_true_nontrivial
  exact hab (hinj a b)

/-- The decorated 2-category `(WalkingIso, TwoObjDistinctPiTwo)` admits no `π₂`-opindexing. -/
theorem isEmpty_piTwoOpindexing_walkingIso :
    IsEmpty (PiTwoOpindexing WalkingIso TwoObjDistinctPiTwo (Equiv.refl Bool)) := by
  refine ⟨fun Φ ↦ ?_⟩
  let wf : WalkingIso := false
  let wt : WalkingIso := true
  let α : wf ⟶ wt := WalkingIso.hom wf wt
  let β : wt ⟶ wf := WalkingIso.hom wt wf
  have hcomp : Φ.mapOp (β ≫ α) = Φ.mapOp (𝟙 wt) := rfl
  rw [Φ.mapOp_comp, Φ.mapOp_id] at hcomp
  have hinj : ∀ x y : PiTwo TwoObjDistinctPiTwo ((Equiv.refl Bool) wt), x = y := fun x y ↦ by
    have hx := DFunLike.congr_fun hcomp x
    have hy := DFunLike.congr_fun hcomp y
    rw [MonoidHom.comp_apply, MonoidHom.id_apply] at hx hy
    have hsub : (Φ.mapOp α x : PiTwo TwoObjDistinctPiTwo false) = Φ.mapOp α y :=
      piTwo_twoObjDistinct_false_subsingleton.elim _ _
    rw [hsub] at hx
    exact hx.symm.trans hy
  obtain ⟨a, b, hab⟩ := piTwo_twoObjDistinct_true_nontrivial
  exact hab (hinj a b)

end NoIndexing

end Papers.arxiv_2310_18673
