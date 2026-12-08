module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11303.Prerequisites.RingTheory.ReesAlgebra.Dilatation.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2305_11303.Codilatations
public import Papers.arxiv_2305_11303.UniversalProperty

import Mathlib.GroupTheory.MonoidLocalization.Basic

/-!
# Examples and Remarks on Categorical Dilatations

Formalizes Sections 5.0.1–5.0.3 (`Dil_Cat_12112024arxiv.tex:914-936`) of Arnaud Mayeux's
"Dilatations of categories" (`arXiv:2305.11303v2`), working under standard Lean axioms:

* **Localizations (§5.0.1, `L915-917`)**: `localizationCatOverReg`,
  `dilatationExcProp_topOf_of_isInvertedBy`, `localization_universal_via_uni`.
* **Monoids (§5.0.3, `L933-936`)**: `MonoidDilatation`, `monoidDilatationHom`,
  `dilatationEquivSingleObj`, `MonoidCodilatation`, `monoidCodilatationHom`,
  `codilatationEquivSingleObj`.
* **Commutative rings and semirings (§5.0.2, `L919-930`)**: `idealSieve`, `ringCenter`,
  `ringCenter_sieve_eq_of_mem`, `isRegular_algebraMap_elem`, `isRegOver_ringAlgebraMap`,
  `dilatationExcProp_ringAlgebraMap`, `ringToDilatationFunctor`,
  `theta_comp_ringToDilatationFunctor`, `ringToDilatationFunctor_map_ofHom`,
  `ringToDilatationFunctor_map_frac`, `instFaithfulRingToDilatationFunctor` (Proposition 5.1).

## Formalization notes

None for §§5.0.1, 5.0.3, or the faithful functor part of §5.0.2; see
`Papers.arxiv_2305_11303.SemiringDilatationErrata` for the counterexample refuting fullness in
Proposition 5.1 (§5.0.2).
-/

public section

universe w v' u' v u

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category CategoryTheory.Localization
open CategoryTheory.Localization.Construction
open PaperLib

section LocalizationExample

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

/-- The localization `W.Localization` equipped with `W.Q` belongs to
`CatOverReg.{max u v, u, v, u} C W`. -/
@[expose] noncomputable def localizationCatOverReg (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) : CatOverReg.{max u v, u, v, u} C W where
  obj := W.Localization
  functor := W.Q
  reg := isRegOver_of_isInvertedBy W.Q W.Q_inverts

@[simp] theorem localizationCatOverReg_obj (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) : (localizationCatOverReg C W).obj = W.Localization := rfl
@[simp] theorem localizationCatOverReg_functor (C : Type u) [Category.{v} C]
    (W : MorphismProperty C) : (localizationCatOverReg C W).functor = W.Q := rfl

/-- Any functor `F : C ⥤ D'` inverting `W` satisfies `DilatationExcProp` with respect to the
maximal center `Center.topOf W`. -/
theorem dilatationExcProp_topOf_of_isInvertedBy {D' : Type u'} [Category.{v'} D']
    (F : C ⥤ D') (hF : W.IsInvertedBy F) : DilatationExcProp (Center.topOf W) F := by
  rw [dilatationExcProp_iff_exists_lift]
  intro p X n _
  have : IsIso (F.map ((Center.topOf W).denom p)) := hF p.2.2.1 p.2.2.2
  refine ⟨F.map n ≫ inv (F.map ((Center.topOf W).denom p)), ?_⟩
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Universal property of localization deduced from Theorem 3.10 applied to
`Center.topOf W`: any functor `F : C ⥤ D'` inverting `W` factors uniquely through
`Dilatation.theta (Center.topOf W)`. -/
theorem localization_universal_via_uni {D' : Type u'} [Category.{v'} D']
    (F : C ⥤ D') (hF : W.IsInvertedBy F) :
    ∃! F' : Dilatation (Center.topOf W) ⥤ D',
      Dilatation.theta (Center.topOf W) ⋙ F' = F := by
  let D : CatOverReg.{v', u', v, u} C (Center.topOf W).denoms :=
    { obj := D', functor := F
      reg := by rw [Center.topOf_denoms]; exact isRegOver_of_isInvertedBy F hF }
  exact prop_uni_existsUnique (Center.topOf W) D
    (dilatationExcProp_topOf_of_isInvertedBy F hF)

end LocalizationExample

section MonoidExample

variable {G : Type u} [Monoid G]

/-- The dilatation monoid associated to a monoid `G` (viewed as `SingleObj G`) and a center `M`,
defined as the endomorphism monoid of the unique object of `Dilatation M`. -/
abbrev MonoidDilatation (M : Center.{w} (SingleObj G)) : Type u :=
  End (Dilatation.mkObj M (SingleObj.star G))

/-- Canonical monoid homomorphism `G →* MonoidDilatation M` induced by `Dilatation.theta M`. -/
@[expose] noncomputable def monoidDilatationHom (M : Center.{w} (SingleObj G)) :
    G →* MonoidDilatation M :=
  ((Dilatation.theta M).mapEnd (SingleObj.star G)).comp (SingleObj.toEnd G).toMonoidHom

@[simp] theorem monoidDilatationHom_apply (M : Center.{w} (SingleObj G)) (g : G) :
    monoidDilatationHom M g = End.of ((Dilatation.theta M).map g) := rfl

/-- Every object of `Dilatation M` equals `Dilatation.mkObj M (SingleObj.star G)`. -/
theorem dilatation_singleObj_eq (M : Center.{w} (SingleObj G)) (X : Dilatation M) :
    X = Dilatation.mkObj M (SingleObj.star G) := by
  rcases X with ⟨⟨⟨X₀⟩⟩⟩; cases X₀; rfl

/-- Canonical equivalence `Dilatation M ≌ SingleObj (MonoidDilatation M)`. -/
@[expose] noncomputable def dilatationEquivSingleObj (M : Center.{w} (SingleObj G)) :
    Dilatation M ≌ SingleObj (MonoidDilatation M) where
  functor :=
    { obj := fun _ ↦ SingleObj.star (MonoidDilatation M)
      map := fun {X Y} f ↦
        End.of (eqToHom (dilatation_singleObj_eq M X).symm ≫ f ≫
          eqToHom (dilatation_singleObj_eq M Y))
      map_id := fun X ↦ by
        apply CategoryTheory.End.ext
        simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl
      map_comp := fun {X Y Z} f g ↦ by
        apply CategoryTheory.End.ext
        change eqToHom _ ≫ (f ≫ g) ≫ eqToHom _ = (End.of _ * End.of _).asHom
        rw [End.mul_asHom]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  inverse := SingleObj.functor (MonoidHom.id (MonoidDilatation M))
  unitIso := NatIso.ofComponents (fun X ↦ eqToIso (dilatation_singleObj_eq M X)) (fun _ ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, SingleObj.functor_obj, Functor.id_map,
      Functor.comp_map, SingleObj.functor_map, MonoidHom.id_apply, eqToIso.hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso (Subsingleton.elim _ _)) (fun {X Y} _ ↦ by
    cases X; cases Y; apply CategoryTheory.End.ext
    simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
      SingleObj.functor_map, MonoidHom.id_apply, eqToIso.hom, eqToHom_refl,
      Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    rcases X with ⟨⟨⟨X₀⟩⟩⟩; cases X₀; apply CategoryTheory.End.ext
    simp only [Functor.id_obj, Functor.comp_obj, SingleObj.functor_obj,
      eqToHom_refl, Category.comp_id]; rfl

@[simp] theorem dilatationEquivSingleObj_functor_map (M : Center.{w} (SingleObj G))
    {X Y : Dilatation M} (f : X ⟶ Y) :
    (dilatationEquivSingleObj M).functor.map f =
      End.of (eqToHom (dilatation_singleObj_eq M X).symm ≫ f ≫
        eqToHom (dilatation_singleObj_eq M Y)) := rfl
@[simp] theorem dilatationEquivSingleObj_inverse_obj (M : Center.{w} (SingleObj G))
    (X : SingleObj (MonoidDilatation M)) :
    (dilatationEquivSingleObj M).inverse.obj X = Dilatation.mkObj M (SingleObj.star G) := rfl
@[simp] theorem dilatationEquivSingleObj_inverse_map (M : Center.{w} (SingleObj G))
    {X Y : SingleObj (MonoidDilatation M)} (g : X ⟶ Y) :
    (dilatationEquivSingleObj M).inverse.map g = g.asHom := rfl

theorem monoidDilatationHom_toFunctor_comp_inverse (M : Center.{w} (SingleObj G)) :
    (monoidDilatationHom M).toFunctor ⋙ (dilatationEquivSingleObj M).inverse =
      Dilatation.theta M := by
  refine CategoryTheory.Functor.ext (fun X ↦ by cases X; rfl) fun X Y _ ↦ ?_
  cases X; cases Y
  simp only [Functor.comp_map, dilatationEquivSingleObj_inverse_map, Dilatation.theta_map]; rfl

/-- The codilatation monoid associated to `G` (viewed as `SingleObj G`) and a cocenter `V`,
defined as the endomorphism monoid of the unique object of `Codilatation V`. -/
abbrev MonoidCodilatation (V : Cocenter.{w} (SingleObj G)) : Type u :=
  End ((Codilatation.upsilon V).obj (SingleObj.star G))

/-- Canonical monoid homomorphism `G →* MonoidCodilatation V` induced by
`Codilatation.upsilon V`. -/
@[expose] noncomputable def monoidCodilatationHom (V : Cocenter.{w} (SingleObj G)) :
    G →* MonoidCodilatation V :=
  ((Codilatation.upsilon V).mapEnd (SingleObj.star G)).comp (SingleObj.toEnd G).toMonoidHom

@[simp] theorem monoidCodilatationHom_apply (V : Cocenter.{w} (SingleObj G)) (g : G) :
    monoidCodilatationHom V g = End.of ((Codilatation.upsilon V).map g) := rfl

/-- Every object of `Codilatation V` equals `(Codilatation.upsilon V).obj (SingleObj.star G)`. -/
theorem codilatation_singleObj_eq (V : Cocenter.{w} (SingleObj G)) (X : Codilatation V) :
    X = (Codilatation.upsilon V).obj (SingleObj.star G) := by
  rcases X with ⟨⟨⟨⟨X₀⟩⟩⟩⟩; cases X₀; rfl

/-- Canonical equivalence `Codilatation V ≌ SingleObj (MonoidCodilatation V)`. -/
@[expose] noncomputable def codilatationEquivSingleObj (V : Cocenter.{w} (SingleObj G)) :
    Codilatation V ≌ SingleObj (MonoidCodilatation V) where
  functor :=
    { obj := fun _ ↦ SingleObj.star (MonoidCodilatation V)
      map := fun {X Y} f ↦
        End.of (eqToHom (codilatation_singleObj_eq V X).symm ≫ f ≫
          eqToHom (codilatation_singleObj_eq V Y))
      map_id := fun X ↦ by
        apply CategoryTheory.End.ext
        simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl
      map_comp := fun {X Y Z} f g ↦ by
        apply CategoryTheory.End.ext
        change eqToHom _ ≫ (f ≫ g) ≫ eqToHom _ = (End.of _ * End.of _).asHom
        rw [End.mul_asHom]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  inverse := SingleObj.functor (MonoidHom.id (MonoidCodilatation V))
  unitIso := NatIso.ofComponents (fun X ↦ eqToIso (codilatation_singleObj_eq V X)) (fun _ ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, SingleObj.functor_obj, Functor.id_map,
      Functor.comp_map, SingleObj.functor_map, MonoidHom.id_apply, eqToIso.hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso (Subsingleton.elim _ _)) (fun {X Y} _ ↦ by
    cases X; cases Y; apply CategoryTheory.End.ext
    simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
      SingleObj.functor_map, MonoidHom.id_apply, eqToIso.hom, eqToHom_refl,
      Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    rcases X with ⟨⟨⟨⟨X₀⟩⟩⟩⟩; cases X₀; apply CategoryTheory.End.ext
    simp only [Functor.id_obj, Functor.comp_obj, SingleObj.functor_obj,
      eqToHom_refl, Category.comp_id]; rfl

@[simp] theorem codilatationEquivSingleObj_functor_map (V : Cocenter.{w} (SingleObj G))
    {X Y : Codilatation V} (f : X ⟶ Y) :
    (codilatationEquivSingleObj V).functor.map f =
      End.of (eqToHom (codilatation_singleObj_eq V X).symm ≫ f ≫
        eqToHom (codilatation_singleObj_eq V Y)) := rfl
@[simp] theorem codilatationEquivSingleObj_inverse_obj (V : Cocenter.{w} (SingleObj G))
    (X : SingleObj (MonoidCodilatation V)) :
    (codilatationEquivSingleObj V).inverse.obj X =
      (Codilatation.upsilon V).obj (SingleObj.star G) := rfl
@[simp] theorem codilatationEquivSingleObj_inverse_map (V : Cocenter.{w} (SingleObj G))
    {X Y : SingleObj (MonoidCodilatation V)} (g : X ⟶ Y) :
    (codilatationEquivSingleObj V).inverse.map g = g.asHom := rfl

theorem monoidCodilatationHom_toFunctor_comp_inverse (V : Cocenter.{w} (SingleObj G)) :
    (monoidCodilatationHom V).toFunctor ⋙ (codilatationEquivSingleObj V).inverse =
      Codilatation.upsilon V := by
  refine CategoryTheory.Functor.ext (fun X ↦ by cases X; rfl) fun X Y _ ↦ ?_
  cases X; cases Y
  simp only [Functor.comp_map, codilatationEquivSingleObj_inverse_map,
    Codilatation.upsilon_map]; rfl

end MonoidExample

section RingExample

variable {A : Type u} [CommSemiring A]

private def sHom (A : Type u) (a : A) : SingleObj.star A ⟶ SingleObj.star A := a

/-- The sieve over `SingleObj.star A` determined by an ideal `I : Ideal A`. -/
@[expose] def idealSieve (I : Ideal A) : Sieve (SingleObj.star A) where
  arrows _ f := (f : A) ∈ I
  downward_closed hf g := I.mul_mem_right g hf

@[simp] theorem idealSieve_apply (I : Ideal A) {X : SingleObj A} (f : X ⟶ SingleObj.star A) :
    idealSieve I f ↔ (f : A) ∈ I := Iff.rfl

/-- The categorical center in `SingleObj A` associated to a ring/semiring multicenter `M`, using
the enlarged ideals `M.largeIdeal i = M.ideal i + (M.elem i)`. -/
@[expose] def ringCenter (M : RingTheory.Multicenter.{u, w} A) : Center.{w} (SingleObj A) where
  index := M.index; dom _ := SingleObj.star A; cod _ := SingleObj.star A
  denom i := M.elem i; sieve i := idealSieve (M.largeIdeal i)

/-- When `M.elem i ∈ M.ideal i` for all `i`, `(ringCenter M).sieve i = idealSieve (M.ideal i)`. -/
theorem ringCenter_sieve_eq_of_mem (M : RingTheory.Multicenter.{u, w} A)
    (h_mem : ∀ i, M.elem i ∈ M.ideal i) (i : M.index) :
    (ringCenter M).sieve i = idealSieve (M.ideal i) := by
  change idealSieve (M.largeIdeal i) = idealSieve (M.ideal i)
  congr 1; rw [M.largeIdeal_def]
  exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (h_mem i)))

/-- Every denominator image `algebraMap A M.Dilatation (M.elem i)` is regular in
`M.Dilatation`. -/
theorem isRegular_algebraMap_elem (M : RingTheory.Multicenter.{u, w} A) (i : M.index) :
    IsRegular (algebraMap A M.Dilatation (M.elem i)) := by
  refine (Commute.isRegular_iff (Commute.all _)).mpr fun z₁ z₂ hz ↦ ?_
  dsimp only at hz
  induction z₁, z₂ using RingTheory.Multicenter.Dilatation.induction_on₂ with
  | h ν₁ x₁ hx₁ ν₂ x₂ hx₂ =>
    rw [RingTheory.Multicenter.Dilatation.algebraMap_eq_frac,
      RingTheory.Multicenter.Dilatation.frac_mul, RingTheory.Multicenter.Dilatation.frac_mul,
      RingTheory.Multicenter.Dilatation.frac_eq_iff] at hz
    rcases hz with ⟨κ, hκ⟩
    refine RingTheory.Multicenter.Dilatation.frac_sound hx₁ hx₂ (κ + Finsupp.single i 1) ?_
    simp only [zero_add, M.familyPow_add, M.familyPow_single, pow_one] at hκ ⊢
    calc M.familyPow κ * M.elem i * M.familyPow ν₂ * x₁
          = M.familyPow κ * M.familyPow ν₂ * (M.elem i * x₁) := by ring
      _ = M.familyPow κ * M.familyPow ν₁ * (M.elem i * x₂) := hκ
      _ = M.familyPow κ * M.elem i * M.familyPow ν₁ * x₂ := by ring

private def elemSubmonoid (M : RingTheory.Multicenter.{u, w} A) : Submonoid A :=
  Submonoid.closure (Set.range M.elem)

private theorem familyPow_mem_elemSubmonoid (M : RingTheory.Multicenter.{u, w} A)
    (ν : M.index →₀ ℕ) : M.familyPow ν ∈ elemSubmonoid M := by
  rw [M.familyPow_def, Finsupp.prod]
  exact Submonoid.prod_mem _ fun i _ ↦
    Submonoid.pow_mem (elemSubmonoid M) (Submonoid.subset_closure (Set.mem_range_self i)) (ν i)

private theorem exists_familyPow_of_mem_elemSubmonoid (M : RingTheory.Multicenter.{u, w} A)
    {c : A} (hc : c ∈ elemSubmonoid M) : ∃ κ : M.index →₀ ℕ, c = M.familyPow κ := by
  refine Submonoid.closure_induction ?_ ⟨0, M.familyPow_zero.symm⟩ ?_ hc
  · rintro _ ⟨i, rfl⟩; exact ⟨Finsupp.single i 1, by simp⟩
  · rintro _ _ _ _ ⟨κ₁, rfl⟩ ⟨κ₂, rfl⟩; exact ⟨κ₁ + κ₂, (M.familyPow_add κ₁ κ₂).symm⟩

private noncomputable def dilToLocalization (M : RingTheory.Multicenter.{u, w} A) :
    M.Dilatation →* Localization (elemSubmonoid M) where
  toFun := Quotient.lift
    (fun p ↦ Localization.mk p.num ⟨M.familyPow p.exp, familyPow_mem_elemSubmonoid M p.exp⟩)
    (fun p q ⟨κ, hκ⟩ ↦ by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨⟨M.familyPow κ, familyPow_mem_elemSubmonoid M κ⟩, ?_⟩
      simp only [M.familyPow_add] at hκ; dsimp only
      calc M.familyPow κ * (M.familyPow q.exp * p.num)
            = M.familyPow κ * M.familyPow q.exp * p.num := by ring
        _ = M.familyPow κ * M.familyPow p.exp * q.num := hκ
        _ = M.familyPow κ * (M.familyPow p.exp * q.num) := by ring)
  map_one' := by
    change Localization.mk 1 ⟨M.familyPow 0, familyPow_mem_elemSubmonoid M 0⟩ = 1
    rw [show (⟨M.familyPow 0, familyPow_mem_elemSubmonoid M 0⟩ : elemSubmonoid M) = 1 from
      Subtype.ext M.familyPow_zero, Localization.mk_one]
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y fun p q ↦ ?_
    change Localization.mk (p.num * q.num)
        ⟨M.familyPow (p.exp + q.exp), familyPow_mem_elemSubmonoid M (p.exp + q.exp)⟩ =
      Localization.mk p.num ⟨M.familyPow p.exp, familyPow_mem_elemSubmonoid M p.exp⟩ *
        Localization.mk q.num ⟨M.familyPow q.exp, familyPow_mem_elemSubmonoid M q.exp⟩
    rw [Localization.mk_mul]; congr 1; exact Subtype.ext (M.familyPow_add p.exp q.exp)

private theorem dilToLocalization_injective (M : RingTheory.Multicenter.{u, w} A) :
    Function.Injective (dilToLocalization M) := by
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun p q h ↦ ?_) hxy
  change Localization.mk p.num ⟨M.familyPow p.exp, familyPow_mem_elemSubmonoid M p.exp⟩ =
    Localization.mk q.num ⟨M.familyPow q.exp, familyPow_mem_elemSubmonoid M q.exp⟩ at h
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  rcases h with ⟨⟨c, hc⟩, hceq⟩
  rcases exists_familyPow_of_mem_elemSubmonoid M hc with ⟨κ, rfl⟩
  refine Quotient.sound ⟨κ, ?_⟩
  simp only [M.familyPow_add]; dsimp only at hceq
  calc M.familyPow κ * M.familyPow q.exp * p.num
        = M.familyPow κ * (M.familyPow q.exp * p.num) := by ring
    _ = M.familyPow κ * (M.familyPow p.exp * q.num) := hceq
    _ = M.familyPow κ * M.familyPow p.exp * q.num := by ring

private theorem dilToLocalization_comp_algebraMap (M : RingTheory.Multicenter.{u, w} A) :
    (dilToLocalization M).comp (algebraMap A M.Dilatation).toMonoidHom =
      (Localization.monoidOf (elemSubmonoid M)).toMonoidHom := by
  ext a; exact congrArg (Localization.mk a) (Subtype.ext M.familyPow_zero)

private theorem isIso_singleObj_of_isUnit {N : Type*} [Monoid N] {X Y : SingleObj N}
    {f : X ⟶ Y} (hf : IsUnit (f : N)) : IsIso f := by
  cases X; cases Y; rcases hf with ⟨u, hu⟩
  exact ⟨(↑(u⁻¹) : N), by change (↑(u⁻¹) : N) * f = 1; rw [← hu]; exact u.inv_mul,
    by change f * (↑(u⁻¹) : N) = 1; rw [← hu]; exact u.mul_inv⟩

private theorem isInvertedBy_elemSubmonoid_loc (M : RingTheory.Multicenter.{u, w} A) :
    (ringCenter M).denoms.IsInvertedBy
      (SingleObj.mapHom A (Localization (elemSubmonoid M))
        (Localization.monoidOf (elemSubmonoid M)).toMonoidHom) := by
  rintro X Y d ⟨i⟩
  exact isIso_singleObj_of_isUnit <|
    (Localization.monoidOf (elemSubmonoid M)).map_units
      ⟨M.elem i, Submonoid.subset_closure ⟨i, rfl⟩⟩

private theorem singleObj_comp_eq_mul {N : Type*} [Monoid N] {X Y Z : SingleObj N}
    (p : X ⟶ Y) (q : Y ⟶ Z) : (p ≫ q : N) = (q : N) * (p : N) := by
  cases X; cases Y; cases Z; rfl

private theorem mapHom_algebraMap_comp_dilToLoc (M : RingTheory.Multicenter.{u, w} A) :
    SingleObj.mapHom A M.Dilatation (algebraMap A M.Dilatation).toMonoidHom ⋙
        SingleObj.mapHom M.Dilatation (Localization (elemSubmonoid M)) (dilToLocalization M) =
      SingleObj.mapHom A (Localization (elemSubmonoid M))
        (Localization.monoidOf (elemSubmonoid M)).toMonoidHom := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y a ↦ ?_
  cases X; cases Y
  simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact DFunLike.congr_fun (dilToLocalization_comp_algebraMap M) a

/-- The canonical functor `SingleObj A ⥤ SingleObj M.Dilatation` induced by `algebraMap` is
`(ringCenter M).denoms`-regular. -/
theorem isRegOver_ringAlgebraMap (M : RingTheory.Multicenter.{u, w} A) :
    IsRegOver (ringCenter M).denoms
      (SingleObj.mapHom A M.Dilatation (algebraMap A M.Dilatation).toMonoidHom) := by
  let T := elemSubmonoid M
  let F := SingleObj.mapHom A M.Dilatation (algebraMap A M.Dilatation).toMonoidHom
  let G := SingleObj.mapHom M.Dilatation (Localization T) (dilToLocalization M)
  have hG_faith : G.Faithful := ⟨fun {X Y _ _} hfg ↦ by
    cases X; cases Y; exact dilToLocalization_injective M hfg⟩
  have hInv : ((ringCenter M).denoms.map F).IsInvertedBy G := by
    rw [MorphismProperty.IsInvertedBy.map_iff, mapHom_algebraMap_comp_dilToLoc M]
    exact isInvertedBy_elemSubmonoid_loc M
  exact (isRegOver_iff _ _).mpr (Functor.Faithful.of_comp_eq (Localization.Construction.fac G hInv))

/-- The canonical functor `SingleObj A ⥤ SingleObj M.Dilatation` satisfies `DilatationExcProp`
with respect to `ringCenter M`. -/
theorem dilatationExcProp_ringAlgebraMap (M : RingTheory.Multicenter.{u, w} A) :
    DilatationExcProp (ringCenter M)
      (SingleObj.mapHom A M.Dilatation (algebraMap A M.Dilatation).toMonoidHom) := by
  rw [dilatationExcProp_iff_exists_lift]
  intro i _ n hn
  exact ⟨RingTheory.Multicenter.Dilatation.fracSingle M i n hn,
    RingTheory.Multicenter.Dilatation.algebraMap_elem_mul_fracSingle M i n hn⟩

/-- Canonical functor `Dilatation (ringCenter M) ⥤ SingleObj M.Dilatation` induced by
Theorem 3.10 (Proposition 5.1). -/
noncomputable def ringToDilatationFunctor (M : RingTheory.Multicenter.{u, w} A) :
    Dilatation (ringCenter M) ⥤ SingleObj M.Dilatation :=
  dilatationLift (ringCenter M)
    { obj := SingleObj M.Dilatation
      functor := SingleObj.mapHom A M.Dilatation (algebraMap A M.Dilatation).toMonoidHom
      reg := isRegOver_ringAlgebraMap M } (dilatationExcProp_ringAlgebraMap M)

/-- Compatibility of `ringToDilatationFunctor M` with `Dilatation.theta (ringCenter M)`. -/
theorem theta_comp_ringToDilatationFunctor (M : RingTheory.Multicenter.{u, w} A) :
    Dilatation.theta (ringCenter M) ⋙ ringToDilatationFunctor M =
      SingleObj.mapHom A M.Dilatation (algebraMap A M.Dilatation).toMonoidHom :=
  theta_comp_dilatationLift (ringCenter M)
    { obj := SingleObj M.Dilatation
      functor := SingleObj.mapHom A M.Dilatation (algebraMap A M.Dilatation).toMonoidHom
      reg := isRegOver_ringAlgebraMap M } (dilatationExcProp_ringAlgebraMap M)

/-- `ringToDilatationFunctor M` sends `[a]` to `algebraMap A M.Dilatation a`. -/
theorem ringToDilatationFunctor_map_ofHom (M : RingTheory.Multicenter.{u, w} A) (a : A) :
    (ringToDilatationFunctor M).map
        (Dilatation.ofHom (ringCenter M) (X := SingleObj.star A) (Y := SingleObj.star A) a) =
      algebraMap A M.Dilatation a := by
  have h := Functor.congr_hom (theta_comp_ringToDilatationFunctor M) (sHom A a)
  change (ringToDilatationFunctor M).map
      (Dilatation.ofHom (ringCenter M) (X := SingleObj.star A) (Y := SingleObj.star A) a) =
    eqToHom _ ≫ algebraMap A M.Dilatation a ≫ eqToHom _ at h
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- `ringToDilatationFunctor M` sends the generating fraction `[m] ≫ l_{a_i}` to
`RingTheory.Multicenter.Dilatation.fracSingle M i m hm`. -/
theorem ringToDilatationFunctor_map_frac (M : RingTheory.Multicenter.{u, w} A) (i : M.index)
    {m : A} (hm : m ∈ M.largeIdeal i) :
    (ringToDilatationFunctor M).map
        (Dilatation.frac (ringCenter M) (X := SingleObj.star A) i m hm) =
      RingTheory.Multicenter.Dilatation.fracSingle M i m hm := by
  have hcomp := congrArg (ringToDilatationFunctor M).map
    (Dilatation.frac_comp_ofHom (ringCenter M) (X := SingleObj.star A) i m hm)
  rw [Functor.map_comp] at hcomp
  have hmul := singleObj_comp_eq_mul
    ((ringToDilatationFunctor M).map
      (Dilatation.frac (ringCenter M) (X := SingleObj.star A) i m hm))
    ((ringToDilatationFunctor M).map
      (Dilatation.ofHom (ringCenter M) (X := SingleObj.star A) (Y := SingleObj.star A) (M.elem i)))
  have hEq : algebraMap A M.Dilatation (M.elem i) *
      ((ringToDilatationFunctor M).map
        (Dilatation.frac (ringCenter M) (X := SingleObj.star A) i m hm) : M.Dilatation) =
      algebraMap A M.Dilatation m := by
    rw [← ringToDilatationFunctor_map_ofHom M (M.elem i),
      ← ringToDilatationFunctor_map_ofHom M m, ← hmul]
    exact hcomp
  exact (isRegular_algebraMap_elem M i).left <|
    hEq.trans (RingTheory.Multicenter.Dilatation.algebraMap_elem_mul_fracSingle M i m hm).symm

private noncomputable def localizationLiftToMonoid {N : Type*} [Monoid N] {T : Submonoid A}
    (f : A →* N) (hf : ∀ t : T, IsUnit (f t)) : Localization T →* N :=
  let u (s : T) : Nˣ := (hf s).unit
  have hu : ∀ s : T, (u s : N) = f s := fun s ↦ IsUnit.unit_spec (hf s)
  have hcomm : ∀ a b : A, f a * f b = f b * f a := fun a b ↦ by
    rw [← map_mul, ← map_mul, mul_comm]
  have hcomm_inv : ∀ (a : A) (s : T), f a * ↑(u s)⁻¹ = ↑(u s)⁻¹ * f a := fun a s ↦ by
    apply (hf s).mul_left_cancel; apply (hf s).mul_right_cancel
    rw [← mul_assoc, hcomm s.1 a, mul_assoc (f a), ← hu s, Units.mul_inv, mul_one,
      ← mul_assoc (↑(u s) : N) (↑(u s)⁻¹ : N) (f a), Units.mul_inv, one_mul]
  let g : Localization T → N := fun z ↦
    Localization.liftOn z (fun a s ↦ f a * ↑(u s)⁻¹) fun {a b s t} hr ↦ by
      rcases Localization.r_iff_exists.mp hr with ⟨c, hc⟩
      have hq' := (hf c).mul_left_cancel (by simpa only [map_mul] using congrArg f hc)
      apply (hf s).mul_right_cancel; apply (hf t).mul_right_cancel
      calc f a * ↑(u s)⁻¹ * f s * f t
            = f t * f a := by rw [mul_assoc (f a), ← hu s, Units.inv_mul, mul_one, hcomm]
        _ = f s * f b := hq'
        _ = f b * ↑(u t)⁻¹ * f s * f t := by
              rw [mul_assoc (f b), ← hcomm_inv s.1 t, ← mul_assoc (f b),
                mul_assoc (f b * f s), ← hu t, Units.inv_mul, mul_one, hcomm]
  { toFun := g
    map_one' := by
      rw [← Localization.mk_one]; dsimp only [g]; rw [Localization.liftOn_mk]
      apply (hf 1).mul_right_cancel
      rw [map_one, one_mul, one_mul, ← hu 1, Units.inv_mul, hu 1, Submonoid.coe_one, map_one]
    map_mul' := fun x y ↦ by
      induction x, y using Localization.induction_on₂ with
      | H p q =>
        rcases p with ⟨a, s⟩; rcases q with ⟨b, t⟩; dsimp only [g]
        rw [Localization.mk_mul, Localization.liftOn_mk, Localization.liftOn_mk,
          Localization.liftOn_mk]
        apply (hf (s * t)).mul_right_cancel
        rw [mul_assoc, ← hu (s * t), Units.inv_mul, mul_one, map_mul, hu (s * t), Submonoid.coe_mul,
          map_mul]
        calc f a * f b = f a * ↑(u s)⁻¹ * f s * (f b * ↑(u t)⁻¹ * f t) := by
                  rw [mul_assoc (f a), ← hu s, Units.inv_mul, mul_one,
                    mul_assoc (f b), ← hu t, Units.inv_mul, mul_one]
          _ = f a * ↑(u s)⁻¹ * (f b * ↑(u t)⁻¹) * (f s * f t) := by
                  simp only [mul_assoc]; congr 2
                  rw [← mul_assoc (f s), ← hcomm b s, mul_assoc (f b),
                    ← mul_assoc (f s), hcomm_inv s t, mul_assoc] }

private theorem localizationLiftToMonoid_of {N : Type*} [Monoid N] {T : Submonoid A}
    (f : A →* N) (hf : ∀ t : T, IsUnit (f t)) (a : A) :
    localizationLiftToMonoid f hf (Localization.monoidOf T a) = f a := by
  change f a * ↑(hf 1).unit⁻¹ = f a
  have hu1 : (hf 1).unit = 1 :=
    Units.ext ((IsUnit.unit_spec (hf 1)).trans (by rw [Submonoid.coe_one, map_one]; rfl))
  rw [hu1, inv_one, Units.val_one, mul_one]

/-- Proposition 5.1 (faithful part): `ringToDilatationFunctor M` is always faithful. -/
instance instFaithfulRingToDilatationFunctor (M : RingTheory.Multicenter.{u, w} A) :
    (ringToDilatationFunctor M).Faithful := by
  let W := (ringCenter M).denoms; let T := elemSubmonoid M
  let L := SingleObj.mapHom A (Localization T) (Localization.monoidOf T).toMonoidHom
  let G := SingleObj.mapHom M.Dilatation (Localization T) (dilToLocalization M)
  let H := Localization.Construction.lift L (isInvertedBy_elemSubmonoid_loc M)
  let qHom : A →* End (W.Q.obj (SingleObj.star A)) :=
    (W.Q.mapEnd (SingleObj.star A)).comp (SingleObj.toEnd A).toMonoidHom
  have hqUnit : ∀ t : T, IsUnit (qHom t) := fun ⟨t, ht⟩ ↦ by
    refine Submonoid.closure_induction ?_ (by rw [map_one]; exact isUnit_one)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact ha.mul hb) ht
    rintro _ ⟨i, rfl⟩
    have : IsIso (W.Q.map (sHom A (M.elem i))) :=
      W.Q_inverts (sHom A (M.elem i)) (Center.denoms.mk (M := ringCenter M) i)
    exact ⟨⟨End.of (W.Q.map (sHom A (M.elem i))), End.of (inv (W.Q.map (sHom A (M.elem i)))),
      CategoryTheory.End.ext (IsIso.inv_hom_id _),
      CategoryTheory.End.ext (IsIso.hom_inv_id _)⟩, rfl⟩
  let K : SingleObj (Localization T) ⥤ W.Localization :=
    SingleObj.functor (localizationLiftToMonoid qHom hqUnit)
  have hLK : L ⋙ K = W.Q := by
    refine CategoryTheory.Functor.ext (fun X ↦ by cases X; rfl) fun X Y a ↦ ?_
    cases X; cases Y
    simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact congrArg End.asHom (localizationLiftToMonoid_of qHom hqUnit a)
  have hHK : H ⋙ K = 𝟭 W.Localization := by
    apply Localization.Construction.uniq
    rw [← Functor.assoc, Localization.Construction.fac L (isInvertedBy_elemSubmonoid_loc M),
      hLK, Functor.comp_id]
  have hH_faith : H.Faithful := Functor.Faithful.of_comp_eq hHK
  let Dloc : CatOverReg.{u, 0, u, 0} (SingleObj A) W :=
    { obj := SingleObj (Localization T), functor := L
      reg := isRegOver_of_isInvertedBy L (isInvertedBy_elemSubmonoid_loc M) }
  have hEq : ringToDilatationFunctor M ⋙ G = Dilatation.toLocalization (ringCenter M) ⋙ H := by
    refine dilatationLift_unique (ringCenter M) Dloc ?_ ?_
    · rw [← Functor.assoc, theta_comp_ringToDilatationFunctor M]
      exact mapHom_algebraMap_comp_dilToLoc M
    · rw [← Functor.assoc, Dilatation.theta_comp_toLocalization (ringCenter M)]
      exact Localization.Construction.fac L (isInvertedBy_elemSubmonoid_loc M)
  have hComp : (ringToDilatationFunctor M ⋙ G).Faithful := by
    rw [hEq]; exact Functor.Faithful.comp (Dilatation.toLocalization (ringCenter M)) H
  exact Functor.Faithful.of_comp (ringToDilatationFunctor M) G

end RingExample

end Papers.arxiv_2305_11303
