module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarl G. Taxerås Flaten, "Formalising Yoneda
   Ext in Univalent Foundations", arXiv:2302.12678 (v1), https://arxiv.org/abs/2302.12678v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Papers.arxiv_2302_12678.PullbackPushout
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# The Baer Sum and Abelian Group Structure on Ext¹

This module formalizes the direct sum of short exact sequences, the diagonal and codiagonal
homomorphisms, the Baer sum on `AbSES` and `Ext1`, explicit H-space / symmetric monoidal groupoid
isomorphisms on `AbSES B A`, Mac Lane's equational proof that `Ext1 B A` forms an abelian group
under the Baer sum, the additivity of pushout and pullback on `Ext1` (both in extensions and in
morphisms), the resulting bifunctor `Ext1Functor` into `AddCommGrpCat`, the `= 0` vanishing
characterization of projectivity (including `Ext1 ℤ A = 0`), and the canonical additive group
isomorphism with `TauCeti.ExactStructure.Ext1`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12678.directSum` and `Papers.arxiv_2302_12678.directSumMap`: pointwise
  direct sum of short exact sequences in `AbSES` and its functoriality.
* `Papers.arxiv_2302_12678.diagonal`, `Papers.arxiv_2302_12678.codiagonal`, and
  `Papers.arxiv_2302_12678.absesBaerSum`: diagonal, codiagonal, and the Baer sum operation on
  short exact sequences.
* `Papers.arxiv_2302_12678.absesBaerSumZeroLeftIso`, `absesBaerSumCommIso`,
  `absesBaerSumZeroRightIso`, `absesBaerSumAssocIso`, and `absesBaerSumNegLeftIso`: explicit
  groupoid isomorphisms in `AbSES B A` witnessing the H-space and abelian group laws.
* `Papers.arxiv_2302_12678.baerSum` and `Papers.arxiv_2302_12678.instAddCommGroupExt1`:
  the Baer sum on `Ext1 B A` and its `AddCommGroup` structure.
* `Papers.arxiv_2302_12678.pushoutExt1AddMonoidHom`,
  `Papers.arxiv_2302_12678.pullbackExt1AddMonoidHom`, `pushoutExt1_add`, `pullbackExt1_add`, and
  `Papers.arxiv_2302_12678.Ext1Functor`: additivity of pushout and pullback on `Ext1` and the
  bifunctor `AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u + 1}`.
* `Papers.arxiv_2302_12678.projective_iff_forall_ext1_eq_zero`, `ext1_ulift_int_eq_zero`, and
  `ext1_int_eq_zero`: vanishing characterization of projective abelian groups with `= 0`.
* `Papers.arxiv_2302_12678.ext1AddEquivTauCetiExt1`: canonical additive group isomorphism
  identifying `Ext1 B A` with `(TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1 B A`.

## Source correspondence

* `yext.tex` (`prop:projective-iff-ext-vanishes`, lines 450–456): vanishing of `Ext1(P, A) = 0`
  for projective `P`, and in particular `Ext1(ℤ, A) = 0`.
* `yext.tex` (`ssec:baer-sum`, lines 547–607): H-space structure on `AbSES`, direct sum of short
  exact sequences, Baer sum, abelian group structure on `Ext1`, additivity of pushout and
  pullback, and bifunctoriality into abelian groups.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory Limits

universe u

section DirectSumAndBaerSum

variable {B₁ A₁ B₂ A₂ B₁' A₁' B₂' A₂' B A : AddCommGrpCat.{u}}

private theorem biprod_map_comp_map {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : AddCommGrpCat.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : Y₁ ⟶ Z₁) (g₁ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    biprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) = biprod.map f₁ g₁ ≫ biprod.map f₂ g₂ := by
  apply biprod.hom_ext <;> simp

private theorem biprod_map_zero (X₁ Y₁ X₂ Y₂ : AddCommGrpCat.{u}) :
    biprod.map (0 : X₁ ⟶ X₂) (0 : Y₁ ⟶ Y₂) = 0 := by
  apply biprod.hom_ext <;> simp

private theorem biprod_decompose {X Y : AddCommGrpCat.{u}} (x : ↑(X ⊞ Y)) :
    biprod.inl (X := X) (Y := Y) (biprod.fst (X := X) (Y := Y) x) +
      biprod.inr (X := X) (Y := Y) (biprod.snd (X := X) (Y := Y) x) = x := by
  have h := congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y ↦ f x) (biprod.total (X := X) (Y := Y))
  change (biprod.fst (X := X) (Y := Y) ≫ biprod.inl (X := X) (Y := Y)) x +
    (biprod.snd (X := X) (Y := Y) ≫ biprod.inr (X := X) (Y := Y)) x =
    (𝟙 (X ⊞ Y)) x at h
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] at h
  exact h

private theorem biprod_map_apply {X₁ Y₁ X₂ Y₂ : AddCommGrpCat.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (x : ↑(X₁ ⊞ Y₁)) :
    biprod.map f g x =
      biprod.inl (X := X₂) (Y := Y₂) (f (biprod.fst (X := X₁) (Y := Y₁) x)) +
      biprod.inr (X := X₂) (Y := Y₂) (g (biprod.snd (X := X₁) (Y := Y₁) x)) := by
  have h1 : biprod.map f g (biprod.inl (X := X₁) (Y := Y₁) (biprod.fst (X := X₁) (Y := Y₁) x)) =
      biprod.inl (X := X₂) (Y := Y₂) (f (biprod.fst (X := X₁) (Y := Y₁) x)) := by
    rw [← AddCommGrpCat.comp_apply, biprod.inl_map, AddCommGrpCat.comp_apply]
  have h2 : biprod.map f g (biprod.inr (X := X₁) (Y := Y₁) (biprod.snd (X := X₁) (Y := Y₁) x)) =
      biprod.inr (X := X₂) (Y := Y₂) (g (biprod.snd (X := X₁) (Y := Y₁) x)) := by
    rw [← AddCommGrpCat.comp_apply, biprod.inr_map, AddCommGrpCat.comp_apply]
  calc
    biprod.map f g x
        = biprod.map f g (biprod.inl (X := X₁) (Y := Y₁) (biprod.fst (X := X₁) (Y := Y₁) x) +
            biprod.inr (X := X₁) (Y := Y₁) (biprod.snd (X := X₁) (Y := Y₁) x)) := by
            rw [biprod_decompose]
    _ = biprod.map f g (biprod.inl (X := X₁) (Y := Y₁) (biprod.fst (X := X₁) (Y := Y₁) x)) +
          biprod.map f g (biprod.inr (X := X₁) (Y := Y₁) (biprod.snd (X := X₁) (Y := Y₁) x)) :=
          map_add (biprod.map f g).hom _ _
    _ = biprod.inl (X := X₂) (Y := Y₂) (f (biprod.fst (X := X₁) (Y := Y₁) x)) +
          biprod.inr (X := X₂) (Y := Y₂) (g (biprod.snd (X := X₁) (Y := Y₁) x)) := by
          rw [h1, h2]

private theorem biprod_desc_apply {X Y Z : AddCommGrpCat.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (x : ↑(X ⊞ Y)) :
    biprod.desc f g x = f (biprod.fst (X := X) (Y := Y) x) +
      g (biprod.snd (X := X) (Y := Y) x) := by
  have h1 : biprod.desc f g (biprod.inl (X := X) (Y := Y) (biprod.fst (X := X) (Y := Y) x)) =
      f (biprod.fst (X := X) (Y := Y) x) := by
    rw [← AddCommGrpCat.comp_apply, biprod.inl_desc]
  have h2 : biprod.desc f g (biprod.inr (X := X) (Y := Y) (biprod.snd (X := X) (Y := Y) x)) =
      g (biprod.snd (X := X) (Y := Y) x) := by
    rw [← AddCommGrpCat.comp_apply, biprod.inr_desc]
  calc
    biprod.desc f g x
        = biprod.desc f g (biprod.inl (X := X) (Y := Y) (biprod.fst (X := X) (Y := Y) x) +
            biprod.inr (X := X) (Y := Y) (biprod.snd (X := X) (Y := Y) x)) := by
            rw [biprod_decompose]
    _ = biprod.desc f g (biprod.inl (X := X) (Y := Y) (biprod.fst (X := X) (Y := Y) x)) +
          biprod.desc f g (biprod.inr (X := X) (Y := Y) (biprod.snd (X := X) (Y := Y) x)) :=
          map_add (biprod.desc f g).hom _ _
    _ = f (biprod.fst (X := X) (Y := Y) x) + g (biprod.snd (X := X) (Y := Y) x) := by
          rw [h1, h2]

private theorem biprod_lift_fst_apply {W X Y : AddCommGrpCat.{u}}
    (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    biprod.fst (X := X) (Y := Y) (biprod.lift f g w) = f w := by
  rw [← AddCommGrpCat.comp_apply, biprod.lift_fst]

private theorem biprod_lift_snd_apply {W X Y : AddCommGrpCat.{u}}
    (f : W ⟶ X) (g : W ⟶ Y) (w : W) :
    biprod.snd (X := X) (Y := Y) (biprod.lift f g w) = g w := by
  rw [← AddCommGrpCat.comp_apply, biprod.lift_snd]

private theorem biprod_inl_fst_apply {X Y : AddCommGrpCat.{u}} (x : X) :
    biprod.fst (X := X) (Y := Y) (biprod.inl (X := X) (Y := Y) x) = x := by
  rw [← AddCommGrpCat.comp_apply, biprod.inl_fst, AddCommGrpCat.id_apply]

private theorem biprod_inl_snd_apply {X Y : AddCommGrpCat.{u}} (x : X) :
    biprod.snd (X := X) (Y := Y) (biprod.inl (X := X) (Y := Y) x) = 0 := by
  rw [← AddCommGrpCat.comp_apply, biprod.inl_snd, AddCommGrpCat.zero_apply]

private theorem biprod_inr_fst_apply {X Y : AddCommGrpCat.{u}} (y : Y) :
    biprod.fst (X := X) (Y := Y) (biprod.inr (X := X) (Y := Y) y) = 0 := by
  rw [← AddCommGrpCat.comp_apply, biprod.inr_fst, AddCommGrpCat.zero_apply]

private theorem biprod_inr_snd_apply {X Y : AddCommGrpCat.{u}} (y : Y) :
    biprod.snd (X := X) (Y := Y) (biprod.inr (X := X) (Y := Y) y) = y := by
  rw [← AddCommGrpCat.comp_apply, biprod.inr_snd, AddCommGrpCat.id_apply]

/-- Pointwise direct sum `E ⊕ F` of two short exact sequences `E : AbSES B₁ A₁` and
`F : AbSES B₂ A₂`. -/
noncomputable def directSum (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    AbSES (B₁ ⊞ B₂) (A₁ ⊞ A₂) where
  middle := E.middle ⊞ F.middle
  inclusion := biprod.map E.inclusion F.inclusion
  projection := biprod.map E.projection F.projection
  inclusion_injective := fun a₁ a₂ h ↦ by
    have h1 := congrArg (fun x : ↑(E.middle ⊞ F.middle) ↦
      (biprod.fst : E.middle ⊞ F.middle ⟶ E.middle) x) h
    have h2 := congrArg (fun x : ↑(E.middle ⊞ F.middle) ↦
      (biprod.snd : E.middle ⊞ F.middle ⟶ F.middle) x) h
    simp only [← AddCommGrpCat.comp_apply, biprod.map_fst, biprod.map_snd] at h1 h2
    simp only [AddCommGrpCat.comp_apply] at h1 h2
    have ha1 : biprod.fst (X := A₁) (Y := A₂) a₁ =
        biprod.fst (X := A₁) (Y := A₂) a₂ := E.inclusion_injective h1
    have ha2 : biprod.snd (X := A₁) (Y := A₂) a₁ =
        biprod.snd (X := A₁) (Y := A₂) a₂ := F.inclusion_injective h2
    rw [← biprod_decompose a₁, ← biprod_decompose a₂, ha1, ha2]
  projection_surjective := fun b ↦ by
    obtain ⟨e₁, he₁⟩ := E.projection_surjective (biprod.fst (X := B₁) (Y := B₂) b)
    obtain ⟨e₂, he₂⟩ := F.projection_surjective (biprod.snd (X := B₁) (Y := B₂) b)
    refine ⟨biprod.inl (X := E.middle) (Y := F.middle) e₁ +
      biprod.inr (X := E.middle) (Y := F.middle) e₂, ?_⟩
    rw [map_add]
    simp only [← AddCommGrpCat.comp_apply, biprod.inl_map, biprod.inr_map]
    simp only [AddCommGrpCat.comp_apply, he₁, he₂, biprod_decompose]
  range_inclusion_eq_ker_projection := by
    ext x
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      have hcomp :
          biprod.map E.inclusion F.inclusion ≫ biprod.map E.projection F.projection = 0 := by
        rw [← biprod_map_comp_map, E.inclusion_comp_projection, F.inclusion_comp_projection,
          biprod_map_zero]
      exact congrArg (fun f : A₁ ⊞ A₂ ⟶ B₁ ⊞ B₂ ↦ f a) hcomp
    · intro hx
      have h1 := congrArg (fun b : ↑(B₁ ⊞ B₂) ↦ (biprod.fst : B₁ ⊞ B₂ ⟶ B₁) b) hx
      have h2 := congrArg (fun b : ↑(B₁ ⊞ B₂) ↦ (biprod.snd : B₁ ⊞ B₂ ⟶ B₂) b) hx
      simp only [← AddCommGrpCat.comp_apply, biprod.map_fst, biprod.map_snd] at h1 h2
      simp only [AddCommGrpCat.comp_apply, map_zero] at h1 h2
      obtain ⟨a₁, ha₁⟩ :=
        (E.exists_inclusion_eq_iff (biprod.fst (X := E.middle) (Y := F.middle) x)).mpr h1
      obtain ⟨a₂, ha₂⟩ :=
        (F.exists_inclusion_eq_iff (biprod.snd (X := E.middle) (Y := F.middle) x)).mpr h2
      refine ⟨biprod.inl (X := A₁) (Y := A₂) a₁ +
        biprod.inr (X := A₁) (Y := A₂) a₂, ?_⟩
      rw [map_add]
      simp only [← AddCommGrpCat.comp_apply, biprod.inl_map, biprod.inr_map]
      simp only [AddCommGrpCat.comp_apply, ha₁, ha₂, biprod_decompose]

theorem directSum_middle (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    (directSum E F).middle = (E.middle ⊞ F.middle) :=
  rfl

theorem directSum_inclusion (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    (directSum E F).inclusion = biprod.map E.inclusion F.inclusion :=
  rfl

theorem directSum_projection (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    (directSum E F).projection = biprod.map E.projection F.projection :=
  rfl

/-- Canonical isomorphism `(directSum E F).middle ≅ E.middle ⊞ F.middle`. -/
noncomputable def directSumMiddleIso (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    (directSum E F).middle ≅ E.middle ⊞ F.middle :=
  Iso.refl _

@[reassoc]
theorem directSum_inclusion_comp_middleIso (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    (directSum E F).inclusion ≫ (directSumMiddleIso E F).hom =
      biprod.map E.inclusion F.inclusion :=
  rfl

@[reassoc]
theorem directSumMiddleIso_inv_comp_projection (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    (directSumMiddleIso E F).inv ≫ (directSum E F).projection =
      biprod.map E.projection F.projection :=
  rfl

attribute [irreducible] directSumMiddleIso

/-- Functorial action of `directSum` on morphisms of short exact sequences. -/
noncomputable def directSumMap {E₁ E₂ : AbSES B₁ A₁} {F₁ F₂ : AbSES B₂ A₂}
    (p : E₁ ⟶ E₂) (q : F₁ ⟶ F₂) : directSum E₁ F₁ ⟶ directSum E₂ F₂ where
  iso := biprod.mapIso p.iso q.iso
  comm_left := by
    dsimp [directSum]
    apply biprod.hom_ext <;> simp [p.comm_left, q.comm_left]
  comm_right := by
    dsimp [directSum]
    apply biprod.hom_ext <;> simp [p.comm_right, q.comm_right]

/-- The diagonal homomorphism `Δ : B ⟶ B ⊞ B` sending `b` to `(b, b)`. -/
noncomputable def diagonal (B : AddCommGrpCat.{u}) : B ⟶ B ⊞ B :=
  biprod.lift (𝟙 B) (𝟙 B)

/-- The codiagonal homomorphism `∇ : A ⊞ A ⟶ A` sending `(a₁, a₂)` to `a₁ + a₂`. -/
noncomputable def codiagonal (A : AddCommGrpCat.{u}) : A ⊞ A ⟶ A :=
  biprod.desc (𝟙 A) (𝟙 A)

/-- The Baer sum of two short exact sequences `E F : AbSES B A`, defined as
`Δ^* ∇_* (E ⊕ F)`. -/
noncomputable def absesBaerSum (E F : AbSES B A) : AbSES B A :=
  pullback (diagonal B) (pushout (codiagonal A) (directSum E F))

end DirectSumAndBaerSum

section BaerSumExt1

variable {B₁ A₁ B₂ A₂ B₁' A₁' B₂' A₂' B A : AddCommGrpCat.{u}}

/-- Direct sum of extension classes in `Ext1`. -/
noncomputable def directSumExt1 :
    Ext1 B₁ A₁ → Ext1 B₂ A₂ → Ext1 (B₁ ⊞ B₂) (A₁ ⊞ A₂) :=
  Quotient.lift₂
    (fun E F ↦ Ext1.mk (directSum E F))
    (fun _ _ _ _ hE hF ↦ by
      obtain ⟨p⟩ := hE
      obtain ⟨q⟩ := hF
      exact Ext1.mk_eq_mk_iff.mpr ⟨directSumMap p q⟩)

@[simp]
theorem directSumExt1_mk (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    directSumExt1 (Ext1.mk E) (Ext1.mk F) = Ext1.mk (directSum E F) :=
  rfl

/-- The Baer sum operation on `Ext1 B A`, descending `absesBaerSum`. -/
noncomputable def baerSum : Ext1 B A → Ext1 B A → Ext1 B A :=
  Quotient.lift₂
    (fun E F ↦ Ext1.mk (absesBaerSum E F))
    (fun _ _ _ _ hE hF ↦ by
      obtain ⟨p⟩ := hE
      obtain ⟨q⟩ := hF
      exact Ext1.mk_eq_mk_iff.mpr
        ⟨pullbackMap (diagonal B) (pushoutMap (codiagonal A) (directSumMap p q))⟩)

@[simp]
theorem baerSum_mk (E F : AbSES B A) :
    baerSum (Ext1.mk E) (Ext1.mk F) = Ext1.mk (absesBaerSum E F) :=
  rfl

theorem baerSum_eq_pullback_pushout_directSum (x y : Ext1 B A) :
    baerSum x y = pullbackExt1 (diagonal B) (pushoutExt1 (codiagonal A) (directSumExt1 x y)) := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  obtain ⟨F, rfl⟩ := Ext1.exists_rep y
  rfl

/-- Canonical isomorphism `(AbSES.trivial B A).middle ≅ A ⊞ B`. -/
noncomputable def trivialMiddleIso (B A : AddCommGrpCat.{u}) :
    (AbSES.trivial B A).middle ≅ A ⊞ B :=
  Iso.refl _

@[reassoc]
theorem trivial_inclusion_comp_middleIso (B A : AddCommGrpCat.{u}) :
    (AbSES.trivial B A).inclusion ≫ (trivialMiddleIso B A).hom = biprod.inl :=
  rfl

@[reassoc]
theorem trivialMiddleIso_inv_comp_projection (B A : AddCommGrpCat.{u}) :
    (trivialMiddleIso B A).inv ≫ (AbSES.trivial B A).projection = biprod.snd :=
  rfl

attribute [irreducible] trivialMiddleIso

private theorem biprod_map_id (X Y : AddCommGrpCat.{u}) :
    biprod.map (𝟙 X) (𝟙 Y) = 𝟙 (X ⊞ Y) := by
  apply biprod.hom_ext <;> simp

private theorem biprod_comp_lift {W X Y : AddCommGrpCat.{u}}
    (h : W ⟶ X) (f : X ⟶ Y) {Z : AddCommGrpCat.{u}} (g : X ⟶ Z) :
    h ≫ biprod.lift f g = biprod.lift (h ≫ f) (h ≫ g) := by
  apply biprod.hom_ext <;> simp

private theorem biprod_lift_map {W X₁ Y₁ X₂ Y₂ : AddCommGrpCat.{u}}
    (f : W ⟶ X₁) (g : W ⟶ Y₁) (h₁ : X₁ ⟶ X₂) (h₂ : Y₁ ⟶ Y₂) :
    biprod.lift f g ≫ biprod.map h₁ h₂ = biprod.lift (f ≫ h₁) (g ≫ h₂) := by
  apply biprod.hom_ext <;> simp

private theorem biprod_lift_desc {W X Y Z : AddCommGrpCat.{u}}
    (f : W ⟶ X) (g : W ⟶ Y) (h₁ : X ⟶ Z) (h₂ : Y ⟶ Z) :
    biprod.lift f g ≫ biprod.desc h₁ h₂ = f ≫ h₁ + g ≫ h₂ := by
  simp

private theorem biprod_map_desc {X₁ Y₁ X₂ Y₂ Z : AddCommGrpCat.{u}}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h₁ : X₂ ⟶ Z) (h₂ : Y₂ ⟶ Z) :
    biprod.map f g ≫ biprod.desc h₁ h₂ = biprod.desc (f ≫ h₁) (g ≫ h₂) := by
  apply biprod.hom_ext' <;> simp

/-- Pushout along `f₁ ⊞ f₂` commutes with `directSum` up to canonical isomorphism in `AbSES`. -/
noncomputable def pushout_biprod_map_directSum (f₁ : A₁ ⟶ A₁') (f₂ : A₂ ⟶ A₂')
    (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    pushout (biprod.map f₁ f₂) (directSum E F) ≅
      directSum (pushout f₁ E) (pushout f₂ F) :=
  pushoutCharacterisationIso
    ((directSumMiddleIso E F).hom ≫
      biprod.map (pushoutInr f₁ E) (pushoutInr f₂ F) ≫
      (directSumMiddleIso (pushout f₁ E) (pushout f₂ F)).inv)
    (by
      rw [← cancel_mono (directSumMiddleIso (pushout f₁ E) (pushout f₂ F)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [directSum_inclusion_comp_middleIso, ← Category.assoc,
        directSum_inclusion_comp_middleIso, ← biprod_map_comp_map, pushoutInr_inclusion,
        pushoutInr_inclusion, biprod_map_comp_map])
    (by
      rw [← cancel_epi (directSumMiddleIso E F).inv]
      simp only [Category.assoc]
      rw [directSumMiddleIso_inv_comp_projection, ← Category.assoc, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp,
        directSumMiddleIso_inv_comp_projection, ← biprod_map_comp_map, pushoutInr_projection,
        pushoutInr_projection])

/-- Pullback along `g₁ ⊞ g₂` commutes with `directSum` up to canonical isomorphism in `AbSES`. -/
noncomputable def pullback_biprod_map_directSum (g₁ : B₁' ⟶ B₁) (g₂ : B₂' ⟶ B₂)
    (E : AbSES B₁ A₁) (F : AbSES B₂ A₂) :
    pullback (biprod.map g₁ g₂) (directSum E F) ≅
      directSum (pullback g₁ E) (pullback g₂ F) :=
  (pullbackCharacterisationIso
    ((directSumMiddleIso (pullback g₁ E) (pullback g₂ F)).hom ≫
      biprod.map (pullbackFst g₁ E) (pullbackFst g₂ F) ≫
      (directSumMiddleIso E F).inv)
    (by
      rw [← cancel_mono (directSumMiddleIso E F).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [directSum_inclusion_comp_middleIso, ← Category.assoc,
        directSum_inclusion_comp_middleIso, ← biprod_map_comp_map, pullbackFst_inclusion,
        pullbackFst_inclusion])
    (by
      rw [← cancel_epi (directSumMiddleIso (pullback g₁ E) (pullback g₂ F)).inv]
      simp only [Category.assoc]
      rw [directSumMiddleIso_inv_comp_projection, ← Category.assoc, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp,
        ← Category.assoc (directSumMiddleIso (pullback g₁ E) (pullback g₂ F)).inv,
        directSumMiddleIso_inv_comp_projection, ← biprod_map_comp_map, pullbackFst_projection,
        pullbackFst_projection, biprod_map_comp_map])).symm

/-- The direct sum of two trivial short exact sequences is canonically isomorphic to the trivial
short exact sequence of the direct sums. -/
noncomputable def directSum_trivial_iso (B₁ A₁ B₂ A₂ : AddCommGrpCat.{u}) :
    directSum (AbSES.trivial B₁ A₁) (AbSES.trivial B₂ A₂) ≅
      AbSES.trivial (B₁ ⊞ B₂) (A₁ ⊞ A₂) :=
  ({ hom :=
       (directSumMiddleIso (AbSES.trivial B₁ A₁) (AbSES.trivial B₂ A₂)).hom ≫
         biprod.lift
           (biprod.map ((trivialMiddleIso B₁ A₁).hom ≫ biprod.fst)
             ((trivialMiddleIso B₂ A₂).hom ≫ biprod.fst))
           (biprod.map ((trivialMiddleIso B₁ A₁).hom ≫ biprod.snd)
             ((trivialMiddleIso B₂ A₂).hom ≫ biprod.snd)) ≫
         (trivialMiddleIso (B₁ ⊞ B₂) (A₁ ⊞ A₂)).inv
     comm_left := by
       rw [← cancel_mono (trivialMiddleIso (B₁ ⊞ B₂) (A₁ ⊞ A₂)).hom]
       simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
         trivial_inclusion_comp_middleIso]
       rw [← Category.assoc, directSum_inclusion_comp_middleIso]
       apply biprod.hom_ext
       · simp only [Category.assoc, biprod.lift_fst, ← biprod_map_comp_map,
           trivial_inclusion_comp_middleIso_assoc, biprod.inl_fst, biprod_map_id]
       · simp only [Category.assoc, biprod.lift_snd, ← biprod_map_comp_map,
           trivial_inclusion_comp_middleIso_assoc, biprod.inl_snd, biprod_map_zero]
     comm_right := by
       rw [← cancel_epi (directSumMiddleIso (AbSES.trivial B₁ A₁) (AbSES.trivial B₂ A₂)).inv]
       simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
       rw [directSumMiddleIso_inv_comp_projection]
       simp only [Category.assoc, trivialMiddleIso_inv_comp_projection, biprod.lift_snd]
       have hp1 : (trivialMiddleIso B₁ A₁).hom ≫ biprod.snd =
           (AbSES.trivial B₁ A₁).projection := by
         rw [← trivialMiddleIso_inv_comp_projection, Iso.hom_inv_id_assoc]
       have hp2 : (trivialMiddleIso B₂ A₂).hom ≫ biprod.snd =
           (AbSES.trivial B₂ A₂).projection := by
         rw [← trivialMiddleIso_inv_comp_projection, Iso.hom_inv_id_assoc]
       rw [hp1, hp2] } :
    PathData (directSum (AbSES.trivial B₁ A₁) (AbSES.trivial B₂ A₂))
      (AbSES.trivial (B₁ ⊞ B₂) (A₁ ⊞ A₂))).toPathDataIso.toCatIso

theorem pushoutExt1_biprod_map_directSum (f₁ : A₁ ⟶ A₁') (f₂ : A₂ ⟶ A₂')
    (x : Ext1 B₁ A₁) (y : Ext1 B₂ A₂) :
    pushoutExt1 (biprod.map f₁ f₂) (directSumExt1 x y) =
      directSumExt1 (pushoutExt1 f₁ x) (pushoutExt1 f₂ y) := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  obtain ⟨F, rfl⟩ := Ext1.exists_rep y
  exact Ext1.mk_eq_mk_iff.mpr ⟨(pushout_biprod_map_directSum f₁ f₂ E F).hom⟩

theorem pullbackExt1_biprod_map_directSum (g₁ : B₁' ⟶ B₁) (g₂ : B₂' ⟶ B₂)
    (x : Ext1 B₁ A₁) (y : Ext1 B₂ A₂) :
    pullbackExt1 (biprod.map g₁ g₂) (directSumExt1 x y) =
      directSumExt1 (pullbackExt1 g₁ x) (pullbackExt1 g₂ y) := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  obtain ⟨F, rfl⟩ := Ext1.exists_rep y
  exact Ext1.mk_eq_mk_iff.mpr ⟨(pullback_biprod_map_directSum g₁ g₂ E F).hom⟩

theorem directSumExt1_pt (B₁ A₁ B₂ A₂ : AddCommGrpCat.{u}) :
    directSumExt1 (Ext1.pt B₁ A₁) (Ext1.pt B₂ A₂) = Ext1.pt (B₁ ⊞ B₂) (A₁ ⊞ A₂) :=
  Ext1.mk_eq_mk_iff.mpr ⟨(directSum_trivial_iso B₁ A₁ B₂ A₂).hom⟩

private theorem codiagonal_natural (α : A ⟶ A₁) :
    biprod.map α α ≫ codiagonal A₁ = codiagonal A ≫ α := by
  apply biprod.hom_ext' <;> simp [codiagonal]

private theorem diagonal_natural (β : B₁ ⟶ B) :
    diagonal B₁ ≫ biprod.map β β = β ≫ diagonal B := by
  apply biprod.hom_ext <;> simp [diagonal]

private theorem biprod_map_comp_map_assoc {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : AddCommGrpCat.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : Y₁ ⟶ Z₁) (g₁ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) {W : AddCommGrpCat.{u}}
    (h : Z₁ ⊞ Z₂ ⟶ W) :
    biprod.map f₁ g₁ ≫ biprod.map f₂ g₂ ≫ h = biprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) ≫ h := by
  rw [← Category.assoc]
  congr 1
  apply biprod.hom_ext <;> simp

/-- Left unit isomorphism `(AbSES.trivial B A) + E ≅ E` in the groupoid `AbSES B A`,
witnessing the left unit law of the H-space structure on `AbSES B A`. -/
noncomputable def absesBaerSumZeroLeftIso (E : AbSES B A) :
    absesBaerSum (AbSES.trivial B A) E ≅ E := by
  let ψ : (directSum (AbSES.trivial B A) E).middle ⟶ E.middle :=
    (directSumMiddleIso (AbSES.trivial B A) E).hom ≫
      biprod.desc (((trivialMiddleIso B A).hom ≫ biprod.fst) ≫ E.inclusion) (𝟙 E.middle)
  have hleft : (directSum (AbSES.trivial B A) E).inclusion ≫ ψ = codiagonal A ≫ E.inclusion := by
    dsimp only [ψ]
    rw [← Category.assoc, directSum_inclusion_comp_middleIso]
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_map, Category.assoc, biprod.inl_desc,
        ← Category.assoc, ← Category.assoc, trivial_inclusion_comp_middleIso,
        biprod.inl_fst, Category.id_comp]
      simp [codiagonal]
    · rw [← Category.assoc, biprod.inr_map, Category.assoc, biprod.inr_desc]
      simp [codiagonal]
  have hright : ψ ≫ E.projection = (directSum (AbSES.trivial B A) E).projection ≫ biprod.snd := by
    rw [← cancel_epi (directSumMiddleIso (AbSES.trivial B A) E).inv]
    dsimp only [ψ]
    rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc, directSumMiddleIso_inv_comp_projection]
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, Category.assoc, AbSES.inclusion_comp_projection,
        Limits.comp_zero, ← Category.assoc, biprod.inl_map, Category.assoc, biprod.inl_snd]
      symm
      exact Limits.comp_zero
    · rw [← Category.assoc, biprod.inr_desc, Category.id_comp,
        ← Category.assoc, biprod.inr_map, Category.assoc, biprod.inr_snd, Category.comp_id]
  have hsq : pushout (codiagonal A) (directSum (AbSES.trivial B A) E) ≅
      pullback (biprod.snd : B ⊞ B ⟶ B) E :=
    pushoutPullbackIsoOfSquare ψ hleft hright
  exact (pullbackFunctor (diagonal B) A).mapIso hsq ≪≫
    (pullbackCompIso (diagonal B) biprod.snd E).symm ≪≫
    pullbackCongrIso (biprod.lift_snd (𝟙 B) (𝟙 B)) E ≪≫
    pullbackIdIso E

/-- Left identity for the Baer sum: `0 + x = x` in `Ext1 B A`. -/
theorem baerSum_zero_left (x : Ext1 B A) : baerSum (Ext1.pt B A) x = x := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  exact Ext1.mk_eq_mk_iff_iso.mpr ⟨absesBaerSumZeroLeftIso E⟩

/-- Commutativity isomorphism `E + F ≅ F + E` in the groupoid `AbSES B A`, witnessing the
symmetry of the H-space structure on `AbSES B A`. -/
noncomputable def absesBaerSumCommIso (E F : AbSES B A) :
    absesBaerSum E F ≅ absesBaerSum F E := by
  let βM : (directSum E F).middle ⟶ (directSum F E).middle :=
    (directSumMiddleIso E F).hom ≫
      (biprod.braiding E.middle F.middle).hom ≫
      (directSumMiddleIso F E).inv
  have hleft : (directSum E F).inclusion ≫ βM =
      (biprod.braiding A A).hom ≫ (directSum F E).inclusion := by
    rw [← cancel_mono (directSumMiddleIso F E).hom]
    dsimp only [βM]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, directSum_inclusion_comp_middleIso,
      directSum_inclusion_comp_middleIso]
    apply biprod.hom_ext <;> simp [biprod.braiding]
  have hright : βM ≫ (directSum F E).projection =
      (directSum E F).projection ≫ (biprod.braiding B B).hom := by
    rw [← cancel_epi (directSumMiddleIso E F).inv]
    dsimp only [βM]
    simp only [Category.assoc]
    rw [directSumMiddleIso_inv_comp_projection, ← Category.assoc, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc (directSumMiddleIso E F).inv, directSumMiddleIso_inv_comp_projection]
    apply biprod.hom_ext <;> simp [biprod.braiding]
  have hsq : pushout (biprod.braiding A A).hom (directSum E F) ≅
      pullback (biprod.braiding B B).hom (directSum F E) :=
    pushoutPullbackIsoOfSquare βM hleft hright
  have hcod : (biprod.braiding A A).hom ≫ codiagonal A = codiagonal A := by
    apply biprod.hom_ext' <;> simp [codiagonal]
  have hdiag : diagonal B ≫ (biprod.braiding B B).hom = diagonal B := by
    apply biprod.hom_ext <;> simp [diagonal]
  exact (pullbackFunctor (diagonal B) A).mapIso
    (pushoutCongrIso hcod.symm (directSum E F) ≪≫
      pushoutCompIso (biprod.braiding A A).hom (codiagonal A) (directSum E F) ≪≫
      (pushoutFunctor (B ⊞ B) (codiagonal A)).mapIso hsq ≪≫
      pushoutPullbackIso (codiagonal A) (biprod.braiding B B).hom (directSum F E)) ≪≫
    (pullbackCompIso (diagonal B) (biprod.braiding B B).hom
      (pushout (codiagonal A) (directSum F E))).symm ≪≫
    pullbackCongrIso hdiag (pushout (codiagonal A) (directSum F E))

/-- Commutativity of the Baer sum: `x + y = y + x` in `Ext1 B A`. -/
theorem baerSum_comm (x y : Ext1 B A) : baerSum x y = baerSum y x := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  obtain ⟨F, rfl⟩ := Ext1.exists_rep y
  exact Ext1.mk_eq_mk_iff_iso.mpr ⟨absesBaerSumCommIso E F⟩

/-- Right unit isomorphism `E + (AbSES.trivial B A) ≅ E` in the groupoid `AbSES B A`,
witnessing the right unit law of the H-space structure on `AbSES B A`. -/
noncomputable def absesBaerSumZeroRightIso (E : AbSES B A) :
    absesBaerSum E (AbSES.trivial B A) ≅ E :=
  absesBaerSumCommIso E (AbSES.trivial B A) ≪≫ absesBaerSumZeroLeftIso E

/-- Right identity for the Baer sum: `x + 0 = x` in `Ext1 B A`. -/
theorem baerSum_zero_right (x : Ext1 B A) : baerSum x (Ext1.pt B A) = x :=
  (baerSum_comm x (Ext1.pt B A)).trans (baerSum_zero_left x)

/-- Associativity isomorphism `(E + F) + G ≅ E + (F + G)` in the groupoid `AbSES B A`,
witnessing the associativity law of the symmetric monoidal groupoid structure on `AbSES B A`. -/
noncomputable def absesBaerSumAssocIso (E F G : AbSES B A) :
    absesBaerSum (absesBaerSum E F) G ≅ absesBaerSum E (absesBaerSum F G) := by
  have hmap_comp : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : AddCommGrpCat.{u}}
      (f₁ : X₁ ⟶ Y₁) (f₂ : Y₁ ⟶ Z₁) (g₁ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂),
      biprod.map f₁ g₁ ≫ biprod.map f₂ g₂ = biprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) := by
    intro _ _ _ _ _ _ f₁ f₂ g₁ g₂
    apply biprod.hom_ext <;> simp
  have hmap_comp_assoc : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W : AddCommGrpCat.{u}}
      (f₁ : X₁ ⟶ Y₁) (f₂ : Y₁ ⟶ Z₁) (g₁ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) (h : Z₁ ⊞ Z₂ ⟶ W),
      biprod.map f₁ g₁ ≫ biprod.map f₂ g₂ ≫ h = biprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) ≫ h := by
    intro _ _ _ _ _ _ _ f₁ f₂ g₁ g₂ h
    rw [← Category.assoc, hmap_comp]
  have hmap_id : ∀ (X Y : AddCommGrpCat.{u}), biprod.map (𝟙 X) (𝟙 Y) = 𝟙 (X ⊞ Y) := by
    intro X Y
    apply biprod.hom_ext <;> simp
  let αM : (directSum (directSum E F) G).middle ⟶ (directSum E (directSum F G)).middle :=
    (directSumMiddleIso (directSum E F) G).hom ≫
      biprod.map (directSumMiddleIso E F).hom (𝟙 G.middle) ≫
      (biprod.associator E.middle F.middle G.middle).hom ≫
      biprod.map (𝟙 E.middle) (directSumMiddleIso F G).inv ≫
      (directSumMiddleIso E (directSum F G)).inv
  have hleft : (directSum (directSum E F) G).inclusion ≫ αM =
      (biprod.associator A A A).hom ≫ (directSum E (directSum F G)).inclusion := by
    rw [← cancel_mono (directSumMiddleIso E (directSum F G)).hom,
      ← cancel_mono (biprod.map (𝟙 E.middle) (directSumMiddleIso F G).hom)]
    dsimp only [αM]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, directSum_inclusion_comp_middleIso,
      hmap_comp_assoc, directSum_inclusion_comp_middleIso, Category.comp_id,
      ← Category.assoc, hmap_comp, Category.id_comp, Iso.inv_hom_id,
      hmap_id, Category.comp_id, directSum_inclusion_comp_middleIso_assoc,
      hmap_comp, directSum_inclusion_comp_middleIso, Category.comp_id]
    apply biprod.hom_ext
    · simp [biprod.associator]
    · apply biprod.hom_ext <;> simp [biprod.associator]
  have hright : αM ≫ (directSum E (directSum F G)).projection =
      (directSum (directSum E F) G).projection ≫ (biprod.associator B B B).hom := by
    rw [← cancel_epi (directSumMiddleIso (directSum E F) G).inv,
      ← cancel_epi (biprod.map (directSumMiddleIso E F).inv (𝟙 G.middle))]
    dsimp only [αM]
    simp only [Category.assoc]
    rw [directSumMiddleIso_inv_comp_projection, directSumMiddleIso_inv_comp_projection_assoc,
      Iso.inv_hom_id_assoc, hmap_comp_assoc, Iso.inv_hom_id, Category.id_comp,
      hmap_id, Category.id_comp, hmap_comp, Category.id_comp,
      directSumMiddleIso_inv_comp_projection, hmap_comp_assoc,
      directSumMiddleIso_inv_comp_projection, Category.id_comp]
    apply biprod.hom_ext
    · simp [biprod.associator]
    · apply biprod.hom_ext <;> simp [biprod.associator]
  have hassocSq :
      pushout (biprod.associator A A A).hom (directSum (directSum E F) G) ≅
        pullback (biprod.associator B B B).hom (directSum E (directSum F G)) :=
    pushoutPullbackIsoOfSquare αM hleft hright
  have hcod : (biprod.associator A A A).hom ≫
      (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A) =
      biprod.map (codiagonal A) (𝟙 A) ≫ codiagonal A := by
    have h1 : biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A =
        biprod.desc (𝟙 A) (codiagonal A) := by
      apply biprod.hom_ext' <;> simp [codiagonal]
    have h2 : biprod.map (codiagonal A) (𝟙 A) ≫ codiagonal A =
        biprod.desc (codiagonal A) (𝟙 A) := by
      apply biprod.hom_ext' <;> simp [codiagonal]
    rw [h1, h2]
    dsimp only [biprod.associator]
    rw [biprod.lift_desc]
    simp only [codiagonal, biprod.lift_desc, Category.comp_id]
    apply biprod.hom_ext'
    · apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
    · simp [Preadditive.comp_add]
  have hdiag : (diagonal B ≫ biprod.map (diagonal B) (𝟙 B)) ≫
      (biprod.associator B B B).hom =
      diagonal B ≫ biprod.map (𝟙 B) (diagonal B) := by
    apply biprod.hom_ext
    · simp [diagonal, biprod.associator]
    · apply biprod.hom_ext <;> simp [diagonal, biprod.associator]
  let gIso : G ≅ pullback (𝟙 B) (pushout (𝟙 A) G) :=
    (pullbackIdIso G).symm ≪≫ (pullbackFunctor (𝟙 B) A).mapIso (pushoutIdIso G).symm
  let hlhsDir :
      directSum (absesBaerSum E F) G ≅
        pullback (biprod.map (diagonal B) (𝟙 B))
          (pushout (biprod.map (codiagonal A) (𝟙 A)) (directSum (directSum E F) G)) :=
    (directSumMap (𝟙 (absesBaerSum E F)) gIso.hom).toCatIso ≪≫
      (pullback_biprod_map_directSum (diagonal B) (𝟙 B)
        (pushout (codiagonal A) (directSum E F)) (pushout (𝟙 A) G)).symm ≪≫
      (pullbackFunctor (biprod.map (diagonal B) (𝟙 B)) (A ⊞ A)).mapIso
        (pushout_biprod_map_directSum (codiagonal A) (𝟙 A) (directSum E F) G).symm
  let hlhsIso :
      absesBaerSum (absesBaerSum E F) G ≅
        pullback (diagonal B ≫ biprod.map (diagonal B) (𝟙 B))
          (pushout (biprod.map (codiagonal A) (𝟙 A) ≫ codiagonal A)
            (directSum (directSum E F) G)) :=
    (pullbackFunctor (diagonal B) A).mapIso
      ((pushoutFunctor (B ⊞ B) (codiagonal A)).mapIso hlhsDir ≪≫
        pushoutPullbackIso (codiagonal A) (biprod.map (diagonal B) (𝟙 B))
          (pushout (biprod.map (codiagonal A) (𝟙 A)) (directSum (directSum E F) G))) ≪≫
      (pullbackCompIso (diagonal B) (biprod.map (diagonal B) (𝟙 B))
        (pushout (codiagonal A)
          (pushout (biprod.map (codiagonal A) (𝟙 A)) (directSum (directSum E F) G)))).symm ≪≫
      (pullbackFunctor (diagonal B ≫ biprod.map (diagonal B) (𝟙 B)) A).mapIso
        (pushoutCompIso (biprod.map (codiagonal A) (𝟙 A)) (codiagonal A)
          (directSum (directSum E F) G)).symm
  let eIso : E ≅ pullback (𝟙 B) (pushout (𝟙 A) E) :=
    (pullbackIdIso E).symm ≪≫ (pullbackFunctor (𝟙 B) A).mapIso (pushoutIdIso E).symm
  let hrhsDir :
      directSum E (absesBaerSum F G) ≅
        pullback (biprod.map (𝟙 B) (diagonal B))
          (pushout (biprod.map (𝟙 A) (codiagonal A)) (directSum E (directSum F G))) :=
    (directSumMap eIso.hom (𝟙 (absesBaerSum F G))).toCatIso ≪≫
      (pullback_biprod_map_directSum (𝟙 B) (diagonal B)
        (pushout (𝟙 A) E) (pushout (codiagonal A) (directSum F G))).symm ≪≫
      (pullbackFunctor (biprod.map (𝟙 B) (diagonal B)) (A ⊞ A)).mapIso
        (pushout_biprod_map_directSum (𝟙 A) (codiagonal A) E (directSum F G)).symm
  let hrhsIso :
      absesBaerSum E (absesBaerSum F G) ≅
        pullback (diagonal B ≫ biprod.map (𝟙 B) (diagonal B))
          (pushout (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A)
            (directSum E (directSum F G))) :=
    (pullbackFunctor (diagonal B) A).mapIso
      ((pushoutFunctor (B ⊞ B) (codiagonal A)).mapIso hrhsDir ≪≫
        pushoutPullbackIso (codiagonal A) (biprod.map (𝟙 B) (diagonal B))
          (pushout (biprod.map (𝟙 A) (codiagonal A)) (directSum E (directSum F G)))) ≪≫
      (pullbackCompIso (diagonal B) (biprod.map (𝟙 B) (diagonal B))
        (pushout (codiagonal A)
          (pushout (biprod.map (𝟙 A) (codiagonal A)) (directSum E (directSum F G))))).symm ≪≫
      (pullbackFunctor (diagonal B ≫ biprod.map (𝟙 B) (diagonal B)) A).mapIso
        (pushoutCompIso (biprod.map (𝟙 A) (codiagonal A)) (codiagonal A)
          (directSum E (directSum F G))).symm
  let hmidIso :
      pullback (diagonal B ≫ biprod.map (diagonal B) (𝟙 B))
        (pushout (biprod.map (codiagonal A) (𝟙 A) ≫ codiagonal A)
          (directSum (directSum E F) G)) ≅
      pullback (diagonal B ≫ biprod.map (𝟙 B) (diagonal B))
        (pushout (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A)
          (directSum E (directSum F G))) :=
    (pullbackFunctor (diagonal B ≫ biprod.map (diagonal B) (𝟙 B)) A).mapIso
      (pushoutCongrIso hcod.symm (directSum (directSum E F) G) ≪≫
        pushoutCompIso (biprod.associator A A A).hom
          (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A)
          (directSum (directSum E F) G) ≪≫
        (pushoutFunctor ((B ⊞ B) ⊞ B)
          (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A)).mapIso hassocSq ≪≫
        pushoutPullbackIso (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A)
          (biprod.associator B B B).hom (directSum E (directSum F G))) ≪≫
      (pullbackCompIso (diagonal B ≫ biprod.map (diagonal B) (𝟙 B))
        (biprod.associator B B B).hom
        (pushout (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A)
          (directSum E (directSum F G)))).symm ≪≫
      pullbackCongrIso hdiag
        (pushout (biprod.map (𝟙 A) (codiagonal A) ≫ codiagonal A)
          (directSum E (directSum F G)))
  exact hlhsIso ≪≫ hmidIso ≪≫ hrhsIso.symm

/-- Associativity of the Baer sum: `(x + y) + z = x + (y + z)` in `Ext1 B A`. -/
theorem baerSum_assoc (x y z : Ext1 B A) :
    baerSum (baerSum x y) z = baerSum x (baerSum y z) := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  obtain ⟨F, rfl⟩ := Ext1.exists_rep y
  obtain ⟨G, rfl⟩ := Ext1.exists_rep z
  exact Ext1.mk_eq_mk_iff_iso.mpr ⟨absesBaerSumAssocIso E F G⟩

/-- Left inverse isomorphism `(-𝟙 A)_* E + E ≅ AbSES.trivial B A` in the groupoid `AbSES B A`,
witnessing additive inverses for the H-space structure on `AbSES B A`. -/
noncomputable def absesBaerSumNegLeftIso (E : AbSES B A) :
    absesBaerSum (pushout (-𝟙 A) E) E ≅ AbSES.trivial B A := by
  let P := pushout (codiagonal A) (directSum (pushout (-𝟙 A) E) E)
  let δ : E.middle ⟶ (directSum (pushout (-𝟙 A) E) E).middle :=
    biprod.lift (pushoutInr (-𝟙 A) E) (𝟙 E.middle) ≫
      (directSumMiddleIso (pushout (-𝟙 A) E) E).inv
  let γ : E.middle ⟶ P.middle :=
    δ ≫ pushoutInr (codiagonal A) (directSum (pushout (-𝟙 A) E) E)
  have hγ_incl : E.inclusion ≫ γ = 0 := by
    have h1 : E.inclusion ≫ δ =
        biprod.lift (-𝟙 A) (𝟙 A) ≫ (directSum (pushout (-𝟙 A) E) E).inclusion := by
      rw [← cancel_mono (directSumMiddleIso (pushout (-𝟙 A) E) E).hom]
      dsimp only [δ]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [directSum_inclusion_comp_middleIso]
      apply biprod.hom_ext
      · simp [pushoutInr_inclusion]
      · simp
    calc
      E.inclusion ≫ γ
          = (E.inclusion ≫ δ) ≫
              pushoutInr (codiagonal A) (directSum (pushout (-𝟙 A) E) E) := by
              dsimp only [γ]
              rw [← Category.assoc]
      _ = biprod.lift (-𝟙 A) (𝟙 A) ≫ (directSum (pushout (-𝟙 A) E) E).inclusion ≫
            pushoutInr (codiagonal A) (directSum (pushout (-𝟙 A) E) E) := by
            rw [h1, Category.assoc]
      _ = (biprod.lift (-𝟙 A) (𝟙 A) ≫ codiagonal A) ≫ P.inclusion := by
            rw [pushoutInr_inclusion, Category.assoc]
      _ = 0 := by
            have h0 : biprod.lift (-𝟙 A) (𝟙 A) ≫ codiagonal A = 0 := by
              simp [codiagonal]
            rw [h0, Limits.zero_comp]
  have hγ_proj : γ ≫ P.projection = E.projection ≫ diagonal B := by
    calc
      γ ≫ P.projection
          = δ ≫ (directSum (pushout (-𝟙 A) E) E).projection := by
              dsimp only [γ]
              rw [Category.assoc, pushoutInr_projection]
      _ = E.projection ≫ diagonal B := by
            dsimp only [δ]
            rw [Category.assoc, directSumMiddleIso_inv_comp_projection]
            apply biprod.hom_ext
            · simp [diagonal, pushoutInr_projection]
            · simp [diagonal]
  let s₀ : B ⟶ P.middle :=
    E.isColimitCokernelCofork.desc (CokernelCofork.ofπ γ hγ_incl)
  have hs₀ : E.projection ≫ s₀ = γ :=
    E.isColimitCokernelCofork.fac (CokernelCofork.ofπ γ hγ_incl) WalkingParallelPair.one
  have hs₀_proj : s₀ ≫ P.projection = diagonal B := by
    have : Epi E.projection := E.epi_projection
    rw [← cancel_epi E.projection, ← Category.assoc, hs₀, hγ_proj]
  let s : B ⟶ (absesBaerSum (pushout (-𝟙 A) E) E).middle :=
    pullbackLift s₀ (𝟙 B) (by rw [hs₀_proj, Category.id_comp])
  have hs : s ≫ (absesBaerSum (pushout (-𝟙 A) E) E).projection = 𝟙 B :=
    pullbackLift_projection _ _ _
  exact
    ({ hom :=
         (trivialMiddleIso B A).hom ≫
           biprod.desc (absesBaerSum (pushout (-𝟙 A) E) E).inclusion s
       comm_left := by
         rw [← Category.assoc, trivial_inclusion_comp_middleIso, biprod.inl_desc]
       comm_right := by
         rw [← cancel_epi (trivialMiddleIso B A).inv]
         rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
           trivialMiddleIso_inv_comp_projection]
         apply biprod.hom_ext' <;> simp [hs] } :
      PathData (AbSES.trivial B A) (absesBaerSum (pushout (-𝟙 A) E) E)).toPathDataIso.inv.toCatIso

/-- Left additive inverse for the Baer sum: `(-𝟙 A)_* x + x = 0` in `Ext1 B A`. -/
theorem baerSum_neg_left (x : Ext1 B A) :
    baerSum (pushoutExt1 (-𝟙 A) x) x = Ext1.pt B A := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  exact Ext1.mk_eq_mk_iff_iso.mpr ⟨absesBaerSumNegLeftIso E⟩

/-- Scalar multiplication by `ℕ` on `Ext1 B A` via iterated Baer sum. -/
noncomputable def ext1Nsmul (B A : AddCommGrpCat.{u}) : ℕ → Ext1 B A → Ext1 B A
  | 0, _ => Ext1.pt B A
  | n + 1, x => baerSum (ext1Nsmul B A n x) x

/-- Scalar multiplication by `ℤ` on `Ext1 B A` via iterated Baer sum and negation. -/
noncomputable def ext1Zsmul (B A : AddCommGrpCat.{u}) : ℤ → Ext1 B A → Ext1 B A
  | Int.ofNat n, x => ext1Nsmul B A n x
  | Int.negSucc n, x => pushoutExt1 (-𝟙 A) (ext1Nsmul B A (n + 1) x)

/-- The abelian group structure on `Ext1 B A` given by the Baer sum. -/
noncomputable instance instAddCommGroupExt1 (B A : AddCommGrpCat.{u}) :
    AddCommGroup (Ext1 B A) where
  zero := Ext1.pt B A
  add := baerSum
  neg := pushoutExt1 (-𝟙 A)
  sub x y := baerSum x (pushoutExt1 (-𝟙 A) y)
  nsmul := ext1Nsmul B A
  zsmul := ext1Zsmul B A
  add_assoc := baerSum_assoc
  zero_add := baerSum_zero_left
  add_zero := baerSum_zero_right
  neg_add_cancel := baerSum_neg_left
  add_comm := baerSum_comm
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

@[simp]
theorem Ext1.zero_eq_pt (B A : AddCommGrpCat.{u}) :
    (0 : Ext1 B A) = Ext1.pt B A :=
  rfl

@[simp]
theorem Ext1.add_eq_baerSum {B A : AddCommGrpCat.{u}} (x y : Ext1 B A) :
    x + y = baerSum x y :=
  rfl

@[simp]
theorem Ext1.neg_eq_pushout {B A : AddCommGrpCat.{u}} (x : Ext1 B A) :
    -x = pushoutExt1 (-𝟙 A) x :=
  rfl

end BaerSumExt1

section HomomorphismsAndFunctor

variable {B' B A A' : AddCommGrpCat.{u}}

/-- Pushout along `α : A ⟶ A'` as a group homomorphism `Ext1 B A →+ Ext1 B A'`. -/
noncomputable def pushoutExt1AddMonoidHom (B : AddCommGrpCat.{u}) (α : A ⟶ A') :
    Ext1 B A →+ Ext1 B A' where
  toFun := pushoutExt1 α
  map_zero' := pushoutExt1_pt α
  map_add' x y := by
    rw [Ext1.add_eq_baerSum, Ext1.add_eq_baerSum,
      baerSum_eq_pullback_pushout_directSum, baerSum_eq_pullback_pushout_directSum]
    calc
      pushoutExt1 α
          (pullbackExt1 (diagonal B) (pushoutExt1 (codiagonal A) (directSumExt1 x y)))
          = pullbackExt1 (diagonal B)
              (pushoutExt1 α (pushoutExt1 (codiagonal A) (directSumExt1 x y))) :=
              pushoutExt1_pullbackExt1 α (diagonal B) _
      _ = pullbackExt1 (diagonal B)
            (pushoutExt1 (codiagonal A ≫ α) (directSumExt1 x y)) := by
            rw [← pushoutExt1_comp]
      _ = pullbackExt1 (diagonal B)
            (pushoutExt1 (biprod.map α α ≫ codiagonal A') (directSumExt1 x y)) := by
            rw [← codiagonal_natural]
      _ = pullbackExt1 (diagonal B)
            (pushoutExt1 (codiagonal A') (pushoutExt1 (biprod.map α α) (directSumExt1 x y))) := by
            rw [pushoutExt1_comp]
      _ = pullbackExt1 (diagonal B)
            (pushoutExt1 (codiagonal A')
              (directSumExt1 (pushoutExt1 α x) (pushoutExt1 α y))) := by
            rw [pushoutExt1_biprod_map_directSum]

@[simp]
theorem pushoutExt1AddMonoidHom_apply (B : AddCommGrpCat.{u}) (α : A ⟶ A') (x : Ext1 B A) :
    pushoutExt1AddMonoidHom B α x = pushoutExt1 α x :=
  rfl

/-- Pullback along `β : B' ⟶ B` as a group homomorphism `Ext1 B A →+ Ext1 B' A`. -/
noncomputable def pullbackExt1AddMonoidHom (β : B' ⟶ B) (A : AddCommGrpCat.{u}) :
    Ext1 B A →+ Ext1 B' A where
  toFun := pullbackExt1 β
  map_zero' := pullbackExt1_pt β
  map_add' x y := by
    rw [Ext1.add_eq_baerSum, Ext1.add_eq_baerSum,
      baerSum_eq_pullback_pushout_directSum, baerSum_eq_pullback_pushout_directSum]
    calc
      pullbackExt1 β
          (pullbackExt1 (diagonal B) (pushoutExt1 (codiagonal A) (directSumExt1 x y)))
          = pullbackExt1 (β ≫ diagonal B)
              (pushoutExt1 (codiagonal A) (directSumExt1 x y)) := by
              rw [← pullbackExt1_comp]
      _ = pullbackExt1 (diagonal B' ≫ biprod.map β β)
            (pushoutExt1 (codiagonal A) (directSumExt1 x y)) := by
            rw [← diagonal_natural]
      _ = pullbackExt1 (diagonal B')
            (pullbackExt1 (biprod.map β β) (pushoutExt1 (codiagonal A) (directSumExt1 x y))) := by
            rw [pullbackExt1_comp]
      _ = pullbackExt1 (diagonal B')
            (pushoutExt1 (codiagonal A)
              (pullbackExt1 (biprod.map β β) (directSumExt1 x y))) := by
            rw [← pushoutExt1_pullbackExt1]
      _ = pullbackExt1 (diagonal B')
            (pushoutExt1 (codiagonal A)
              (directSumExt1 (pullbackExt1 β x) (pullbackExt1 β y))) := by
            rw [pullbackExt1_biprod_map_directSum]

@[simp]
theorem pullbackExt1AddMonoidHom_apply (β : B' ⟶ B) (A : AddCommGrpCat.{u}) (x : Ext1 B A) :
    pullbackExt1AddMonoidHom β A x = pullbackExt1 β x :=
  rfl

/-- Pushout on `Ext1` is additive in the homomorphism argument:
`(φ₁ + φ₂)_* x = (φ₁)_* x + (φ₂)_* x`. -/
theorem pushoutExt1_add (φ₁ φ₂ : A ⟶ A') (x : Ext1 B A) :
    pushoutExt1 (φ₁ + φ₂) x = pushoutExt1 φ₁ x + pushoutExt1 φ₂ x := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  let δE : E.middle ⟶ (directSum E E).middle :=
    biprod.lift (𝟙 E.middle) (𝟙 E.middle) ≫ (directSumMiddleIso E E).inv
  have hleft : E.inclusion ≫ δE = diagonal A ≫ (directSum E E).inclusion := by
    rw [← cancel_mono (directSumMiddleIso E E).hom]
    dsimp only [δE]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, directSum_inclusion_comp_middleIso]
    apply biprod.hom_ext <;> simp [diagonal]
  have hright : δE ≫ (directSum E E).projection = E.projection ≫ diagonal B := by
    dsimp only [δE]
    rw [Category.assoc, directSumMiddleIso_inv_comp_projection]
    apply biprod.hom_ext <;> simp [diagonal]
  have hdiagEq : pushoutExt1 (diagonal A) (Ext1.mk E) =
      pullbackExt1 (diagonal B) (directSumExt1 (Ext1.mk E) (Ext1.mk E)) :=
    pushoutExt1_eq_pullbackExt1_of_square δE hleft hright
  have hsum : φ₁ + φ₂ = diagonal A ≫ biprod.map φ₁ φ₂ ≫ codiagonal A' := by
    rw [diagonal, codiagonal, ← Category.assoc, biprod_lift_map, Category.id_comp, Category.id_comp,
      biprod_lift_desc, Category.comp_id, Category.comp_id]
  calc
    pushoutExt1 (φ₁ + φ₂) (Ext1.mk E)
        = pushoutExt1 (diagonal A ≫ biprod.map φ₁ φ₂ ≫ codiagonal A') (Ext1.mk E) := by
            rw [hsum]
    _ = pushoutExt1 (codiagonal A')
          (pushoutExt1 (biprod.map φ₁ φ₂) (pushoutExt1 (diagonal A) (Ext1.mk E))) := by
          rw [pushoutExt1_comp, pushoutExt1_comp]
    _ = pushoutExt1 (codiagonal A')
          (pushoutExt1 (biprod.map φ₁ φ₂)
            (pullbackExt1 (diagonal B) (directSumExt1 (Ext1.mk E) (Ext1.mk E)))) := by
          rw [hdiagEq]
    _ = pullbackExt1 (diagonal B)
          (pushoutExt1 (codiagonal A')
            (pushoutExt1 (biprod.map φ₁ φ₂) (directSumExt1 (Ext1.mk E) (Ext1.mk E)))) := by
          rw [pushoutExt1_pullbackExt1, pushoutExt1_pullbackExt1]
    _ = pullbackExt1 (diagonal B)
          (pushoutExt1 (codiagonal A')
            (directSumExt1 (pushoutExt1 φ₁ (Ext1.mk E)) (pushoutExt1 φ₂ (Ext1.mk E)))) := by
          rw [pushoutExt1_biprod_map_directSum]
    _ = pushoutExt1 φ₁ (Ext1.mk E) + pushoutExt1 φ₂ (Ext1.mk E) := by
          rw [Ext1.add_eq_baerSum, baerSum_eq_pullback_pushout_directSum]

/-- Pullback on `Ext1` is additive in the homomorphism argument:
`(g₁ + g₂)^* x = g₁^* x + g₂^* x`. -/
theorem pullbackExt1_add (g₁ g₂ : B' ⟶ B) (x : Ext1 B A) :
    pullbackExt1 (g₁ + g₂) x = pullbackExt1 g₁ x + pullbackExt1 g₂ x := by
  obtain ⟨E, rfl⟩ := Ext1.exists_rep x
  let σE : (directSum E E).middle ⟶ E.middle :=
    (directSumMiddleIso E E).hom ≫ biprod.desc (𝟙 E.middle) (𝟙 E.middle)
  have hleft : (directSum E E).inclusion ≫ σE = codiagonal A ≫ E.inclusion := by
    dsimp only [σE]
    rw [← Category.assoc, directSum_inclusion_comp_middleIso]
    apply biprod.hom_ext' <;> simp [codiagonal]
  have hright : σE ≫ E.projection = (directSum E E).projection ≫ codiagonal B := by
    rw [← cancel_epi (directSumMiddleIso E E).inv]
    dsimp only [σE]
    rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc, directSumMiddleIso_inv_comp_projection]
    apply biprod.hom_ext' <;> simp [codiagonal]
  have hcodEq : pushoutExt1 (codiagonal A) (directSumExt1 (Ext1.mk E) (Ext1.mk E)) =
      pullbackExt1 (codiagonal B) (Ext1.mk E) :=
    pushoutExt1_eq_pullbackExt1_of_square σE hleft hright
  have hsum : g₁ + g₂ = diagonal B' ≫ biprod.map g₁ g₂ ≫ codiagonal B := by
    rw [diagonal, codiagonal, ← Category.assoc, biprod_lift_map, Category.id_comp, Category.id_comp,
      biprod_lift_desc, Category.comp_id, Category.comp_id]
  calc
    pullbackExt1 (g₁ + g₂) (Ext1.mk E)
        = pullbackExt1 (diagonal B' ≫ biprod.map g₁ g₂ ≫ codiagonal B) (Ext1.mk E) := by
            rw [hsum]
    _ = pullbackExt1 (diagonal B')
          (pullbackExt1 (biprod.map g₁ g₂) (pullbackExt1 (codiagonal B) (Ext1.mk E))) := by
          rw [pullbackExt1_comp, pullbackExt1_comp]
    _ = pullbackExt1 (diagonal B')
          (pullbackExt1 (biprod.map g₁ g₂)
            (pushoutExt1 (codiagonal A) (directSumExt1 (Ext1.mk E) (Ext1.mk E)))) := by
          rw [← hcodEq]
    _ = pullbackExt1 (diagonal B')
          (pushoutExt1 (codiagonal A)
            (pullbackExt1 (biprod.map g₁ g₂) (directSumExt1 (Ext1.mk E) (Ext1.mk E)))) := by
          rw [pushoutExt1_pullbackExt1]
    _ = pullbackExt1 (diagonal B')
          (pushoutExt1 (codiagonal A)
            (directSumExt1 (pullbackExt1 g₁ (Ext1.mk E)) (pullbackExt1 g₂ (Ext1.mk E)))) := by
          rw [pullbackExt1_biprod_map_directSum]
    _ = pullbackExt1 g₁ (Ext1.mk E) + pullbackExt1 g₂ (Ext1.mk E) := by
          rw [Ext1.add_eq_baerSum, baerSum_eq_pullback_pushout_directSum]

/-- The bifunctor `Ext¹(-, -) : AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u + 1}`
valued in abelian groups. -/
noncomputable def Ext1Functor :
    AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u + 1} where
  obj B :=
    { obj := fun A ↦ AddCommGrpCat.of (Ext1 B.unop A)
      map := fun α ↦ AddCommGrpCat.ofHom (pushoutExt1AddMonoidHom B.unop α)
      map_id := fun _ ↦ AddCommGrpCat.ext fun x ↦ by simp
      map_comp := fun α₁ α₂ ↦ AddCommGrpCat.ext fun x ↦ by simp }
  map g :=
    { app := fun A ↦ AddCommGrpCat.ofHom (pullbackExt1AddMonoidHom g.unop A)
      naturality := fun _ _ α ↦ AddCommGrpCat.ext fun x ↦ by simp }
  map_id _ := NatTrans.ext (funext fun _ ↦ AddCommGrpCat.ext fun x ↦ by simp)
  map_comp g₁ g₂ := NatTrans.ext (funext fun _ ↦ AddCommGrpCat.ext fun x ↦ by simp)

end HomomorphismsAndFunctor

section ProjectiveVanishingAndTauCetiBridge

/-- An abelian group `P` is projective if and only if every class in `Ext1 P A` vanishes
(`x = 0`) for every abelian group `A`. -/
theorem projective_iff_forall_ext1_eq_zero (P : AddCommGrpCat.{u}) :
    CategoryTheory.Projective P ↔ ∀ (A : AddCommGrpCat.{u}) (x : Ext1 P A), x = 0 :=
  projective_iff_forall_ext1_eq_pt P

/-- Every extension class in `Ext1 (AddCommGrpCat.of (ULift.{u} ℤ)) A` is zero. -/
theorem ext1_ulift_int_eq_zero (A : AddCommGrpCat.{u})
    (x : Ext1 (AddCommGrpCat.of (ULift.{u} ℤ)) A) : x = 0 :=
  (projective_iff_forall_ext1_eq_zero (AddCommGrpCat.of (ULift.{u} ℤ))).mp
    instProjectiveULiftInt A x

/-- Every extension class in `Ext1 (AddCommGrpCat.of ℤ) A` is zero. -/
theorem ext1_int_eq_zero (A : AddCommGrpCat.{0}) (x : Ext1 (AddCommGrpCat.of ℤ) A) : x = 0 :=
  (projective_iff_forall_ext1_eq_zero (AddCommGrpCat.of ℤ)).mp instProjectiveInt A x

/-- Canonical additive group isomorphism identifying `Ext1 B A` with
`(TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1 B A`. -/
noncomputable def ext1AddEquivTauCetiExt1 (B A : AddCommGrpCat.{u}) :
    Ext1 B A ≃+ (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1 B A where
  toFun :=
    Quotient.lift
      (fun E ↦ TauCeti.ExactStructure.Ext1.mk (AbSES.toExactExtension E))
      (fun _ _ h ↦ by
        obtain ⟨p⟩ := h
        exact (TauCeti.ExactStructure.Ext1.mk_eq_mk_iff _ _).mpr
          ((TauCeti.ExactStructure.Extension.rel_def _ _).mpr
            ⟨p.iso.hom, p.comm_left, p.comm_right⟩))
  invFun :=
    TauCeti.ExactStructure.Ext1.lift
      (fun e ↦ Ext1.mk (AbSES.ofExactExtension e))
      (fun _ _ h ↦ by
        obtain ⟨φ, hf, hg⟩ := (TauCeti.ExactStructure.Extension.rel_def _ _).mp h
        exact Ext1.mk_eq_mk_iff_pathData.mpr ⟨⟨φ, hf, hg⟩⟩)
  left_inv x := by
    obtain ⟨E, rfl⟩ := Ext1.exists_rep x
    exact (TauCeti.ExactStructure.Ext1.lift_mk _ _ E.toExactExtension).trans
      (congrArg Ext1.mk (AbSES.ofExactExtension_toExactExtension E))
  right_inv ξ := by
    induction ξ using TauCeti.ExactStructure.Ext1.induction with
    | h e =>
      rw [TauCeti.ExactStructure.Ext1.lift_mk]
      exact congrArg TauCeti.ExactStructure.Ext1.mk (AbSES.toExactExtension_ofExactExtension e)
  map_add' x y := by
    obtain ⟨E, rfl⟩ := Ext1.exists_rep x
    obtain ⟨F, rfl⟩ := Ext1.exists_rep y
    change TauCeti.ExactStructure.Ext1.mk (absesBaerSum E F).toExactExtension =
      TauCeti.ExactStructure.Ext1.mk E.toExactExtension +
        TauCeti.ExactStructure.Ext1.mk F.toExactExtension
    rw [TauCeti.ExactStructure.Ext1.add_def, TauCeti.ExactStructure.Ext1.biprod_mk,
      TauCeti.ExactStructure.Ext1.pushout_mk, TauCeti.ExactStructure.Ext1.pullback_mk,
      TauCeti.ExactStructure.Ext1.mk_eq_mk_iff]
    have hdir :
        (directSum E F).toExactExtension.Rel (E.toExactExtension.biprod F.toExactExtension) :=
      (TauCeti.ExactStructure.Extension.rel_def _ _).mpr
        ⟨𝟙 (E.middle ⊞ F.middle), Category.comp_id _, Category.id_comp _⟩
    have hpush :
        (pushout (codiagonal A) (directSum E F)).toExactExtension.Rel
          ((E.toExactExtension.biprod F.toExactExtension).pushout (codiagonal A)) :=
      (TauCeti.ExactStructure.Extension.pushout_rel
        (pushoutInr (codiagonal A) (directSum E F))
        (pushoutInr_inclusion (codiagonal A) (directSum E F))
        (pushoutInr_projection (codiagonal A) (directSum E F))).symm.trans
        (hdir.pushout (codiagonal A))
    have hpull :
        (absesBaerSum E F).toExactExtension.Rel
          ((pushout (codiagonal A) (directSum E F)).toExactExtension.pullback (diagonal B)) :=
      TauCeti.ExactStructure.Extension.rel_pullback
        (pullbackFst (diagonal B) (pushout (codiagonal A) (directSum E F)))
        (pullbackFst_inclusion (diagonal B) (pushout (codiagonal A) (directSum E F)))
        (pullbackFst_projection (diagonal B) (pushout (codiagonal A) (directSum E F)))
    exact hpull.trans (hpush.pullback (diagonal B))

@[simp]
theorem ext1AddEquivTauCetiExt1_apply_mk {B A : AddCommGrpCat.{u}} (E : AbSES B A) :
    ext1AddEquivTauCetiExt1 B A (Ext1.mk E) =
      TauCeti.ExactStructure.Ext1.mk E.toExactExtension :=
  rfl

@[simp]
theorem ext1AddEquivTauCetiExt1_symm_apply_mk {B A : AddCommGrpCat.{u}}
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension B A) :
    (ext1AddEquivTauCetiExt1 B A).symm (TauCeti.ExactStructure.Ext1.mk e) =
      Ext1.mk (AbSES.ofExactExtension e) :=
  TauCeti.ExactStructure.Ext1.lift_mk _ _ e

end ProjectiveVanishingAndTauCetiBridge

end Papers.arxiv_2302_12678
