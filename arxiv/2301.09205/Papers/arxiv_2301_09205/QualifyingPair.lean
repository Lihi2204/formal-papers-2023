module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09205.Defs
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

import Mathlib.CategoryTheory.Limits.Preorder

/-!
# Qualifying Pairs of Functors and Kan Extensions

This module formalizes the categorical theory of qualifying pairs of functors and their
construction from left and right Kan extensions from `arXiv:2301.09205` (Sections 2, 3, and 7).

Given functors `F, G : C ⥤ D`, a comma qualifier (`CommaQualifier`) lifts morphisms
`F.obj x ⟶ G.obj y` in `D` to morphisms `x ⟶ y` in `C` naturally with respect to commutative
squares, equivalently giving a functor `Comma F G ⥤ Comma (𝟭 C) (𝟭 C)` commuting with the
forgetful projections (`commaForget`) to `C × C`. Any comma qualifier lifts natural
transformations `F' ⋙ F ⟶ G' ⋙ G` to `F' ⟶ G'` across arbitrary index categories.

We also prove the preorder comparison of pointwise left and right Kan extensions along a functor
factoring through a full functor, the transfer of left Kan extensions along a retraction into a
thin target category or an adjunction into an arbitrary target category, the strict-inequality
separation property for pointwise Kan extensions into a linear order, and sufficient attainment and
intermediate-witness criteria for qualifying pairs.

## Main declarations

- `commaForget`: forgetful functor `Comma L R ⥤ A × B` (`commaForget_def`, `commaForget_obj`,
  `commaForget_map`, `comp_commaForget_eq_iff`).
- `CommaQualifier.toCommaFunctor`, `CommaQualifier.ofCommaFunctor`,
  `CommaQualifier.equivCommaFunctor`, `CommaQualifier.ofPreorder`: equivalence between comma
  qualifiers and comma functors commuting with `commaForget`, plus preorder construction.
- `isQualifyingPair_iff_exists_commaFunctor`, `isQualifyingPair_iff_forall_le`,
  `IsOrderedQualifyingPair`, `IsPaperQualifyingPair`: characterizations and projection lemmas for
  qualifying pair predicates.
- `CommaQualifier.qualifyNatTrans`, `IsQualifyingPair.nonempty_natTrans_of_comp`,
  `CommaQualifier.whiskerRight`, `CommaQualifier.whiskerRightCommaFunctor`: qualifying action on
  functor categories.
- `natTransOfForallLE`, `nonempty_natTrans_iff_forall_le`,
  `instSubsingletonNatTransOfPreorder`, `natTrans_unique_of_preorder`: natural transformations into
  a preorder.
- `pointwiseLeftKan_le_pointwiseRightKan_of_full_iso`,
  `pointwiseLeftKan_le_pointwiseRightKan_of_full`,
  `nonempty_natTrans_pointwiseLeftKan_to_pointwiseRightKan`: comparison of pointwise left and right
  Kan extensions into a preorder via a full functor.
- `retractionLeftKanUnit`, `isLeftKanExtension_of_retraction_iso`,
  `isLeftKanExtension_of_retraction`, `isLeftKanExtension_of_adjunction_iso`,
  `full_comp_of_retraction_iso`, `retraction_pointwiseLeftKan_le_pointwiseRightKan`,
  `nonempty_natTrans_retraction_pointwiseLeftKan_to_pointwiseRightKan`: Kan extension transfer and
  comparison under a retraction or adjunction.
- `le_of_pointwiseRightKan_lt_pointwiseLeftKan`, `commaQualifierOfExistsIntermediate`,
  `isQualifyingPair_of_exists_intermediate`, `isQualifyingPair_of_eq_intermediate`,
  `isQualifyingPair_of_attained`, `isOrderedQualifyingPair_of_attained`: qualifying pair
  construction for pointwise Kan extensions.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Section 3 (`\label{sec:qualify}`, lines 247–293): `commaForget`,
  `CommaQualifier.toCommaFunctor`, `CommaQualifier.ofCommaFunctor`,
  `CommaQualifier.equivCommaFunctor`, `isQualifyingPair_iff_exists_commaFunctor`.
- Assumptions `\label{A:1}`, Equation (7), and
  Theorem 2 (`\label{thm:qualify}`, lines 186–221, 296–303, 726–775):
  `isLeftKanExtension_of_retraction`, `isLeftKanExtension_of_adjunction_iso`,
  `nonempty_natTrans_retraction_pointwiseLeftKan_to_pointwiseRightKan`,
  `le_of_pointwiseRightKan_lt_pointwiseLeftKan`, `isQualifyingPair_of_exists_intermediate`,
  `isOrderedQualifyingPair_of_attained`.
- Theorem 3 and Equation (9) (`\label{eqn:qlf_actn}`, lines 309–340,
  778–814): `CommaQualifier.qualifyNatTrans`, `IsQualifyingPair.nonempty_natTrans_of_comp`,
  `CommaQualifier.whiskerRightCommaFunctor`.
- Lemma 3.1 (`\label{lem:od30}`, lines 324–328): `nonempty_natTrans_iff_forall_le`,
  `instSubsingletonNatTransOfPreorder`, `natTrans_unique_of_preorder`.
- Lemma 7.1 (`\label{lem:d30l}`, lines 745–761): `pointwiseLeftKan_le_pointwiseRightKan_of_full`,
  `nonempty_natTrans_pointwiseLeftKan_to_pointwiseRightKan`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Category Limits Functor
open scoped Papers.arxiv_2301_09205

/-! ### Comma forgetful functor -/

section CommaForget

variable {A B T : Type*} [Category* A] [Category* B] [Category* T]

/-- The forgetful functor `Comma L R ⥤ A × B` sending `(a, b, φ)` to `(a, b)`. -/
def commaForget (L : A ⥤ T) (R : B ⥤ T) : Comma L R ⥤ A × B :=
  (Comma.fst L R).prod' (Comma.snd L R)

/-- Definitional unfolding of `commaForget`. -/
theorem commaForget_def (L : A ⥤ T) (R : B ⥤ T) :
    commaForget L R = (Comma.fst L R).prod' (Comma.snd L R) := rfl

@[simp, grind =] lemma commaForget_obj (L : A ⥤ T) (R : B ⥤ T) (X : Comma L R) :
    (commaForget L R).obj X = (X.left, X.right) := rfl

@[simp, grind =] lemma commaForget_map (L : A ⥤ T) (R : B ⥤ T) {X Y : Comma L R} (f : X ⟶ Y) :
    (commaForget L R).map f = (f.left, f.right) := rfl

@[simp] lemma commaForget_comp_fst (L : A ⥤ T) (R : B ⥤ T) :
    commaForget L R ⋙ CategoryTheory.Prod.fst A B = Comma.fst L R := rfl

@[simp] lemma commaForget_comp_snd (L : A ⥤ T) (R : B ⥤ T) :
    commaForget L R ⋙ CategoryTheory.Prod.snd A B = Comma.snd L R := rfl

/-- Post-composing `Ψ : K ⥤ Comma L R` with `commaForget L R` equals `Φ` iff its left and right
projections match those of `Φ`. -/
theorem comp_commaForget_eq_iff {K : Type*} [Category* K] {L : A ⥤ T} {R : B ⥤ T}
    (Ψ : K ⥤ Comma L R) (Φ : K ⥤ A × B) :
    Ψ ⋙ commaForget L R = Φ ↔
      Ψ ⋙ Comma.fst L R = Φ ⋙ CategoryTheory.Prod.fst A B ∧
        Ψ ⋙ Comma.snd L R = Φ ⋙ CategoryTheory.Prod.snd A B := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  change (Ψ ⋙ Comma.fst L R).prod' (Ψ ⋙ Comma.snd L R) = Φ
  rw [hL, hR]
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)

end CommaForget

/-! ### Qualifying pairs of functors -/

section QualifyingPair

variable {C D : Type*} [Category* C] [Category* D]

namespace CommaQualifier

variable {F G : C ⥤ D}

/-- Induced functor `Comma F G ⥤ Comma (𝟭 C) (𝟭 C)` into the arrow category of `C`. -/
@[simps]
def toCommaFunctor (q : CommaQualifier F G) : Comma F G ⥤ Comma (𝟭 C) (𝟭 C) where
  obj X := { left := X.left, right := X.right, hom := q.qualify X.hom }
  map u := { left := u.left, right := u.right, w := q.naturality u.left u.right _ _ u.w }

@[simp] lemma toCommaFunctor_comp_fst (q : CommaQualifier F G) :
    q.toCommaFunctor ⋙ Comma.fst (𝟭 C) (𝟭 C) = Comma.fst F G := rfl

@[simp] lemma toCommaFunctor_comp_snd (q : CommaQualifier F G) :
    q.toCommaFunctor ⋙ Comma.snd (𝟭 C) (𝟭 C) = Comma.snd F G := rfl

/-- `q.toCommaFunctor` commutes strictly with `commaForget`. -/
@[simp] theorem toCommaFunctor_comp_commaForget (q : CommaQualifier F G) :
    q.toCommaFunctor ⋙ commaForget (𝟭 C) (𝟭 C) = commaForget F G := rfl

/-- Construct a `CommaQualifier F G` from any functor `Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C)`
commuting with `Comma.fst` and `Comma.snd`. -/
def ofCommaFunctor (Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C))
    (hL : Ψ ⋙ Comma.fst (𝟭 C) (𝟭 C) = Comma.fst F G)
    (hR : Ψ ⋙ Comma.snd (𝟭 C) (𝟭 C) = Comma.snd F G) : CommaQualifier F G where
  qualify {x y} φ :=
    let X : Comma F G := ⟨x, y, φ⟩
    eqToHom (Functor.congr_obj hL X).symm ≫ (Ψ.obj X).hom ≫ eqToHom (Functor.congr_obj hR X)
  naturality {x x' y y'} f g φ φ' hw := by
    let X : Comma F G := ⟨x, y, φ⟩
    let X' : Comma F G := ⟨x', y', φ'⟩
    let u : X ⟶ X' := ⟨f, g, hw⟩
    have huL : (Ψ.map u).left =
        eqToHom (Functor.congr_obj hL X) ≫ f ≫ eqToHom (Functor.congr_obj hL X').symm := by
      simpa using Functor.congr_hom hL u
    have huR : (Ψ.map u).right =
        eqToHom (Functor.congr_obj hR X) ≫ g ≫ eqToHom (Functor.congr_obj hR X').symm := by
      simpa using Functor.congr_hom hR u
    have hwΨ : (Ψ.map u).left ≫ (Ψ.obj X').hom = (Ψ.obj X).hom ≫ (Ψ.map u).right := (Ψ.map u).w
    calc
      f ≫ eqToHom (Functor.congr_obj hL X').symm ≫ (Ψ.obj X').hom ≫
            eqToHom (Functor.congr_obj hR X')
          = eqToHom (Functor.congr_obj hL X).symm ≫
              ((Ψ.map u).left ≫ (Ψ.obj X').hom) ≫ eqToHom (Functor.congr_obj hR X') := by
            simp [huL]
      _ = eqToHom (Functor.congr_obj hL X).symm ≫
              (Ψ.obj X).hom ≫ (Ψ.map u).right ≫ eqToHom (Functor.congr_obj hR X') := by
            rw [hwΨ, assoc]
      _ = (eqToHom (Functor.congr_obj hL X).symm ≫ (Ψ.obj X).hom ≫
            eqToHom (Functor.congr_obj hR X)) ≫ g := by
            simp [huR]

/-- Explicit formula for `(ofCommaFunctor Ψ hL hR).qualify`. -/
theorem ofCommaFunctor_qualify (Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C))
    (hL : Ψ ⋙ Comma.fst (𝟭 C) (𝟭 C) = Comma.fst F G)
    (hR : Ψ ⋙ Comma.snd (𝟭 C) (𝟭 C) = Comma.snd F G) {x y : C} (φ : F.obj x ⟶ G.obj y) :
    (ofCommaFunctor Ψ hL hR).qualify φ =
      eqToHom (Functor.congr_obj hL ⟨x, y, φ⟩).symm ≫
        (Ψ.obj ⟨x, y, φ⟩).hom ≫ eqToHom (Functor.congr_obj hR ⟨x, y, φ⟩) := rfl

@[simp]
lemma ofCommaFunctor_toCommaFunctor (q : CommaQualifier F G) :
    ofCommaFunctor q.toCommaFunctor rfl rfl = q :=
  CommaQualifier.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
    dsimp [ofCommaFunctor, toCommaFunctor]
    simp)

private lemma comma_id_eq {U V : Comma (𝟭 C) (𝟭 C)} (hl : U.left = V.left)
    (hr : U.right = V.right) (hh : U.hom = eqToHom hl ≫ V.hom ≫ eqToHom hr.symm) : U = V := by
  rcases U with ⟨ul, ur, uh⟩
  rcases V with ⟨vl, vr, vh⟩
  dsimp at hl hr hh
  subst hl hr
  simpa using hh

private lemma toComma_sandwich_left (q : CommaQualifier F G) {X Y : Comma F G} (u : X ⟶ Y)
    (p₁ : (q.toCommaFunctor.obj X).left = X.left)
    (p₂ : Y.left = (q.toCommaFunctor.obj Y).left) :
    (q.toCommaFunctor.map u).left = eqToHom p₁ ≫ u.left ≫ eqToHom p₂ := by
  have hp₁ : p₁ = (rfl : X.left = X.left) := Subsingleton.elim _ _
  have hp₂ : p₂ = (rfl : Y.left = Y.left) := Subsingleton.elim _ _
  rw [hp₁, hp₂]
  change u.left = 𝟙 X.left ≫ u.left ≫ 𝟙 Y.left
  simp

private lemma toComma_sandwich_right (q : CommaQualifier F G) {X Y : Comma F G} (u : X ⟶ Y)
    (p₁ : (q.toCommaFunctor.obj X).right = X.right)
    (p₂ : Y.right = (q.toCommaFunctor.obj Y).right) :
    (q.toCommaFunctor.map u).right = eqToHom p₁ ≫ u.right ≫ eqToHom p₂ := by
  have hp₁ : p₁ = (rfl : X.right = X.right) := Subsingleton.elim _ _
  have hp₂ : p₂ = (rfl : Y.right = Y.right) := Subsingleton.elim _ _
  rw [hp₁, hp₂]
  change u.right = 𝟙 X.right ≫ u.right ≫ 𝟙 Y.right
  simp

@[simp]
lemma toCommaFunctor_ofCommaFunctor (Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C))
    (hL : Ψ ⋙ Comma.fst (𝟭 C) (𝟭 C) = Comma.fst F G)
    (hR : Ψ ⋙ Comma.snd (𝟭 C) (𝟭 C) = Comma.snd F G) :
    (ofCommaFunctor Ψ hL hR).toCommaFunctor = Ψ := by
  suffices hobj : ∀ X : Comma F G, (ofCommaFunctor Ψ hL hR).toCommaFunctor.obj X = Ψ.obj X by
    refine CategoryTheory.Functor.ext hobj fun X Y u ↦ ?_
    have huL : (Ψ.map u).left =
        eqToHom (Functor.congr_obj hL X) ≫ u.left ≫ eqToHom (Functor.congr_obj hL Y).symm := by
      simpa using Functor.congr_hom hL u
    have huR : (Ψ.map u).right =
        eqToHom (Functor.congr_obj hR X) ≫ u.right ≫ eqToHom (Functor.congr_obj hR Y).symm := by
      simpa using Functor.congr_hom hR u
    ext
    · simp only [Comma.comp_left, Comma.eqToHom_left, huL, assoc]
      rw [eqToHom_trans_assoc, eqToHom_trans]
      exact toComma_sandwich_left _ u _ _
    · simp only [Comma.comp_right, Comma.eqToHom_right, huR, assoc]
      rw [eqToHom_trans_assoc, eqToHom_trans]
      exact toComma_sandwich_right _ u _ _
  intro X
  exact comma_id_eq (Functor.congr_obj hL X).symm (Functor.congr_obj hR X).symm
    (by simp [toCommaFunctor, ofCommaFunctor])

variable (F G) in
/-- Equivalence between `CommaQualifier F G` and functors `Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C)`
commuting strictly with `commaForget`. -/
def equivCommaFunctor :
    CommaQualifier F G ≃
      { Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C) //
        Ψ ⋙ commaForget (𝟭 C) (𝟭 C) = commaForget F G } where
  toFun q := ⟨q.toCommaFunctor, q.toCommaFunctor_comp_commaForget⟩
  invFun Ψ :=
    ofCommaFunctor Ψ.1
      ((comp_commaForget_eq_iff Ψ.1 (commaForget F G)).mp Ψ.2).1
      ((comp_commaForget_eq_iff Ψ.1 (commaForget F G)).mp Ψ.2).2
  left_inv q := q.ofCommaFunctor_toCommaFunctor
  right_inv Ψ := Subtype.ext (toCommaFunctor_ofCommaFunctor Ψ.1 _ _)

@[simp]
lemma equivCommaFunctor_apply_coe (q : CommaQualifier F G) :
    ((equivCommaFunctor F G q) : Comma F G ⥤ Comma (𝟭 C) (𝟭 C)) = q.toCommaFunctor := rfl

/-- Construct a `CommaQualifier F' G'` between functors on preorders from
`F'.obj x ≤ G'.obj y → x ≤ y`. -/
def ofPreorder {C' D' : Type*} [Preorder C'] [Preorder D'] {F' G' : C' ⥤ D'}
    (h : ∀ x y : C', F'.obj x ≤ G'.obj y → x ≤ y) : CommaQualifier F' G' where
  qualify φ := homOfLE (h _ _ φ.le)
  naturality _ _ _ _ _ := Subsingleton.elim _ _

@[simp, grind =]
lemma ofPreorder_qualify {C' D' : Type*} [Preorder C'] [Preorder D'] {F' G' : C' ⥤ D'}
    (h : ∀ x y : C', F'.obj x ≤ G'.obj y → x ≤ y) {x y : C'} (φ : F'.obj x ⟶ G'.obj y) :
    (ofPreorder h).qualify φ = homOfLE (h x y φ.le) := rfl

end CommaQualifier

/-- Definitional unfolding of `IsQualifyingPair`. -/
theorem isQualifyingPair_def (F G : C ⥤ D) :
    IsQualifyingPair F G = Nonempty (CommaQualifier F G) := rfl

@[simp, grind =] lemma isQualifyingPair_iff (F G : C ⥤ D) :
    IsQualifyingPair F G ↔ Nonempty (CommaQualifier F G) := Iff.rfl

/-- `IsQualifyingPair F G` is equivalent to the existence of `Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C)`
satisfying `Ψ ⋙ commaForget (𝟭 C) (𝟭 C) = commaForget F G`. -/
theorem isQualifyingPair_iff_exists_commaFunctor (F G : C ⥤ D) :
    IsQualifyingPair F G ↔
      ∃ Ψ : Comma F G ⥤ Comma (𝟭 C) (𝟭 C),
        Ψ ⋙ commaForget (𝟭 C) (𝟭 C) = commaForget F G := by
  rw [isQualifyingPair_iff, (CommaQualifier.equivCommaFunctor F G).nonempty_congr,
    nonempty_subtype]

/-- Definitional unfolding of `IsOrderedQualifyingPair`. -/
theorem isOrderedQualifyingPair_def (F G : C ⥤ D) :
    IsOrderedQualifyingPair F G = (Nonempty (G ⟶ F) ∧ IsQualifyingPair F G) := rfl

@[simp, grind =] lemma isOrderedQualifyingPair_iff (F G : C ⥤ D) :
    IsOrderedQualifyingPair F G ↔ Nonempty (G ⟶ F) ∧ IsQualifyingPair F G := Iff.rfl

/-- Extract `Nonempty (G ⟶ F)` from `IsOrderedQualifyingPair F G`. -/
theorem IsOrderedQualifyingPair.nonempty_natTrans {F G : C ⥤ D}
    (h : IsOrderedQualifyingPair F G) : Nonempty (G ⟶ F) := h.1

/-- Extract `IsQualifyingPair F G` from `IsOrderedQualifyingPair F G`. -/
theorem IsOrderedQualifyingPair.isQualifyingPair {F G : C ⥤ D}
    (h : IsOrderedQualifyingPair F G) : IsQualifyingPair F G := h.2

/-- Definitional unfolding of `IsPaperQualifyingPair`. -/
theorem isPaperQualifyingPair_def (F G : C ⥤ D) :
    IsPaperQualifyingPair F G = (Nonempty (F ⟶ G) ∧ IsQualifyingPair F G) := rfl

@[simp, grind =] lemma isPaperQualifyingPair_iff (F G : C ⥤ D) :
    IsPaperQualifyingPair F G ↔ Nonempty (F ⟶ G) ∧ IsQualifyingPair F G := Iff.rfl

/-- Extract `Nonempty (F ⟶ G)` from `IsPaperQualifyingPair F G`. -/
theorem IsPaperQualifyingPair.nonempty_natTrans {F G : C ⥤ D}
    (h : IsPaperQualifyingPair F G) : Nonempty (F ⟶ G) := h.1

/-- Extract `IsQualifyingPair F G` from `IsPaperQualifyingPair F G`. -/
theorem IsPaperQualifyingPair.isQualifyingPair {F G : C ⥤ D}
    (h : IsPaperQualifyingPair F G) : IsQualifyingPair F G := h.2

end QualifyingPair

/-- Between preorders, `IsQualifyingPair F G` holds iff `F.obj x ≤ G.obj y → x ≤ y`
for all `x, y`. -/
theorem isQualifyingPair_iff_forall_le {C D : Type*} [Preorder C] [Preorder D] (F G : C ⥤ D) :
    IsQualifyingPair F G ↔ ∀ x y : C, F.obj x ≤ G.obj y → x ≤ y :=
  ⟨fun ⟨q⟩ _ _ hxy ↦ (q.qualify (homOfLE hxy)).le, fun h ↦ ⟨CommaQualifier.ofPreorder h⟩⟩

/-! ### Qualifying action on functor categories -/

section QualifyingAction

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

namespace CommaQualifier

/-- Qualifying action lifting a natural transformation `η : F' ⋙ F ⟶ G' ⋙ G` to `F' ⟶ G'`. -/
def qualifyNatTrans (q : CommaQualifier F G) {I : Type*} [Category* I] {F' G' : I ⥤ C}
    (η : F' ⋙ F ⟶ G' ⋙ G) : F' ⟶ G' where
  app i := q.qualify (η.app i)
  naturality _ _ γ := q.naturality (F'.map γ) (G'.map γ) _ _ (η.naturality γ)

@[simp, grind =] lemma qualifyNatTrans_app (q : CommaQualifier F G) {I : Type*} [Category* I]
    {F' G' : I ⥤ C} (η : F' ⋙ F ⟶ G' ⋙ G) (i : I) :
    (q.qualifyNatTrans η).app i = q.qualify (η.app i) := rfl

/-- Induced comma qualifier on `I ⥤ C` between post-composition with `F` and with `G`. -/
def whiskerRight (q : CommaQualifier F G) (I : Type*) [Category* I] :
    CommaQualifier ((whiskeringRight I C D).obj F) ((whiskeringRight I C D).obj G) where
  qualify η := q.qualifyNatTrans η
  naturality α β η η' hw := NatTrans.ext (funext fun i ↦
    q.naturality (α.app i) (β.app i) (η.app i) (η'.app i) (congr_app hw i))

@[simp, grind =] lemma whiskerRight_qualify (q : CommaQualifier F G) (I : Type*) [Category* I]
    {F' G' : I ⥤ C} (η : F' ⋙ F ⟶ G' ⋙ G) :
    (q.whiskerRight I).qualify η = q.qualifyNatTrans η := rfl

/-- Induced functor on comma categories of post-composition functors over `(I ⥤ C) × (I ⥤ C)`. -/
@[simps!] def whiskerRightCommaFunctor (q : CommaQualifier F G) (I : Type*) [Category* I] :
    Comma ((whiskeringRight I C D).obj F) ((whiskeringRight I C D).obj G) ⥤
      Comma (𝟭 (I ⥤ C)) (𝟭 (I ⥤ C)) :=
  (q.whiskerRight I).toCommaFunctor

/-- `whiskerRightCommaFunctor` commutes strictly with `commaForget`. -/
@[simp] theorem whiskerRightCommaFunctor_comp_commaForget (q : CommaQualifier F G)
    (I : Type*) [Category* I] :
    q.whiskerRightCommaFunctor I ⋙ commaForget (𝟭 (I ⥤ C)) (𝟭 (I ⥤ C)) =
      commaForget ((whiskeringRight I C D).obj F) ((whiskeringRight I C D).obj G) := rfl

end CommaQualifier

/-- Qualifying action theorem: if `(F, G)` is a qualifying pair, any natural transformation
`F' ⋙ F ⟶ G' ⋙ G` induces a natural transformation `F' ⟶ G'`. -/
theorem IsQualifyingPair.nonempty_natTrans_of_comp (hq : IsQualifyingPair F G)
    {I : Type*} [Category* I] {F' G' : I ⥤ C} (η : F' ⋙ F ⟶ G' ⋙ G) : Nonempty (F' ⟶ G') :=
  let ⟨q⟩ := hq; ⟨q.qualifyNatTrans η⟩

end QualifyingAction

/-! ### Natural transformations into a preorder -/

section PreorderNatTrans

variable {X Y : Type*} [Category* X] [Preorder Y]

/-- Construct the unique natural transformation `F ⟶ G` into a preorder `Y` from
`∀ x, F.obj x ≤ G.obj x`. -/
def natTransOfForallLE {F G : X ⥤ Y} (h : ∀ x : X, F.obj x ≤ G.obj x) : F ⟶ G where
  app x := homOfLE (h x)
  naturality _ _ _ := Subsingleton.elim _ _

/-- Definitional unfolding of `natTransOfForallLE`. -/
theorem natTransOfForallLE_def {F G : X ⥤ Y} (h : ∀ x : X, F.obj x ≤ G.obj x) :
    natTransOfForallLE h = ⟨fun x ↦ homOfLE (h x), fun _ _ _ ↦ Subsingleton.elim _ _⟩ := rfl

@[simp, grind =]
lemma natTransOfForallLE_app {F G : X ⥤ Y} (h : ∀ x : X, F.obj x ≤ G.obj x) (x : X) :
    (natTransOfForallLE h).app x = homOfLE (h x) := rfl

/-- For functors `F, G : X ⥤ Y` into a preorder `Y`, `Nonempty (F ⟶ G)` holds iff
`∀ x, F.obj x ≤ G.obj x`. -/
theorem nonempty_natTrans_iff_forall_le (F G : X ⥤ Y) :
    Nonempty (F ⟶ G) ↔ ∀ x : X, F.obj x ≤ G.obj x :=
  ⟨fun ⟨η⟩ x ↦ (η.app x).le, fun h ↦ ⟨natTransOfForallLE h⟩⟩

/-- At most one natural transformation exists between any two functors into a preorder. -/
scoped instance instSubsingletonNatTransOfPreorder (F G : X ⥤ Y) : Subsingleton (F ⟶ G) :=
  ⟨fun _ _ ↦ NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩

/-- Any two natural transformations between functors into a preorder are equal. -/
theorem natTrans_unique_of_preorder {F G : X ⥤ Y} (η₁ η₂ : F ⟶ G) : η₁ = η₂ :=
  Subsingleton.elim η₁ η₂

end PreorderNatTrans

/-! ### Comparison of pointwise left and right Kan extensions -/

section KanComparison

variable {A B C : Type*} [Category* A] [Category* B] [Preorder C]

/-- Pointwise comparison of left and right Kan extensions into a preorder `C` when `β ⋙ γ ≅ α`
for a full functor `γ : C ⥤ A`. -/
theorem pointwiseLeftKan_le_pointwiseRightKan_of_full_iso {α : B ⥤ A} {β : B ⥤ C}
    (γ : C ⥤ A) [γ.Full] (eγ : β ⋙ γ ≅ α)
    {L' : α.LeftExtension β} (hL' : L'.IsPointwiseLeftKanExtension)
    {R' : α.RightExtension β} (hR' : R'.IsPointwiseRightKanExtension) (a : A) :
    L'.right.obj a ≤ R'.left.obj a := by
  have hLUB := Preorder.isLUB_of_isColimit _ (hL' a)
  have hGLB := Preorder.isGLB_of_isLimit _ (hR' a)
  refine hLUB.2 fun c₁ hc₁ ↦ hGLB.2 fun c₂ hc₂ ↦ ?_
  rcases hc₁ with ⟨g, rfl⟩
  rcases hc₂ with ⟨k, rfl⟩
  obtain ⟨ψ, -⟩ := γ.map_surjective (eγ.hom.app g.left ≫ g.hom ≫ k.hom ≫ eγ.inv.app k.right)
  exact ψ.le

/-- Pointwise comparison of left and right Kan extensions into a preorder `C` when `β ⋙ γ = α`
for a full functor `γ : C ⥤ A`. -/
theorem pointwiseLeftKan_le_pointwiseRightKan_of_full {α : B ⥤ A} {β : B ⥤ C}
    (γ : C ⥤ A) [γ.Full] (hγ : β ⋙ γ = α)
    {L' : α.LeftExtension β} (hL' : L'.IsPointwiseLeftKanExtension)
    {R' : α.RightExtension β} (hR' : R'.IsPointwiseRightKanExtension) (a : A) :
    L'.right.obj a ≤ R'.left.obj a :=
  pointwiseLeftKan_le_pointwiseRightKan_of_full_iso γ (eqToIso hγ) hL' hR' a

/-- Existence of a natural transformation from a pointwise left Kan extension to a pointwise right
Kan extension into a preorder `C` when `β ⋙ γ = α` for a full functor `γ : C ⥤ A`. -/
theorem nonempty_natTrans_pointwiseLeftKan_to_pointwiseRightKan {α : B ⥤ A} {β : B ⥤ C}
    (γ : C ⥤ A) [γ.Full] (hγ : β ⋙ γ = α)
    {L' : α.LeftExtension β} (hL' : L'.IsPointwiseLeftKanExtension)
    {R' : α.RightExtension β} (hR' : R'.IsPointwiseRightKanExtension) :
    Nonempty (L'.right ⟶ R'.left) :=
  (nonempty_natTrans_iff_forall_le L'.right R'.left).mpr
    (pointwiseLeftKan_le_pointwiseRightKan_of_full γ hγ hL' hR')

end KanComparison

/-! ### Qualifying pair construction from Kan extensions -/

section QualifyingConstruction

/-- Induced left-extension unit `𝟭 E ⟶ (Gr ⋙ ι) ⋙ D` from `eRetr : Gr ⋙ G ≅ 𝟭 E` and
`ηD : G ⟶ ι ⋙ D`. -/
def retractionLeftKanUnit {XSub X E : Type*} [Category* XSub] [Category* X] [Category* E]
    (ι : XSub ⥤ X) {G : XSub ⥤ E} {Gr : E ⥤ XSub} (eRetr : Gr ⋙ G ≅ 𝟭 E)
    {D : X ⥤ E} (ηD : G ⟶ ι ⋙ D) : 𝟭 E ⟶ (Gr ⋙ ι) ⋙ D :=
  eRetr.inv ≫ whiskerLeft Gr ηD ≫ (Functor.associator Gr ι D).inv

/-- Definitional unfolding of `retractionLeftKanUnit`. -/
theorem retractionLeftKanUnit_def {XSub X E : Type*} [Category* XSub] [Category* X] [Category* E]
    (ι : XSub ⥤ X) {G : XSub ⥤ E} {Gr : E ⥤ XSub} (eRetr : Gr ⋙ G ≅ 𝟭 E)
    {D : X ⥤ E} (ηD : G ⟶ ι ⋙ D) :
    retractionLeftKanUnit ι eRetr ηD =
      eRetr.inv ≫ whiskerLeft Gr ηD ≫ (Functor.associator Gr ι D).inv := rfl

@[simp, grind =] lemma retractionLeftKanUnit_app {XSub X E : Type*}
    [Category* XSub] [Category* X] [Category* E]
    (ι : XSub ⥤ X) {G : XSub ⥤ E} {Gr : E ⥤ XSub} (eRetr : Gr ⋙ G ≅ 𝟭 E)
    {D : X ⥤ E} (ηD : G ⟶ ι ⋙ D) (e : E) :
    (retractionLeftKanUnit ι eRetr ηD).app e = eRetr.inv.app e ≫ ηD.app (Gr.obj e) := by
  simp [retractionLeftKanUnit_def]

/-- If `E` is thin, `eRetr : Gr ⋙ G ≅ 𝟭 E`, and `counit : G ⋙ Gr ⟶ 𝟭 XSub`, then any left Kan
extension `(D, ηD)` of `G` along `ι` is also a left Kan extension of `𝟭 E` along `Gr ⋙ ι`. -/
theorem isLeftKanExtension_of_retraction_iso {XSub X E : Type*} [Category* XSub] [Category* X]
    [Category* E] [Quiver.IsThin E] (ι : XSub ⥤ X) {G : XSub ⥤ E} {Gr : E ⥤ XSub}
    (eRetr : Gr ⋙ G ≅ 𝟭 E) (counit : G ⋙ Gr ⟶ 𝟭 XSub)
    (D : X ⥤ E) (ηD : G ⟶ ι ⋙ D) [D.IsLeftKanExtension ηD] :
    D.IsLeftKanExtension (retractionLeftKanUnit ι eRetr ηD) := by
  refine ⟨⟨IsInitial.ofUniqueHom (fun s ↦ ?_)
    (fun _ _ ↦ StructuredArrow.hom_ext _ _ (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _)))⟩⟩
  let βG : G ⟶ ι ⋙ s.right :=
    { app u := s.hom.app (G.obj u) ≫ s.right.map (ι.map (counit.app u))
      naturality {u u'} f := by
        have hnat := s.hom.naturality (G.map f)
        have hc := counit.naturality f
        dsimp at hnat hc ⊢
        rw [reassoc_of% hnat, ← Functor.map_comp, ← Functor.map_comp, hc,
          Functor.map_comp, Functor.map_comp, assoc] }
  exact StructuredArrow.homMk (D.descOfIsLeftKanExtension ηD s.right βG)
    (NatTrans.ext (funext fun _ ↦ Subsingleton.elim _ _))

/-- Strict-equality specialization of `isLeftKanExtension_of_retraction_iso` when `Gr ⋙ G = 𝟭 E`. -/
theorem isLeftKanExtension_of_retraction {XSub X E : Type*} [Category* XSub] [Category* X]
    [Category* E] [Quiver.IsThin E] (ι : XSub ⥤ X) {G : XSub ⥤ E} {Gr : E ⥤ XSub}
    (hRetr : Gr ⋙ G = 𝟭 E) (counit : G ⋙ Gr ⟶ 𝟭 XSub)
    (D : X ⥤ E) (ηD : G ⟶ ι ⋙ D) [D.IsLeftKanExtension ηD] :
    D.IsLeftKanExtension (retractionLeftKanUnit ι (eqToIso hRetr) ηD) :=
  isLeftKanExtension_of_retraction_iso ι (eqToIso hRetr) counit D ηD

/-- In an arbitrary (not necessarily thin) category `E`, if `adj : Gr ⊣ G` and
`eRetr : Gr ⋙ G ≅ 𝟭 E` satisfies `eRetr.inv = adj.unit`, then any left Kan extension `(D, ηD)`
of `G` along `ι` is also a left Kan extension of `𝟭 E` along `Gr ⋙ ι`. -/
theorem isLeftKanExtension_of_adjunction_iso {XSub X E : Type*} [Category* XSub] [Category* X]
    [Category* E] (ι : XSub ⥤ X) {G : XSub ⥤ E} {Gr : E ⥤ XSub} (adj : Gr ⊣ G)
    (eRetr : Gr ⋙ G ≅ 𝟭 E) (hUnit : eRetr.inv = adj.unit)
    (D : X ⥤ E) (ηD : G ⟶ ι ⋙ D) [D.IsLeftKanExtension ηD] :
    D.IsLeftKanExtension (retractionLeftKanUnit ι eRetr ηD) := by
  let βG (s : (Gr ⋙ ι).LeftExtension (𝟭 E)) : G ⟶ ι ⋙ s.right :=
    { app u := s.hom.app (G.obj u) ≫ s.right.map (ι.map (adj.counit.app u))
      naturality {u u'} f := by
        have hnat := s.hom.naturality (G.map f)
        have hc := adj.counit.naturality f
        dsimp at hnat hc ⊢
        rw [reassoc_of% hnat, ← Functor.map_comp, ← Functor.map_comp, hc,
          Functor.map_comp, Functor.map_comp, assoc] }
  refine ⟨⟨IsInitial.ofUniqueHom (fun s ↦ ?_) (fun s m ↦ ?_)⟩⟩
  · refine StructuredArrow.homMk (D.descOfIsLeftKanExtension ηD s.right (βG s)) ?_
    ext e
    change (retractionLeftKanUnit ι eRetr ηD).app e ≫
      (D.descOfIsLeftKanExtension ηD s.right (βG s)).app (ι.obj (Gr.obj e)) = s.hom.app e
    rw [retractionLeftKanUnit_app, hUnit, assoc,
      D.descOfIsLeftKanExtension_fac_app ηD s.right (βG s) (Gr.obj e)]
    dsimp [βG]
    have hnat := s.hom.naturality (adj.unit.app e)
    dsimp at hnat
    rw [reassoc_of% hnat, ← Functor.map_comp, ← Functor.map_comp, adj.left_triangle_components e,
      ι.map_id, s.right.map_id, comp_id]
  · refine StructuredArrow.hom_ext _ _ (D.hom_ext_of_isLeftKanExtension ηD _ _ ?_)
    ext u
    dsimp
    rw [D.descOfIsLeftKanExtension_fac_app ηD s.right (βG s) u]
    have hw : (retractionLeftKanUnit ι eRetr ηD).app (G.obj u) ≫
        m.right.app (ι.obj (Gr.obj (G.obj u))) = s.hom.app (G.obj u) :=
      NatTrans.congr_app m.w (G.obj u)
    rw [retractionLeftKanUnit_app, hUnit, assoc] at hw
    have h1 := congrArg (· ≫ s.right.map (ι.map (adj.counit.app u))) hw
    have hmnat := m.right.naturality (ι.map (adj.counit.app u))
    have hηnat := ηD.naturality (adj.counit.app u)
    dsimp [βG] at h1 hmnat hηnat ⊢
    rw [assoc, assoc, ← hmnat, ← assoc (ηD.app (Gr.obj (G.obj u))), ← hηnat,
      assoc, ← assoc (adj.unit.app (G.obj u)), adj.right_triangle_components u] at h1
    dsimp at h1
    rw [id_comp] at h1
    exact h1

/-- When `G` is faithful, `ι` is full, and `Gr ⋙ G ≅ 𝟭 E`, `Gr ⋙ ι` is full. -/
theorem full_comp_of_retraction_iso {XSub X E : Type*} [Category* XSub] [Category* X]
    [Category* E] (ι : XSub ⥤ X) [ι.Full]
    {G : XSub ⥤ E} [G.Faithful] {Gr : E ⥤ XSub} (eRetr : Gr ⋙ G ≅ 𝟭 E) :
    (Gr ⋙ ι).Full where
  map_surjective {e₁ e₂} f := by
    obtain ⟨g, rfl⟩ := ι.map_surjective f
    let h : e₁ ⟶ e₂ := eRetr.inv.app e₁ ≫ G.map g ≫ eRetr.hom.app e₂
    have hnat : G.map (Gr.map h) ≫ eRetr.hom.app e₂ = eRetr.hom.app e₁ ≫ h :=
      eRetr.hom.naturality h
    have hG : G.map (Gr.map h) = G.map g := by
      rw [← cancel_mono (eRetr.hom.app e₂), hnat]
      dsimp [h]
      rw [← assoc, eRetr.hom_inv_id_app]
      dsimp
      rw [id_comp]
    exact ⟨h, congrArg ι.map (G.map_injective hG)⟩

/-- Pointwise inequality `D_ext.right.obj x ≤ L_ext.left.obj x` between pointwise left and right
Kan extensions of `𝟭 E` along a full composite `Gr ⋙ ι` into a preorder `E`. -/
theorem retraction_pointwiseLeftKan_le_pointwiseRightKan {XSub X E : Type*}
    [Category* XSub] [Category* X] [Preorder E] (ι : XSub ⥤ X) (Gr : E ⥤ XSub)
    [(Gr ⋙ ι).Full] {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)}
    (hD : D_ext.IsPointwiseLeftKanExtension)
    {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)} (hL : L_ext.IsPointwiseRightKanExtension)
    (x : X) :
    D_ext.right.obj x ≤ L_ext.left.obj x :=
  pointwiseLeftKan_le_pointwiseRightKan_of_full (Gr ⋙ ι) (Functor.id_comp _) hD hL x

/-- Existence of `D_ext.right ⟶ L_ext.left` between pointwise left and right Kan extensions of
`𝟭 E` along a full composite `Gr ⋙ ι` into a preorder `E`. -/
theorem nonempty_natTrans_retraction_pointwiseLeftKan_to_pointwiseRightKan {XSub X E : Type*}
    [Category* XSub] [Category* X] [Preorder E] (ι : XSub ⥤ X) (Gr : E ⥤ XSub)
    [(Gr ⋙ ι).Full] {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)}
    (hD : D_ext.IsPointwiseLeftKanExtension)
    {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)} (hL : L_ext.IsPointwiseRightKanExtension) :
    Nonempty (D_ext.right ⟶ L_ext.left) :=
  (nonempty_natTrans_iff_forall_le D_ext.right L_ext.left).mpr
    (retraction_pointwiseLeftKan_le_pointwiseRightKan ι Gr hD hL)

/-- Unconditional strict-separation theorem: for preordered `X` and linearly ordered `E`, if
`D_ext` and `L_ext` are pointwise left and right Kan extensions of `𝟭 E` along `Gr ⋙ ι`, then
`L_ext.left.obj y < D_ext.right.obj x` implies `y ≤ x`. -/
theorem le_of_pointwiseRightKan_lt_pointwiseLeftKan {XSub X E : Type*}
    [Category* XSub] [Preorder X] [LinearOrder E] {ι : XSub ⥤ X} {Gr : E ⥤ XSub}
    {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)} (hD : D_ext.IsPointwiseLeftKanExtension)
    {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)} (hL : L_ext.IsPointwiseRightKanExtension)
    {y x : X} (hlt : L_ext.left.obj y < D_ext.right.obj x) :
    y ≤ x := by
  have hGLB := Preorder.isGLB_of_isLimit _ (hL y)
  have hLUB := Preorder.isLUB_of_isColimit _ (hD x)
  have hnotLB : D_ext.right.obj x ∉
      lowerBounds (Set.range (StructuredArrow.proj y (Gr ⋙ ι) ⋙ 𝟭 E).obj) :=
    fun hmem ↦ not_le_of_gt hlt (hGLB.2 hmem)
  rw [mem_lowerBounds] at hnotLB
  push Not at hnotLB
  rcases hnotLB with ⟨_, ⟨k, rfl⟩, hk⟩
  have hnotUB : k.right ∉
      upperBounds (Set.range (CostructuredArrow.proj (Gr ⋙ ι) x ⋙ 𝟭 E).obj) :=
    fun hmem ↦ not_le_of_gt hk (hLUB.2 hmem)
  rw [mem_upperBounds] at hnotUB
  push Not at hnotUB
  rcases hnotUB with ⟨_, ⟨g, rfl⟩, hg⟩
  exact k.hom.le.trans (((Gr ⋙ ι).monotone hg.le).trans g.hom.le)

/-- Construct `CommaQualifier L_ext.left D_ext.right` when `L_ext.left.obj y ≤ D_ext.right.obj x`
admits ordered intermediate witnesses `e₁ ≤ e₂` in `E`. -/
def commaQualifierOfExistsIntermediate {XSub X E : Type*}
    [Category* XSub] [Preorder X] [Preorder E] {ι : XSub ⥤ X} {Gr : E ⥤ XSub}
    {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)} {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)}
    (hSep : ∀ y x : X, L_ext.left.obj y ≤ D_ext.right.obj x →
      ∃ e₁ e₂ : E, y ≤ (Gr ⋙ ι).obj e₁ ∧ (Gr ⋙ ι).obj e₂ ≤ x ∧ e₁ ≤ e₂) :
    CommaQualifier L_ext.left D_ext.right :=
  CommaQualifier.ofPreorder fun y x hle ↦ by
    obtain ⟨e₁, e₂, hy, hx, he⟩ := hSep y x hle
    exact hy.trans (((Gr ⋙ ι).monotone he).trans hx)

/-- Sufficient intermediate-witness criterion for `IsQualifyingPair L_ext.left D_ext.right`. -/
theorem isQualifyingPair_of_exists_intermediate {XSub X E : Type*}
    [Category* XSub] [Preorder X] [Preorder E] {ι : XSub ⥤ X} {Gr : E ⥤ XSub}
    {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)} {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)}
    (hSep : ∀ y x : X, L_ext.left.obj y ≤ D_ext.right.obj x →
      ∃ e₁ e₂ : E, y ≤ (Gr ⋙ ι).obj e₁ ∧ (Gr ⋙ ι).obj e₂ ≤ x ∧ e₁ ≤ e₂) :
    IsQualifyingPair L_ext.left D_ext.right :=
  ⟨commaQualifierOfExistsIntermediate hSep⟩

/-- In a linear order `E`, `IsQualifyingPair L_ext.left D_ext.right` holds as soon as intermediate
witnesses exist at boundary equalities `L_ext.left.obj y = D_ext.right.obj x`. -/
theorem isQualifyingPair_of_eq_intermediate {XSub X E : Type*}
    [Category* XSub] [Preorder X] [LinearOrder E] {ι : XSub ⥤ X} {Gr : E ⥤ XSub}
    {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)} (hD : D_ext.IsPointwiseLeftKanExtension)
    {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)} (hL : L_ext.IsPointwiseRightKanExtension)
    (hEq : ∀ y x : X, L_ext.left.obj y = D_ext.right.obj x →
      ∃ e₁ e₂ : E, y ≤ (Gr ⋙ ι).obj e₁ ∧ (Gr ⋙ ι).obj e₂ ≤ x ∧ e₁ ≤ e₂) :
    IsQualifyingPair L_ext.left D_ext.right := by
  rw [isQualifyingPair_iff_forall_le]
  intro y x hle
  rcases hle.lt_or_eq with hlt | heq
  · exact le_of_pointwiseRightKan_lt_pointwiseLeftKan hD hL hlt
  · obtain ⟨e₁, e₂, hy, hx, he⟩ := hEq y x heq
    exact hy.trans (((Gr ⋙ ι).monotone he).trans hx)

/-- When the pointwise right and left Kan extension bounds are attained (`y ≤ (Gr ⋙ ι).obj (L y)`
and `(Gr ⋙ ι).obj (D x) ≤ x`), `(L_ext.left, D_ext.right)` forms a qualifying pair. -/
theorem isQualifyingPair_of_attained {XSub X E : Type*}
    [Category* XSub] [Preorder X] [Preorder E] {ι : XSub ⥤ X} {Gr : E ⥤ XSub}
    {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)} {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)}
    (hLAtt : ∀ y : X, y ≤ (Gr ⋙ ι).obj (L_ext.left.obj y))
    (hDAtt : ∀ x : X, (Gr ⋙ ι).obj (D_ext.right.obj x) ≤ x) :
    IsQualifyingPair L_ext.left D_ext.right :=
  isQualifyingPair_of_exists_intermediate fun y x hle ↦
    ⟨L_ext.left.obj y, D_ext.right.obj x, hLAtt y, hDAtt x, hle⟩

/-- Under `(Gr ⋙ ι).Full` and attained Kan bounds, `(L_ext.left, D_ext.right)` forms an ordered
qualifying pair (`D_ext.right ⟶ L_ext.left` and `IsQualifyingPair L_ext.left D_ext.right`). -/
theorem isOrderedQualifyingPair_of_attained {XSub X E : Type*}
    [Category* XSub] [Preorder X] [Preorder E] {ι : XSub ⥤ X} {Gr : E ⥤ XSub}
    [(Gr ⋙ ι).Full] {D_ext : (Gr ⋙ ι).LeftExtension (𝟭 E)}
    (hD : D_ext.IsPointwiseLeftKanExtension)
    {L_ext : (Gr ⋙ ι).RightExtension (𝟭 E)} (hL : L_ext.IsPointwiseRightKanExtension)
    (hLAtt : ∀ y : X, y ≤ (Gr ⋙ ι).obj (L_ext.left.obj y))
    (hDAtt : ∀ x : X, (Gr ⋙ ι).obj (D_ext.right.obj x) ≤ x) :
    IsOrderedQualifyingPair L_ext.left D_ext.right :=
  ⟨nonempty_natTrans_retraction_pointwiseLeftKan_to_pointwiseRightKan ι Gr hD hL,
    isQualifyingPair_of_attained hLAtt hDAtt⟩

end QualifyingConstruction

end Papers.arxiv_2301_09205
