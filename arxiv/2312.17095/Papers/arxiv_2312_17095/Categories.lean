module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.SetIneq

/-!
# Categories of Sets and Sets with an Inequality

Formalization of the categories introduced in Section 2 ("Sets with an extensional inequality") of
Iosif Petrakis, "Topologies of open complemented subsets" (`arXiv:2312.17095v1`), completing the
categorical hierarchy of Bishop sets and sets with an inequality beyond `SetIneqCat` and
`SetExtIneqCat`:

* Bishop sets with functions (`SetoidCat`), embeddings (`SetEmbCat`), surjections (`SetSurjCat`),
  functions with left inverses (`SetLeftInvCat`), right inverses (`SetRightInvCat`), and
  two-sided inverses (`SetInvCat`).
* Sets with an inequality (`SetIneq`) and strongly extensional functions that are
  inequality-injections (`SetIneqInjCat`), strong injections (`SetIneqStrInjCat`), have a left
  inverse (`SetIneqLeftInvCat`), a right inverse (`SetIneqRightInvCat`), a two-sided inverse
  (`SetIneqInvCat`), or a left inequality-adjoint (`SetIneqAdjCat`), together with their full
  extensional-inequality subcategories (`SetExtIneqInjCat`, `SetExtIneqStrInjCat`,
  `SetExtIneqLeftInvCat`, `SetExtIneqRightInvCat`, `SetExtIneqInvCat`, `SetExtIneqAdjCat`).
* Congruence invariance lemmas for morphism predicates under pointwise setoid equivalence `≈`,
  characterizations of categorical isomorphisms in `SetoidCat` and `SetExtIneqCat`, non-vacuity
  morphisms on `Bool`, `ℕ`, and `ℝ`, and the `Fin 2` counterexample showing that having a
  two-sided inverse does not imply left inequality-adjointness without strong extensionality of
  the inverse.

## Main declarations

* Congruence lemmas: `Papers.«arxiv-2312.17095».SetoidFun.isEmbedding_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.isSurjection_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.isStronglyExtensional_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.isIneqInj_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.isStrongInj_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsLeftInverse.congr`,
  `Papers.«arxiv-2312.17095».SetoidFun.exists_isLeftInverse_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsRightInverse.congr`,
  `Papers.«arxiv-2312.17095».SetoidFun.exists_isRightInverse_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsInverse.congr`,
  `Papers.«arxiv-2312.17095».SetoidFun.exists_isInverse_congr_iff`,
  `Papers.«arxiv-2312.17095».SetoidFun.IsLeftIneqAdjoint.congr`,
  `Papers.«arxiv-2312.17095».SetoidFun.exists_isLeftIneqAdjoint_congr_iff`.
* Categories of Bishop sets: `Papers.«arxiv-2312.17095».SetoidCat`,
  `Papers.«arxiv-2312.17095».SetoidHom`, `Papers.«arxiv-2312.17095».SetEmbCat`,
  `Papers.«arxiv-2312.17095».SetSurjCat`, `Papers.«arxiv-2312.17095».SetLeftInvCat`,
  `Papers.«arxiv-2312.17095».SetRightInvCat`, `Papers.«arxiv-2312.17095».SetInvCat`.
* Inequality-injection and strong-injection categories:
  `Papers.«arxiv-2312.17095».SetIneqInjCat`, `Papers.«arxiv-2312.17095».SetExtIneqInjCat`,
  `Papers.«arxiv-2312.17095».SetIneqStrInjCat`, `Papers.«arxiv-2312.17095».SetExtIneqStrInjCat`.
* Inverse and adjoint categories: `Papers.«arxiv-2312.17095».SetIneqLeftInvCat`,
  `Papers.«arxiv-2312.17095».SetIneqRightInvCat`, `Papers.«arxiv-2312.17095».SetIneqInvCat`,
  `Papers.«arxiv-2312.17095».SetExtIneqLeftInvCat`,
  `Papers.«arxiv-2312.17095».SetExtIneqRightInvCat`,
  `Papers.«arxiv-2312.17095».SetExtIneqInvCat`, `Papers.«arxiv-2312.17095».SetIneqAdjCat`,
  `Papers.«arxiv-2312.17095».SetExtIneqAdjCat`.
* Categorical inverse characterizations and erratum witness:
  `Papers.«arxiv-2312.17095».SetoidCat.exists_catInv_iff`,
  `Papers.«arxiv-2312.17095».SetExtIneqCat.exists_catInv_iff`,
  `Papers.«arxiv-2312.17095».not_isInverse_imp_isLeftIneqAdjoint_without_strongExt`,
  `Papers.«arxiv-2312.17095».exists_setExtIneqInv_mor_without_adjoint`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec: setineq}`, lines 1416–1718):
  Definitions `\label{def: function}` (lines 1416–1418), `\label{def: setineq}` (lines 1512–1517,
  including footnote 4), remark after `\label{prp: adj}` (line 1690), and Definition
  `\label{def: invcats}` (lines 1692–1695).
-/

@[expose] public section

namespace Papers.arxiv_2312_17095

open CategoryTheory
open scoped Papers.arxiv_2312_17095

universe u v

/-! ### Congruence invariance of `SetoidFun` morphism predicates -/

section Congruence

variable {X : Type u} {Y : Type v}

/-- Equivalence invariance (iff) of `IsEmbedding`. -/
theorem SetoidFun.isEmbedding_congr_iff [Setoid X] [Setoid Y] {f g : SetoidFun X Y}
    (hfg : f ≈ g) : f.IsEmbedding ↔ g.IsEmbedding :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr (Setoid.symm hfg)⟩

/-- Equivalence invariance (iff) of `IsSurjection`. -/
theorem SetoidFun.isSurjection_congr_iff [Setoid X] [Setoid Y] {f g : SetoidFun X Y}
    (hfg : f ≈ g) : f.IsSurjection ↔ g.IsSurjection :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr (Setoid.symm hfg)⟩

/-- Equivalence invariance (iff) of `IsStronglyExtensional` for extensional codomains. -/
theorem SetoidFun.isStronglyExtensional_congr_iff [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) :
    f.IsStronglyExtensional ↔ g.IsStronglyExtensional :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr (Setoid.symm hfg)⟩

/-- Equivalence invariance (iff) of `IsIneqInj` for extensional codomains. -/
theorem SetoidFun.isIneqInj_congr_iff [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) : f.IsIneqInj ↔ g.IsIneqInj :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr (Setoid.symm hfg)⟩

/-- Equivalence invariance (iff) of `IsStrongInj` for extensional codomains. -/
theorem SetoidFun.isStrongInj_congr_iff [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f g : SetoidFun X Y} (hfg : f ≈ g) : f.IsStrongInj ↔ g.IsStrongInj :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr (Setoid.symm hfg)⟩

/-- Equivalence invariance of `IsLeftInverse` in both arguments. -/
theorem SetoidFun.IsLeftInverse.congr [Setoid X] [Setoid Y]
    {f f' : SetoidFun X Y} {g g' : SetoidFun Y X}
    (hf : f ≈ f') (hg : g ≈ g') (h : g.IsLeftInverse f) : g'.IsLeftInverse f' := by
  rw [SetoidFun.isLeftInverse_def] at h ⊢
  exact fun y ↦ Setoid.trans (Setoid.symm (SetoidFun.comp_congr hf hg y)) (h y)

/-- Equivalence invariance (iff) of having a left inverse. -/
theorem SetoidFun.exists_isLeftInverse_congr_iff [Setoid X] [Setoid Y]
    {f f' : SetoidFun X Y} (hf : f ≈ f') :
    (∃ g : SetoidFun Y X, g.IsLeftInverse f) ↔ (∃ g : SetoidFun Y X, g.IsLeftInverse f') :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.congr hf (Setoid.refl g)⟩,
   fun ⟨g, hg⟩ ↦ ⟨g, hg.congr (Setoid.symm hf) (Setoid.refl g)⟩⟩

/-- Equivalence invariance of `IsRightInverse` in both arguments. -/
theorem SetoidFun.IsRightInverse.congr [Setoid X] [Setoid Y]
    {f f' : SetoidFun X Y} {g g' : SetoidFun Y X}
    (hf : f ≈ f') (hg : g ≈ g') (h : g.IsRightInverse f) : g'.IsRightInverse f' := by
  rw [SetoidFun.isRightInverse_def] at h ⊢
  exact fun x ↦ Setoid.trans (Setoid.symm (SetoidFun.comp_congr hg hf x)) (h x)

/-- Equivalence invariance (iff) of having a right inverse. -/
theorem SetoidFun.exists_isRightInverse_congr_iff [Setoid X] [Setoid Y]
    {f f' : SetoidFun X Y} (hf : f ≈ f') :
    (∃ g : SetoidFun Y X, g.IsRightInverse f) ↔ (∃ g : SetoidFun Y X, g.IsRightInverse f') :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.congr hf (Setoid.refl g)⟩,
   fun ⟨g, hg⟩ ↦ ⟨g, hg.congr (Setoid.symm hf) (Setoid.refl g)⟩⟩

/-- Equivalence invariance of `IsInverse` in both arguments. -/
theorem SetoidFun.IsInverse.congr [Setoid X] [Setoid Y]
    {f f' : SetoidFun X Y} {g g' : SetoidFun Y X}
    (hf : f ≈ f') (hg : g ≈ g') (h : g.IsInverse f) : g'.IsInverse f' :=
  ⟨h.1.congr hf hg, h.2.congr hf hg⟩

/-- Equivalence invariance (iff) of having a two-sided inverse. -/
theorem SetoidFun.exists_isInverse_congr_iff [Setoid X] [Setoid Y]
    {f f' : SetoidFun X Y} (hf : f ≈ f') :
    (∃ g : SetoidFun Y X, g.IsInverse f) ↔ (∃ g : SetoidFun Y X, g.IsInverse f') :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.congr hf (Setoid.refl g)⟩,
   fun ⟨g, hg⟩ ↦ ⟨g, hg.congr (Setoid.symm hf) (Setoid.refl g)⟩⟩

/-- Equivalence invariance of `IsLeftIneqAdjoint` in `f` for an extensional codomain. -/
theorem SetoidFun.IsLeftIneqAdjoint.congr_right [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f f' : SetoidFun X Y} {g : SetoidFun Y X} (hf : f ≈ f') (h : g.IsLeftIneqAdjoint f) :
    g.IsLeftIneqAdjoint f' := by
  rw [SetoidFun.isLeftIneqAdjoint_def] at h ⊢
  exact fun x y ↦ (h x y).trans (IsExtIneq.congr (Setoid.refl y) (hf x))

/-- Equivalence invariance of `IsLeftIneqAdjoint` in `g` for an extensional domain. -/
theorem SetoidFun.IsLeftIneqAdjoint.congr_left [Ineq X] [IsExtIneq X] [Ineq Y]
    {f : SetoidFun X Y} {g g' : SetoidFun Y X} (hg : g ≈ g') (h : g.IsLeftIneqAdjoint f) :
    g'.IsLeftIneqAdjoint f := by
  rw [SetoidFun.isLeftIneqAdjoint_def] at h ⊢
  exact fun x y ↦ (IsExtIneq.congr (Setoid.symm (hg y)) (Setoid.refl x)).trans (h x y)

/-- Equivalence invariance of `IsLeftIneqAdjoint` in both arguments when both inequalities are
extensional. -/
theorem SetoidFun.IsLeftIneqAdjoint.congr [Ineq X] [IsExtIneq X] [Ineq Y] [IsExtIneq Y]
    {f f' : SetoidFun X Y} {g g' : SetoidFun Y X}
    (hf : f ≈ f') (hg : g ≈ g') (h : g.IsLeftIneqAdjoint f) : g'.IsLeftIneqAdjoint f' :=
  (h.congr_right hf).congr_left hg

/-- Equivalence invariance (iff) of having a left inequality-adjoint for an extensional codomain. -/
theorem SetoidFun.exists_isLeftIneqAdjoint_congr_iff [Ineq X] [Ineq Y] [IsExtIneq Y]
    {f f' : SetoidFun X Y} (hf : f ≈ f') :
    (∃ g : SetoidFun Y X, g.IsLeftIneqAdjoint f) ↔
      (∃ g : SetoidFun Y X, g.IsLeftIneqAdjoint f') :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.congr_right hf⟩,
   fun ⟨g, hg⟩ ↦ ⟨g, hg.congr_right (Setoid.symm hf)⟩⟩

end Congruence

/-! ### Category `(Set, Fun)` and quotient subcategory builders -/

/-- Bundled object of the category `(Set, Fun)` of Bishop sets. -/
structure SetoidCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The setoid equality relation on the carrier. -/
  [setoid : Setoid carrier]

attribute [scoped instance] SetoidCat.setoid

/-- Constructs a bundled Bishop set in `SetoidCat` from a `Setoid` carrier. -/
@[reducible] def SetoidCat.of (X : Type u) [Setoid X] : SetoidCat.{u} := ⟨X⟩

/-- Morphisms in `(Set, Fun)`: `SetoidFun`s modulo pointwise setoid equivalence. -/
abbrev SetoidHom (X Y : SetoidCat.{u}) : Type u :=
  Quotient (SetoidFun.instSetoid : Setoid (SetoidFun X.carrier Y.carrier))

/-- The category `(Set, Fun)` of Bishop sets and functions modulo pointwise setoid equivalence. -/
instance SetoidCat.instCategory : Category.{u} SetoidCat.{u} where
  Hom X Y := SetoidHom X Y
  id X := Quotient.mk' (SetoidFun.id X.carrier)
  comp f g :=
    Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk' (g'.comp f')) fun _ _ _ _ hf hg ↦
      Quotient.sound (SetoidFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f' x)
  comp_id f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f' x)
  assoc f g h :=
    Quotient.inductionOn₃ f g h fun f' g' h' ↦
      Quotient.sound fun x ↦ Setoid.refl (h' (g' (f' x)))

namespace SetoidCat

/-- Quotient morphism constructor in `SetoidCat`. -/
def homMk {X Y : SetoidCat.{u}} (f : SetoidFun X.carrier Y.carrier) : X ⟶ Y := Quotient.mk' f
/-- Definitional characterization of `SetoidCat.homMk`. -/
theorem homMk_def {X Y : SetoidCat.{u}} (f : SetoidFun X.carrier Y.carrier) :
    homMk f = Quotient.mk' f := rfl
/-- Definitional characterization of `𝟙 X` in `SetoidCat`. -/
theorem id_def (X : SetoidCat.{u}) : (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.carrier) := rfl
@[simp] theorem homMk_id (X : SetoidCat.{u}) : homMk (SetoidFun.id X.carrier) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetoidCat.{u}}
    (f : SetoidFun X.carrier Y.carrier) (g : SetoidFun Y.carrier Z.carrier) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetoidCat.{u}}
    (f g : SetoidFun X.carrier Y.carrier) : homMk f = homMk g ↔ f ≈ g := Quotient.eq

/-- A morphism in `(Set, Fun)` has a categorical two-sided inverse if and only if its
representative has a two-sided inverse `SetoidFun`. -/
theorem exists_catInv_iff {X Y : SetoidCat.{u}} (f : SetoidFun X.carrier Y.carrier) :
    (∃ g : Y ⟶ X, homMk f ≫ g = 𝟙 X ∧ g ≫ homMk f = 𝟙 Y) ↔
      ∃ g : SetoidFun Y.carrier X.carrier, g.IsInverse f := by
  constructor
  · rintro ⟨g, h1, h2⟩
    refine Quotient.inductionOn g (fun g' h1' h2' ↦ ?_) h1 h2
    exact ⟨g', (homMk_eq_iff (f.comp g') (SetoidFun.id Y.carrier)).mp h2',
      (homMk_eq_iff (g'.comp f) (SetoidFun.id X.carrier)).mp h1'⟩
  · rintro ⟨g, hg⟩
    exact ⟨homMk g, (homMk_eq_iff (g.comp f) (SetoidFun.id X.carrier)).mpr hg.2,
      (homMk_eq_iff (f.comp g) (SetoidFun.id Y.carrier)).mpr hg.1⟩

end SetoidCat

namespace SetIneqCat

/-- Constructs a bundled object in `SetIneqCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqCat.{u} := ⟨X⟩
/-- Quotient morphism constructor in `SetIneqCat`. -/
def homMk {X Y : SetIneqCat.{u}} (f : StrExtFun X Y) : X ⟶ Y := Quotient.mk' f
/-- Definitional characterization of `𝟙 X` in `SetIneqCat`. -/
theorem id_def (X : SetIneqCat.{u}) : (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X) := rfl
@[simp] theorem homMk_id (X : SetIneqCat.{u}) : homMk (StrExtFun.id X) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqCat.{u}} (f : StrExtFun X Y) (g : StrExtFun Y Z) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqCat.{u}} (f g : StrExtFun X Y) :
    homMk f = homMk g ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq

end SetIneqCat

namespace SetExtIneqCat

/-- Constructs a bundled object in `SetExtIneqCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqCat.{u} := ⟨⟨X⟩⟩
/-- Quotient morphism constructor in `SetExtIneqCat`. -/
def homMk {X Y : SetExtIneqCat.{u}} (f : StrExtFun X.toSetIneq Y.toSetIneq) : X ⟶ Y :=
  Quotient.mk' f
/-- Definitional characterization of `𝟙 X` in `SetExtIneqCat`. -/
theorem id_def (X : SetExtIneqCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X.toSetIneq) := rfl
@[simp] theorem homMk_id (X : SetExtIneqCat.{u}) :
    homMk (StrExtFun.id X.toSetIneq) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqCat.{u}}
    (f : StrExtFun X.toSetIneq Y.toSetIneq) (g : StrExtFun Y.toSetIneq Z.toSetIneq) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqCat.{u}}
    (f g : StrExtFun X.toSetIneq Y.toSetIneq) :
    homMk f = homMk g ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq

/-- A morphism in `(SetExtIneq, StrExtFun)` has a categorical two-sided inverse if and only if
its underlying `SetoidFun` has a two-sided inverse `SetoidFun` and is an inequality-injection. -/
theorem exists_catInv_iff {X Y : SetExtIneqCat.{u}} (f : StrExtFun X.toSetIneq Y.toSetIneq) :
    (∃ g : Y ⟶ X, homMk f ≫ g = 𝟙 X ∧ g ≫ homMk f = 𝟙 Y) ↔
      (∃ g : SetoidFun Y.toSetIneq.carrier X.toSetIneq.carrier,
        g.IsInverse f.toSetoidFun) ∧ f.toSetoidFun.IsIneqInj := by
  constructor
  · rintro ⟨g, h1, h2⟩
    refine Quotient.inductionOn g (fun g' h1' h2' ↦ ?_) h1 h2
    have hfg : g'.toSetoidFun.IsInverse f.toSetoidFun :=
      ⟨(homMk_eq_iff (f.comp g') (StrExtFun.id Y.toSetIneq)).mp h2',
       (homMk_eq_iff (g'.comp f) (StrExtFun.id X.toSetIneq)).mp h1'⟩
    exact ⟨⟨g'.toSetoidFun, hfg⟩,
      (SetoidFun.isInverse_isIneqInj_iff_isStronglyExtensional hfg).mpr g'.isStronglyExtensional⟩
  · rintro ⟨⟨g, hg⟩, hfinj⟩
    have hgse : g.IsStronglyExtensional :=
      (SetoidFun.isInverse_isIneqInj_iff_isStronglyExtensional hg).mp hfinj
    exact ⟨homMk ⟨g, hgse⟩,
      (homMk_eq_iff (StrExtFun.comp ⟨g, hgse⟩ f) (StrExtFun.id X.toSetIneq)).mpr hg.2,
      (homMk_eq_iff (f.comp ⟨g, hgse⟩) (StrExtFun.id Y.toSetIneq)).mpr hg.1⟩

end SetExtIneqCat

/-- Pointwise setoid equivalence restricted to a subtype of `SetoidFun` satisfying `P`. -/
def SetoidFun.subSetoid {X Y : Type u} [Setoid X] [Setoid Y]
    (P : SetoidFun X Y → Prop) : Setoid {f : SetoidFun X Y // P f} where
  r f g := f.1 ≈ g.1
  iseqv := ⟨fun f ↦ Setoid.refl f.1, fun h ↦ Setoid.symm h, fun h1 h2 ↦ Setoid.trans h1 h2⟩

/-- Pointwise setoid equivalence restricted to a subtype of `StrExtFun` satisfying `P`. -/
def StrExtFun.subSetoid {X Y : SetIneqCat.{u}}
    (P : SetoidFun X.carrier Y.carrier → Prop) :
    Setoid {f : StrExtFun X Y // P f.toSetoidFun} where
  r f g := f.1 ≈ g.1
  iseqv := ⟨fun f ↦ Setoid.refl f.1, fun h ↦ Setoid.symm h, fun h1 h2 ↦ Setoid.trans h1 h2⟩

/-- Forgetful embedding from a `SetoidFun`-predicate quotient hom type to `SetoidCat` homs. -/
def SetoidFun.subHomToSetoidHom {X Y : SetoidCat.{u}}
    {P : SetoidFun X.carrier Y.carrier → Prop} :
    Quotient (SetoidFun.subSetoid P) → (X ⟶ Y) :=
  Quotient.lift (fun f ↦ SetoidCat.homMk f.1) fun _ _ h ↦ Quotient.sound h

@[simp] theorem SetoidFun.subHomToSetoidHom_mk {X Y : SetoidCat.{u}}
    {P : SetoidFun X.carrier Y.carrier → Prop} (f : SetoidFun X.carrier Y.carrier) (hf : P f) :
    SetoidFun.subHomToSetoidHom (Quotient.mk (SetoidFun.subSetoid P) ⟨f, hf⟩) =
      SetoidCat.homMk f := rfl

/-- The forgetful map from a `SetoidFun`-predicate quotient hom type to `SetoidCat` homs is
injective. -/
theorem SetoidFun.subHomToSetoidHom_injective {X Y : SetoidCat.{u}}
    {P : SetoidFun X.carrier Y.carrier → Prop} :
    Function.Injective (SetoidFun.subHomToSetoidHom (X := X) (Y := Y) (P := P)) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h' ↦ ?_) h
  exact Quotient.sound ((SetoidCat.homMk_eq_iff f₁.1 f₂.1).mp h')

/-- Forgetful embedding from a `StrExtFun`-predicate quotient hom type to `SetIneqCat` homs. -/
def StrExtFun.subHomToStrExtHom {X Y : SetIneqCat.{u}}
    {P : SetoidFun X.carrier Y.carrier → Prop} :
    Quotient (StrExtFun.subSetoid P) → (X ⟶ Y) :=
  Quotient.lift (fun f ↦ SetIneqCat.homMk f.1) fun _ _ h ↦ Quotient.sound h

@[simp] theorem StrExtFun.subHomToStrExtHom_mk {X Y : SetIneqCat.{u}}
    {P : SetoidFun X.carrier Y.carrier → Prop} (f : StrExtFun X Y) (hf : P f.toSetoidFun) :
    StrExtFun.subHomToStrExtHom (Quotient.mk (StrExtFun.subSetoid P) ⟨f, hf⟩) =
      SetIneqCat.homMk f := rfl

/-- The forgetful map from a `StrExtFun`-predicate quotient hom type to `SetIneqCat` homs is
injective. -/
theorem StrExtFun.subHomToStrExtHom_injective {X Y : SetIneqCat.{u}}
    {P : SetoidFun X.carrier Y.carrier → Prop} :
    Function.Injective (StrExtFun.subHomToStrExtHom (X := X) (Y := Y) (P := P)) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun f₁ f₂ h' ↦ ?_) h
  exact Quotient.sound ((SetIneqCat.homMk_eq_iff f₁.1 f₂.1).mp h')

/-- Category structure on `C` with morphisms given by `SetoidFun`s satisfying `P` modulo `≈`. -/
@[instance_reducible] def setoidSubCategory {C : Type (u + 1)} (toSetoid : C → SetoidCat.{u})
    (P : ∀ {X Y : SetoidCat.{u}}, SetoidFun X.carrier Y.carrier → Prop)
    (hid : ∀ X : SetoidCat.{u}, P (SetoidFun.id X.carrier))
    (hcomp : ∀ {X Y Z : SetoidCat.{u}} {g : SetoidFun Y.carrier Z.carrier}
      {f : SetoidFun X.carrier Y.carrier}, P g → P f → P (g.comp f)) :
    Category.{u} C where
  Hom X Y := Quotient (SetoidFun.subSetoid (P (X := toSetoid X) (Y := toSetoid Y)))
  id X := Quotient.mk _ ⟨SetoidFun.id (toSetoid X).carrier, hid (toSetoid X)⟩
  comp f g :=
    Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk _ ⟨g'.1.comp f'.1, hcomp g'.2 f'.2⟩)
      fun _ _ _ _ hf hg ↦ Quotient.sound (SetoidFun.comp_congr hg hf)
  id_comp f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.1 x)
  comp_id f := Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.1 x)
  assoc f g h :=
    Quotient.inductionOn₃ f g h fun f' g' h' ↦
      Quotient.sound fun x ↦ Setoid.refl (h'.1 (g'.1 (f'.1 x)))

/-- Category structure on `C` with morphisms given by `StrExtFun`s satisfying `P` modulo `≈`. -/
@[instance_reducible] def strExtSubCategory {C : Type (u + 1)} (toSetIneq : C → SetIneqCat.{u})
    (P : ∀ {X Y : SetIneqCat.{u}}, SetoidFun X.carrier Y.carrier → Prop)
    (hid : ∀ X : SetIneqCat.{u}, P (SetoidFun.id X.carrier))
    (hcomp : ∀ {X Y Z : SetIneqCat.{u}} {g : SetoidFun Y.carrier Z.carrier}
      {f : SetoidFun X.carrier Y.carrier}, P g → P f → P (g.comp f)) :
    Category.{u} C where
  Hom X Y := Quotient (StrExtFun.subSetoid (P (X := toSetIneq X) (Y := toSetIneq Y)))
  id X := Quotient.mk _ ⟨StrExtFun.id (toSetIneq X), hid (toSetIneq X)⟩
  comp f g :=
    Quotient.liftOn₂ f g (fun f' g' ↦ Quotient.mk _ ⟨g'.1.comp f'.1, hcomp g'.2 f'.2⟩)
      fun _ _ _ _ hf hg ↦ Quotient.sound (SetoidFun.comp_congr hg hf)
  id_comp f :=
    Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.1.toSetoidFun x)
  comp_id f :=
    Quotient.inductionOn f fun f' ↦ Quotient.sound fun x ↦ Setoid.refl (f'.1.toSetoidFun x)
  assoc f g h :=
    Quotient.inductionOn₃ f g h fun f' g' h' ↦
      Quotient.sound fun x ↦
        Setoid.refl (h'.1.toSetoidFun (g'.1.toSetoidFun (f'.1.toSetoidFun x)))

/-! ### Subcategories `(Set, Emb)` and `(Set, Surj)` (`def: function`) -/

/-- Bundled object of `(Set, Emb)`, Bishop sets and embeddings. -/
@[ext] structure SetEmbCat : Type (u + 1) where
  /-- The underlying Bishop set in `SetoidCat`. -/
  toSetoid : SetoidCat.{u}

namespace SetEmbCat
/-- Constructs an object of `SetEmbCat` from a `Setoid` carrier. -/
@[reducible] def of (X : Type u) [Setoid X] : SetEmbCat.{u} := ⟨SetoidCat.of X⟩
/-- The category `(Set, Emb)` of Bishop sets and embeddings modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetEmbCat.{u} :=
  setoidSubCategory toSetoid (fun f ↦ f.IsEmbedding)
    (fun X ↦ SetoidFun.isEmbedding_id X.carrier) (fun hg hf ↦ hg.comp hf)
/-- Quotient morphism constructor in `SetEmbCat`. -/
def homMk {X Y : SetEmbCat.{u}} (f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier)
    (hf : f.IsEmbedding) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetEmbCat`. -/
theorem id_def (X : SetEmbCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetoid.carrier)
      (SetoidFun.isEmbedding_id X.toSetoid.carrier) := rfl
@[simp] theorem homMk_id (X : SetEmbCat.{u}) :
    homMk (SetoidFun.id X.toSetoid.carrier) (SetoidFun.isEmbedding_id X.toSetoid.carrier) =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetEmbCat.{u}}
    {f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    {g : SetoidFun Y.toSetoid.carrier Z.toSetoid.carrier}
    (hf : f.IsEmbedding) (hg : g.IsEmbedding) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f) (hg.comp hf) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetEmbCat.{u}}
    {f g : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    (hf : f.IsEmbedding) (hg : g.IsEmbedding) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetEmbCat

/-- Bundled object of `(Set, Surj)`, Bishop sets and surjections. -/
@[ext] structure SetSurjCat : Type (u + 1) where
  /-- The underlying Bishop set in `SetoidCat`. -/
  toSetoid : SetoidCat.{u}

namespace SetSurjCat
/-- Constructs an object of `SetSurjCat` from a `Setoid` carrier. -/
@[reducible] def of (X : Type u) [Setoid X] : SetSurjCat.{u} := ⟨SetoidCat.of X⟩
/-- The category `(Set, Surj)` of Bishop sets and surjections modulo pointwise setoid
equivalence. -/
instance instCategory : Category.{u} SetSurjCat.{u} :=
  setoidSubCategory toSetoid (fun f ↦ f.IsSurjection)
    (fun X ↦ SetoidFun.isSurjection_id X.carrier) (fun hg hf ↦ hg.comp hf)
/-- Quotient morphism constructor in `SetSurjCat`. -/
def homMk {X Y : SetSurjCat.{u}} (f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier)
    (hf : f.IsSurjection) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetSurjCat`. -/
theorem id_def (X : SetSurjCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetoid.carrier)
      (SetoidFun.isSurjection_id X.toSetoid.carrier) := rfl
@[simp] theorem homMk_id (X : SetSurjCat.{u}) :
    homMk (SetoidFun.id X.toSetoid.carrier) (SetoidFun.isSurjection_id X.toSetoid.carrier) =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetSurjCat.{u}}
    {f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    {g : SetoidFun Y.toSetoid.carrier Z.toSetoid.carrier}
    (hf : f.IsSurjection) (hg : g.IsSurjection) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f) (hg.comp hf) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetSurjCat.{u}}
    {f g : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    (hf : f.IsSurjection) (hg : g.IsSurjection) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetSurjCat

/-! ### Injection and strong-injection categories (`def: setineq`) -/

/-- Bundled object of `(SetIneq, Inj)`, sets with an inequality and strongly extensional
inequality-injections. -/
@[ext] structure SetIneqInjCat : Type (u + 1) where
  /-- The underlying set with an inequality in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}

namespace SetIneqInjCat
/-- Constructs an object of `SetIneqInjCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqInjCat.{u} := ⟨SetIneqCat.of X⟩
/-- The category `(SetIneq, Inj)` of sets with an inequality and strongly extensional
inequality-injections modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetIneqInjCat.{u} :=
  strExtSubCategory toSetIneq (fun f ↦ f.IsIneqInj)
    (fun X ↦ SetoidFun.isIneqInj_id X.carrier) (fun hg hf ↦ hg.comp hf)
/-- Quotient morphism constructor in `SetIneqInjCat`. -/
def homMk {X Y : SetIneqInjCat.{u}} (f : StrExtFun X.toSetIneq Y.toSetIneq)
    (hf : f.toSetoidFun.IsIneqInj) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetIneqInjCat`. -/
theorem id_def (X : SetIneqInjCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X.toSetIneq)
      (SetoidFun.isIneqInj_id X.toSetIneq.carrier) := rfl
@[simp] theorem homMk_id (X : SetIneqInjCat.{u}) :
    homMk (StrExtFun.id X.toSetIneq) (SetoidFun.isIneqInj_id X.toSetIneq.carrier) =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqInjCat.{u}}
    {f : StrExtFun X.toSetIneq Y.toSetIneq} {g : StrExtFun Y.toSetIneq Z.toSetIneq}
    (hf : f.toSetoidFun.IsIneqInj) (hg : g.toSetoidFun.IsIneqInj) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f) (hg.comp hf) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqInjCat.{u}}
    {f g : StrExtFun X.toSetIneq Y.toSetIneq}
    (hf : f.toSetoidFun.IsIneqInj) (hg : g.toSetoidFun.IsIneqInj) :
    homMk f hf = homMk g hg ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq
end SetIneqInjCat

/-- Bundled object of `(SetExtIneq, Inj)`, sets with an extensional inequality and strongly
extensional inequality-injections. -/
@[ext] structure SetExtIneqInjCat : Type (u + 1) where
  /-- The underlying set with an extensional inequality in `SetExtIneqCat`. -/
  toSetExtIneq : SetExtIneqCat.{u}

namespace SetExtIneqInjCat
/-- Constructs an object of `SetExtIneqInjCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqInjCat.{u} :=
  ⟨SetExtIneqCat.of X⟩
/-- The category `(SetExtIneq, Inj)` of sets with an extensional inequality and strongly
extensional inequality-injections modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetExtIneqInjCat.{u} :=
  strExtSubCategory (fun X ↦ X.toSetExtIneq.toSetIneq) (fun f ↦ f.IsIneqInj)
    (fun X ↦ SetoidFun.isIneqInj_id X.carrier) (fun hg hf ↦ hg.comp hf)
/-- Quotient morphism constructor in `SetExtIneqInjCat`. -/
def homMk {X Y : SetExtIneqInjCat.{u}}
    (f : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq)
    (hf : f.toSetoidFun.IsIneqInj) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetExtIneqInjCat`. -/
theorem id_def (X : SetExtIneqInjCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X.toSetExtIneq.toSetIneq)
      (SetoidFun.isIneqInj_id X.toSetExtIneq.toSetIneq.carrier) := rfl
@[simp] theorem homMk_id (X : SetExtIneqInjCat.{u}) :
    homMk (StrExtFun.id X.toSetExtIneq.toSetIneq)
      (SetoidFun.isIneqInj_id X.toSetExtIneq.toSetIneq.carrier) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqInjCat.{u}}
    {f : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq}
    {g : StrExtFun Y.toSetExtIneq.toSetIneq Z.toSetExtIneq.toSetIneq}
    (hf : f.toSetoidFun.IsIneqInj) (hg : g.toSetoidFun.IsIneqInj) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f) (hg.comp hf) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqInjCat.{u}}
    {f g : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq}
    (hf : f.toSetoidFun.IsIneqInj) (hg : g.toSetoidFun.IsIneqInj) :
    homMk f hf = homMk g hg ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq
end SetExtIneqInjCat

/-- Bundled object of `(SetIneq, StrInj)`, sets with an inequality and strongly extensional
strong injections. -/
@[ext] structure SetIneqStrInjCat : Type (u + 1) where
  /-- The underlying set with an inequality in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}

namespace SetIneqStrInjCat
/-- Constructs an object of `SetIneqStrInjCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqStrInjCat.{u} := ⟨SetIneqCat.of X⟩
/-- The category `(SetIneq, StrInj)` of sets with an inequality and strong injections modulo
pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetIneqStrInjCat.{u} :=
  strExtSubCategory toSetIneq (fun f ↦ f.IsStrongInj)
    (fun X ↦ SetoidFun.isStrongInj_id X.carrier) (fun hg hf ↦ hg.comp hf)
/-- Quotient morphism constructor in `SetIneqStrInjCat`. -/
def homMk {X Y : SetIneqStrInjCat.{u}} (f : StrExtFun X.toSetIneq Y.toSetIneq)
    (hf : f.toSetoidFun.IsStrongInj) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetIneqStrInjCat`. -/
theorem id_def (X : SetIneqStrInjCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X.toSetIneq)
      (SetoidFun.isStrongInj_id X.toSetIneq.carrier) := rfl
@[simp] theorem homMk_id (X : SetIneqStrInjCat.{u}) :
    homMk (StrExtFun.id X.toSetIneq) (SetoidFun.isStrongInj_id X.toSetIneq.carrier) =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqStrInjCat.{u}}
    {f : StrExtFun X.toSetIneq Y.toSetIneq} {g : StrExtFun Y.toSetIneq Z.toSetIneq}
    (hf : f.toSetoidFun.IsStrongInj) (hg : g.toSetoidFun.IsStrongInj) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f) (hg.comp hf) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqStrInjCat.{u}}
    {f g : StrExtFun X.toSetIneq Y.toSetIneq}
    (hf : f.toSetoidFun.IsStrongInj) (hg : g.toSetoidFun.IsStrongInj) :
    homMk f hf = homMk g hg ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq
end SetIneqStrInjCat

/-- Bundled object of `(SetExtIneq, StrInj)`, sets with an extensional inequality and strongly
extensional strong injections. -/
@[ext] structure SetExtIneqStrInjCat : Type (u + 1) where
  /-- The underlying set with an extensional inequality in `SetExtIneqCat`. -/
  toSetExtIneq : SetExtIneqCat.{u}

namespace SetExtIneqStrInjCat
/-- Constructs an object of `SetExtIneqStrInjCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqStrInjCat.{u} :=
  ⟨SetExtIneqCat.of X⟩
/-- The category `(SetExtIneq, StrInj)` of sets with an extensional inequality and strong
injections modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetExtIneqStrInjCat.{u} :=
  strExtSubCategory (fun X ↦ X.toSetExtIneq.toSetIneq) (fun f ↦ f.IsStrongInj)
    (fun X ↦ SetoidFun.isStrongInj_id X.carrier) (fun hg hf ↦ hg.comp hf)
/-- Quotient morphism constructor in `SetExtIneqStrInjCat`. -/
def homMk {X Y : SetExtIneqStrInjCat.{u}}
    (f : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq)
    (hf : f.toSetoidFun.IsStrongInj) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetExtIneqStrInjCat`. -/
theorem id_def (X : SetExtIneqStrInjCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X.toSetExtIneq.toSetIneq)
      (SetoidFun.isStrongInj_id X.toSetExtIneq.toSetIneq.carrier) := rfl
@[simp] theorem homMk_id (X : SetExtIneqStrInjCat.{u}) :
    homMk (StrExtFun.id X.toSetExtIneq.toSetIneq)
      (SetoidFun.isStrongInj_id X.toSetExtIneq.toSetIneq.carrier) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqStrInjCat.{u}}
    {f : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq}
    {g : StrExtFun Y.toSetExtIneq.toSetIneq Z.toSetExtIneq.toSetIneq}
    (hf : f.toSetoidFun.IsStrongInj) (hg : g.toSetoidFun.IsStrongInj) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f) (hg.comp hf) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqStrInjCat.{u}}
    {f g : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq}
    (hf : f.toSetoidFun.IsStrongInj) (hg : g.toSetoidFun.IsStrongInj) :
    homMk f hf = homMk g hg ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq
end SetExtIneqStrInjCat

/-! ### Categories with left, right, and two-sided inverses (`def: invcats`) -/

/-- Bundled object of `(Set, LeftInv)`, Bishop sets and functions admitting a left inverse. -/
@[ext] structure SetLeftInvCat : Type (u + 1) where
  /-- The underlying Bishop set in `SetoidCat`. -/
  toSetoid : SetoidCat.{u}

namespace SetLeftInvCat
/-- Constructs an object of `SetLeftInvCat` from a `Setoid` carrier. -/
@[reducible] def of (X : Type u) [Setoid X] : SetLeftInvCat.{u} := ⟨SetoidCat.of X⟩
/-- The category `(Set, LeftInv)` of Bishop sets and functions with a left inverse modulo
pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetLeftInvCat.{u} :=
  setoidSubCategory toSetoid (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsLeftInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isLeftInverse_id X.carrier⟩)
    (fun ⟨gl, hgl⟩ ⟨fl, hfl⟩ ↦ ⟨fl.comp gl, hgl.comp hfl⟩)
/-- Quotient morphism constructor in `SetLeftInvCat`. -/
def homMk {X Y : SetLeftInvCat.{u}} (f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier)
    (hf : ∃ g, SetoidFun.IsLeftInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetLeftInvCat`. -/
theorem id_def (X : SetLeftInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetoid.carrier)
      ⟨SetoidFun.id X.toSetoid.carrier, SetoidFun.isLeftInverse_id X.toSetoid.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetLeftInvCat.{u}) :
    homMk (SetoidFun.id X.toSetoid.carrier)
      ⟨SetoidFun.id X.toSetoid.carrier, SetoidFun.isLeftInverse_id X.toSetoid.carrier⟩ =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetLeftInvCat.{u}}
    {f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    {g : SetoidFun Y.toSetoid.carrier Z.toSetoid.carrier}
    (hf : ∃ fl, SetoidFun.IsLeftInverse fl f) (hg : ∃ gl, SetoidFun.IsLeftInverse gl g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fl, hfl⟩ := hf; let ⟨gl, hgl⟩ := hg; ⟨fl.comp gl, hgl.comp hfl⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetLeftInvCat.{u}}
    {f g : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    (hf : ∃ fl, SetoidFun.IsLeftInverse fl f) (hg : ∃ gl, SetoidFun.IsLeftInverse gl g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetLeftInvCat

/-- Bundled object of `(Set, RightInv)`, Bishop sets and functions admitting a right inverse. -/
@[ext] structure SetRightInvCat : Type (u + 1) where
  /-- The underlying Bishop set in `SetoidCat`. -/
  toSetoid : SetoidCat.{u}

namespace SetRightInvCat
/-- Constructs an object of `SetRightInvCat` from a `Setoid` carrier. -/
@[reducible] def of (X : Type u) [Setoid X] : SetRightInvCat.{u} := ⟨SetoidCat.of X⟩
/-- The category `(Set, RightInv)` of Bishop sets and functions with a right inverse modulo
pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetRightInvCat.{u} :=
  setoidSubCategory toSetoid
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsRightInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isRightInverse_id X.carrier⟩)
    (fun ⟨gr, hgr⟩ ⟨fr, hfr⟩ ↦ ⟨fr.comp gr, hgr.comp hfr⟩)
/-- Quotient morphism constructor in `SetRightInvCat`. -/
def homMk {X Y : SetRightInvCat.{u}} (f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier)
    (hf : ∃ g, SetoidFun.IsRightInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetRightInvCat`. -/
theorem id_def (X : SetRightInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetoid.carrier)
      ⟨SetoidFun.id X.toSetoid.carrier, SetoidFun.isRightInverse_id X.toSetoid.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetRightInvCat.{u}) :
    homMk (SetoidFun.id X.toSetoid.carrier)
      ⟨SetoidFun.id X.toSetoid.carrier, SetoidFun.isRightInverse_id X.toSetoid.carrier⟩ =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetRightInvCat.{u}}
    {f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    {g : SetoidFun Y.toSetoid.carrier Z.toSetoid.carrier}
    (hf : ∃ fr, SetoidFun.IsRightInverse fr f) (hg : ∃ gr, SetoidFun.IsRightInverse gr g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fr, hfr⟩ := hf; let ⟨gr, hgr⟩ := hg; ⟨fr.comp gr, hgr.comp hfr⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetRightInvCat.{u}}
    {f g : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    (hf : ∃ fr, SetoidFun.IsRightInverse fr f) (hg : ∃ gr, SetoidFun.IsRightInverse gr g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetRightInvCat

/-- Bundled object of `(Set, Inv)`, Bishop sets and invertible functions. -/
@[ext] structure SetInvCat : Type (u + 1) where
  /-- The underlying Bishop set in `SetoidCat`. -/
  toSetoid : SetoidCat.{u}

namespace SetInvCat
/-- Constructs an object of `SetInvCat` from a `Setoid` carrier. -/
@[reducible] def of (X : Type u) [Setoid X] : SetInvCat.{u} := ⟨SetoidCat.of X⟩
/-- The category `(Set, Inv)` of Bishop sets and invertible functions modulo pointwise setoid
equivalence. -/
instance instCategory : Category.{u} SetInvCat.{u} :=
  setoidSubCategory toSetoid (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isInverse_id X.carrier⟩)
    (fun ⟨gi, hgi⟩ ⟨fi, hfi⟩ ↦ ⟨fi.comp gi, hgi.comp hfi⟩)
/-- Quotient morphism constructor in `SetInvCat`. -/
def homMk {X Y : SetInvCat.{u}} (f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier)
    (hf : ∃ g, SetoidFun.IsInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetInvCat`. -/
theorem id_def (X : SetInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetoid.carrier)
      ⟨SetoidFun.id X.toSetoid.carrier, SetoidFun.isInverse_id X.toSetoid.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetInvCat.{u}) :
    homMk (SetoidFun.id X.toSetoid.carrier)
      ⟨SetoidFun.id X.toSetoid.carrier, SetoidFun.isInverse_id X.toSetoid.carrier⟩ =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetInvCat.{u}}
    {f : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    {g : SetoidFun Y.toSetoid.carrier Z.toSetoid.carrier}
    (hf : ∃ fi, SetoidFun.IsInverse fi f) (hg : ∃ gi, SetoidFun.IsInverse gi g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fi, hfi⟩ := hf; let ⟨gi, hgi⟩ := hg; ⟨fi.comp gi, hgi.comp hfi⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetInvCat.{u}}
    {f g : SetoidFun X.toSetoid.carrier Y.toSetoid.carrier}
    (hf : ∃ fi, SetoidFun.IsInverse fi f) (hg : ∃ gi, SetoidFun.IsInverse gi g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetInvCat

/-! ### Categories `(SetIneq, Fun)` and `(SetExtIneq, Fun)` (`prp: adj`, `def: invcats`) -/

/-- Bundled object of `(SetIneq, Fun)`, sets with an inequality and `SetoidFun` morphisms. -/
@[ext] structure SetIneqFunCat : Type (u + 1) where
  /-- The underlying set with an inequality in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}

namespace SetIneqFunCat
/-- Constructs an object of `SetIneqFunCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqFunCat.{u} := ⟨SetIneqCat.of X⟩
/-- The category `(SetIneq, Fun)` of sets with an inequality and `SetoidFun` morphisms modulo
pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetIneqFunCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetIneq.carrier) (fun _ ↦ True) (fun _ ↦ trivial)
    (fun _ _ ↦ trivial)
/-- Quotient morphism constructor in `SetIneqFunCat`. -/
def homMk {X Y : SetIneqFunCat.{u}}
    (f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier) : X ⟶ Y :=
  Quotient.mk _ ⟨f, trivial⟩
/-- Definitional characterization of `𝟙 X` in `SetIneqFunCat`. -/
theorem id_def (X : SetIneqFunCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetIneq.carrier) := rfl
@[simp] theorem homMk_id (X : SetIneqFunCat.{u}) :
    homMk (SetoidFun.id X.toSetIneq.carrier) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqFunCat.{u}}
    (f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier)
    (g : SetoidFun Y.toSetIneq.carrier Z.toSetIneq.carrier) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqFunCat.{u}}
    (f g : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier) :
    homMk f = homMk g ↔ f ≈ g := Quotient.eq
end SetIneqFunCat

/-- Bundled object of `(SetExtIneq, Fun)`, sets with an extensional inequality and `SetoidFun`
morphisms. -/
@[ext] structure SetExtIneqFunCat : Type (u + 1) where
  /-- The underlying set with an extensional inequality in `SetExtIneqCat`. -/
  toSetExtIneq : SetExtIneqCat.{u}

namespace SetExtIneqFunCat
/-- Constructs an object of `SetExtIneqFunCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqFunCat.{u} :=
  ⟨SetExtIneqCat.of X⟩
/-- The category `(SetExtIneq, Fun)` of sets with an extensional inequality and `SetoidFun`
morphisms modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetExtIneqFunCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetExtIneq.toSetIneq.carrier)
    (fun _ ↦ True) (fun _ ↦ trivial) (fun _ _ ↦ trivial)
/-- Quotient morphism constructor in `SetExtIneqFunCat`. -/
def homMk {X Y : SetExtIneqFunCat.{u}}
    (f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier) :
    X ⟶ Y := Quotient.mk _ ⟨f, trivial⟩
/-- Definitional characterization of `𝟙 X` in `SetExtIneqFunCat`. -/
theorem id_def (X : SetExtIneqFunCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier) := rfl
@[simp] theorem homMk_id (X : SetExtIneqFunCat.{u}) :
    homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier) = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqFunCat.{u}}
    (f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier)
    (g : SetoidFun Y.toSetExtIneq.toSetIneq.carrier Z.toSetExtIneq.toSetIneq.carrier) :
    homMk f ≫ homMk g = homMk (g.comp f) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqFunCat.{u}}
    (f g : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier) :
    homMk f = homMk g ↔ f ≈ g := Quotient.eq
end SetExtIneqFunCat

/-- Bundled object of `(SetIneq, LeftInv)`, sets with an inequality and `SetoidFun`s admitting a
left inverse `SetoidFun`. -/
@[ext] structure SetIneqLeftInvCat : Type (u + 1) where
  /-- The underlying set with an inequality in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}

namespace SetIneqLeftInvCat
/-- Constructs an object of `SetIneqLeftInvCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqLeftInvCat.{u} := ⟨SetIneqCat.of X⟩
/-- The category `(SetIneq, LeftInv)` of sets with an inequality and functions with a left
inverse modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetIneqLeftInvCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetIneq.carrier)
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsLeftInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isLeftInverse_id X.carrier⟩)
    (fun ⟨gl, hgl⟩ ⟨fl, hfl⟩ ↦ ⟨fl.comp gl, hgl.comp hfl⟩)
/-- Quotient morphism constructor in `SetIneqLeftInvCat`. -/
def homMk {X Y : SetIneqLeftInvCat.{u}}
    (f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier)
    (hf : ∃ g, SetoidFun.IsLeftInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetIneqLeftInvCat`. -/
theorem id_def (X : SetIneqLeftInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isLeftInverse_id X.toSetIneq.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetIneqLeftInvCat.{u}) :
    homMk (SetoidFun.id X.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isLeftInverse_id X.toSetIneq.carrier⟩ =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqLeftInvCat.{u}}
    {f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier}
    {g : SetoidFun Y.toSetIneq.carrier Z.toSetIneq.carrier}
    (hf : ∃ fl, SetoidFun.IsLeftInverse fl f)
    (hg : ∃ gl, SetoidFun.IsLeftInverse gl g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fl, hfl⟩ := hf; let ⟨gl, hgl⟩ := hg; ⟨fl.comp gl, hgl.comp hfl⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqLeftInvCat.{u}}
    {f g : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier}
    (hf : ∃ fl, SetoidFun.IsLeftInverse fl f)
    (hg : ∃ gl, SetoidFun.IsLeftInverse gl g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetIneqLeftInvCat

/-- Bundled object of `(SetExtIneq, LeftInv)`, sets with an extensional inequality and `SetoidFun`s
admitting a left inverse `SetoidFun`. -/
@[ext] structure SetExtIneqLeftInvCat : Type (u + 1) where
  /-- The underlying set with an extensional inequality in `SetExtIneqCat`. -/
  toSetExtIneq : SetExtIneqCat.{u}

namespace SetExtIneqLeftInvCat
/-- Constructs an object of `SetExtIneqLeftInvCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqLeftInvCat.{u} :=
  ⟨SetExtIneqCat.of X⟩
/-- The category `(SetExtIneq, LeftInv)` of sets with an extensional inequality and functions with
a left inverse modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetExtIneqLeftInvCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetExtIneq.toSetIneq.carrier)
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsLeftInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isLeftInverse_id X.carrier⟩)
    (fun ⟨gl, hgl⟩ ⟨fl, hfl⟩ ↦ ⟨fl.comp gl, hgl.comp hfl⟩)
/-- Quotient morphism constructor in `SetExtIneqLeftInvCat`. -/
def homMk {X Y : SetExtIneqLeftInvCat.{u}}
    (f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier)
    (hf : ∃ g, SetoidFun.IsLeftInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetExtIneqLeftInvCat`. -/
theorem id_def (X : SetExtIneqLeftInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isLeftInverse_id X.toSetExtIneq.toSetIneq.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetExtIneqLeftInvCat.{u}) :
    homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isLeftInverse_id X.toSetExtIneq.toSetIneq.carrier⟩ = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqLeftInvCat.{u}}
    {f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier}
    {g : SetoidFun Y.toSetExtIneq.toSetIneq.carrier Z.toSetExtIneq.toSetIneq.carrier}
    (hf : ∃ fl, SetoidFun.IsLeftInverse fl f)
    (hg : ∃ gl, SetoidFun.IsLeftInverse gl g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fl, hfl⟩ := hf; let ⟨gl, hgl⟩ := hg; ⟨fl.comp gl, hgl.comp hfl⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqLeftInvCat.{u}}
    {f g : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier}
    (hf : ∃ fl, SetoidFun.IsLeftInverse fl f)
    (hg : ∃ gl, SetoidFun.IsLeftInverse gl g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetExtIneqLeftInvCat

/-- Bundled object of `(SetIneq, RightInv)`, sets with an inequality and `SetoidFun`s admitting a
right inverse `SetoidFun`. -/
@[ext] structure SetIneqRightInvCat : Type (u + 1) where
  /-- The underlying set with an inequality in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}

namespace SetIneqRightInvCat
/-- Constructs an object of `SetIneqRightInvCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqRightInvCat.{u} := ⟨SetIneqCat.of X⟩
/-- The category `(SetIneq, RightInv)` of sets with an inequality and functions with a right
inverse modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetIneqRightInvCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetIneq.carrier)
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsRightInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isRightInverse_id X.carrier⟩)
    (fun ⟨gr, hgr⟩ ⟨fr, hfr⟩ ↦ ⟨fr.comp gr, hgr.comp hfr⟩)
/-- Quotient morphism constructor in `SetIneqRightInvCat`. -/
def homMk {X Y : SetIneqRightInvCat.{u}}
    (f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier)
    (hf : ∃ g, SetoidFun.IsRightInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetIneqRightInvCat`. -/
theorem id_def (X : SetIneqRightInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isRightInverse_id X.toSetIneq.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetIneqRightInvCat.{u}) :
    homMk (SetoidFun.id X.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isRightInverse_id X.toSetIneq.carrier⟩ =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqRightInvCat.{u}}
    {f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier}
    {g : SetoidFun Y.toSetIneq.carrier Z.toSetIneq.carrier}
    (hf : ∃ fr, SetoidFun.IsRightInverse fr f)
    (hg : ∃ gr, SetoidFun.IsRightInverse gr g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fr, hfr⟩ := hf; let ⟨gr, hgr⟩ := hg; ⟨fr.comp gr, hgr.comp hfr⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqRightInvCat.{u}}
    {f g : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier}
    (hf : ∃ fr, SetoidFun.IsRightInverse fr f)
    (hg : ∃ gr, SetoidFun.IsRightInverse gr g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetIneqRightInvCat

/-- Bundled object of `(SetExtIneq, RightInv)`, sets with an extensional inequality and `SetoidFun`s
admitting a right inverse `SetoidFun`. -/
@[ext] structure SetExtIneqRightInvCat : Type (u + 1) where
  /-- The underlying set with an extensional inequality in `SetExtIneqCat`. -/
  toSetExtIneq : SetExtIneqCat.{u}

namespace SetExtIneqRightInvCat
/-- Constructs an object of `SetExtIneqRightInvCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqRightInvCat.{u} :=
  ⟨SetExtIneqCat.of X⟩
/-- The category `(SetExtIneq, RightInv)` of sets with an extensional inequality and functions with
a right inverse modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetExtIneqRightInvCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetExtIneq.toSetIneq.carrier)
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsRightInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isRightInverse_id X.carrier⟩)
    (fun ⟨gr, hgr⟩ ⟨fr, hfr⟩ ↦ ⟨fr.comp gr, hgr.comp hfr⟩)
/-- Quotient morphism constructor in `SetExtIneqRightInvCat`. -/
def homMk {X Y : SetExtIneqRightInvCat.{u}}
    (f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier)
    (hf : ∃ g, SetoidFun.IsRightInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetExtIneqRightInvCat`. -/
theorem id_def (X : SetExtIneqRightInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isRightInverse_id X.toSetExtIneq.toSetIneq.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetExtIneqRightInvCat.{u}) :
    homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isRightInverse_id X.toSetExtIneq.toSetIneq.carrier⟩ = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqRightInvCat.{u}}
    {f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier}
    {g : SetoidFun Y.toSetExtIneq.toSetIneq.carrier Z.toSetExtIneq.toSetIneq.carrier}
    (hf : ∃ fr, SetoidFun.IsRightInverse fr f)
    (hg : ∃ gr, SetoidFun.IsRightInverse gr g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fr, hfr⟩ := hf; let ⟨gr, hgr⟩ := hg; ⟨fr.comp gr, hgr.comp hfr⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqRightInvCat.{u}}
    {f g : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier}
    (hf : ∃ fr, SetoidFun.IsRightInverse fr f)
    (hg : ∃ gr, SetoidFun.IsRightInverse gr g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetExtIneqRightInvCat

/-- Bundled object of `(SetIneq, Inv)`, sets with an inequality and `SetoidFun`s admitting a
two-sided inverse `SetoidFun`. -/
@[ext] structure SetIneqInvCat : Type (u + 1) where
  /-- The underlying set with an inequality in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}

namespace SetIneqInvCat
/-- Constructs an object of `SetIneqInvCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqInvCat.{u} := ⟨SetIneqCat.of X⟩
/-- The category `(SetIneq, Inv)` of sets with an inequality and invertible functions modulo
pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetIneqInvCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetIneq.carrier)
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isInverse_id X.carrier⟩)
    (fun ⟨gi, hgi⟩ ⟨fi, hfi⟩ ↦ ⟨fi.comp gi, hgi.comp hfi⟩)
/-- Quotient morphism constructor in `SetIneqInvCat`. -/
def homMk {X Y : SetIneqInvCat.{u}}
    (f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier)
    (hf : ∃ g, SetoidFun.IsInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetIneqInvCat`. -/
theorem id_def (X : SetIneqInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isInverse_id X.toSetIneq.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetIneqInvCat.{u}) :
    homMk (SetoidFun.id X.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isInverse_id X.toSetIneq.carrier⟩ =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqInvCat.{u}}
    {f : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier}
    {g : SetoidFun Y.toSetIneq.carrier Z.toSetIneq.carrier}
    (hf : ∃ fi, SetoidFun.IsInverse fi f)
    (hg : ∃ gi, SetoidFun.IsInverse gi g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fi, hfi⟩ := hf; let ⟨gi, hgi⟩ := hg; ⟨fi.comp gi, hgi.comp hfi⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqInvCat.{u}}
    {f g : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier}
    (hf : ∃ fi, SetoidFun.IsInverse fi f)
    (hg : ∃ gi, SetoidFun.IsInverse gi g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetIneqInvCat

/-- Bundled object of `(SetExtIneq, Inv)`, sets with an extensional inequality and `SetoidFun`s
admitting a two-sided inverse `SetoidFun`. -/
@[ext] structure SetExtIneqInvCat : Type (u + 1) where
  /-- The underlying set with an extensional inequality in `SetExtIneqCat`. -/
  toSetExtIneq : SetExtIneqCat.{u}

namespace SetExtIneqInvCat
/-- Constructs an object of `SetExtIneqInvCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqInvCat.{u} :=
  ⟨SetExtIneqCat.of X⟩
/-- The category `(SetExtIneq, Inv)` of sets with an extensional inequality and invertible functions
modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetExtIneqInvCat.{u} :=
  setoidSubCategory (fun X ↦ SetoidCat.of X.toSetExtIneq.toSetIneq.carrier)
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsInverse f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isInverse_id X.carrier⟩)
    (fun ⟨gi, hgi⟩ ⟨fi, hfi⟩ ↦ ⟨fi.comp gi, hgi.comp hfi⟩)
/-- Quotient morphism constructor in `SetExtIneqInvCat`. -/
def homMk {X Y : SetExtIneqInvCat.{u}}
    (f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier)
    (hf : ∃ g, SetoidFun.IsInverse g f) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetExtIneqInvCat`. -/
theorem id_def (X : SetExtIneqInvCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isInverse_id X.toSetExtIneq.toSetIneq.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetExtIneqInvCat.{u}) :
    homMk (SetoidFun.id X.toSetExtIneq.toSetIneq.carrier)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isInverse_id X.toSetExtIneq.toSetIneq.carrier⟩ = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqInvCat.{u}}
    {f : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier}
    {g : SetoidFun Y.toSetExtIneq.toSetIneq.carrier Z.toSetExtIneq.toSetIneq.carrier}
    (hf : ∃ fi, SetoidFun.IsInverse fi f)
    (hg : ∃ gi, SetoidFun.IsInverse gi g) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fi, hfi⟩ := hf; let ⟨gi, hgi⟩ := hg; ⟨fi.comp gi, hgi.comp hfi⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqInvCat.{u}}
    {f g : SetoidFun X.toSetExtIneq.toSetIneq.carrier Y.toSetExtIneq.toSetIneq.carrier}
    (hf : ∃ fi, SetoidFun.IsInverse fi f)
    (hg : ∃ gi, SetoidFun.IsInverse gi g) :
    homMk f hf = homMk g hg ↔ f ≈ g := Quotient.eq
end SetExtIneqInvCat

/-! ### Categories `(SetIneq, Adj)` and `(SetExtIneq, Adj)` (`def: invcats`) -/

/-- Bundled object of `(SetIneq, Adj)`, sets with an inequality and strongly extensional functions
admitting a left inequality-adjoint `SetoidFun`. -/
@[ext] structure SetIneqAdjCat : Type (u + 1) where
  /-- The underlying set with an inequality in `SetIneqCat`. -/
  toSetIneq : SetIneqCat.{u}

namespace SetIneqAdjCat
/-- Constructs an object of `SetIneqAdjCat` from an `Ineq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] : SetIneqAdjCat.{u} := ⟨SetIneqCat.of X⟩
/-- The category `(SetIneq, Adj)` of sets with an inequality and strongly extensional functions
with a left inequality-adjoint modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetIneqAdjCat.{u} :=
  strExtSubCategory toSetIneq
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsLeftIneqAdjoint f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isLeftIneqAdjoint_id X.carrier⟩)
    (fun ⟨gl, hgl⟩ ⟨fl, hfl⟩ ↦ ⟨fl.comp gl, hgl.comp hfl⟩)
/-- Quotient morphism constructor in `SetIneqAdjCat`. -/
def homMk {X Y : SetIneqAdjCat.{u}} (f : StrExtFun X.toSetIneq Y.toSetIneq)
    (hf : ∃ g, SetoidFun.IsLeftIneqAdjoint g f.toSetoidFun) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetIneqAdjCat`. -/
theorem id_def (X : SetIneqAdjCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X.toSetIneq)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isLeftIneqAdjoint_id X.toSetIneq.carrier⟩ :=
  rfl
@[simp] theorem homMk_id (X : SetIneqAdjCat.{u}) :
    homMk (StrExtFun.id X.toSetIneq)
      ⟨SetoidFun.id X.toSetIneq.carrier, SetoidFun.isLeftIneqAdjoint_id X.toSetIneq.carrier⟩ =
      (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetIneqAdjCat.{u}}
    {f : StrExtFun X.toSetIneq Y.toSetIneq} {g : StrExtFun Y.toSetIneq Z.toSetIneq}
    (hf : ∃ fl, SetoidFun.IsLeftIneqAdjoint fl f.toSetoidFun)
    (hg : ∃ gl, SetoidFun.IsLeftIneqAdjoint gl g.toSetoidFun) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fl, hfl⟩ := hf; let ⟨gl, hgl⟩ := hg; ⟨fl.comp gl, hgl.comp hfl⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetIneqAdjCat.{u}}
    {f g : StrExtFun X.toSetIneq Y.toSetIneq}
    (hf : ∃ fl, SetoidFun.IsLeftIneqAdjoint fl f.toSetoidFun)
    (hg : ∃ gl, SetoidFun.IsLeftIneqAdjoint gl g.toSetoidFun) :
    homMk f hf = homMk g hg ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq
end SetIneqAdjCat

/-- Bundled object of `(SetExtIneq, Adj)`, sets with an extensional inequality and strongly
extensional functions admitting a left inequality-adjoint `SetoidFun`. -/
@[ext] structure SetExtIneqAdjCat : Type (u + 1) where
  /-- The underlying set with an extensional inequality in `SetExtIneqCat`. -/
  toSetExtIneq : SetExtIneqCat.{u}

namespace SetExtIneqAdjCat
/-- Constructs an object of `SetExtIneqAdjCat` from an `IsExtIneq` carrier. -/
@[reducible] def of (X : Type u) [Ineq X] [IsExtIneq X] : SetExtIneqAdjCat.{u} :=
  ⟨SetExtIneqCat.of X⟩
/-- The category `(SetExtIneq, Adj)` of sets with an extensional inequality and strongly
extensional functions with a left inequality-adjoint modulo pointwise setoid equivalence. -/
instance instCategory : Category.{u} SetExtIneqAdjCat.{u} :=
  strExtSubCategory (fun X ↦ X.toSetExtIneq.toSetIneq)
    (fun {X Y} f ↦ ∃ g : SetoidFun Y.carrier X.carrier, g.IsLeftIneqAdjoint f)
    (fun X ↦ ⟨SetoidFun.id X.carrier, SetoidFun.isLeftIneqAdjoint_id X.carrier⟩)
    (fun ⟨gl, hgl⟩ ⟨fl, hfl⟩ ↦ ⟨fl.comp gl, hgl.comp hfl⟩)
/-- Quotient morphism constructor in `SetExtIneqAdjCat`. -/
def homMk {X Y : SetExtIneqAdjCat.{u}}
    (f : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq)
    (hf : ∃ g, SetoidFun.IsLeftIneqAdjoint g f.toSetoidFun) : X ⟶ Y := Quotient.mk _ ⟨f, hf⟩
/-- Definitional characterization of `𝟙 X` in `SetExtIneqAdjCat`. -/
theorem id_def (X : SetExtIneqAdjCat.{u}) :
    (𝟙 X : X ⟶ X) = homMk (StrExtFun.id X.toSetExtIneq.toSetIneq)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isLeftIneqAdjoint_id X.toSetExtIneq.toSetIneq.carrier⟩ := rfl
@[simp] theorem homMk_id (X : SetExtIneqAdjCat.{u}) :
    homMk (StrExtFun.id X.toSetExtIneq.toSetIneq)
      ⟨SetoidFun.id X.toSetExtIneq.toSetIneq.carrier,
       SetoidFun.isLeftIneqAdjoint_id X.toSetExtIneq.toSetIneq.carrier⟩ = (𝟙 X : X ⟶ X) := rfl
@[simp] theorem homMk_comp {X Y Z : SetExtIneqAdjCat.{u}}
    {f : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq}
    {g : StrExtFun Y.toSetExtIneq.toSetIneq Z.toSetExtIneq.toSetIneq}
    (hf : ∃ fl, SetoidFun.IsLeftIneqAdjoint fl f.toSetoidFun)
    (hg : ∃ gl, SetoidFun.IsLeftIneqAdjoint gl g.toSetoidFun) :
    homMk f hf ≫ homMk g hg = homMk (g.comp f)
      (let ⟨fl, hfl⟩ := hf; let ⟨gl, hgl⟩ := hg; ⟨fl.comp gl, hgl.comp hfl⟩) := rfl
@[simp, grind =] theorem homMk_eq_iff {X Y : SetExtIneqAdjCat.{u}}
    {f g : StrExtFun X.toSetExtIneq.toSetIneq Y.toSetExtIneq.toSetIneq}
    (hf : ∃ fl, SetoidFun.IsLeftIneqAdjoint fl f.toSetoidFun)
    (hg : ∃ gl, SetoidFun.IsLeftIneqAdjoint gl g.toSetoidFun) :
    homMk f hf = homMk g hg ↔ f.toSetoidFun ≈ g.toSetoidFun := Quotient.eq
end SetExtIneqAdjCat

/-! ### Concrete non-vacuity morphisms on `Bool`, `ℕ`, and `ℝ` -/

section ConcreteMorphisms

/-- Successor on `ℕ` as a `SetoidFun`. -/
def natSuccSetoidFun : SetoidFun ℕ ℕ := ⟨Nat.succ, fun h ↦ congrArg Nat.succ h⟩
@[simp, grind =] theorem natSuccSetoidFun_apply (n : ℕ) : natSuccSetoidFun n = n + 1 := rfl

/-- Predecessor on `ℕ` as a `SetoidFun`. -/
def natPredSetoidFun : SetoidFun ℕ ℕ := ⟨Nat.pred, fun h ↦ congrArg Nat.pred h⟩
@[simp, grind =] theorem natPredSetoidFun_apply (n : ℕ) : natPredSetoidFun n = n - 1 := rfl

/-- Boolean-to-natural embedding `b ↦ if b then 1 else 0` as a `SetoidFun`. -/
def boolToNatSetoidFun : SetoidFun Bool ℕ :=
  ⟨fun b ↦ if b then 1 else 0, fun h ↦ by cases h; rfl⟩
@[simp, grind =] theorem boolToNatSetoidFun_apply (b : Bool) :
    boolToNatSetoidFun b = if b then 1 else 0 := rfl

/-- Positivity indicator `n ↦ decide (0 < n)` from `ℕ` to `Bool` as a `SetoidFun`. -/
def natPosSetoidFun : SetoidFun ℕ Bool :=
  ⟨fun n ↦ decide (0 < n), fun h ↦ by cases h; rfl⟩
@[simp, grind =] theorem natPosSetoidFun_apply (n : ℕ) : natPosSetoidFun n = decide (0 < n) := rfl

/-- Boolean negation `Bool.not` as a `SetoidFun`. -/
def boolNotSetoidFun : SetoidFun Bool Bool := ⟨Bool.not, fun h ↦ congrArg Bool.not h⟩
@[simp, grind =] theorem boolNotSetoidFun_apply (b : Bool) : boolNotSetoidFun b = !b := rfl

/-- Unit shift `x ↦ x + 1` on `ℝ` as a `SetoidFun`. -/
def realShiftSetoidFun : SetoidFun ℝ ℝ := ⟨fun x ↦ x + 1, fun h ↦ congrArg (· + 1) h⟩
@[simp, grind =] theorem realShiftSetoidFun_apply (x : ℝ) : realShiftSetoidFun x = x + 1 := rfl

/-- Reverse unit shift `x ↦ x - 1` on `ℝ` as a `SetoidFun`. -/
def realUnshiftSetoidFun : SetoidFun ℝ ℝ := ⟨fun x ↦ x - 1, fun h ↦ congrArg (· - 1) h⟩
@[simp, grind =] theorem realUnshiftSetoidFun_apply (x : ℝ) :
    realUnshiftSetoidFun x = x - 1 := rfl

/-- Natural-number coercion `(↑· : ℕ → ℝ)` as a `SetoidFun`. -/
def natToRealSetoidFun : SetoidFun ℕ ℝ := ⟨Nat.cast, fun h ↦ congrArg Nat.cast h⟩
@[simp, grind =] theorem natToRealSetoidFun_apply (n : ℕ) : natToRealSetoidFun n = (n : ℝ) := rfl

/-- Non-identity embedding / strong-injection / right-invertible morphism properties of
`natSuccSetoidFun` on `ℕ`. -/
theorem natSuccSetoidFun_properties :
    natSuccSetoidFun.IsStronglyExtensional ∧ natSuccSetoidFun.IsStrongInj ∧
    natPredSetoidFun.IsRightInverse natSuccSetoidFun ∧
    (SetoidCat.homMk natSuccSetoidFun : SetoidCat.of ℕ ⟶ SetoidCat.of ℕ) ≠
      𝟙 (SetoidCat.of ℕ) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro m n h hmn; exact h (congrArg Nat.succ hmn)
  · intro m n h; exact Nat.succ_ne_succ_iff.mpr h
  · intro m n h; exact Nat.succ.inj h
  · intro n; simp
  · intro heq
    rw [← SetoidCat.homMk_id (SetoidCat.of ℕ)] at heq
    have h0 := (SetoidCat.homMk_eq_iff (X := SetoidCat.of ℕ) (Y := SetoidCat.of ℕ)
      natSuccSetoidFun (SetoidFun.id ℕ)).mp heq 0
    simp at h0

/-- Non-identity surjection / left-invertible morphism properties of `natPredSetoidFun` on `ℕ`. -/
theorem natPredSetoidFun_properties :
    natPredSetoidFun.IsStronglyExtensional ∧ natPredSetoidFun.IsSurjection ∧
    natSuccSetoidFun.IsLeftInverse natPredSetoidFun ∧
    (SetoidCat.homMk natPredSetoidFun : SetoidCat.of ℕ ⟶ SetoidCat.of ℕ) ≠
      𝟙 (SetoidCat.of ℕ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n h hmn; exact h (congrArg Nat.pred hmn)
  · intro n; exact ⟨n + 1, by simp⟩
  · intro n; simp
  · intro heq
    rw [← SetoidCat.homMk_id (SetoidCat.of ℕ)] at heq
    have h1 := (SetoidCat.homMk_eq_iff (X := SetoidCat.of ℕ) (Y := SetoidCat.of ℕ)
      natPredSetoidFun (SetoidFun.id ℕ)).mp heq 1
    simp at h1

/-- Properties of `boolToNatSetoidFun` and `natPosSetoidFun` between distinct carriers `Bool` and
`ℕ`: strong injection with right inverse vs. surjection with left inverse. -/
theorem boolToNat_natPos_properties :
    boolToNatSetoidFun.IsStronglyExtensional ∧ boolToNatSetoidFun.IsStrongInj ∧
    natPosSetoidFun.IsRightInverse boolToNatSetoidFun ∧ natPosSetoidFun.IsStronglyExtensional ∧
    natPosSetoidFun.IsSurjection ∧ boolToNatSetoidFun.IsLeftInverse natPosSetoidFun := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b h hab; exact h (congrArg boolToNatSetoidFun hab)
  · intro a b h; cases a <;> cases b <;> simp_all
  · intro a b h; cases a <;> cases b <;> simp_all
  · intro a; cases a <;> simp
  · intro m n h hmn; exact h (congrArg natPosSetoidFun hmn)
  · intro b; cases b
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · intro b; cases b <;> simp

/-- `boolNotSetoidFun` is a non-identity morphism on `Bool` inhabiting `SetExtIneqInvCat` and
`SetExtIneqAdjCat`. -/
theorem boolNotSetoidFun_properties :
    boolNotSetoidFun.IsStronglyExtensional ∧ boolNotSetoidFun.IsStrongInj ∧
    boolNotSetoidFun.IsInverse boolNotSetoidFun ∧
    boolNotSetoidFun.IsLeftIneqAdjoint boolNotSetoidFun ∧
    (SetExtIneqInvCat.homMk boolNotSetoidFun
      ⟨boolNotSetoidFun, ⟨fun b ↦ Bool.not_not b, fun b ↦ Bool.not_not b⟩⟩ :
      SetExtIneqInvCat.of Bool ⟶ SetExtIneqInvCat.of Bool) ≠ 𝟙 (SetExtIneqInvCat.of Bool) ∧
    (SetExtIneqAdjCat.homMk ⟨boolNotSetoidFun, fun _ _ h heq ↦ h (congrArg Bool.not heq)⟩
      ⟨boolNotSetoidFun, SetoidFun.isInverse_isLeftIneqAdjoint
        (fun _ _ h heq ↦ h (congrArg Bool.not heq)) (fun _ _ h heq ↦ h (congrArg Bool.not heq))
        ⟨fun b ↦ Bool.not_not b, fun b ↦ Bool.not_not b⟩⟩ :
      SetExtIneqAdjCat.of Bool ⟶ SetExtIneqAdjCat.of Bool) ≠ 𝟙 (SetExtIneqAdjCat.of Bool) := by
  have hse : boolNotSetoidFun.IsStronglyExtensional := fun _ _ h hab ↦ h (congrArg Bool.not hab)
  have hinv : boolNotSetoidFun.IsInverse boolNotSetoidFun :=
    ⟨fun b ↦ Bool.not_not b, fun b ↦ Bool.not_not b⟩
  refine ⟨hse, ⟨?_, ?_⟩, hinv, ?_, ?_, ?_⟩
  · intro a b h; cases a <;> cases b <;> simp_all
  · intro a b h; cases a <;> cases b <;> simp_all
  · exact SetoidFun.isInverse_isLeftIneqAdjoint hse hse hinv
  · intro heq
    have h0 := (SetExtIneqInvCat.homMk_eq_iff _ _).mp heq false
    change boolNotSetoidFun false = SetoidFun.id Bool false at h0
    simp at h0
  · intro heq
    have h0 := (SetExtIneqAdjCat.homMk_eq_iff _ _).mp heq false
    change boolNotSetoidFun false = SetoidFun.id Bool false at h0
    simp at h0

/-- `realShiftSetoidFun` (`x ↦ x + 1`) is strongly extensional on `ℝ`. -/
theorem realShiftSetoidFun_isStronglyExtensional : realShiftSetoidFun.IsStronglyExtensional := by
  intro x x' h
  rw [Real.ineq_iff_abs_pos] at h ⊢
  have hsub : realShiftSetoidFun x - realShiftSetoidFun x' = x - x' := by
    simp only [realShiftSetoidFun_apply]; ring
  rwa [← hsub]

/-- `realUnshiftSetoidFun` (`x ↦ x - 1`) is strongly extensional on `ℝ`. -/
theorem realUnshiftSetoidFun_isStronglyExtensional :
    realUnshiftSetoidFun.IsStronglyExtensional := by
  intro y y' h
  rw [Real.ineq_iff_abs_pos] at h ⊢
  have hsub : realUnshiftSetoidFun y - realUnshiftSetoidFun y' = y - y' := by
    simp only [realUnshiftSetoidFun_apply]; ring
  rwa [← hsub]

/-- `realShiftSetoidFun` (`x ↦ x + 1`) is a non-identity morphism on `ℝ` inhabiting
`SetExtIneqInvCat` and `SetExtIneqAdjCat`. -/
theorem realShiftSetoidFun_properties :
    realShiftSetoidFun.IsStronglyExtensional ∧ realShiftSetoidFun.IsStrongInj ∧
    realShiftSetoidFun.IsSurjection ∧ realUnshiftSetoidFun.IsInverse realShiftSetoidFun ∧
    realUnshiftSetoidFun.IsLeftIneqAdjoint realShiftSetoidFun ∧
    (SetExtIneqAdjCat.homMk ⟨realShiftSetoidFun, realShiftSetoidFun_isStronglyExtensional⟩
      ⟨realUnshiftSetoidFun, SetoidFun.isInverse_isLeftIneqAdjoint
        realShiftSetoidFun_isStronglyExtensional realUnshiftSetoidFun_isStronglyExtensional
        ⟨fun y ↦ by simp, fun x ↦ by simp⟩⟩ :
      SetExtIneqAdjCat.of ℝ ⟶ SetExtIneqAdjCat.of ℝ) ≠ 𝟙 (SetExtIneqAdjCat.of ℝ) := by
  have hinv : realUnshiftSetoidFun.IsInverse realShiftSetoidFun :=
    ⟨fun y ↦ by simp, fun x ↦ by simp⟩
  refine ⟨realShiftSetoidFun_isStronglyExtensional, ⟨?_, ?_⟩, ?_, hinv, ?_, ?_⟩
  · intro x x' h; simpa [Real.ineq_iff_abs_pos] using h
  · intro x x' h; exact add_right_cancel h
  · intro y; exact ⟨y - 1, by simp⟩
  · exact SetoidFun.isInverse_isLeftIneqAdjoint realShiftSetoidFun_isStronglyExtensional
      realUnshiftSetoidFun_isStronglyExtensional hinv
  · intro heq
    have h0 := (SetExtIneqAdjCat.homMk_eq_iff _ _).mp heq (0 : ℝ)
    change realShiftSetoidFun 0 = SetoidFun.id ℝ 0 at h0
    simp at h0

/-- `natToRealSetoidFun` is a strongly extensional strong injection from `ℕ` to `ℝ`. -/
theorem natToRealSetoidFun_properties :
    natToRealSetoidFun.IsStronglyExtensional ∧ natToRealSetoidFun.IsStrongInj := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro m n h hmn
    rw [Real.ineq_iff_abs_pos, natToRealSetoidFun_apply, natToRealSetoidFun_apply, abs_pos,
      sub_ne_zero] at h
    exact h (congrArg Nat.cast hmn)
  · intro m n h
    rw [Real.ineq_iff_abs_pos, natToRealSetoidFun_apply, natToRealSetoidFun_apply, abs_pos,
      sub_ne_zero]
    exact fun hcast ↦ h (Nat.cast_injective hcast)
  · intro m n h; exact Nat.cast_injective h

/-- Non-vacuity morphism in `SetEmbCat` from `Bool` to `ℕ`. -/
def boolToNatEmbHom : SetEmbCat.of Bool ⟶ SetEmbCat.of ℕ :=
  SetEmbCat.homMk boolToNatSetoidFun boolToNat_natPos_properties.2.1.2

/-- Non-vacuity morphism in `SetSurjCat` from `ℕ` to `Bool`. -/
def natPosSurjHom : SetSurjCat.of ℕ ⟶ SetSurjCat.of Bool :=
  SetSurjCat.homMk natPosSetoidFun boolToNat_natPos_properties.2.2.2.2.1

/-- Non-vacuity morphism in `SetLeftInvCat` from `ℕ` to `Bool`. -/
def natPosLeftInvHom : SetLeftInvCat.of ℕ ⟶ SetLeftInvCat.of Bool :=
  SetLeftInvCat.homMk natPosSetoidFun ⟨boolToNatSetoidFun, boolToNat_natPos_properties.2.2.2.2.2⟩

/-- Non-vacuity morphism in `SetRightInvCat` from `Bool` to `ℕ`. -/
def boolToNatRightInvHom : SetRightInvCat.of Bool ⟶ SetRightInvCat.of ℕ :=
  SetRightInvCat.homMk boolToNatSetoidFun ⟨natPosSetoidFun, boolToNat_natPos_properties.2.2.1⟩

/-- Non-vacuity morphism in `SetInvCat` on `Bool`. -/
def boolNotInvHom : SetInvCat.of Bool ⟶ SetInvCat.of Bool :=
  SetInvCat.homMk boolNotSetoidFun ⟨boolNotSetoidFun, boolNotSetoidFun_properties.2.2.1⟩

/-- Non-vacuity morphism in `SetExtIneqFunCat` from `ℕ` to `ℝ`. -/
def natToRealExtIneqFunHom : SetExtIneqFunCat.of ℕ ⟶ SetExtIneqFunCat.of ℝ :=
  SetExtIneqFunCat.homMk natToRealSetoidFun

/-- Non-vacuity morphism in `SetIneqInjCat` and `SetExtIneqInjCat` from `ℕ` to `ℝ`. -/
def natToRealExtIneqInjHom : SetExtIneqInjCat.of ℕ ⟶ SetExtIneqInjCat.of ℝ :=
  SetExtIneqInjCat.homMk ⟨natToRealSetoidFun, natToRealSetoidFun_properties.1⟩
    natToRealSetoidFun_properties.2.1

/-- Non-vacuity morphism in `SetIneqStrInjCat` and `SetExtIneqStrInjCat` from `ℕ` to `ℝ`. -/
def natToRealExtIneqStrInjHom : SetExtIneqStrInjCat.of ℕ ⟶ SetExtIneqStrInjCat.of ℝ :=
  SetExtIneqStrInjCat.homMk ⟨natToRealSetoidFun, natToRealSetoidFun_properties.1⟩
    natToRealSetoidFun_properties.2

/-- Non-vacuity morphism in `SetExtIneqLeftInvCat` from `ℕ` to `Bool`. -/
def natPosExtIneqLeftInvHom : SetExtIneqLeftInvCat.of ℕ ⟶ SetExtIneqLeftInvCat.of Bool :=
  SetExtIneqLeftInvCat.homMk natPosSetoidFun
    ⟨boolToNatSetoidFun, boolToNat_natPos_properties.2.2.2.2.2⟩

/-- Non-vacuity morphism in `SetExtIneqRightInvCat` from `Bool` to `ℕ`. -/
def boolToNatExtIneqRightInvHom : SetExtIneqRightInvCat.of Bool ⟶ SetExtIneqRightInvCat.of ℕ :=
  SetExtIneqRightInvCat.homMk boolToNatSetoidFun
    ⟨natPosSetoidFun, boolToNat_natPos_properties.2.2.1⟩

end ConcreteMorphisms

/-! ### Sharpness counterexample for the remark after Proposition `prp: adj` -/

/-- Sharpness counterexample for the remark after Proposition `prp: adj`: on `Fin 2` equipped
with `Ineq.ofEq (Fin 2)` and the empty extensional inequality (`fun _ _ ↦ False`), there exists a
strongly extensional `f` with a two-sided inverse `g` (which is not strongly extensional) such that
`¬ g.IsLeftIneqAdjoint f`. -/
theorem not_isInverse_imp_isLeftIneqAdjoint_without_strongExt :
    ∃ (iX iY : Ineq (Fin 2)) (_ : @IsExtIneq (Fin 2) iX) (_ : @IsExtIneq (Fin 2) iY)
      (f : @SetoidFun (Fin 2) (Fin 2) iX.toSetoid iY.toSetoid)
      (g : @SetoidFun (Fin 2) (Fin 2) iY.toSetoid iX.toSetoid),
      @SetoidFun.IsStronglyExtensional (Fin 2) (Fin 2) iX iY f ∧
      @SetoidFun.IsInverse (Fin 2) (Fin 2) iX.toSetoid iY.toSetoid g f ∧
      ¬ @SetoidFun.IsStronglyExtensional (Fin 2) (Fin 2) iY iX g ∧
      ¬ @SetoidFun.IsLeftIneqAdjoint (Fin 2) (Fin 2) iX iY g f := by
  let iX : Ineq (Fin 2) := Ineq.ofEq (Fin 2)
  let iY : Ineq (Fin 2) :=
    { r := Eq
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun _ _ ↦ False
      irrefl_of_equiv := fun _ h ↦ h }
  let hExtX : @IsExtIneq (Fin 2) iX := isExtIneq_ofEq (Fin 2)
  let hExtY : @IsExtIneq (Fin 2) iY :=
    @IsExtIneq.mk (Fin 2) iY fun {_ _ _ _} _ _ h ↦ h
  let f : @SetoidFun (Fin 2) (Fin 2) iX.toSetoid iY.toSetoid := ⟨fun x ↦ x, fun h ↦ h⟩
  let g : @SetoidFun (Fin 2) (Fin 2) iY.toSetoid iX.toSetoid := ⟨fun y ↦ y, fun h ↦ h⟩
  refine ⟨iX, iY, hExtX, hExtY, f, g, fun _ _ h ↦ False.elim h, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ?_, ?_⟩
  · intro hgse
    have h01 : @Ineq.ineq (Fin 2) iX (g 0) (g 1) := by change (0 : Fin 2) ≠ 1; decide
    exact hgse h01
  · intro hadj
    have h01 : @Ineq.ineq (Fin 2) iX (g 0) 1 := by change (0 : Fin 2) ≠ 1; decide
    exact (hadj 1 0).mp h01

/-- Categorical separation companion to `not_isInverse_imp_isLeftIneqAdjoint_without_strongExt`:
in any universe `u`, there exist objects `X, Y` in `SetExtIneqCat.{u}` and a morphism
`f : StrExtFun X.toSetIneq Y.toSetIneq` with a two-sided `SetoidFun` inverse (witnessing a
morphism in `(SetExtIneq, Inv)`) that admits no left inequality-adjoint at all, so
`(SetExtIneq, Inv)` is not a subcategory of `(SetExtIneq, Adj)`. -/
theorem exists_setExtIneqInv_mor_without_adjoint :
    ∃ (X Y : SetExtIneqCat.{u}) (f : StrExtFun X.toSetIneq Y.toSetIneq),
      (∃ g : SetoidFun Y.toSetIneq.carrier X.toSetIneq.carrier, g.IsInverse f.toSetoidFun) ∧
      ¬ ∃ g : SetoidFun Y.toSetIneq.carrier X.toSetIneq.carrier,
        g.IsLeftIneqAdjoint f.toSetoidFun := by
  let iX : Ineq (ULift.{u} (Fin 2)) := Ineq.ofEq (ULift.{u} (Fin 2))
  let iY : Ineq (ULift.{u} (Fin 2)) :=
    { r := Eq
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
      ineq := fun _ _ ↦ False
      irrefl_of_equiv := fun _ h ↦ h }
  let X : SetExtIneqCat.{u} := @SetExtIneqCat.of (ULift.{u} (Fin 2)) iX
    (isExtIneq_ofEq (ULift.{u} (Fin 2)))
  let Y : SetExtIneqCat.{u} := @SetExtIneqCat.of (ULift.{u} (Fin 2)) iY
    (@IsExtIneq.mk (ULift.{u} (Fin 2)) iY fun {_ _ _ _} _ _ h ↦ h)
  let fFun : SetoidFun X.toSetIneq.carrier Y.toSetIneq.carrier := ⟨fun x ↦ x, fun h ↦ h⟩
  let f : StrExtFun X.toSetIneq Y.toSetIneq := ⟨fFun, fun _ _ h ↦ False.elim h⟩
  let g : SetoidFun Y.toSetIneq.carrier X.toSetIneq.carrier := ⟨fun y ↦ y, fun h ↦ h⟩
  refine ⟨X, Y, f, ⟨g, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩, ?_⟩
  rintro ⟨g', hg'⟩
  have h00_or_01 : g' (ULift.up (0 : Fin 2)) = ULift.up (0 : Fin 2) ∨
      g' (ULift.up (0 : Fin 2)) ≠ ULift.up (0 : Fin 2) :=
    eq_or_ne (g' (ULift.up (0 : Fin 2))) (ULift.up (0 : Fin 2))
  rcases h00_or_01 with h0 | h0
  · have h01 : @Ineq.ineq X.toSetIneq.carrier X.toSetIneq.ineq
        (g' (ULift.up (0 : Fin 2))) (ULift.up (1 : Fin 2)) := by
      change g' (ULift.up (0 : Fin 2)) ≠ ULift.up (1 : Fin 2)
      rw [h0]
      exact fun h ↦ by cases h
    exact (hg' (ULift.up (1 : Fin 2)) (ULift.up (0 : Fin 2))).mp h01
  · have h00 : @Ineq.ineq X.toSetIneq.carrier X.toSetIneq.ineq
        (g' (ULift.up (0 : Fin 2))) (ULift.up (0 : Fin 2)) := h0
    exact (hg' (ULift.up (0 : Fin 2)) (ULift.up (0 : Fin 2))).mp h00

end Papers.arxiv_2312_17095
