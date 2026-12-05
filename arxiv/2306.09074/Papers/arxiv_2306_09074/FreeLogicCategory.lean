module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bayer, Aleksey Gonus, Christoph
   Benzmüller, Dana S. Scott, "Category Theory in Isabelle/HOL as a Basis for Meta-logical
   Investigation", arXiv:2306.09074 (v1), https://arxiv.org/abs/2306.09074, DOI:
   https://doi.org/10.1007/978-3-031-42753-4_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.EqToHom

/-!
# Section 2.1 & 2.2: Free-Logic Equalities and One-Sorted Category Theory

Formalizes Section 2.1 and the category axioms of Section 2.2 of Bayer, Gonus, Benzmüller, and
Scott (`arXiv:2306.09074v1`):
- **Definition 1 (`def:equalities`, `paper.tex:133-141`)**: The three notions of equality with
  existence in the dual-domain shallow semantic embedding of free higher-order logic:
  Existing Identity (`exEq`, `x ≃ y`), Kleene Equality (`klEq`, `x ≅ y`), and Directed Equality
  (`dirEq`, `x ≥ y`).
- **One-sorted Free-Logic Categories (`paper.tex:149-151`)**: Axiomatization of one-sorted
  categories with domain, codomain, partial composition modeled via existence predicate `E`, and a
  distinguished non-existent object `nonex`, together with a bidirectional bridge to `Mathlib`'s
  `CategoryTheory.Category` (`FreeMor` and `FreeObj`) and concrete instances for sets, small
  categories, and posets (`paper.tex:205`).

## Main declarations

- `Papers.«arxiv-2306.09074».exEq`, `klEq`, `dirEq`: Definition 1 equalities with existence.
- `Papers.«arxiv-2306.09074».FreeCategory`: One-sorted free-logic category class.
- `Papers.«arxiv-2306.09074».FreeMor`: Canonical embedding of any `CategoryTheory.Category` into a
  one-sorted `FreeCategory`.
- `Papers.«arxiv-2306.09074».SetFreeCategory`, `CatFreeCategory`, `PosetFreeCategory`: Concrete
  free-logic categories of sets, small categories, and posets (`paper.tex:205`).
- `Papers.«arxiv-2306.09074».FreeObj`: Category of existing identity morphisms of a `FreeCategory`.
-/

public section

namespace Papers.arxiv_2306_09074

open CategoryTheory

universe u v

/-! ### Section 2.1: Definition 1 (Equalities with Existence) -/

/-- **Definition 1(1) (`def:equalities`, `paper.tex:137`)**: Existing Identity `x ≃ y`, defined by
`x = y ∧ E x ∧ E y`. -/
@[expose]
def exEq {D : Type u} (E : D → Prop) (x y : D) : Prop :=
  x = y ∧ E x ∧ E y

/-- **Definition 1(2) (`def:equalities`, `paper.tex:138`)**: Kleene Equality `x ≅ y`, defined by
`(E x ∨ E y) → x = y`. -/
@[expose]
def klEq {D : Type u} (E : D → Prop) (x y : D) : Prop :=
  (E x ∨ E y) → x = y

/-- **Definition 1(3) (`def:equalities`, `paper.tex:139`)**: Directed Equality `x ≥ y`, defined by
`E x → x = y`. -/
@[expose]
def dirEq {D : Type u} (E : D → Prop) (x y : D) : Prop :=
  E x → x = y

@[simp]
theorem exEq_iff {D : Type u} (E : D → Prop) (x y : D) :
    exEq E x y ↔ x = y ∧ E x ∧ E y :=
  Iff.rfl

@[simp]
theorem klEq_iff {D : Type u} (E : D → Prop) (x y : D) :
    klEq E x y ↔ ((E x ∨ E y) → x = y) :=
  Iff.rfl

@[simp]
theorem dirEq_iff {D : Type u} (E : D → Prop) (x y : D) :
    dirEq E x y ↔ (E x → x = y) :=
  Iff.rfl

theorem exEq_self_iff {D : Type u} (E : D → Prop) (x : D) :
    exEq E x x ↔ E x :=
  ⟨fun h => h.2.1, fun hx => ⟨rfl, hx, hx⟩⟩

theorem exEq.eq {D : Type u} {E : D → Prop} {x y : D} (h : exEq E x y) : x = y :=
  h.1

theorem exEq.left_exists {D : Type u} {E : D → Prop} {x y : D} (h : exEq E x y) : E x :=
  h.2.1

theorem exEq.right_exists {D : Type u} {E : D → Prop} {x y : D} (h : exEq E x y) : E y :=
  h.2.2

theorem exEq.symm {D : Type u} {E : D → Prop} {x y : D} (h : exEq E x y) : exEq E y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem exEq.trans {D : Type u} {E : D → Prop} {x y z : D}
    (hxy : exEq E x y) (hyz : exEq E y z) : exEq E x z :=
  ⟨hxy.1.trans hyz.1, hxy.2.1, hyz.2.2⟩

theorem klEq_refl {D : Type u} (E : D → Prop) (x : D) : klEq E x x :=
  fun _ => rfl

theorem klEq_of_eq {D : Type u} {E : D → Prop} {x y : D} (h : x = y) : klEq E x y :=
  fun _ => h

theorem klEq_of_not_exists {D : Type u} {E : D → Prop} {x y : D}
    (hx : ¬ E x) (hy : ¬ E y) : klEq E x y :=
  fun h => h.elim (fun h1 => (hx h1).elim) (fun h2 => (hy h2).elim)

theorem klEq.symm {D : Type u} {E : D → Prop} {x y : D} (h : klEq E x y) : klEq E y x :=
  fun hyx => (h hyx.symm).symm

theorem klEq.exists_iff {D : Type u} {E : D → Prop} {x y : D} (h : klEq E x y) :
    E x ↔ E y := by
  constructor
  · intro hx
    have hxy : x = y := h (Or.inl hx)
    exact hxy ▸ hx
  · intro hy
    have hxy : x = y := h (Or.inr hy)
    exact hxy.symm ▸ hy

theorem klEq.trans {D : Type u} {E : D → Prop} {x y z : D}
    (hxy : klEq E x y) (hyz : klEq E y z) : klEq E x z := by
  intro hxz
  rcases hxz with hx | hz
  · have h1 : x = y := hxy (Or.inl hx)
    have hy : E y := h1 ▸ hx
    exact h1.trans (hyz (Or.inl hy))
  · have h2 : y = z := hyz (Or.inr hz)
    have hy : E y := h2.symm ▸ hz
    exact (hxy (Or.inr hy)).trans h2

/-- Kleene equality `klEq E` is an equivalence relation on `D`. -/
theorem klEq_equivalence {D : Type u} (E : D → Prop) : Equivalence (klEq E) :=
  ⟨klEq_refl E, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

theorem dirEq_refl {D : Type u} (E : D → Prop) (x : D) : dirEq E x x :=
  fun _ => rfl

theorem dirEq_of_eq {D : Type u} {E : D → Prop} {x y : D} (h : x = y) : dirEq E x y :=
  fun _ => h

theorem dirEq_of_not_exists {D : Type u} {E : D → Prop} {x y : D} (hx : ¬ E x) :
    dirEq E x y :=
  fun h => (hx h).elim

theorem dirEq.trans {D : Type u} {E : D → Prop} {x y z : D}
    (hxy : dirEq E x y) (hyz : dirEq E y z) : dirEq E x z := by
  intro hx
  have h1 : x = y := hxy hx
  exact h1.trans (hyz (h1 ▸ hx))

/-- Kleene equality is the symmetric closure (conjunction) of directed equality in both
directions. -/
theorem klEq_iff_dirEq_and_dirEq {D : Type u} (E : D → Prop) (x y : D) :
    klEq E x y ↔ dirEq E x y ∧ dirEq E y x := by
  constructor
  · intro h
    exact ⟨fun hx => h (Or.inl hx), fun hy => (h (Or.inr hy)).symm⟩
  · rintro ⟨h1, h2⟩ (hx | hy)
    · exact h1 hx
    · exact (h2 hy).symm

theorem exEq.to_klEq {D : Type u} {E : D → Prop} {x y : D} (h : exEq E x y) :
    klEq E x y :=
  fun _ => h.1

theorem exEq.to_dirEq {D : Type u} {E : D → Prop} {x y : D} (h : exEq E x y) :
    dirEq E x y :=
  fun _ => h.1

theorem klEq.to_dirEq {D : Type u} {E : D → Prop} {x y : D} (h : klEq E x y) :
    dirEq E x y :=
  fun hx => h (Or.inl hx)

/-- Existing identity `x ≃ y` holds if and only if Kleene equality `x ≅ y` holds and at least one
of `x, y` exists. -/
theorem exEq_iff_klEq_and_exists {D : Type u} (E : D → Prop) (x y : D) :
    exEq E x y ↔ klEq E x y ∧ E x := by
  constructor
  · intro h
    exact ⟨h.to_klEq, h.2.1⟩
  · rintro ⟨hkl, hx⟩
    have hxy : x = y := hkl (Or.inl hx)
    exact ⟨hxy, hx, hxy ▸ hx⟩

/-! ### Section 2.2: Formalization of Axiomatic Category Theory in Free Logic -/

/-- **One-sorted Free-Logic Category (`paper.tex:149-151`)**:
Following Scott (1979) and Benzmüller–Scott, a one-sorted category on a carrier type `α` consists
of an existence predicate `E : α → Prop`, domain and codomain operations `dom, cod : α → α`,
partial composition `comp : α → α → α` (`x · y`, representing `x ∘ y` defined when
`dom x ≃ cod y`), and a distinguished non-existent object `nonex : α` (`¬ E nonex`). -/
class FreeCategory (α : Type u) where
  /-- The existence predicate `E` on morphisms. -/
  E : α → Prop
  /-- Domain operation `dom` returning an identity morphism when the input exists. -/
  dom : α → α
  /-- Codomain operation `cod` returning an identity morphism when the input exists. -/
  cod : α → α
  /-- Composition `comp x y` (`x · y`), defined when `dom x ≃ cod y`. -/
  comp : α → α → α
  /-- Distinguished non-existent element (`paper.tex:150-151`, Figure 3 `nonex`). -/
  nonex : α
  /-- The distinguished non-existent element does not exist (`D` is a strict superset of `E`). -/
  not_exists_nonex : ¬ E nonex
  /-- `dom x` exists if and only if `x` exists. -/
  exists_dom_iff (x : α) : E (dom x) ↔ E x
  /-- `cod x` exists if and only if `x` exists. -/
  exists_cod_iff (x : α) : E (cod x) ↔ E x
  /-- Composition `x · y` exists if and only if `dom x ≃ cod y`. -/
  exists_comp_iff (x y : α) : E (comp x y) ↔ exEq E (dom x) (cod y)
  /-- `dom (dom x) ≅ dom x`. -/
  dom_dom (x : α) : klEq E (dom (dom x)) (dom x)
  /-- `cod (dom x) ≅ dom x`. -/
  cod_dom (x : α) : klEq E (cod (dom x)) (dom x)
  /-- `dom (cod x) ≅ cod x`. -/
  dom_cod (x : α) : klEq E (dom (cod x)) (cod x)
  /-- `cod (cod x) ≅ cod x`. -/
  cod_cod (x : α) : klEq E (cod (cod x)) (cod x)
  /-- Domain of a valid composite: if `E (x · y)`, then `dom (x · y) = dom y`. -/
  dom_comp (x y : α) : E (comp x y) → dom (comp x y) = dom y
  /-- Codomain of a valid composite: if `E (x · y)`, then `cod (x · y) = cod x`. -/
  cod_comp (x y : α) : E (comp x y) → cod (comp x y) = cod x
  /-- Right identity law: `x · dom x ≅ x`. -/
  comp_dom (x : α) : klEq E (comp x (dom x)) x
  /-- Left identity law: `cod x · x ≅ x`. -/
  cod_comp_self (x : α) : klEq E (comp (cod x) x) x
  /-- Associativity of composition: `(x · y) · z ≅ x · (y · z)`. -/
  comp_assoc (x y z : α) : klEq E (comp (comp x y) z) (comp x (comp y z))

namespace FreeCategory

variable {α : Type u} [FreeCategory α]

/-- Existing identity morphism predicate `IdEx` (`paper.tex:306`, Figure 3 `IdEx`, and
`paper.tex:253` `C.Id`): an element `A : α` is an existing identity morphism (representing an
object in the one-sorted category) if `E A`, `dom A = A`, and `cod A = A`. -/
@[expose]
def IdEx (A : α) : Prop :=
  E A ∧ dom A = A ∧ cod A = A

/-- Alias `Id` used in Definitions 5–7 (`paper.tex:253-276`, Footnote 5) for the identity
morphism predicate in a one-sorted category. -/
abbrev Id (A : α) : Prop :=
  IdEx A

/-- Typing judgment `IsHom f A B` (`f : A → B` in `paper.tex:185, 306, 325`): `f` is an existing
morphism with `dom f = A` and `cod f = B`. -/
@[expose]
def IsHom (f A B : α) : Prop :=
  E f ∧ dom f = A ∧ cod f = B

@[simp]
theorem idEx_iff (A : α) : IdEx A ↔ E A ∧ dom A = A ∧ cod A = A :=
  Iff.rfl

@[simp]
theorem isHom_iff (f A B : α) : IsHom f A B ↔ E f ∧ dom f = A ∧ cod f = B :=
  Iff.rfl

theorem dom_dom_eq {x : α} (hx : E x) : dom (dom x) = dom x :=
  dom_dom x (Or.inr ((exists_dom_iff x).mpr hx))

theorem cod_dom_eq {x : α} (hx : E x) : cod (dom x) = dom x :=
  cod_dom x (Or.inr ((exists_dom_iff x).mpr hx))

theorem dom_cod_eq {x : α} (hx : E x) : dom (cod x) = cod x :=
  dom_cod x (Or.inr ((exists_cod_iff x).mpr hx))

theorem cod_cod_eq {x : α} (hx : E x) : cod (cod x) = cod x :=
  cod_cod x (Or.inr ((exists_cod_iff x).mpr hx))

theorem comp_dom_eq {x : α} (hx : E x) : comp x (dom x) = x :=
  comp_dom x (Or.inr hx)

theorem cod_comp_self_eq {x : α} (hx : E x) : comp (cod x) x = x :=
  cod_comp_self x (Or.inr hx)

theorem idEx_dom {x : α} (hx : E x) : IdEx (dom x) :=
  ⟨(exists_dom_iff x).mpr hx, dom_dom_eq hx, cod_dom_eq hx⟩

theorem idEx_cod {x : α} (hx : E x) : IdEx (cod x) :=
  ⟨(exists_cod_iff x).mpr hx, dom_cod_eq hx, cod_cod_eq hx⟩

theorem IdEx.exists {A : α} (hA : IdEx A) : E A :=
  hA.1

theorem IdEx.dom_eq {A : α} (hA : IdEx A) : dom A = A :=
  hA.2.1

theorem IdEx.cod_eq {A : α} (hA : IdEx A) : cod A = A :=
  hA.2.2

theorem IdEx.isHom_self {A : α} (hA : IdEx A) : IsHom A A A :=
  ⟨hA.1, hA.2.1, hA.2.2⟩

theorem IdEx.comp_self {A : α} (hA : IdEx A) : comp A A = A := by
  have h := comp_dom_eq hA.1
  rwa [hA.2.1] at h

theorem idEx_iff_exEq_dom (A : α) : IdEx A ↔ exEq E (dom A) A := by
  constructor
  · intro h
    exact ⟨h.2.1, (exists_dom_iff A).mpr h.1, h.1⟩
  · intro h
    have hA : E A := h.2.2
    have hdom : IdEx (dom A) := idEx_dom hA
    rwa [h.1] at hdom

theorem IsHom.exists {f A B : α} (hf : IsHom f A B) : E f :=
  hf.1

theorem IsHom.dom_eq {f A B : α} (hf : IsHom f A B) : dom f = A :=
  hf.2.1

theorem IsHom.cod_eq {f A B : α} (hf : IsHom f A B) : cod f = B :=
  hf.2.2

theorem IsHom.idEx_dom {f A B : α} (hf : IsHom f A B) : IdEx A :=
  hf.2.1 ▸ FreeCategory.idEx_dom hf.1

theorem IsHom.idEx_cod {f A B : α} (hf : IsHom f A B) : IdEx B :=
  hf.2.2 ▸ FreeCategory.idEx_cod hf.1

theorem isHom_self_of_exists {f : α} (hf : E f) : IsHom f (dom f) (cod f) :=
  ⟨hf, rfl, rfl⟩

theorem IsHom.comp_right_id {f A B : α} (hf : IsHom f A B) : comp f A = f := by
  rw [← hf.2.1]
  exact comp_dom_eq hf.1

theorem IsHom.comp_left_id {f A B : α} (hf : IsHom f A B) : comp B f = f := by
  rw [← hf.2.2]
  exact cod_comp_self_eq hf.1

theorem IsHom.exEq_comp_right_id {f A B : α} (hf : IsHom f A B) : exEq E (comp f A) f := by
  rw [hf.comp_right_id]
  exact ⟨rfl, hf.1, hf.1⟩

theorem IsHom.exEq_comp_left_id {f A B : α} (hf : IsHom f A B) : exEq E (comp B f) f := by
  rw [hf.comp_left_id]
  exact ⟨rfl, hf.1, hf.1⟩

theorem IsHom.exists_comp {f g A B C : α} (hg : IsHom g B C) (hf : IsHom f A B) :
    E (comp g f) := by
  rw [exists_comp_iff]
  exact ⟨hg.2.1.trans hf.2.2.symm, (exists_dom_iff g).mpr hg.1, (exists_cod_iff f).mpr hf.1⟩

theorem IsHom.comp {f g A B C : α} (hg : IsHom g B C) (hf : IsHom f A B) :
    IsHom (FreeCategory.comp g f) A C := by
  have hE : E (FreeCategory.comp g f) := hg.exists_comp hf
  exact ⟨hE, (dom_comp g f hE).trans hf.2.1, (cod_comp g f hE).trans hg.2.2⟩

theorem exists_comp_assoc_iff (x y z : α) :
    E (FreeCategory.comp (FreeCategory.comp x y) z) ↔
      E (FreeCategory.comp x (FreeCategory.comp y z)) :=
  (comp_assoc x y z).exists_iff

theorem comp_assoc_eq {x y z : α} (h : E (FreeCategory.comp (FreeCategory.comp x y) z)) :
    FreeCategory.comp (FreeCategory.comp x y) z = FreeCategory.comp x (FreeCategory.comp y z) :=
  comp_assoc x y z (Or.inl h)

theorem comp_assoc_eq_of_right {x y z : α} (h : E (FreeCategory.comp x (FreeCategory.comp y z))) :
    FreeCategory.comp (FreeCategory.comp x y) z = FreeCategory.comp x (FreeCategory.comp y z) :=
  comp_assoc x y z (Or.inr h)

theorem IsHom.comp_assoc_exEq {f g h A B C D : α}
    (hh : IsHom h C D) (hg : IsHom g B C) (hf : IsHom f A B) :
    exEq E (FreeCategory.comp (FreeCategory.comp h g) f)
      (FreeCategory.comp h (FreeCategory.comp g f)) := by
  have hhg : IsHom (FreeCategory.comp h g) B D := hh.comp hg
  have hL : IsHom (FreeCategory.comp (FreeCategory.comp h g) f) A D := hhg.comp hf
  have hEq :
      FreeCategory.comp (FreeCategory.comp h g) f =
        FreeCategory.comp h (FreeCategory.comp g f) :=
    comp_assoc_eq hL.1
  exact ⟨hEq, hL.1, hEq ▸ hL.1⟩

/-- A morphism `f` is an isomorphism in a one-sorted `FreeCategory` if there exists `g` such that
`g · f ≃ dom f` and `f · g ≃ cod f`. -/
def IsIsoMor (f : α) : Prop :=
  E f ∧ ∃ g : α, IsHom g (cod f) (dom f) ∧
    FreeCategory.comp g f = dom f ∧ FreeCategory.comp f g = cod f

end FreeCategory

/-! ### Bidirectional Bridge Between `FreeCategory` and `CategoryTheory.Category` -/

/-- The one-sorted free-logic carrier `FreeMor C` associated to any standard `CategoryTheory`
category `C`: existing morphisms are `some ⟨X, Y, f⟩` for `f : X ⟶ Y`, and `none` is the
distinguished non-existent element `nonex`. -/
abbrev FreeMor (C : Type u) [Category.{v} C] : Type (max u v) :=
  Option (Σ X Y : C, X ⟶ Y)

namespace FreeMor

variable {C : Type u} [Category.{v} C]

/-- Existence predicate on `FreeMor C`: `some _` exists and `none` does not exist. -/
@[expose]
def E (m : FreeMor C) : Prop :=
  m.isSome = true

/-- Domain map on `FreeMor C`. -/
@[expose]
def dom : FreeMor C → FreeMor C
  | some ⟨X, _, _⟩ => some ⟨X, X, 𝟙 X⟩
  | none => none

/-- Codomain map on `FreeMor C`. -/
@[expose]
def cod : FreeMor C → FreeMor C
  | some ⟨_, Y, _⟩ => some ⟨Y, Y, 𝟙 Y⟩
  | none => none

/-- Partial composition on `FreeMor C`, returning `none` when domains/codomains do not match or
either argument is `none`. -/
@[expose]
noncomputable def comp : FreeMor C → FreeMor C → FreeMor C
  | some ⟨Y', Z, g⟩, some ⟨X, Y, f⟩ =>
      by
        classical
        exact if h : Y = Y' then some ⟨X, Z, f ≫ eqToHom h ≫ g⟩ else none
  | _, _ => none

theorem E_some (s : Σ X Y : C, X ⟶ Y) : E (some s) := by
  rfl

theorem not_E_none : ¬ E (none : FreeMor C) := by
  simp [E]

@[simp]
theorem E_iff_isSome (m : FreeMor C) : E m ↔ m.isSome = true :=
  Iff.rfl

@[simp]
theorem dom_some (X Y : C) (f : X ⟶ Y) :
    dom (some ⟨X, Y, f⟩ : FreeMor C) = some ⟨X, X, 𝟙 X⟩ := by
  rfl

@[simp]
theorem dom_none : dom (none : FreeMor C) = none := by
  rfl

@[simp]
theorem cod_some (X Y : C) (f : X ⟶ Y) :
    cod (some ⟨X, Y, f⟩ : FreeMor C) = some ⟨Y, Y, 𝟙 Y⟩ := by
  rfl

@[simp]
theorem cod_none : cod (none : FreeMor C) = none := by
  rfl

@[simp]
theorem comp_none (m : FreeMor C) : comp m none = none := by
  cases m <;> rfl

@[simp]
theorem none_comp (m : FreeMor C) : comp none m = none := by
  rfl

@[simp]
theorem comp_some_same (X Y Z : C) (g : Y ⟶ Z) (f : X ⟶ Y) :
    comp (some ⟨Y, Z, g⟩) (some ⟨X, Y, f⟩) = some ⟨X, Z, f ≫ g⟩ := by
  classical
  simp [comp]

theorem comp_some_diff {X Y Y' Z : C} (g : Y' ⟶ Z) (f : X ⟶ Y) (h : Y ≠ Y') :
    comp (some ⟨Y', Z, g⟩) (some ⟨X, Y, f⟩) = none := by
  classical
  simp [comp, h]

/-- Every `Mathlib` category `C` canonically induces a one-sorted `FreeCategory (FreeMor C)`. -/
noncomputable instance instFreeCategory : FreeCategory (FreeMor C) where
  E := E
  dom := dom
  cod := cod
  comp := comp
  nonex := none
  not_exists_nonex := not_E_none
  exists_dom_iff x := by cases x <;> rfl
  exists_cod_iff x := by cases x <;> rfl
  exists_comp_iff x y := by
    classical
    rcases x with _ | ⟨Y', Z, g⟩ <;> rcases y with _ | ⟨X, Y, f⟩
    · simp [exEq]
    · simp [exEq]
    · simp [exEq]
    · by_cases h : Y = Y'
      · subst h
        simp [exEq]
      · rw [comp_some_diff g f h]
        have h' : ¬ Y' = Y := fun h1 => h h1.symm
        simp [exEq, h']
  dom_dom x := by
    rcases x with _ | ⟨X, Y, f⟩ <;> exact fun _ => rfl
  cod_dom x := by
    rcases x with _ | ⟨X, Y, f⟩ <;> exact fun _ => rfl
  dom_cod x := by
    rcases x with _ | ⟨X, Y, f⟩ <;> exact fun _ => rfl
  cod_cod x := by
    rcases x with _ | ⟨X, Y, f⟩ <;> exact fun _ => rfl
  dom_comp x y := by
    classical
    rcases x with _ | ⟨Y', Z, g⟩ <;> rcases y with _ | ⟨X, Y, f⟩
    · intro h; exact (not_E_none h).elim
    · intro h; exact (not_E_none h).elim
    · intro h; exact (not_E_none h).elim
    · by_cases h : Y = Y'
      · subst h
        simp
      · rw [comp_some_diff g f h]
        intro hE
        exact (not_E_none hE).elim
  cod_comp x y := by
    classical
    rcases x with _ | ⟨Y', Z, g⟩ <;> rcases y with _ | ⟨X, Y, f⟩
    · intro h; exact (not_E_none h).elim
    · intro h; exact (not_E_none h).elim
    · intro h; exact (not_E_none h).elim
    · by_cases h : Y = Y'
      · subst h
        simp
      · rw [comp_some_diff g f h]
        intro hE
        exact (not_E_none hE).elim
  comp_dom x := by
    rcases x with _ | ⟨X, Y, f⟩
    · exact fun _ => rfl
    · intro _
      simp
  cod_comp_self x := by
    rcases x with _ | ⟨X, Y, f⟩
    · exact fun _ => rfl
    · intro _
      simp
  comp_assoc x y z := by
    classical
    rcases x with _ | ⟨Y', Z, h⟩
    · simp
    rcases y with _ | ⟨X', Y, g⟩
    · simp
    rcases z with _ | ⟨W, X, f⟩
    · simp
    by_cases hY : Y = Y'
    · subst hY
      by_cases hX : X = X'
      · subst hX
        intro _
        simp
      · rw [comp_some_same, comp_some_diff _ _ hX, comp_some_diff _ _ hX, comp_none]
        exact fun _ => rfl
    · rw [comp_some_diff _ _ hY, none_comp]
      by_cases hX : X = X'
      · subst hX
        rw [comp_some_same, comp_some_diff _ _ hY]
        exact fun _ => rfl
      · rw [comp_some_diff _ _ hX, comp_none]
        exact fun _ => rfl

end FreeMor

/-- Concrete example from Section 3 (`paper.tex:205`): The category of sets (modeled on `Type u`)
as a one-sorted free-logic category `FreeMor (Type u)`. -/
noncomputable abbrev SetFreeCategory : FreeCategory (FreeMor (Type u)) :=
  FreeMor.instFreeCategory

/-- Concrete example from Section 3 (`paper.tex:205`): The category of small categories (`Cat`)
as a one-sorted free-logic category `FreeMor Cat`. -/
noncomputable abbrev CatFreeCategory : FreeCategory (FreeMor Cat.{v, u}) :=
  FreeMor.instFreeCategory

/-- Concrete example from Section 3 (`paper.tex:205`): The poset category of any partially ordered
set `P` as a one-sorted free-logic category `FreeMor P`. -/
noncomputable abbrev PosetFreeCategory (P : Type u) [PartialOrder P] :
    FreeCategory (FreeMor P) :=
  FreeMor.instFreeCategory

/-- Conversely, for any one-sorted `FreeCategory α`, its subtype of existing identity morphisms
`FreeObj α` forms a standard `CategoryTheory.Category`. -/
abbrev FreeObj (α : Type u) [FreeCategory α] : Type u :=
  { A : α // FreeCategory.IdEx A }

namespace FreeObj

variable {α : Type u} [FreeCategory α]

/-- Morphisms in `FreeObj α` from `A` to `B` are elements `f : α` satisfying `IsHom f A B`. -/
@[ext]
structure Hom (A B : FreeObj α) where
  /-- The underlying one-sorted morphism. -/
  val : α
  /-- Proof that `val` is an existing morphism from `A` to `B`. -/
  isHom : FreeCategory.IsHom val A.1 B.1

instance instCategory : Category (FreeObj α) where
  Hom A B := Hom A B
  id A := ⟨A.1, A.2.isHom_self⟩
  comp f g := ⟨FreeCategory.comp g.val f.val, g.isHom.comp f.isHom⟩
  id_comp f := Hom.ext (f.isHom.comp_right_id)
  comp_id f := Hom.ext (f.isHom.comp_left_id)
  assoc f g h :=
    Hom.ext ((FreeCategory.comp_assoc_eq ((h.isHom.comp g.isHom).comp f.isHom).exists).symm)

@[simp]
theorem id_val (A : FreeObj α) : (𝟙 A : A ⟶ A).val = A.1 := by
  rfl

@[simp]
theorem comp_val {A B C : FreeObj α} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).val = FreeCategory.comp g.val f.val := by
  rfl

end FreeObj

end Papers.arxiv_2306_09074
