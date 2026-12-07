module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bayer, Aleksey Gonus, Christoph
   Benzmüller, Dana S. Scott, "Category Theory in Isabelle/HOL as a Basis for Meta-logical
   Investigation", arXiv:2306.09074 (v2), https://arxiv.org/abs/2306.09074, DOI:
   https://doi.org/10.1007/978-3-031-42753-4_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.NatTrans
public import Papers.arxiv_2306_09074.FreeLogicCategory

/-!
# Section 2.2: Functors and Natural Transformations in Free Logic

Formalizes Definitions 2, 3, and 4 of Bayer, Gonus, Benzmüller, and Scott (`arXiv:2306.09074v2`):
- **Definition 2 (`def:func`, `paper.tex:155-163`)**: Functors between one-sorted free-logic
  categories (`FreeFunctor`) and their bridge to `CategoryTheory.Functor`.
- **Definition 3 (`def:nat1`, `paper.tex:168-179`)**: One-sorted natural transformations
  (`FreeNatTrans1Literal` and the repaired `FreeNatTrans1`), together with the erratum analysis
  (`freeNatTrans1Literal_cod_eq`, `not_nonempty_freeNatTrans1Literal_of_ne`, and a concrete
  counterexample on `FreeMor Bool` showing `FreeNatTrans2` and `FreeNatTrans1` are inhabited
  between distinct constant endofunctors while `FreeNatTrans1Literal` is empty).
- **Definition 4 (`def:nat2`, `paper.tex:183-186`)**: Natural transformations through identity
  morphisms (`FreeNatTrans2`), the extension formula `η(x) = G(x) · η(dom(x))` (`paper.tex:188`)
  establishing the equivalence between Definitions 3 and 4, and natural isomorphisms / inverse
  natural transformations (`FreeInvNatTrans`, `paper.tex:188`).

## Main declarations

- `Papers.«arxiv-2306.09074».FreeFunctor`: Definition 2 functor in free logic.
- `Papers.«arxiv-2306.09074».FreeNatTrans1Literal`: Literal Definition 3 natural transformation.
- `Papers.«arxiv-2306.09074».freeNatTrans1Literal_cod_eq`: Obstruction showing literal
  Definition 3(4) forces `cod(F(x)) = cod(G(x))` on all existing morphisms.
- `Papers.«arxiv-2306.09074».FreeNatTrans1`: Repaired Definition 3 natural transformation.
- `Papers.«arxiv-2306.09074».FreeNatTrans2`: Definition 4 natural transformation through identities.
- `Papers.«arxiv-2306.09074».FreeNatTrans2.toFreeNatTrans1`: Extension of Definition 4 to
  Definition 3 via `η(x) = G(x) · η(dom(x))` (`paper.tex:188`).
- `Papers.«arxiv-2306.09074».exists_freeNatTrans2_not_literal`: Concrete counterexample witnessing
  a natural transformation in `FreeNatTrans2` and `FreeNatTrans1` for which `FreeNatTrans1Literal`
  is empty.
- `Papers.«arxiv-2306.09074».FreeInvNatTrans`: Inverse natural transformations (`paper.tex:188`).
-/

public section

namespace Papers.arxiv_2306_09074

open CategoryTheory

universe u v u' v'

/-! ### Definition 2: Functors in Free Logic -/

/-- **Definition 2 (`def:func`, `paper.tex:155-163`)**:
A functor `F` between two one-sorted free-logic categories `α` and `β` is a function `F : α → β`
satisfying axioms (1)–(5). -/
@[ext]
structure FreeFunctor (α : Type u) (β : Type v) [FreeCategory α] [FreeCategory β] where
  /-- Underlying total function between the morphism domains. -/
  toFun : α → β
  /-- (1) `E x → E (F x)`. -/
  map_exists (x : α) : FreeCategory.E x → FreeCategory.E (toFun x)
  /-- (2) `¬ E x → ¬ E (F x)`. -/
  map_not_exists (x : α) : ¬ FreeCategory.E x → ¬ FreeCategory.E (toFun x)
  /-- (3) `F(dom x) ≅ dom(F x)`. -/
  map_dom (x : α) : klEq FreeCategory.E (toFun (FreeCategory.dom x)) (FreeCategory.dom (toFun x))
  /-- (4) `F(cod x) ≅ cod(F x)`. -/
  map_cod (x : α) : klEq FreeCategory.E (toFun (FreeCategory.cod x)) (FreeCategory.cod (toFun x))
  /-- (5) `F(x · y) ≥ F(x) · F(y)`. -/
  map_comp (x y : α) :
    dirEq FreeCategory.E (toFun (FreeCategory.comp x y)) (FreeCategory.comp (toFun x) (toFun y))

namespace FreeFunctor

variable {α : Type u} {β : Type v} {γ : Type*} [FreeCategory α] [FreeCategory β] [FreeCategory γ]

instance : CoeFun (FreeFunctor α β) (fun _ => α → β) :=
  ⟨FreeFunctor.toFun⟩

@[simp]
theorem map_exists_iff (F : FreeFunctor α β) (x : α) :
    FreeCategory.E (F x) ↔ FreeCategory.E x :=
  ⟨fun h => by by_contra hx; exact F.map_not_exists x hx h, F.map_exists x⟩

theorem map_dom_eq (F : FreeFunctor α β) {x : α} (hx : FreeCategory.E x) :
    F (FreeCategory.dom x) = FreeCategory.dom (F x) :=
  F.map_dom x (Or.inr ((FreeCategory.exists_dom_iff (F x)).mpr (F.map_exists x hx)))

theorem map_cod_eq (F : FreeFunctor α β) {x : α} (hx : FreeCategory.E x) :
    F (FreeCategory.cod x) = FreeCategory.cod (F x) :=
  F.map_cod x (Or.inr ((FreeCategory.exists_cod_iff (F x)).mpr (F.map_exists x hx)))

theorem map_comp_eq (F : FreeFunctor α β) {x y : α}
    (hxy : FreeCategory.E (FreeCategory.comp x y)) :
    F (FreeCategory.comp x y) = FreeCategory.comp (F x) (F y) :=
  F.map_comp x y (F.map_exists _ hxy)

theorem map_comp_exEq (F : FreeFunctor α β) {x y : α}
    (hxy : FreeCategory.E (FreeCategory.comp x y)) :
    exEq FreeCategory.E (F (FreeCategory.comp x y)) (FreeCategory.comp (F x) (F y)) := by
  have hE : FreeCategory.E (F (FreeCategory.comp x y)) := F.map_exists _ hxy
  have hEq := F.map_comp_eq hxy
  exact ⟨hEq, hE, hEq ▸ hE⟩

theorem map_idEx (F : FreeFunctor α β) {A : α} (hA : FreeCategory.IdEx A) :
    FreeCategory.IdEx (F A) := by
  refine ⟨F.map_exists A hA.1, ?_, ?_⟩
  · rw [← F.map_dom_eq hA.1, hA.2.1]
  · rw [← F.map_cod_eq hA.1, hA.2.2]

theorem map_isHom (F : FreeFunctor α β) {f A B : α} (hf : FreeCategory.IsHom f A B) :
    FreeCategory.IsHom (F f) (F A) (F B) := by
  refine ⟨F.map_exists f hf.1, ?_, ?_⟩
  · rw [← F.map_dom_eq hf.1, hf.2.1]
  · rw [← F.map_cod_eq hf.1, hf.2.2]

variable (α) in
/-- The identity `FreeFunctor` on a one-sorted `FreeCategory α`. -/
@[expose]
def id : FreeFunctor α α where
  toFun x := x
  map_exists _ h := h
  map_not_exists _ h := h
  map_dom _ := klEq_refl _ _
  map_cod _ := klEq_refl _ _
  map_comp _ _ := dirEq_refl _ _

@[simp]
theorem id_apply (x : α) : FreeFunctor.id α x = x := by
  rfl

/-- Composition of two `FreeFunctor`s. -/
def comp (G : FreeFunctor β γ) (F : FreeFunctor α β) : FreeFunctor α γ where
  toFun x := G (F x)
  map_exists x hx := G.map_exists (F x) (F.map_exists x hx)
  map_not_exists x hx := G.map_not_exists (F x) (F.map_not_exists x hx)
  map_dom x := by
    intro h
    have hx : FreeCategory.E x := by
      rcases h with h1 | h2
      · rw [G.map_exists_iff, F.map_exists_iff, FreeCategory.exists_dom_iff] at h1
        exact h1
      · rw [FreeCategory.exists_dom_iff, G.map_exists_iff, F.map_exists_iff] at h2
        exact h2
    rw [F.map_dom_eq hx, G.map_dom_eq (F.map_exists x hx)]
  map_cod x := by
    intro h
    have hx : FreeCategory.E x := by
      rcases h with h1 | h2
      · rw [G.map_exists_iff, F.map_exists_iff, FreeCategory.exists_cod_iff] at h1
        exact h1
      · rw [FreeCategory.exists_cod_iff, G.map_exists_iff, F.map_exists_iff] at h2
        exact h2
    rw [F.map_cod_eq hx, G.map_cod_eq (F.map_exists x hx)]
  map_comp x y := by
    intro h
    have hxy : FreeCategory.E (FreeCategory.comp x y) := by
      rwa [G.map_exists_iff, F.map_exists_iff] at h
    rw [F.map_comp_eq hxy, G.map_comp_eq (F.map_comp_eq hxy ▸ F.map_exists _ hxy)]

/-- Every `FreeFunctor α β` induces a `CategoryTheory.Functor (FreeObj α) (FreeObj β)`. -/
def toCatFunctor (F : FreeFunctor α β) : FreeObj α ⥤ FreeObj β where
  obj A := ⟨F A.1, F.map_idEx A.2⟩
  map f := ⟨F f.val, F.map_isHom f.isHom⟩
  map_id _ := FreeObj.Hom.ext rfl
  map_comp f g := FreeObj.Hom.ext (F.map_comp_eq (g.isHom.exists_comp f.isHom))

/-- Every `CategoryTheory.Functor C D` induces a `FreeFunctor (FreeMor C) (FreeMor D)`. -/
noncomputable def ofCatFunctor {C : Type u} {D : Type v} [Category.{u'} C] [Category.{v'} D]
    (F : C ⥤ D) : FreeFunctor (FreeMor C) (FreeMor D) where
  toFun
    | some ⟨X, Y, f⟩ => some ⟨F.obj X, F.obj Y, F.map f⟩
    | none => none
  map_exists x hx := by cases x <;> cases hx; rfl
  map_not_exists x hx := by cases x <;> [exact hx; exact fun h => hx rfl]
  map_dom x := by
    rcases x with _ | ⟨X, Y, f⟩
    · exact fun _ => rfl
    · intro _
      simp [FreeCategory.dom]
  map_cod x := by
    rcases x with _ | ⟨X, Y, f⟩
    · exact fun _ => rfl
    · intro _
      simp [FreeCategory.cod]
  map_comp x y := by
    classical
    rcases x with _ | ⟨Y', Z, g⟩ <;> rcases y with _ | ⟨X, Y, f⟩
    · intro h; exact (FreeMor.not_E_none h).elim
    · intro h; exact (FreeMor.not_E_none h).elim
    · intro h; exact (FreeMor.not_E_none h).elim
    · by_cases h : Y = Y'
      · subst h
        intro _
        simp [FreeCategory.comp]
      · intro hE
        change FreeMor.E (match FreeMor.comp (some ⟨Y', Z, g⟩) (some ⟨X, Y, f⟩) with
          | some ⟨X, Y, f⟩ => some ⟨F.obj X, F.obj Y, F.map f⟩
          | none => none) at hE
        rw [FreeMor.comp_some_diff g f h] at hE
        exact (FreeMor.not_E_none hE).elim

end FreeFunctor

/-! ### Definitions 3 & 4: Natural Transformations in Free Logic -/

/-- **Literal Definition 3 (`def:nat1`, `paper.tex:168-179`)**:
Records the literal printed conditions (1)–(5) of Definition 3, where condition (4) at
`paper.tex:176` is printed as `cod(η(x)) ≅ cod(F(x))` instead of `cod(η(x)) ≅ cod(G(x))`. -/
structure FreeNatTrans1Literal {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β]
    (F G : FreeFunctor α β) where
  /-- Component function `η : α → β`. -/
  toFun : α → β
  /-- (1) `E x → E (η x)`. -/
  map_exists (x : α) : FreeCategory.E x → FreeCategory.E (toFun x)
  /-- (2) `¬ E x → ¬ E (η x)`. -/
  map_not_exists (x : α) : ¬ FreeCategory.E x → ¬ FreeCategory.E (toFun x)
  /-- (3) `dom(η(x)) ≅ dom(F(x))`. -/
  dom_eq (x : α) : klEq FreeCategory.E (FreeCategory.dom (toFun x)) (FreeCategory.dom (F x))
  /-- (4) Literal printed condition (`paper.tex:176`): `cod(η(x)) ≅ cod(F(x))`. -/
  cod_eq_literal (x : α) :
    klEq FreeCategory.E (FreeCategory.cod (toFun x)) (FreeCategory.cod (F x))
  /-- (5) `E(x · y) → η(x) · F(y) ≃ G(x) · η(y)`. -/
  naturality (x y : α) :
    FreeCategory.E (FreeCategory.comp x y) →
      exEq FreeCategory.E (FreeCategory.comp (toFun x) (F y)) (FreeCategory.comp (G x) (toFun y))

/-- **Erratum / Obstruction Theorem for Literal Definition 3(4) (`paper.tex:176`)**:
Under the literal condition (4) `cod(η(x)) ≅ cod(F(x))` of Definition 3 together with condition (5)
`E(x · y) → η(x) · F(y) ≃ G(x) · η(y)`, every existing morphism `x` satisfies
`cod(F(x)) = cod(G(x))`, and every existing identity `A` satisfies `F(A) = G(A)`.
In particular, if `F(A) ≠ G(A)` for some existing identity `A`, no `FreeNatTrans1Literal F G` can
exist. -/
theorem freeNatTrans1Literal_cod_eq {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β]
    {F G : FreeFunctor α β} (η : FreeNatTrans1Literal F G) {x : α} (hx : FreeCategory.E x) :
    FreeCategory.cod (F x) = FreeCategory.cod (G x) := by
  have hcomp : FreeCategory.E (FreeCategory.comp x (FreeCategory.dom x)) := by
    rw [FreeCategory.comp_dom_eq hx]
    exact hx
  have hnat := η.naturality x (FreeCategory.dom x) hcomp
  have hcodL : FreeCategory.cod (FreeCategory.comp (η.toFun x) (F (FreeCategory.dom x))) =
      FreeCategory.cod (η.toFun x) :=
    FreeCategory.cod_comp _ _ hnat.2.1
  have hcodR : FreeCategory.cod (FreeCategory.comp (G x) (η.toFun (FreeCategory.dom x))) =
      FreeCategory.cod (G x) :=
    FreeCategory.cod_comp _ _ hnat.2.2
  have hcod_eta : FreeCategory.cod (η.toFun x) = FreeCategory.cod (F x) :=
    η.cod_eq_literal x (Or.inr ((FreeCategory.exists_cod_iff (F x)).mpr (F.map_exists x hx)))
  calc
    FreeCategory.cod (F x) = FreeCategory.cod (η.toFun x) := hcod_eta.symm
    _ = FreeCategory.cod (FreeCategory.comp (η.toFun x) (F (FreeCategory.dom x))) := hcodL.symm
    _ = FreeCategory.cod (FreeCategory.comp (G x) (η.toFun (FreeCategory.dom x))) := by
          rw [hnat.1]
    _ = FreeCategory.cod (G x) := hcodR

/-- Corollary of `freeNatTrans1Literal_cod_eq`: if `F A ≠ G A` for some existing identity `A`, then
`FreeNatTrans1Literal F G` is empty. -/
theorem not_nonempty_freeNatTrans1Literal_of_ne {α : Type u} {β : Type v}
    [FreeCategory α] [FreeCategory β] {F G : FreeFunctor α β} {A : α}
    (hA : FreeCategory.IdEx A) (hne : F A ≠ G A) :
    ¬ Nonempty (FreeNatTrans1Literal F G) := by
  rintro ⟨η⟩
  have hcod := freeNatTrans1Literal_cod_eq η hA.1
  rw [(F.map_idEx hA).2.2, (G.map_idEx hA).2.2] at hcod
  exact hne hcod

/-- **Repaired Definition 3 (`def:nat1`, `paper.tex:168-179`)**:
A one-sorted natural transformation `η : F ⇒ G` between functors `F, G : α → β` with the repaired
codomain axiom (4) `cod(η(x)) ≅ cod(G(x))`. -/
@[ext]
structure FreeNatTrans1 {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β]
    (F G : FreeFunctor α β) where
  /-- Component function `η : α → β` assigning to each morphism `x : A → B` the diagonal morphism
  `η(x) : F(A) → G(B)` of its naturality square. -/
  toFun : α → β
  /-- (1) `E x → E (η x)`. -/
  map_exists (x : α) : FreeCategory.E x → FreeCategory.E (toFun x)
  /-- (2) `¬ E x → ¬ E (η x)`. -/
  map_not_exists (x : α) : ¬ FreeCategory.E x → ¬ FreeCategory.E (toFun x)
  /-- (3) `dom(η(x)) ≅ dom(F(x))`. -/
  dom_eq (x : α) : klEq FreeCategory.E (FreeCategory.dom (toFun x)) (FreeCategory.dom (F x))
  /-- (4) Repaired codomain axiom: `cod(η(x)) ≅ cod(G(x))`. -/
  cod_eq (x : α) : klEq FreeCategory.E (FreeCategory.cod (toFun x)) (FreeCategory.cod (G x))
  /-- (5) `E(x · y) → η(x) · F(y) ≃ G(x) · η(y)`. -/
  naturality (x y : α) :
    FreeCategory.E (FreeCategory.comp x y) →
      exEq FreeCategory.E (FreeCategory.comp (toFun x) (F y)) (FreeCategory.comp (G x) (toFun y))

namespace FreeNatTrans1

variable {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β] {F G : FreeFunctor α β}

instance : CoeFun (FreeNatTrans1 F G) (fun _ => α → β) :=
  ⟨FreeNatTrans1.toFun⟩

theorem dom_eq_of_exists (η : FreeNatTrans1 F G) {x : α} (hx : FreeCategory.E x) :
    FreeCategory.dom (η x) = FreeCategory.dom (F x) :=
  η.dom_eq x (Or.inr ((FreeCategory.exists_dom_iff (F x)).mpr (F.map_exists x hx)))

theorem cod_eq_of_exists (η : FreeNatTrans1 F G) {x : α} (hx : FreeCategory.E x) :
    FreeCategory.cod (η x) = FreeCategory.cod (G x) :=
  η.cod_eq x (Or.inr ((FreeCategory.exists_cod_iff (G x)).mpr (G.map_exists x hx)))

theorem isHom_of_isHom (η : FreeNatTrans1 F G) {f A B : α} (hf : FreeCategory.IsHom f A B) :
    FreeCategory.IsHom (η f) (F A) (G B) := by
  refine ⟨η.map_exists f hf.1, ?_, ?_⟩
  · rw [η.dom_eq_of_exists hf.1, ← F.map_dom_eq hf.1, hf.2.1]
  · rw [η.cod_eq_of_exists hf.1, ← G.map_cod_eq hf.1, hf.2.2]

theorem isHom_idEx (η : FreeNatTrans1 F G) {A : α} (hA : FreeCategory.IdEx A) :
    FreeCategory.IsHom (η A) (F A) (G A) :=
  η.isHom_of_isHom hA.isHom_self

/-- In any `FreeNatTrans1 F G`, `η(x) = G(x) · η(dom x)` for every existing morphism `x`
(`paper.tex:188`). -/
theorem apply_eq_comp_dom (η : FreeNatTrans1 F G) {x : α} (hx : FreeCategory.E x) :
    η x = FreeCategory.comp (G x) (η (FreeCategory.dom x)) := by
  have hcomp : FreeCategory.E (FreeCategory.comp x (FreeCategory.dom x)) := by
    rw [FreeCategory.comp_dom_eq hx]
    exact hx
  have hnat := (η.naturality x (FreeCategory.dom x) hcomp).1
  have hL : FreeCategory.comp (η x) (F (FreeCategory.dom x)) = η x := by
    rw [F.map_dom_eq hx, ← η.dom_eq_of_exists hx]
    exact FreeCategory.comp_dom_eq (η.map_exists x hx)
  exact hL ▸ hnat

/-- In any `FreeNatTrans1 F G`, `η(x) = η(cod x) · F(x)` for every existing morphism `x`. -/
theorem apply_eq_cod_comp (η : FreeNatTrans1 F G) {x : α} (hx : FreeCategory.E x) :
    η x = FreeCategory.comp (η (FreeCategory.cod x)) (F x) := by
  have hcomp : FreeCategory.E (FreeCategory.comp (FreeCategory.cod x) x) := by
    rw [FreeCategory.cod_comp_self_eq hx]
    exact hx
  have hnat := (η.naturality (FreeCategory.cod x) x hcomp).1
  have hR : FreeCategory.comp (G (FreeCategory.cod x)) (η x) = η x := by
    rw [G.map_cod_eq hx, ← η.cod_eq_of_exists hx]
    exact FreeCategory.cod_comp_self_eq (η.map_exists x hx)
  exact (hnat.trans hR).symm

end FreeNatTrans1

/-- **Definition 4 (`def:nat2`, `paper.tex:183-186`)**:
A natural transformation `η : F ⇒ G` through identities assigns to every object (existing identity
morphism `A`) a morphism `η(A) : F(A) → G(A)` such that for any morphism `x : A → B` in `α`,
`G(x) · η(dom(x)) ≅ η(cod(x)) · F(x)`. -/
@[ext]
structure FreeNatTrans2 {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β]
    (F G : FreeFunctor α β) where
  /-- Assignment `A ↦ η(A)` on objects (existing identity morphisms). -/
  app : α → β
  /-- For every existing identity `A`, `η(A) : F(A) → G(A)`. -/
  app_isHom {A : α} : FreeCategory.IdEx A → FreeCategory.IsHom (app A) (F A) (G A)
  /-- Naturality square: `G(x) · η(dom(x)) ≅ η(cod(x)) · F(x)`. -/
  naturality (x : α) :
    klEq FreeCategory.E
      (FreeCategory.comp (G x) (app (FreeCategory.dom x)))
      (FreeCategory.comp (app (FreeCategory.cod x)) (F x))

namespace FreeNatTrans2

variable {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β] {F G : FreeFunctor α β}

theorem naturality_eq (η : FreeNatTrans2 F G) {x : α} (hx : FreeCategory.E x) :
    FreeCategory.comp (G x) (η.app (FreeCategory.dom x)) =
      FreeCategory.comp (η.app (FreeCategory.cod x)) (F x) := by
  have hxHom : FreeCategory.IsHom x (FreeCategory.dom x) (FreeCategory.cod x) :=
    FreeCategory.isHom_self_of_exists hx
  have hGx : FreeCategory.IsHom (G x) (G (FreeCategory.dom x)) (G (FreeCategory.cod x)) :=
    G.map_isHom hxHom
  have hdom : FreeCategory.IsHom (η.app (FreeCategory.dom x))
      (F (FreeCategory.dom x)) (G (FreeCategory.dom x)) :=
    η.app_isHom (FreeCategory.idEx_dom hx)
  exact η.naturality x (Or.inl (hGx.exists_comp hdom))

theorem naturality_exEq (η : FreeNatTrans2 F G) {x : α} (hx : FreeCategory.E x) :
    exEq FreeCategory.E
      (FreeCategory.comp (G x) (η.app (FreeCategory.dom x)))
      (FreeCategory.comp (η.app (FreeCategory.cod x)) (F x)) := by
  have hxHom : FreeCategory.IsHom x (FreeCategory.dom x) (FreeCategory.cod x) :=
    FreeCategory.isHom_self_of_exists hx
  have hGx : FreeCategory.IsHom (G x) (G (FreeCategory.dom x)) (G (FreeCategory.cod x)) :=
    G.map_isHom hxHom
  have hdom : FreeCategory.IsHom (η.app (FreeCategory.dom x))
      (F (FreeCategory.dom x)) (G (FreeCategory.dom x)) :=
    η.app_isHom (FreeCategory.idEx_dom hx)
  have hE : FreeCategory.E (FreeCategory.comp (G x) (η.app (FreeCategory.dom x))) :=
    hGx.exists_comp hdom
  have hEq := η.naturality_eq hx
  exact ⟨hEq, hE, hEq ▸ hE⟩

/-- **Extension of Definition 4 to Definition 3 (`paper.tex:188`)**:
Extending `η : FreeNatTrans2 F G` to all morphisms by setting
`η(x) = G(x) · η(dom(x))` for existing morphisms `x` (and `nonex` when `¬ E x`) produces a
one-sorted natural transformation `FreeNatTrans1 F G`. -/
noncomputable def toFreeNatTrans1 (η : FreeNatTrans2 F G) : FreeNatTrans1 F G where
  toFun x :=
    by
      classical
      exact if FreeCategory.E x then FreeCategory.comp (G x) (η.app (FreeCategory.dom x))
      else FreeCategory.nonex
  map_exists x hx := by
    classical
    split_ifs
    have hxHom := FreeCategory.isHom_self_of_exists hx
    exact (G.map_isHom hxHom).exists_comp (η.app_isHom (FreeCategory.idEx_dom hx))
  map_not_exists x hx := by
    classical
    split_ifs
    exact FreeCategory.not_exists_nonex
  dom_eq x := by
    classical
    split_ifs with hx
    · intro _
      have hxHom := FreeCategory.isHom_self_of_exists hx
      have hComp := (G.map_isHom hxHom).comp (η.app_isHom (FreeCategory.idEx_dom hx))
      rw [hComp.2.1, F.map_dom_eq hx]
    · apply klEq_of_not_exists
      · rw [FreeCategory.exists_dom_iff]
        exact FreeCategory.not_exists_nonex
      · rw [FreeCategory.exists_dom_iff, F.map_exists_iff]
        exact hx
  cod_eq x := by
    classical
    split_ifs with hx
    · intro _
      have hxHom := FreeCategory.isHom_self_of_exists hx
      have hComp := (G.map_isHom hxHom).comp (η.app_isHom (FreeCategory.idEx_dom hx))
      rw [hComp.2.2, G.map_cod_eq hx]
    · apply klEq_of_not_exists
      · rw [FreeCategory.exists_cod_iff]
        exact FreeCategory.not_exists_nonex
      · rw [FreeCategory.exists_cod_iff, G.map_exists_iff]
        exact hx
  naturality x y hxy := by
    classical
    have hdom_cod : exEq FreeCategory.E (FreeCategory.dom x) (FreeCategory.cod y) :=
      (FreeCategory.exists_comp_iff x y).mp hxy
    have hx : FreeCategory.E x := (FreeCategory.exists_dom_iff x).mp hdom_cod.2.1
    have hy : FreeCategory.E y := (FreeCategory.exists_cod_iff y).mp hdom_cod.2.2
    split_ifs
    have hxHom : FreeCategory.IsHom x (FreeCategory.cod y) (FreeCategory.cod x) :=
      ⟨hx, hdom_cod.1, rfl⟩
    have hyHom : FreeCategory.IsHom y (FreeCategory.dom y) (FreeCategory.cod y) :=
      FreeCategory.isHom_self_of_exists hy
    have hGx := G.map_isHom hxHom
    have hFy := F.map_isHom hyHom
    have hGy := G.map_isHom hyHom
    have hEtaDomY := η.app_isHom (FreeCategory.idEx_dom hy)
    have hEtaCodY := η.app_isHom (FreeCategory.idEx_cod hy)
    have hR_hom := hGx.comp (hGy.comp hEtaDomY)
    have hL_hom := (hGx.comp hEtaCodY).comp hFy
    rw [hdom_cod.1]
    refine ⟨?_, hL_hom.1, hR_hom.1⟩
    have hAssoc1 :
        FreeCategory.comp (FreeCategory.comp (G x) (η.app (FreeCategory.cod y))) (F y) =
          FreeCategory.comp (G x) (FreeCategory.comp (η.app (FreeCategory.cod y)) (F y)) :=
      FreeCategory.comp_assoc_eq hL_hom.1
    have hAssoc2 :
        FreeCategory.comp (G x) (FreeCategory.comp (G y) (η.app (FreeCategory.dom y))) =
          FreeCategory.comp (G x) (FreeCategory.comp (η.app (FreeCategory.cod y)) (F y)) := by
      rw [η.naturality_eq hy]
    exact hAssoc1.trans hAssoc2.symm

@[simp]
theorem toFreeNatTrans1_apply_of_exists (η : FreeNatTrans2 F G) {x : α} (hx : FreeCategory.E x) :
    η.toFreeNatTrans1 x = FreeCategory.comp (G x) (η.app (FreeCategory.dom x)) := by
  classical
  change (if FreeCategory.E x then FreeCategory.comp (G x) (η.app (FreeCategory.dom x))
    else FreeCategory.nonex) = _
  split_ifs
  rfl

theorem toFreeNatTrans1_apply_idEx (η : FreeNatTrans2 F G) {A : α} (hA : FreeCategory.IdEx A) :
    η.toFreeNatTrans1 A = η.app A := by
  rw [η.toFreeNatTrans1_apply_of_exists hA.1, hA.2.1]
  exact (η.app_isHom hA).comp_left_id

/-- Restricting a one-sorted `FreeNatTrans1 F G` to existing identity morphisms yields a
`FreeNatTrans2 F G`. -/
def ofFreeNatTrans1 (η : FreeNatTrans1 F G) : FreeNatTrans2 F G where
  app A := η A
  app_isHom hA := η.isHom_idEx hA
  naturality x := by
    by_cases hx : FreeCategory.E x
    · intro _
      rw [← η.apply_eq_comp_dom hx, ← η.apply_eq_cod_comp hx]
    · apply klEq_of_not_exists
      · intro hE
        have hGx : FreeCategory.E (G x) :=
          (FreeCategory.exists_dom_iff (G x)).mp ((FreeCategory.exists_comp_iff _ _).mp hE).2.1
        exact hx ((G.map_exists_iff x).mp hGx)
      · intro hE
        have hFx : FreeCategory.E (F x) :=
          (FreeCategory.exists_cod_iff (F x)).mp ((FreeCategory.exists_comp_iff _ _).mp hE).2.2
        exact hx ((F.map_exists_iff x).mp hFx)

/-- Every `FreeNatTrans2 F G` induces a `CategoryTheory.NatTrans F.toCatFunctor G.toCatFunctor`. -/
def toCatNatTrans (η : FreeNatTrans2 F G) : F.toCatFunctor ⟶ G.toCatFunctor where
  app A := ⟨η.app A.1, η.app_isHom A.2⟩
  naturality A B f := by
    apply FreeObj.Hom.ext
    simp only [FreeFunctor.toCatFunctor, FreeObj.comp_val]
    have hdom : FreeCategory.dom f.val = A.1 := f.isHom.2.1
    have hcod : FreeCategory.cod f.val = B.1 := f.isHom.2.2
    rw [← hdom, ← hcod]
    exact (η.naturality_eq f.isHom.1).symm

end FreeNatTrans2

/-! ### Concrete Counterexample for Literal Definition 3(4) vs. Definition 4 -/

/-- In the poset category `FreeMor Bool` (with `false ≤ true`), there exist two functors
`F, G : FreeMor Bool → FreeMor Bool` (namely the constant-`false` and constant-`true` functors) and
a natural transformation `η : FreeNatTrans2 F G` (which extends to
`η.toFreeNatTrans1 : FreeNatTrans1 F G` via `paper.tex:188`), whereas
`FreeNatTrans1Literal F G` is empty because `F` and `G` map existing identities to distinct
objects. -/
theorem exists_freeNatTrans2_not_literal :
    ∃ (F G : FreeFunctor (FreeMor Bool) (FreeMor Bool)),
      Nonempty (FreeNatTrans2 F G) ∧
      Nonempty (FreeNatTrans1 F G) ∧
      ¬ Nonempty (FreeNatTrans1Literal F G) := by
  let F := FreeFunctor.ofCatFunctor ((Functor.const Bool).obj false)
  let G := FreeFunctor.ofCatFunctor ((Functor.const Bool).obj true)
  refine ⟨F, G, ?_, ?_, ?_⟩
  · have hle : false ≤ true := Bool.false_le true
    let morFT : FreeMor Bool := some ⟨false, true, homOfLE hle⟩
    refine ⟨{
      app := fun _ => morFT
      app_isHom := by
        intro A hA
        rcases A with _ | ⟨a, b, f⟩
        · exact (FreeMor.not_E_none hA.1).elim
        · refine ⟨rfl, rfl, rfl⟩
      naturality := by
        intro x
        rcases x with _ | ⟨a, b, f⟩
        · exact fun _ => rfl
        · intro _
          simp [F, G, FreeFunctor.ofCatFunctor, FreeCategory.comp, morFT]
    }⟩
  · have hle : false ≤ true := Bool.false_le true
    let morFT : FreeMor Bool := some ⟨false, true, homOfLE hle⟩
    let η2 : FreeNatTrans2 F G := {
      app := fun _ => morFT
      app_isHom := by
        intro A hA
        rcases A with _ | ⟨a, b, f⟩
        · exact (FreeMor.not_E_none hA.1).elim
        · refine ⟨rfl, rfl, rfl⟩
      naturality := by
        intro x
        rcases x with _ | ⟨a, b, f⟩
        · exact fun _ => rfl
        · intro _
          simp [F, G, FreeFunctor.ofCatFunctor, FreeCategory.comp, morFT]
    }
    exact ⟨η2.toFreeNatTrans1⟩
  · have hId : FreeCategory.IdEx (some ⟨false, false, 𝟙 false⟩ : FreeMor Bool) :=
      ⟨rfl, rfl, rfl⟩
    have hne :
        F (some ⟨false, false, 𝟙 false⟩) ≠ G (some ⟨false, false, 𝟙 false⟩) := by
      intro hEq
      have h1 : (false : Bool) = true :=
        congrArg (fun m => match m with | some s => s.1 | none => false) hEq
      exact Bool.false_ne_true h1
    exact not_nonempty_freeNatTrans1Literal_of_ne hId hne

/-- **Natural Isomorphism and Inverse Natural Transformation (`paper.tex:188`)**:
A natural isomorphism between `F` and `G` equipped with its inverse natural transformation
`inv : G ⇒ F` such that `inv.app A · hom.app A = F A` and `hom.app A · inv.app A = G A` for every
existing identity `A`. -/
structure FreeInvNatTrans {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β]
    (F G : FreeFunctor α β) where
  /-- Forward natural transformation `F ⇒ G`. -/
  hom : FreeNatTrans2 F G
  /-- Inverse natural transformation `G ⇒ F`. -/
  inv : FreeNatTrans2 G F
  /-- Left inverse law on objects: `inv(A) · hom(A) = F(A)`. -/
  inv_comp_hom {A : α} :
    FreeCategory.IdEx A → FreeCategory.comp (inv.app A) (hom.app A) = F A
  /-- Right inverse law on objects: `hom(A) · inv(A) = G(A)`. -/
  hom_comp_inv {A : α} :
    FreeCategory.IdEx A → FreeCategory.comp (hom.app A) (inv.app A) = G A

namespace FreeInvNatTrans

variable {α : Type u} {β : Type v} [FreeCategory α] [FreeCategory β] {F G : FreeFunctor α β}

/-- Symmetry of `FreeInvNatTrans`: swapping `hom` and `inv`. -/
def symm (e : FreeInvNatTrans F G) : FreeInvNatTrans G F where
  hom := e.inv
  inv := e.hom
  inv_comp_hom hA := e.hom_comp_inv hA
  hom_comp_inv hA := e.inv_comp_hom hA

/-- Every `FreeInvNatTrans F G` induces a `CategoryTheory.NatIso F.toCatFunctor G.toCatFunctor`. -/
def toCatNatIso (e : FreeInvNatTrans F G) : F.toCatFunctor ≅ G.toCatFunctor where
  hom := e.hom.toCatNatTrans
  inv := e.inv.toCatNatTrans
  hom_inv_id := by
    apply NatTrans.ext
    funext A
    apply FreeObj.Hom.ext
    exact e.inv_comp_hom A.2
  inv_hom_id := by
    apply NatTrans.ext
    funext A
    apply FreeObj.Hom.ext
    exact e.hom_comp_inv A.2

end FreeInvNatTrans

end Papers.arxiv_2306_09074
