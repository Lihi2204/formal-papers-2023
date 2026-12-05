module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Sarti, Jamie Vicary, "Posetal
   Diagrams for Logically-Structured Semistrict Higher Categories", arXiv:2305.11637,
   https://arxiv.org/abs/2305.11637, DOI: https://doi.org/10.4204/EPTCS.397.15. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.FiberedCategory.IndexedBundle
public import Papers.arxiv_2305_11637.IntervalPoset
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Whiskering

import Mathlib.Tactic.FinCases

/-!
# The Category of Labelled Intervals

This module formalizes the second half of Section 2.1 of Chiara Sarti and Jamie Vicary, *"Posetal
Diagrams for Logically-Structured Semistrict Higher Categories"* (`arXiv:2305.11637v4`): the
indexed category `labelledIntervalBun`, the Grothendieck construction
`LabelledInterval C := IndexedBundle (labelledIntervalBun C)`, the underlying shape Grothendieck
fibration `shapeForget C`, the post-composition functor `labelledIntervalMap`, its iterated
application, and the concrete examples (`eg:labelledintmain`, `eg:labelledintdisconnected`, and
`eg:labelledintmap`).

## Main declarations

- `Papers.arxiv_2305_11637.intervalMapFunctor`: `[f] : [P] ⥤ [Q]` as a functor between thin
  categories.
- `Papers.arxiv_2305_11637.labelledIntervalBun`: the indexed category
  `L_C : FinPartOrdᵒᵖ ⥤ Cat` sending `P` to `[P] ⥤ C` and `f` to `(- ∘ [f])`.
- `Papers.arxiv_2305_11637.LabelledInterval`,
  `Papers.arxiv_2305_11637.shapeForget`,
  `Papers.arxiv_2305_11637.isFibered_shapeForget`: the category `L(C)` of intervals labelled in
  `C` via `IndexedBundle`, its projection `U : L(C) ⥤ FinPartOrd`, and its Grothendieck fibration
  instance.
- `Papers.arxiv_2305_11637.labelledIntervalMap`,
  `Papers.arxiv_2305_11637.labelledIntervalCatFunctor`,
  `Papers.arxiv_2305_11637.iteratedLabelledInterval`: post-composition `L(F)`, the endofunctor
  `L(-)`, and the `n`-fold iterate `L^{n+1}(C)`.
- `Papers.arxiv_2305_11637.exLabelledMain`: Example `eg:labelledintmain` over
  `{a < (b | c) < d < e}`.
- `Papers.arxiv_2305_11637.discreteTwoLabelEquiv`: Example `eg:labelledintdisconnected` showing
  `([DiscreteTwo] ⥤ C) ≌ C × C`.
- `Papers.arxiv_2305_11637.exMapMor`, `Papers.arxiv_2305_11637.exMapMorProse`: Example
  `eg:labelledintmap` exhibiting a non-trivial shape and relabelling morphism in `L(C)`.

## Source correspondence

- `posetal.tex` (`arXiv:2305.11637v4`, Section 2.1):
  - Unlabelled `ndef` (`posetal.tex:457-468`): `labelledIntervalBun`, `LabelledInterval`
  - `eg:labelledintmain` (`posetal.tex:470-501`): `ExLabelPoset`, `exLabelledMain`
  - `eg:labelledintdisconnected` (`posetal.tex:502-507`): `discreteTwoLabelEquiv`
  - `eg:labelledintmap` (`posetal.tex:509-538`): `ExMapLabel`, `exMapDom`, `exMapCod`,
    `exMapMor`, `exMapCodProse`, `exMapMorProse`
  - Shape fibration `U` (`posetal.tex:540-541`): `shapeForget`, `isFibered_shapeForget`
  - Post-composition `L(F)` and iteration `L^{n+1}` (`posetal.tex:543-545`):
    `labelledIntervalMap`, `labelledIntervalCatFunctor`, `iteratedLabelledInterval`
-/

public section

namespace Papers.arxiv_2305_11637

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u' v'' u''

section LabelledIntervalCategory

/-- Interpret a morphism `f : P ⟶ Q` in `FinPartOrd.{w}` as a functor between the corresponding
thin categories. -/
@[expose] noncomputable def intervalMapFunctor {P Q : FinPartOrd.{w}} (f : P ⟶ Q) :
    (intervalPoset.{w} P : Type w) ⥤ (intervalPoset.{w} Q : Type w) :=
  (intervalFunctor.map f).hom.hom.monotone.functor

@[simp] lemma intervalMapFunctor_obj {P Q : FinPartOrd.{w}} (f : P ⟶ Q)
    (x : intervalPoset.{w} P) :
    (intervalMapFunctor f).obj x = intervalFunctor.map f x := rfl

lemma intervalMapFunctor_id (P : FinPartOrd.{w}) :
    intervalMapFunctor (𝟙 P) = 𝟭 (intervalPoset.{w} P : Type w) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  apply Subsingleton.elim

lemma intervalMapFunctor_comp {P Q R : FinPartOrd.{w}} (f : P ⟶ Q) (g : Q ⟶ R) :
    intervalMapFunctor (f ≫ g) = intervalMapFunctor f ⋙ intervalMapFunctor g := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  apply Subsingleton.elim

/-- The contravariant indexed category `L_C : FinPartOrd.{w}ᵒᵖ ⥤ Cat.{max w v, max w u v}` sending
`P` to the functor category `[P] ⥤ C` and `f : P ⟶ Q` to precomposition `(- ∘ [f])`. -/
@[expose] noncomputable def labelledIntervalBun (C : Type u) [Category.{v} C] :
    (FinPartOrd.{w})ᵒᵖ ⥤ Cat.{max w v, max w u v} where
  obj P := Cat.of ((intervalPoset.{w} P.unop : Type w) ⥤ C)
  map f := ((CategoryTheory.Functor.whiskeringLeft _ _ C).obj
    (intervalMapFunctor f.unop)).toCatHom
  map_id P := by
    apply Cat.Hom.ext
    change (CategoryTheory.Functor.whiskeringLeft _ _ C).obj (intervalMapFunctor (𝟙 P.unop)) = 𝟭 _
    rw [intervalMapFunctor_id]
    refine CategoryTheory.Functor.ext (fun X ↦ CategoryTheory.Functor.id_comp X) fun X Y α ↦ ?_
    ext x
    simp
  map_comp {P Q R} f g := by
    apply Cat.Hom.ext
    change (CategoryTheory.Functor.whiskeringLeft _ _ C).obj
        (intervalMapFunctor (g.unop ≫ f.unop)) =
      (CategoryTheory.Functor.whiskeringLeft _ _ C).obj (intervalMapFunctor f.unop) ⋙
        (CategoryTheory.Functor.whiskeringLeft _ _ C).obj (intervalMapFunctor g.unop)
    rw [intervalMapFunctor_comp]
    refine CategoryTheory.Functor.ext
      (fun X ↦ CategoryTheory.Functor.assoc
        (intervalMapFunctor g.unop) (intervalMapFunctor f.unop) X)
      fun X Y α ↦ ?_
    ext x
    simp only [CategoryTheory.Functor.whiskeringLeft_obj_obj, CategoryTheory.Functor.comp_obj,
      intervalMapFunctor_obj, CategoryTheory.Functor.whiskeringLeft_obj_map,
      CategoryTheory.Functor.whiskerLeft_app, eqToHom_refl, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.whiskerLeft_twice, Category.comp_id, Category.id_comp,
      CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.associator_inv_app,
      CategoryTheory.Functor.associator_hom_app]
    erw [Category.id_comp]

/-- The category `L(C)` of intervals labelled in `C`, defined as the Grothendieck construction
`IndexedBundle (labelledIntervalBun C)`. -/
abbrev LabelledInterval (C : Type u) [Category.{v} C] : Type (max (w + 1) u v) :=
  IndexedBundle (labelledIntervalBun.{w} C)

lemma labelledIntervalBun_obj (C : Type u) [Category.{v} C] (P : FinPartOrd.{w}) :
    ((labelledIntervalBun.{w} C).obj (op P) : Type (max w u v)) =
      ((intervalPoset.{w} P : Type w) ⥤ C) := rfl

lemma labelledIntervalBun_map_obj {C : Type u} [Category.{v} C] {P Q : FinPartOrd.{w}}
    (f : P ⟶ Q) (Y : (intervalPoset.{w} Q : Type w) ⥤ C) :
    (((labelledIntervalBun.{w} C).map f.op).toFunctor.obj Y :
        (intervalPoset.{w} P : Type w) ⥤ C) =
      intervalMapFunctor f ⋙ Y := rfl

lemma labelledIntervalBun_map_map {C : Type u} [Category.{v} C] {P Q : FinPartOrd.{w}}
    (f : P ⟶ Q) {Y₁ Y₂ : (intervalPoset.{w} Q : Type w) ⥤ C} (β : Y₁ ⟶ Y₂) :
    ((labelledIntervalBun.{w} C).map f.op).toFunctor.map β =
      CategoryTheory.Functor.whiskerLeft (intervalMapFunctor f) β := rfl

/-- The underlying shape projection functor `U : L(C) ⥤ FinPartOrd`. -/
@[expose] noncomputable def shapeForget (C : Type u) [Category.{v} C] :
    LabelledInterval.{w} C ⥤ FinPartOrd.{w} :=
  IndexedBundle.forget (labelledIntervalBun.{w} C)

/-- The shape projection `U : L(C) ⥤ FinPartOrd` is a Grothendieck fibration. -/
theorem isFibered_shapeForget (C : Type u) [Category.{v} C] :
    (shapeForget.{w} C).IsFibered :=
  IndexedBundle.instIsFiberedForget

lemma shapeForget_obj {C : Type u} [Category.{v} C] (X : LabelledInterval.{w} C) :
    (shapeForget.{w} C).obj X = X.base := rfl

lemma shapeForget_map {C : Type u} [Category.{v} C] {X Y : LabelledInterval.{w} C}
    (f : X ⟶ Y) : (shapeForget.{w} C).map f = f.base := rfl

end LabelledIntervalCategory

section PostCompositionAndIteration

/-- Post-composition functor `L(F) : L(C) ⥤ L(D)` induced by `F : C ⥤ D`, acting by
`(P, X) ↦ (P, F ∘ X)` and `(f, α) ↦ (f, F α)`. -/
@[expose] noncomputable def labelledIntervalMap {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    LabelledInterval.{w} C ⥤ LabelledInterval.{w} D where
  obj X := ⟨X.base, X.fiber ⋙ F⟩
  map {X Y} f :=
    { base := f.base
      fiber := CategoryTheory.Functor.whiskerRight f.fiber F }
  map_id X := by
    refine IndexedBundle.hom_ext rfl ?_
    apply CategoryTheory.NatTrans.ext
    funext x
    have hcomp : ∀ {G H K : ((labelledIntervalBun.{w} D).obj (op X.base) : Type _)}
        (α : G ⟶ H) (β : H ⟶ K), (α ≫ β).app x = α.app x ≫ β.app x := fun _ _ ↦ rfl
    have heqC : ∀ {G H : ((labelledIntervalBun.{w} C).obj (op X.base) : Type _)}
        (h : G = H), (eqToHom h : G ⟶ H).app x =
          eqToHom (CategoryTheory.Functor.congr_obj h x) := by
      intro G H h; subst h; rfl
    have heqD : ∀ {G H : ((labelledIntervalBun.{w} D).obj (op X.base) : Type _)}
        (h : G = H), (eqToHom h : G ⟶ H).app x =
          eqToHom (CategoryTheory.Functor.congr_obj h x) := by
      intro G H h; subst h; rfl
    change F.map ((𝟙 X : IndexedBundle.Hom X X).fiber.app x) = _
    rw [IndexedBundle.id_fiber, IndexedBundle.id_fiber, hcomp,
      heqC, heqD, heqD, CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_trans]
    rfl
  map_comp {X Y Z} f g := by
    refine IndexedBundle.hom_ext rfl ?_
    apply CategoryTheory.NatTrans.ext
    funext x
    have hcompC : ∀ {P : FinPartOrd.{w}}
        {G H K : ((labelledIntervalBun.{w} C).obj (op P) : Type _)}
        (α : G ⟶ H) (β : H ⟶ K) (y : intervalPoset.{w} P),
        (α ≫ β).app y = α.app y ≫ β.app y := fun _ _ _ ↦ rfl
    have hcompD : ∀ {P : FinPartOrd.{w}}
        {G H K : ((labelledIntervalBun.{w} D).obj (op P) : Type _)}
        (α : G ⟶ H) (β : H ⟶ K) (y : intervalPoset.{w} P),
        (α ≫ β).app y = α.app y ≫ β.app y := fun _ _ _ ↦ rfl
    have heqC : ∀ {P : FinPartOrd.{w}}
        {G H : ((labelledIntervalBun.{w} C).obj (op P) : Type _)}
        (h : G = H) (y : intervalPoset.{w} P),
        (eqToHom h : G ⟶ H).app y =
          eqToHom (CategoryTheory.Functor.congr_obj h y) := by
      intro P G H h y; subst h; rfl
    have heqD : ∀ {P : FinPartOrd.{w}}
        {G H : ((labelledIntervalBun.{w} D).obj (op P) : Type _)}
        (h : G = H) (y : intervalPoset.{w} P),
        (eqToHom h : G ⟶ H).app y =
          eqToHom (CategoryTheory.Functor.congr_obj h y) := by
      intro P G H h y; subst h; rfl
    have hwlC : ∀ {P Q : FinPartOrd.{w}} (k : P ⟶ Q)
        {G H : ((labelledIntervalBun.{w} C).obj (op Q) : Type _)}
        (β : G ⟶ H) (y : intervalPoset.{w} P),
        (((labelledIntervalBun.{w} C).map k.op).toFunctor.map β).app y =
          β.app ((intervalMapFunctor k).obj y) := by intros; rfl
    have hwlD : ∀ {P Q : FinPartOrd.{w}} (k : P ⟶ Q)
        {G H : ((labelledIntervalBun.{w} D).obj (op Q) : Type _)}
        (β : G ⟶ H) (y : intervalPoset.{w} P),
        (((labelledIntervalBun.{w} D).map k.op).toFunctor.map β).app y =
          β.app ((intervalMapFunctor k).obj y) := by intros; rfl
    have hwr : ∀ {P : FinPartOrd.{w}}
        {G H : ((intervalPoset.{w} P : Type w) ⥤ C)}
        (α : G ⟶ H) (y : intervalPoset.{w} P),
        (CategoryTheory.Functor.whiskerRight α F).app y = F.map (α.app y) := by intros; rfl
    change F.map ((f ≫ g).fiber.app x) = _
    rw [IndexedBundle.comp_fiber, IndexedBundle.comp_fiber]
    dsimp only
    erw [hcompC, hcompC, hcompD, hcompD, hcompD,
      hwlC, hwlD, hwr, hwr]
    erw [F.map_comp, F.map_comp, Category.assoc]
    erw [heqC, heqD]
    rw [CategoryTheory.eqToHom_map]
    erw [Category.assoc, CategoryTheory.eqToHom_trans]
    rfl

lemma labelledIntervalMap_obj_base {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (X : LabelledInterval.{w} C) :
    ((labelledIntervalMap.{w} F).obj X).base = X.base := rfl

lemma labelledIntervalMap_obj_fiber {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (X : LabelledInterval.{w} C) :
    ((labelledIntervalMap.{w} F).obj X).fiber = X.fiber ⋙ F := rfl

lemma labelledIntervalMap_map_base {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {X Y : LabelledInterval.{w} C}
    (f : X ⟶ Y) :
    ((labelledIntervalMap.{w} F).map f).base = f.base := rfl

lemma labelledIntervalMap_map_fiber {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {X Y : LabelledInterval.{w} C}
    (f : X ⟶ Y) :
    ((labelledIntervalMap.{w} F).map f).fiber =
      CategoryTheory.Functor.whiskerRight f.fiber F := rfl

lemma labelledIntervalMap_comp_shapeForget {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    labelledIntervalMap.{w} F ⋙ shapeForget.{w} D = shapeForget.{w} C := rfl

private lemma eqToHom_bun_app {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {G H : ((labelledIntervalBun.{w} C).obj (op P) : Type (max w u v))}
    (h : G = H) (x : intervalPoset.{w} P) :
    (eqToHom h : G ⟶ H).app x = eqToHom (CategoryTheory.Functor.congr_obj h x) := by
  subst h; rfl

private lemma bun_comp_app {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {G H K : ((labelledIntervalBun.{w} C).obj (op P) : Type (max w u v))}
    (α : G ⟶ H) (β : H ⟶ K) (x : intervalPoset.{w} P) :
    (α ≫ β).app x = α.app x ≫ β.app x := rfl

private lemma bun_whiskerRight_app {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {P : FinPartOrd.{w}}
    {G H : ((intervalPoset.{w} P : Type w) ⥤ C)}
    (α : G ⟶ H) (F : C ⥤ D) (x : intervalPoset.{w} P) :
    (CategoryTheory.Functor.whiskerRight α F).app x = F.map (α.app x) := rfl

private lemma bun_whiskerLeft_app {C : Type u} [Category.{v} C]
    {P Q : FinPartOrd.{w}} (f : P ⟶ Q)
    {G H : ((labelledIntervalBun.{w} C).obj (op Q) : Type (max w u v))}
    (β : G ⟶ H) (x : intervalPoset.{w} P) :
    (((labelledIntervalBun.{w} C).map f.op).toFunctor.map β).app x =
      β.app ((intervalMapFunctor f).obj x) := rfl

private lemma eqToHom_sameBase {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {F₁ F₂ : ((labelledIntervalBun.{w} C).obj (op P) : Type (max w u v))}
    (h : (⟨P, F₁⟩ : LabelledInterval.{w} C) = ⟨P, F₂⟩) :
    (eqToHom h : (⟨P, F₁⟩ : LabelledInterval.{w} C) ⟶ ⟨P, F₂⟩) =
      { base := 𝟙 P
        fiber := eqToHom (by
          have hF : F₁ = F₂ := by injection h
          subst hF; simp) } := by
  have hF : F₁ = F₂ := by injection h
  subst hF
  refine IndexedBundle.hom_ext ?_ ?_
  · simp [IndexedBundle.id_base]
  · simp [IndexedBundle.id_fiber]

private lemma eqToHom_conj_eq {C : Type u} [Category.{v} C] {X Y : C}
    (h₁ : X = X) (h₂ : Y = Y) (f : X ⟶ Y) :
    eqToHom h₁ ≫ f ≫ eqToHom h₂ = f := by
  simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]

lemma labelledIntervalMap_id (C : Type u) [Category.{v} C] :
    labelledIntervalMap.{w} (𝟭 C) = 𝟭 (LabelledInterval.{w} C) := by
  refine CategoryTheory.Functor.ext (fun X ↦ ?_) fun X Y f ↦ ?_
  · exact congrArg
      (fun G : ((intervalPoset.{w} X.base : Type w) ⥤ C) ↦ (⟨X.base, G⟩ : LabelledInterval.{w} C))
      (CategoryTheory.Functor.comp_id X.fiber)
  · erw [eqToHom_sameBase, eqToHom_sameBase]
    refine IndexedBundle.hom_ext
      (by
        erw [IndexedBundle.comp_base, IndexedBundle.comp_base]
        dsimp only
        erw [labelledIntervalMap_map_base, Category.id_comp, Category.comp_id]) ?_
    apply CategoryTheory.NatTrans.ext
    funext x
    erw [labelledIntervalMap_map_fiber, bun_whiskerRight_app]
    erw [bun_comp_app, IndexedBundle.comp_fiber, bun_comp_app, bun_comp_app,
      bun_whiskerLeft_app, IndexedBundle.comp_fiber, bun_comp_app, bun_comp_app,
      bun_whiskerLeft_app]
    dsimp only
    repeat erw [eqToHom_bun_app]
    simp only [CategoryTheory.Functor.id_map]
    repeat erw [Category.assoc]
    repeat erw [CategoryTheory.eqToHom_trans]
    exact (eqToHom_conj_eq _ _ (f.fiber.app x)).symm

lemma labelledIntervalMap_comp {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {E : Type u''} [Category.{v''} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    labelledIntervalMap.{w} (F ⋙ G) =
      labelledIntervalMap.{w} F ⋙ labelledIntervalMap.{w} G := by
  refine CategoryTheory.Functor.ext (fun X ↦ ?_) fun X Y f ↦ ?_
  · change (⟨X.base, X.fiber ⋙ F ⋙ G⟩ : LabelledInterval.{w} E) = ⟨X.base, (X.fiber ⋙ F) ⋙ G⟩
    exact congrArg
      (fun H : ((intervalPoset.{w} X.base : Type w) ⥤ E) ↦ (⟨X.base, H⟩ : LabelledInterval.{w} E))
      (CategoryTheory.Functor.assoc X.fiber F G).symm
  · erw [eqToHom_sameBase, eqToHom_sameBase]
    refine IndexedBundle.hom_ext
      (by
        erw [IndexedBundle.comp_base, IndexedBundle.comp_base]
        dsimp only
        erw [labelledIntervalMap_map_base, labelledIntervalMap_map_base,
          labelledIntervalMap_map_base, Category.id_comp, Category.comp_id]) ?_
    apply CategoryTheory.NatTrans.ext
    funext x
    erw [bun_comp_app, IndexedBundle.comp_fiber, bun_comp_app, bun_comp_app,
      bun_whiskerLeft_app, IndexedBundle.comp_fiber, bun_comp_app, bun_comp_app,
      bun_whiskerLeft_app]
    dsimp only
    repeat erw [labelledIntervalMap_map_fiber]
    repeat erw [bun_whiskerRight_app]
    repeat erw [eqToHom_bun_app]
    simp only [CategoryTheory.Functor.comp_map]
    repeat erw [Category.assoc]
    repeat erw [CategoryTheory.eqToHom_trans]
    exact (eqToHom_conj_eq _ _ (G.map (F.map (f.fiber.app x)))).symm

/-- The functor `L(-) : Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u v}` sending a category `C` to
`L(C)` and a functor `F` to `L(F)`. -/
@[expose] noncomputable def labelledIntervalCatFunctor :
    Cat.{v, u} ⥤ Cat.{max w v, max (w + 1) u v} where
  obj C := Cat.of (LabelledInterval.{w} C)
  map F := (labelledIntervalMap.{w} F.toFunctor).toCatHom
  map_id C := by
    apply Cat.Hom.ext
    exact labelledIntervalMap_id.{w} C
  map_comp F G := by
    apply Cat.Hom.ext
    exact labelledIntervalMap_comp.{w} F.toFunctor G.toFunctor

/-- The `(n + 1)`-fold iterate `L^{n+1}(C)` defined recursively by `L^1(C) := L(C)` and
`L^{n+2}(C) := L(L^{n+1}(C))`. -/
@[expose] noncomputable def iteratedLabelledInterval (C : Type u) [Category.{v} C] :
    ℕ → Cat.{max w v, max (w + 1) u v}
  | 0 => Cat.of (LabelledInterval.{w} C)
  | n + 1 => Cat.of (LabelledInterval.{w} (iteratedLabelledInterval C n))

@[simp] lemma iteratedLabelledInterval_zero (C : Type u) [Category.{v} C] :
    iteratedLabelledInterval.{w} C 0 = Cat.of (LabelledInterval.{w} C) := rfl

@[simp] lemma iteratedLabelledInterval_succ (C : Type u) [Category.{v} C] (n : ℕ) :
    iteratedLabelledInterval.{w} C (n + 1) =
      Cat.of (LabelledInterval.{w} (iteratedLabelledInterval.{w} C n)) := rfl

end PostCompositionAndIteration

section ConcreteExamples

/-- Objects of the thin posetal category of Example `eg:labelledintmain`:
`{x < f, g, h < α, β, γ < μ}`. -/
inductive ExLabelPoset : Type
  | x | f | g | h | α | β | γ | μ
  deriving DecidableEq

namespace ExLabelPoset

/-- Layer rank of elements in `{x < f, g, h < α, β, γ < μ}`. -/
@[expose] def rank : ExLabelPoset → Nat
  | x => 0
  | f | g | h => 1
  | α | β | γ => 2
  | μ => 3

instance instLE : LE ExLabelPoset where
  le u v := u = v ∨ rank u < rank v

instance instDecidableLE : DecidableRel (α := ExLabelPoset) (· ≤ ·) :=
  fun u v ↦ inferInstanceAs (Decidable (u = v ∨ rank u < rank v))

instance instPartialOrder : PartialOrder ExLabelPoset where
  le_refl u := Or.inl rfl
  le_trans u v w huv hvw := by
    change u = v ∨ rank u < rank v at huv
    change v = w ∨ rank v < rank w at hvw
    rcases huv with rfl | huv
    · exact hvw
    · rcases hvw with rfl | hvw
      · exact Or.inr huv
      · exact Or.inr (Nat.lt_trans huv hvw)
  le_antisymm u v huv hvu := by
    change u = v ∨ rank u < rank v at huv
    change v = u ∨ rank v < rank u at hvu
    rcases huv with rfl | huv
    · rfl
    · rcases hvu with rfl | hvu
      · rfl
      · exact absurd (Nat.lt_trans huv hvu) (Nat.lt_irrefl _)

end ExLabelPoset

/-- Labelling functor `X : [ExDiagEl] ⥤ ExLabelPosetᵒᵈ` from Example `eg:labelledintmain`,
mapping intervals to `{x < f, g, h < α, β, γ < μ}` with arrows directed from larger intervals
to smaller refinements. -/
@[expose] noncomputable def exLabelMainFunctor :
    (intervalPoset.{0} (FinPartOrd.of ExDiagEl) : Type) ⥤ ExLabelPosetᵒᵈ :=
  Monotone.functor
    (show Monotone (fun p : intervalPoset.{0} (FinPartOrd.of ExDiagEl) ↦
        OrderDual.toDual
          (match p.fst, p.snd with
          | .a, .a | .b, .b | .c, .c | .d, .d | .e, .e => ExLabelPoset.x
          | .a, .b | .c, .d => ExLabelPoset.g
          | .a, .c | .b, .d => ExLabelPoset.f
          | .d, .e => ExLabelPoset.h
          | .a, .d => ExLabelPoset.α
          | .b, .e => ExLabelPoset.β
          | .c, .e => ExLabelPoset.γ
          | .a, .e => ExLabelPoset.μ
          | _, _ => ExLabelPoset.x)) from fun p q h ↦ by
      rcases p with ⟨p₁, p₂, hp⟩
      rcases q with ⟨q₁, q₂, hq⟩
      have h₁ : p₁ ≤ q₁ := h.1
      have h₂ : q₂ ≤ p₂ := h.2
      clear h
      change ExDiagEl.leRel p₁ p₂ = true at hp
      change ExDiagEl.leRel q₁ q₂ = true at hq
      change ExDiagEl.leRel p₁ q₁ = true at h₁
      change ExDiagEl.leRel q₂ p₂ = true at h₂
      cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> revert hp hq h₁ h₂ <;> decide)

/-- The labelled interval `(ExDiagEl, exLabelMainFunctor) : LabelledInterval ExLabelPosetᵒᵈ`
from Example `eg:labelledintmain`. -/
@[expose] noncomputable def exLabelledMain : LabelledInterval.{0} ExLabelPosetᵒᵈ :=
  ⟨FinPartOrd.of ExDiagEl, exLabelMainFunctor⟩

private lemma discreteTwo_interval_eq_of_le
    {i j : (intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type)} (h : i ≤ j) :
    i = j := by
  have hfst : i.fst = j.fst := h.1
  exact Interval.ext hfst (i.le.symm.trans (hfst.trans j.le))

private def discreteTwoObj {C : Type u} (p : C × C) : Bool → C
  | false => p.1
  | true => p.2

private def discreteTwoHom {C : Type u} [Category.{v} C] {p q : C × C} (f : p ⟶ q) :
    (b : Bool) → (discreteTwoObj p b ⟶ discreteTwoObj q b)
  | false => f.1
  | true => f.2

private noncomputable def discreteTwoToProd (C : Type u) [Category.{v} C] :
    ((intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type) ⥤ C) ⥤ C × C where
  obj X := (X.obj ⟨⟨false⟩, ⟨false⟩, le_rfl⟩, X.obj ⟨⟨true⟩, ⟨true⟩, le_rfl⟩)
  map α := (α.app ⟨⟨false⟩, ⟨false⟩, le_rfl⟩, α.app ⟨⟨true⟩, ⟨true⟩, le_rfl⟩)

private noncomputable def prodToDiscreteTwo (C : Type u) [Category.{v} C] :
    C × C ⥤ ((intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type) ⥤ C) where
  obj p :=
    { obj := fun i ↦ discreteTwoObj p i.fst.val
      map := fun {i j} h ↦ eqToHom (by rw [discreteTwo_interval_eq_of_le h.le]) }
  map {p q} f :=
    { app := fun i ↦ discreteTwoHom f i.fst.val
      naturality := fun {i j} h ↦ by
        have hij := discreteTwo_interval_eq_of_le h.le
        subst hij
        have hsub : h = 𝟙 i := Subsingleton.elim _ _
        subst hsub
        simp }
  map_id p := by
    apply CategoryTheory.NatTrans.ext
    funext i
    rcases i with ⟨⟨_ | _⟩, ⟨_ | _⟩, hi⟩
    · rfl
    · cases hi
    · cases hi
    · rfl
  map_comp f g := by
    apply CategoryTheory.NatTrans.ext
    funext i
    rcases i with ⟨⟨_ | _⟩, ⟨_ | _⟩, hi⟩
    · rfl
    · cases hi
    · cases hi
    · rfl

private lemma discreteTwo_eq_false {i : (intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type)}
    (h : i.fst.val = false) :
    i = ⟨⟨false⟩, ⟨false⟩, le_rfl⟩ := by
  have hsnd : i.snd.val = false := by
    have hle : i.fst.val = i.snd.val := congrArg DiscreteTwo.val i.le
    exact hle.symm.trans h
  exact Interval.ext (DiscreteTwo.ext h) (DiscreteTwo.ext hsnd)

private lemma discreteTwo_eq_true {i : (intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type)}
    (h : i.fst.val = true) :
    i = ⟨⟨true⟩, ⟨true⟩, le_rfl⟩ := by
  have hsnd : i.snd.val = true := by
    have hle : i.fst.val = i.snd.val := congrArg DiscreteTwo.val i.le
    exact hle.symm.trans h
  exact Interval.ext (DiscreteTwo.ext h) (DiscreteTwo.ext hsnd)

private noncomputable def discreteTwoUnitApp {C : Type u} [Category.{v} C]
    (X : (intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type) ⥤ C)
    (i : (intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type)) :
    X.obj i ≅ ((prodToDiscreteTwo C).obj ((discreteTwoToProd C).obj X)).obj i :=
  eqToIso (by
    cases h : i.fst.val
    · rw [discreteTwo_eq_false h]; rfl
    · rw [discreteTwo_eq_true h]; rfl)

private noncomputable def discreteTwoUnitComp {C : Type u} [Category.{v} C]
    (X : (intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type) ⥤ C) :
    X ≅ (prodToDiscreteTwo C).obj ((discreteTwoToProd C).obj X) where
  hom :=
    { app := fun i ↦ (discreteTwoUnitApp X i).hom
      naturality := fun {i j} h ↦ by
        have hij := discreteTwo_interval_eq_of_le h.le
        subst hij
        have hsub : h = 𝟙 i := Subsingleton.elim _ _
        subst hsub
        simp [discreteTwoUnitApp] }
  inv :=
    { app := fun i ↦ (discreteTwoUnitApp X i).inv
      naturality := fun {i j} h ↦ by
        have hij := discreteTwo_interval_eq_of_le h.le
        subst hij
        have hsub : h = 𝟙 i := Subsingleton.elim _ _
        subst hsub
        simp [discreteTwoUnitApp] }
  hom_inv_id := by
    apply CategoryTheory.NatTrans.ext
    funext i
    simp [discreteTwoUnitApp]
  inv_hom_id := by
    apply CategoryTheory.NatTrans.ext
    funext i
    simp [discreteTwoUnitApp]

/-- Equivalence of categories `([DiscreteTwo] ⥤ C) ≌ C × C` showing that a labelling of shape
`DiscreteTwo = 1 + 1` in `C` is simply a pair of objects of `C` (Example
`eg:labelledintdisconnected`). -/
noncomputable def discreteTwoLabelEquiv (C : Type u) [Category.{v} C] :
    ((intervalPoset.{0} (FinPartOrd.of DiscreteTwo) : Type) ⥤ C) ≌ C × C where
  functor := discreteTwoToProd C
  inverse := prodToDiscreteTwo C
  unitIso :=
    { hom :=
        { app := fun X ↦ (discreteTwoUnitComp X).hom
          naturality := fun {X Y} α ↦ by
            apply CategoryTheory.NatTrans.ext
            funext i
            dsimp [discreteTwoUnitComp, discreteTwoUnitApp, prodToDiscreteTwo,
              discreteTwoToProd, discreteTwoObj, discreteTwoHom]
            rcases i with ⟨⟨_ | _⟩, ⟨_ | _⟩, hi⟩
            · dsimp only [eqToIso]
              erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
            · cases hi
            · cases hi
            · dsimp only [eqToIso]
              erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] }
      inv :=
        { app := fun X ↦ (discreteTwoUnitComp X).inv
          naturality := fun {X Y} α ↦ by
            apply CategoryTheory.NatTrans.ext
            funext i
            dsimp [discreteTwoUnitComp, discreteTwoUnitApp, prodToDiscreteTwo,
              discreteTwoToProd, discreteTwoObj, discreteTwoHom]
            rcases i with ⟨⟨_ | _⟩, ⟨_ | _⟩, hi⟩
            · simp only [eqToIso, eqToHom_refl, Category.comp_id, Category.id_comp]
            · cases hi
            · cases hi
            · simp only [eqToIso, eqToHom_refl, Category.comp_id, Category.id_comp] }
      hom_inv_id := by
        apply CategoryTheory.NatTrans.ext
        funext X
        exact (discreteTwoUnitComp X).hom_inv_id
      inv_hom_id := by
        apply CategoryTheory.NatTrans.ext
        funext X
        exact (discreteTwoUnitComp X).inv_hom_id }
  counitIso :=
    { hom :=
        { app := fun p ↦ 𝟙 p
          naturality := fun {p q} f ↦ by
            dsimp [prodToDiscreteTwo, discreteTwoToProd, discreteTwoObj, discreteTwoHom]
            simp only [Category.comp_id, Category.id_comp] }
      inv :=
        { app := fun p ↦ 𝟙 p
          naturality := fun {p q} f ↦ by
            dsimp [prodToDiscreteTwo, discreteTwoToProd, discreteTwoObj, discreteTwoHom]
            simp only [Category.comp_id, Category.id_comp] }
      hom_inv_id := by
        apply CategoryTheory.NatTrans.ext
        funext p
        dsimp [prodToDiscreteTwo, discreteTwoToProd, discreteTwoObj]
        simp only [Category.comp_id]
      inv_hom_id := by
        apply CategoryTheory.NatTrans.ext
        funext p
        dsimp [prodToDiscreteTwo, discreteTwoToProd, discreteTwoObj]
        simp only [Category.comp_id]
        rfl }
  functor_unitIso_comp X := by
    change (discreteTwoToProd C).map (discreteTwoUnitComp X).hom ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id]
    dsimp [discreteTwoUnitComp, discreteTwoUnitApp, discreteTwoToProd, discreteTwoObj]
    apply Prod.ext <;> simp only [eqToIso] <;> rfl

/-- Four-object thin poset `{f < g < (x | y)}` used as the label category in Example
`eg:labelledintmap` (`arXiv:2305.11637v4`, `posetal.tex:509-538`). -/
inductive ExMapLabel : Type
  | x | g | f | y
  deriving DecidableEq

namespace ExMapLabel

/-- Partial order relation `u ≤ v` on `{f < g < (x | y)}`: `u = v`, `u = f`, or `u = g` with
`v ∈ {x, y}`. -/
@[expose] def leRel (u v : ExMapLabel) : Bool :=
  match u, v with
  | f, _ => true
  | g, g | g, x | g, y => true
  | x, x => true
  | y, y => true
  | _, _ => false

instance instLE : LE ExMapLabel where
  le u v := leRel u v = true

instance instDecidableLE : DecidableRel (α := ExMapLabel) (· ≤ ·) :=
  fun u v ↦ inferInstanceAs (Decidable (leRel u v = true))

instance instPartialOrder : PartialOrder ExMapLabel where
  le_refl u := by cases u <;> decide
  le_trans u v w huv hvw := by cases u <;> cases v <;> cases w <;> revert huv hvw <;> decide
  le_antisymm u v huv hvu := by cases u <;> cases v <;> revert huv hvu <;> decide

end ExMapLabel

/-- The four-element diamond poset `{a < (b | c) < d}` used in Examples `eg:labelledintmap` and
local functor examples. -/
inductive DiamondPoset : Type
  | a | b | c | d
  deriving DecidableEq

namespace DiamondPoset

instance instFintype : Fintype DiamondPoset :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | 0 => a
        | 1 => b
        | 2 => c
        | 3 => d
      invFun := fun
        | a => 0
        | b => 1
        | c => 2
        | d => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Ordering relation on `{a < (b | c) < d}`. -/
@[expose] def leRel (x y : DiamondPoset) : Bool :=
  match x, y with
  | a, _ => true
  | b, b | b, d => true
  | c, c | c, d => true
  | d, d => true
  | _, _ => false

instance instLE : LE DiamondPoset where
  le x y := leRel x y = true

instance instDecidableLE : DecidableRel (α := DiamondPoset) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (leRel x y = true))

instance instPartialOrder : PartialOrder DiamondPoset where
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> revert hxy hyz <;> decide
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> revert hxy hyx <;> decide

end DiamondPoset

/-- Domain labelled interval `(Bool, X)` of Example `eg:labelledintmap` over `{⊥ < ⊤}`,
sending `[⊥, ⊥] ↦ x`, `[⊥, ⊤] ↦ f`, `[⊤, ⊤] ↦ y`. -/
@[expose] noncomputable def exMapDom : LabelledInterval.{0} ExMapLabel :=
  ⟨FinPartOrd.of Bool,
    Monotone.functor
      (show Monotone (fun p : intervalPoset.{0} (FinPartOrd.of Bool) ↦
          match p.fst, p.snd with
          | false, false => ExMapLabel.x
          | false, true => ExMapLabel.f
          | true, true => ExMapLabel.y
          | true, false => ExMapLabel.x) from fun p q h ↦ by
        rcases p with ⟨p₁, p₂, hp⟩
        rcases q with ⟨q₁, q₂, hq⟩
        have h₁ : p₁ ≤ q₁ := h.1
        have h₂ : q₂ ≤ p₂ := h.2
        cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
          first
          | exact absurd (hp rfl) Bool.noConfusion
          | exact absurd (hq rfl) Bool.noConfusion
          | exact absurd (h₁ rfl) Bool.noConfusion
          | exact absurd (h₂ rfl) Bool.noConfusion
          | (dsimp only; decide))⟩

/-- Codomain labelled interval `({a < (b | c) < d}, Y)` of Example `eg:labelledintmap` matching
the `v4` TikZ diagram (`posetal.tex:515-537`), labelling `[a,a], [a,c], [c,c]` with `x`,
`[b,b], [b,d], [d,d]` with `y`, `[a,b], [c,d]` with `g`, and `[a,d]` with `f`. -/
@[expose] noncomputable def exMapCod : LabelledInterval.{0} ExMapLabel :=
  ⟨FinPartOrd.of DiamondPoset,
    Monotone.functor
      (show Monotone (fun p : intervalPoset.{0} (FinPartOrd.of DiamondPoset) ↦
          match p.fst, p.snd with
          | .a, .a | .a, .c | .c, .c => ExMapLabel.x
          | .b, .b | .b, .d | .d, .d => ExMapLabel.y
          | .a, .b | .c, .d => ExMapLabel.g
          | .a, .d => ExMapLabel.f
          | _, _ => ExMapLabel.x) from fun p q h ↦ by
        rcases p with ⟨p₁, p₂, hp⟩
        rcases q with ⟨q₁, q₂, hq⟩
        have h₁ : p₁ ≤ q₁ := h.1
        have h₂ : q₂ ≤ p₂ := h.2
        clear h
        change DiamondPoset.leRel p₁ p₂ = true at hp
        change DiamondPoset.leRel q₁ q₂ = true at hq
        change DiamondPoset.leRel p₁ q₁ = true at h₁
        change DiamondPoset.leRel q₂ p₂ = true at h₂
        cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> revert hp hq h₁ h₂ <;> decide)⟩

/-- Shape map `f : {⊥ < ⊤} → {a < (b | c) < d}` sending `⊥ ↦ a, ⊤ ↦ d` (Example
`eg:labelledintmap`). -/
@[expose] noncomputable def exMapShape : FinPartOrd.of Bool ⟶ FinPartOrd.of DiamondPoset :=
  FinPartOrd.ofHom
    { toFun := fun
        | false => DiamondPoset.a
        | true => DiamondPoset.d
      monotone' := fun x y h ↦ by
        cases x <;> cases y <;> first | exact absurd (h rfl) Bool.noConfusion | decide }

/-- Morphism `(f, α) : exMapDom ⟶ exMapCod` in `L(ExMapLabel)` matching the `v4` TikZ diagram of
Example `eg:labelledintmap` (`posetal.tex:515-537`), with components `id_x`, `id_f`, `id_y` (note
that `posetal.tex:513` describes the middle component as `f → g`, realized in `exMapMorProse`). -/
@[expose] noncomputable def exMapMor : exMapDom ⟶ exMapCod where
  base := exMapShape
  fiber :=
    { app := fun p ↦ by
        rcases p with ⟨p₁, p₂, hp⟩
        cases p₁ <;> cases p₂
        · exact homOfLE (le_rfl : ExMapLabel.x ≤ ExMapLabel.x)
        · exact homOfLE (le_rfl : ExMapLabel.f ≤ ExMapLabel.f)
        · exact absurd (hp rfl) Bool.noConfusion
        · exact homOfLE (le_rfl : ExMapLabel.y ≤ ExMapLabel.y)
      naturality := fun {p q} h ↦ by
        apply Subsingleton.elim }

lemma exMapMor_base : exMapMor.base = exMapShape := rfl

lemma exMapMor_labels_match (p : Interval Bool) :
    exMapDom.fiber.obj p = exMapCod.fiber.obj (Interval.map exMapShape.hom.hom p) := by
  rcases p with ⟨p₁, p₂, hp⟩
  cases p₁ <;> cases p₂
  · rfl
  · rfl
  · exact absurd (hp rfl) Bool.noConfusion
  · rfl

/-- Codomain labelled interval `({a < (b | c) < d}, Y)` for the prose reading of Example
`eg:labelledintmap` (`posetal.tex:513`), labelling `[a,b], [c,d], [a,d]` with `g`. -/
@[expose] noncomputable def exMapCodProse : LabelledInterval.{0} ExMapLabel :=
  ⟨FinPartOrd.of DiamondPoset,
    Monotone.functor
      (show Monotone (fun p : intervalPoset.{0} (FinPartOrd.of DiamondPoset) ↦
          match p.fst, p.snd with
          | .a, .a | .a, .c | .c, .c => ExMapLabel.x
          | .b, .b | .b, .d | .d, .d => ExMapLabel.y
          | .a, .b | .c, .d | .a, .d => ExMapLabel.g
          | _, _ => ExMapLabel.x) from fun p q h ↦ by
        rcases p with ⟨p₁, p₂, hp⟩
        rcases q with ⟨q₁, q₂, hq⟩
        have h₁ : p₁ ≤ q₁ := h.1
        have h₂ : q₂ ≤ p₂ := h.2
        clear h
        change DiamondPoset.leRel p₁ p₂ = true at hp
        change DiamondPoset.leRel q₁ q₂ = true at hq
        change DiamondPoset.leRel p₁ q₁ = true at h₁
        change DiamondPoset.leRel q₂ p₂ = true at h₂
        cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> revert hp hq h₁ h₂ <;> decide)⟩

/-- Morphism `(f, α) : exMapDom ⟶ exMapCodProse` in `L(ExMapLabel)` matching the prose
description in Example `eg:labelledintmap` (`posetal.tex:513`), with components `id_x`, `f → g`,
and `id_y`. -/
@[expose] noncomputable def exMapMorProse : exMapDom ⟶ exMapCodProse where
  base := exMapShape
  fiber :=
    { app := fun p ↦ by
        rcases p with ⟨p₁, p₂, hp⟩
        cases p₁ <;> cases p₂
        · exact homOfLE (le_rfl : ExMapLabel.x ≤ ExMapLabel.x)
        · exact homOfLE (by decide : ExMapLabel.f ≤ ExMapLabel.g)
        · exact absurd (hp rfl) Bool.noConfusion
        · exact homOfLE (le_rfl : ExMapLabel.y ≤ ExMapLabel.y)
      naturality := fun {p q} h ↦ by
        apply Subsingleton.elim }

end ConcreteExamples

end Papers.arxiv_2305_11637
