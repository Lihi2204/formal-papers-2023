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

public import Papers.arxiv_2305_11637.LabelledInterval
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Whiskering

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# The Limit Procedure for Labelled Intervals

This module formalizes Section 3.1 of Chiara Sarti and Jamie Vicary, *"Posetal Diagrams for
Logically-Structured Semistrict Higher Categories"* (`arXiv:2305.11637v4`): pointwise limits in
functor categories, the limit procedure (`constr:limit`) in `LabelledInterval C`, well-definedness
(`lemma:contractwelldefn`), preservation of pointwise limits under base change
(`prop:basechangecont`), soundness (`thm:contractsound`), finite completeness of
`LabelledInterval C` (`cor:jcompletelabelint`), preservation of limits by `shapeForget` when
`C` has an initial object (`prop:fibpresliminit`), and preservation and reflection of
limit-procedure cones by `labelledIntervalMap F` (`lemma:relabelpostcomppresrefl`).

## Main declarations

- `Papers.arxiv_2305_11637.IsPointwiseLimit`,
  `Papers.arxiv_2305_11637.isPointwiseLimit_of_hasLimitsOfShape`,
  `Papers.arxiv_2305_11637.IsPointwiseLimit.isLimit`: pointwise limits in functor categories.
- `Papers.arxiv_2305_11637.limitBaseDiagram`,
  `Papers.arxiv_2305_11637.limitBaseRelabel`,
  `Papers.arxiv_2305_11637.FiberLimitData`,
  `Papers.arxiv_2305_11637.limitFiberCone`,
  `Papers.arxiv_2305_11637.limitProcedureConeFrom`,
  `Papers.arxiv_2305_11637.limitProcedureCone`,
  `Papers.arxiv_2305_11637.limitProcedure_isWellDefined`: Construction `constr:limit` and its
  well-definedness (`lemma:contractwelldefn`).
- `Papers.arxiv_2305_11637.whiskeringLeft_preservesPointwiseLimits`,
  `Papers.arxiv_2305_11637.whiskeringLeft_intervalMap_preservesPointwiseLimits`: base-change
  preservation of pointwise limits (`prop:basechangecont`).
- `Papers.arxiv_2305_11637.isLimit_limitProcedureCone`,
  `Papers.arxiv_2305_11637.limitProcedure_sound`: soundness of the limit procedure
  (`thm:contractsound`).
- `Papers.arxiv_2305_11637.hasLimitsOfShape_labelledInterval`,
  `Papers.arxiv_2305_11637.hasFiniteLimits_labelledInterval`: completeness of
  `LabelledInterval C` for finite diagrams (`cor:jcompletelabelint`).
- `Papers.arxiv_2305_11637.shapeLeftAdjoint`,
  `Papers.arxiv_2305_11637.shapeLeftAdjoint_adjunction`,
  `Papers.arxiv_2305_11637.preservesLimitsOfSize_shapeForget`: left adjoint to `shapeForget` and
  continuity when `C` has an initial object (`prop:fibpresliminit`).
- `Papers.arxiv_2305_11637.labelledIntervalMap_preserves_limitProcedure`,
  `Papers.arxiv_2305_11637.preservesLimitsOfShape_labelledIntervalMap`,
  `Papers.arxiv_2305_11637.labelledIntervalMap_reflects_limitProcedure`,
  `Papers.arxiv_2305_11637.reflectsLimitsOfShape_labelledIntervalMap`: preservation and
  reflection under post-composition `labelledIntervalMap F` (`lemma:relabelpostcomppresrefl`).

## Source correspondence

- `posetal.tex` (`arXiv:2305.11637v4`, Section 3.1):
  - Pointwise limit `ndef` (`posetal.tex:693-696`): `IsPointwiseLimit`,
    `isPointwiseLimit_of_hasLimitsOfShape`, `IsPointwiseLimit.isLimit`
  - `constr:limit` (`posetal.tex:700-719`): `limitBaseDiagram`, `limitBaseRelabel`,
    `FiberLimitData`, `limitFiberCone`, `limitProcedureConeFrom`, `limitProcedureCone`
  - `lemma:contractwelldefn` (`posetal.tex:731-748`): `limitBaseRelabel_naturality`,
    `isPointwiseLimit_limitFiberCone`, `isLimit_limitFiberCone`, `limitProcedure_isWellDefined`
  - `prop:basechangecont` (`posetal.tex:750-761`): `whiskeringLeft_preservesPointwiseLimits`,
    `whiskeringLeft_intervalMap_preservesPointwiseLimits`
  - `thm:contractsound` (`posetal.tex:763-774`): `isLimit_limitProcedureCone`,
    `limitProcedure_sound`
  - `cor:jcompletelabelint` (`posetal.tex:776-785`): `hasLimitsOfShape_labelledInterval`,
    `hasFiniteLimits_labelledInterval`
  - `prop:fibpresliminit` (`posetal.tex:788-797`): `shapeLeftAdjoint`,
    `shapeLeftAdjoint_adjunction`, `preservesLimitsOfSize_shapeForget`
  - `lemma:relabelpostcomppresrefl` (`posetal.tex:800-816`):
    `labelledIntervalMap_preserves_limitProcedure`, `preservesLimitsOfShape_labelledIntervalMap`,
    `labelledIntervalMap_reflects_limitProcedure`, `reflectsLimitsOfShape_labelledIntervalMap`
-/

public section

namespace Papers.arxiv_2305_11637

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u' v'' u''

section PointwiseLimits

/-- A cone `c : Cone G` over a functor-valued diagram `G : J ⥤ (K ⥤ C)` is a pointwise limit if
for every `k : K`, its evaluation `((evaluation K C).obj k).mapCone c` is a limit cone in `C`. -/
def IsPointwiseLimit {J : Type u'} [Category.{v'} J] {K : Type u''} [Category.{v''} K]
    {C : Type u} [Category.{v} C] {G : J ⥤ (K ⥤ C)} (c : Cone G) : Prop :=
  ∀ k : K, Nonempty (IsLimit (((evaluation K C).obj k).mapCone c))

lemma isPointwiseLimit_iff {J : Type u'} [Category.{v'} J] {K : Type u''} [Category.{v''} K]
    {C : Type u} [Category.{v} C] {G : J ⥤ (K ⥤ C)} (c : Cone G) :
    IsPointwiseLimit c ↔ ∀ k : K, Nonempty (IsLimit (((evaluation K C).obj k).mapCone c)) :=
  Iff.rfl

/-- If `C` has `J`-limits, every limit cone in `K ⥤ C` is pointwise. -/
theorem isPointwiseLimit_of_hasLimitsOfShape {J : Type u'} [Category.{v'} J]
    {K : Type u''} [Category.{v''} K] {C : Type u} [Category.{v} C] [HasLimitsOfShape J C]
    {G : J ⥤ (K ⥤ C)} {c : Cone G} (hc : IsLimit c) : IsPointwiseLimit c :=
  fun k ↦ ⟨isLimitOfPreserves ((evaluation K C).obj k) hc⟩

/-- Every pointwise limit cone in `K ⥤ C` is a limit cone. -/
noncomputable def IsPointwiseLimit.isLimit {J : Type u'} [Category.{v'} J]
    {K : Type u''} [Category.{v''} K] {C : Type u} [Category.{v} C]
    {G : J ⥤ (K ⥤ C)} {c : Cone G} (hc : IsPointwiseLimit c) : IsLimit c :=
  evaluationJointlyReflectsLimits c fun k ↦ (hc k).some

/-- Pointwise limit cones are invariant under isomorphism of cones. -/
theorem IsPointwiseLimit.of_iso {J : Type u'} [Category.{v'} J]
    {K : Type u''} [Category.{v''} K] {C : Type u} [Category.{v} C]
    {G : J ⥤ (K ⥤ C)} {c c' : Cone G} (hc : IsPointwiseLimit c) (e : c ≅ c') :
    IsPointwiseLimit c' :=
  fun k ↦ ⟨IsLimit.ofIsoLimit (hc k).some
    ((Cone.functoriality G ((evaluation K C).obj k)).mapIso e)⟩

end PointwiseLimits

section LimitProcedureConstruction

private lemma eqToHom_functor_app {A : Type u'} [Category.{v'} A]
    {B : Type u} [Category.{v} B] {F₁ F₂ : A ⥤ B} (h : F₁ = F₂) (x : A) :
    (eqToHom h : F₁ ⟶ F₂).app x = eqToHom (CategoryTheory.Functor.congr_obj h x) := by
  subst h; rfl

private lemma eqToHom_bun_app {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {G H : ((labelledIntervalBun.{w} C).obj (op P) : Type (max w u v))}
    (h : G = H) (x : intervalPoset.{w} P) :
    (eqToHom h : G ⟶ H).app x = eqToHom (CategoryTheory.Functor.congr_obj h x) := by
  subst h; rfl

private lemma bun_comp_app {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {G H K : ((labelledIntervalBun.{w} C).obj (op P) : Type (max w u v))}
    (α : G ⟶ H) (β : H ⟶ K) (x : intervalPoset.{w} P) :
    (α ≫ β).app x = α.app x ≫ β.app x := rfl

private lemma functor_comp_app {A : Type u'} [Category.{v'} A] {B : Type u} [Category.{v} B]
    {G H K : A ⥤ B} (α : G ⟶ H) (β : H ⟶ K) (x : A) :
    (α ≫ β).app x = α.app x ≫ β.app x := rfl

private lemma bun_whiskerLeft_app {C : Type u} [Category.{v} C]
    {P Q : FinPartOrd.{w}} (f : P ⟶ Q)
    {G H : ((labelledIntervalBun.{w} C).obj (op Q) : Type (max w u v))}
    (β : G ⟶ H) (x : intervalPoset.{w} P) :
    (((labelledIntervalBun.{w} C).map f.op).toFunctor.map β).app x =
      β.app ((intervalMapFunctor f).obj x) := rfl

private lemma intervalMapFunctor_comp_obj {P Q R : FinPartOrd.{w}} (f : P ⟶ Q) (g : Q ⟶ R)
    (p : intervalPoset.{w} P) :
    (intervalMapFunctor g).obj ((intervalMapFunctor f).obj p) =
      (intervalMapFunctor (f ≫ g)).obj p := by rw [intervalMapFunctor_comp]; rfl

private def liFiberFun {C : Type u} [Category.{v} C] (X : LabelledInterval.{w} C) :
    (intervalPoset.{w} X.base : Type w) ⥤ C := X.fiber

private def liHomTrans {C : Type u} [Category.{v} C] {X Y : LabelledInterval.{w} C}
    (f : X ⟶ Y) : liFiberFun X ⟶ intervalMapFunctor f.base ⋙ liFiberFun Y := f.fiber

private def liHomApp {C : Type u} [Category.{v} C] {X Y : LabelledInterval.{w} C}
    (f : X ⟶ Y) (p : intervalPoset.{w} X.base) :
    (liFiberFun X).obj p ⟶ (liFiberFun Y).obj ((intervalMapFunctor f.base).obj p) :=
  (liHomTrans f).app p

private lemma liHomTrans_app {C : Type u} [Category.{v} C] {X Y : LabelledInterval.{w} C}
    (f : X ⟶ Y) (p : intervalPoset.{w} X.base) :
    (liHomTrans f).app p = liHomApp f p := rfl

private lemma liHomApp_mk {C : Type u} [Category.{v} C] {X Y : LabelledInterval.{w} C}
    (b : X.base ⟶ Y.base) (α : liFiberFun X ⟶ intervalMapFunctor b ⋙ liFiberFun Y)
    (p : intervalPoset.{w} X.base) :
    liHomApp ({ base := b, fiber := α } : X ⟶ Y) p = α.app p := rfl

private lemma liHom_ext {C : Type u} [Category.{v} C] {X Y : LabelledInterval.{w} C}
    {f g : X ⟶ Y} (hb : f.base = g.base)
    (hf : ∀ p : intervalPoset.{w} X.base,
      liHomApp f p = liHomApp g p ≫ eqToHom (by rw [hb])) :
    f = g := by
  rcases f with ⟨fb, ff⟩; rcases g with ⟨gb, gf⟩; dsimp only at hb; subst hb
  refine IndexedBundle.hom_ext rfl ?_
  simp only [CategoryTheory.eqToHom_refl, Category.comp_id]
  apply CategoryTheory.NatTrans.ext; funext p
  have hp := hf p; simp only [CategoryTheory.eqToHom_refl, Category.comp_id] at hp; exact hp

private lemma liHomApp_id {C : Type u} [Category.{v} C] (X : LabelledInterval.{w} C)
    (p : intervalPoset.{w} X.base) :
    liHomApp (𝟙 X) p =
      eqToHom (by rw [IndexedBundle.id_base, intervalMapFunctor_id]; rfl) := by
  change (𝟙 X : X ⟶ X).fiber.app p = _
  rw [IndexedBundle.id_fiber]; erw [eqToHom_bun_app]; rfl

private lemma liHomApp_comp {C : Type u} [Category.{v} C]
    {X Y Z : LabelledInterval.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p : intervalPoset.{w} X.base) :
    liHomApp (f ≫ g) p =
      liHomApp f p ≫ liHomApp g ((intervalMapFunctor f.base).obj p) ≫
        eqToHom (by rw [IndexedBundle.comp_base, intervalMapFunctor_comp]; rfl) := by
  change (f ≫ g).fiber.app p = _; rw [IndexedBundle.comp_fiber]
  erw [bun_comp_app, bun_comp_app, bun_whiskerLeft_app, eqToHom_bun_app]; rfl

private lemma liHomApp_eq {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} {f g : X ⟶ Y} (h : f = g)
    (p : intervalPoset.{w} X.base) :
    liHomApp f p = liHomApp g p ≫ eqToHom (by rw [h]) := by
  subst h; rw [CategoryTheory.eqToHom_refl, Category.comp_id]

private lemma liHomApp_congr {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} (f : X ⟶ Y)
    {p q : intervalPoset.{w} X.base} (h : p = q) :
    liHomApp f p = eqToHom (by rw [h]) ≫ liHomApp f q ≫ eqToHom (by rw [h]) := by
  subst h; simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma liHomApp_eqToHom_comp_heq {C : Type u} [Category.{v} C]
    {X Y Z : LabelledInterval.{w} C} (h : X = Y) (f : Y ⟶ Z)
    (p : intervalPoset.{w} X.base) (q : intervalPoset.{w} Y.base) (hpq : HEq p q) :
    liHomApp (eqToHom h ≫ f) p =
      eqToHom (by subst h; have h' := eq_of_heq hpq; subst h'; rfl) ≫ liHomApp f q ≫
        eqToHom (by
          subst h; have h' := eq_of_heq hpq; subst h'
          rw [IndexedBundle.comp_base, IndexedBundle.eqToHom_base,
            CategoryTheory.eqToHom_refl, Category.id_comp]) := by
  subst h; have h' := eq_of_heq hpq; subst h'
  rw [liHomApp_eq (by simp : eqToHom (rfl : X = X) ≫ f = f) p]
  rw [CategoryTheory.eqToHom_refl (X := (liFiberFun X).obj p), Category.id_comp]

private def coneBaseApp {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C]
    {F : J ⥤ LabelledInterval.{w} C} (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) :
    c₀.pt ⟶ (F.obj j).base := c₀.π.app j

private lemma coneBaseApp_w {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C]
    {F : J ⥤ LabelledInterval.{w} C} (c₀ : Cone (F ⋙ shapeForget.{w} C))
    {j j' : J} (h : j ⟶ j') :
    coneBaseApp c₀ j ≫ (F.map h).base = coneBaseApp c₀ j' := c₀.w h

private noncomputable def mapConeBaseLift {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {F : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (F ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀) (s : Cone F) :
    s.pt.base ⟶ c₀.pt := hc₀.lift ((shapeForget.{w} C).mapCone s)

private lemma mapConeBaseLift_fac {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {F : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (F ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀) (s : Cone F) (j : J) :
    mapConeBaseLift hc₀ s ≫ coneBaseApp c₀ j = (s.π.app j).base :=
  hc₀.fac ((shapeForget.{w} C).mapCone s) j

private lemma mapConeBaseLift_uniq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {F : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (F ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀) (s : Cone F)
    (m : s.pt.base ⟶ c₀.pt)
    (hm : ∀ j : J, m ≫ coneBaseApp c₀ j = (s.π.app j).base) :
    m = mapConeBaseLift hc₀ s := hc₀.uniq ((shapeForget.{w} C).mapCone s) m hm

private lemma comp_eqToHom_trans_eq {C : Type u} [Category.{v} C] {a b c d : C}
    (f : a ⟶ b) (h₁ : b = c) (h₂ : c = d) :
    f ≫ eqToHom h₁ ≫ eqToHom h₂ = f ≫ eqToHom (h₁.trans h₂) := by subst h₁ h₂; simp

private lemma eqToHom_cancel_left {C : Type u} [Category.{v} C] {a b c : C}
    (h₁ : a = b) (h₂ : b = a) (f : a ⟶ c) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ f = f := by subst h₁; simp

private lemma diag_eqToHom_simplify {C : Type u} [Category.{v} C] {a b c d e : C}
    (h₁ : a = b) (h₂ : b = a) (f : a ⟶ c) (h₃ : c = d) (h₄ : d = e) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ =
      f ≫ eqToHom (h₃.trans h₄) := by subst h₁ h₃ h₄; simp

private lemma comp_eqToHom_assoc_right {C : Type u} [Category.{v} C] {a b c d : C}
    (k : a ⟶ b) (h₃ : b = c) (h₄ : c = d) :
    (k ≫ eqToHom h₃) ≫ eqToHom h₄ = k ≫ eqToHom (h₃.trans h₄) := by subst h₃ h₄; simp

private lemma comp_comp_eqToHom_assoc_right {C : Type u} [Category.{v} C] {a b c d e : C}
    (f : a ⟶ b) (g : b ⟶ c) (h₁ : c = d) (h₂ : d = e) :
    (f ≫ g ≫ eqToHom h₁) ≫ eqToHom h₂ = f ≫ g ≫ eqToHom (h₁.trans h₂) := by subst h₁ h₂; simp

private lemma eq_cancel_eqToHom_right' {C : Type u} [Category.{v} C] {a b c c' d : C}
    {f : a ⟶ b} {g : b ⟶ c} {k' : a ⟶ c'} {h₁ : c = d} {h₂ : c' = d} (h₃ : c' = c)
    (H : f ≫ g ≫ eqToHom h₁ = k' ≫ eqToHom h₂) : f ≫ g = k' ≫ eqToHom h₃ := by
  subst h₁ h₃; simp only [CategoryTheory.eqToHom_refl, Category.comp_id] at H ⊢; exact H

private lemma preserves_d_nat_helper {C : Type u} [Category.{v} C]
    {D : Type u''} [Category.{v''} D] (F : C ⥤ D) {a b c d : C} {e : D} {f : a ⟶ b} {g : b ⟶ c}
    {h₁ : c = d} {k : a ⟶ d} (hb : F.obj b = F.obj b) (hd₁ : F.obj c = e) (hd₂ : F.obj d = e)
    (H : f ≫ g ≫ eqToHom h₁ = k) :
    F.map k ≫ eqToHom hd₂ = (F.map f ≫ eqToHom hb) ≫ F.map g ≫ eqToHom hd₁ := by
  subst h₁ hd₁
  simp only [CategoryTheory.eqToHom_refl, Category.comp_id] at H ⊢
  rw [← F.map_comp]; exact congrArg F.map H.symm

private lemma eq_wrap_eqToHom {C : Type u} [Category.{v} C] {a b c' d' : C} {g : a ⟶ b}
    {h₁ : a = a} {h₂ : b = c'} {h₃ : c' = d'} {h₄ : d' = b} :
    g = (eqToHom h₁ ≫ (g ≫ eqToHom h₂) ≫ eqToHom h₃) ≫ eqToHom h₄ := by
  subst h₂ h₃; simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eq_wrap_eqToHom_comp {C : Type u} [Category.{v} C] {a b c d₁ : C} {g : a ⟶ b}
    {h₁ : a = a} {h₂ : b = c} {h₃ : b = d₁} {h₄ : d₁ = c} :
    g ≫ eqToHom h₂ = (eqToHom h₁ ≫ g ≫ eqToHom h₃) ≫ eqToHom h₄ := by
  subst h₂ h₃; simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma diag_eqToHom_assoc_refl {C : Type u} [Category.{v} C] {a b c d : C} (f : a ⟶ b)
    (h₁ : b = c) (h₂ : c = d) (h₃ : a = a) (h₄ : b = d) :
    (f ≫ eqToHom h₁) ≫ eqToHom h₂ = eqToHom h₃ ≫ f ≫ eqToHom h₄ := by
  subst h₁ h₂; simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma liHomApp_eqToHom_middle {C : Type u} [Category.{v} C]
    {X Y Z : LabelledInterval.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    {b : X.base ⟶ Y.base} (hb : f.base = b) (p : intervalPoset.{w} X.base) {d : C}
    (hmid : (liFiberFun Y).obj ((intervalMapFunctor f.base).obj p) =
      (liFiberFun Y).obj ((intervalMapFunctor b).obj p))
    (h₂ : (liFiberFun Z).obj
      ((intervalMapFunctor g.base).obj ((intervalMapFunctor b).obj p)) = d) :
    (liHomApp f p ≫ eqToHom hmid) ≫ liHomApp g ((intervalMapFunctor b).obj p) ≫ eqToHom h₂ =
      liHomApp f p ≫ liHomApp g ((intervalMapFunctor f.base).obj p) ≫
        eqToHom ((congrArg (fun k ↦ (liFiberFun Z).obj
          ((intervalMapFunctor g.base).obj ((intervalMapFunctor k).obj p))) hb).trans h₂) := by
  subst hb h₂; simp only [CategoryTheory.eqToHom_refl, Category.comp_id]

private lemma limitBaseDiagram_map_app_clean {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) {j j' : J} (h : j ⟶ j')
    (p : intervalPoset.{w} c₀.pt)
    (heq : intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base) ⋙
        ((labelledIntervalBun.{w} C).map (F.map h).base.op).toFunctor.obj (F.obj j').fiber =
      intervalMapFunctor (c₀.π.app j' : c₀.pt ⟶ (F.obj j').base) ⋙ (F.obj j').fiber) :
    (CategoryTheory.Functor.whiskerLeft
          (intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base))
          (F.map h).fiber).app p ≫
        (eqToHom heq).app p =
      liHomApp (F.map h) ((intervalMapFunctor (coneBaseApp c₀ j)).obj p) ≫
        eqToHom (by
          rw [intervalMapFunctor_comp_obj, coneBaseApp_w] :
          (liFiberFun (F.obj j')).obj
              ((intervalMapFunctor (F.map h).base).obj
                ((intervalMapFunctor (coneBaseApp c₀ j)).obj p)) =
            (liFiberFun (F.obj j')).obj ((intervalMapFunctor (coneBaseApp c₀ j')).obj p)) := by
  erw [CategoryTheory.Functor.whiskerLeft_app, eqToHom_functor_app]
  rfl

/-- The reindexed fiber diagram `G : J ⥤ ([c₀.pt] ⥤ C)` in Construction `constr:limit` induced
by a cone `c₀` over `F ⋙ shapeForget.{w} C`. -/
@[expose] noncomputable def limitBaseDiagram {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) :
    J ⥤ ((intervalPoset.{w} c₀.pt : Type w) ⥤ C) where
  obj j := intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base) ⋙ (F.obj j).fiber
  map {j j'} h :=
    CategoryTheory.Functor.whiskerLeft
        (intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base)) (F.map h).fiber ≫
      eqToHom (by
        have hw : (c₀.π.app j : c₀.pt ⟶ (F.obj j).base) ≫ (F.map h).base = c₀.π.app j' :=
          c₀.w h
        calc
          intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base) ⋙
              ((labelledIntervalBun.{w} C).map (F.map h).base.op).toFunctor.obj (F.obj j').fiber
            = (intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base) ⋙
                intervalMapFunctor (F.map h).base) ⋙ (F.obj j').fiber := by
              erw [labelledIntervalBun_map_obj]
              exact (CategoryTheory.Functor.assoc _ _ _).symm
          _ = intervalMapFunctor ((c₀.π.app j : c₀.pt ⟶ (F.obj j).base) ≫ (F.map h).base) ⋙
                (F.obj j').fiber := by
              erw [← intervalMapFunctor_comp]
          _ = intervalMapFunctor (c₀.π.app j' : c₀.pt ⟶ (F.obj j').base) ⋙
                (F.obj j').fiber := by
              rw [hw]; rfl)
  map_id j := by
    apply CategoryTheory.NatTrans.ext
    funext p
    rw [functor_comp_app]
    erw [limitBaseDiagram_map_app_clean]
    change _ = 𝟙 ((liFiberFun (F.obj j)).obj ((intervalMapFunctor (coneBaseApp c₀ j)).obj p))
    rw [liHomApp_eq (F.map_id j) _, liHomApp_id, Category.assoc, comp_eqToHom_trans_eq]
    rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl]
  map_comp {j₁ j₂ j₃} h₁ h₂ := by
    apply CategoryTheory.NatTrans.ext
    funext p
    have hfcomp :
        liHomApp (F.map (h₁ ≫ h₂)) ((intervalMapFunctor (coneBaseApp c₀ j₁)).obj p) =
          liHomApp (F.map h₁ ≫ F.map h₂)
              ((intervalMapFunctor (coneBaseApp c₀ j₁)).obj p) ≫
            eqToHom (by rw [F.map_comp]) :=
      liHomApp_eq (F.map_comp h₁ h₂) _
    have hp : (intervalMapFunctor (F.map h₁).base).obj
          ((intervalMapFunctor (coneBaseApp c₀ j₁)).obj p) =
        (intervalMapFunctor (coneBaseApp c₀ j₂)).obj p := by
      rw [intervalMapFunctor_comp_obj, coneBaseApp_w]
    simp only [functor_comp_app]
    erw [limitBaseDiagram_map_app_clean, limitBaseDiagram_map_app_clean,
      limitBaseDiagram_map_app_clean]
    rw [hfcomp, liHomApp_comp, liHomApp_congr (F.map h₂) hp]
    simp only [Category.assoc, comp_eqToHom_trans_eq]
    erw [Category.assoc]
    rfl

private lemma limitBaseDiagram_obj_def {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) :
    (limitBaseDiagram F c₀).obj j =
      intervalMapFunctor (coneBaseApp c₀ j) ⋙ liFiberFun (F.obj j) := rfl

private lemma limitBaseDiagram_obj_obj' {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) (p : intervalPoset.{w} c₀.pt) :
    ((limitBaseDiagram F c₀).obj j).obj p =
      (liFiberFun (F.obj j)).obj ((intervalMapFunctor (coneBaseApp c₀ j)).obj p) := rfl

private lemma limitBaseDiagram_map_app' {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) {j j' : J} (h : j ⟶ j')
    (p : intervalPoset.{w} c₀.pt) :
    ((limitBaseDiagram F c₀).map h).app p =
      liHomApp (F.map h) ((intervalMapFunctor (coneBaseApp c₀ j)).obj p) ≫
        eqToHom (by
          rw [limitBaseDiagram_obj_obj', intervalMapFunctor_comp_obj, coneBaseApp_w]) := by
  erw [functor_comp_app, CategoryTheory.Functor.whiskerLeft_app, eqToHom_functor_app]; rfl

@[simp] lemma limitBaseDiagram_obj_obj {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) (p : intervalPoset.{w} c₀.pt) :
    ((limitBaseDiagram F c₀).obj j).obj p =
      (F.obj j).fiber.obj ((intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base)).obj p) :=
  rfl

@[simp] lemma limitBaseDiagram_map_app {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) {j j' : J} (h : j ⟶ j')
    (p : intervalPoset.{w} c₀.pt) :
    ((limitBaseDiagram F c₀).map h).app p =
      (F.map h).fiber.app
          ((intervalMapFunctor (c₀.π.app j : c₀.pt ⟶ (F.obj j).base)).obj p) ≫
        eqToHom (by
          have hw : (c₀.π.app j : c₀.pt ⟶ (F.obj j).base) ≫ (F.map h).base = c₀.π.app j' :=
            c₀.w h
          dsimp only [limitBaseDiagram_obj_obj]
          erw [labelledIntervalBun_map_obj]
          exact congrArg (F.obj j').fiber.obj
            ((CategoryTheory.Functor.congr_obj
                (intervalMapFunctor_comp (c₀.π.app j : c₀.pt ⟶ (F.obj j).base)
                  (F.map h).base) p).symm.trans
              (congrArg (fun k ↦ (intervalMapFunctor k).obj p) hw))) := by
  erw [functor_comp_app, CategoryTheory.Functor.whiskerLeft_app, eqToHom_functor_app]; rfl

/-- The cartesian relabelling component `ε_j : ⟨c₀.pt, G j⟩ ⟶ F j` in Construction
`constr:limit`. -/
@[expose] noncomputable def limitBaseRelabel {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) :
    (⟨c₀.pt, (limitBaseDiagram F c₀).obj j⟩ : LabelledInterval.{w} C) ⟶ F.obj j :=
  IndexedBundle.cartesianLift (c₀.π.app j : c₀.pt ⟶ (F.obj j).base) (F.obj j).fiber

@[simp] lemma limitBaseRelabel_base {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) :
    (limitBaseRelabel F c₀ j).base = c₀.π.app j := rfl

@[simp] lemma limitBaseRelabel_fiber {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) :
    (limitBaseRelabel F c₀ j).fiber = 𝟙 ((limitBaseDiagram F c₀).obj j) := rfl

private lemma limitBaseRelabel_base' {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) :
    (limitBaseRelabel F c₀ j).base = coneBaseApp c₀ j := rfl

private lemma limitBaseRelabel_homApp {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (j : J) (p : intervalPoset.{w} c₀.pt) :
    liHomApp (limitBaseRelabel F c₀ j) p =
      𝟙 (((limitBaseDiagram F c₀).obj j).obj p) := rfl

private lemma verticalHom_base' {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {A A' : (intervalPoset.{w} P : Type w) ⥤ C} (u : A ⟶ A') :
    (IndexedBundle.verticalHom (Bun := labelledIntervalBun.{w} C) u).base = 𝟙 P := rfl

private lemma verticalHom_homApp {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {A A' : (intervalPoset.{w} P : Type w) ⥤ C} (u : A ⟶ A') (p : intervalPoset.{w} P) :
    liHomApp (IndexedBundle.verticalHom (Bun := labelledIntervalBun.{w} C) u) p =
      u.app p ≫
        eqToHom (by erw [IndexedBundle.verticalHom_base, intervalMapFunctor_id]; rfl) := by
  change (IndexedBundle.verticalHom (Bun := labelledIntervalBun.{w} C) u).fiber.app p = _
  erw [IndexedBundle.verticalHom_fiber, bun_comp_app, eqToHom_bun_app]; rfl

/-- Naturality of the cartesian relabelling `ε` in Construction `constr:limit`. -/
theorem limitBaseRelabel_naturality {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) {j j' : J} (h : j ⟶ j') :
    limitBaseRelabel F c₀ j ≫ F.map h =
      IndexedBundle.verticalHom ((limitBaseDiagram F c₀).map h) ≫ limitBaseRelabel F c₀ j' := by
  have hb : (limitBaseRelabel F c₀ j ≫ F.map h).base =
      (IndexedBundle.verticalHom ((limitBaseDiagram F c₀).map h) ≫
        limitBaseRelabel F c₀ j').base := by
    rw [IndexedBundle.comp_base, IndexedBundle.comp_base, limitBaseRelabel_base',
      verticalHom_base', Category.id_comp, limitBaseRelabel_base']
    exact coneBaseApp_w c₀ h
  refine liHom_ext hb fun p ↦ ?_
  let p' : intervalPoset.{w} c₀.pt := p
  change liHomApp (limitBaseRelabel F c₀ j ≫ F.map h) p' =
    liHomApp (IndexedBundle.verticalHom ((limitBaseDiagram F c₀).map h) ≫
      limitBaseRelabel F c₀ j') p' ≫ eqToHom _
  rw [liHomApp_comp, liHomApp_comp, limitBaseRelabel_homApp, verticalHom_homApp]
  erw [Category.id_comp]; rw [limitBaseDiagram_map_app']
  have h₂ : (intervalMapFunctor
        (IndexedBundle.verticalHom (Bun := labelledIntervalBun.{w} C)
          ((limitBaseDiagram F c₀).map h)).base).obj p' = p' := by
    rw [verticalHom_base', intervalMapFunctor_id]; rfl
  rw [liHomApp_congr (limitBaseRelabel F c₀ j') h₂, limitBaseRelabel_homApp]
  erw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, comp_eqToHom_trans_eq, comp_eqToHom_trans_eq, comp_eqToHom_trans_eq,
    comp_eqToHom_trans_eq]
  rfl

/-- Choice of pointwise limit cones for `ev_p ∘ limitBaseDiagram F c₀` at every interval `p`
in `[c₀.pt]`. -/
structure FiberLimitData {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) where
  /-- Pointwise limit cone over `ev_p ∘ G` for each interval `p` in `c₀.pt`. -/
  pointwiseCone :
    ∀ p : intervalPoset.{w} c₀.pt,
      LimitCone (limitBaseDiagram F c₀ ⋙ (evaluation _ C).obj p)

/-- The assembled limit cone `(L, η)` in `[c₀.pt] ⥤ C` constructed from pointwise fiber limit
data in Steps (7)–(9) of Construction `constr:limit`. -/
@[expose] noncomputable def limitFiberCone {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (fld : FiberLimitData F c₀) :
    Cone (limitBaseDiagram F c₀) :=
  let trans {p q : intervalPoset.{w} c₀.pt} (u : p ⟶ q) :
      Cone (limitBaseDiagram F c₀ ⋙ (evaluation _ C).obj q) :=
    { pt := (fld.pointwiseCone p).cone.pt
      π :=
        { app := fun j ↦
            (fld.pointwiseCone p).cone.π.app j ≫ ((limitBaseDiagram F c₀).obj j).map u
          naturality := fun {j j'} h ↦ by
            dsimp only [CategoryTheory.Functor.const_obj_obj, CategoryTheory.Functor.comp_obj,
              evaluation_obj_obj, CategoryTheory.Functor.const_obj_map,
              CategoryTheory.Functor.comp_map, evaluation_obj_map]
            rw [Category.id_comp, Category.assoc, ((limitBaseDiagram F c₀).map h).naturality u]
            have hw := (fld.pointwiseCone p).cone.w h
            dsimp only [CategoryTheory.Functor.comp_obj, evaluation_obj_obj,
              CategoryTheory.Functor.comp_map, evaluation_obj_map] at hw
            rw [← Category.assoc, hw] } }
  { pt :=
      { obj := fun p ↦ (fld.pointwiseCone p).cone.pt
        map := fun {p q} u ↦ (fld.pointwiseCone q).isLimit.lift (trans u)
        map_id := fun p ↦ (fld.pointwiseCone p).isLimit.hom_ext fun j ↦ by
          rw [(fld.pointwiseCone p).isLimit.fac _ j]; dsimp only [trans]
          rw [CategoryTheory.Functor.map_id]; erw [Category.comp_id, Category.id_comp]
        map_comp := fun {p q r} u v ↦ (fld.pointwiseCone r).isLimit.hom_ext fun j ↦ by
          rw [(fld.pointwiseCone r).isLimit.fac _ j, Category.assoc,
            (fld.pointwiseCone r).isLimit.fac _ j]
          dsimp only [trans]
          simp only [CategoryTheory.Functor.map_comp, ← Category.assoc]
          rw [(fld.pointwiseCone q).isLimit.fac _ j] }
    π :=
      { app := fun j ↦
          { app := fun p ↦ (fld.pointwiseCone p).cone.π.app j
            naturality := fun {p q} u ↦ (fld.pointwiseCone q).isLimit.fac (trans u) j }
        naturality := fun {j j'} h ↦ by
          apply CategoryTheory.NatTrans.ext; funext p
          dsimp only [CategoryTheory.Functor.const_obj_obj, CategoryTheory.Functor.const_obj_map]
          rw [Category.id_comp, functor_comp_app]
          have hw := (fld.pointwiseCone p).cone.w h
          dsimp only [CategoryTheory.Functor.const_obj_obj, CategoryTheory.Functor.const_obj_map,
            CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
            evaluation_obj_obj, evaluation_obj_map] at hw
          exact hw.symm } }

@[simp] lemma limitFiberCone_pt_obj {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (fld : FiberLimitData F c₀)
    (p : intervalPoset.{w} c₀.pt) :
    (limitFiberCone F c₀ fld).pt.obj p = (fld.pointwiseCone p).cone.pt := rfl

@[simp] lemma limitFiberCone_π_app_app {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (fld : FiberLimitData F c₀)
    (j : J) (p : intervalPoset.{w} c₀.pt) :
    ((limitFiberCone F c₀ fld).π.app j).app p = (fld.pointwiseCone p).cone.π.app j := rfl

/-- The assembled cone `limitFiberCone F c₀ fld` is a pointwise limit cone. -/
theorem isPointwiseLimit_limitFiberCone {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (fld : FiberLimitData F c₀) :
    IsPointwiseLimit (limitFiberCone F c₀ fld) := by
  intro p
  refine ⟨IsLimit.ofIsoLimit (fld.pointwiseCone p).isLimit ?_⟩
  exact Cone.ext (Iso.refl _) fun j ↦ by simp only [Iso.refl_hom]; erw [Category.id_comp]; rfl

/-- The assembled cone `limitFiberCone F c₀ fld` is a limit cone in `[c₀.pt] ⥤ C`. -/
noncomputable def isLimit_limitFiberCone {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (fld : FiberLimitData F c₀) :
    IsLimit (limitFiberCone F c₀ fld) := (isPointwiseLimit_limitFiberCone F c₀ fld).isLimit

/-- Assemble a cone over `F : J ⥤ LabelledInterval.{w} C` from a base cone `c₀` and any fiber
cone `d : Cone (limitBaseDiagram F c₀)` via Step (10) of Construction `constr:limit`. -/
@[expose] noncomputable def limitProcedureConeFrom {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (d : Cone (limitBaseDiagram F c₀)) : Cone F where
  pt := ⟨c₀.pt, d.pt⟩
  π :=
    { app := fun j ↦ IndexedBundle.verticalHom (d.π.app j) ≫ limitBaseRelabel F c₀ j
      naturality := fun {j j'} h ↦ by
        have hw := d.w h
        erw [Category.id_comp, Category.assoc, limitBaseRelabel_naturality, ← Category.assoc,
          ← IndexedBundle.verticalHom_comp, hw] }

lemma limitProcedureConeFrom_pt {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (d : Cone (limitBaseDiagram F c₀)) :
    (limitProcedureConeFrom F c₀ d).pt = ⟨c₀.pt, d.pt⟩ := rfl

lemma limitProcedureConeFrom_π_app_eq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (d : Cone (limitBaseDiagram F c₀)) (j : J) :
    (limitProcedureConeFrom F c₀ d).π.app j =
      ({ base := (c₀.π.app j : c₀.pt ⟶ (F.obj j).base), fiber := d.π.app j } :
        (⟨c₀.pt, d.pt⟩ : LabelledInterval.{w} C) ⟶ F.obj j) :=
  (IndexedBundle.factorize_vertical_cartesian
    ({ base := (c₀.π.app j : c₀.pt ⟶ (F.obj j).base), fiber := d.π.app j } :
      (⟨c₀.pt, d.pt⟩ : LabelledInterval.{w} C) ⟶ F.obj j)).symm

lemma limitProcedureConeFrom_π_app_base {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (d : Cone (limitBaseDiagram F c₀)) (j : J) :
    ((limitProcedureConeFrom F c₀ d).π.app j).base = c₀.π.app j :=
  congrArg IndexedBundle.Hom.base (limitProcedureConeFrom_π_app_eq F c₀ d j)

private lemma limitProcedureConeFrom_π_app_base' {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (d : Cone (limitBaseDiagram F c₀)) (j : J) :
    ((limitProcedureConeFrom F c₀ d).π.app j).base = coneBaseApp c₀ j :=
  limitProcedureConeFrom_π_app_base F c₀ d j

private lemma limitProcedureConeFrom_π_app_homApp {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (d : Cone (limitBaseDiagram F c₀)) (j : J)
    (p : intervalPoset.{w} c₀.pt) :
    liHomApp ((limitProcedureConeFrom F c₀ d).π.app j) p = (d.π.app j).app p := by
  let p' : intervalPoset.{w} (limitProcedureConeFrom F c₀ d).pt.base := p
  have h := liHomApp_eq (limitProcedureConeFrom_π_app_eq F c₀ d j) p'
  erw [CategoryTheory.eqToHom_refl, Category.comp_id] at h; exact h

/-- The cone over `F` produced by Construction `constr:limit` from a base cone `c₀` and
pointwise fiber limit data `fld`. -/
@[expose] noncomputable def limitProcedureCone {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) (fld : FiberLimitData F c₀) : Cone F :=
  limitProcedureConeFrom F c₀ (limitFiberCone F c₀ fld)

/-- Canonical limit cone of `F ⋙ shapeForget.{w} C` in `FinPartOrd.{w}` when `J` is finite. -/
noncomputable def baseLimitCone {J : Type u'} [SmallCategory J] [FinCategory J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C) :
    LimitCone (F ⋙ shapeForget.{w} C) :=
  have : HasLimitsOfShape J FinPartOrd.{w} := Order.hasLimitsOfShape_finPartOrd.{w} J
  getLimitCone (F ⋙ shapeForget.{w} C)

/-- Canonical pointwise fiber limit data when every evaluation `ev_p ∘ G` admits a limit. -/
noncomputable def defaultFiberLimitData {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C))
    [∀ p : intervalPoset.{w} c₀.pt,
      HasLimit (limitBaseDiagram F c₀ ⋙ (evaluation _ C).obj p)] :
    FiberLimitData F c₀ where
  pointwiseCone p := getLimitCone (limitBaseDiagram F c₀ ⋙ (evaluation _ C).obj p)

/-- Well-definedness of Construction `constr:limit` (`lemma:contractwelldefn`): for every finite
diagram `F`, `F ⋙ shapeForget C` admits a limit in `FinPartOrd`, the relabelling `ε` is natural,
and any pointwise fiber limit data assembles into a pointwise limit cone over `limitBaseDiagram`
and a cone over `F`. -/
theorem limitProcedure_isWellDefined {J : Type u'} [SmallCategory J] [FinCategory J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C) :
    HasLimit (F ⋙ shapeForget.{w} C) ∧
      ∀ (c₀ : Cone (F ⋙ shapeForget.{w} C)),
        (∀ {j j' : J} (h : j ⟶ j'),
          limitBaseRelabel F c₀ j ≫ F.map h =
            IndexedBundle.verticalHom ((limitBaseDiagram F c₀).map h) ≫
              limitBaseRelabel F c₀ j') ∧
        (∀ fld : FiberLimitData F c₀,
          IsPointwiseLimit (limitFiberCone F c₀ fld) ∧
            (limitProcedureCone F c₀ fld).pt = ⟨c₀.pt, (limitFiberCone F c₀ fld).pt⟩) := by
  have : HasLimitsOfShape J FinPartOrd.{w} := Order.hasLimitsOfShape_finPartOrd.{w} J
  refine ⟨inferInstance, fun c₀ ↦ ⟨fun h ↦ limitBaseRelabel_naturality F c₀ h, fun fld ↦
    ⟨isPointwiseLimit_limitFiberCone F c₀ fld, rfl⟩⟩⟩

end LimitProcedureConstruction

section BaseChange

/-- Precomposition `(- ∘ K) : (B ⥤ C) ⥤ (A ⥤ C)` preserves all pointwise limits
(`prop:basechangecont`). -/
theorem whiskeringLeft_preservesPointwiseLimits {J : Type*} [Category J]
    {A : Type*} [Category A] {B : Type*} [Category B] {C : Type*} [Category C]
    (K : A ⥤ B) {G : J ⥤ (B ⥤ C)} {c : Cone G} (hc : IsPointwiseLimit c) :
    IsPointwiseLimit (((CategoryTheory.Functor.whiskeringLeft A B C).obj K).mapCone c) := by
  intro a
  refine ⟨IsLimit.ofIsoLimit (hc (K.obj a)).some ?_⟩
  exact Cone.ext (Iso.refl _) fun j ↦ by simp

/-- Precomposition `(- ∘ [f]) : ([Q] ⥤ C) ⥤ ([P] ⥤ C)` along a monotone map `f : P ⟶ Q` in
`FinPartOrd` preserves all pointwise limits (`prop:basechangecont`). -/
theorem whiskeringLeft_intervalMap_preservesPointwiseLimits {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {P Q : FinPartOrd.{w}} (f : P ⟶ Q)
    {G : J ⥤ ((intervalPoset.{w} Q : Type w) ⥤ C)} {c : Cone G} (hc : IsPointwiseLimit c) :
    IsPointwiseLimit
      (((CategoryTheory.Functor.whiskeringLeft _ _ C).obj (intervalMapFunctor f)).mapCone c) :=
  whiskeringLeft_preservesPointwiseLimits (intervalMapFunctor f) hc

/-- The limit-cone witness obtained from `whiskeringLeft_intervalMap_preservesPointwiseLimits`. -/
noncomputable def isLimit_whiskeringLeft_intervalMap {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {P Q : FinPartOrd.{w}} (f : P ⟶ Q)
    {G : J ⥤ ((intervalPoset.{w} Q : Type w) ⥤ C)} {c : Cone G} (hc : IsPointwiseLimit c) :
    IsLimit
      (((CategoryTheory.Functor.whiskeringLeft _ _ C).obj (intervalMapFunctor f)).mapCone c) :=
  (whiskeringLeft_intervalMap_preservesPointwiseLimits f hc).isLimit

end BaseChange

section SoundnessAndCompleteness

private lemma coneBaseLiftFiberCone_app_eq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {F : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (F ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀) (s : Cone F) (j : J) :
    intervalMapFunctor (s.π.app j).base ⋙ liFiberFun (F.obj j) =
      (limitBaseDiagram F c₀ ⋙
        (CategoryTheory.Functor.whiskeringLeft _ _ C).obj
          (intervalMapFunctor (mapConeBaseLift hc₀ s))).obj j := by
  dsimp only [CategoryTheory.Functor.comp_obj,
    CategoryTheory.Functor.whiskeringLeft_obj_obj]
  rw [limitBaseDiagram_obj_def, ← CategoryTheory.Functor.assoc,
    ← intervalMapFunctor_comp, mapConeBaseLift_fac]

private lemma limitBaseDiagram_map_app_li {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (F ⋙ shapeForget.{w} C)) {j j' : J} (h : j ⟶ j')
    (p : intervalPoset.{w} c₀.pt) :
    ((limitBaseDiagram F c₀).map h).app p =
      liHomApp (F.map h) ((intervalMapFunctor (coneBaseApp c₀ j)).obj p) ≫
        eqToHom (by
          rw [intervalMapFunctor_comp_obj, coneBaseApp_w] :
          (liFiberFun (F.obj j')).obj
              ((intervalMapFunctor (F.map h).base).obj
                ((intervalMapFunctor (coneBaseApp c₀ j)).obj p)) =
            (liFiberFun (F.obj j')).obj ((intervalMapFunctor (coneBaseApp c₀ j')).obj p)) := by
  rw [limitBaseDiagram_map_app']; rfl

private lemma coneBaseLiftFiberCone_eqToHom {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {F : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (F ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀) (s : Cone F)
    (j : J) (p : intervalPoset.{w} s.pt.base) :
    (eqToHom (coneBaseLiftFiberCone_app_eq hc₀ s j) :
        intervalMapFunctor (s.π.app j).base ⋙ liFiberFun (F.obj j) ⟶
          (limitBaseDiagram F c₀ ⋙
            (CategoryTheory.Functor.whiskeringLeft _ _ C).obj
              (intervalMapFunctor (mapConeBaseLift hc₀ s))).obj j).app p =
      eqToHom (by
        rw [intervalMapFunctor_comp_obj, mapConeBaseLift_fac] :
        (liFiberFun (F.obj j)).obj ((intervalMapFunctor (s.π.app j).base).obj p) =
          (liFiberFun (F.obj j)).obj
            ((intervalMapFunctor (coneBaseApp c₀ j)).obj
              ((intervalMapFunctor (mapConeBaseLift hc₀ s)).obj p))) := by
  rw [eqToHom_functor_app]; rfl

private noncomputable def coneBaseLiftFiberCone {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {F : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (F ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀) (s : Cone F) :
    Cone (limitBaseDiagram F c₀ ⋙
      (CategoryTheory.Functor.whiskeringLeft _ _ C).obj
        (intervalMapFunctor (mapConeBaseLift hc₀ s))) where
  pt := liFiberFun s.pt
  π :=
    { app := fun j ↦
        liHomTrans (s.π.app j) ≫ eqToHom (coneBaseLiftFiberCone_app_eq hc₀ s j)
      naturality := fun {j j'} h ↦ by
        apply CategoryTheory.NatTrans.ext; funext p
        have hsw : liHomApp (s.π.app j ≫ F.map h) p =
            liHomApp (s.π.app j') p ≫ eqToHom (by rw [s.w h]) :=
          liHomApp_eq (s.w h) p
        have hp : (intervalMapFunctor (coneBaseApp c₀ j)).obj
              ((intervalMapFunctor (mapConeBaseLift hc₀ s)).obj p) =
            (intervalMapFunctor (s.π.app j).base).obj p := by
          rw [intervalMapFunctor_comp_obj, mapConeBaseLift_fac]
        erw [functor_comp_app, functor_comp_app, functor_comp_app, functor_comp_app,
          CategoryTheory.Functor.const_obj_map, CategoryTheory.NatTrans.id_app, Category.id_comp,
          CategoryTheory.Functor.whiskeringLeft_obj_map,
          CategoryTheory.Functor.whiskerLeft_app]
        rw [limitBaseDiagram_map_app_li, liHomTrans_app, liHomTrans_app,
          coneBaseLiftFiberCone_eqToHom, coneBaseLiftFiberCone_eqToHom]
        rw [liHomApp_congr (F.map h) hp]
        rw [liHomApp_comp] at hsw
        have hsw' := congrArg (· ≫ eqToHom (show
            (liFiberFun (F.obj j')).obj
                ((intervalMapFunctor (s.π.app j ≫ F.map h).base).obj p) =
              (liFiberFun (F.obj j')).obj ((intervalMapFunctor (coneBaseApp c₀ j')).obj
                ((intervalMapFunctor (mapConeBaseLift hc₀ s)).obj p)) from by
            rw [s.w h, intervalMapFunctor_comp_obj, mapConeBaseLift_fac])) hsw.symm
        erw [Category.assoc, Category.assoc, comp_eqToHom_trans_eq, Category.assoc,
          comp_eqToHom_trans_eq] at hsw'
        erw [Category.assoc, Category.assoc, eqToHom_cancel_left, Category.assoc,
          comp_eqToHom_trans_eq]
        exact hsw' }

/-- Soundness of Construction `constr:limit` (`thm:contractsound`): for any limit cone `c₀` of
`F ⋙ shapeForget C` and any pointwise limit cone `d` of `limitBaseDiagram F c₀`, the assembled
cone `limitProcedureConeFrom F c₀ d` is a limit cone for `F`. -/
noncomputable def isLimit_limitProcedureCone {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {F : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (F ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀)
    {d : Cone (limitBaseDiagram F c₀)} (hd : IsPointwiseLimit d) :
    IsLimit (limitProcedureConeFrom F c₀ d) where
  lift s :=
    let k := mapConeBaseLift hc₀ s
    let hd' := isLimit_whiskeringLeft_intervalMap k hd
    { base := k
      fiber := hd'.lift (coneBaseLiftFiberCone hc₀ s) }
  fac s j := by
    let k := mapConeBaseLift hc₀ s
    let hd' := isLimit_whiskeringLeft_intervalMap k hd
    refine liHom_ext ?_ fun p ↦ ?_
    · rw [IndexedBundle.comp_base, limitProcedureConeFrom_π_app_base']
      exact mapConeBaseLift_fac hc₀ s j
    · dsimp only
      erw [liHomApp_comp, liHomApp_mk, limitProcedureConeFrom_π_app_homApp]
      have hfacp :=
        CategoryTheory.NatTrans.congr_app (hd'.fac (coneBaseLiftFiberCone hc₀ s) j) p
      rw [functor_comp_app] at hfacp
      dsimp only [CategoryTheory.Functor.mapCone_π_app,
        CategoryTheory.Functor.whiskeringLeft_obj_map,
        CategoryTheory.Functor.whiskerLeft_app, coneBaseLiftFiberCone] at hfacp
      rw [functor_comp_app, liHomTrans_app, eqToHom_functor_app] at hfacp
      have hfacp' := congrArg (· ≫ eqToHom (show
          ((limitBaseDiagram F c₀ ⋙ (CategoryTheory.Functor.whiskeringLeft _ _ C).obj
              (intervalMapFunctor k)).obj j).obj p =
            (liFiberFun (F.obj j)).obj ((intervalMapFunctor
              (({ base := k, fiber := hd'.lift (coneBaseLiftFiberCone hc₀ s) } :
                  s.pt ⟶ (limitProcedureConeFrom F c₀ d).pt) ≫
                (limitProcedureConeFrom F c₀ d).π.app j).base).obj p) from by
          rw [IndexedBundle.comp_base, limitProcedureConeFrom_π_app_base']
          dsimp only [CategoryTheory.Functor.comp_obj,
            CategoryTheory.Functor.whiskeringLeft_obj_obj, k]
          rw [limitBaseDiagram_obj_obj', intervalMapFunctor_comp_obj]
          erw [mapConeBaseLift_fac])) hfacp
      rw [Category.assoc, Category.assoc, comp_eqToHom_trans_eq] at hfacp'
      exact hfacp'
  uniq s m hm := by
    have hmb : m.base = mapConeBaseLift hc₀ s := by
      refine mapConeBaseLift_uniq hc₀ s m.base fun j ↦ ?_
      have hmj := congrArg IndexedBundle.Hom.base (hm j)
      rw [IndexedBundle.comp_base, limitProcedureConeFrom_π_app_base'] at hmj
      exact hmj
    rcases m with ⟨mb, mf⟩
    dsimp only at hmb
    subst hmb
    refine IndexedBundle.hom_ext rfl ?_
    erw [CategoryTheory.eqToHom_refl, Category.comp_id]
    let k := mapConeBaseLift hc₀ s
    let hd' := isLimit_whiskeringLeft_intervalMap k hd
    refine hd'.uniq (coneBaseLiftFiberCone hc₀ s) mf fun j ↦ ?_
    apply CategoryTheory.NatTrans.ext; funext p
    have hm' := hm j
    erw [limitProcedureConeFrom_π_app_eq] at hm'
    have hmj := liHomApp_eq hm' p
    erw [liHomApp_comp, liHomApp_mk, liHomApp_mk] at hmj
    dsimp only at hmj
    erw [functor_comp_app]
    dsimp only [CategoryTheory.Functor.mapCone_π_app,
      CategoryTheory.Functor.whiskeringLeft_obj_map, CategoryTheory.Functor.whiskerLeft_app,
      coneBaseLiftFiberCone]
    rw [functor_comp_app, liHomTrans_app, eqToHom_functor_app]
    exact eq_cancel_eqToHom_right' _ hmj

/-- Soundness of Construction `constr:limit` (`thm:contractsound`) for finite diagrams using the
canonical limit cone `baseLimitCone F`. -/
noncomputable def limitProcedure_sound {J : Type u'} [SmallCategory J] [FinCategory J]
    {C : Type u} [Category.{v} C] (F : J ⥤ LabelledInterval.{w} C)
    (fld : FiberLimitData F (baseLimitCone F).cone) :
    IsLimit (limitProcedureCone F (baseLimitCone F).cone fld) :=
  isLimit_limitProcedureCone (baseLimitCone F).isLimit (isPointwiseLimit_limitFiberCone F _ fld)

/-- If `C` has `J`-limits for a finite small category `J`, then so does `LabelledInterval.{w} C`
(`cor:jcompletelabelint`). -/
instance hasLimitsOfShape_labelledInterval (J : Type u') [SmallCategory J] [FinCategory J]
    (C : Type u) [Category.{v} C] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (LabelledInterval.{w} C) where
  has_limit F :=
    HasLimit.mk
      { cone := limitProcedureCone F (baseLimitCone F).cone
          (defaultFiberLimitData F (baseLimitCone F).cone)
        isLimit := limitProcedure_sound F (defaultFiberLimitData F (baseLimitCone F).cone) }

/-- If `C` has finite limits, then so does `LabelledInterval.{w} C` (`cor:jcompletelabelint`). -/
instance hasFiniteLimits_labelledInterval (C : Type u) [Category.{v} C] [HasFiniteLimits C] :
    HasFiniteLimits (LabelledInterval.{w} C) where
  out _ _ _ := inferInstance

end SoundnessAndCompleteness

section InitialObjectPreservation

/-- Left adjoint `FinPartOrd.{w} ⥤ LabelledInterval.{w} C` to `shapeForget.{w} C` when `C` has an
initial object, sending `P` to `(P, Δ_⊥)`. -/
noncomputable def shapeLeftAdjoint (C : Type u) [Category.{v} C] [HasInitial C] :
    FinPartOrd.{w} ⥤ LabelledInterval.{w} C where
  obj P := ⟨P, (CategoryTheory.Functor.const (intervalPoset.{w} P : Type w)).obj (⊥_ C)⟩
  map {_ _} f :=
    { base := f
      fiber :=
        { app := fun _ ↦ initial.to _
          naturality := fun {_ _} _ ↦ by apply initial.hom_ext } }
  map_id _ := IndexedBundle.hom_ext (by simp) (by
    apply CategoryTheory.NatTrans.ext; funext _; apply initial.hom_ext)
  map_comp _ _ := IndexedBundle.hom_ext (by simp) (by
    apply CategoryTheory.NatTrans.ext; funext _; apply initial.hom_ext)

/-- Adjunction `shapeLeftAdjoint.{w} C ⊣ shapeForget.{w} C` (`prop:fibpresliminit`). -/
noncomputable def shapeLeftAdjoint_adjunction (C : Type u) [Category.{v} C] [HasInitial C] :
    shapeLeftAdjoint.{w} C ⊣ shapeForget.{w} C :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun P ↦ 𝟙 P
          naturality := fun _ _ f ↦ by erw [shapeForget_map]; change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp }
      counit :=
        { app := fun X ↦
            { base := 𝟙 X.base
              fiber :=
                { app := fun _ ↦ initial.to _
                  naturality := fun {_ _} _ ↦ by apply initial.hom_ext } }
          naturality := fun {_ _} f ↦ IndexedBundle.hom_ext
            (by change f.base ≫ 𝟙 _ = 𝟙 _ ≫ f.base; simp)
            (by apply CategoryTheory.NatTrans.ext; funext _; apply initial.hom_ext) }
      left_triangle := by
        apply CategoryTheory.NatTrans.ext; funext P; refine IndexedBundle.hom_ext ?_ ?_
        · change 𝟙 P ≫ 𝟙 P ≫ 𝟙 P = 𝟙 P; simp
        · apply CategoryTheory.NatTrans.ext; funext _; apply initial.hom_ext
      right_triangle := by apply CategoryTheory.NatTrans.ext; funext X; rfl }

/-- If `C` has an initial object, `shapeForget.{w} C : LabelledInterval.{w} C ⥤ FinPartOrd.{w}`
preserves all limits (`prop:fibpresliminit`). -/
instance preservesLimitsOfSize_shapeForget (C : Type u) [Category.{v} C] [HasInitial C] :
    PreservesLimitsOfSize.{v', u'} (shapeForget.{w} C) :=
  (shapeLeftAdjoint_adjunction.{w} C).rightAdjoint_preservesLimits

end InitialObjectPreservation

section PostCompositionLimits

private lemma liFiberFun_mapObj {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) (X : LabelledInterval.{w} C) :
    liFiberFun ((labelledIntervalMap.{w} F).obj X) = liFiberFun X ⋙ F := rfl

private lemma liHomApp_map {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) {X Y : LabelledInterval.{w} C} (f : X ⟶ Y) (p : intervalPoset.{w} X.base) :
    liHomApp ((labelledIntervalMap.{w} F).map f) p = F.map (liHomApp f p) := rfl

private lemma mapCone_labelledIntervalMap_liHomApp {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) {G : J ⥤ LabelledInterval.{w} C} (c : Cone G) (j : J)
    (p : intervalPoset.{w} ((labelledIntervalMap.{w} F).mapCone c).pt.base) :
    liHomApp (((labelledIntervalMap.{w} F).mapCone c).π.app j) p =
      F.map (liHomApp (c.π.app j) p) := rfl

private lemma preserves_diag_obj_eq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) (G : J ⥤ LabelledInterval.{w} C) (c₀ : Cone (G ⋙ shapeForget.{w} C))
    (π₀' : (CategoryTheory.Functor.const J).obj c₀.pt ⟶
      (G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D)
    (hπ₀' : ∀ j : J, π₀'.app j = coneBaseApp c₀ j) (j : J) :
    (limitBaseDiagram G c₀).obj j ⋙ F =
      (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) ⟨c₀.pt, π₀'⟩).obj j := by
  rw [limitBaseDiagram_obj_def, limitBaseDiagram_obj_def]
  dsimp only [CategoryTheory.Functor.comp_obj]
  change (intervalMapFunctor (coneBaseApp c₀ j) ⋙ liFiberFun (G.obj j)) ⋙ F =
    intervalMapFunctor (π₀'.app j) ⋙ liFiberFun ((labelledIntervalMap.{w} F).obj (G.obj j))
  rw [liFiberFun_mapObj, hπ₀' j]; exact CategoryTheory.Functor.assoc _ _ _

private lemma preserves_diag_obj_app_eq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) (G : J ⥤ LabelledInterval.{w} C) (c₀ : Cone (G ⋙ shapeForget.{w} C))
    (π₀' : (CategoryTheory.Functor.const J).obj c₀.pt ⟶
      (G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D)
    (hπ₀' : ∀ j : J, π₀'.app j = coneBaseApp c₀ j)
    (j : J) (p : intervalPoset.{w} c₀.pt) :
    ((limitBaseDiagram G c₀).obj j ⋙ F).obj p =
      ((limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) ⟨c₀.pt, π₀'⟩).obj j).obj p :=
  CategoryTheory.Functor.congr_obj (preserves_diag_obj_eq F G c₀ π₀' hπ₀' j) p

private lemma preserves_cone_base {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) (G : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (G ⋙ shapeForget.{w} C)) (d : Cone (limitBaseDiagram G c₀))
    (π₀' : (CategoryTheory.Functor.const J).obj c₀.pt ⟶
      (G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D)
    (hπ₀' : ∀ j : J, π₀'.app j = coneBaseApp c₀ j)
    (d' : Cone (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) ⟨c₀.pt, π₀'⟩))
    (hpt : (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) ⟨c₀.pt, π₀'⟩ d').pt =
      ((labelledIntervalMap.{w} F).mapCone (limitProcedureConeFrom G c₀ d)).pt)
    (j : J) :
    ((eqToIso hpt).hom ≫
        ((labelledIntervalMap.{w} F).mapCone (limitProcedureConeFrom G c₀ d)).π.app j).base =
      ((limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) ⟨c₀.pt, π₀'⟩ d').π.app
        j).base := by
  dsimp only [eqToIso.hom]
  rw [IndexedBundle.comp_base, IndexedBundle.eqToHom_base,
    CategoryTheory.Functor.mapCone_π_app, labelledIntervalMap_map_base,
    limitProcedureConeFrom_π_app_base', limitProcedureConeFrom_π_app_base']
  change eqToHom (rfl : c₀.pt = c₀.pt) ≫ coneBaseApp c₀ j = π₀'.app j
  rw [CategoryTheory.eqToHom_refl, Category.id_comp, hπ₀' j]

/-- Post-composition `labelledIntervalMap.{w} F` preserves every limit cone produced by
Construction `constr:limit` whenever `F` preserves `J`-limits
(`lemma:relabelpostcomppresrefl`). -/
noncomputable def labelledIntervalMap_preserves_limitProcedure {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) [PreservesLimitsOfShape J F] {G : J ⥤ LabelledInterval.{w} C}
    {c₀ : Cone (G ⋙ shapeForget.{w} C)} (hc₀ : IsLimit c₀)
    {d : Cone (limitBaseDiagram G c₀)} (hd : IsPointwiseLimit d) :
    IsLimit ((labelledIntervalMap.{w} F).mapCone (limitProcedureConeFrom G c₀ d)) := by
  let π₀' : (CategoryTheory.Functor.const J).obj c₀.pt ⟶
      (G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D :=
    { app := fun j ↦ coneBaseApp c₀ j
      naturality := fun {_ _} h ↦ c₀.π.naturality h }
  have hπ₀' : ∀ j : J, π₀'.app j = coneBaseApp c₀ j := fun _ ↦ rfl
  let c₀' : Cone ((G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D) := ⟨c₀.pt, π₀'⟩
  have hc₀' : IsLimit c₀' :=
    { lift := fun s ↦ hc₀.lift { pt := s.pt, π := s.π }
      fac := fun s j ↦ hc₀.fac { pt := s.pt, π := s.π } j
      uniq := fun s m hm ↦ hc₀.uniq { pt := s.pt, π := s.π } m hm }
  let d' : Cone (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀') :=
    { pt := d.pt ⋙ F
      π :=
        { app := fun j ↦
            CategoryTheory.Functor.whiskerRight (d.π.app j) F ≫
              eqToHom (preserves_diag_obj_eq F G c₀ π₀' hπ₀' j)
          naturality := fun {j j'} h ↦ by
            apply CategoryTheory.NatTrans.ext; funext p
            let p₀ : intervalPoset.{w} c₀.pt := p
            have hdw := CategoryTheory.NatTrans.congr_app (d.w h) p₀
            rw [functor_comp_app, limitBaseDiagram_map_app_li G c₀] at hdw
            rw [functor_comp_app, functor_comp_app, functor_comp_app, functor_comp_app,
              CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.whiskerRight_app,
              eqToHom_functor_app, eqToHom_functor_app, limitBaseDiagram_map_app_li]
            dsimp only [CategoryTheory.Functor.const_obj_map, CategoryTheory.NatTrans.id_app,
              CategoryTheory.Functor.comp_obj]
            erw [Category.id_comp, liHomApp_map]
            exact preserves_d_nat_helper F _ _ _ hdw } }
  have hd' : IsPointwiseLimit d' := by
    intro p
    let diagIso :
        ((limitBaseDiagram G c₀ ⋙ (evaluation _ C).obj p) ⋙ F) ≅
          (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀' ⋙
            (evaluation _ D).obj p) :=
      NatIso.ofComponents
        (fun j ↦ eqToIso (preserves_diag_obj_app_eq F G c₀ π₀' hπ₀' j p))
        fun {j j'} h ↦ by
          dsimp only [CategoryTheory.Functor.comp_obj, evaluation_obj_obj,
            CategoryTheory.Functor.comp_map, evaluation_obj_map, eqToIso.hom]
          erw [limitBaseDiagram_map_app_li, limitBaseDiagram_map_app_li, liHomApp_map,
            F.map_comp, CategoryTheory.eqToHom_map]
          dsimp only [CategoryTheory.Functor.comp_obj, liFiberFun_mapObj]
          exact diag_eqToHom_assoc_refl _ _ _ _ _
    exact ⟨(IsLimit.equivOfNatIsoOfIso diagIso
      (F.mapCone (((evaluation _ C).obj p).mapCone d))
      (((evaluation _ D).obj p).mapCone d')
      (Cone.ext (Iso.refl _) fun j ↦ by
        dsimp only [Cone.postcompose_obj_pt, Cone.postcompose_obj_π,
          CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.mapCone_pt,
          CategoryTheory.Functor.mapCone_π_app, evaluation_obj_obj, evaluation_obj_map,
          NatIso.ofComponents_hom_app, Iso.refl_hom, eqToIso.hom, d', diagIso]
        rw [Category.id_comp, CategoryTheory.Functor.whiskerRight_app,
          eqToHom_functor_app])).toFun
        (isLimitOfPreserves F (hd p).some)⟩
  have hpt :
      (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').pt =
        ((labelledIntervalMap.{w} F).mapCone (limitProcedureConeFrom G c₀ d)).pt := rfl
  refine IsLimit.ofIsoLimit (isLimit_limitProcedureCone hc₀' hd') ?_
  refine Cone.ext (eqToIso hpt) fun j ↦ liHom_ext
    (preserves_cone_base F G c₀ d π₀' hπ₀' d' hpt j)
    fun p ↦ by
      let p' : intervalPoset.{w} c₀.pt := p
      dsimp only [eqToIso.hom]
      have hL1 :=
        limitProcedureConeFrom_π_app_homApp (G ⋙ labelledIntervalMap.{w} F) c₀' d' j p'
      have hL2 : (d'.π.app j).app p' = F.map ((d.π.app j).app p') ≫ eqToHom
          (CategoryTheory.Functor.congr_obj
            (preserves_diag_obj_eq F G c₀ π₀' hπ₀' j) p') := by
        dsimp only [d']; rw [functor_comp_app, CategoryTheory.Functor.whiskerRight_app,
          eqToHom_functor_app]
      have hR1 := liHomApp_eqToHom_comp_heq hpt
        (((labelledIntervalMap.{w} F).mapCone (limitProcedureConeFrom G c₀ d)).π.app j)
        p' p' HEq.rfl
      have hR2 := mapCone_labelledIntervalMap_liHomApp F (limitProcedureConeFrom G c₀ d) j p'
      have hR3 := limitProcedureConeFrom_π_app_homApp G c₀ d j p'
      erw [hL1.trans hL2, hR1.trans (by rw [hR2, hR3])]; exact eq_wrap_eqToHom_comp

/-- If `J` is finite, `C` has `J`-limits, and `F : C ⥤ D` preserves `J`-limits, then
`labelledIntervalMap.{w} F` preserves `J`-limits (`lemma:relabelpostcomppresrefl`). -/
theorem preservesLimitsOfShape_labelledIntervalMap {J : Type u'} [SmallCategory J] [FinCategory J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) [HasLimitsOfShape J C] [PreservesLimitsOfShape J F] :
    PreservesLimitsOfShape J (labelledIntervalMap.{w} F) where
  preservesLimit {G} :=
    preservesLimit_of_preserves_limit_cone
      (limitProcedure_sound G (defaultFiberLimitData G (baseLimitCone G).cone))
      (labelledIntervalMap_preserves_limitProcedure F (baseLimitCone G).isLimit
        (isPointwiseLimit_limitFiberCone G _ (defaultFiberLimitData G (baseLimitCone G).cone)))

private lemma iso_fiber_inv_left {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} (e : X ≅ Y) (p : intervalPoset.{w} X.base) :
    liHomApp e.hom p ≫
        liHomApp e.inv ((intervalMapFunctor e.hom.base).obj p) ≫
          eqToHom (by
            have hinv : e.hom.base ≫ e.inv.base = 𝟙 X.base :=
              congrArg IndexedBundle.Hom.base e.hom_inv_id
            rw [intervalMapFunctor_comp_obj, hinv, intervalMapFunctor_id]; rfl) =
      𝟙 ((liFiberFun X).obj p) := by
  have h1 := liHomApp_eq e.hom_inv_id p
  rw [liHomApp_comp, liHomApp_id] at h1
  have h1' := congrArg (· ≫ eqToHom (by
    have hinv : e.hom.base ≫ e.inv.base = 𝟙 X.base :=
      congrArg IndexedBundle.Hom.base e.hom_inv_id
    rw [IndexedBundle.comp_base, hinv, intervalMapFunctor_id])) h1
  simpa only [Category.assoc, CategoryTheory.eqToHom_trans,
    CategoryTheory.eqToHom_refl, Category.comp_id] using h1'

private lemma iso_fiber_inv_right {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} (e : X ≅ Y) (p : intervalPoset.{w} X.base) :
    liHomApp e.inv ((intervalMapFunctor e.hom.base).obj p) ≫
        eqToHom (by
          have hinv : e.hom.base ≫ e.inv.base = 𝟙 X.base :=
            congrArg IndexedBundle.Hom.base e.hom_inv_id
          rw [intervalMapFunctor_comp_obj, hinv, intervalMapFunctor_id]; rfl) ≫
        liHomApp e.hom p =
      𝟙 ((liFiberFun Y).obj ((intervalMapFunctor e.hom.base).obj p)) := by
  have hL := iso_fiber_inv_left e.symm ((intervalMapFunctor e.hom.base).obj p)
  have hp : (intervalMapFunctor e.inv.base).obj ((intervalMapFunctor e.hom.base).obj p) = p := by
    have hinv : e.hom.base ≫ e.inv.base = 𝟙 X.base :=
      congrArg IndexedBundle.Hom.base e.hom_inv_id
    rw [intervalMapFunctor_comp_obj, hinv, intervalMapFunctor_id]; rfl
  dsimp only [Iso.symm_hom, Iso.symm_inv] at hL
  rw [liHomApp_congr e.hom hp] at hL
  simpa only [Category.assoc, CategoryTheory.eqToHom_trans,
    CategoryTheory.eqToHom_refl, Category.comp_id] using hL

private lemma iso_fiber_inv_left_at {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} (e : X ≅ Y)
    (p : intervalPoset.{w} X.base) (q : intervalPoset.{w} Y.base)
    (hq : (intervalMapFunctor e.hom.base).obj p = q) :
    (liHomApp e.hom p ≫ eqToHom (congrArg (liFiberFun Y).obj hq)) ≫
      (liHomApp e.inv q ≫ eqToHom (by
        have hinv : e.hom.base ≫ e.inv.base = 𝟙 X.base :=
          congrArg IndexedBundle.Hom.base e.hom_inv_id
        rw [← hq, intervalMapFunctor_comp_obj, hinv, intervalMapFunctor_id]; rfl)) =
      𝟙 ((liFiberFun X).obj p) := by
  subst hq; simp only [CategoryTheory.eqToHom_refl, Category.comp_id]
  exact iso_fiber_inv_left e p

private lemma iso_fiber_inv_right_at {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} (e : X ≅ Y)
    (p : intervalPoset.{w} X.base) (q : intervalPoset.{w} Y.base)
    (hq : (intervalMapFunctor e.hom.base).obj p = q) :
    (liHomApp e.inv q ≫ eqToHom (by
        have hinv : e.hom.base ≫ e.inv.base = 𝟙 X.base :=
          congrArg IndexedBundle.Hom.base e.hom_inv_id
        rw [← hq, intervalMapFunctor_comp_obj, hinv, intervalMapFunctor_id]; rfl)) ≫
      (liHomApp e.hom p ≫ eqToHom (congrArg (liFiberFun Y).obj hq)) =
      𝟙 ((liFiberFun Y).obj q) := by
  subst hq; simp only [CategoryTheory.eqToHom_refl, Category.comp_id, Category.assoc]
  exact iso_fiber_inv_right e p

private lemma reflects_base_fac {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    {F : C ⥤ D} {G : J ⥤ LabelledInterval.{w} C} {c : Cone G}
    (π₀ : (CategoryTheory.Functor.const J).obj c.pt.base ⟶ G ⋙ shapeForget.{w} C)
    (hπ₀ : ∀ j : J, π₀.app j = (c.π.app j).base)
    {c₀' : Cone ((G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D)}
    {d' : Cone (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀')}
    (e : (labelledIntervalMap.{w} F).mapCone c ≅
      limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d')
    (hc₀_pt : (⟨c.pt.base, π₀⟩ : Cone (G ⋙ shapeForget.{w} C)).pt =
      ((labelledIntervalMap.{w} F).mapCone c).pt.base)
    (hc₀'_pt :
      (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').pt.base = c₀'.pt)
    (j : J) :
    (eqToHom hc₀_pt ≫ e.hom.hom.base ≫ eqToHom hc₀'_pt) ≫ coneBaseApp c₀' j =
      coneBaseApp (⟨c.pt.base, π₀⟩ : Cone (G ⋙ shapeForget.{w} C)) j := by
  have hw := congrArg IndexedBundle.Hom.base (e.hom.w j)
  erw [IndexedBundle.comp_base, limitProcedureConeFrom_π_app_base] at hw
  change eqToHom hc₀_pt ≫ (e.hom.hom.base ≫ eqToHom hc₀'_pt ≫ c₀'.π.app j) = π₀.app j
  erw [hw]
  change eqToHom (rfl : c.pt.base = c.pt.base) ≫ (c.π.app j).base = π₀.app j
  rw [CategoryTheory.eqToHom_refl, Category.id_comp, hπ₀ j]

private lemma reflects_d_obj_eq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ LabelledInterval.{w} C} (c : Cone G)
    (π₀ : (CategoryTheory.Functor.const J).obj c.pt.base ⟶ G ⋙ shapeForget.{w} C)
    (hπ₀ : ∀ j : J, π₀.app j = (c.π.app j).base) (j : J) :
    intervalMapFunctor (c.π.app j).base ⋙ liFiberFun (G.obj j) =
      (limitBaseDiagram G ⟨c.pt.base, π₀⟩).obj j := by
  rw [limitBaseDiagram_obj_def]
  change _ = intervalMapFunctor (π₀.app j) ⋙ liFiberFun (G.obj j)
  rw [hπ₀ j]; rfl

private lemma reflects_d_eqToHom {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ LabelledInterval.{w} C} (c : Cone G)
    (π₀ : (CategoryTheory.Functor.const J).obj c.pt.base ⟶ G ⋙ shapeForget.{w} C)
    (hπ₀ : ∀ j : J, π₀.app j = (c.π.app j).base)
    (j : J) (p : intervalPoset.{w} c.pt.base) :
    (eqToHom (reflects_d_obj_eq c π₀ hπ₀ j)).app p =
      eqToHom (by
        change (liFiberFun (G.obj j)).obj ((intervalMapFunctor (c.π.app j).base).obj p) =
          (liFiberFun (G.obj j)).obj ((intervalMapFunctor (π₀.app j)).obj p)
        rw [hπ₀ j]; rfl :
        (intervalMapFunctor (c.π.app j).base ⋙ liFiberFun (G.obj j)).obj p =
          (liFiberFun (G.obj j)).obj
            ((intervalMapFunctor (coneBaseApp ⟨c.pt.base, π₀⟩ j)).obj p)) := by
  rw [eqToHom_functor_app]; rfl

private lemma reflects_hc_pt {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ LabelledInterval.{w} C} (c : Cone G)
    (π₀ : (CategoryTheory.Functor.const J).obj c.pt.base ⟶ G ⋙ shapeForget.{w} C)
    (d : Cone (limitBaseDiagram G ⟨c.pt.base, π₀⟩))
    (hd_pt : d.pt = liFiberFun c.pt) :
    c.pt = (limitProcedureConeFrom G ⟨c.pt.base, π₀⟩ d).pt := by
  rw [limitProcedureConeFrom_pt]; exact IndexedBundle.ext rfl (heq_of_eq hd_pt.symm)

private lemma reflects_cone_base {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {G : J ⥤ LabelledInterval.{w} C} {c : Cone G}
    (π₀ : (CategoryTheory.Functor.const J).obj c.pt.base ⟶ G ⋙ shapeForget.{w} C)
    (hπ₀ : ∀ j : J, π₀.app j = (c.π.app j).base)
    (d : Cone (limitBaseDiagram G ⟨c.pt.base, π₀⟩))
    (hc_pt : c.pt = (limitProcedureConeFrom G ⟨c.pt.base, π₀⟩ d).pt) (j : J) :
    (eqToHom hc_pt ≫ (limitProcedureConeFrom G ⟨c.pt.base, π₀⟩ d).π.app j).base =
      (c.π.app j).base := by
  erw [IndexedBundle.comp_base, IndexedBundle.eqToHom_base, limitProcedureConeFrom_π_app_base]
  change eqToHom (rfl : c.pt.base = c.pt.base) ≫ π₀.app j = (c.π.app j).base
  rw [CategoryTheory.eqToHom_refl, Category.id_comp, hπ₀ j]

private lemma intervalMapFunctor_eqToHom_conj {P P' Q Q' : FinPartOrd.{w}}
    (h₁ : P = P') (h₂ : Q = Q') (f : P' ⟶ Q) (p : intervalPoset.{w} P) :
    (intervalMapFunctor (eqToHom h₁ ≫ f ≫ eqToHom h₂)).obj p =
      cast (congrArg (fun R ↦ (intervalPoset.{w} R : Type w)) h₂)
        ((intervalMapFunctor f).obj
          (cast (congrArg (fun R ↦ (intervalPoset.{w} R : Type w)) h₁) p)) := by
  subst h₁ h₂
  simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id, cast_eq]

private lemma reflects_hq_eq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    {F : C ⥤ D} {G : J ⥤ LabelledInterval.{w} C} {c : Cone G}
    (π₀ : (CategoryTheory.Functor.const J).obj c.pt.base ⟶ G ⋙ shapeForget.{w} C)
    {c₀' : Cone ((G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D)}
    {d' : Cone (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀')}
    (e : (labelledIntervalMap.{w} F).mapCone c ≅
      limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d')
    (hc₀_pt : (⟨c.pt.base, π₀⟩ : Cone (G ⋙ shapeForget.{w} C)).pt =
      ((labelledIntervalMap.{w} F).mapCone c).pt.base)
    (hc₀'_pt :
      (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').pt.base = c₀'.pt)
    (p : intervalPoset.{w} (⟨c.pt.base, π₀⟩ : Cone (G ⋙ shapeForget.{w} C)).pt) :
    (intervalMapFunctor e.hom.hom.base).obj p =
      (intervalMapFunctor
        (eqToHom hc₀_pt ≫
          ((shapeForget.{w} D).mapIso ((Cone.forget _).mapIso e)).hom ≫
          eqToHom hc₀'_pt)).obj p := by
  erw [intervalMapFunctor_eqToHom_conj hc₀_pt hc₀'_pt e.hom.hom.base]

private lemma reflects_diag_obj_eq {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) (G : J ⥤ LabelledInterval.{w} C)
    (c₀ : Cone (G ⋙ shapeForget.{w} C))
    (c₀' : Cone ((G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D))
    (k : c₀.pt ⟶ c₀'.pt) (hk : ∀ j : J, k ≫ coneBaseApp c₀' j = coneBaseApp c₀ j)
    (p : intervalPoset.{w} c₀.pt) (j : J) :
    ((limitBaseDiagram G c₀ ⋙ (evaluation _ C).obj p) ⋙ F).obj j =
      (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀' ⋙
        (evaluation _ D).obj ((intervalMapFunctor k).obj p)).obj j := by
  change F.obj ((liFiberFun (G.obj j)).obj ((intervalMapFunctor (coneBaseApp c₀ j)).obj p)) =
    F.obj ((liFiberFun (G.obj j)).obj
      ((intervalMapFunctor (coneBaseApp c₀' j)).obj ((intervalMapFunctor k).obj p)))
  erw [intervalMapFunctor_comp_obj, hk j]; rfl

private lemma reflects_cone_nat_assoc {C : Type u} [Category.{v} C] {a b c d e f : C}
    (k : a ⟶ b) (h₁ : b = c) (g : c ⟶ d) (h₂ : d = e) (h₃ : e = f) (h₄ : f = d) :
    (k ≫ (eqToHom h₁ ≫ g ≫ eqToHom h₂) ≫ eqToHom h₃) ≫ eqToHom h₄ =
      (k ≫ eqToHom h₁) ≫ g := by subst h₁ h₂ h₃; simp

private lemma reflects_cone_nat {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) (G : J ⥤ LabelledInterval.{w} C) (c : Cone G)
    {c₀' : Cone ((G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D)}
    {d' : Cone (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀')}
    (e : (labelledIntervalMap.{w} F).mapCone c ≅
      limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d')
    (p' : intervalPoset.{w} ((labelledIntervalMap.{w} F).mapCone c).pt.base)
    (q : intervalPoset.{w} c₀'.pt)
    (hq_eq : (intervalMapFunctor e.hom.hom.base).obj p' =
      (q : intervalPoset.{w}
        (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').pt.base))
    (j : J)
    (hcod : F.obj ((liFiberFun (G.obj j)).obj ((intervalMapFunctor (c.π.app j).base).obj p')) =
      ((limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀').obj j).obj q) :
    F.map (liHomApp (c.π.app j) p') ≫ eqToHom hcod =
      (liHomApp e.hom.hom p' ≫ eqToHom (congrArg (liFiberFun _).obj hq_eq)) ≫
        (d'.π.app j).app q := by
  have hwj := liHomApp_eq (e.hom.w j) p'
  rw [liHomApp_comp] at hwj
  have h1 : liHomApp ((limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').π.app j)
        ((intervalMapFunctor e.hom.hom.base).obj p') =
      eqToHom (congrArg (liFiberFun _).obj hq_eq) ≫ (d'.π.app j).app q ≫
        eqToHom (congrArg
          (fun x ↦ ((limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀').obj j).obj x)
          hq_eq.symm) := by
    rw [liHomApp_congr ((limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').π.app j)
        hq_eq, limitProcedureConeFrom_π_app_homApp]
    rfl
  have h2 : liHomApp (((labelledIntervalMap.{w} F).mapCone c).π.app j) p' =
      F.map (liHomApp (c.π.app j) p') := rfl
  rw [h1, h2] at hwj
  have hcod' :
      (liFiberFun ((G ⋙ labelledIntervalMap.{w} F).obj j)).obj
          ((intervalMapFunctor (e.hom.hom ≫
            (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').π.app j).base).obj
            p') =
        ((limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀').obj j).obj q := by
    rw [e.hom.w j]; exact hcod
  have hwjp := congrArg (· ≫ eqToHom hcod') hwj.symm
  erw [Category.assoc, comp_eqToHom_trans_eq, reflects_cone_nat_assoc] at hwjp
  exact hwjp

/-- Reflection of limit-procedure cones under `labelledIntervalMap.{w} F`
(`lemma:relabelpostcomppresrefl`): if `F : C ⥤ D` reflects `J`-limits, and a cone `c : Cone G`
maps under `labelledIntervalMap.{w} F` to a cone isomorphic to a Construction `constr:limit`
limit cone `limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d'` (with `IsLimit c₀'`
and `IsPointwiseLimit d'`), then `c` is a limit cone in `LabelledInterval.{w} C`. -/
noncomputable def labelledIntervalMap_reflects_limitProcedure {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) [ReflectsLimitsOfShape J F] {G : J ⥤ LabelledInterval.{w} C} (c : Cone G)
    {c₀' : Cone ((G ⋙ labelledIntervalMap.{w} F) ⋙ shapeForget.{w} D)} (hc₀' : IsLimit c₀')
    {d' : Cone (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀')}
    (hd' : IsPointwiseLimit d')
    (e : (labelledIntervalMap.{w} F).mapCone c ≅
      limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d') :
    IsLimit c := by
  let π₀ : (CategoryTheory.Functor.const J).obj c.pt.base ⟶ G ⋙ shapeForget.{w} C :=
    { app := fun j ↦ (c.π.app j).base
      naturality := fun {j j'} h ↦ by
        have hw := congrArg IndexedBundle.Hom.base (c.w h)
        rw [IndexedBundle.comp_base] at hw
        erw [Category.id_comp, shapeForget_map]; exact hw.symm }
  have hπ₀ : ∀ j : J, π₀.app j = (c.π.app j).base := fun _ ↦ rfl
  let c₀ : Cone (G ⋙ shapeForget.{w} C) := ⟨c.pt.base, π₀⟩
  have hc₀_pt : c₀.pt = ((labelledIntervalMap.{w} F).mapCone c).pt.base := rfl
  have hc₀'_pt :
      (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').pt.base = c₀'.pt := rfl
  let eBase : ((labelledIntervalMap.{w} F).mapCone c).pt.base ≅
      (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').pt.base :=
    (shapeForget.{w} D).mapIso ((Cone.forget _).mapIso e)
  let k : c₀.pt ≅ c₀'.pt := eqToIso hc₀_pt ≪≫ eBase ≪≫ eqToIso hc₀'_pt
  have hk_fac : ∀ j : J, k.hom ≫ coneBaseApp c₀' j = coneBaseApp c₀ j := fun j ↦
    reflects_base_fac π₀ hπ₀ e hc₀_pt hc₀'_pt j
  have hc₀ : IsLimit c₀ := IsLimit.ofIsoLimit hc₀' (Cone.ext k fun j ↦ (hk_fac j).symm).symm
  let d : Cone (limitBaseDiagram G c₀) :=
    { pt := liFiberFun c.pt
      π :=
        { app := fun j ↦ liHomTrans (c.π.app j) ≫ eqToHom (reflects_d_obj_eq c π₀ hπ₀ j)
          naturality := fun {j j'} h ↦ by
            apply CategoryTheory.NatTrans.ext; funext p
            have hcw := liHomApp_eq (c.w h) p
            rw [liHomApp_comp] at hcw
            have hcw' := congrArg (· ≫ eqToHom (show
                (liFiberFun (G.obj j')).obj
                    ((intervalMapFunctor (c.π.app j ≫ G.map h).base).obj p) =
                  (liFiberFun (G.obj j')).obj ((intervalMapFunctor (coneBaseApp c₀ j')).obj p)
                from by rw [c.w h]; rfl)) hcw.symm
            erw [comp_eqToHom_assoc_right, comp_comp_eqToHom_assoc_right] at hcw'
            erw [functor_comp_app, functor_comp_app, functor_comp_app, functor_comp_app,
              CategoryTheory.Functor.const_obj_map, CategoryTheory.NatTrans.id_app,
              Category.id_comp, liHomTrans_app, liHomTrans_app, reflects_d_eqToHom c π₀ hπ₀,
              reflects_d_eqToHom c π₀ hπ₀, limitBaseDiagram_map_app_li,
              liHomApp_eqToHom_middle (f := c.π.app j) (g := G.map h) (hb := (hπ₀ j).symm)]
            exact hcw' } }
  have hc_pt : c.pt = (limitProcedureConeFrom G c₀ d).pt := reflects_hc_pt c π₀ d rfl
  have hc_iso : c ≅ limitProcedureConeFrom G c₀ d :=
    Cone.ext (eqToIso hc_pt) fun j ↦ liHom_ext
      (reflects_cone_base π₀ hπ₀ d hc_pt j)
      fun p ↦ by
        let p' : intervalPoset.{w} c.pt.base := p
        dsimp only [eqToIso.hom]
        have h1 := liHomApp_eqToHom_comp_heq hc_pt
          ((limitProcedureConeFrom G c₀ d).π.app j) p' p' HEq.rfl
        have h2 := limitProcedureConeFrom_π_app_homApp G c₀ d j p'
        have h3 : (d.π.app j).app p' = liHomApp (c.π.app j) p' ≫
            eqToHom (CategoryTheory.Functor.congr_obj (reflects_d_obj_eq c π₀ hπ₀ j) p') := by
          dsimp only [d]; rw [functor_comp_app, liHomTrans_app, reflects_d_eqToHom c π₀ hπ₀]
          rfl
        erw [h1.trans (by rw [h2, h3])]
        exact eq_wrap_eqToHom
  have hd : IsPointwiseLimit d := by
    intro p
    refine ⟨isLimitOfReflects F ?_⟩
    let q : intervalPoset.{w} c₀'.pt := (intervalMapFunctor k.hom).obj p
    let diagIso :
        ((limitBaseDiagram G c₀ ⋙ (evaluation _ C).obj p) ⋙ F) ≅
          (limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀' ⋙
            (evaluation _ D).obj q) :=
      NatIso.ofComponents
        (fun j ↦ eqToIso (reflects_diag_obj_eq F G c₀ c₀' k.hom hk_fac p j))
        (fun {j j'} h ↦ by
          dsimp only [CategoryTheory.Functor.comp_obj, evaluation_obj_obj,
            CategoryTheory.Functor.comp_map, evaluation_obj_map, eqToIso.hom]
          rw [limitBaseDiagram_map_app_li, limitBaseDiagram_map_app_li]
          erw [liHomApp_map, F.map_comp, CategoryTheory.eqToHom_map]
          have hpq : (intervalMapFunctor (coneBaseApp c₀' j)).obj q =
              (intervalMapFunctor (coneBaseApp c₀ j)).obj p := by
            dsimp only [q]; rw [intervalMapFunctor_comp_obj, hk_fac j]; rfl
          erw [liHomApp_congr (G.map h) hpq, F.map_comp, F.map_comp,
            CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map]
          dsimp only [CategoryTheory.Functor.comp_obj, liFiberFun_mapObj]
          erw [Category.assoc, comp_eqToHom_trans_eq, diag_eqToHom_simplify]
          rfl)
    let p' : intervalPoset.{w} ((labelledIntervalMap.{w} F).mapCone c).pt.base := p
    let q' : intervalPoset.{w}
        (limitProcedureConeFrom (G ⋙ labelledIntervalMap.{w} F) c₀' d').pt.base := q
    have hq_eq : (intervalMapFunctor e.hom.hom.base).obj p' = q' :=
      reflects_hq_eq π₀ e hc₀_pt hc₀'_pt p
    let ptIso :
        (F.mapCone (((evaluation _ C).obj p).mapCone d)).pt ≅
          (((evaluation _ D).obj q).mapCone d').pt :=
      { hom := liHomApp e.hom.hom p' ≫ eqToHom (congrArg (liFiberFun _).obj hq_eq)
        inv := liHomApp e.inv.hom q' ≫ eqToHom (by
          have hinv : e.hom.hom.base ≫ e.inv.hom.base =
              𝟙 ((labelledIntervalMap.{w} F).mapCone c).pt.base :=
            congrArg (fun m ↦ IndexedBundle.Hom.base m.hom) e.hom_inv_id
          rw [← hq_eq, intervalMapFunctor_comp_obj, hinv, intervalMapFunctor_id]; rfl)
        hom_inv_id := iso_fiber_inv_left_at ((Cone.forget _).mapIso e) p' q' hq_eq
        inv_hom_id := iso_fiber_inv_right_at ((Cone.forget _).mapIso e) p' q' hq_eq }
    refine (IsLimit.equivOfNatIsoOfIso diagIso
      (F.mapCone (((evaluation _ C).obj p).mapCone d))
      (((evaluation _ D).obj q).mapCone d')
      (Cone.ext ptIso fun j ↦ ?_)).symm (hd' q).some
    dsimp only [Cone.postcompose_obj_pt, Cone.postcompose_obj_π, CategoryTheory.NatTrans.comp_app,
      CategoryTheory.Functor.mapCone_pt, CategoryTheory.Functor.mapCone_π_app, evaluation_obj_obj,
      evaluation_obj_map, NatIso.ofComponents_hom_app, eqToIso.hom, ptIso, d, diagIso]
    erw [liHomTrans_app, reflects_d_eqToHom c π₀ hπ₀, F.map_comp,
      CategoryTheory.eqToHom_map, Category.assoc, comp_eqToHom_trans_eq]
    have hcod : F.obj ((liFiberFun (G.obj j)).obj
          ((intervalMapFunctor (c.π.app j).base).obj p')) =
        ((limitBaseDiagram (G ⋙ labelledIntervalMap.{w} F) c₀').obj j).obj q := by
      have hbase : coneBaseApp c₀ j = (c.π.app j).base := rfl
      rw [← hbase]; exact reflects_diag_obj_eq F G c₀ c₀' k.hom hk_fac p j
    exact reflects_cone_nat F G c e p' q hq_eq j hcod
  exact IsLimit.ofIsoLimit (isLimit_limitProcedureCone hc₀ hd) hc_iso.symm

/-- If `J` is finite, `D` has an initial object and `J`-limits, and `F : C ⥤ D` reflects
`J`-limits, then `labelledIntervalMap.{w} F` reflects `J`-limits
(`lemma:relabelpostcomppresrefl`). -/
theorem reflectsLimitsOfShape_labelledIntervalMap {J : Type u'} [SmallCategory J] [FinCategory J]
    {C : Type u} [Category.{v} C] {D : Type u''} [Category.{v''} D]
    (F : C ⥤ D) [HasInitial D] [HasLimitsOfShape J D] [ReflectsLimitsOfShape J F] :
    ReflectsLimitsOfShape J (labelledIntervalMap.{w} F) where
  reflectsLimit {G} :=
    { reflects := fun {c} hc ↦ by
        let cD := (labelledIntervalMap.{w} F).mapCone c
        let c₀' := (shapeForget.{w} D).mapCone cD
        have hc₀' : IsLimit c₀' := isLimitOfPreserves (shapeForget.{w} D) hc
        let fld := defaultFiberLimitData (G ⋙ labelledIntervalMap.{w} F) c₀'
        let c' := limitProcedureCone (G ⋙ labelledIntervalMap.{w} F) c₀' fld
        have hc' : IsLimit c' :=
          isLimit_limitProcedureCone hc₀' (isPointwiseLimit_limitFiberCone _ _ fld)
        exact ⟨labelledIntervalMap_reflects_limitProcedure F c hc₀'
          (isPointwiseLimit_limitFiberCone _ _ fld) (IsLimit.uniqueUpToIso hc hc')⟩ }

end PostCompositionLimits

end Papers.arxiv_2305_11637
