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
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Order.Category.FinBddDistLat

import Mathlib.Tactic.FinCases

/-!
# Local Functors, Posetal Diagrams, and Intervals in Lattices

This module formalizes Section 2 of Chiara Sarti and Jamie Vicary, *"Posetal Diagrams for
Logically-Structured Semistrict Higher Categories"* (`arXiv:2305.11637v4`): atomic cospans,
local functors, Section 2.1 examples, `PosetalDiagram C` with its faithful inclusion into
`LabelledInterval C`, and Section 2.2 interval lattice lemmas. All proofs use only the standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2305_11637.IsAtomicCospan`, `Papers.arxiv_2305_11637.IsLocalFunctor`
- `Papers.arxiv_2305_11637.not_isAtomicCospan_self_of_not_isIso`,
  `Papers.arxiv_2305_11637.exDiagEl_cospan_not_atomic`,
  `Papers.arxiv_2305_11637.exDiamondLocalFunctor`,
  `Papers.arxiv_2305_11637.exDiamondLocalFunctor_isLocal`
- `Papers.arxiv_2305_11637.PosetalDiagram`, `Papers.arxiv_2305_11637.posetalToLabelled`,
  `Papers.arxiv_2305_11637.posetalShapeForget`
- `Papers.arxiv_2305_11637.Interval.instSemilatticeInf`,
  `Papers.arxiv_2305_11637.Interval.isLUB_pair_iff`,
  `Papers.arxiv_2305_11637.Interval.exists_isLUB_pair_iff`,
  `Papers.arxiv_2305_11637.Interval.isAtomicCospan_iff`,
  `Papers.arxiv_2305_11637.Interval.isPullback_iff_isGLB`
- `Papers.arxiv_2305_11637.latticeHom_map_isAtomicCospan`,
  `Papers.arxiv_2305_11637.latticeHom_map_isPullback`,
  `Papers.arxiv_2305_11637.finBddDistLat_map_isAtomicCospan`,
  `Papers.arxiv_2305_11637.finBddDistLat_map_isPullback`

## Source correspondence (`posetal.tex`, `arXiv:2305.11637v4`)

- Unlabelled `ndef` (`posetal.tex:567-572`): `IsAtomicCospan`, `IsLocalFunctor`
- Unlabelled `nexample`s (`posetal.tex:574-602`): `not_isAtomicCospan_self_of_not_isIso`,
  `exDiagEl_cospan_not_atomic`, `exDiamondLocalFunctor`, `exDiamondLocalFunctor_isLocal`
- Unlabelled `ndef` (`posetal.tex:618-620`): `PosetalDiagram`, `posetalToLabelled`,
  `posetalShapeForget`
- `lemma:intervalmeetsemilat` (`posetal.tex:629-638`): `Interval.instSemilatticeInf`,
  `Interval.inf_fst`, `Interval.inf_snd`
- `lemma:intervaljoinexist` (`posetal.tex:640-653`): `Interval.isLUB_pair_iff`,
  `Interval.exists_isLUB_pair_iff`
- `prop:latatomiciffjoin` (`posetal.tex:655-665`): `Interval.isAtomicCospan_iff`
- `cor:lathompreservesatomiccospans` (`posetal.tex:668-678`): `latticeHom_map_isAtomicCospan`,
  `latticeHom_map_isPullback`, `finBddDistLat_map_isAtomicCospan`, `finBddDistLat_map_isPullback`
-/

public section

namespace Papers.arxiv_2305_11637

open CategoryTheory CategoryTheory.Limits

universe w v u v' u' v'' u''

section LocalFunctors

/-- A cospan `(a -f-> x <-f'- b)` in a category `J` is *atomic* if for every cospan
`(a -g-> y <-g'- b)` and morphism `h : y ⟶ x` with `g ≫ h = f` and `g' ≫ h = f'` (written in
diagrammatic order; `posetal.tex:569-570` has a typographical slip in `h ∘ f = f'`, `h ∘ g = g'`),
`h` is an isomorphism. -/
def IsAtomicCospan {J : Type u'} [Category.{v'} J] {a x b : J}
    (f : a ⟶ x) (f' : b ⟶ x) : Prop :=
  ∀ {y : J} (g : a ⟶ y) (g' : b ⟶ y) (h : y ⟶ x), g ≫ h = f → g' ≫ h = f' → IsIso h

lemma isAtomicCospan_iff {J : Type u'} [Category.{v'} J] {a x b : J} (f : a ⟶ x) (f' : b ⟶ x) :
    IsAtomicCospan f f' ↔
      ∀ {y : J} (g : a ⟶ y) (g' : b ⟶ y) (h : y ⟶ x), g ≫ h = f → g' ≫ h = f' → IsIso h :=
  Iff.rfl

lemma IsAtomicCospan.symm {J : Type u'} [Category.{v'} J] {a x b : J}
    {f : a ⟶ x} {f' : b ⟶ x} (h : IsAtomicCospan f f') : IsAtomicCospan f' f :=
  fun g' g k hg' hg ↦ h g g' k hg hg'

/-- A functor `X : J ⥤ C` is *local* if it preserves pullbacks of all atomic cospans. -/
def IsLocalFunctor {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C]
    (X : J ⥤ C) : Prop :=
  ∀ {p a x b : J} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ x} {f' : b ⟶ x},
    IsAtomicCospan f f' → IsPullback fst snd f f' →
      IsPullback (X.map fst) (X.map snd) (X.map f) (X.map f')

lemma isLocalFunctor_iff {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C]
    (X : J ⥤ C) :
    IsLocalFunctor X ↔
      ∀ {p a x b : J} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ x} {f' : b ⟶ x},
        IsAtomicCospan f f' → IsPullback fst snd f f' →
          IsPullback (X.map fst) (X.map snd) (X.map f) (X.map f') :=
  Iff.rfl

lemma IsLocalFunctor.map_isPullback {J : Type u'} [Category.{v'} J] {C : Type u} [Category.{v} C]
    {X : J ⥤ C} (hX : IsLocalFunctor X)
    {p a x b : J} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ x} {f' : b ⟶ x}
    (hf : IsAtomicCospan f f') (hpb : IsPullback fst snd f f') :
    IsPullback (X.map fst) (X.map snd) (X.map f) (X.map f') :=
  hX hf hpb

lemma isLocalFunctor_of_preservesPullbacks {J : Type u'} [Category.{v'} J]
    {C : Type u} [Category.{v} C] (X : J ⥤ C) [PreservesLimitsOfShape WalkingCospan X] :
    IsLocalFunctor X :=
  fun _ hpb ↦ hpb.map X

lemma isLocalFunctor_id (J : Type u') [Category.{v'} J] : IsLocalFunctor (𝟭 J) :=
  isLocalFunctor_of_preservesPullbacks (𝟭 J)

lemma IsLocalFunctor.comp_of_preserves {J₁ : Type u'} [Category.{v'} J₁]
    {J₂ : Type u''} [Category.{v''} J₂] {C : Type u} [Category.{v} C]
    {G : J₁ ⥤ J₂} {X : J₂ ⥤ C}
    (hGatom : ∀ {a x b : J₁} {f : a ⟶ x} {f' : b ⟶ x},
      IsAtomicCospan f f' → IsAtomicCospan (G.map f) (G.map f'))
    (hGpb : IsLocalFunctor G) (hX : IsLocalFunctor X) : IsLocalFunctor (G ⋙ X) := by
  intro p a x b fst snd f f' hf hpb
  simpa only [CategoryTheory.Functor.comp_map] using hX (hGatom hf) (hGpb hf hpb)

end LocalFunctors

namespace Interval

/-- In any preordered category, a commutative square `p → a → x ← b ← p` is a pullback square
if and only if `p` is the greatest lower bound of `{a, b}`. -/
lemma isPullback_iff_isGLB {Q : Type u'} [Preorder Q]
    {p a x b : Q} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ x} {f' : b ⟶ x} :
    IsPullback fst snd f f' ↔ IsGLB {a, b} p := by
  constructor
  · intro h
    refine ⟨fun q hq ↦ by
      rcases hq with rfl | rfl
      · exact leOfHom fst
      · exact leOfHom snd,
      fun q hq ↦ leOfHom (h.lift (homOfLE (hq (by simp))) (homOfLE (hq (by simp)))
        (Subsingleton.elim _ _))⟩
  · intro hglb
    refine IsPullback.of_isLimit' ⟨Subsingleton.elim _ _⟩ ?_
    exact PullbackCone.IsLimit.mk _
      (fun s ↦ homOfLE (hglb.2 fun q hq ↦ by
        rcases hq with rfl | rfl <;> exact leOfHom (by first | exact s.fst | exact s.snd)))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)

end Interval

section Section2Examples

/-- If `f : a ⟶ x` is not an isomorphism, `(a -f-> x <-f- a)` is never atomic. -/
theorem not_isAtomicCospan_self_of_not_isIso {J : Type u'} [Category.{v'} J]
    {a x : J} (f : a ⟶ x) (hf : ¬ IsIso f) : ¬ IsAtomicCospan f f :=
  fun h ↦ hf (h (𝟙 a) (𝟙 a) f (Category.id_comp f) (Category.id_comp f))

/-- In `[ExDiagEl]` (`{a < b, c < d < e}`), `[b, e] ⊇ [e, e] ⊆ [c, e]` is not atomic, as
witnessed by `[d, e]`. -/
theorem exDiagEl_cospan_not_atomic :
    ¬ IsAtomicCospan
      (homOfLE (Interval.le_iff.mpr ⟨by decide, by decide⟩ :
        (⟨ExDiagEl.b, ExDiagEl.e, by decide⟩ : Interval ExDiagEl) ≤
          ⟨ExDiagEl.e, ExDiagEl.e, by decide⟩))
      (homOfLE (Interval.le_iff.mpr ⟨by decide, by decide⟩ :
        (⟨ExDiagEl.c, ExDiagEl.e, by decide⟩ : Interval ExDiagEl) ≤
          ⟨ExDiagEl.e, ExDiagEl.e, by decide⟩)) := by
  intro h
  have hde : (⟨ExDiagEl.d, ExDiagEl.e, by decide⟩ : Interval ExDiagEl) ≤
      ⟨ExDiagEl.e, ExDiagEl.e, by decide⟩ := Interval.le_iff.mpr ⟨by decide, by decide⟩
  have : IsIso (homOfLE hde) :=
    h (homOfLE (Interval.le_iff.mpr ⟨by decide, by decide⟩))
      (homOfLE (Interval.le_iff.mpr ⟨by decide, by decide⟩))
      (homOfLE hde) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact absurd (Interval.le_iff.mp (leOfHom (inv (homOfLE hde)))).1 (by decide)

/-- Object assignment of the local functor on `[DiamondPoset]` in Section 2.1 (`Bool` on
`[a, c]`, `[b, d]`, `[a, d]` and `PUnit` elsewhere). -/
@[expose] def exDiamondObj (x₁ x₂ : DiamondPoset) : Type :=
  match x₁, x₂ with
  | .a, .c | .b, .d | .a, .d => Bool
  | _, _ => PUnit

/-- Morphism action of the local functor on `[DiamondPoset]` in Section 2.1. -/
@[expose] def exDiamondMap (x₁ x₂ y₁ y₂ : DiamondPoset) (h₁ : x₁ ≤ y₁) (h₂ : y₂ ≤ x₂) :
    exDiamondObj x₁ x₂ → exDiamondObj y₁ y₂ :=
  match y₁, y₂ with
  | .a, .c => match x₁, x₂ with
    | .a, .c | .a, .d => id
    | .a, .a | .a, .b => fun _ ↦ False.elim (absurd h₂ (by decide))
    | .b, _ | .c, _ | .d, _ => fun _ ↦ False.elim (absurd h₁ (by decide))
  | .b, .d => match x₁, x₂ with
    | .b, .d | .a, .d => id
    | _, .a | _, .b | _, .c => fun _ ↦ False.elim (absurd h₂ (by decide))
    | .c, .d | .d, .d => fun _ ↦ False.elim (absurd h₁ (by decide))
  | .a, .d => match x₁, x₂ with
    | .a, .d => id
    | .b, _ | .c, _ | .d, _ => fun _ ↦ False.elim (absurd h₁ (by decide))
    | .a, .a | .a, .b | .a, .c => fun _ ↦ False.elim (absurd h₂ (by decide))
  | .a, .a | .a, .b | .b, .a | .b, .b | .b, .c | .c, .a | .c, .b | .c, .c | .c, .d
  | .d, .a | .d, .b | .d, .c | .d, .d => fun _ ↦ PUnit.unit

private lemma exDiamondMap_id (x₁ x₂ : DiamondPoset) :
    exDiamondMap x₁ x₂ x₁ x₂ le_rfl le_rfl = id := by
  cases x₁ <;> cases x₂ <;> rfl

private lemma exDiamondMap_comp {x₁ x₂ y₁ y₂ z₁ z₂ : DiamondPoset}
    (hxy₁ : x₁ ≤ y₁) (hxy₂ : y₂ ≤ x₂) (hyz₁ : y₁ ≤ z₁) (hyz₂ : z₂ ≤ y₂) :
    exDiamondMap x₁ x₂ z₁ z₂ (hxy₁.trans hyz₁) (hyz₂.trans hxy₂) =
      exDiamondMap y₁ y₂ z₁ z₂ hyz₁ hyz₂ ∘ exDiamondMap x₁ x₂ y₁ y₂ hxy₁ hxy₂ := by
  have h₁ : DiamondPoset.leRel x₁ y₁ = true := hxy₁
  have h₂ : DiamondPoset.leRel y₂ x₂ = true := hxy₂
  have h₃ : DiamondPoset.leRel y₁ z₁ = true := hyz₁
  have h₄ : DiamondPoset.leRel z₂ y₂ = true := hyz₂
  cases z₁ <;> cases z₂ <;>
    first
    | rfl
    | (cases y₁ <;> cases y₂ <;>
        first
        | exact absurd h₃ (by decide)
        | exact absurd h₄ (by decide)
        | (cases x₁ <;> cases x₂ <;>
            first
            | exact absurd h₁ (by decide)
            | exact absurd h₂ (by decide)
            | rfl))

/-- The Section 2.1 local functor `[DiamondPoset] ⥤ Type` on `{a < b, c < d}`, sending
`[a, c]`, `[b, d]`, `[a, d]` to `Bool` (`1 + 1`) and all other intervals to `PUnit` (`1`). -/
@[expose] noncomputable def exDiamondLocalFunctor :
    (intervalPoset.{0} (FinPartOrd.of DiamondPoset) : Type) ⥤ Type where
  obj x := exDiamondObj x.fst x.snd
  map {x y} f := ↾(exDiamondMap x.fst x.snd y.fst y.snd
    (Interval.le_iff.mp (leOfHom f)).1 (Interval.le_iff.mp (leOfHom f)).2)
  map_id x := by ext u; exact congr_fun (exDiamondMap_id x.fst x.snd) u
  map_comp f g := by
    ext u
    exact congr_fun (exDiamondMap_comp (Interval.le_iff.mp (leOfHom f)).1
      (Interval.le_iff.mp (leOfHom f)).2 (Interval.le_iff.mp (leOfHom g)).1
      (Interval.le_iff.mp (leOfHom g)).2) u

@[simp] lemma exDiamondLocalFunctor_obj_ac (h : DiamondPoset.a ≤ DiamondPoset.c) :
    exDiamondLocalFunctor.obj ⟨.a, .c, h⟩ = Bool := rfl
@[simp] lemma exDiamondLocalFunctor_obj_bd (h : DiamondPoset.b ≤ DiamondPoset.d) :
    exDiamondLocalFunctor.obj ⟨.b, .d, h⟩ = Bool := rfl
@[simp] lemma exDiamondLocalFunctor_obj_ad (h : DiamondPoset.a ≤ DiamondPoset.d) :
    exDiamondLocalFunctor.obj ⟨.a, .d, h⟩ = Bool := rfl

private lemma diamond_not_atomic_of_witness {a b x y : Interval DiamondPoset}
    (hax : a ≤ x) (hbx : b ≤ x) (hay : a ≤ y) (hby : b ≤ y) (hyx : y ≤ x) (hne : y ≠ x) :
    ¬ IsAtomicCospan (homOfLE hax) (homOfLE hbx) := fun hat ↦ by
  have : IsIso (homOfLE hyx) :=
    hat (homOfLE hay) (homOfLE hby) (homOfLE hyx) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact hne (le_antisymm hyx (leOfHom (inv (homOfLE hyx))))

private lemma diamond_lt_top_of_ne_ad {u x : Interval DiamondPoset}
    (hux : u ≤ x) (hux_ne : u ≠ x) (hu_ad : u ≠ ⟨.a, .d, by decide⟩) :
    (x = ⟨.a, .a, by decide⟩ ∧ (u = ⟨.a, .b, by decide⟩ ∨ u = ⟨.a, .c, by decide⟩)) ∨
    (x = ⟨.b, .b, by decide⟩ ∧ (u = ⟨.a, .b, by decide⟩ ∨ u = ⟨.b, .d, by decide⟩)) ∨
    (x = ⟨.c, .c, by decide⟩ ∧ (u = ⟨.a, .c, by decide⟩ ∨ u = ⟨.c, .d, by decide⟩)) ∨
    (x = ⟨.d, .d, by decide⟩ ∧ (u = ⟨.b, .d, by decide⟩ ∨ u = ⟨.c, .d, by decide⟩)) := by
  rcases u with ⟨u₁, u₂, hu⟩; rcases x with ⟨x₁, x₂, hx⟩
  have h₁ : DiamondPoset.leRel u₁ x₁ = true := (Interval.le_iff.mp hux).1
  have h₂ : DiamondPoset.leRel x₂ u₂ = true := (Interval.le_iff.mp hux).2
  have hu' : DiamondPoset.leRel u₁ u₂ = true := hu
  have hx' : DiamondPoset.leRel x₁ x₂ = true := hx
  cases u₁ <;> cases u₂ <;> cases x₁ <;> cases x₂ <;> first
    | exact absurd hu' (by decide) | exact absurd hx' (by decide)
    | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)
    | exact absurd rfl hux_ne | exact absurd rfl hu_ad
    | exact Or.inl ⟨rfl, Or.inl rfl⟩ | exact Or.inl ⟨rfl, Or.inr rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩) | exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))

private lemma diamond_atomic_strict_pairs {a b x : Interval DiamondPoset}
    (hax : a ≤ x) (hbx : b ≤ x) (hax_ne : a ≠ x) (hbx_ne : b ≠ x)
    (hatom : IsAtomicCospan (homOfLE hax) (homOfLE hbx)) :
    (exDiamondObj x.fst x.snd = PUnit) ∧
    ((a = ⟨.a, .c, by decide⟩ ∧ b = ⟨.a, .b, by decide⟩) ∨
     (a = ⟨.a, .b, by decide⟩ ∧ b = ⟨.a, .c, by decide⟩) ∨
     (a = ⟨.b, .d, by decide⟩ ∧ b = ⟨.c, .d, by decide⟩) ∨
     (a = ⟨.c, .d, by decide⟩ ∧ b = ⟨.b, .d, by decide⟩) ∨
     (a = ⟨.a, .c, by decide⟩ ∧ b = ⟨.c, .d, by decide⟩) ∨
     (a = ⟨.c, .d, by decide⟩ ∧ b = ⟨.a, .c, by decide⟩) ∨
     (a = ⟨.a, .b, by decide⟩ ∧ b = ⟨.b, .d, by decide⟩) ∨
     (a = ⟨.b, .d, by decide⟩ ∧ b = ⟨.a, .b, by decide⟩)) := by
  have ad_le : ∀ v : Interval DiamondPoset, (⟨.a, .d, by decide⟩ : Interval DiamondPoset) ≤ v :=
    fun v ↦ Interval.le_iff.mpr ⟨by cases v.fst <;> decide, by cases v.snd <;> decide⟩
  have ha_ad : a ≠ ⟨.a, .d, by decide⟩ := fun h ↦
    diamond_not_atomic_of_witness hax hbx (h ▸ ad_le b) le_rfl hbx hbx_ne hatom
  have hb_ad : b ≠ ⟨.a, .d, by decide⟩ := fun h ↦
    diamond_not_atomic_of_witness hax hbx le_rfl (h ▸ ad_le a) hax hax_ne hatom
  have hab : a ≠ b := fun h ↦
    diamond_not_atomic_of_witness hax hbx le_rfl (h ▸ le_rfl) hax hax_ne hatom
  have ha := diamond_lt_top_of_ne_ad hax hax_ne ha_ad
  have hb := diamond_lt_top_of_ne_ad hbx hbx_ne hb_ad
  refine ⟨by rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl, ?_⟩
  rcases ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ <;>
    rcases hb with ⟨hx, hb'⟩ | ⟨hx, hb'⟩ | ⟨hx, hb'⟩ | ⟨hx, hb'⟩ <;> (cases hx) <;>
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> first
    | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)) | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))

/-- `exDiamondLocalFunctor` is a local functor. -/
theorem exDiamondLocalFunctor_isLocal : IsLocalFunctor exDiamondLocalFunctor := by
  intro p a x b fst snd f f' hatom hpb
  by_cases hax : a = x
  · subst hax; have : IsIso f := ⟨⟨𝟙 a, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    have := hpb.isIso_snd_of_isIso
    exact IsPullback.of_vert_isIso (exDiamondLocalFunctor.map_commSq hpb.toCommSq)
  · by_cases hbx : b = x
    · subst hbx; have : IsIso f' := ⟨⟨𝟙 b, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      have := hpb.isIso_fst_of_isIso
      exact IsPullback.of_horiz_isIso (exDiamondLocalFunctor.map_commSq hpb.toCommSq)
    · have hglb : IsGLB {a, b} p := Interval.isPullback_iff_isGLB.mp hpb
      have had_le : (⟨.a, .d, by decide⟩ : Interval DiamondPoset) ≤ p :=
        hglb.2 fun q _ ↦ Interval.le_iff.mpr ⟨by cases q.fst <;> decide, by cases q.snd <;> decide⟩
      obtain ⟨hx_punit, hcases⟩ :=
        diamond_atomic_strict_pairs (leOfHom f) (leOfHom f') hax hbx hatom
      have hp_eq : p = ⟨.a, .d, by decide⟩ := by
        have hpa : p ≤ a := hglb.1 (by simp); have hpb' : p ≤ b := hglb.1 (by simp)
        rcases p with ⟨p₁, p₂, hp⟩
        have h₁a : p₁ ≤ a.fst := hpa.1; have h₁b : p₁ ≤ b.fst := hpb'.1
        have h₂a : a.snd ≤ p₂ := hpa.2; have h₂b : b.snd ≤ p₂ := hpb'.2
        apply le_antisymm _ had_le; refine Interval.le_iff.mpr ⟨?_, ?_⟩
        · dsimp only
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            cases p₁ <;> revert h₁a h₁b <;> decide
        · dsimp only
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            cases p₂ <;> revert h₂a h₂b <;> decide
      subst hp_eq
      have mk_punit_iso : ∀ {u v : Interval DiamondPoset} (g : u ⟶ v),
          exDiamondObj u.fst u.snd = PUnit → exDiamondObj v.fst v.snd = PUnit →
            IsIso (exDiamondLocalFunctor.map g) := by
        intro u v g hu hv
        have hu' : exDiamondLocalFunctor.obj u = PUnit := hu
        have hv' : exDiamondLocalFunctor.obj v = PUnit := hv
        refine ⟨⟨↾(fun _ ↦ cast hu.symm PUnit.unit), ?_, ?_⟩⟩
        · ext y; exact @Subsingleton.elim _ (hu' ▸ inferInstanceAs (Subsingleton PUnit)) _ _
        · ext y; exact @Subsingleton.elim _ (hv' ▸ inferInstanceAs (Subsingleton PUnit)) _ _
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first
        | (have : IsIso (exDiamondLocalFunctor.map fst) := ⟨⟨↾id, rfl, rfl⟩⟩
           have := mk_punit_iso f' rfl hx_punit
           exact IsPullback.of_horiz_isIso (exDiamondLocalFunctor.map_commSq hpb.toCommSq))
        | (have : IsIso (exDiamondLocalFunctor.map snd) := ⟨⟨↾id, rfl, rfl⟩⟩
           have := mk_punit_iso f rfl hx_punit
           exact IsPullback.of_vert_isIso (exDiamondLocalFunctor.map_commSq hpb.toCommSq))

end Section2Examples

section PosetalDiagramCategory

/-- A posetal diagram labelled in `C` consists of a finite bounded distributive lattice `shape`
together with a local functor `fiber : [shape] ⥤ C`. -/
structure PosetalDiagram (C : Type u) [Category.{v} C] : Type (max (w + 1) u v) where
  /-- Underlying finite bounded distributive lattice shape. -/
  shape : FinBddDistLat.{w}
  /-- Labelling functor from the interval poset `[shape]` into `C`. -/
  fiber :
    (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj shape) : Type w) ⥤ C
  /-- Locality condition: `fiber` preserves pullbacks of all atomic cospans. -/
  isLocal : IsLocalFunctor fiber

namespace PosetalDiagram

/-- A morphism `(f, α) : X ⟶ Y` in `PosetalDiagram C` consists of a bounded lattice homomorphism
`base : X.shape ⟶ Y.shape` and a natural transformation `fiber : X.fiber ⟶ [base] ⋙ Y.fiber`. -/
@[ext]
structure Hom {C : Type u} [Category.{v} C] (X Y : PosetalDiagram.{w} C) : Type (max w v) where
  /-- Change-of-shape bounded lattice homomorphism. -/
  base : X.shape ⟶ Y.shape
  /-- Relabelling natural transformation along `[base]`. -/
  fiber :
    X.fiber ⟶
      intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map base) ⋙ Y.fiber

/-- Extensionality for morphisms in `PosetalDiagram C` via base and fiber components. -/
@[ext (iff := false)]
lemma hom_ext {C : Type u} [Category.{v} C] {X Y : PosetalDiagram.{w} C}
    {f g : Hom X Y} (hb : f.base = g.base)
    (hf : f.fiber = g.fiber ≫ eqToHom (by rw [hb])) : f = g := by
  cases f; cases g; dsimp at hb; subst hb; congr; simpa using hf

noncomputable instance instCategoryStruct (C : Type u) [Category.{v} C] :
    CategoryStruct (PosetalDiagram.{w} C) where
  Hom := Hom
  id X :=
    { base := 𝟙 X.shape
      fiber := eqToHom (by
        rw [CategoryTheory.Functor.map_id, intervalMapFunctor_id,
          CategoryTheory.Functor.id_comp]) }
  comp f g :=
    { base := f.base ≫ g.base
      fiber := f.fiber ≫
        CategoryTheory.Functor.whiskerLeft
          (intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map f.base))
          g.fiber ≫
        eqToHom (by
          rw [CategoryTheory.Functor.map_comp, intervalMapFunctor_comp,
            CategoryTheory.Functor.assoc]) }

@[simp] lemma id_base {C : Type u} [Category.{v} C] (X : PosetalDiagram.{w} C) :
    (𝟙 X : X ⟶ X).base = 𝟙 X.shape := rfl
@[simp] lemma id_fiber {C : Type u} [Category.{v} C] (X : PosetalDiagram.{w} C) :
    (𝟙 X : X ⟶ X).fiber = eqToHom (by
      rw [id_base, CategoryTheory.Functor.map_id, intervalMapFunctor_id,
        CategoryTheory.Functor.id_comp]) := rfl
@[simp] lemma comp_base {C : Type u} [Category.{v} C] {X Y Z : PosetalDiagram.{w} C}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).base = f.base ≫ g.base := rfl
@[simp] lemma comp_fiber {C : Type u} [Category.{v} C] {X Y Z : PosetalDiagram.{w} C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fiber = f.fiber ≫ CategoryTheory.Functor.whiskerLeft
        (intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map f.base)) g.fiber ≫
      eqToHom (by
        rw [comp_base, CategoryTheory.Functor.map_comp, intervalMapFunctor_comp,
          CategoryTheory.Functor.assoc]) := rfl

private lemma functor_eqToHom_app {J₁ : Type u'} [Category.{v'} J₁] {D : Type u} [Category.{v} D]
    {F G : J₁ ⥤ D} (h : F = G) (x : J₁) :
    (eqToHom h : F ⟶ G).app x = eqToHom (CategoryTheory.Functor.congr_obj h x) := by
  subst h; rfl

private lemma whiskerLeft_eqToHom_app {J₁ : Type u'} [Category.{v'} J₁]
    {J₂ : Type u''} [Category.{v''} J₂] {D : Type u} [Category.{v} D]
    (H : J₁ ⥤ J₂) {F G : J₂ ⥤ D} (h : F = G) (x : J₁) :
    (CategoryTheory.Functor.whiskerLeft H (eqToHom h : F ⟶ G)).app x =
      eqToHom (CategoryTheory.Functor.congr_obj h (H.obj x)) := by
  subst h; rfl

private lemma whiskerLeft_eq_app {J₁ : Type u'} [Category.{v'} J₁]
    {J₂ : Type u''} [Category.{v''} J₂] {D : Type u} [Category.{v} D]
    {H₁ H₂ : J₁ ⥤ J₂} (hH : H₁ = H₂) {G K : J₂ ⥤ D} (α : G ⟶ K) (x : J₁) :
    (CategoryTheory.Functor.whiskerLeft H₁ α).app x =
      eqToHom (by rw [hH]) ≫ (CategoryTheory.Functor.whiskerLeft H₂ α).app x ≫
        eqToHom (by rw [hH]) := by
  subst hH; simp

private lemma eqToHom_cancel_id_comp {D : Type u} [Category.{v} D]
    {a b c d e : D} (h₁ : a = b) (h₂ : b = a) (f : a ⟶ c)
    (h₃ : c = d) (h₄ : d = e) (h₅ : c = e) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ = f ≫ eqToHom h₅ := by
  subst h₁ h₃ h₄; simp

private lemma eqToHom_cancel_comp_id {D : Type u} [Category.{v} D]
    {a b c d : D} (f : a ⟶ b) (h₁ : b = c) (h₂ : c = d) (h₃ : b = d) :
    f ≫ eqToHom h₁ ≫ eqToHom h₂ = f ≫ eqToHom h₃ := by
  subst h₁ h₂; simp

private lemma eqToHom_cancel_assoc {D : Type u} [Category.{v} D]
    {a b c₁ c₂ d₁ d₂ d₃ d₄ d₅ : D} (u : a ⟶ b) (v : b ⟶ c₁) (w : c₁ ⟶ d₁)
    (hc₁ : c₁ = c₂) (hc₂ : c₂ = c₁) (hd₁ : d₁ = d₂) (hd₂ : d₂ = d₅)
    (hd₃ : d₁ = d₃) (hd₄ : d₃ = d₄) (hd₅ : d₄ = d₅) :
    (u ≫ v ≫ eqToHom hc₁) ≫ (eqToHom hc₂ ≫ w ≫ eqToHom hd₁) ≫ eqToHom hd₂ =
      (u ≫ (v ≫ w ≫ eqToHom hd₃) ≫ eqToHom hd₄) ≫ eqToHom hd₅ := by
  subst hc₁ hd₁ hd₂ hd₃ hd₄; simp

private lemma id_comp_fiber {C : Type u} [Category.{v} C] {X Y : PosetalDiagram.{w} C}
    (f : X ⟶ Y) :
    (𝟙 X ≫ f).fiber = f.fiber ≫ eqToHom (by rw [comp_base, id_base, Category.id_comp]) := by
  apply CategoryTheory.NatTrans.ext; funext x
  dsimp only [comp_fiber, id_fiber, id_base, CategoryTheory.NatTrans.comp_app]
  rw [functor_eqToHom_app, functor_eqToHom_app, functor_eqToHom_app,
    whiskerLeft_eq_app (by rw [CategoryTheory.Functor.map_id, intervalMapFunctor_id] :
      intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map (𝟙 X.shape)) = 𝟭 _)]
  exact eqToHom_cancel_id_comp _ _ (f.fiber.app x) _ _ _

private lemma comp_id_fiber {C : Type u} [Category.{v} C] {X Y : PosetalDiagram.{w} C}
    (f : X ⟶ Y) :
    (f ≫ 𝟙 Y).fiber = f.fiber ≫ eqToHom (by rw [comp_base, id_base, Category.comp_id]) := by
  apply CategoryTheory.NatTrans.ext; funext x
  dsimp only [comp_fiber, id_fiber, id_base, CategoryTheory.NatTrans.comp_app]
  rw [whiskerLeft_eqToHom_app, functor_eqToHom_app, functor_eqToHom_app]
  exact eqToHom_cancel_comp_id (f.fiber.app x) _ _ _

private lemma assoc_fiber {C : Type u} [Category.{v} C] {W X Y Z : PosetalDiagram.{w} C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    ((f ≫ g) ≫ h).fiber =
      (f ≫ g ≫ h).fiber ≫ eqToHom (by simp only [comp_base, Category.assoc]) := by
  apply CategoryTheory.NatTrans.ext; funext x
  dsimp only [comp_fiber, comp_base, CategoryTheory.NatTrans.comp_app]
  rw [functor_eqToHom_app, functor_eqToHom_app, functor_eqToHom_app, functor_eqToHom_app,
    whiskerLeft_eq_app (by rw [CategoryTheory.Functor.map_comp, intervalMapFunctor_comp] :
      intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map (f.base ≫ g.base)) =
        intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map f.base) ⋙
          intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g.base))]
  rw [CategoryTheory.Functor.whiskerLeft_comp, CategoryTheory.Functor.whiskerLeft_comp,
    CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.comp_app, whiskerLeft_eqToHom_app]
  exact eqToHom_cancel_assoc (f.fiber.app x) _ _ _ _ _ _ _ _ _

noncomputable instance instCategory (C : Type u) [Category.{v} C] :
    Category (PosetalDiagram.{w} C) where
  toCategoryStruct := instCategoryStruct C
  id_comp {X Y} f := by exact hom_ext (Category.id_comp f.base) (id_comp_fiber f)
  comp_id {X Y} f := by exact hom_ext (Category.comp_id f.base) (comp_id_fiber f)
  assoc {W X Y Z} f g h := by
    exact hom_ext (Category.assoc f.base g.base h.base) (assoc_fiber f g h)

end PosetalDiagram

/-- View a functor `[P] ⥤ C` as a fiber object of `labelledIntervalBun C` over `op P`. -/
@[expose] noncomputable def toBunFiber {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    (F : (intervalPoset.{w} P : Type w) ⥤ C) :
    ((labelledIntervalBun.{w} C).obj (Opposite.op P) : Type (max w u v)) :=
  F

private noncomputable def fromBunFiber {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    (F : ((labelledIntervalBun.{w} C).obj (Opposite.op P) : Type (max w u v))) :
    (intervalPoset.{w} P : Type w) ⥤ C :=
  F

/-- Package a base map `b : P ⟶ Q` and relabelling `φ` as a morphism in `LabelledInterval C`. -/
@[expose] noncomputable def toBunHom {C : Type u} [Category.{v} C] {P Q : FinPartOrd.{w}}
    {F : (intervalPoset.{w} P : Type w) ⥤ C} {G : (intervalPoset.{w} Q : Type w) ⥤ C}
    (b : P ⟶ Q) (φ : F ⟶ intervalMapFunctor b ⋙ G) :
    (⟨P, toBunFiber F⟩ : LabelledInterval.{w} C) ⟶ ⟨Q, toBunFiber G⟩ :=
  { base := b, fiber := φ }

private noncomputable def fromBunNat {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {F G : ((labelledIntervalBun.{w} C).obj (Opposite.op P) : Type (max w u v))}
    (α : F ⟶ G) : fromBunFiber F ⟶ fromBunFiber G :=
  α

private lemma fromBunNat_inj {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {F G : ((labelledIntervalBun.{w} C).obj (Opposite.op P) : Type (max w u v))}
    {α β : F ⟶ G} (h : fromBunNat α = fromBunNat β) : α = β :=
  h

private lemma fromBunNat_comp {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {F G H : ((labelledIntervalBun.{w} C).obj (Opposite.op P) : Type (max w u v))}
    (α : F ⟶ G) (β : G ⟶ H) :
    fromBunNat (α ≫ β) = fromBunNat α ≫ fromBunNat β :=
  rfl

private lemma fromBunNat_eqToHom {C : Type u} [Category.{v} C] {P : FinPartOrd.{w}}
    {F G : ((labelledIntervalBun.{w} C).obj (Opposite.op P) : Type (max w u v))}
    (h : F = G) :
    fromBunNat (eqToHom h : F ⟶ G) = eqToHom (congrArg fromBunFiber h) := by
  subst h; rfl

private lemma fromBunNat_map {C : Type u} [Category.{v} C] {P Q : FinPartOrd.{w}} (b : P ⟶ Q)
    {F G : ((labelledIntervalBun.{w} C).obj (Opposite.op Q) : Type (max w u v))}
    (β : F ⟶ G) (x : intervalPoset.{w} P) :
    (fromBunNat (((labelledIntervalBun.{w} C).map b.op).toFunctor.map β)).app x =
      (fromBunNat β).app ((intervalMapFunctor b).obj x) :=
  rfl

private noncomputable def liHomApp {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} (f : X ⟶ Y) (x : intervalPoset.{w} X.base) :
    (fromBunFiber X.fiber).obj x ⟶
      (fromBunFiber Y.fiber).obj ((intervalMapFunctor f.base).obj x) :=
  (fromBunNat f.fiber).app x

private lemma liHom_ext_app {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} {f g : X ⟶ Y} (hb : f.base = g.base)
    (hf : ∀ x : intervalPoset.{w} X.base,
      liHomApp f x = liHomApp g x ≫ eqToHom (by rw [hb])) :
    f = g := by
  refine IndexedBundle.hom_ext hb
    (fromBunNat_inj (CategoryTheory.NatTrans.ext (funext fun x ↦ ?_)))
  rw [fromBunNat_comp, fromBunNat_eqToHom, CategoryTheory.NatTrans.comp_app,
    PosetalDiagram.functor_eqToHom_app]
  exact hf x

private lemma liHomApp_toBunHom {C : Type u} [Category.{v} C] {P Q : FinPartOrd.{w}}
    {F : (intervalPoset.{w} P : Type w) ⥤ C} {G : (intervalPoset.{w} Q : Type w) ⥤ C}
    (b : P ⟶ Q) (φ : F ⟶ intervalMapFunctor b ⋙ G) (x : intervalPoset.{w} P) :
    liHomApp (toBunHom b φ) x = φ.app x :=
  rfl

private lemma liHomApp_id {C : Type u} [Category.{v} C] (X : LabelledInterval.{w} C)
    (x : intervalPoset.{w} X.base) :
    liHomApp (𝟙 X) x = eqToHom (by rw [IndexedBundle.id_base, intervalMapFunctor_id]; rfl) := by
  dsimp only [liHomApp]
  rw [IndexedBundle.id_fiber, fromBunNat_eqToHom, PosetalDiagram.functor_eqToHom_app]
  rfl

private lemma liHomApp_comp {C : Type u} [Category.{v} C]
    {X Y Z : LabelledInterval.{w} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : intervalPoset.{w} X.base) :
    liHomApp (f ≫ g) x =
      liHomApp f x ≫ liHomApp g ((intervalMapFunctor f.base).obj x) ≫
        eqToHom (by rw [IndexedBundle.comp_base, intervalMapFunctor_comp]; rfl) := by
  dsimp only [liHomApp]
  rw [IndexedBundle.comp_fiber, fromBunNat_comp, fromBunNat_comp,
    CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.comp_app,
    fromBunNat_map, fromBunNat_eqToHom, PosetalDiagram.functor_eqToHom_app]
  rfl

private lemma toBunHom_comp_app {C : Type u} [Category.{v} C] {P Q R : FinPartOrd.{w}}
    {F : (intervalPoset.{w} P : Type w) ⥤ C}
    {G : (intervalPoset.{w} Q : Type w) ⥤ C}
    {H : (intervalPoset.{w} R : Type w) ⥤ C}
    (b₁ : P ⟶ Q) (φ₁ : F ⟶ intervalMapFunctor b₁ ⋙ G)
    (b₂ : Q ⟶ R) (φ₂ : G ⟶ intervalMapFunctor b₂ ⋙ H)
    {b₃ : P ⟶ R} (φ₃ : F ⟶ intervalMapFunctor b₃ ⋙ H)
    (hb : b₃ = b₁ ≫ b₂)
    (hφ : ∀ x, φ₃.app x = φ₁.app x ≫ φ₂.app ((intervalMapFunctor b₁).obj x) ≫
      eqToHom (by rw [hb, intervalMapFunctor_comp]; rfl)) :
    toBunHom b₃ φ₃ = toBunHom b₁ φ₁ ≫ toBunHom b₂ φ₂ := by
  refine liHom_ext_app hb fun x ↦ ?_
  erw [liHomApp_toBunHom, liHomApp_comp, liHomApp_toBunHom, liHomApp_toBunHom]
  erw [Category.assoc, Category.assoc, CategoryTheory.eqToHom_trans]
  exact hφ x

private lemma liHomApp_eq {C : Type u} [Category.{v} C]
    {X Y : LabelledInterval.{w} C} {f g : X ⟶ Y} (h : f = g)
    (x : intervalPoset.{w} X.base) :
    liHomApp f x = liHomApp g x ≫ eqToHom (by rw [congrArg IndexedBundle.Hom.base h]) := by
  subst h; simp only [CategoryTheory.eqToHom_refl, Category.comp_id]

/-- Faithful inclusion `P(C) ⥤ L(C)` of posetal diagrams into labelled intervals. -/
@[expose] noncomputable def posetalToLabelled (C : Type u) [Category.{v} C] :
    PosetalDiagram.{w} C ⥤ LabelledInterval.{w} C where
  obj X := ⟨(forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj X.shape, toBunFiber X.fiber⟩
  map f := toBunHom ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map f.base) f.fiber
  map_id X := by
    refine liHom_ext_app (by simp [toBunHom]) fun x ↦ ?_
    rw [liHomApp_toBunHom, liHomApp_id]
    change ((𝟙 X : X ⟶ X).fiber).app x = _
    rw [PosetalDiagram.id_fiber, PosetalDiagram.functor_eqToHom_app, CategoryTheory.eqToHom_trans]
    rfl
  map_comp {X Y Z} f g := by
    refine toBunHom_comp_app _ _ _ _ _ (by simp) fun x ↦ ?_
    change ((f ≫ g).fiber).app x = _
    rw [PosetalDiagram.comp_fiber]
    dsimp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app]
    rw [PosetalDiagram.functor_eqToHom_app]

@[simp] lemma posetalToLabelled_obj_base {C : Type u} [Category.{v} C]
    (X : PosetalDiagram.{w} C) :
    ((posetalToLabelled.{w} C).obj X).base =
      (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj X.shape := rfl
@[simp] lemma posetalToLabelled_obj_fiber {C : Type u} [Category.{v} C]
    (X : PosetalDiagram.{w} C) : ((posetalToLabelled.{w} C).obj X).fiber = X.fiber := rfl
@[simp] lemma posetalToLabelled_map_base {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C} (f : X ⟶ Y) :
    ((posetalToLabelled.{w} C).map f).base =
      (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map f.base := rfl
@[simp] lemma posetalToLabelled_map_fiber {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C} (f : X ⟶ Y) :
    ((posetalToLabelled.{w} C).map f).fiber = f.fiber := rfl

private lemma distribLattice_eq_of_partialOrder {α : Type w}
    (d₁ d₂ : DistribLattice α) (hp : d₁.toPartialOrder = d₂.toPartialOrder) : d₁ = d₂ := by
  have hlat : d₁.toLattice = d₂.toLattice := Lattice.ext fun x y ↦ by
    change @LE.le α d₁.toPartialOrder.toLE x y ↔ @LE.le α d₂.toPartialOrder.toLE x y; rw [hp]
  cases d₁; cases d₂; cases hlat; rfl

private lemma forget₂_finBddDistLat_obj_inj : ∀ {A B : FinBddDistLat.{w}},
    (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj A =
      (forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj B → A = B
  | @FinBddDistLat.mk (@BddDistLat.mk (@DistLat.mk α d₁) A_bo) A_fin,
    @FinBddDistLat.mk (@BddDistLat.mk (@DistLat.mk β d₂) B_bo) B_fin, h => by
      have hpart : @PartOrd.of α d₁.toPartialOrder = @PartOrd.of β d₂.toPartialOrder :=
        congrArg FinPartOrd.toPartOrd h
      injection hpart with hcar hpo
      subst hcar
      have hd : d₁ = d₂ := distribLattice_eq_of_partialOrder d₁ d₂ (eq_of_heq hpo)
      subst hd
      let _ : DistribLattice α := d₁
      cases Subsingleton.elim A_bo B_bo
      cases Subsingleton.elim A_fin B_fin
      rfl

/-- `posetalToLabelled C` is injective on objects. -/
theorem posetalToLabelled_obj_inj {C : Type u} [Category.{v} C] {X Y : PosetalDiagram.{w} C}
    (h : (posetalToLabelled.{w} C).obj X = (posetalToLabelled.{w} C).obj Y) : X = Y := by
  rcases X with ⟨S₁, F₁, L₁⟩; rcases Y with ⟨S₂, F₂, L₂⟩
  have hS : S₁ = S₂ := forget₂_finBddDistLat_obj_inj (congrArg IndexedBundle.base h)
  subst hS; dsimp only [posetalToLabelled] at h; injection h with _ hF; subst hF; rfl

/-- `posetalToLabelled C` is injective on morphisms. -/
theorem posetalToLabelled_map_injective {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C} {f g : X ⟶ Y}
    (h : (posetalToLabelled.{w} C).map f = (posetalToLabelled.{w} C).map g) : f = g := by
  have hb : f.base = g.base := by
    ext x; exact ConcreteCategory.congr_hom (congrArg IndexedBundle.Hom.base h) x
  refine PosetalDiagram.hom_ext hb ?_
  apply CategoryTheory.NatTrans.ext
  funext x
  have happ : f.fiber.app x =
      g.fiber.app x ≫ eqToHom (by
        change Y.fiber.obj ((intervalMapFunctor _).obj x) =
          Y.fiber.obj ((intervalMapFunctor _).obj x)
        rw [hb]) :=
    liHomApp_eq h x
  change f.fiber.app x = (g.fiber ≫ eqToHom _).app x
  dsimp only [CategoryTheory.NatTrans.comp_app]
  rw [PosetalDiagram.functor_eqToHom_app]
  exact happ

instance posetalToLabelled_faithful (C : Type u) [Category.{v} C] :
    (posetalToLabelled.{w} C).Faithful where
  map_injective := posetalToLabelled_map_injective

/-- Underlying shape forgetful functor `PosetalDiagram C ⥤ FinBddDistLat`. -/
@[expose] noncomputable def posetalShapeForget (C : Type u) [Category.{v} C] :
    PosetalDiagram.{w} C ⥤ FinBddDistLat.{w} where
  obj X := X.shape
  map f := f.base

@[simp] lemma posetalShapeForget_obj {C : Type u} [Category.{v} C] (X : PosetalDiagram.{w} C) :
    (posetalShapeForget.{w} C).obj X = X.shape := rfl
@[simp] lemma posetalShapeForget_map {C : Type u} [Category.{v} C]
    {X Y : PosetalDiagram.{w} C} (f : X ⟶ Y) :
    (posetalShapeForget.{w} C).map f = f.base := rfl

lemma posetalToLabelled_comp_shapeForget (C : Type u) [Category.{v} C] :
    posetalToLabelled.{w} C ⋙ shapeForget.{w} C =
      posetalShapeForget.{w} C ⋙ forget₂ FinBddDistLat.{w} FinPartOrd.{w} :=
  rfl

end PosetalDiagramCategory

section LatticeIntervals

namespace Interval

/-- For any lattice `P`, `[P]` is a meet-semilattice with
`[a, a'] ⊓ [b, b'] = [a ⊓ b, a' ⊔ b']` (`lemma:intervalmeetsemilat`). -/
instance instSemilatticeInf {P : Type w} [Lattice P] : SemilatticeInf (Interval P) where
  inf x y := ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd, le_trans inf_le_left (le_trans x.le le_sup_left)⟩
  inf_le_left _ _ := le_iff.mpr ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := le_iff.mpr ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ hxy hxz := le_iff.mpr ⟨le_inf hxy.1 hxz.1, sup_le hxy.2 hxz.2⟩

@[simp] lemma inf_fst {P : Type w} [Lattice P] (x y : Interval P) :
    (x ⊓ y).fst = x.fst ⊓ y.fst := rfl

@[simp] lemma inf_snd {P : Type w} [Lattice P] (x y : Interval P) :
    (x ⊓ y).snd = x.snd ⊔ y.snd := rfl

/-- In a lattice `P`, an interval `z` is the join of `[a, a']` and `[b, b']` if and only if
`z.fst = a ⊔ b` and `z.snd = a' ⊓ b'` (`lemma:intervaljoinexist`). -/
lemma isLUB_pair_iff {P : Type w} [Lattice P] (x y z : Interval P) :
    IsLUB ({x, y} : Set (Interval P)) z ↔ z.fst = x.fst ⊔ y.fst ∧ z.snd = x.snd ⊓ y.snd := by
  constructor
  · intro hz
    have hxz : x ≤ z := hz.1 (by simp); have hyz : y ≤ z := hz.1 (by simp)
    have hle : x.fst ⊔ y.fst ≤ x.snd ⊓ y.snd :=
      le_trans (sup_le hxz.1 hyz.1) (le_trans z.le (le_inf hxz.2 hyz.2))
    let w : Interval P := ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd, hle⟩
    have hw : z ≤ w := hz.2 fun u hu ↦ by
      rcases hu with rfl | rfl
      · exact le_iff.mpr ⟨le_sup_left, inf_le_left⟩
      · exact le_iff.mpr ⟨le_sup_right, inf_le_right⟩
    exact ⟨le_antisymm hw.1 (sup_le hxz.1 hyz.1), le_antisymm (le_inf hxz.2 hyz.2) hw.2⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · rcases hu with rfl | rfl
      · exact le_iff.mpr ⟨h₁ ▸ le_sup_left, h₂ ▸ inf_le_left⟩
      · exact le_iff.mpr ⟨h₁ ▸ le_sup_right, h₂ ▸ inf_le_right⟩
    · have hxw : x ≤ w := hw (by simp); have hyw : y ≤ w := hw (by simp)
      exact le_iff.mpr ⟨h₁ ▸ sup_le hxw.1 hyw.1, h₂ ▸ le_inf hxw.2 hyw.2⟩

/-- In a lattice `P`, the join of `[a, a']` and `[b, b']` exists in `[P]` if and only if
`a ⊔ b ≤ a' ⊓ b'` (`lemma:intervaljoinexist`). -/
lemma exists_isLUB_pair_iff {P : Type w} [Lattice P] (x y : Interval P) :
    (∃ z : Interval P, IsLUB ({x, y} : Set (Interval P)) z) ↔ x.fst ⊔ y.fst ≤ x.snd ⊓ y.snd := by
  constructor
  · rintro ⟨z, hz⟩; obtain ⟨h₁, h₂⟩ := (isLUB_pair_iff x y z).mp hz; exact h₁ ▸ h₂ ▸ z.le
  · intro hle; exact ⟨⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd, hle⟩, (isLUB_pair_iff x y _).mpr ⟨rfl, rfl⟩⟩

/-- In `[P]` for a lattice `P`, a cospan `a ⟶ x ⟵ b` is atomic if and only if `x` is the join
`[a.fst ⊔ b.fst, a.snd ⊓ b.snd]` (`prop:latatomiciffjoin`). -/
lemma isAtomicCospan_iff {P : Type w} [Lattice P] {a x b : Interval P}
    (f : a ⟶ x) (f' : b ⟶ x) :
    IsAtomicCospan f f' ↔ x.fst = a.fst ⊔ b.fst ∧ x.snd = a.snd ⊓ b.snd := by
  constructor
  · intro hatom
    have hax : a ≤ x := leOfHom f; have hbx : b ≤ x := leOfHom f'
    have hle : a.fst ⊔ b.fst ≤ a.snd ⊓ b.snd :=
      le_trans (sup_le hax.1 hbx.1) (le_trans x.le (le_inf hax.2 hbx.2))
    let y : Interval P := ⟨a.fst ⊔ b.fst, a.snd ⊓ b.snd, hle⟩
    have hyx : y ≤ x := le_iff.mpr ⟨sup_le hax.1 hbx.1, le_inf hax.2 hbx.2⟩
    have := hatom (homOfLE (le_iff.mpr ⟨le_sup_left, inf_le_left⟩ : a ≤ y))
      (homOfLE (le_iff.mpr ⟨le_sup_right, inf_le_right⟩ : b ≤ y))
      (homOfLE hyx) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have hxy : x ≤ y := leOfHom (inv (homOfLE hyx))
    exact ⟨le_antisymm hxy.1 (sup_le hax.1 hbx.1), le_antisymm (le_inf hax.2 hbx.2) hxy.2⟩
  · rintro ⟨h₁, h₂⟩ y g g' h _ _
    have hxy : x ≤ y := le_iff.mpr
      ⟨h₁ ▸ sup_le (leOfHom g).1 (leOfHom g').1, h₂ ▸ le_inf (leOfHom g).2 (leOfHom g').2⟩
    exact ⟨⟨homOfLE hxy, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- In `[P]` for a lattice `P`, a cospan `a ⟶ x ⟵ b` is atomic if and only if `x` is the least
upper bound of `{a, b}`. -/
lemma isAtomicCospan_iff_isLUB {P : Type w} [Lattice P] {a x b : Interval P}
    (f : a ⟶ x) (f' : b ⟶ x) : IsAtomicCospan f f' ↔ IsLUB ({a, b} : Set (Interval P)) x :=
  (isAtomicCospan_iff f f').trans (isLUB_pair_iff a b x).symm

/-- In any meet-semilattice `Q`, a square `p → a → x ← b ← p` is a pullback square if and only
if `p = a ⊓ b`. -/
lemma isPullback_iff_eq_inf {Q : Type u'} [SemilatticeInf Q]
    {p a x b : Q} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ x} {f' : b ⟶ x} :
    IsPullback fst snd f f' ↔ p = a ⊓ b := by
  rw [isPullback_iff_isGLB]
  refine ⟨fun h ↦ le_antisymm (le_inf (h.1 (by simp)) (h.1 (by simp)))
    (h.2 fun q hq ↦ by rcases hq with rfl | rfl <;> simp [inf_le_left, inf_le_right]),
    fun h ↦ h ▸ ⟨fun q hq ↦ by rcases hq with rfl | rfl <;> simp [inf_le_left, inf_le_right],
      fun q hq ↦ le_inf (hq (by simp)) (hq (by simp))⟩⟩

end Interval

/-- The functor `[g] : Interval P ⥤ Interval Q` induced by `g : LatticeHom P Q`. -/
@[expose] def latticeIntervalMap {P Q : Type w} [Lattice P] [Lattice Q]
    (g : LatticeHom P Q) : Interval P ⥤ Interval Q :=
  (Interval.map (OrderHom.ofClass g)).monotone.functor

@[simp] lemma latticeIntervalMap_obj {P Q : Type w} [Lattice P] [Lattice Q]
    (g : LatticeHom P Q) (x : Interval P) :
    (latticeIntervalMap g).obj x = Interval.map (OrderHom.ofClass g) x := rfl

/-- A lattice homomorphism `g : LatticeHom P Q` induces `[g] : [P] ⥤ [Q]` preserving atomic
cospans (`cor:lathompreservesatomiccospans`). -/
theorem latticeHom_map_isAtomicCospan {P Q : Type w} [Lattice P] [Lattice Q]
    (g : LatticeHom P Q) {a x b : Interval P} {f : a ⟶ x} {f' : b ⟶ x}
    (hf : IsAtomicCospan f f') :
    IsAtomicCospan ((latticeIntervalMap g).map f) ((latticeIntervalMap g).map f') := by
  rw [Interval.isAtomicCospan_iff] at hf ⊢; exact ⟨by simp [hf.1], by simp [hf.2]⟩

/-- A lattice homomorphism `g : LatticeHom P Q` induces `[g] : [P] ⥤ [Q]` preserving all pullbacks
(and in particular pullbacks of atomic cospans) (`cor:lathompreservesatomiccospans`). -/
theorem latticeHom_map_isPullback {P Q : Type w} [Lattice P] [Lattice Q]
    (g : LatticeHom P Q) {p a x b : Interval P}
    {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ x} {f' : b ⟶ x} (hpb : IsPullback fst snd f f') :
    IsPullback ((latticeIntervalMap g).map fst) ((latticeIntervalMap g).map snd)
      ((latticeIntervalMap g).map f) ((latticeIntervalMap g).map f') := by
  rw [Interval.isPullback_iff_eq_inf] at hpb ⊢; subst hpb; ext <;> simp

/-- For `g : P ⟶ Q` in `FinBddDistLat`, `intervalMapFunctor ((forget₂ _ _).map g)` preserves
atomic cospans. -/
theorem finBddDistLat_map_isAtomicCospan {P Q : FinBddDistLat.{w}} (g : P ⟶ Q)
    {a x b : (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj P) : Type w)}
    {f : a ⟶ x} {f' : b ⟶ x} (hf : IsAtomicCospan f f') :
    IsAtomicCospan
      ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)).map f)
      ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)).map f') := by
  have hf' := (@Interval.isAtomicCospan_iff P _ a x b f f').mp hf
  intro y g₁ g₂ _ _ _
  have hxy :
      (intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)).obj x ≤ y :=
    Interval.le_iff.mpr
      ⟨by change g x.fst ≤ y.fst; rw [hf'.1, map_sup]
          exact @sup_le Q _ _ _ _ (leOfHom g₁).1 (leOfHom g₂).1,
       by change y.snd ≤ g x.snd; rw [hf'.2, map_inf]
          exact @le_inf Q _ _ _ _ (leOfHom g₁).2 (leOfHom g₂).2⟩
  exact ⟨⟨homOfLE hxy, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- For `g : P ⟶ Q` in `FinBddDistLat`, `intervalMapFunctor ((forget₂ _ _).map g)` preserves all
pullbacks. -/
theorem finBddDistLat_map_isPullback {P Q : FinBddDistLat.{w}} (g : P ⟶ Q)
    {p a x b : (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj P) : Type w)}
    {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ x} {f' : b ⟶ x} (hpb : IsPullback fst snd f f') :
    IsPullback
      ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)).map fst)
      ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)).map snd)
      ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)).map f)
      ((intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)).map f') := by
  have hpb' := (@Interval.isPullback_iff_eq_inf (Interval P) _ p a x b fst snd f f').mp hpb
  let F := intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)
  refine (@Interval.isPullback_iff_eq_inf (Interval Q) _ (F.obj p) (F.obj a) (F.obj x) (F.obj b)
    (F.map fst) (F.map snd) (F.map f) (F.map f')).mpr ?_
  apply Interval.ext
  · change g p.fst = g a.fst ⊓ g b.fst
    rw [← map_inf]; exact congrArg (fun z : Interval P ↦ g z.fst) hpb'
  · change g p.snd = g a.snd ⊔ g b.snd
    rw [← map_sup]; exact congrArg (fun z : Interval P ↦ g z.snd) hpb'

lemma isLocalFunctor_intervalMapFunctor_finBddDistLat {P Q : FinBddDistLat.{w}} (g : P ⟶ Q) :
    IsLocalFunctor (intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g)) :=
  fun _ hpb ↦ finBddDistLat_map_isPullback g hpb

lemma isLocalFunctor_whisker_finBddDistLat {C : Type u} [Category.{v} C]
    {P Q : FinBddDistLat.{w}} (g : P ⟶ Q)
    {Y : (intervalPoset.{w} ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).obj Q) : Type w) ⥤ C}
    (hY : IsLocalFunctor Y) :
    IsLocalFunctor
      (intervalMapFunctor ((forget₂ FinBddDistLat.{w} FinPartOrd.{w}).map g) ⋙ Y) :=
  IsLocalFunctor.comp_of_preserves (fun hf ↦ finBddDistLat_map_isAtomicCospan g hf)
    (isLocalFunctor_intervalMapFunctor_finBddDistLat g) hY

end LatticeIntervals

end Papers.arxiv_2305_11637
