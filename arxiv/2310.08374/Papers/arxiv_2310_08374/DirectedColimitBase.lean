module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.Doctrine
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Order.Directed

/-!
# Base Category of Directed Colimits of Doctrines

This module constructs the colimit base category `ColimCat D` (`ℂ_•`) of a directed diagram of
doctrines `D : I ⥤ Doctrine.{u, v, w}` (indexed by a directed preorder `I`), as part of
Proposition `prop:dir_colim` and Appendix A Proposition `prop:dir_colim_app` of Francesca Guffanti,
"Rich doctrines and Henkin's Theorem" (`arXiv:2310.08374v2`).

Specifically, we establish:

- `ColimCat D : Type (max uI u)` and `ColimHom D x y : Type (max uI v)` with the category instance
  `instCategoryColimCat D`, canonical constructors `colimObjMk` and `colimHomMk`, and representative
  characterizations.
- Explicit finite products in `ColimCat D` (`colimIsTerminal`, `instHasTerminalColimCat`,
  `colimTerminalIso`, `colimBinaryFanIsLimit`, `instHasBinaryProductsColimCat`,
  `instHasFiniteProductsColimCat`, `colimProdIso`).
- The colimit-injection base functors `directedColimitInjBase D i` and universal mediating base
  functors `directedColimitDescBase D R g hg`, together with their finite-product preservation
  instances.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits

universe uI u v w u' v' w' u'' v'' w''

section DiagramHelpers

/-- Transition morphism at a reflexive inequality is the identity doctrine morphism. -/
theorem dmap_refl {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w}) (i : I) :
    D.map (homOfLE (le_refl i)) = Doctrine.Hom.id (D.obj i) := by
  change D.map (𝟙 i) = 𝟙 (D.obj i)
  exact D.map_id i

/-- Transition morphisms compose along transitive inequalities. -/
theorem dmap_trans {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k : I} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    D.map (homOfLE (h₁.trans h₂)) =
      (D.map (homOfLE h₁)).comp (D.map (homOfLE h₂)) := by
  rw [← homOfLE_comp, D.map_comp]
  rfl

/-- Base-object action of a reflexive transition morphism. -/
theorem dmap_refl_obj {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    (i : I) (A : (D.obj i).C) :
    (D.map (homOfLE (le_refl i))).base.obj A = A := by
  rw [dmap_refl]
  rfl

/-- Base-object action of a composite transition morphism. -/
theorem dmap_trans_obj {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k : I} (h₁ : i ≤ j) (h₂ : j ≤ k) (A : (D.obj i).C) :
    (D.map (homOfLE (h₁.trans h₂))).base.obj A =
      (D.map (homOfLE h₂)).base.obj ((D.map (homOfLE h₁)).base.obj A) := by
  rw [dmap_trans]
  rfl

/-- Transporting an equality of base objects along a further transition `k ≤ m`. -/
theorem liftObjEq {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k m : I} {hik : i ≤ k} {hjk : j ≤ k} (hkm : k ≤ m)
    {A : (D.obj i).C} {B : (D.obj j).C}
    (e : (D.map (homOfLE hik)).base.obj A = (D.map (homOfLE hjk)).base.obj B) :
    (D.map (homOfLE (hik.trans hkm))).base.obj A =
      (D.map (homOfLE (hjk.trans hkm))).base.obj B := by
  rw [dmap_trans_obj D hik hkm, dmap_trans_obj D hjk hkm, e]

/-- Object equality induced by equality with the identity doctrine morphism. -/
theorem hom_eq_id_obj {P : Doctrine.{u, v, w}} {φ : Doctrine.Hom P P}
    (h : φ = Doctrine.Hom.id P) (A : P.C) :
    φ.base.obj A = A := by
  subst h
  rfl

/-- Object equality induced by equality with a composite doctrine morphism. -/
theorem hom_eq_comp_obj {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} {φ : Doctrine.Hom P Q} {ψ : Doctrine.Hom Q R}
    {χ : Doctrine.Hom P R} (h : χ = φ.comp ψ) (A : P.C) :
    χ.base.obj A = ψ.base.obj (φ.base.obj A) := by
  subst h
  rfl

/-- Morphism equality induced by equality with the identity doctrine morphism. -/
theorem hom_eq_id_map {P : Doctrine.{u, v, w}} {φ : Doctrine.Hom P P}
    (h : φ = Doctrine.Hom.id P) {A B : P.C} (f : A ⟶ B) :
    φ.base.map f =
      eqToHom (hom_eq_id_obj h A) ≫ f ≫ eqToHom (hom_eq_id_obj h B).symm := by
  subst h
  change f = 𝟙 A ≫ f ≫ 𝟙 B
  simp

/-- Morphism equality induced by equality with a composite doctrine morphism. -/
theorem hom_eq_comp_map {P : Doctrine.{u, v, w}} {Q : Doctrine.{u', v', w'}}
    {R : Doctrine.{u'', v'', w''}} {φ : Doctrine.Hom P Q} {ψ : Doctrine.Hom Q R}
    {χ : Doctrine.Hom P R} (h : χ = φ.comp ψ) {A B : P.C} (f : A ⟶ B) :
    χ.base.map f =
      eqToHom (hom_eq_comp_obj h A) ≫ ψ.base.map (φ.base.map f) ≫
        eqToHom (hom_eq_comp_obj h B).symm := by
  subst h
  change ψ.base.map (φ.base.map f) = 𝟙 _ ≫ ψ.base.map (φ.base.map f) ≫ 𝟙 _
  simp

/-- Transport a base morphism at stage `k` along `k ≤ m`, conjugating by `dmap_trans_obj`. -/
def colimLiftHom {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k m : I} {hik : i ≤ k} {hjk : j ≤ k} (hkm : k ≤ m)
    {A : (D.obj i).C} {B : (D.obj j).C}
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B) :
    (D.map (homOfLE (hik.trans hkm))).base.obj A ⟶
      (D.map (homOfLE (hjk.trans hkm))).base.obj B :=
  eqToHom (dmap_trans_obj D hik hkm A) ≫
    (D.map (homOfLE hkm)).base.map f ≫
    eqToHom (dmap_trans_obj D hjk hkm B).symm

/-- Definitional formula for `colimLiftHom`. -/
theorem colimLiftHom_def {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k m : I} {hik : i ≤ k} {hjk : j ≤ k} (hkm : k ≤ m)
    {A : (D.obj i).C} {B : (D.obj j).C}
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B) :
    colimLiftHom D hkm f =
      eqToHom (dmap_trans_obj D hik hkm A) ≫
        (D.map (homOfLE hkm)).base.map f ≫
        eqToHom (dmap_trans_obj D hjk hkm B).symm :=
  by rfl

/-- Lifting along `le_refl` is the identity on morphisms. -/
theorem colimLiftHom_refl {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k : I} {hik : i ≤ k} {hjk : j ≤ k}
    {A : (D.obj i).C} {B : (D.obj j).C}
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B) :
    colimLiftHom D (le_refl k) f = f := by
  rw [colimLiftHom_def, hom_eq_id_map (dmap_refl D k)]
  simp

/-- Successive lifts along `k ≤ m ≤ n` compose to a single lift along `k ≤ n`. -/
theorem colimLiftHom_trans {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j k m n : I} {hik : i ≤ k} {hjk : j ≤ k} (hkm : k ≤ m) (hmn : m ≤ n)
    {A : (D.obj i).C} {B : (D.obj j).C}
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B) :
    colimLiftHom D hmn (colimLiftHom D hkm f) = colimLiftHom D (hkm.trans hmn) f := by
  rw [colimLiftHom_def, colimLiftHom_def, colimLiftHom_def, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map, hom_eq_comp_map (dmap_trans D hkm hmn)]
  simp

/-- Lifting an identity morphism gives an identity morphism. -/
theorem colimLiftHom_id {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i k m : I} {hik : i ≤ k} (hkm : k ≤ m) (A : (D.obj i).C) :
    colimLiftHom D (hik := hik) (hjk := hik) hkm
        (𝟙 ((D.map (homOfLE hik)).base.obj A)) =
      𝟙 ((D.map (homOfLE (hik.trans hkm))).base.obj A) := by
  simp [colimLiftHom_def]

/-- Lifting preserves composition. -/
theorem colimLiftHom_comp {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i j l k m : I} {hik : i ≤ k} {hjk : j ≤ k} {hlk : l ≤ k} (hkm : k ≤ m)
    {A : (D.obj i).C} {B : (D.obj j).C} {C : (D.obj l).C}
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B)
    (g : (D.map (homOfLE hjk)).base.obj B ⟶ (D.map (homOfLE hlk)).base.obj C) :
    colimLiftHom D hkm (f ≫ g) = colimLiftHom D hkm f ≫ colimLiftHom D hkm g := by
  simp [colimLiftHom_def]

/-- Lifting commutes with conjugation by `eqToHom`. -/
theorem colimLiftHom_conj_eqToHom {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {i₁ i₂ j₁ j₂ k m : I}
    {hi₁ : i₁ ≤ k} {hi₂ : i₂ ≤ k} {hj₁ : j₁ ≤ k} {hj₂ : j₂ ≤ k} (hkm : k ≤ m)
    {A₁ : (D.obj i₁).C} {A₂ : (D.obj i₂).C}
    {B₁ : (D.obj j₁).C} {B₂ : (D.obj j₂).C}
    (eA : (D.map (homOfLE hi₁)).base.obj A₁ = (D.map (homOfLE hi₂)).base.obj A₂)
    (eB : (D.map (homOfLE hj₂)).base.obj B₂ = (D.map (homOfLE hj₁)).base.obj B₁)
    (f : (D.map (homOfLE hi₂)).base.obj A₂ ⟶ (D.map (homOfLE hj₂)).base.obj B₂) :
    colimLiftHom D hkm (eqToHom eA ≫ f ≫ eqToHom eB) =
      eqToHom (liftObjEq D hkm eA) ≫ colimLiftHom D hkm f ≫ eqToHom (liftObjEq D hkm eB) := by
  simp [colimLiftHom_def, eqToHom_map]

/-- Lifting an `eqToHom`-conjugated stage-`k` morphism along `k ≤ m` equals mapping by `D`. -/
theorem colimLiftHom_refl_conj {I : Type uI} [Preorder I] (D : I ⥤ Doctrine.{u, v, w})
    {k m : I} (hkm : k ≤ m) {A B : (D.obj k).C} (f : A ⟶ B) :
    colimLiftHom D (hik := le_refl k) (hjk := le_refl k) hkm
        (eqToHom (dmap_refl_obj D k A) ≫ f ≫ eqToHom (dmap_refl_obj D k B).symm) =
      (D.map (homOfLE hkm)).base.map f := by
  simp [colimLiftHom_def, eqToHom_map]

end DiagramHelpers

/-! ### Colimit base category `ColimCat D` -/

section ColimCatDef

variable {I : Type uI} [Preorder I] [IsDirectedOrder I] (D : I ⥤ Doctrine.{u, v, w})

private def colimObjRel (p q : Σ i : I, (D.obj i).C) : Prop :=
  ∃ (k : I) (hik : p.1 ≤ k) (hjk : q.1 ≤ k),
    (D.map (homOfLE hik)).base.obj p.2 = (D.map (homOfLE hjk)).base.obj q.2

private lemma colimObjRel_equiv : Equivalence (colimObjRel D) where
  refl p := ⟨p.1, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨k, hi, hj, h⟩ ↦ ⟨k, hj, hi, h.symm⟩
  trans := fun ⟨k₁, hi₁, hj₁, h₁⟩ ⟨k₂, hj₂, hl₂, h₂⟩ ↦ by
    obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge k₁ k₂
    refine ⟨m, hi₁.trans hm₁, hl₂.trans hm₂, ?_⟩
    rw [dmap_trans_obj D hi₁ hm₁, h₁, ← dmap_trans_obj D hj₁ hm₁,
      dmap_trans_obj D hj₂ hm₂, h₂, ← dmap_trans_obj D hl₂ hm₂]

private def colimObjSetoid : Setoid (Σ i : I, (D.obj i).C) :=
  ⟨colimObjRel D, colimObjRel_equiv D⟩

/-- The colimit base category `ℂ_•` of a directed diagram of doctrines `D : I ⥤ Doctrine`. -/
def ColimCat : Type (max uI u) :=
  Quotient (colimObjSetoid D)

/-- Canonical object constructor `[A_{(i)}] : ColimCat D` for `i : I` and `A : (D.obj i).C`. -/
def colimObjMk (i : I) (A : (D.obj i).C) : ColimCat D :=
  Quotient.mk (colimObjSetoid D) ⟨i, A⟩

/-- Chosen representative `(i, A)` of an object `x : ColimCat D`. -/
def colimObjRep (x : ColimCat D) : Σ i : I, (D.obj i).C :=
  Quotient.out (s := colimObjSetoid D) x

/-- The chosen representative `colimObjRep D x` represents `x`. -/
theorem colimObjRep_eq (x : ColimCat D) :
    colimObjMk D (colimObjRep D x).1 (colimObjRep D x).2 = x :=
  Quotient.out_eq (s := colimObjSetoid D) x

/-- Characterization of equality of object classes in `ColimCat D`. -/
theorem colimObjMk_eq_iff {i j : I} (A : (D.obj i).C) (B : (D.obj j).C) :
    colimObjMk D i A = colimObjMk D j B ↔
      ∃ (k : I) (hi : i ≤ k) (hj : j ≤ k),
        (D.map (homOfLE hi)).base.obj A = (D.map (homOfLE hj)).base.obj B :=
  Quotient.eq (r := colimObjSetoid D)

/-- Transition functors preserve object classes in `ColimCat D`. -/
@[simp] theorem colimObjMk_map_obj {i j : I} (h : i ≤ j) (A : (D.obj i).C) :
    colimObjMk D j ((D.map (homOfLE h)).base.obj A) = colimObjMk D i A :=
  (colimObjMk_eq_iff D _ _).mpr ⟨j, le_rfl, h, dmap_refl_obj D j _⟩

/-- Induction principle for objects of `ColimCat D`. -/
@[elab_as_elim] theorem colimObj_ind {P : ColimCat D → Prop}
    (h : ∀ (i : I) (A : (D.obj i).C), P (colimObjMk D i A)) (x : ColimCat D) : P x :=
  Quotient.inductionOn x fun ⟨i, A⟩ ↦ h i A

/-- Every object of `ColimCat D` is represented at some index `i : I`. -/
theorem colimObj_exists_rep (x : ColimCat D) :
    ∃ (i : I) (A : (D.obj i).C), colimObjMk D i A = x :=
  colimObj_ind D (fun i A ↦ ⟨i, A, rfl⟩) x

/-- Any two objects of `ColimCat D` have representatives at a common index `k : I`. -/
theorem colimObj_exists_common_rep₂ (x y : ColimCat D) :
    ∃ (k : I) (A B : (D.obj k).C), colimObjMk D k A = x ∧ colimObjMk D k B = y := by
  obtain ⟨i, A₀, rfl⟩ := colimObj_exists_rep D x
  obtain ⟨j, B₀, rfl⟩ := colimObj_exists_rep D y
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨k, (D.map (homOfLE hik)).base.obj A₀, (D.map (homOfLE hjk)).base.obj B₀,
    colimObjMk_map_obj D hik A₀, colimObjMk_map_obj D hjk B₀⟩

/-- Any three objects of `ColimCat D` have representatives at a common index `k : I`. -/
theorem colimObj_exists_common_rep₃ (x y z : ColimCat D) :
    ∃ (k : I) (A B C : (D.obj k).C),
      colimObjMk D k A = x ∧ colimObjMk D k B = y ∧ colimObjMk D k C = z := by
  obtain ⟨i, A₀, rfl⟩ := colimObj_exists_rep D x
  obtain ⟨j, B₀, rfl⟩ := colimObj_exists_rep D y
  obtain ⟨l, C₀, rfl⟩ := colimObj_exists_rep D z
  obtain ⟨k₀, hi₀, hj₀⟩ := exists_ge_ge i j
  obtain ⟨k, hk₀, hlk⟩ := exists_ge_ge k₀ l
  exact ⟨k, (D.map (homOfLE (hi₀.trans hk₀))).base.obj A₀,
    (D.map (homOfLE (hj₀.trans hk₀))).base.obj B₀,
    (D.map (homOfLE hlk)).base.obj C₀,
    colimObjMk_map_obj D _ A₀, colimObjMk_map_obj D _ B₀, colimObjMk_map_obj D _ C₀⟩

/-- Witness relating `colimObjRep D x` to any other representative `(i, A)` of `x`. -/
theorem colimObjRep_rel (x : ColimCat D) {i : I} {A : (D.obj i).C}
    (hx : colimObjMk D i A = x) :
    ∃ (l : I) (hl₁ : (colimObjRep D x).1 ≤ l) (hl₂ : i ≤ l),
      (D.map (homOfLE hl₁)).base.obj (colimObjRep D x).2 =
        (D.map (homOfLE hl₂)).base.obj A :=
  (colimObjMk_eq_iff D (colimObjRep D x).2 A).mp ((colimObjRep_eq D x).trans hx.symm)

/-! ### Morphisms and category structure on `ColimCat D` -/

/-- A morphism representative between the chosen object representatives of `x` and `y` at stage
`k : I`. -/
structure ColimHomRep (x y : ColimCat D) : Type (max uI v) where
  /-- The stage index `k : I` at which the representative morphism lives. -/
  k : I
  /-- Proof that `k` dominates the stage of `colimObjRep D x`. -/
  hx : (colimObjRep D x).1 ≤ k
  /-- Proof that `k` dominates the stage of `colimObjRep D y`. -/
  hy : (colimObjRep D y).1 ≤ k
  /-- The representative morphism at stage `k`. -/
  hom : (D.map (homOfLE hx)).base.obj (colimObjRep D x).2 ⟶
    (D.map (homOfLE hy)).base.obj (colimObjRep D y).2

/-- Equivalence relation on morphism representatives in `ColimCat D`. -/
def ColimHomRep.Rel {x y : ColimCat D} (r₁ r₂ : ColimHomRep D x y) : Prop :=
  ∃ (m : I) (hm₁ : r₁.k ≤ m) (hm₂ : r₂.k ≤ m),
    colimLiftHom D hm₁ r₁.hom = colimLiftHom D hm₂ r₂.hom

/-- Definitional characterization of `ColimHomRep.Rel`. -/
theorem ColimHomRep.rel_iff {x y : ColimCat D} (r₁ r₂ : ColimHomRep D x y) :
    ColimHomRep.Rel D r₁ r₂ ↔
      ∃ (m : I) (hm₁ : r₁.k ≤ m) (hm₂ : r₂.k ≤ m),
        colimLiftHom D hm₁ r₁.hom = colimLiftHom D hm₂ r₂.hom :=
  Iff.rfl

/-- `ColimHomRep.Rel` is an equivalence relation. -/
theorem ColimHomRep.rel_equiv (x y : ColimCat D) :
    Equivalence (ColimHomRep.Rel D (x := x) (y := y)) where
  refl r := ⟨r.k, le_rfl, le_rfl, by simp [colimLiftHom_refl]⟩
  symm := fun ⟨m, hm₁, hm₂, h⟩ ↦ ⟨m, hm₂, hm₁, h.symm⟩
  trans := fun ⟨m₁, hm₁, hm₂, h₁₂⟩ ⟨m₂, hn₂, hn₃, h₂₃⟩ ↦ by
    obtain ⟨p, hp₁, hp₂⟩ := exists_ge_ge m₁ m₂
    refine ⟨p, hm₁.trans hp₁, hn₃.trans hp₂, ?_⟩
    have h₁ := congrArg (colimLiftHom D hp₁) h₁₂
    have h₂ := congrArg (colimLiftHom D hp₂) h₂₃
    rw [colimLiftHom_trans, colimLiftHom_trans] at h₁ h₂
    exact h₁.trans h₂

private def colimHomSetoid (x y : ColimCat D) : Setoid (ColimHomRep D x y) :=
  ⟨ColimHomRep.Rel D, ColimHomRep.rel_equiv D x y⟩

/-- Morphism type `ColimHom D x y : Type (max uI v)` in `ColimCat D`. -/
def ColimHom (x y : ColimCat D) : Type (max uI v) :=
  Quotient (colimHomSetoid D x y)

/-- Canonical identity morphism representative at `(colimObjRep D x).1`. -/
def ColimHomRep.idRep (x : ColimCat D) : ColimHomRep D x x :=
  ⟨(colimObjRep D x).1, le_rfl, le_rfl, 𝟙 _⟩

/-- Stage of `ColimHomRep.idRep`. -/
@[simp] theorem ColimHomRep.idRep_k (x : ColimCat D) :
    (ColimHomRep.idRep D x).k = (colimObjRep D x).1 :=
  by rfl

/-- Lifting the identity representative along any `h : (ColimHomRep.idRep D x).k ≤ m` gives `𝟙`. -/
theorem ColimHomRep.liftHom_idRep {x : ColimCat D} {m : I}
    (h : (ColimHomRep.idRep D x).k ≤ m) :
    colimLiftHom D h (ColimHomRep.idRep D x).hom = 𝟙 _ := by
  dsimp only [ColimHomRep.idRep]
  exact colimLiftHom_id D h (colimObjRep D x).2

private def colimCompRep {x y z : ColimCat D}
    (r₁ : ColimHomRep D x y) (r₂ : ColimHomRep D y z) : ColimHomRep D x z :=
  let m := Classical.choose (exists_ge_ge r₁.k r₂.k)
  let hm := Classical.choose_spec (exists_ge_ge r₁.k r₂.k)
  ⟨m, r₁.hx.trans hm.1, r₂.hy.trans hm.2,
    colimLiftHom D hm.1 r₁.hom ≫ colimLiftHom D hm.2 r₂.hom⟩

private lemma colimCompRep_mk_eq {x y z : ColimCat D}
    (r₁ : ColimHomRep D x y) (r₂ : ColimHomRep D y z)
    {m : I} (hm₁ : r₁.k ≤ m) (hm₂ : r₂.k ≤ m) :
    ColimHomRep.Rel D (colimCompRep D r₁ r₂)
      ⟨m, r₁.hx.trans hm₁, r₂.hy.trans hm₂,
        colimLiftHom D hm₁ r₁.hom ≫ colimLiftHom D hm₂ r₂.hom⟩ := by
  let m₀ := Classical.choose (exists_ge_ge r₁.k r₂.k)
  have hm₀ := Classical.choose_spec (exists_ge_ge r₁.k r₂.k)
  obtain ⟨p, hp₀, hp⟩ := exists_ge_ge m₀ m
  refine ⟨p, hp₀, hp, ?_⟩
  change colimLiftHom D hp₀ (colimLiftHom D hm₀.1 r₁.hom ≫ colimLiftHom D hm₀.2 r₂.hom) =
    colimLiftHom D hp (colimLiftHom D hm₁ r₁.hom ≫ colimLiftHom D hm₂ r₂.hom)
  rw [colimLiftHom_comp, colimLiftHom_comp, colimLiftHom_trans, colimLiftHom_trans,
    colimLiftHom_trans, colimLiftHom_trans]

private lemma colimCompRep_respects {x y z : ColimCat D}
    {r₁ r₁' : ColimHomRep D x y} {r₂ r₂' : ColimHomRep D y z}
    (h₁ : ColimHomRep.Rel D r₁ r₁') (h₂ : ColimHomRep.Rel D r₂ r₂') :
    ColimHomRep.Rel D (colimCompRep D r₁ r₂) (colimCompRep D r₁' r₂') := by
  rcases h₁ with ⟨m₁, hm₁, hm₁', e₁⟩
  rcases h₂ with ⟨m₂, hm₂, hm₂', e₂⟩
  obtain ⟨m, hma, hmb⟩ := exists_ge_ge m₁ m₂
  have e₁' : colimLiftHom D (hm₁.trans hma) r₁.hom =
      colimLiftHom D (hm₁'.trans hma) r₁'.hom := by
    have h := congrArg (colimLiftHom D hma) e₁
    simpa only [colimLiftHom_trans] using h
  have e₂' : colimLiftHom D (hm₂.trans hmb) r₂.hom =
      colimLiftHom D (hm₂'.trans hmb) r₂'.hom := by
    have h := congrArg (colimLiftHom D hmb) e₂
    simpa only [colimLiftHom_trans] using h
  have heq :
      ColimHomRep.Rel D
        ⟨m, r₁.hx.trans (hm₁.trans hma), r₂.hy.trans (hm₂.trans hmb),
          colimLiftHom D (hm₁.trans hma) r₁.hom ≫ colimLiftHom D (hm₂.trans hmb) r₂.hom⟩
        ⟨m, r₁'.hx.trans (hm₁'.trans hma), r₂'.hy.trans (hm₂'.trans hmb),
          colimLiftHom D (hm₁'.trans hma) r₁'.hom ≫ colimLiftHom D (hm₂'.trans hmb) r₂'.hom⟩ :=
    ⟨m, le_rfl, le_rfl, by simp [colimLiftHom_refl, e₁', e₂']⟩
  have c₂ := colimCompRep_mk_eq D r₁ r₂ (hm₁.trans hma) (hm₂.trans hmb)
  have c₃ := colimCompRep_mk_eq D r₁' r₂' (hm₁'.trans hma) (hm₂'.trans hmb)
  exact (ColimHomRep.rel_equiv D x z).trans c₂
    ((ColimHomRep.rel_equiv D x z).trans heq ((ColimHomRep.rel_equiv D x z).symm c₃))

/-- Identity morphism in `ColimHom D x x`. -/
def colimHomId (x : ColimCat D) : ColimHom D x x :=
  Quotient.mk (colimHomSetoid D x x) (ColimHomRep.idRep D x)

/-- Composition of morphisms in `ColimHom`. -/
def colimHomComp {x y z : ColimCat D} : ColimHom D x y → ColimHom D y z → ColimHom D x z :=
  Quotient.lift₂
    (fun r₁ r₂ ↦ Quotient.mk (colimHomSetoid D x z) (colimCompRep D r₁ r₂))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (colimCompRep_respects D h₁ h₂))

/-- Left identity law for `colimHomComp`. -/
theorem colimHomId_comp {x y : ColimCat D} (f : ColimHom D x y) :
    colimHomComp D (colimHomId D x) f = f := by
  change Quotient (colimHomSetoid D x y) at f
  rcases Quotient.exists_rep f with ⟨r, rfl⟩
  dsimp only [colimHomComp, colimHomId]
  apply Quotient.sound
  have hx : (ColimHomRep.idRep D x).k ≤ r.k := le_of_eq_of_le (ColimHomRep.idRep_k D x) r.hx
  have hmk := colimCompRep_mk_eq D (ColimHomRep.idRep D x) r hx le_rfl
  refine (ColimHomRep.rel_equiv D x y).trans hmk ⟨r.k, le_rfl, le_rfl, ?_⟩
  rw [colimLiftHom_refl, colimLiftHom_refl, ColimHomRep.liftHom_idRep, Category.id_comp]

/-- Right identity law for `colimHomComp`. -/
theorem colimHomComp_id {x y : ColimCat D} (f : ColimHom D x y) :
    colimHomComp D f (colimHomId D y) = f := by
  change Quotient (colimHomSetoid D x y) at f
  rcases Quotient.exists_rep f with ⟨r, rfl⟩
  dsimp only [colimHomComp, colimHomId]
  apply Quotient.sound
  have hy : (ColimHomRep.idRep D y).k ≤ r.k := le_of_eq_of_le (ColimHomRep.idRep_k D y) r.hy
  have hmk := colimCompRep_mk_eq D r (ColimHomRep.idRep D y) le_rfl hy
  refine (ColimHomRep.rel_equiv D x y).trans hmk ⟨r.k, le_rfl, le_rfl, ?_⟩
  rw [colimLiftHom_refl, colimLiftHom_refl, ColimHomRep.liftHom_idRep, Category.comp_id]

/-- Associativity law for `colimHomComp`. -/
theorem colimHomComp_assoc {w x y z : ColimCat D}
    (f : ColimHom D w x) (g : ColimHom D x y) (h : ColimHom D y z) :
    colimHomComp D (colimHomComp D f g) h = colimHomComp D f (colimHomComp D g h) := by
  change Quotient (colimHomSetoid D w x) at f
  change Quotient (colimHomSetoid D x y) at g
  change Quotient (colimHomSetoid D y z) at h
  rcases Quotient.exists_rep f with ⟨r₁, rfl⟩
  rcases Quotient.exists_rep g with ⟨r₂, rfl⟩
  rcases Quotient.exists_rep h with ⟨r₃, rfl⟩
  dsimp only [colimHomComp]
  apply Quotient.sound
  obtain ⟨p, hp₁, hp₂, hp₃⟩ := directed_of₃ (· ≤ ·) r₁.k r₂.k r₃.k
  let r₁₂ : ColimHomRep D w y :=
    ⟨p, r₁.hx.trans hp₁, r₂.hy.trans hp₂,
      colimLiftHom D hp₁ r₁.hom ≫ colimLiftHom D hp₂ r₂.hom⟩
  let r₂₃ : ColimHomRep D x z :=
    ⟨p, r₂.hx.trans hp₂, r₃.hy.trans hp₃,
      colimLiftHom D hp₂ r₂.hom ≫ colimLiftHom D hp₃ r₃.hom⟩
  have ha :
      ColimHomRep.Rel D (colimCompRep D (colimCompRep D r₁ r₂) r₃)
        ⟨p, r₁.hx.trans hp₁, r₃.hy.trans hp₃,
          (colimLiftHom D hp₁ r₁.hom ≫ colimLiftHom D hp₂ r₂.hom) ≫
            colimLiftHom D hp₃ r₃.hom⟩ := by
    have h12 := colimCompRep_mk_eq D r₁ r₂ hp₁ hp₂
    have hcomp := colimCompRep_respects D h12 ((ColimHomRep.rel_equiv D y z).refl r₃)
    have hmk' := colimCompRep_mk_eq D r₁₂ r₃ le_rfl hp₃
    refine (ColimHomRep.rel_equiv D w z).trans hcomp
      ((ColimHomRep.rel_equiv D w z).trans hmk' ⟨p, le_rfl, le_rfl, ?_⟩)
    simp [r₁₂, colimLiftHom_refl]
  have hb :
      ColimHomRep.Rel D (colimCompRep D r₁ (colimCompRep D r₂ r₃))
        ⟨p, r₁.hx.trans hp₁, r₃.hy.trans hp₃,
          colimLiftHom D hp₁ r₁.hom ≫
            (colimLiftHom D hp₂ r₂.hom ≫ colimLiftHom D hp₃ r₃.hom)⟩ := by
    have h23 := colimCompRep_mk_eq D r₂ r₃ hp₂ hp₃
    have hcomp := colimCompRep_respects D ((ColimHomRep.rel_equiv D w x).refl r₁) h23
    have hmk' := colimCompRep_mk_eq D r₁ r₂₃ hp₁ le_rfl
    refine (ColimHomRep.rel_equiv D w z).trans hcomp
      ((ColimHomRep.rel_equiv D w z).trans hmk' ⟨p, le_rfl, le_rfl, ?_⟩)
    simp [r₂₃, colimLiftHom_refl]
  exact (ColimHomRep.rel_equiv D w z).trans ha
    ((ColimHomRep.rel_equiv D w z).trans ⟨p, le_rfl, le_rfl, by simp only [Category.assoc]⟩
      ((ColimHomRep.rel_equiv D w z).symm hb))

/-- Category structure on `ColimCat D`, with morphisms in `Type (max uI v)`. -/
instance instCategoryColimCat : Category.{max uI v} (ColimCat D) where
  Hom := ColimHom D
  id := colimHomId D
  comp := colimHomComp D
  id_comp := colimHomId_comp D
  comp_id := colimHomComp_id D
  assoc := colimHomComp_assoc D

/-- Quotient projection sending a `ColimHomRep D x y` to a morphism `x ⟶ y` in `ColimCat D`. -/
def ColimHomRep.mkHom {x y : ColimCat D} (r : ColimHomRep D x y) : x ⟶ y :=
  show ColimHom D x y from Quotient.mk (colimHomSetoid D x y) r

/-- Chosen representative in `ColimHomRep D x y` of a morphism `f : x ⟶ y`. -/
def ColimHomRep.out {x y : ColimCat D} (f : x ⟶ y) : ColimHomRep D x y :=
  Quotient.out (s := colimHomSetoid D x y) f

/-- `ColimHomRep.out D f` represents `f`. -/
theorem ColimHomRep.mkHom_out {x y : ColimCat D} (f : x ⟶ y) :
    ColimHomRep.mkHom D (ColimHomRep.out D f) = f :=
  Quotient.out_eq (s := colimHomSetoid D x y) f

/-- Characterization of equality of `ColimHomRep.mkHom` morphisms. -/
theorem ColimHomRep.mkHom_eq_iff {x y : ColimCat D} (r₁ r₂ : ColimHomRep D x y) :
    ColimHomRep.mkHom D r₁ = ColimHomRep.mkHom D r₂ ↔ ColimHomRep.Rel D r₁ r₂ :=
  Quotient.eq (r := colimHomSetoid D x y)

/-- `ColimHomRep.idRep D x` represents `𝟙 x`. -/
theorem ColimHomRep.mkHom_idRep (x : ColimCat D) :
    ColimHomRep.mkHom D (ColimHomRep.idRep D x) = 𝟙 x :=
  by rfl

/-- Composition of two `ColimHomRep.mkHom` morphisms at any common upper bound `m`. -/
theorem ColimHomRep.mkHom_comp {x y z : ColimCat D}
    (r₁ : ColimHomRep D x y) (r₂ : ColimHomRep D y z)
    {m : I} (hm₁ : r₁.k ≤ m) (hm₂ : r₂.k ≤ m) :
    ColimHomRep.mkHom D r₁ ≫ ColimHomRep.mkHom D r₂ =
      ColimHomRep.mkHom D
        ⟨m, r₁.hx.trans hm₁, r₂.hy.trans hm₂,
          colimLiftHom D hm₁ r₁.hom ≫ colimLiftHom D hm₂ r₂.hom⟩ :=
  Quotient.sound (colimCompRep_mk_eq D r₁ r₂ hm₁ hm₂)

private def colimHomOfRep {x y : ColimCat D} {i j k : I}
    {A : (D.obj i).C} {B : (D.obj j).C}
    (hx : colimObjMk D i A = x) (hy : colimObjMk D j B = y)
    (hik : i ≤ k) (hjk : j ≤ k)
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B) : x ⟶ y :=
  let h₁ := colimObjRep_rel D x hx
  let l₁ := Classical.choose h₁
  let hl₁ := Classical.choose_spec h₁
  let h₂ := colimObjRep_rel D y hy
  let l₂ := Classical.choose h₂
  let hl₂ := Classical.choose_spec h₂
  let m₀ := Classical.choose (exists_ge_ge l₁ l₂)
  let hm₀ := Classical.choose_spec (exists_ge_ge l₁ l₂)
  let m := Classical.choose (exists_ge_ge k m₀)
  let hm := Classical.choose_spec (exists_ge_ge k m₀)
  let hkm : k ≤ m := hm.1
  let hlm₁ : l₁ ≤ m := hm₀.1.trans hm.2
  let hlm₂ : l₂ ≤ m := hm₀.2.trans hm.2
  let eA : (D.map (homOfLE (hl₁.1.trans hlm₁))).base.obj (colimObjRep D x).2 =
      (D.map (homOfLE (hik.trans hkm))).base.obj A :=
    liftObjEq D hlm₁ hl₁.2.2
  let eB : (D.map (homOfLE (hl₂.1.trans hlm₂))).base.obj (colimObjRep D y).2 =
      (D.map (homOfLE (hjk.trans hkm))).base.obj B :=
    liftObjEq D hlm₂ hl₂.2.2
  ColimHomRep.mkHom D
    ⟨m, hl₁.1.trans hlm₁, hl₂.1.trans hlm₂,
      eqToHom eA ≫ colimLiftHom D hkm f ≫ eqToHom eB.symm⟩

private lemma colimHomOfRep_eq_mk_of {x y : ColimCat D} {i j k m : I}
    {A : (D.obj i).C} {B : (D.obj j).C}
    (hx : colimObjMk D i A = x) (hy : colimObjMk D j B = y)
    (hik : i ≤ k) (hjk : j ≤ k)
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B)
    (hkm : k ≤ m) (hxm : (colimObjRep D x).1 ≤ m) (hym : (colimObjRep D y).1 ≤ m)
    (eA : (D.map (homOfLE hxm)).base.obj (colimObjRep D x).2 =
      (D.map (homOfLE (hik.trans hkm))).base.obj A)
    (eB : (D.map (homOfLE hym)).base.obj (colimObjRep D y).2 =
      (D.map (homOfLE (hjk.trans hkm))).base.obj B) :
    colimHomOfRep D hx hy hik hjk f =
      ColimHomRep.mkHom D
        ⟨m, hxm, hym, eqToHom eA ≫ colimLiftHom D hkm f ≫ eqToHom eB.symm⟩ := by
  dsimp only [colimHomOfRep]
  rw [ColimHomRep.mkHom_eq_iff]
  set m' := Classical.choose (exists_ge_ge k (Classical.choose (exists_ge_ge _ _)))
  obtain ⟨p, hp₁, hp₂⟩ := exists_ge_ge m' m
  refine ⟨p, hp₁, hp₂, ?_⟩
  rw [colimLiftHom_conj_eqToHom, colimLiftHom_conj_eqToHom, colimLiftHom_trans,
    colimLiftHom_trans]

private lemma eqToHom_comp_colimHomOfRep_comp_eqToHom {x x' y y' : ColimCat D}
    {i j k : I} {A : (D.obj i).C} {B : (D.obj j).C}
    (hx : colimObjMk D i A = x) (hy : colimObjMk D j B = y)
    (hx' : x' = x) (hy' : y = y')
    (hik : i ≤ k) (hjk : j ≤ k)
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B) :
    eqToHom hx' ≫ colimHomOfRep D hx hy hik hjk f ≫ eqToHom hy' =
      colimHomOfRep D (hx.trans hx'.symm) (hy.trans hy') hik hjk f := by
  subst hx'
  subst hy'
  simp

private lemma colimHomOfRep_eq_iff {x y : ColimCat D}
    {i₁ j₁ k₁ i₂ j₂ k₂ : I}
    {A₁ : (D.obj i₁).C} {B₁ : (D.obj j₁).C}
    {A₂ : (D.obj i₂).C} {B₂ : (D.obj j₂).C}
    (hx₁ : colimObjMk D i₁ A₁ = x) (hy₁ : colimObjMk D j₁ B₁ = y)
    (hx₂ : colimObjMk D i₂ A₂ = x) (hy₂ : colimObjMk D j₂ B₂ = y)
    (hi₁ : i₁ ≤ k₁) (hj₁ : j₁ ≤ k₁) (hi₂ : i₂ ≤ k₂) (hj₂ : j₂ ≤ k₂)
    (f₁ : (D.map (homOfLE hi₁)).base.obj A₁ ⟶ (D.map (homOfLE hj₁)).base.obj B₁)
    (f₂ : (D.map (homOfLE hi₂)).base.obj A₂ ⟶ (D.map (homOfLE hj₂)).base.obj B₂) :
    colimHomOfRep D hx₁ hy₁ hi₁ hj₁ f₁ = colimHomOfRep D hx₂ hy₂ hi₂ hj₂ f₂ ↔
      ∃ (m : I) (hm₁ : k₁ ≤ m) (hm₂ : k₂ ≤ m)
        (eA : (D.map (homOfLE (hi₁.trans hm₁))).base.obj A₁ =
          (D.map (homOfLE (hi₂.trans hm₂))).base.obj A₂)
        (eB : (D.map (homOfLE (hj₁.trans hm₁))).base.obj B₁ =
          (D.map (homOfLE (hj₂.trans hm₂))).base.obj B₂),
        colimLiftHom D hm₁ f₁ =
          eqToHom eA ≫ colimLiftHom D hm₂ f₂ ≫ eqToHom eB.symm := by
  obtain ⟨l₁, hl₁x, hl₁i, e₁⟩ := colimObjRep_rel D x hx₁
  obtain ⟨l₂, hl₂y, hl₂j, e₂⟩ := colimObjRep_rel D y hy₁
  obtain ⟨l₃, hl₃x, hl₃i, e₃⟩ := colimObjRep_rel D x hx₂
  obtain ⟨l₄, hl₄y, hl₄j, e₄⟩ := colimObjRep_rel D y hy₂
  obtain ⟨a₁, ha₁k, ha₁l⟩ := exists_ge_ge k₁ l₁
  obtain ⟨a₂, ha₂a, ha₂l⟩ := exists_ge_ge a₁ l₂
  obtain ⟨a₃, ha₃a, ha₃l⟩ := exists_ge_ge a₂ l₃
  obtain ⟨m₀, hm₀a, hm₀l⟩ := exists_ge_ge a₃ l₄
  obtain ⟨m₁, hm₁m, hm₁k⟩ := exists_ge_ge m₀ k₂
  have hk₁ : k₁ ≤ m₁ := ha₁k.trans (ha₂a.trans (ha₃a.trans (hm₀a.trans hm₁m)))
  have hxm₁ : (colimObjRep D x).1 ≤ m₁ :=
    hl₁x.trans (ha₁l.trans (ha₂a.trans (ha₃a.trans (hm₀a.trans hm₁m))))
  have hym₁ : (colimObjRep D y).1 ≤ m₁ :=
    hl₂y.trans (ha₂l.trans (ha₃a.trans (hm₀a.trans hm₁m)))
  have hxm₂ : (colimObjRep D x).1 ≤ m₁ := hl₃x.trans (ha₃l.trans (hm₀a.trans hm₁m))
  have hym₂ : (colimObjRep D y).1 ≤ m₁ := hl₄y.trans (hm₀l.trans hm₁m)
  have eA₁ := liftObjEq D (ha₁l.trans (ha₂a.trans (ha₃a.trans (hm₀a.trans hm₁m)))) e₁
  have eB₁ := liftObjEq D (ha₂l.trans (ha₃a.trans (hm₀a.trans hm₁m))) e₂
  have eA₂ := liftObjEq D (ha₃l.trans (hm₀a.trans hm₁m)) e₃
  have eB₂ := liftObjEq D (hm₀l.trans hm₁m) e₄
  rw [colimHomOfRep_eq_mk_of D hx₁ hy₁ hi₁ hj₁ f₁ hk₁ hxm₁ hym₁ eA₁ eB₁,
      colimHomOfRep_eq_mk_of D hx₂ hy₂ hi₂ hj₂ f₂ hm₁k hxm₂ hym₂ eA₂ eB₂,
      ColimHomRep.mkHom_eq_iff]
  constructor
  · rintro ⟨m, hma, hmb, hf⟩
    dsimp only at hma hmb hf
    rw [colimLiftHom_conj_eqToHom, colimLiftHom_conj_eqToHom, colimLiftHom_trans,
      colimLiftHom_trans] at hf
    refine ⟨m, hk₁.trans hma, hm₁k.trans hmb,
      (liftObjEq D hma eA₁).symm.trans (liftObjEq D hmb eA₂),
      (liftObjEq D hma eB₁).symm.trans (liftObjEq D hmb eB₂), ?_⟩
    have hf' := congrArg (fun u ↦ eqToHom (liftObjEq D hma eA₁).symm ≫ u ≫
      eqToHom (liftObjEq D hma eB₁)) hf
    simpa [Category.assoc] using hf'
  · rintro ⟨m, hm₁, hm₂, eA, eB, hf⟩
    obtain ⟨p, hpm₁, hpm⟩ := exists_ge_ge m₁ m
    refine ⟨p, hpm₁, hpm₁, ?_⟩
    rw [colimLiftHom_conj_eqToHom, colimLiftHom_conj_eqToHom, colimLiftHom_trans,
      colimLiftHom_trans]
    have hf' := congrArg (colimLiftHom D hpm) hf
    rw [colimLiftHom_trans, colimLiftHom_conj_eqToHom, colimLiftHom_trans] at hf'
    rw [hf']
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private lemma colimHomOfRep_comp {x y z : ColimCat D}
    {i j l k : I} {A : (D.obj i).C} {B : (D.obj j).C} {C : (D.obj l).C}
    (hx : colimObjMk D i A = x) (hy : colimObjMk D j B = y) (hz : colimObjMk D l C = z)
    (hik : i ≤ k) (hjk : j ≤ k) (hlk : l ≤ k)
    (f : (D.map (homOfLE hik)).base.obj A ⟶ (D.map (homOfLE hjk)).base.obj B)
    (g : (D.map (homOfLE hjk)).base.obj B ⟶ (D.map (homOfLE hlk)).base.obj C) :
    colimHomOfRep D hx hy hik hjk f ≫ colimHomOfRep D hy hz hjk hlk g =
      colimHomOfRep D hx hz hik hlk (f ≫ g) := by
  obtain ⟨l₁, hl₁x, hl₁i, e₁⟩ := colimObjRep_rel D x hx
  obtain ⟨l₂, hl₂y, hl₂j, e₂⟩ := colimObjRep_rel D y hy
  obtain ⟨l₃, hl₃z, hl₃l, e₃⟩ := colimObjRep_rel D z hz
  obtain ⟨p₀, hp₀k, hp₀₁, hp₀₂⟩ := directed_of₃ (· ≤ ·) k l₁ l₂
  obtain ⟨p, hpp₀, hpl₃⟩ := exists_ge_ge p₀ l₃
  have hkp : k ≤ p := hp₀k.trans hpp₀
  have hxp : (colimObjRep D x).1 ≤ p := hl₁x.trans (hp₀₁.trans hpp₀)
  have hyp : (colimObjRep D y).1 ≤ p := hl₂y.trans (hp₀₂.trans hpp₀)
  have hzp : (colimObjRep D z).1 ≤ p := hl₃z.trans hpl₃
  have eA := liftObjEq D (hp₀₁.trans hpp₀) e₁
  have eB := liftObjEq D (hp₀₂.trans hpp₀) e₂
  have eC := liftObjEq D hpl₃ e₃
  rw [colimHomOfRep_eq_mk_of D hx hy hik hjk f hkp hxp hyp eA eB,
    colimHomOfRep_eq_mk_of D hy hz hjk hlk g hkp hyp hzp eB eC,
    colimHomOfRep_eq_mk_of D hx hz hik hlk (f ≫ g) hkp hxp hzp eA eC,
    ColimHomRep.mkHom_comp D _ _ (le_refl p) (le_refl p)]
  simp [colimLiftHom_refl, colimLiftHom_comp]

/-- Canonical morphism constructor `[f] : colimObjMk D k A ⟶ colimObjMk D k B`. -/
def colimHomMk (k : I) {A B : (D.obj k).C} (f : A ⟶ B) :
    colimObjMk D k A ⟶ colimObjMk D k B :=
  colimHomOfRep D rfl rfl le_rfl le_rfl
    (eqToHom (dmap_refl_obj D k A) ≫ f ≫ eqToHom (dmap_refl_obj D k B).symm)

/-- Representative formula for `colimHomMk D k f` at any upper bound `m ≥ k`. -/
theorem colimHomMk_eq_mkHom {k m : I} {A B : (D.obj k).C} (f : A ⟶ B)
    (hkm : k ≤ m)
    (hxm : (colimObjRep D (colimObjMk D k A)).1 ≤ m)
    (hym : (colimObjRep D (colimObjMk D k B)).1 ≤ m)
    (eA : (D.map (homOfLE hxm)).base.obj (colimObjRep D (colimObjMk D k A)).2 =
      (D.map (homOfLE hkm)).base.obj A)
    (eB : (D.map (homOfLE hym)).base.obj (colimObjRep D (colimObjMk D k B)).2 =
      (D.map (homOfLE hkm)).base.obj B) :
    colimHomMk D k f =
      ColimHomRep.mkHom D
        ⟨m, hxm, hym, eqToHom eA ≫ (D.map (homOfLE hkm)).base.map f ≫ eqToHom eB.symm⟩ := by
  dsimp only [colimHomMk]
  rw [colimHomOfRep_eq_mk_of D rfl rfl le_rfl le_rfl _ hkm hxm hym eA eB, colimLiftHom_refl_conj]

/-- Identity morphisms are preserved by `colimHomMk`. -/
@[simp] theorem colimHomMk_id (k : I) (A : (D.obj k).C) :
    colimHomMk D k (𝟙 A) = 𝟙 (colimObjMk D k A) := by
  let x := colimObjMk D k A
  obtain ⟨m, hxm, hkm, e⟩ := colimObjRep_rel D x rfl
  rw [colimHomMk_eq_mkHom D (𝟙 A) hkm hxm hxm e e, ← ColimHomRep.mkHom_idRep,
    ColimHomRep.mkHom_eq_iff]
  have hxm' : (ColimHomRep.idRep D x).k ≤ m := le_of_eq_of_le (ColimHomRep.idRep_k D x) hxm
  refine ⟨m, le_rfl, hxm', ?_⟩
  rw [colimLiftHom_refl, (D.map (homOfLE hkm)).base.map_id, ColimHomRep.liftHom_idRep]
  simp [x]

/-- Composition of morphisms is preserved by `colimHomMk`. -/
theorem colimHomMk_comp (k : I) {A B C : (D.obj k).C} (f : A ⟶ B) (g : B ⟶ C) :
    colimHomMk D k (f ≫ g) = colimHomMk D k f ≫ colimHomMk D k g := by
  dsimp only [colimHomMk]
  rw [colimHomOfRep_comp]
  congr 1
  simp

/-- Transition functors commute with `colimHomMk` up to `eqToHom` on object classes. -/
theorem colimHomMk_map {k l : I} (h : k ≤ l) {A B : (D.obj k).C} (f : A ⟶ B) :
    colimHomMk D l ((D.map (homOfLE h)).base.map f) =
      eqToHom (colimObjMk_map_obj D h A) ≫ colimHomMk D k f ≫
        eqToHom (colimObjMk_map_obj D h B).symm := by
  dsimp only [colimHomMk]
  rw [eqToHom_comp_colimHomOfRep_comp_eqToHom, colimHomOfRep_eq_iff]
  refine ⟨l, le_rfl, h, dmap_refl_obj D l _, dmap_refl_obj D l _, ?_⟩
  rw [colimLiftHom_refl_conj, colimLiftHom_refl_conj, hom_eq_id_map (dmap_refl D l)]

/-- Characterization of equality of `colimHomMk` morphisms across representatives. -/
theorem colimHomMk_eq_iff {k₁ k₂ : I} {A₁ B₁ : (D.obj k₁).C} {A₂ B₂ : (D.obj k₂).C}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (hA : colimObjMk D k₁ A₁ = colimObjMk D k₂ A₂)
    (hB : colimObjMk D k₁ B₁ = colimObjMk D k₂ B₂) :
    colimHomMk D k₁ f₁ = eqToHom hA ≫ colimHomMk D k₂ f₂ ≫ eqToHom hB.symm ↔
      ∃ (m : I) (hm₁ : k₁ ≤ m) (hm₂ : k₂ ≤ m)
        (eA : (D.map (homOfLE hm₁)).base.obj A₁ = (D.map (homOfLE hm₂)).base.obj A₂)
        (eB : (D.map (homOfLE hm₁)).base.obj B₁ = (D.map (homOfLE hm₂)).base.obj B₂),
        (D.map (homOfLE hm₁)).base.map f₁ =
          eqToHom eA ≫ (D.map (homOfLE hm₂)).base.map f₂ ≫ eqToHom eB.symm := by
  dsimp only [colimHomMk]
  rw [eqToHom_comp_colimHomOfRep_comp_eqToHom, colimHomOfRep_eq_iff]
  constructor
  · rintro ⟨m, hm₁, hm₂, eA, eB, hf⟩
    rw [colimLiftHom_refl_conj, colimLiftHom_refl_conj] at hf
    exact ⟨m, hm₁, hm₂, eA, eB, hf⟩
  · rintro ⟨m, hm₁, hm₂, eA, eB, hf⟩
    refine ⟨m, hm₁, hm₂, eA, eB, ?_⟩
    rwa [colimLiftHom_refl_conj, colimLiftHom_refl_conj]

/-- Same-index characterization of equality of `colimHomMk` morphisms. -/
theorem colimHomMk_eq_iff_same (k : I) {A B : (D.obj k).C} (f₁ f₂ : A ⟶ B) :
    colimHomMk D k f₁ = colimHomMk D k f₂ ↔
      ∃ (m : I) (hm : k ≤ m),
        (D.map (homOfLE hm)).base.map f₁ = (D.map (homOfLE hm)).base.map f₂ := by
  have h := colimHomMk_eq_iff D f₁ f₂ (rfl : colimObjMk D k A = colimObjMk D k A)
    (rfl : colimObjMk D k B = colimObjMk D k B)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]
  constructor
  · rintro ⟨m, hm₁, _, _, _, hf⟩
    refine ⟨m, hm₁, ?_⟩
    simpa [eqToHom_refl] using hf
  · rintro ⟨m, hm, hf⟩
    exact ⟨m, hm, hm, rfl, rfl, by simpa using hf⟩

/-- Every morphism between object classes in `ColimCat D` is represented at some upper bound. -/
theorem colimHom_exists_rep {i j : I} {A : (D.obj i).C} {B : (D.obj j).C}
    (f : colimObjMk D i A ⟶ colimObjMk D j B) :
    ∃ (k : I) (hi : i ≤ k) (hj : j ≤ k)
      (g : (D.map (homOfLE hi)).base.obj A ⟶ (D.map (homOfLE hj)).base.obj B),
      f = eqToHom (colimObjMk_map_obj D hi A).symm ≫ colimHomMk D k g ≫
        eqToHom (colimObjMk_map_obj D hj B) := by
  let r := ColimHomRep.out D f
  have hr : ColimHomRep.mkHom D r = f := ColimHomRep.mkHom_out D f
  obtain ⟨l₁, hl₁x, hl₁i, e₁⟩ := colimObjRep_rel D (colimObjMk D i A) rfl
  obtain ⟨l₂, hl₂y, hl₂j, e₂⟩ := colimObjRep_rel D (colimObjMk D j B) rfl
  obtain ⟨k, hk₀, hkr⟩ := exists_ge_ge (Classical.choose (exists_ge_ge l₁ l₂)) r.k
  have hl₁k : l₁ ≤ k := (Classical.choose_spec (exists_ge_ge l₁ l₂)).1.trans hk₀
  have hl₂k : l₂ ≤ k := (Classical.choose_spec (exists_ge_ge l₁ l₂)).2.trans hk₀
  have hi : i ≤ k := hl₁i.trans hl₁k
  have hj : j ≤ k := hl₂j.trans hl₂k
  have eA := liftObjEq D hl₁k e₁
  have eB := liftObjEq D hl₂k e₂
  let g : (D.map (homOfLE hi)).base.obj A ⟶ (D.map (homOfLE hj)).base.obj B :=
    eqToHom eA.symm ≫ colimLiftHom D hkr r.hom ≫ eqToHom eB
  refine ⟨k, hi, hj, g, ?_⟩
  rw [← hr]
  dsimp only [colimHomMk]
  rw [eqToHom_comp_colimHomOfRep_comp_eqToHom,
    colimHomOfRep_eq_mk_of D (colimObjMk_map_obj D hi A) (colimObjMk_map_obj D hj B)
      le_rfl le_rfl _ (le_refl k) (hl₁x.trans hl₁k) (hl₂y.trans hl₂k)
      (eA.trans (dmap_refl_obj D k _).symm) (eB.trans (dmap_refl_obj D k _).symm),
    ColimHomRep.mkHom_eq_iff]
  refine ⟨k, hkr, le_rfl, ?_⟩
  rw [colimLiftHom_refl_conj, colimLiftHom_refl]
  dsimp only [g]
  rw [hom_eq_id_map (dmap_refl D k)]
  simp

/-- Every same-index morphism in `ColimCat D` is represented at some `l ≥ k`. -/
theorem colimHom_exists_rep_same {k : I} {A B : (D.obj k).C}
    (f : colimObjMk D k A ⟶ colimObjMk D k B) :
    ∃ (l : I) (hl : k ≤ l)
      (g : (D.map (homOfLE hl)).base.obj A ⟶ (D.map (homOfLE hl)).base.obj B),
      f = eqToHom (colimObjMk_map_obj D hl A).symm ≫ colimHomMk D l g ≫
        eqToHom (colimObjMk_map_obj D hl B) := by
  obtain ⟨l, hl₁, _, g, hg⟩ := colimHom_exists_rep D f
  exact ⟨l, hl₁, g, hg⟩

/-- Any morphism `f : x ⟶ y` in `ColimCat D` is represented at some common index `k : I`. -/
theorem colimHom_exists_rep_obj {x y : ColimCat D} (f : x ⟶ y) :
    ∃ (k : I) (A B : (D.obj k).C) (g : A ⟶ B)
      (hx : colimObjMk D k A = x) (hy : colimObjMk D k B = y),
      f = eqToHom hx.symm ≫ colimHomMk D k g ≫ eqToHom hy := by
  obtain ⟨k₀, A₀, B₀, hx₀, hy₀⟩ := colimObj_exists_common_rep₂ D x y
  subst hx₀
  subst hy₀
  obtain ⟨k, hk, g, hg⟩ := colimHom_exists_rep_same D f
  exact ⟨k, (D.map (homOfLE hk)).base.obj A₀, (D.map (homOfLE hk)).base.obj B₀, g,
    colimObjMk_map_obj D hk A₀, colimObjMk_map_obj D hk B₀, hg⟩

end ColimCatDef

/-! ### Finite products in `ColimCat D` -/

section ColimCatLimits

variable {I : Type uI} [Preorder I] [IsDirectedOrder I] (D : I ⥤ Doctrine.{u, v, w})

private lemma colimHomMk_eqToHom {k : I} {A B : (D.obj k).C} (e : A = B) :
    colimHomMk D k (eqToHom e) = eqToHom (congrArg (colimObjMk D k) e) := by
  subst e
  simp

private lemma colimHom_exists_common_rep₂ {T : ColimCat D} {k : I} {A B : (D.obj k).C}
    (f : T ⟶ colimObjMk D k A) (g : T ⟶ colimObjMk D k B) :
    ∃ (m : I) (hkm : k ≤ m) (C : (D.obj m).C) (hT : colimObjMk D m C = T)
      (fm : C ⟶ (D.map (homOfLE hkm)).base.obj A)
      (gm : C ⟶ (D.map (homOfLE hkm)).base.obj B),
      f = eqToHom hT.symm ≫ colimHomMk D m fm ≫ eqToHom (colimObjMk_map_obj D hkm A) ∧
        g = eqToHom hT.symm ≫ colimHomMk D m gm ≫ eqToHom (colimObjMk_map_obj D hkm B) := by
  obtain ⟨i, C₀, rfl⟩ := colimObj_exists_rep D T
  obtain ⟨k₁, hi₁, hk₁, f₁, hf₁⟩ := colimHom_exists_rep D f
  obtain ⟨k₂, hi₂, hk₂, g₁, hg₁⟩ := colimHom_exists_rep D g
  obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge k₁ k₂
  have him : i ≤ m := hi₁.trans hm₁
  have hkm : k ≤ m := hk₁.trans hm₁
  let fm : (D.map (homOfLE him)).base.obj C₀ ⟶ (D.map (homOfLE hkm)).base.obj A :=
    colimLiftHom D hm₁ f₁
  let gm : (D.map (homOfLE him)).base.obj C₀ ⟶ (D.map (homOfLE hkm)).base.obj B :=
    colimLiftHom D hm₂ g₁
  refine ⟨m, hkm, (D.map (homOfLE him)).base.obj C₀, colimObjMk_map_obj D him C₀, fm, gm, ?_, ?_⟩
  · rw [hf₁]
    dsimp only [fm]
    rw [colimLiftHom_def, colimHomMk_comp, colimHomMk_comp, colimHomMk_map D hm₁ f₁,
      colimHomMk_eqToHom, colimHomMk_eqToHom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  · rw [hg₁]
    dsimp only [gm]
    rw [colimLiftHom_def, colimHomMk_comp, colimHomMk_comp, colimHomMk_map D hm₂ g₁,
      colimHomMk_eqToHom, colimHomMk_eqToHom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private def colimToTerminal (k : I) (x : ColimCat D) :
    x ⟶ colimObjMk D k (⊤_ (D.obj k).C) :=
  let m := Classical.choose (exists_ge_ge (colimObjRep D x).1 k)
  let hm := Classical.choose_spec (exists_ge_ge (colimObjRep D x).1 k)
  let hx : colimObjMk D m ((D.map (homOfLE hm.1)).base.obj (colimObjRep D x).2) = x :=
    (colimObjMk_map_obj D hm.1 _).trans (colimObjRep_eq D x)
  let eTerm := PreservesTerminal.iso (D.map (homOfLE hm.2)).base
  eqToHom hx.symm ≫ colimHomMk D m (terminal.from _ ≫ eTerm.inv) ≫
    eqToHom (colimObjMk_map_obj D hm.2 _)

/-- For every `k : I`, `[⊤_{(D.obj k).C}]` is terminal in `ColimCat D`. -/
def colimIsTerminal (k : I) : IsTerminal (colimObjMk D k (⊤_ (D.obj k).C)) :=
  IsTerminal.ofUniqueHom (colimToTerminal D k) fun x u ↦ by
    obtain ⟨i, A, rfl⟩ := colimObj_exists_rep D x
    obtain ⟨k₁, hi₁, hk₁, g₁, hg₁⟩ := colimHom_exists_rep D u
    obtain ⟨k₂, hi₂, hk₂, g₂, hg₂⟩ := colimHom_exists_rep D (colimToTerminal D k (colimObjMk D i A))
    rw [hg₁, hg₂]
    have hA : colimObjMk D k₁ ((D.map (homOfLE hi₁)).base.obj A) =
        colimObjMk D k₂ ((D.map (homOfLE hi₂)).base.obj A) :=
      (colimObjMk_map_obj D hi₁ A).trans (colimObjMk_map_obj D hi₂ A).symm
    have hT : colimObjMk D k₁ ((D.map (homOfLE hk₁)).base.obj (⊤_ (D.obj k).C)) =
        colimObjMk D k₂ ((D.map (homOfLE hk₂)).base.obj (⊤_ (D.obj k).C)) :=
      (colimObjMk_map_obj D hk₁ _).trans (colimObjMk_map_obj D hk₂ _).symm
    have hmid : colimHomMk D k₁ g₁ = eqToHom hA ≫ colimHomMk D k₂ g₂ ≫ eqToHom hT.symm := by
      rw [colimHomMk_eq_iff D g₁ g₂ hA hT]
      obtain ⟨p, hp₁, hp₂⟩ := exists_ge_ge k₁ k₂
      have eA : (D.map (homOfLE hp₁)).base.obj ((D.map (homOfLE hi₁)).base.obj A) =
          (D.map (homOfLE hp₂)).base.obj ((D.map (homOfLE hi₂)).base.obj A) := by
        rw [← dmap_trans_obj D hi₁ hp₁, ← dmap_trans_obj D hi₂ hp₂]
      have eT : (D.map (homOfLE hp₁)).base.obj ((D.map (homOfLE hk₁)).base.obj (⊤_ (D.obj k).C)) =
          (D.map (homOfLE hp₂)).base.obj ((D.map (homOfLE hk₂)).base.obj (⊤_ (D.obj k).C)) := by
        rw [← dmap_trans_obj D hk₁ hp₁, ← dmap_trans_obj D hk₂ hp₂]
      refine ⟨p, hp₁, hp₂, eA, eT, ?_⟩
      have ht : IsTerminal ((D.map (homOfLE hp₁)).base.obj
          ((D.map (homOfLE hk₁)).base.obj (⊤_ (D.obj k).C))) := by
        rw [← dmap_trans_obj D hk₁ hp₁]
        exact isLimitOfHasTerminalOfPreservesLimit (D.map (homOfLE (hk₁.trans hp₁))).base
      exact ht.hom_ext _ _
    rw [hmid]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Terminal object instance on the directed colimit category `ColimCat D`. -/
instance instHasTerminalColimCat [Nonempty I] : HasTerminal (ColimCat D) :=
  (colimIsTerminal D (Classical.arbitrary I)).hasTerminal

/-- Canonical terminal isomorphism `⊤_ (ColimCat D) ≅ colimObjMk D k (⊤_ (D.obj k).C)`. -/
def colimTerminalIso [Nonempty I] (k : I) :
    (⊤_ (ColimCat D)) ≅ colimObjMk D k (⊤_ (D.obj k).C) :=
  terminalIsTerminal.uniqueUpToIso (colimIsTerminal D k)

@[simp] theorem colimTerminalIso_inv [Nonempty I] (k : I) :
    (colimTerminalIso D k).inv = terminal.from (colimObjMk D k (⊤_ (D.obj k).C)) :=
  terminal.hom_ext _ _

private def colimBinaryFanLift (k : I) (A B : (D.obj k).C)
    {T : ColimCat D} (f : T ⟶ colimObjMk D k A) (g : T ⟶ colimObjMk D k B) :
    T ⟶ colimObjMk D k (A ⨯ B) :=
  let h := colimHom_exists_common_rep₂ D f g
  let m := h.choose
  let hkm : k ≤ m := h.choose_spec.choose
  let C := h.choose_spec.choose_spec.choose
  let hT : colimObjMk D m C = T := h.choose_spec.choose_spec.choose_spec.choose
  let fm := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let gm := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  eqToHom hT.symm ≫
    colimHomMk D m (prod.lift fm gm ≫ inv (prodComparison (D.map (homOfLE hkm)).base A B)) ≫
    eqToHom (colimObjMk_map_obj D hkm (A ⨯ B))

private lemma colimBinaryFanLift_spec (k : I) (A B : (D.obj k).C)
    {T : ColimCat D} (f : T ⟶ colimObjMk D k A) (g : T ⟶ colimObjMk D k B) :
    ∃ (m : I) (hkm : k ≤ m) (C : (D.obj m).C) (hT : colimObjMk D m C = T)
      (fm : C ⟶ (D.map (homOfLE hkm)).base.obj A)
      (gm : C ⟶ (D.map (homOfLE hkm)).base.obj B),
      f = eqToHom hT.symm ≫ colimHomMk D m fm ≫ eqToHom (colimObjMk_map_obj D hkm A) ∧
        g = eqToHom hT.symm ≫ colimHomMk D m gm ≫ eqToHom (colimObjMk_map_obj D hkm B) ∧
        colimBinaryFanLift D k A B f g =
          eqToHom hT.symm ≫
            colimHomMk D m
              (prod.lift fm gm ≫ inv (prodComparison (D.map (homOfLE hkm)).base A B)) ≫
            eqToHom (colimObjMk_map_obj D hkm (A ⨯ B)) := by
  let h := colimHom_exists_common_rep₂ D f g
  let m := h.choose
  let hkm : k ≤ m := h.choose_spec.choose
  let C := h.choose_spec.choose_spec.choose
  let hT : colimObjMk D m C = T := h.choose_spec.choose_spec.choose_spec.choose
  let fm := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let gm := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨m, hkm, C, hT, fm, gm, hspec.1, hspec.2, rfl⟩

private lemma colimHomMk_proj_eq_of_comp {k m n : I} {P Q : (D.obj k).C} {C : (D.obj m).C}
    (hkm : k ≤ m) (hmn : m ≤ n) (hkn : k ≤ n) (p : P ⟶ Q)
    (u : colimObjMk D m C ⟶ colimObjMk D k P)
    (f : colimObjMk D m C ⟶ colimObjMk D k Q)
    (u₁ : (D.map (homOfLE hmn)).base.obj C ⟶ (D.map (homOfLE hkn)).base.obj P)
    (fm : C ⟶ (D.map (homOfLE hkm)).base.obj Q)
    (hu_rep : u = eqToHom (colimObjMk_map_obj D hmn C).symm ≫ colimHomMk D n u₁ ≫
      eqToHom (colimObjMk_map_obj D hkn P))
    (hf : f = eqToHom rfl ≫ colimHomMk D m fm ≫ eqToHom (colimObjMk_map_obj D hkm Q))
    (hup : u ≫ colimHomMk D k p = f) :
    colimHomMk D n (u₁ ≫ (D.map (homOfLE hkn)).base.map p) =
      eqToHom (colimObjMk_map_obj D hmn C) ≫ colimHomMk D m fm ≫
        eqToHom ((colimObjMk_map_obj D hkn Q).trans (colimObjMk_map_obj D hkm Q).symm).symm := by
  rw [hu_rep, hf, Category.assoc, Category.assoc] at hup
  have hpr' : eqToHom (colimObjMk_map_obj D hkn P) ≫ colimHomMk D k p =
      colimHomMk D n ((D.map (homOfLE hkn)).base.map p) ≫
        eqToHom (colimObjMk_map_obj D hkn Q) := by
    rw [colimHomMk_map D hkn p]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hpr', ← Category.assoc (colimHomMk D n u₁), ← colimHomMk_comp] at hup
  have h' := congrArg (fun v ↦ eqToHom (colimObjMk_map_obj D hmn C) ≫ v ≫
    eqToHom (colimObjMk_map_obj D hkn Q).symm) hup
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h'

omit [IsDirectedOrder I] in
private lemma map_trans_proj {k m s : I} {P Q : (D.obj k).C}
    (hkm : k ≤ m) (hms : m ≤ s) (p : P ⟶ Q) :
    eqToHom (dmap_trans_obj D hkm hms P).symm ≫
        (D.map (homOfLE (hkm.trans hms))).base.map p =
      (D.map (homOfLE hms)).base.map ((D.map (homOfLE hkm)).base.map p) ≫
        eqToHom (dmap_trans_obj D hkm hms Q).symm := by
  rw [hom_eq_comp_map (dmap_trans D hkm hms)]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- For every `k : I` and `A B : (D.obj k).C`, `[A ⨯ B]` with `[pr₁]` and `[pr₂]` is a
categorical binary product in `ColimCat D`. -/
def colimBinaryFanIsLimit (k : I) (A B : (D.obj k).C) :
    IsLimit (BinaryFan.mk
      (colimHomMk D k (prod.fst : A ⨯ B ⟶ A))
      (colimHomMk D k (prod.snd : A ⨯ B ⟶ B))) :=
  BinaryFan.IsLimit.mk _ (colimBinaryFanLift D k A B)
    (fun {T} f g ↦ by
      obtain ⟨m, hkm, C, hT, fm, gm, hf, _, hlift⟩ := colimBinaryFanLift_spec D k A B f g
      change colimBinaryFanLift D k A B f g ≫ colimHomMk D k (prod.fst : A ⨯ B ⟶ A) = f
      rw [hlift, hf]
      have hfst : eqToHom (colimObjMk_map_obj D hkm (A ⨯ B)) ≫
          colimHomMk D k (prod.fst : A ⨯ B ⟶ A) =
          colimHomMk D m ((D.map (homOfLE hkm)).base.map prod.fst) ≫
            eqToHom (colimObjMk_map_obj D hkm A) := by
        rw [colimHomMk_map D hkm prod.fst]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [Category.assoc, Category.assoc, hfst, ← Category.assoc (colimHomMk D m _),
        ← colimHomMk_comp, Category.assoc, inv_prodComparison_map_fst, prod.lift_fst])
    (fun {T} f g ↦ by
      obtain ⟨m, hkm, C, hT, fm, gm, _, hg, hlift⟩ := colimBinaryFanLift_spec D k A B f g
      change colimBinaryFanLift D k A B f g ≫ colimHomMk D k (prod.snd : A ⨯ B ⟶ B) = g
      rw [hlift, hg]
      have hsnd : eqToHom (colimObjMk_map_obj D hkm (A ⨯ B)) ≫
          colimHomMk D k (prod.snd : A ⨯ B ⟶ B) =
          colimHomMk D m ((D.map (homOfLE hkm)).base.map prod.snd) ≫
            eqToHom (colimObjMk_map_obj D hkm B) := by
        rw [colimHomMk_map D hkm prod.snd]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [Category.assoc, Category.assoc, hsnd, ← Category.assoc (colimHomMk D m _),
        ← colimHomMk_comp, Category.assoc, inv_prodComparison_map_snd, prod.lift_snd])
    (fun {T} f g u hu₁ hu₂ ↦ by
      obtain ⟨m, hkm, C, hT, fm, gm, hf, hg, hlift⟩ := colimBinaryFanLift_spec D k A B f g
      subst hT
      obtain ⟨n, hmn, hkn, u₁, hu₁_rep⟩ := colimHom_exists_rep D u
      have hA_eq : colimObjMk D n ((D.map (homOfLE hkn)).base.obj A) =
          colimObjMk D m ((D.map (homOfLE hkm)).base.obj A) :=
        (colimObjMk_map_obj D hkn A).trans (colimObjMk_map_obj D hkm A).symm
      have hB_eq : colimObjMk D n ((D.map (homOfLE hkn)).base.obj B) =
          colimObjMk D m ((D.map (homOfLE hkm)).base.obj B) :=
        (colimObjMk_map_obj D hkn B).trans (colimObjMk_map_obj D hkm B).symm
      have hP_eq : colimObjMk D n ((D.map (homOfLE hkn)).base.obj (A ⨯ B)) =
          colimObjMk D m ((D.map (homOfLE hkm)).base.obj (A ⨯ B)) :=
        (colimObjMk_map_obj D hkn (A ⨯ B)).trans (colimObjMk_map_obj D hkm (A ⨯ B)).symm
      have hfst_eq := colimHomMk_proj_eq_of_comp D hkm hmn hkn (prod.fst : A ⨯ B ⟶ A) u f u₁ fm
        hu₁_rep hf hu₁
      have hsnd_eq := colimHomMk_proj_eq_of_comp D hkm hmn hkn (prod.snd : A ⨯ B ⟶ B) u g u₁ gm
        hu₁_rep hg hu₂
      rw [colimHomMk_eq_iff D _ _ (colimObjMk_map_obj D hmn C) hA_eq] at hfst_eq
      rw [colimHomMk_eq_iff D _ _ (colimObjMk_map_obj D hmn C) hB_eq] at hsnd_eq
      rcases hfst_eq with ⟨r₁, hr₁n, hr₁m, _, _, hf_r⟩
      rcases hsnd_eq with ⟨r₂, hr₂n, hr₂m, _, _, hg_r⟩
      obtain ⟨s, hsr₁, hsr₂⟩ := exists_ge_ge r₁ r₂
      have hns : n ≤ s := hr₁n.trans hsr₁
      have hms : m ≤ s := hr₁m.trans hsr₁
      have hks : k ≤ s := hkm.trans hms
      rw [hu₁_rep, hlift]
      have hmid : colimHomMk D n u₁ =
          eqToHom (colimObjMk_map_obj D hmn C) ≫
            colimHomMk D m
              (prod.lift fm gm ≫ inv (prodComparison (D.map (homOfLE hkm)).base A B)) ≫
            eqToHom hP_eq.symm := by
        rw [colimHomMk_eq_iff D _ _ (colimObjMk_map_obj D hmn C) hP_eq]
        have eC : (D.map (homOfLE hns)).base.obj ((D.map (homOfLE hmn)).base.obj C) =
            (D.map (homOfLE hms)).base.obj C := (dmap_trans_obj D hmn hns C).symm
        have eP : (D.map (homOfLE hns)).base.obj ((D.map (homOfLE hkn)).base.obj (A ⨯ B)) =
            (D.map (homOfLE hms)).base.obj ((D.map (homOfLE hkm)).base.obj (A ⨯ B)) := by
          rw [← dmap_trans_obj D hkn hns, ← dmap_trans_obj D hkm hms]
        refine ⟨s, hns, hms, eC, eP, ?_⟩
        have hfst_s := congrArg (D.map (homOfLE hsr₁)).base.map hf_r
        have hsnd_s := congrArg (D.map (homOfLE hsr₂)).base.map hg_r
        rw [← cancel_mono (eqToHom (dmap_trans_obj D hkn hns (A ⨯ B)).symm ≫
          prodComparison (D.map (homOfLE hks)).base A B)]
        apply prod.hom_ext
        · simp only [Category.assoc, prodComparison_fst]
          rw [eqToHom_trans_assoc, map_trans_proj D hkm hms prod.fst,
            map_trans_proj D hkn hns prod.fst,
            ← Category.assoc ((D.map (homOfLE hns)).base.map u₁),
            ← (D.map (homOfLE hns)).base.map_comp,
            ← Category.assoc ((D.map (homOfLE hms)).base.map _),
            ← (D.map (homOfLE hms)).base.map_comp, Category.assoc, inv_prodComparison_map_fst,
            prod.lift_fst, hom_eq_comp_map (dmap_trans D hr₁n hsr₁),
            hom_eq_comp_map (dmap_trans D hr₁m hsr₁), hfst_s]
          simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc,
            eqToHom_trans, eqToHom_trans_assoc]
        · simp only [Category.assoc, prodComparison_snd]
          rw [eqToHom_trans_assoc, map_trans_proj D hkm hms prod.snd,
            map_trans_proj D hkn hns prod.snd,
            ← Category.assoc ((D.map (homOfLE hns)).base.map u₁),
            ← (D.map (homOfLE hns)).base.map_comp,
            ← Category.assoc ((D.map (homOfLE hms)).base.map _),
            ← (D.map (homOfLE hms)).base.map_comp, Category.assoc, inv_prodComparison_map_snd,
            prod.lift_snd, hom_eq_comp_map (dmap_trans D hr₂n hsr₂),
            hom_eq_comp_map (dmap_trans D hr₂m hsr₂), hsnd_s]
          simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc,
            eqToHom_trans, eqToHom_trans_assoc]
      rw [hmid]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp])

/-- Binary products instance on the directed colimit category `ColimCat D`. -/
instance instHasBinaryProductsColimCat : HasBinaryProducts (ColimCat D) :=
  ⟨fun F ↦
    let x := F.obj ⟨WalkingPair.left⟩
    let y := F.obj ⟨WalkingPair.right⟩
    let hk := colimObj_exists_common_rep₂ D x y
    let k := Classical.choose hk
    let hA := Classical.choose hk.choose_spec
    let hB := Classical.choose hk.choose_spec.choose_spec
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hk))
    have hx : colimObjMk D k hA = x := hspec.1
    have hy : colimObjMk D k hB = y := hspec.2
    have : HasBinaryProduct (colimObjMk D k hA) (colimObjMk D k hB) :=
      HasLimit.mk ⟨_, colimBinaryFanIsLimit D k hA hB⟩
    have : HasBinaryProduct x y := by rw [← hx, ← hy]; exact this
    hasLimit_of_iso (diagramIsoPair F).symm⟩

/-- Finite products instance on the directed colimit category `ColimCat D`. -/
instance instHasFiniteProductsColimCat [Nonempty I] : HasFiniteProducts (ColimCat D) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Canonical product isomorphism
`colimObjMk D k A ⨯ colimObjMk D k B ≅ colimObjMk D k (A ⨯ B)` in `ColimCat D`. -/
def colimProdIso (k : I) (A B : (D.obj k).C) :
    colimObjMk D k A ⨯ colimObjMk D k B ≅ colimObjMk D k (A ⨯ B) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (colimBinaryFanIsLimit D k A B)

@[simp] theorem colimProdIso_hom_fst (k : I) (A B : (D.obj k).C) :
    (colimProdIso D k A B).hom ≫ colimHomMk D k (prod.fst : A ⨯ B ⟶ A) = prod.fst :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
    (colimBinaryFanIsLimit D k A B) ⟨WalkingPair.left⟩

@[simp] theorem colimProdIso_hom_snd (k : I) (A B : (D.obj k).C) :
    (colimProdIso D k A B).hom ≫ colimHomMk D k (prod.snd : A ⨯ B ⟶ B) = prod.snd :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
    (colimBinaryFanIsLimit D k A B) ⟨WalkingPair.right⟩

@[simp] theorem colimProdIso_inv_fst (k : I) (A B : (D.obj k).C) :
    (colimProdIso D k A B).inv ≫ prod.fst = colimHomMk D k (prod.fst : A ⨯ B ⟶ A) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (colimBinaryFanIsLimit D k A B) ⟨WalkingPair.left⟩

@[simp] theorem colimProdIso_inv_snd (k : I) (A B : (D.obj k).C) :
    (colimProdIso D k A B).inv ≫ prod.snd = colimHomMk D k (prod.snd : A ⨯ B ⟶ B) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (colimBinaryFanIsLimit D k A B) ⟨WalkingPair.right⟩

@[simp] theorem colimProdIso_hom_comp_colimHomMk_prod_lift (k : I) {Z A B : (D.obj k).C}
    (f : Z ⟶ A) (g : Z ⟶ B) :
    colimHomMk D k (prod.lift f g) ≫ (colimProdIso D k A B).inv =
      prod.lift (colimHomMk D k f) (colimHomMk D k g) := by
  apply prod.hom_ext
  · rw [Category.assoc, colimProdIso_inv_fst, prod.lift_fst, ← colimHomMk_comp, prod.lift_fst]
  · rw [Category.assoc, colimProdIso_inv_snd, prod.lift_snd, ← colimHomMk_comp, prod.lift_snd]

@[simp] theorem colimProdIso_hom_comp_colimHomMk_prod_map (k : I) {A A' B B' : (D.obj k).C}
    (f : A ⟶ A') (g : B ⟶ B') :
    (colimProdIso D k A B).hom ≫ colimHomMk D k (prod.map f g) ≫
        (colimProdIso D k A' B').inv =
      prod.map (colimHomMk D k f) (colimHomMk D k g) := by
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, colimProdIso_inv_fst, ← colimHomMk_comp,
      prod.map_fst, colimHomMk_comp, ← Category.assoc, colimProdIso_hom_fst, prod.map_fst]
  · rw [Category.assoc, Category.assoc, colimProdIso_inv_snd, ← colimHomMk_comp,
      prod.map_snd, colimHomMk_comp, ← Category.assoc, colimProdIso_hom_snd, prod.map_snd]

end ColimCatLimits

/-! ### Base functors of colimit injections and mediating morphisms -/

section BaseFunctors

variable {I : Type uI} [Preorder I] [IsDirectedOrder I] (D : I ⥤ Doctrine.{u, v, w})

/-- The base functor `F_i : (D.obj i).C ⥤ ColimCat D` of the `i`-th colimit injection. -/
abbrev directedColimitInjBase (i : I) : (D.obj i).C ⥤ ColimCat D where
  obj := colimObjMk D i
  map f := colimHomMk D i f
  map_id A := colimHomMk_id D i A
  map_comp f g := colimHomMk_comp D i f g

@[simp] theorem prodComparison_directedColimitInjBase (i : I) (A B : (D.obj i).C) :
    prodComparison (directedColimitInjBase D i) A B = (colimProdIso D i A B).inv := by
  apply prod.hom_ext
  · rw [prodComparison_fst, colimProdIso_inv_fst]
  · rw [prodComparison_snd, colimProdIso_inv_snd]

/-- The base functor `directedColimitInjBase D i` preserves finite products. -/
instance preservesFiniteProducts_directedColimitInjBase [Nonempty I] (i : I) :
    PreservesFiniteProducts (directedColimitInjBase D i) := by
  have : ∀ {A B : (D.obj i).C}, IsIso (prodComparison (directedColimitInjBase D i) A B) :=
    fun {A B} ↦ by
      rw [prodComparison_directedColimitInjBase]
      exact (colimProdIso D i A B).isIso_inv
  have : PreservesLimitsOfShape (Discrete WalkingPair) (directedColimitInjBase D i) :=
    preservesBinaryProducts_of_isIso_prodComparison (directedColimitInjBase D i)
  have : PreservesLimit (Functor.empty.{0} (D.obj i).C) (directedColimitInjBase D i) :=
    preservesTerminal_of_iso (directedColimitInjBase D i) (colimTerminalIso D i).symm
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (directedColimitInjBase D i) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (directedColimitInjBase D i)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal (directedColimitInjBase D i)

section DescBase

variable (R : Doctrine.{u', v', w'}) (g : ∀ i : I, Doctrine.Hom (D.obj i) R)
  (hg : ∀ {i j : I} (h : i ≤ j), (D.map (homOfLE h)).comp (g j) = g i)

private def directedColimitDescObj : ColimCat D → R.C :=
  Quotient.lift (fun p : Σ i : I, (D.obj i).C ↦ (g p.1).base.obj p.2) fun p q hpq ↦ by
    rcases hpq with ⟨k, hik, hjk, e⟩
    have h1 := hom_eq_comp_obj (hg hik).symm p.2
    have h2 := hom_eq_comp_obj (hg hjk).symm q.2
    exact h1.trans ((congrArg (g k).base.obj e).trans h2.symm)

private lemma directedColimitDescObj_mk (i : I) (A : (D.obj i).C) :
    directedColimitDescObj D R g hg (colimObjMk D i A) = (g i).base.obj A := rfl

private lemma map_base_liftHom {x y : ColimCat D} (r : ColimHomRep D x y)
    {m : I} (hm : r.k ≤ m) :
    (g m).base.map ((D.map (homOfLE hm)).base.map r.hom) =
      eqToHom (congrArg (g m).base.obj (dmap_trans_obj D r.hx hm _)).symm ≫
        (g m).base.map (colimLiftHom D hm r.hom) ≫
        eqToHom (congrArg (g m).base.obj (dmap_trans_obj D r.hy hm _)) := by
  simp [colimLiftHom_def, eqToHom_map]

private def directedColimitDescMap {x y : ColimCat D} (f : x ⟶ y) :
    directedColimitDescObj D R g hg x ⟶ directedColimitDescObj D R g hg y :=
  let hx0 : (g (colimObjRep D x).1).base.obj (colimObjRep D x).2 =
      directedColimitDescObj D R g hg x :=
    congrArg (directedColimitDescObj D R g hg) (colimObjRep_eq D x)
  let hy0 : (g (colimObjRep D y).1).base.obj (colimObjRep D y).2 =
      directedColimitDescObj D R g hg y :=
    congrArg (directedColimitDescObj D R g hg) (colimObjRep_eq D y)
  Quotient.liftOn (s := colimHomSetoid D x y) f
    (fun r ↦
      have hx : (g r.k).base.obj ((D.map (homOfLE r.hx)).base.obj (colimObjRep D x).2) =
          directedColimitDescObj D R g hg x :=
        (hom_eq_comp_obj (hg r.hx).symm _).symm.trans hx0
      have hy : (g r.k).base.obj ((D.map (homOfLE r.hy)).base.obj (colimObjRep D y).2) =
          directedColimitDescObj D R g hg y :=
        (hom_eq_comp_obj (hg r.hy).symm _).symm.trans hy0
      eqToHom hx.symm ≫ (g r.k).base.map r.hom ≫ eqToHom hy)
    (fun r₁ r₂ ⟨m, hm₁, hm₂, e⟩ ↦ by
      dsimp only
      rw [hom_eq_comp_map (hg hm₁).symm r₁.hom, hom_eq_comp_map (hg hm₂).symm r₂.hom,
        map_base_liftHom D R g r₁ hm₁, map_base_liftHom D R g r₂ hm₂, e]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc])

private lemma directedColimitDescMap_mk {x y : ColimCat D} (r : ColimHomRep D x y) :
    directedColimitDescMap D R g hg (ColimHomRep.mkHom D r) =
      eqToHom ((hom_eq_comp_obj (hg r.hx).symm _).symm.trans
          (congrArg (directedColimitDescObj D R g hg) (colimObjRep_eq D x))).symm ≫
        (g r.k).base.map r.hom ≫
        eqToHom ((hom_eq_comp_obj (hg r.hy).symm _).symm.trans
          (congrArg (directedColimitDescObj D R g hg) (colimObjRep_eq D y))) := rfl

private lemma directedColimitDescMap_colimHomMk (k : I) {A B : (D.obj k).C} (f : A ⟶ B) :
    directedColimitDescMap D R g hg (colimHomMk D k f) =
      eqToHom (directedColimitDescObj_mk D R g hg k A) ≫ (g k).base.map f ≫
        eqToHom (directedColimitDescObj_mk D R g hg k B).symm := by
  obtain ⟨m, hxm, hkm, eA⟩ := colimObjRep_rel D (colimObjMk D k A) rfl
  obtain ⟨m', hym, hkm', eB⟩ := colimObjRep_rel D (colimObjMk D k B) rfl
  obtain ⟨p, hpm, hpm'⟩ := exists_ge_ge m m'
  have hkp : k ≤ p := hkm.trans hpm
  have hxp : (colimObjRep D (colimObjMk D k A)).1 ≤ p := hxm.trans hpm
  have hyp : (colimObjRep D (colimObjMk D k B)).1 ≤ p := hym.trans hpm'
  rw [colimHomMk_eq_mkHom D f hkp hxp hyp (liftObjEq D hpm eA) (liftObjEq D hpm' eB),
    directedColimitDescMap_mk, (g p).base.map_comp, eqToHom_map,
    (g p).base.map_comp, eqToHom_map, hom_eq_comp_map (hg hkp).symm f]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private lemma directedColimitDescBase_map_comp_aux {x y z : ColimCat D} (f : x ⟶ y) (h : y ⟶ z) :
    directedColimitDescMap D R g hg (f ≫ h) =
      directedColimitDescMap D R g hg f ≫ directedColimitDescMap D R g hg h := by
  let r₁ := ColimHomRep.out D f
  let r₂ := ColimHomRep.out D h
  have hf : ColimHomRep.mkHom D r₁ = f := ColimHomRep.mkHom_out D f
  have hh : ColimHomRep.mkHom D r₂ = h := ColimHomRep.mkHom_out D h
  obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge r₁.k r₂.k
  rw [← hf, ← hh, ColimHomRep.mkHom_comp D r₁ r₂ hm₁ hm₂,
    directedColimitDescMap_mk, directedColimitDescMap_mk, directedColimitDescMap_mk,
    hom_eq_comp_map (hg hm₁).symm r₁.hom, hom_eq_comp_map (hg hm₂).symm r₂.hom,
    map_base_liftHom D R g r₁ hm₁, map_base_liftHom D R g r₂ hm₂, (g m).base.map_comp]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The universal mediating base functor `ColimCat D ⥤ R.C` induced by a cocone `g`. -/
def directedColimitDescBase : ColimCat D ⥤ R.C where
  obj := directedColimitDescObj D R g hg
  map := directedColimitDescMap D R g hg
  map_id x := by
    obtain ⟨k, A, rfl⟩ := colimObj_exists_rep D x
    rw [← colimHomMk_id, directedColimitDescMap_colimHomMk, (g k).base.map_id]
    simp
  map_comp f₁ f₂ := directedColimitDescBase_map_comp_aux D R g hg f₁ f₂

/-- Object action of `directedColimitDescBase` on canonical representatives. -/
theorem directedColimitDescBase_obj (k : I) (A : (D.obj k).C) :
    (directedColimitDescBase D R g hg).obj (colimObjMk D k A) = (g k).base.obj A :=
  directedColimitDescObj_mk D R g hg k A

/-- Morphism action of `directedColimitDescBase` on canonical representatives. -/
theorem directedColimitDescBase_map (k : I) {A B : (D.obj k).C} (f : A ⟶ B) :
    (directedColimitDescBase D R g hg).map (colimHomMk D k f) =
      eqToHom (directedColimitDescBase_obj D R g hg k A) ≫ (g k).base.map f ≫
        eqToHom (directedColimitDescBase_obj D R g hg k B).symm :=
  directedColimitDescMap_colimHomMk D R g hg k f

/-- Formula for `prodComparison` of `directedColimitDescBase` on canonical representatives. -/
theorem prodComparison_directedColimitDescBase (k : I) (A B : (D.obj k).C) :
    prodComparison (directedColimitDescBase D R g hg) (colimObjMk D k A) (colimObjMk D k B) =
      (directedColimitDescBase D R g hg).map (colimProdIso D k A B).hom ≫
        eqToHom (directedColimitDescBase_obj D R g hg k (A ⨯ B)) ≫
        prodComparison (g k).base A B ≫
        prod.map (eqToHom (directedColimitDescBase_obj D R g hg k A).symm)
          (eqToHom (directedColimitDescBase_obj D R g hg k B).symm) := by
  apply prod.hom_ext
  · simp only [prodComparison_fst, Category.assoc, prod.map_fst]
    rw [← Category.assoc (prodComparison (g k).base A B), prodComparison_fst]
    have hmap : eqToHom (directedColimitDescBase_obj D R g hg k (A ⨯ B)) ≫
        (g k).base.map (prod.fst : A ⨯ B ⟶ A) ≫
        eqToHom (directedColimitDescBase_obj D R g hg k A).symm =
        (directedColimitDescBase D R g hg).map (colimHomMk D k prod.fst) :=
      (directedColimitDescBase_map D R g hg k prod.fst).symm
    rw [hmap, ← (directedColimitDescBase D R g hg).map_comp, colimProdIso_hom_fst]
  · simp only [prodComparison_snd, Category.assoc, prod.map_snd]
    rw [← Category.assoc (prodComparison (g k).base A B), prodComparison_snd]
    have hmap : eqToHom (directedColimitDescBase_obj D R g hg k (A ⨯ B)) ≫
        (g k).base.map (prod.snd : A ⨯ B ⟶ B) ≫
        eqToHom (directedColimitDescBase_obj D R g hg k B).symm =
        (directedColimitDescBase D R g hg).map (colimHomMk D k prod.snd) :=
      (directedColimitDescBase_map D R g hg k prod.snd).symm
    rw [hmap, ← (directedColimitDescBase D R g hg).map_comp, colimProdIso_hom_snd]

/-- The universal mediating base functor `directedColimitDescBase` preserves finite products. -/
instance preservesFiniteProducts_directedColimitDescBase [Nonempty I] :
    PreservesFiniteProducts (directedColimitDescBase D R g hg) := by
  have : ∀ {x y : ColimCat D},
      IsIso (prodComparison (directedColimitDescBase D R g hg) x y) := fun {x y} ↦ by
    obtain ⟨k, A, B, rfl, rfl⟩ := colimObj_exists_common_rep₂ D x y
    rw [prodComparison_directedColimitDescBase]
    have : IsIso ((directedColimitDescBase D R g hg).map (colimProdIso D k A B).hom) :=
      Functor.map_isIso _ _
    have : PreservesLimit (pair A B) (g k).base := inferInstance
    have : IsIso (prodComparison (g k).base A B) := inferInstance
    have : IsIso (prod.map (eqToHom (directedColimitDescBase_obj D R g hg k A).symm)
        (eqToHom (directedColimitDescBase_obj D R g hg k B).symm)) := inferInstance
    exact IsIso.comp_isIso
  have : PreservesLimitsOfShape (Discrete WalkingPair) (directedColimitDescBase D R g hg) :=
    preservesBinaryProducts_of_isIso_prodComparison (directedColimitDescBase D R g hg)
  let i₀ := Classical.arbitrary I
  let eTerm : (directedColimitDescBase D R g hg).obj (⊤_ ColimCat D) ≅ ⊤_ R.C :=
    (directedColimitDescBase D R g hg).mapIso (colimTerminalIso D i₀) ≪≫
      eqToIso (directedColimitDescBase_obj D R g hg i₀ (⊤_ (D.obj i₀).C)) ≪≫
      PreservesTerminal.iso (g i₀).base
  have : PreservesLimit (Functor.empty.{0} (ColimCat D)) (directedColimitDescBase D R g hg) :=
    preservesTerminal_of_iso (directedColimitDescBase D R g hg) eTerm
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (directedColimitDescBase D R g hg) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal (directedColimitDescBase D R g hg)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal
    (directedColimitDescBase D R g hg)

end DescBase

end BaseFunctors

end Papers.arxiv_2310_08374
