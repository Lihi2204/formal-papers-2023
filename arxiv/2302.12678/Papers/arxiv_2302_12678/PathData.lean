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
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2302_12678.AbSES
public import Papers.arxiv_2302_12678.FibreSequence

import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Group.ULift

/-!
# Path Data, the Short Five Lemma, Retakh's Loop Space, and Projective Groups

This module formalizes path data between short exact sequences of abelian groups, homotopy
extensionality for path data, the short five lemma and full isomorphism-vs-equality
characterization (`lem:abses-path-data`) for `AbSES`, the groupoid structure on `AbSES B A`
together with `Ext1 B A`, Retakh's isomorphism identifying the loop space `π₁(AbSES B A)` at the
trivial extension with `Hom(B, A)`, and the characterization of Mathlib's canonical
`CategoryTheory.Projective` abelian groups via the vanishing of `Ext1`, all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2302_12678.PathData`, `Papers.arxiv_2302_12678.PathDataIso`,
  `Papers.arxiv_2302_12678.PathData.ext_apply`, and
  `Papers.arxiv_2302_12678.PathDataIso.ext_apply`: morphisms and isomorphisms of short exact
  sequences over fixed endpoints `B` and `A`, with pointwise (homotopy) extensionality.
* `Papers.arxiv_2302_12678.PathData.bijective` and
  `Papers.arxiv_2302_12678.pathDataIsoEquivPathData`: the short five lemma showing that every
  `PathData E F` has a bijective middle homomorphism and hence promotes to `PathDataIso E F`.
* `Papers.arxiv_2302_12678.instGroupoidAbSES`,
  `Papers.arxiv_2302_12678.abSESIsoEquivPathDataIso`,
  `Papers.arxiv_2302_12678.abSESIsoEquivPathData`,
  `Papers.arxiv_2302_12678.abSESEqEquiv`,
  `Papers.arxiv_2302_12678.abSESPointedGroupoid`, and `Papers.arxiv_2302_12678.Ext1`:
  the groupoid structure on `AbSES B A`, the equivalences `(E ≅ F) ≃ PathDataIso E F ≃ PathData E F`
  and strict-equality characterization, and the set of connected components `Ext1 B A`.
* `Papers.arxiv_2302_12678.retakhMulEquiv`, `Papers.arxiv_2302_12678.retakhAddEquiv`, and
  `Papers.arxiv_2302_12678.not_nonempty_eq_equiv_pathDataIso`: Retakh's isomorphism between
  `B ⟶ A` and `pi1 (abSESPointedGroupoid B A)`, and the non-equivalence of strict kernel equality
  with `PathDataIso` in non-univalent type theory.
* `Papers.arxiv_2302_12678.projective_iff_forall_ext1_subsingleton`,
  `Papers.arxiv_2302_12678.projective_iff_forall_ext1_eq_pt`,
  `Papers.arxiv_2302_12678.instProjectiveInt`,
  `Papers.arxiv_2302_12678.instProjectiveULiftInt`,
  `Papers.arxiv_2302_12678.instProjectiveFree`, and `subsingleton_ext1_{int,ulift_int,free}`:
  characterization of `CategoryTheory.Projective` in `AddCommGrpCat` via vanishing of `Ext1`,
  projectivity of `ℤ`, `ULift ℤ`, and free abelian groups, and vanishing of their `Ext1`.

## Source correspondence

* `yext.tex` (`ssec:ses`, `list:abses-path-data-iso`, `lem:abses-path-data`, `list:ext`,
  `prop:retakh`, `list:abprojective`, `prop:projective-iff-ext-vanishes`): path data, homotopy
  extensionality, short five lemma, `Ext1`, Retakh's isomorphism, and projectivity.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12678

open CategoryTheory Limits

universe u v

section PathDataDefs

variable {B A : AddCommGrpCat.{u}}

/-- Path data between two short exact sequences `E F : AbSES B A`, consisting of a homomorphism
`hom : E.middle ⟶ F.middle` commuting with the inclusions and projections. -/
@[ext]
structure PathData (E F : AbSES B A) where
  /-- The underlying homomorphism between middle abelian groups. -/
  hom : E.middle ⟶ F.middle
  /-- Compatibility with the inclusions from `A`. -/
  comm_left : E.inclusion ≫ hom = F.inclusion := by cat_disch
  /-- Compatibility with the projections onto `B`. -/
  comm_right : hom ≫ F.projection = E.projection := by cat_disch

attribute [reassoc (attr := simp)] PathData.comm_left PathData.comm_right

/-- Elementwise compatibility of `PathData.hom` with the inclusions from `A`. -/
@[simp]
theorem PathData.hom_inclusion {E F : AbSES B A} (p : PathData E F) (a : A) :
    p.hom (E.inclusion a) = F.inclusion a :=
  congrArg (fun f : A ⟶ F.middle ↦ f a) p.comm_left

/-- Elementwise compatibility of `PathData.hom` with the projections onto `B`. -/
@[simp]
theorem PathData.projection_hom {E F : AbSES B A} (p : PathData E F) (x : E.middle) :
    F.projection (p.hom x) = E.projection x :=
  congrArg (fun f : E.middle ⟶ B ↦ f x) p.comm_right

/-- Two `PathData` morphisms are equal when their underlying maps agree pointwise. -/
theorem PathData.ext_apply {E F : AbSES B A} {p q : PathData E F}
    (h : ∀ x : E.middle, p.hom x = q.hom x) : p = q :=
  PathData.ext (AddCommGrpCat.ext h)

/-- Isomorphism path data between two short exact sequences `E F : AbSES B A`, consisting of an
isomorphism `iso : E.middle ≅ F.middle` commuting with the inclusions and projections. -/
@[ext]
structure PathDataIso (E F : AbSES B A) where
  /-- The underlying isomorphism between middle abelian groups. -/
  iso : E.middle ≅ F.middle
  /-- Compatibility with the inclusions from `A`. -/
  comm_left : E.inclusion ≫ iso.hom = F.inclusion := by cat_disch
  /-- Compatibility with the projections onto `B`. -/
  comm_right : iso.hom ≫ F.projection = E.projection := by cat_disch

attribute [reassoc (attr := simp)] PathDataIso.comm_left PathDataIso.comm_right

/-- Two `PathDataIso` values are equal when their underlying forward morphisms coincide. -/
@[ext]
theorem PathDataIso.hom_ext {E F : AbSES B A} {p q : PathDataIso E F}
    (h : p.iso.hom = q.iso.hom) : p = q := by
  ext1
  exact Iso.ext h

/-- Two `PathDataIso` morphisms are equal when their underlying forward maps agree pointwise. -/
theorem PathDataIso.ext_apply {E F : AbSES B A} {p q : PathDataIso E F}
    (h : ∀ x : E.middle, p.iso.hom x = q.iso.hom x) : p = q :=
  PathDataIso.hom_ext (AddCommGrpCat.ext h)

/-- The identity `PathDataIso` on a short exact sequence `E : AbSES B A`. -/
@[simps]
def PathDataIso.id (E : AbSES B A) : PathDataIso E E where
  iso := Iso.refl E.middle
  comm_left := by simp
  comm_right := by simp

/-- Composition of `PathDataIso` morphisms. -/
@[simps]
def PathDataIso.comp {E F G : AbSES B A} (p : PathDataIso E F) (q : PathDataIso F G) :
    PathDataIso E G where
  iso := p.iso ≪≫ q.iso
  comm_left := by simp
  comm_right := by simp

/-- Compatibility of `p.iso.inv` with the inclusions from `A`. -/
@[reassoc (attr := simp)]
theorem PathDataIso.inv_comm_left {E F : AbSES B A} (p : PathDataIso E F) :
    F.inclusion ≫ p.iso.inv = E.inclusion := by
  rw [Iso.comp_inv_eq]
  exact p.comm_left.symm

/-- Compatibility of `p.iso.inv` with the projections onto `B`. -/
@[reassoc (attr := simp)]
theorem PathDataIso.inv_comm_right {E F : AbSES B A} (p : PathDataIso E F) :
    p.iso.inv ≫ E.projection = F.projection := by
  rw [Iso.inv_comp_eq]
  exact p.comm_right.symm

/-- Inverse of a `PathDataIso` morphism. -/
@[simps]
def PathDataIso.inv {E F : AbSES B A} (p : PathDataIso E F) : PathDataIso F E where
  iso := p.iso.symm
  comm_left := p.inv_comm_left
  comm_right := p.inv_comm_right

end PathDataDefs

section ShortFiveLemma

variable {B A : AddCommGrpCat.{u}}

/-- The short five lemma for `AbSES`: any morphism `p : PathData E F` has a bijective middle
homomorphism. -/
theorem PathData.bijective {E F : AbSES B A} (p : PathData E F) :
    Function.Bijective p.hom := by
  constructor
  · refine (injective_iff_map_eq_zero p.hom.hom).mpr fun x hx ↦ ?_
    have hproj : E.projection x = 0 := by
      rw [← p.projection_hom x, hx, map_zero]
    obtain ⟨a, ha⟩ := (E.exists_inclusion_eq_iff x).mpr hproj
    have haF : F.inclusion a = 0 := by
      rw [← p.hom_inclusion a, ha, hx]
    have ha0 : a = 0 := (F.inclusion_apply_eq_zero_iff a).mp haF
    rw [← ha, ha0, map_zero]
  · intro y
    obtain ⟨x₀, hx₀⟩ := E.projection_surjective (F.projection y)
    have hdiff : F.projection (y - p.hom x₀) = 0 := by
      rw [map_sub, p.projection_hom x₀, hx₀, sub_self]
    obtain ⟨a, ha⟩ := (F.exists_inclusion_eq_iff (y - p.hom x₀)).mpr hdiff
    refine ⟨x₀ + E.inclusion a, ?_⟩
    rw [map_add, p.hom_inclusion a, ha, add_sub_cancel]

/-- The categorical isomorphism `E.middle ≅ F.middle` induced by `p : PathData E F`. -/
noncomputable def PathData.toIso {E F : AbSES B A} (p : PathData E F) : E.middle ≅ F.middle :=
  (AddEquiv.ofBijective p.hom.hom p.bijective).toAddCommGrpIso

@[simp]
theorem PathData.toIso_hom {E F : AbSES B A} (p : PathData E F) : p.toIso.hom = p.hom := by
  ext x
  rfl

/-- Promote `PathData E F` to `PathDataIso E F` via the short five lemma. -/
noncomputable def PathData.toPathDataIso {E F : AbSES B A} (p : PathData E F) :
    PathDataIso E F where
  iso := p.toIso
  comm_left := by simp
  comm_right := by simp

@[simp]
theorem PathData.toPathDataIso_iso_hom {E F : AbSES B A} (p : PathData E F) :
    p.toPathDataIso.iso.hom = p.hom :=
  p.toIso_hom

/-- Forget the inverse morphism of a `PathDataIso E F` to obtain `PathData E F`. -/
@[simps]
def PathDataIso.toPathData {E F : AbSES B A} (p : PathDataIso E F) : PathData E F where
  hom := p.iso.hom
  comm_left := p.comm_left
  comm_right := p.comm_right

/-- Equivalence between `PathDataIso E F` and `PathData E F` given by the short five lemma. -/
noncomputable def pathDataIsoEquivPathData (E F : AbSES B A) :
    PathDataIso E F ≃ PathData E F where
  toFun := PathDataIso.toPathData
  invFun := PathData.toPathDataIso
  left_inv p := by
    ext
    simp
  right_inv p := by
    ext
    simp

@[simp]
theorem pathDataIsoEquivPathData_apply {E F : AbSES B A} (p : PathDataIso E F) :
    pathDataIsoEquivPathData E F p = p.toPathData :=
  rfl

@[simp]
theorem pathDataIsoEquivPathData_symm_apply {E F : AbSES B A} (p : PathData E F) :
    (pathDataIsoEquivPathData E F).symm p = p.toPathDataIso :=
  rfl

/-- Two short exact sequences in `AbSES B A` are equal when they have the same middle object and
admit `PathData` whose underlying morphism is `eqToHom`. -/
theorem AbSES.eq_of_middle_eq_and_pathData {E F : AbSES B A} (hm : E.middle = F.middle)
    (p : PathData E F) (hp : p.hom = eqToHom hm) : E = F := by
  refine AbSES.ext_eqToHom hm ?_ ?_
  · rw [← hp]
    exact p.comm_left
  · rw [← hp]
    exact p.comm_right

/-- Characterization of equality in `AbSES B A` in terms of `PathDataIso`. -/
theorem abSES_eq_iff (E F : AbSES B A) :
    E = F ↔ ∃ (hm : E.middle = F.middle) (p : PathDataIso E F), p.iso.hom = eqToHom hm := by
  constructor
  · rintro rfl
    exact ⟨rfl, PathDataIso.id E, by simp⟩
  · rintro ⟨hm, p, hp⟩
    exact AbSES.eq_of_middle_eq_and_pathData hm p.toPathData hp

/-- Strict equality `E = F` in `AbSES B A` is equivalent to the proposition that there exists
a `PathDataIso E F` whose underlying forward morphism is `eqToHom` along an equality of middle
objects. -/
def abSESEqEquiv (E F : AbSES B A) :
    (E = F) ≃
      Nonempty { p : PathDataIso E F // ∃ hm : E.middle = F.middle, p.iso.hom = eqToHom hm } where
  toFun h := by
    obtain ⟨hm, p, hp⟩ := (abSES_eq_iff E F).mp h
    exact ⟨⟨p, hm, hp⟩⟩
  invFun h := by
    obtain ⟨⟨p, hm, hp⟩⟩ := h
    exact (abSES_eq_iff E F).mpr ⟨hm, p, hp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equal short exact sequences admit `PathDataIso` between them. -/
theorem AbSES.nonempty_pathDataIso_of_eq {E F : AbSES B A} (h : E = F) :
    Nonempty (PathDataIso E F) := by
  obtain ⟨_, p, _⟩ := (abSES_eq_iff E F).mp h
  exact ⟨p⟩

/-- Equal short exact sequences admit `PathData` between them. -/
theorem AbSES.nonempty_pathData_of_eq {E F : AbSES B A} (h : E = F) :
    Nonempty (PathData E F) :=
  (pathDataIsoEquivPathData E F).nonempty_congr.mp (AbSES.nonempty_pathDataIso_of_eq h)

end ShortFiveLemma

section GroupoidAndExt1

/-- The groupoid structure on `AbSES B A` with morphisms given by `PathDataIso`. -/
instance instGroupoidAbSES (B A : AddCommGrpCat.{u}) : Groupoid.{u} (AbSES B A) where
  Hom := PathDataIso
  id := PathDataIso.id
  comp := PathDataIso.comp
  id_comp p := PathDataIso.hom_ext (Category.id_comp p.iso.hom)
  comp_id p := PathDataIso.hom_ext (Category.comp_id p.iso.hom)
  assoc p q r := PathDataIso.hom_ext (Category.assoc p.iso.hom q.iso.hom r.iso.hom)
  inv := PathDataIso.inv
  inv_comp p := PathDataIso.hom_ext p.iso.inv_hom_id
  comp_inv p := PathDataIso.hom_ext p.iso.hom_inv_id

@[simp]
theorem abSES_id_iso {B A : AddCommGrpCat.{u}} (E : AbSES B A) :
    (𝟙 E : PathDataIso E E).iso = Iso.refl E.middle :=
  rfl

@[simp]
theorem abSES_comp_iso {B A : AddCommGrpCat.{u}} {E F G : AbSES B A}
    (p : E ⟶ F) (q : F ⟶ G) : (p ≫ q).iso = p.iso ≪≫ q.iso :=
  rfl

@[simp]
theorem abSES_inv_iso {B A : AddCommGrpCat.{u}} {E F : AbSES B A} (p : E ⟶ F) :
    (Groupoid.inv p).iso = p.iso.symm :=
  rfl

/-- Equivalence between groupoid isomorphisms `E ≅ F` in `AbSES B A` and `PathDataIso E F`. -/
def abSESIsoEquivPathDataIso {B A : AddCommGrpCat.{u}} (E F : AbSES B A) :
    (E ≅ F) ≃ PathDataIso E F where
  toFun e := e.hom
  invFun p :=
    { hom := p
      inv := p.inv
      hom_inv_id := PathDataIso.hom_ext p.iso.hom_inv_id
      inv_hom_id := PathDataIso.hom_ext p.iso.inv_hom_id }
  left_inv e := by
    ext
    rfl
  right_inv _ := rfl

@[simp]
theorem abSESIsoEquivPathDataIso_apply {B A : AddCommGrpCat.{u}} (E F : AbSES B A) (e : E ≅ F) :
    abSESIsoEquivPathDataIso E F e = e.hom :=
  rfl

@[simp]
theorem abSESIsoEquivPathDataIso_symm_apply_hom {B A : AddCommGrpCat.{u}} (E F : AbSES B A)
    (p : PathDataIso E F) : ((abSESIsoEquivPathDataIso E F).symm p).hom = p :=
  rfl

@[simp]
theorem abSESIsoEquivPathDataIso_symm_apply_inv {B A : AddCommGrpCat.{u}} (E F : AbSES B A)
    (p : PathDataIso E F) : ((abSESIsoEquivPathDataIso E F).symm p).inv = p.inv :=
  rfl

/-- Equivalence between groupoid isomorphisms `E ≅ F` in `AbSES B A` and `PathData E F`,
combining the groupoid structure with the short five lemma. -/
noncomputable def abSESIsoEquivPathData {B A : AddCommGrpCat.{u}} (E F : AbSES B A) :
    (E ≅ F) ≃ PathData E F :=
  (abSESIsoEquivPathDataIso E F).trans (pathDataIsoEquivPathData E F)

@[simp]
theorem abSESIsoEquivPathData_apply {B A : AddCommGrpCat.{u}} (E F : AbSES B A) (e : E ≅ F) :
    abSESIsoEquivPathData E F e = e.hom.toPathData :=
  rfl

@[simp]
theorem abSESIsoEquivPathData_symm_apply_hom {B A : AddCommGrpCat.{u}} (E F : AbSES B A)
    (p : PathData E F) : ((abSESIsoEquivPathData E F).symm p).hom = p.toPathDataIso :=
  rfl

/-- The pointed groupoid of short exact sequences `AbSES B A`, pointed at `AbSES.trivial B A`. -/
noncomputable def abSESPointedGroupoid (B A : AddCommGrpCat.{u}) :
    PointedGroupoid.{u + 1, u} where
  carrier := AbSES B A
  pt := AbSES.trivial B A

@[simp]
theorem abSESPointedGroupoid_carrier (B A : AddCommGrpCat.{u}) :
    (abSESPointedGroupoid B A).carrier = AbSES B A :=
  rfl

@[simp]
theorem abSESPointedGroupoid_pt (B A : AddCommGrpCat.{u}) :
    (abSESPointedGroupoid B A).pt = AbSES.trivial B A :=
  rfl

/-- The set `Ext1 B A` of isomorphism classes of short exact sequences `0 → A → E → B → 0`,
defined as the connected components `π₀` of `abSESPointedGroupoid B A`. -/
def Ext1 (B A : AddCommGrpCat.{u}) : Type (u + 1) :=
  pi0 (abSESPointedGroupoid B A)

noncomputable instance instInhabitedExt1 (B A : AddCommGrpCat.{u}) : Inhabited (Ext1 B A) :=
  PointedGroupoid.instInhabitedPi0 (abSESPointedGroupoid B A)

/-- The extension class in `Ext1 B A` represented by `E : AbSES B A`. -/
noncomputable def Ext1.mk {B A : AddCommGrpCat.{u}} (E : AbSES B A) : Ext1 B A :=
  Quotient.mk (pi0Setoid (abSESPointedGroupoid B A)) E

/-- Every element of `Ext1 B A` is represented by some short exact sequence `E : AbSES B A`. -/
theorem Ext1.exists_rep {B A : AddCommGrpCat.{u}} (x : Ext1 B A) :
    ∃ E : AbSES B A, Ext1.mk E = x :=
  Quotient.exists_rep x

/-- Two short exact sequences represent the same element of `Ext1 B A` if and only if there is a
`PathDataIso` between them. -/
theorem Ext1.mk_eq_mk_iff {B A : AddCommGrpCat.{u}} {E F : AbSES B A} :
    Ext1.mk E = Ext1.mk F ↔ Nonempty (PathDataIso E F) :=
  pi0_mk_eq_mk_iff

/-- Two short exact sequences represent the same element of `Ext1 B A` if and only if they are
isomorphic in the groupoid `AbSES B A`. -/
theorem Ext1.mk_eq_mk_iff_iso {B A : AddCommGrpCat.{u}} {E F : AbSES B A} :
    Ext1.mk E = Ext1.mk F ↔ Nonempty (E ≅ F) :=
  Ext1.mk_eq_mk_iff.trans (abSESIsoEquivPathDataIso E F).symm.nonempty_congr

/-- Two short exact sequences represent the same element of `Ext1 B A` if and only if there is a
`PathData` between them. -/
theorem Ext1.mk_eq_mk_iff_pathData {B A : AddCommGrpCat.{u}} {E F : AbSES B A} :
    Ext1.mk E = Ext1.mk F ↔ Nonempty (PathData E F) :=
  Ext1.mk_eq_mk_iff.trans (pathDataIsoEquivPathData E F).nonempty_congr

/-- The basepoint of `Ext1 B A`, represented by the trivial short exact sequence. -/
noncomputable def Ext1.pt (B A : AddCommGrpCat.{u}) : Ext1 B A :=
  pi0Pt (abSESPointedGroupoid B A)

/-- The class of `AbSES.trivial B A` equals the basepoint `Ext1.pt B A`. -/
@[simp]
theorem Ext1.mk_trivial (B A : AddCommGrpCat.{u}) :
    Ext1.mk (AbSES.trivial B A) = Ext1.pt B A :=
  rfl

/-- An extension class `Ext1.mk E` equals the basepoint `Ext1.pt B A` if and only if `E`
splits. -/
theorem Ext1.mk_eq_pt_iff_splits {B A : AddCommGrpCat.{u}} (E : AbSES B A) :
    Ext1.mk E = Ext1.pt B A ↔ E.Splits := by
  rw [← Ext1.mk_trivial, Ext1.mk_eq_mk_iff, E.splits_iff_exists_iso_trivial]
  constructor
  · rintro ⟨p⟩
    exact ⟨p.iso, p.comm_left, p.comm_right⟩
  · rintro ⟨φ, hleft, hright⟩
    exact ⟨⟨φ, hleft, hright⟩⟩

end GroupoidAndExt1

section Retakh

variable {B A : AddCommGrpCat.{u}}

/-- The unipotent endomorphism `𝟙 (A ⊞ B) + biprod.snd ≫ φ ≫ biprod.inl` on `A ⊞ B` associated
to a homomorphism `φ : B ⟶ A`. -/
noncomputable def retakhForwardHom (φ : B ⟶ A) : A ⊞ B ⟶ A ⊞ B :=
  𝟙 (A ⊞ B) + biprod.snd ≫ φ ≫ biprod.inl

@[simp]
theorem retakhForwardHom_zero : retakhForwardHom (0 : B ⟶ A) = 𝟙 (A ⊞ B) := by
  simp [retakhForwardHom]

theorem retakhForwardHom_comp (φ ψ : B ⟶ A) :
    retakhForwardHom φ ≫ retakhForwardHom ψ = retakhForwardHom (φ + ψ) := by
  dsimp [retakhForwardHom]
  rw [Preadditive.comp_add, Preadditive.add_comp, Preadditive.add_comp, Category.id_comp,
    Category.comp_id]
  have h0 : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd = 0 := biprod.inl_snd
  have hcross :
      (biprod.snd ≫ φ ≫ biprod.inl) ≫ (biprod.snd ≫ ψ ≫ biprod.inl) =
        (0 : A ⊞ B ⟶ A ⊞ B) := by
    calc
      (biprod.snd ≫ φ ≫ biprod.inl) ≫ (biprod.snd ≫ ψ ≫ biprod.inl)
          = biprod.snd ≫ φ ≫ ((biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd) ≫ ψ ≫ biprod.inl := by
            simp only [Category.assoc]
      _ = 0 := by rw [h0]; simp
  rw [hcross, add_zero, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp]
  abel

theorem retakhForwardHom_comp_neg (φ : B ⟶ A) :
    retakhForwardHom φ ≫ retakhForwardHom (-φ) = 𝟙 (A ⊞ B) := by
  rw [retakhForwardHom_comp, add_neg_cancel, retakhForwardHom_zero]

theorem retakhForwardHom_neg_comp (φ : B ⟶ A) :
    retakhForwardHom (-φ) ≫ retakhForwardHom φ = 𝟙 (A ⊞ B) := by
  rw [retakhForwardHom_comp, neg_add_cancel, retakhForwardHom_zero]

theorem retakhForwardHom_inl (φ : B ⟶ A) :
    biprod.inl ≫ retakhForwardHom φ = biprod.inl := by
  dsimp [retakhForwardHom]
  rw [Preadditive.comp_add, Category.comp_id, biprod.inl_snd_assoc, Limits.zero_comp, add_zero]

theorem retakhForwardHom_snd (φ : B ⟶ A) :
    retakhForwardHom φ ≫ biprod.snd = biprod.snd := by
  dsimp [retakhForwardHom]
  rw [Preadditive.add_comp, Category.id_comp, Category.assoc, Category.assoc, biprod.inl_snd,
    Limits.comp_zero, Limits.comp_zero, add_zero]

/-- The automorphism of `A ⊞ B` associated to `φ : B ⟶ A`. -/
noncomputable def retakhForwardIso (φ : B ⟶ A) : A ⊞ B ≅ A ⊞ B where
  hom := retakhForwardHom φ
  inv := retakhForwardHom (-φ)
  hom_inv_id := retakhForwardHom_comp_neg φ
  inv_hom_id := retakhForwardHom_neg_comp φ

/-- The automorphism path data on `AbSES.trivial B A` induced by `φ : B ⟶ A`. -/
noncomputable def retakhForwardPathDataIso (φ : B ⟶ A) :
    PathDataIso (AbSES.trivial B A) (AbSES.trivial B A) where
  iso := retakhForwardIso φ
  comm_left := retakhForwardHom_inl φ
  comm_right := retakhForwardHom_snd φ

/-- The loop in `pi1 (abSESPointedGroupoid B A)` associated to `φ : B ⟶ A`. -/
noncomputable def retakhForward (φ : B ⟶ A) : pi1 (abSESPointedGroupoid B A) :=
  pi1.ofHom (retakhForwardPathDataIso φ)

theorem retakhForward_add (φ ψ : B ⟶ A) :
    retakhForward (φ + ψ) = retakhForward φ * retakhForward ψ := by
  apply pi1.ext
  apply PathDataIso.hom_ext
  exact (retakhForwardHom_comp φ ψ).symm

/-- The homomorphism `B ⟶ A` extracted from a loop `γ : pi1 (abSESPointedGroupoid B A)` at the
trivial short exact sequence. -/
noncomputable def retakhBackward (γ : pi1 (abSESPointedGroupoid B A)) : B ⟶ A :=
  let p : PathDataIso (AbSES.trivial B A) (AbSES.trivial B A) := γ.toHom
  biprod.inr ≫ p.iso.hom ≫ biprod.fst

theorem retakhBackward_retakhForward (φ : B ⟶ A) :
    retakhBackward (retakhForward φ) = φ := by
  change biprod.inr ≫ retakhForwardHom φ ≫ biprod.fst = φ
  dsimp [retakhForwardHom]
  rw [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, biprod.inr_fst, zero_add,
    ← Category.assoc, ← Category.assoc, biprod.inr_snd, Category.id_comp, Category.assoc,
    biprod.inl_fst, Category.comp_id]

private theorem retakhForwardHom_reconstruct (f : A ⊞ B ⟶ A ⊞ B)
    (hleft : biprod.inl ≫ f = biprod.inl) (hright : f ≫ biprod.snd = biprod.snd) :
    retakhForwardHom (biprod.inr ≫ f ≫ biprod.fst) = f := by
  apply biprod.hom_ext'
  · exact (retakhForwardHom_inl _).trans hleft.symm
  · have hlhs :
        biprod.inr ≫ retakhForwardHom (biprod.inr ≫ f ≫ biprod.fst) =
          biprod.inr + biprod.inr ≫ f ≫ biprod.fst ≫ biprod.inl := by
      dsimp [retakhForwardHom]
      rw [Preadditive.comp_add, Category.comp_id, biprod.inr_snd_assoc]
      simp only [Category.assoc]
    have hrhs :
        biprod.inr ≫ f =
          biprod.inr + biprod.inr ≫ f ≫ biprod.fst ≫ biprod.inl := by
      calc
        biprod.inr ≫ f
            = biprod.inr ≫ f ≫ 𝟙 (A ⊞ B) := by rw [Category.comp_id]
        _ = biprod.inr ≫ f ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
            rw [biprod.total]
        _ = biprod.inr ≫ f ≫ biprod.fst ≫ biprod.inl +
              biprod.inr ≫ (f ≫ biprod.snd) ≫ biprod.inr := by
            rw [Preadditive.comp_add, Preadditive.comp_add]
            simp only [Category.assoc]
        _ = biprod.inr ≫ f ≫ biprod.fst ≫ biprod.inl + biprod.inr := by
            rw [hright, biprod.inr_snd_assoc]
        _ = biprod.inr + biprod.inr ≫ f ≫ biprod.fst ≫ biprod.inl := by
            rw [add_comm]
    rw [hlhs, hrhs]

theorem retakhForward_retakhBackward (γ : pi1 (abSESPointedGroupoid B A)) :
    retakhForward (retakhBackward γ) = γ := by
  apply pi1.ext
  apply PathDataIso.hom_ext
  let p : PathDataIso (AbSES.trivial B A) (AbSES.trivial B A) := γ.toHom
  exact retakhForwardHom_reconstruct p.iso.hom p.comm_left p.comm_right

/-- Retakh's group isomorphism identifying `Multiplicative (B ⟶ A)` with the fundamental group
`pi1 (abSESPointedGroupoid B A)` at the trivial short exact sequence. -/
noncomputable def retakhMulEquiv (B A : AddCommGrpCat.{u}) :
    Multiplicative (B ⟶ A) ≃* pi1 (abSESPointedGroupoid B A) where
  toFun φ := retakhForward (Multiplicative.toAdd φ)
  invFun γ := Multiplicative.ofAdd (retakhBackward γ)
  left_inv φ := by
    simp [retakhBackward_retakhForward]
  right_inv γ := retakhForward_retakhBackward γ
  map_mul' φ ψ := retakhForward_add (Multiplicative.toAdd φ) (Multiplicative.toAdd ψ)

@[simp]
theorem retakhMulEquiv_apply (B A : AddCommGrpCat.{u}) (φ : Multiplicative (B ⟶ A)) :
    retakhMulEquiv B A φ = retakhForward (Multiplicative.toAdd φ) :=
  rfl

@[simp]
theorem retakhMulEquiv_symm_apply (B A : AddCommGrpCat.{u})
    (γ : pi1 (abSESPointedGroupoid B A)) :
    (retakhMulEquiv B A).symm γ = Multiplicative.ofAdd (retakhBackward γ) :=
  rfl

/-- Additive form of Retakh's isomorphism identifying `B ⟶ A` with
`Additive (pi1 (abSESPointedGroupoid B A))`. -/
noncomputable def retakhAddEquiv (B A : AddCommGrpCat.{u}) :
    (B ⟶ A) ≃+ Additive (pi1 (abSESPointedGroupoid B A)) where
  toFun φ := Additive.ofMul (retakhForward φ)
  invFun γ := retakhBackward (Additive.toMul γ)
  left_inv φ := retakhBackward_retakhForward φ
  right_inv γ := by
    simp [retakhForward_retakhBackward]
  map_add' φ ψ := by
    rw [retakhForward_add, ofMul_mul]

@[simp]
theorem retakhAddEquiv_apply (B A : AddCommGrpCat.{u}) (φ : B ⟶ A) :
    retakhAddEquiv B A φ = Additive.ofMul (retakhForward φ) :=
  rfl

@[simp]
theorem retakhAddEquiv_symm_apply (B A : AddCommGrpCat.{u})
    (γ : Additive (pi1 (abSESPointedGroupoid B A))) :
    (retakhAddEquiv B A).symm γ = retakhBackward (Additive.toMul γ) :=
  rfl

/-- In Lean 4's non-univalent type theory (with UIP), strict kernel identity `E = E` (`Prop`, hence
subsingleton) cannot be equivalent to `PathDataIso E E` in general: for `B = A = ZMod 2`,
`AbSES.trivial` admits two distinct automorphisms
`retakhForwardPathDataIso 0 ≠ retakhForwardPathDataIso (𝟙 _)`, whereas groupoid isomorphism
satisfies `(E ≅ F) ≃ PathDataIso E F ≃ PathData E F`. -/
theorem not_nonempty_eq_equiv_pathDataIso :
    ¬ Nonempty
      ((AbSES.trivial (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)) =
          AbSES.trivial (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2))) ≃
        PathDataIso
          (AbSES.trivial (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)))
          (AbSES.trivial (AddCommGrpCat.of (ZMod 2)) (AddCommGrpCat.of (ZMod 2)))) := by
  rintro ⟨e⟩
  let Z2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
  let p0 : PathDataIso (AbSES.trivial Z2 Z2) (AbSES.trivial Z2 Z2) :=
    retakhForwardPathDataIso (0 : Z2 ⟶ Z2)
  let p1 : PathDataIso (AbSES.trivial Z2 Z2) (AbSES.trivial Z2 Z2) :=
    retakhForwardPathDataIso (𝟙 Z2)
  have hp : p0 = p1 := e.symm.injective (Subsingleton.elim (e.symm p0) (e.symm p1))
  have hloop : retakhForward (0 : Z2 ⟶ Z2) = retakhForward (𝟙 Z2) := by
    apply pi1.ext
    exact hp
  have hhom : (0 : Z2 ⟶ Z2) = 𝟙 Z2 := by
    have := congrArg retakhBackward hloop
    simpa only [retakhBackward_retakhForward] using this
  have h1 : (0 : ZMod 2) = (1 : ZMod 2) :=
    congrArg (fun f : Z2 ⟶ Z2 ↦ f (1 : ZMod 2)) hhom
  exact zero_ne_one h1

end Retakh

section Projective

private def pullbackSubgroup {P A B : AddCommGrpCat.{u}} (f : P ⟶ B) (e : A ⟶ B) :
    AddSubgroup (A × P) where
  carrier := { x : A × P | e x.1 = f x.2 }
  zero_mem' := by
    change e 0 = f 0
    simp
  add_mem' {x y} hx hy := by
    change e x.1 = f x.2 at hx
    change e y.1 = f y.2 at hy
    change e (x.1 + y.1) = f (x.2 + y.2)
    simp [hx, hy]
  neg_mem' {x} hx := by
    change e x.1 = f x.2 at hx
    change e (-x.1) = f (-x.2)
    simp [hx]

private def pullbackExtension {P A B : AddCommGrpCat.{u}} (f : P ⟶ B) (e : A ⟶ B)
    (he : Function.Surjective e) : AbSES P (AddCommGrpCat.of e.hom.ker) where
  middle := AddCommGrpCat.of (pullbackSubgroup f e)
  inclusion := AddCommGrpCat.ofHom
    { toFun := fun k ↦ ⟨(k.1, 0), by
        change e k.1 = f 0
        rw [map_zero]
        exact k.2⟩
      map_zero' := by
        apply Subtype.ext
        rfl
      map_add' := fun k₁ k₂ ↦ by
        apply Subtype.ext
        ext <;> simp }
  projection := AddCommGrpCat.ofHom
    { toFun := fun x ↦ x.1.2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  inclusion_injective := fun k₁ k₂ h ↦ by
    have h1 : k₁.1 = k₂.1 := congrArg (fun x : pullbackSubgroup f e ↦ x.1.1) h
    exact Subtype.ext h1
  projection_surjective := fun p ↦ by
    obtain ⟨a, ha⟩ := he (f p)
    exact ⟨⟨(a, p), ha⟩, rfl⟩
  range_inclusion_eq_ker_projection := by
    ext x
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.mem_range, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨k, rfl⟩
      rfl
    · intro hx
      have hker : x.1.1 ∈ e.hom.ker := by
        rw [AddMonoidHom.mem_ker, x.2, hx, map_zero]
      refine ⟨⟨x.1.1, hker⟩, Subtype.ext (Prod.ext rfl hx.symm)⟩

/-- An abelian group `P` is projective (in the canonical sense of `CategoryTheory.Projective`)
if and only if `Ext1 P A` is subsingleton for every abelian group `A`. -/
theorem projective_iff_forall_ext1_subsingleton (P : AddCommGrpCat.{u}) :
    CategoryTheory.Projective P ↔ ∀ A : AddCommGrpCat.{u}, Subsingleton (Ext1 P A) := by
  constructor
  · intro hP A
    refine ⟨fun x y ↦ ?_⟩
    suffices hpt : ∀ z : Ext1 P A, z = Ext1.pt P A from (hpt x).trans (hpt y).symm
    intro z
    obtain ⟨E, rfl⟩ := Ext1.exists_rep z
    rw [Ext1.mk_eq_pt_iff_splits]
    have : Epi E.projection := E.epi_projection
    exact CategoryTheory.Projective.factors (𝟙 P) E.projection
  · intro hExt
    refine ⟨fun {A B} f e he ↦ ?_⟩
    have hsurj : Function.Surjective e := (AddCommGrpCat.epi_iff_surjective e).mp he
    let E := pullbackExtension f e hsurj
    have hsub := hExt (AddCommGrpCat.of e.hom.ker)
    have hpt : Ext1.mk E = Ext1.pt P (AddCommGrpCat.of e.hom.ker) := Subsingleton.elim _ _
    obtain ⟨s, hs⟩ := (Ext1.mk_eq_pt_iff_splits E).mp hpt
    refine ⟨AddCommGrpCat.ofHom
      { toFun := fun p ↦ (s p).1.1
        map_zero' := by
          change (s 0).1.1 = 0
          rw [map_zero]
          rfl
        map_add' := fun p₁ p₂ ↦ by
          change (s (p₁ + p₂)).1.1 = (s p₁).1.1 + (s p₂).1.1
          rw [map_add]
          rfl }, ?_⟩
    refine AddCommGrpCat.ext fun p ↦ ?_
    have hsp : (s p).1.2 = p :=
      congrArg (fun g : P ⟶ P ↦ g p) hs
    change e (s p).1.1 = f p
    rw [(s p).2, hsp]

/-- Equivalent characterization of `CategoryTheory.Projective`: every class in `Ext1 P A` equals
the basepoint `Ext1.pt P A` for all `A`. -/
theorem projective_iff_forall_ext1_eq_pt (P : AddCommGrpCat.{u}) :
    CategoryTheory.Projective P ↔ ∀ (A : AddCommGrpCat.{u}) (x : Ext1 P A), x = Ext1.pt P A := by
  rw [projective_iff_forall_ext1_subsingleton]
  constructor
  · intro h A x
    have := h A
    exact Subsingleton.elim x (Ext1.pt P A)
  · intro h A
    exact ⟨fun x y ↦ (h A x).trans (h A y).symm⟩

/-- Every free abelian group `AddCommGrpCat.free.obj X` is projective in `AddCommGrpCat.{u}`. -/
scoped instance instProjectiveFree (X : Type u) :
    CategoryTheory.Projective (AddCommGrpCat.free.obj X) :=
  AddCommGrpCat.adj.map_projective X inferInstance

/-- The universe-lifted group of integers `ULift.{u} ℤ` is projective in `AddCommGrpCat.{u}`. -/
scoped instance instProjectiveULiftInt :
    CategoryTheory.Projective (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (CategoryTheory.Projective.projective_iff_preservesEpimorphisms_coyoneda_obj _).mpr
    (Functor.PreservesEpimorphisms.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)

/-- The group of integers `ℤ` is projective in `AddCommGrpCat.{0}`. -/
scoped instance instProjectiveInt : CategoryTheory.Projective (AddCommGrpCat.of ℤ) :=
  CategoryTheory.Projective.of_iso (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso
    instProjectiveULiftInt.{0}

/-- `Ext1 (AddCommGrpCat.of ℤ) A` is subsingleton for every abelian group `A`. -/
theorem subsingleton_ext1_int (A : AddCommGrpCat.{0}) :
    Subsingleton (Ext1 (AddCommGrpCat.of ℤ) A) :=
  (projective_iff_forall_ext1_subsingleton (AddCommGrpCat.of ℤ)).mp inferInstance A

/-- `Ext1 (AddCommGrpCat.of (ULift.{u} ℤ)) A` is subsingleton for every abelian group `A`. -/
theorem subsingleton_ext1_ulift_int (A : AddCommGrpCat.{u}) :
    Subsingleton (Ext1 (AddCommGrpCat.of (ULift.{u} ℤ)) A) :=
  (projective_iff_forall_ext1_subsingleton (AddCommGrpCat.of (ULift.{u} ℤ))).mp inferInstance A

/-- `Ext1 (AddCommGrpCat.free.obj X) A` is subsingleton for every type `X` and abelian group
`A`. -/
theorem subsingleton_ext1_free (X : Type u) (A : AddCommGrpCat.{u}) :
    Subsingleton (Ext1 (AddCommGrpCat.free.obj X) A) :=
  (projective_iff_forall_ext1_subsingleton (AddCommGrpCat.free.obj X)).mp inferInstance A

end Projective

end Papers.arxiv_2302_12678
