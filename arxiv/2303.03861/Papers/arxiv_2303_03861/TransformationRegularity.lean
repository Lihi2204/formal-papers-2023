module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mosarof Sarkar and Shubh N. Singh, "Semigroups of (linear) transformations whose restrictions
belong to a given semigroup", arXiv:2303.03861 (v1), https://arxiv.org/abs/2303.03861v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.LinearUnitRegular
public import Mathlib.Algebra.Group.Subsemigroup.Operations

import Mathlib.Tactic.NormNum

/-!
# Regular and Inverse Transformation Semigroups with Restricted Action

This module formalizes Konieczny's restriction transformation semigroup
$T_{\mathbb{S}(Y)}(X)$ in `(Function.End X)ᵐᵒᵖ` together with the regularity and
inverse-semigroup characterizations of Section 3 of Mosarof Sarkar and Shubh N. Singh,
*Semigroups of (linear) transformations whose restrictions belong to a given semigroup*
(`arXiv:2303.03861v1`).

## Main declarations

- `restrictEndOp`, `restrictTransSubsemigroup`, `restrictTransHom`, `surjective_restrictTransHom`,
  `restrictTransSubsemigroup_empty`, `restrictTransUnivMulEquiv`,
  `isVonNeumannRegularElem_restrictTransSubsemigroup_iff`,
  `isVonNeumannRegularElem_restrictTransSubsemigroup_iff_image`.
- `IsPermSubgroup`, `permSubsemigroup`, `isPermSubgroup_permSubsemigroup`,
  `isPermSubgroup_iff_exists_units_subgroup`, `isPermSubgroup_iff_exists_perm_subgroup`,
  `isRegular_restrictTransSubsemigroup_of_isPermSubgroup`, `isSubgroup_iff_isRegular`,
  `isPermSubgroup_iff_isRegular_of_forall_bijective`,
  `isPermSubgroup_iff_isRegular_of_forall_surjective`, `isRegular_restrictTransSubsemigroup_iff`.
- `hasUniqueInverses_restrictTransSubsemigroup_iff`.

## Source correspondence

- `main.tex` (`arXiv:2303.03861v1`), Section 1 (L92–93) and
  Section 3 (L206–417):
  - Section 1 (L92–93): `restrictTransSubsemigroup_empty`, `restrictTransUnivMulEquiv`.
  - Konieczny Prop. 2.1 & Thm. 2.2(1): `surjective_restrictTransHom`,
    `isVonNeumannRegularElem_restrictTransSubsemigroup_iff`.
  - : `isRegular_restrictTransSubsemigroup_of_isPermSubgroup`.
  - : `isSubgroup_iff_isRegular`,
    `isPermSubgroup_iff_isRegular_of_forall_bijective`,
    `isPermSubgroup_iff_isRegular_of_forall_surjective`.
  - : `isRegular_restrictTransSubsemigroup_iff`.
  - Unlabeled inverse-semigroup theorem (L346–352):
    `hasUniqueInverses_restrictTransSubsemigroup_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03861

open Semigroup Monoid

section RestrictionBasics

/-- For `f : Function.End X` satisfying `hf : Set.MapsTo f Y Y`, its restriction-corestriction
to `Y` viewed in `(Function.End Y)ᵐᵒᵖ`. -/
def restrictEndOp {X : Type*} {Y : Set X} (f : Function.End X) (hf : Set.MapsTo f Y Y) :
    (Function.End Y)ᵐᵒᵖ :=
  MulOpposite.op (hf.restrict f Y Y : Function.End Y)

/-- Definitional unfolding of `restrictEndOp`. -/
lemma restrictEndOp_def {X : Type*} {Y : Set X} (f : Function.End X) (hf : Set.MapsTo f Y Y) :
    restrictEndOp f hf = MulOpposite.op (hf.restrict f Y Y : Function.End Y) := rfl
/-- Evaluation of `(restrictEndOp f hf).unop` at a point of `Y`. -/
@[simp, grind =] theorem unop_restrictEndOp_apply {X : Type*} {Y : Set X}
    (f : Function.End X) (hf : Set.MapsTo f Y Y) (y : Y) :
    (restrictEndOp f hf).unop y = ⟨f y.1, hf y.2⟩ := rfl
/-- Restriction of the identity transformation `1 : Function.End X` to `Y` is `1`. -/
@[simp, grind =] theorem restrictEndOp_one {X : Type*} (Y : Set X) :
    restrictEndOp (1 : Function.End X) (Set.mapsTo_id Y) = 1 :=
  MulOpposite.unop_injective (funext fun _ ↦ rfl)
/-- Restriction of `id : Function.End X` to `Y` is `1`. -/
theorem restrictEndOp_id {X : Type*} (Y : Set X) :
    restrictEndOp (id : Function.End X) (Set.mapsTo_id Y) = 1 := restrictEndOp_one Y
/-- Restriction is multiplicative with respect to opposite composition. -/
@[simp, grind =] theorem restrictEndOp_comp {X : Type*} {Y : Set X} {f g : Function.End X}
    (hf : Set.MapsTo f Y Y) (hg : Set.MapsTo g Y Y) :
    restrictEndOp (g ∘ f) (hg.comp hf) = restrictEndOp f hf * restrictEndOp g hg :=
  MulOpposite.unop_injective (funext fun _ ↦ rfl)
/-- The embedded range of `(restrictEndOp f hf).unop` in `X` equals `f '' Y`. -/
theorem coe_image_range_unop_restrictEndOp {X : Type*} {Y : Set X}
    (f : Function.End X) (hf : Set.MapsTo f Y Y) :
    Subtype.val '' Set.range (restrictEndOp f hf).unop = f '' Y := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨f y, hf hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
/-- Konieczny's restriction subsemigroup of `(Function.End X)ᵐᵒᵖ` determined by a subset
`Y : Set X` and a subsemigroup `S : Subsemigroup (Function.End Y)ᵐᵒᵖ`. -/
def restrictTransSubsemigroup {X : Type*} (Y : Set X) (S : Subsemigroup (Function.End Y)ᵐᵒᵖ) :
    Subsemigroup (Function.End X)ᵐᵒᵖ where
  carrier := {f : (Function.End X)ᵐᵒᵖ | ∃ hf : Set.MapsTo f.unop Y Y, restrictEndOp f.unop hf ∈ S}
  mul_mem' {f g} hf hg := by
    obtain ⟨hfY, hfS⟩ := hf; obtain ⟨hgY, hgS⟩ := hg
    refine ⟨hgY.comp hfY, ?_⟩
    change restrictEndOp (g.unop ∘ f.unop) (hgY.comp hfY) ∈ S
    rw [restrictEndOp_comp hfY hgY]; exact S.mul_mem hfS hgS
/-- Definitional unfolding of `restrictTransSubsemigroup`. -/
lemma restrictTransSubsemigroup_def {X : Type*} (Y : Set X)
    (S : Subsemigroup (Function.End Y)ᵐᵒᵖ) :
    (restrictTransSubsemigroup Y S : Set (Function.End X)ᵐᵒᵖ) =
      {f : (Function.End X)ᵐᵒᵖ | ∃ hf : Set.MapsTo f.unop Y Y, restrictEndOp f.unop hf ∈ S} := rfl
/-- Membership characterization for `restrictTransSubsemigroup`. -/
@[simp, grind =] theorem mem_restrictTransSubsemigroup_iff {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ restrictTransSubsemigroup Y S ↔
      ∃ hf : Set.MapsTo f.unop Y Y, restrictEndOp f.unop hf ∈ S := Iff.rfl

/-- Every element of `restrictTransSubsemigroup Y S` maps `Y` into `Y`. -/
theorem mapsTo_of_mem_restrictTransSubsemigroup {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} {f : (Function.End X)ᵐᵒᵖ}
    (hf : f ∈ restrictTransSubsemigroup Y S) : Set.MapsTo f.unop Y Y :=
  (mem_restrictTransSubsemigroup_iff.mp hf).1

/-- For `f ∈ restrictTransSubsemigroup Y S`, its restriction to `Y` lies in `S`. -/
theorem restrictEndOp_mem_of_mem_restrictTransSubsemigroup {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} {f : (Function.End X)ᵐᵒᵖ}
    (hf : f ∈ restrictTransSubsemigroup Y S) :
    restrictEndOp f.unop (mapsTo_of_mem_restrictTransSubsemigroup hf) ∈ S :=
  (mem_restrictTransSubsemigroup_iff.mp hf).2

private noncomputable def extendFun {X : Type*} (Y : Set X) (α : (Function.End Y)ᵐᵒᵖ)
    (g : X → X) : Function.End X := by
  classical
  exact fun x ↦ if hx : x ∈ Y then (α.unop ⟨x, hx⟩).1 else g x

private lemma extendFun_of_mem {X : Type*} {Y : Set X} (α : (Function.End Y)ᵐᵒᵖ) (g : X → X)
    {x : X} (hx : x ∈ Y) : extendFun Y α g x = (α.unop ⟨x, hx⟩).1 := by
  classical
  unfold extendFun
  simp only [hx, ↓reduceDIte]

private lemma extendFun_of_notMem {X : Type*} {Y : Set X} (α : (Function.End Y)ᵐᵒᵖ) (g : X → X)
    {x : X} (hx : x ∉ Y) : extendFun Y α g x = g x := by
  classical
  unfold extendFun
  simp only [hx, ↓reduceDIte]

private lemma mapsTo_extendFun {X : Type*} (Y : Set X) (α : (Function.End Y)ᵐᵒᵖ) (g : X → X) :
    Set.MapsTo (extendFun Y α g) Y Y := fun y hy ↦ by
  rw [extendFun_of_mem α g hy]; exact (α.unop ⟨y, hy⟩).2

private lemma restrictEndOp_extendFun {X : Type*} (Y : Set X) (α : (Function.End Y)ᵐᵒᵖ)
    (g : X → X) : restrictEndOp (extendFun Y α g) (mapsTo_extendFun Y α g) = α :=
  MulOpposite.unop_injective (funext fun ⟨_, hy⟩ ↦ Subtype.ext (extendFun_of_mem α g hy))

private noncomputable def extendMem {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} {α : (Function.End Y)ᵐᵒᵖ} (hα : α ∈ S)
    (g : X → X) : restrictTransSubsemigroup Y S :=
  ⟨MulOpposite.op (extendFun Y α g), mem_restrictTransSubsemigroup_iff.mpr
    ⟨mapsTo_extendFun Y α g, by
      change restrictEndOp (extendFun Y α g) (mapsTo_extendFun Y α g) ∈ S
      rw [restrictEndOp_extendFun]; exact hα⟩⟩

/-- The canonical restriction semigroup homomorphism from `restrictTransSubsemigroup Y S`
to `S`. -/
def restrictTransHom {X : Type*} {Y : Set X} {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} :
    restrictTransSubsemigroup Y S →ₙ* S where
  toFun f :=
    ⟨restrictEndOp f.1.unop (mapsTo_of_mem_restrictTransSubsemigroup f.2),
      restrictEndOp_mem_of_mem_restrictTransSubsemigroup f.2⟩
  map_mul' _ _ := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))

/-- Definitional unfolding of `restrictTransHom`. -/
lemma restrictTransHom_def {X : Type*} {Y : Set X} {S : Subsemigroup (Function.End Y)ᵐᵒᵖ}
    (f : restrictTransSubsemigroup Y S) :
    (restrictTransHom f : S) =
      ⟨restrictEndOp f.1.unop (mapsTo_of_mem_restrictTransSubsemigroup f.2),
        restrictEndOp_mem_of_mem_restrictTransSubsemigroup f.2⟩ := rfl

/-- Evaluation of `((restrictTransHom f : S) : (Function.End Y)ᵐᵒᵖ).unop`. -/
@[simp, grind =] theorem unop_coe_restrictTransHom_apply {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (f : restrictTransSubsemigroup Y S) (y : Y) :
    ((restrictTransHom f : S) : (Function.End Y)ᵐᵒᵖ).unop y =
      ⟨f.1.unop y.1, mapsTo_of_mem_restrictTransSubsemigroup f.2 y.2⟩ := rfl

/-- Underlying `(Function.End Y)ᵐᵒᵖ` value of `restrictTransHom f`. -/
theorem coe_restrictTransHom_eq {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (f : restrictTransSubsemigroup Y S) :
    ((restrictTransHom f : S) : (Function.End Y)ᵐᵒᵖ) =
      restrictEndOp f.1.unop (mapsTo_of_mem_restrictTransSubsemigroup f.2) := rfl

private lemma restrictTransHom_extendMem {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} {α : (Function.End Y)ᵐᵒᵖ} (hα : α ∈ S)
    (g : X → X) : (restrictTransHom (extendMem hα g) : S) = ⟨α, hα⟩ :=
  Subtype.ext (restrictEndOp_extendFun Y α g)

/-- Surjectivity of `restrictTransHom` onto `S` (extending every self-map of `Y` by
fixing points outside `Y`). -/
theorem surjective_restrictTransHom {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} :
    Function.Surjective (restrictTransHom (Y := Y) (S := S)) := fun ⟨_, hαS⟩ ↦
  ⟨extendMem hαS id, restrictTransHom_extendMem hαS id⟩

/-- When `Y = ∅` and `S` is nonempty, `restrictTransSubsemigroup ∅ S` equals `⊤`. -/
theorem restrictTransSubsemigroup_empty {X : Type*}
    {S : Subsemigroup (Function.End (∅ : Set X))ᵐᵒᵖ}
    (hS : (S : Set (Function.End (∅ : Set X))ᵐᵒᵖ).Nonempty) :
    restrictTransSubsemigroup (∅ : Set X) S = ⊤ := by
  rw [Subsemigroup.eq_top_iff']; intro f; obtain ⟨α, hαS⟩ := hS
  have hEq : restrictEndOp f.unop (Set.mapsTo_empty f.unop ∅) = α :=
    MulOpposite.unop_injective (funext fun y ↦ False.elim y.2)
  exact mem_restrictTransSubsemigroup_iff.mpr ⟨Set.mapsTo_empty f.unop ∅, hEq ▸ hαS⟩

/-- When `Y = Set.univ`, `restrictTransHom` promotes to a multiplicative isomorphism
`restrictTransSubsemigroup Set.univ S ≃* S`. -/
def restrictTransUnivMulEquiv {X : Type*}
    (S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ) :
    restrictTransSubsemigroup (Set.univ : Set X) S ≃* S where
  toFun := restrictTransHom
  invFun α :=
    ⟨MulOpposite.op (fun x ↦ (α.1.unop ⟨x, Set.mem_univ x⟩).1),
      mem_restrictTransSubsemigroup_iff.mpr ⟨Set.mapsTo_univ _ _, by
        have hEq : restrictEndOp (fun x ↦ (α.1.unop ⟨x, Set.mem_univ x⟩).1)
            (Set.mapsTo_univ _ _) = α.1 := MulOpposite.unop_injective (funext fun ⟨_, _⟩ ↦ rfl)
        exact hEq ▸ α.2⟩⟩
  left_inv _ := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))
  right_inv _ := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))
  map_mul' := restrictTransHom.map_mul'

/-- Definitional unfolding of `restrictTransUnivMulEquiv`. -/
lemma restrictTransUnivMulEquiv_def {X : Type*}
    (S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ) :
    (restrictTransUnivMulEquiv S :
      restrictTransSubsemigroup (Set.univ : Set X) S → S) = restrictTransHom := rfl

/-- Forward application of `restrictTransUnivMulEquiv`. -/
@[simp, grind =] theorem restrictTransUnivMulEquiv_apply {X : Type*}
    (S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ)
    (f : restrictTransSubsemigroup (Set.univ : Set X) S) :
    restrictTransUnivMulEquiv S f = restrictTransHom f := rfl

/-- Backward application of `restrictTransUnivMulEquiv`. -/
@[simp, grind =] theorem unop_coe_restrictTransUnivMulEquiv_symm_apply {X : Type*}
    (S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ) (α : S) (x : X) :
    ((restrictTransUnivMulEquiv S).symm α).1.unop x = (α.1.unop ⟨x, Set.mem_univ x⟩).1 := rfl

/-- Characterization of von Neumann regular elements in `restrictTransSubsemigroup Y S`:
`f` is regular iff `restrictTransHom f` is regular in `S` and `Set.range f.1.unop ∩ Y` equals the
embedded range of `(restrictTransHom f).1.unop`. -/
theorem isVonNeumannRegularElem_restrictTransSubsemigroup_iff {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (f : restrictTransSubsemigroup Y S) :
    IsVonNeumannRegularElem f ↔
      IsVonNeumannRegularElem (restrictTransHom f) ∧
        Set.range f.1.unop ∩ Y = Subtype.val '' Set.range (restrictTransHom f).1.unop := by
  classical
  have hfY : Set.MapsTo f.1.unop Y Y := mapsTo_of_mem_restrictTransSubsemigroup f.2
  have hrange : Subtype.val '' Set.range (restrictTransHom f).1.unop = f.1.unop '' Y :=
    coe_image_range_unop_restrictEndOp f.1.unop hfY
  refine ⟨fun ⟨g, hfgf⟩ ↦ ⟨(isVonNeumannRegularElem_iff.mpr ⟨g, hfgf⟩).map restrictTransHom, ?_⟩,
    fun ⟨⟨β, hβ⟩, hEq⟩ ↦ ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, hzY⟩
      have hgY : Set.MapsTo g.1.unop Y Y := mapsTo_of_mem_restrictTransSubsemigroup g.2
      exact ⟨⟨f.1.unop (g.1.unop (f.1.unop x)), hfY (hgY hzY)⟩,
        ⟨⟨g.1.unop (f.1.unop x), hgY hzY⟩, rfl⟩,
        congrArg (fun γ : restrictTransSubsemigroup Y S ↦ γ.1.unop x) hfgf⟩
    · rw [hrange]; rintro _ ⟨y, hyY, rfl⟩; exact ⟨⟨y, rfl⟩, hfY hyY⟩
  · let outFn : X → X := fun x ↦ if hxR : x ∈ Set.range f.1.unop then Classical.choose hxR else x
    let gFun := extendFun Y β.1 outFn
    have hgY := mapsTo_extendFun Y β.1 outFn
    have hgres := restrictEndOp_extendFun Y β.1 outFn
    refine ⟨⟨MulOpposite.op gFun, mem_restrictTransSubsemigroup_iff.mpr ⟨hgY, ?_⟩⟩,
      Subtype.ext (MulOpposite.unop_injective (funext fun a ↦ ?_))⟩
    · change restrictEndOp gFun hgY ∈ S; rw [hgres]; exact β.2
    · change f.1.unop (gFun (f.1.unop a)) = f.1.unop a
      by_cases hfaY : f.1.unop a ∈ Y
      · obtain ⟨_, ⟨y, hyEq⟩, hy_val⟩ :=
          (hEq ▸ (⟨⟨a, rfl⟩, hfaY⟩ : f.1.unop a ∈ Set.range f.1.unop ∩ Y) :
            f.1.unop a ∈ Subtype.val '' Set.range (restrictTransHom f).1.unop)
        have hy_eq : f.1.unop y.1 = f.1.unop a := (congrArg Subtype.val hyEq).trans hy_val
        have hβpt : f.1.unop ((β.1.unop ⟨f.1.unop y.1, hfY y.2⟩).1) = f.1.unop y.1 :=
          congrArg (fun γ : S ↦ (γ.1.unop y).1) hβ
        calc f.1.unop (gFun (f.1.unop a)) = f.1.unop (gFun (f.1.unop y.1)) := by rw [hy_eq]
          _ = f.1.unop ((β.1.unop ⟨f.1.unop y.1, hfY y.2⟩).1) := by
              dsimp only [gFun]; rw [extendFun_of_mem β.1 outFn (hfY y.2)]
          _ = f.1.unop y.1 := hβpt
          _ = f.1.unop a := hy_eq
      · have hfaR : f.1.unop a ∈ Set.range f.1.unop := ⟨a, rfl⟩
        dsimp only [gFun]; rw [extendFun_of_notMem β.1 outFn hfaY]
        simpa only [outFn, hfaR, ↓reduceDIte] using Classical.choose_spec hfaR

/-- Image-based form of the regularity criterion in `restrictTransSubsemigroup Y S`. -/
theorem isVonNeumannRegularElem_restrictTransSubsemigroup_iff_image {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (f : restrictTransSubsemigroup Y S) :
    IsVonNeumannRegularElem f ↔
      IsVonNeumannRegularElem (restrictTransHom f) ∧ Set.range f.1.unop ∩ Y = f.1.unop '' Y := by
  rw [isVonNeumannRegularElem_restrictTransSubsemigroup_iff, coe_restrictTransHom_eq,
    coe_image_range_unop_restrictEndOp]

end RestrictionBasics

section PermSubgroupAndRegular

/-- A subsemigroup `S` of `(Function.End Z)ᵐᵒᵖ` is a *permutation subgroup* if it contains the
identity transformation and every element of `S` admits a two-sided inverse in `S`. -/
def IsPermSubgroup {Z : Type*} (S : Subsemigroup (Function.End Z)ᵐᵒᵖ) : Prop :=
  (1 : (Function.End Z)ᵐᵒᵖ) ∈ S ∧ ∀ f ∈ S, ∃ g ∈ S, f * g = 1 ∧ g * f = 1

/-- Definitional unfolding of `IsPermSubgroup`. -/
lemma isPermSubgroup_def {Z : Type*} (S : Subsemigroup (Function.End Z)ᵐᵒᵖ) :
    IsPermSubgroup S =
      ((1 : (Function.End Z)ᵐᵒᵖ) ∈ S ∧ ∀ f ∈ S, ∃ g ∈ S, f * g = 1 ∧ g * f = 1) := rfl

/-- Simp characterization of `IsPermSubgroup`. -/
@[simp, grind =] theorem isPermSubgroup_iff {Z : Type*}
    {S : Subsemigroup (Function.End Z)ᵐᵒᵖ} :
    IsPermSubgroup S ↔
      (1 : (Function.End Z)ᵐᵒᵖ) ∈ S ∧ ∀ f ∈ S, ∃ g ∈ S, f * g = 1 ∧ g * f = 1 := Iff.rfl

/-- `IsPermSubgroup S` holds iff `S` is the image of a subgroup of the unit group
`((Function.End Z)ᵐᵒᵖ)ˣ`. -/
theorem isPermSubgroup_iff_exists_units_subgroup {Z : Type*}
    {S : Subsemigroup (Function.End Z)ᵐᵒᵖ} :
    IsPermSubgroup S ↔
      ∃ H : Subgroup ((Function.End Z)ᵐᵒᵖ)ˣ,
        H.toSubmonoid.toSubsemigroup.map (Units.coeHom (Function.End Z)ᵐᵒᵖ).toMulHom = S := by
  refine ⟨fun ⟨h1, hinv⟩ ↦ ?_, ?_⟩
  · refine ⟨{ carrier := {u : ((Function.End Z)ᵐᵒᵖ)ˣ | (u : (Function.End Z)ᵐᵒᵖ) ∈ S}
              mul_mem' := fun ha hb ↦ S.mul_mem ha hb
              one_mem' := h1
              inv_mem' := fun {u} hu ↦ by
                obtain ⟨g, hgS, hug, _⟩ := hinv (u : (Function.End Z)ᵐᵒᵖ) hu
                have hg_eq : (↑u⁻¹ : (Function.End Z)ᵐᵒᵖ) = g := by
                  calc (↑u⁻¹ : (Function.End Z)ᵐᵒᵖ) = (↑u⁻¹ : (Function.End Z)ᵐᵒᵖ) * 1 :=
                        (mul_one _).symm
                    _ = ((↑u⁻¹ : (Function.End Z)ᵐᵒᵖ) * (u : (Function.End Z)ᵐᵒᵖ)) * g := by
                        rw [← hug, mul_assoc]
                    _ = g := by rw [u.inv_mul, one_mul]
                exact show (↑u⁻¹ : (Function.End Z)ᵐᵒᵖ) ∈ S from hg_eq ▸ hgS }, ?_⟩
    ext f
    simp only [Subsemigroup.mem_map, Subsemigroup.mem_mk, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, huS, hEq⟩ ↦ hEq ▸ huS, fun hfS ↦ ?_⟩
    obtain ⟨g, _, hfg, hgf⟩ := hinv f hfS
    exact ⟨⟨f, g, hfg, hgf⟩, hfS, rfl⟩
  · rintro ⟨H, rfl⟩
    refine ⟨⟨1, H.one_mem, rfl⟩, ?_⟩
    rintro _ ⟨u, huH, rfl⟩
    exact ⟨(↑u⁻¹ : (Function.End Z)ᵐᵒᵖ), ⟨u⁻¹, H.inv_mem huH, rfl⟩, u.mul_inv, u.inv_mul⟩

/-- `IsPermSubgroup S` holds iff `S` corresponds to a subgroup of `Equiv.Perm Z`. -/
theorem isPermSubgroup_iff_exists_perm_subgroup {Z : Type*}
    {S : Subsemigroup (Function.End Z)ᵐᵒᵖ} :
    IsPermSubgroup S ↔
      ∃ H : Subgroup (Equiv.Perm Z),
        (S : Set (Function.End Z)ᵐᵒᵖ) =
          (fun σ : Equiv.Perm Z ↦ MulOpposite.op (⇑σ : Function.End Z)) '' (H : Set (Equiv.Perm Z))
      := by
  refine ⟨fun ⟨h1, hinv⟩ ↦ ?_, ?_⟩
  · refine ⟨{ carrier := {σ : Equiv.Perm Z | MulOpposite.op (⇑σ : Function.End Z) ∈ S}
              mul_mem' := fun {σ τ} hσ hτ ↦ S.mul_mem hτ hσ
              one_mem' := h1
              inv_mem' := fun {σ} hσ ↦ by
                obtain ⟨g, hgS, hσg, _⟩ := hinv (MulOpposite.op (⇑σ : Function.End Z)) hσ
                have hg_eq : MulOpposite.op (⇑σ⁻¹ : Function.End Z) = g :=
                  MulOpposite.unop_injective (funext fun z ↦ by
                    have h1z : g.unop (σ (σ⁻¹ z)) = σ⁻¹ z :=
                      congrArg (fun γ : (Function.End Z)ᵐᵒᵖ ↦ γ.unop (σ⁻¹ z)) hσg
                    have hss : σ (σ⁻¹ z) = z :=
                      congrArg (fun p : Equiv.Perm Z ↦ p z) (mul_inv_cancel σ)
                    rw [hss] at h1z
                    exact h1z.symm)
                exact show MulOpposite.op (⇑σ⁻¹ : Function.End Z) ∈ S from hg_eq ▸ hgS }, ?_⟩
    ext f
    refine ⟨fun hfS ↦ ?_, fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸ hσ⟩
    obtain ⟨g, _, hfg, hgf⟩ := hinv f hfS
    have hbij : Function.Bijective f.unop :=
      Function.bijective_iff_has_inverse.mpr ⟨g.unop,
        fun x ↦ congrArg (fun γ : (Function.End Z)ᵐᵒᵖ ↦ γ.unop x) hfg,
        fun x ↦ congrArg (fun γ : (Function.End Z)ᵐᵒᵖ ↦ γ.unop x) hgf⟩
    refine ⟨Equiv.ofBijective f.unop hbij, ?_, MulOpposite.op_unop f⟩
    change MulOpposite.op (⇑(Equiv.ofBijective f.unop hbij) : Function.End Z) ∈ S
    have hEq : MulOpposite.op (⇑(Equiv.ofBijective f.unop hbij) : Function.End Z) = f :=
      MulOpposite.unop_injective (funext fun _ ↦ rfl)
    rw [hEq]
    exact hfS
  · rintro ⟨H, hS⟩
    refine ⟨SetLike.mem_coe.mp (hS ▸ ⟨1, H.one_mem, rfl⟩), fun f hfS ↦ ?_⟩
    have hfS' : f ∈ (S : Set (Function.End Z)ᵐᵒᵖ) := hfS
    rw [hS] at hfS'
    obtain ⟨σ, hσH, rfl⟩ := hfS'
    exact ⟨MulOpposite.op (⇑σ⁻¹ : Function.End Z),
      SetLike.mem_coe.mp (hS ▸ ⟨σ⁻¹, H.inv_mem hσH, rfl⟩),
      MulOpposite.unop_injective (funext fun z ↦ by
        change σ⁻¹ (σ z) = z; exact σ.symm_apply_apply z),
      MulOpposite.unop_injective (funext fun z ↦ by
        change σ (σ⁻¹ z) = z; exact σ.apply_symm_apply z)⟩

/-- The identity transformation belongs to every permutation subgroup. -/
theorem IsPermSubgroup.one_mem {Z : Type*} {S : Subsemigroup (Function.End Z)ᵐᵒᵖ}
    (hS : IsPermSubgroup S) : (1 : (Function.End Z)ᵐᵒᵖ) ∈ S :=
  hS.1

/-- Every element of a permutation subgroup `S` is a bijective self-map of `Z`. -/
theorem IsPermSubgroup.bijective {Z : Type*} {S : Subsemigroup (Function.End Z)ᵐᵒᵖ}
    (hS : IsPermSubgroup S) {f : (Function.End Z)ᵐᵒᵖ} (hf : f ∈ S) :
    Function.Bijective f.unop := by
  obtain ⟨g, _, hfg, hgf⟩ := hS.2 f hf
  exact Function.bijective_iff_has_inverse.mpr ⟨g.unop,
    fun z ↦ congrArg (fun γ : (Function.End Z)ᵐᵒᵖ ↦ γ.unop z) hfg,
    fun z ↦ congrArg (fun γ : (Function.End Z)ᵐᵒᵖ ↦ γ.unop z) hgf⟩

/-- Every element of a permutation subgroup `S` is a unit in `(Function.End Z)ᵐᵒᵖ`. -/
theorem IsPermSubgroup.isUnit {Z : Type*} {S : Subsemigroup (Function.End Z)ᵐᵒᵖ}
    (hS : IsPermSubgroup S) {f : (Function.End Z)ᵐᵒᵖ} (hf : f ∈ S) : IsUnit f := by
  rw [← MulOpposite.op_unop f, isUnit_endOp_iff_bijective]; exact hS.bijective hf

/-- Every permutation subgroup `S` is a regular semigroup. -/
theorem IsPermSubgroup.isRegular {Z : Type*} {S : Subsemigroup (Function.End Z)ᵐᵒᵖ}
    (hS : IsPermSubgroup S) : IsRegular S := by
  rintro ⟨f, hfS⟩; obtain ⟨g, hgS, hfg, _⟩ := hS.2 f hfS
  exact ⟨⟨g, hgS⟩, Subtype.ext (by change f * g * f = f; rw [hfg, one_mul])⟩

/-- The subsemigroup of `(Function.End Z)ᵐᵒᵖ` consisting of all bijective transformations. -/
def permSubsemigroup (Z : Type*) : Subsemigroup (Function.End Z)ᵐᵒᵖ where
  carrier := {f : (Function.End Z)ᵐᵒᵖ | Function.Bijective f.unop}
  mul_mem' hf hg := hg.comp hf

/-- Definitional unfolding of `permSubsemigroup`. -/
lemma permSubsemigroup_def (Z : Type*) :
    (permSubsemigroup Z : Set (Function.End Z)ᵐᵒᵖ) =
      {f : (Function.End Z)ᵐᵒᵖ | Function.Bijective f.unop} := rfl

/-- Membership characterization for `permSubsemigroup`. -/
@[simp, grind =] theorem mem_permSubsemigroup_iff {Z : Type*} {f : (Function.End Z)ᵐᵒᵖ} :
    f ∈ permSubsemigroup Z ↔ Function.Bijective f.unop := Iff.rfl

/-- `permSubsemigroup Z` is a permutation subgroup. -/
theorem isPermSubgroup_permSubsemigroup (Z : Type*) :
    IsPermSubgroup (permSubsemigroup Z) := by
  refine ⟨Function.bijective_id, fun f hf ↦ ?_⟩
  let e : Z ≃ Z := Equiv.ofBijective f.unop hf
  refine ⟨MulOpposite.op (⇑e.symm : Function.End Z), e.symm.bijective,
    MulOpposite.unop_injective (funext e.symm_apply_apply),
    MulOpposite.unop_injective (funext e.apply_symm_apply)⟩

/-- If `S` is a permutation subgroup of `(Function.End Y)ᵐᵒᵖ`, then
`restrictTransSubsemigroup Y S` is a regular semigroup. -/
theorem isRegular_restrictTransSubsemigroup_of_isPermSubgroup {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (hS : IsPermSubgroup S) :
    IsRegular (restrictTransSubsemigroup Y S) := by
  intro f
  rw [isVonNeumannRegularElem_restrictTransSubsemigroup_iff_image]
  refine ⟨hS.isRegular (restrictTransHom f), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨x, rfl⟩, hxY⟩
    obtain ⟨y, hy⟩ := (hS.bijective (restrictTransHom f).2).2 ⟨f.1.unop x, hxY⟩
    exact ⟨y.1, y.2, congrArg Subtype.val hy⟩
  · rintro _ ⟨y, hyY, rfl⟩
    exact ⟨⟨y, rfl⟩, mapsTo_of_mem_restrictTransSubsemigroup f.2 hyY⟩

/-- A nonempty subsemigroup `S` of a group `G` is the underlying subsemigroup of a subgroup of `G`
if and only if `S` is a regular semigroup. -/
theorem isSubgroup_iff_isRegular {G : Type*} [Group G] {S : Subsemigroup G}
    (hne : (S : Set G).Nonempty) :
    (∃ H : Subgroup G, H.toSubmonoid.toSubsemigroup = S) ↔ IsRegular S :=
  (isRegularSubsemigroup_iff_exists_subgroup hne).symm

/-- A nonempty subsemigroup `S` of `(Function.End Y)ᵐᵒᵖ` consisting of bijective self-maps is
regular iff it is a permutation subgroup. -/
theorem isPermSubgroup_iff_isRegular_of_forall_bijective {Y : Type*}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ}
    (hne : (S : Set (Function.End Y)ᵐᵒᵖ).Nonempty)
    (hbij : ∀ f ∈ S, Function.Bijective f.unop) :
    IsPermSubgroup S ↔ IsRegular S := by
  refine ⟨fun h ↦ h.isRegular, fun hreg ↦ ?_⟩
  let U : Subsemigroup ((Function.End Y)ᵐᵒᵖ)ˣ :=
    { carrier := {u : ((Function.End Y)ᵐᵒᵖ)ˣ | (u : (Function.End Y)ᵐᵒᵖ) ∈ S}
      mul_mem' := fun ha hb ↦ S.mul_mem ha hb }
  have hUne : (U : Set ((Function.End Y)ᵐᵒᵖ)ˣ).Nonempty := by
    obtain ⟨f, hfS⟩ := hne
    obtain ⟨u, hu⟩ := (isUnit_endOp_iff_bijective (X := Y)).mpr (hbij f hfS)
    have huf : (u : (Function.End Y)ᵐᵒᵖ) = f := hu.trans (MulOpposite.op_unop f)
    exact ⟨u, show (u : (Function.End Y)ᵐᵒᵖ) ∈ S from huf.symm ▸ hfS⟩
  have hUreg : IsRegular U := by
    rintro ⟨u, huS⟩
    obtain ⟨⟨v, hvS⟩, huv⟩ := hreg ⟨(u : (Function.End Y)ᵐᵒᵖ), huS⟩
    obtain ⟨w, hw⟩ := (isUnit_endOp_iff_bijective (X := Y)).mpr (hbij v hvS)
    have hvw : (w : (Function.End Y)ᵐᵒᵖ) = v := hw.trans (MulOpposite.op_unop v)
    refine ⟨⟨w, show (w : (Function.End Y)ᵐᵒᵖ) ∈ S from hvw.symm ▸ hvS⟩,
      Subtype.ext (Units.ext ?_)⟩
    change (u : (Function.End Y)ᵐᵒᵖ) * w.1 * u.1 = u.1
    rw [hvw]; exact congrArg Subtype.val huv
  obtain ⟨H, hHU⟩ := (isRegularSubsemigroup_iff_exists_subgroup hUne).mp hUreg
  have hmap : H.toSubmonoid.toSubsemigroup.map (Units.coeHom (Function.End Y)ᵐᵒᵖ).toMulHom = S := by
    ext f
    simp only [Subsemigroup.mem_map]
    refine ⟨fun ⟨u, huH, hEq⟩ ↦ hEq ▸ (show u ∈ U from hHU ▸ huH), fun hfS ↦ ?_⟩
    obtain ⟨u, hu⟩ := (isUnit_endOp_iff_bijective (X := Y)).mpr (hbij f hfS)
    have huf : (u : (Function.End Y)ᵐᵒᵖ) = f := hu.trans (MulOpposite.op_unop f)
    exact ⟨u, hHU ▸ (show (u : (Function.End Y)ᵐᵒᵖ) ∈ S from huf.symm ▸ hfS), huf⟩
  exact isPermSubgroup_iff_exists_units_subgroup.mpr ⟨H, hmap⟩

/-- A nonempty subsemigroup `S` of `(Function.End Y)ᵐᵒᵖ` consisting of surjective self-maps is
regular iff it is a permutation subgroup. -/
theorem isPermSubgroup_iff_isRegular_of_forall_surjective {Y : Type*}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ}
    (hne : (S : Set (Function.End Y)ᵐᵒᵖ).Nonempty)
    (hsurj : ∀ f ∈ S, Function.Surjective f.unop) :
    IsPermSubgroup S ↔ IsRegular S := by
  refine ⟨fun h ↦ h.isRegular, fun hreg ↦ ?_⟩
  refine (isPermSubgroup_iff_isRegular_of_forall_bijective hne fun f hfS ↦ ?_).mpr hreg
  have hu : IsUnit f := isUnit_of_mem_isRegularSubsemigroup_endOp_of_surjective hreg hsurj hfS
  rwa [← MulOpposite.op_unop f, isUnit_endOp_iff_bijective] at hu

/-- Characterization of regularity for `restrictTransSubsemigroup Y S`: when `S` is
nonempty, `restrictTransSubsemigroup Y S` is regular iff either `S` is a permutation subgroup or
`S` is regular and `Y = Set.univ`. -/
theorem isRegular_restrictTransSubsemigroup_iff {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ}
    (hS : (S : Set (Function.End Y)ᵐᵒᵖ).Nonempty) :
    IsRegular (restrictTransSubsemigroup Y S) ↔
      IsPermSubgroup S ∨ (IsRegular S ∧ Y = Set.univ) := by
  classical
  refine ⟨fun hreg ↦ ?_, ?_⟩
  · have hSreg : IsRegular S := hreg.of_surjective restrictTransHom surjective_restrictTransHom
    by_cases hG : IsPermSubgroup S
    · exact Or.inl hG
    · refine Or.inr ⟨hSreg, ?_⟩
      by_contra hYuniv
      have hex_nsurj : ∃ α ∈ S, ¬ Function.Surjective α.unop := by
        by_contra hall; push Not at hall
        exact hG ((isPermSubgroup_iff_isRegular_of_forall_surjective hS hall).mpr hSreg)
      obtain ⟨α, hαS, hαnsurj⟩ := hex_nsurj
      have hex_y0 : ∃ y₀ : Y, y₀ ∉ Set.range α.unop := by
        by_contra hall; push Not at hall; exact hαnsurj fun y ↦ hall y
      obtain ⟨y₀, hy₀⟩ := hex_y0
      have hex_x0 : ∃ x₀ : X, x₀ ∉ Y := by
        by_contra hall; push Not at hall; exact hYuniv (Set.eq_univ_iff_forall.mpr hall)
      obtain ⟨x₀, hx₀⟩ := hex_x0
      let f := extendMem hαS (fun _ ↦ y₀.1)
      have hf_reg := (isVonNeumannRegularElem_restrictTransSubsemigroup_iff f).mp (hreg f)
      have hy₀_mem : y₀.1 ∈ Set.range f.1.unop ∩ Y :=
        ⟨⟨x₀, extendFun_of_notMem α (fun _ ↦ y₀.1) hx₀⟩, y₀.2⟩
      rw [hf_reg.2, restrictTransHom_extendMem hαS (fun _ ↦ y₀.1)] at hy₀_mem
      obtain ⟨_, ⟨y, hy⟩, hy_val⟩ := hy₀_mem
      exact hy₀ ⟨y, Subtype.ext ((congrArg Subtype.val hy).trans hy_val)⟩
  · rintro (hG | ⟨hSreg, rfl⟩)
    · exact isRegular_restrictTransSubsemigroup_of_isPermSubgroup hG
    · exact ((restrictTransUnivMulEquiv S).isRegular_iff).mpr hSreg

end PermSubgroupAndRegular

section InverseSemigroupChar

private lemma exists_isIdempotentElem_of_isRegular {S : Type*} [Semigroup S]
    (hS : IsRegular S) (hne : Nonempty S) : ∃ e : S, IsIdempotentElem e := by
  obtain ⟨a⟩ := hne; obtain ⟨x, hx⟩ := hS a
  refine ⟨a * x, ?_⟩
  change (a * x) * (a * x) = a * x
  calc (a * x) * (a * x) = (a * x * a) * x := by simp only [mul_assoc]
    _ = a * x := by rw [hx.eq]

private lemma extendFun_isIdempotent_mem {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} {ε : (Function.End Y)ᵐᵒᵖ}
    (hεS : ε ∈ S) (hε_idem : IsIdempotentElem ε) {c : X}
    (hc : ∀ h : c ∈ Y, ε.unop ⟨c, h⟩ = ⟨c, h⟩) :
    ∃ f : restrictTransSubsemigroup Y S,
      (∀ x (hx : x ∈ Y), f.1.unop x = (ε.unop ⟨x, hx⟩).1) ∧
      (∀ x, x ∉ Y → f.1.unop x = c) ∧
      IsIdempotentElem f := by
  classical
  refine ⟨extendMem hεS (fun _ ↦ c),
    fun x hx ↦ extendFun_of_mem ε (fun _ ↦ c) hx,
    fun x hx ↦ extendFun_of_notMem ε (fun _ ↦ c) hx,
    Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))⟩
  change extendFun Y ε (fun _ ↦ c) (extendFun Y ε (fun _ ↦ c) x) = extendFun Y ε (fun _ ↦ c) x
  by_cases hx : x ∈ Y
  · rw [extendFun_of_mem ε _ hx, extendFun_of_mem ε _ (ε.unop ⟨x, hx⟩).2]
    exact congrArg (fun γ : (Function.End Y)ᵐᵒᵖ ↦ (γ.unop ⟨x, hx⟩).1) hε_idem.eq
  · rw [extendFun_of_notMem ε _ hx]
    by_cases hcY : c ∈ Y
    · rw [extendFun_of_mem ε _ hcY, hc hcY]
    · rw [extendFun_of_notMem ε _ hcY]

private lemma hasUniqueInverses_restrictTrans_mp {X : Type*} {Y : Set X} (hY : Y.Nonempty)
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (hS : (S : Set (Function.End Y)ᵐᵒᵖ).Nonempty)
    (hinv : HasUniqueInverses (restrictTransSubsemigroup Y S)) :
    HasUniqueInverses S ∧ (Y = Set.univ ∨ Cardinal.mk X = 2) := by
  classical
  refine ⟨hinv.of_surjective restrictTransHom surjective_restrictTransHom, ?_⟩
  by_cases hYuniv : Y = Set.univ
  · exact Or.inl hYuniv
  · refine Or.inr ?_
    obtain ⟨hreg, hcomm⟩ := hasUniqueInverses_iff_isRegular_and_comm.mp hinv
    have hSreg : IsRegular S := hreg.of_surjective restrictTransHom surjective_restrictTransHom
    obtain ⟨ε_sub, hε_idem⟩ := exists_isIdempotentElem_of_isRegular hSreg hS.to_subtype
    have hε_idem' : IsIdempotentElem (ε_sub : (Function.End Y)ᵐᵒᵖ) :=
      congrArg Subtype.val hε_idem.eq
    have hcompl_ne : (Yᶜ : Set X).Nonempty := by
      by_contra hbot; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hbot
      exact hYuniv hbot
    have hcompl_sub : (Yᶜ : Set X).Subsingleton := by
      intro x₁ hx₁ x₂ hx₂; by_contra hne
      obtain ⟨f₁, _, hf₁_out, hf₁_idem⟩ :=
        extendFun_isIdempotent_mem ε_sub.2 hε_idem' (fun h ↦ absurd h hx₁)
      obtain ⟨f₂, _, hf₂_out, hf₂_idem⟩ :=
        extendFun_isIdempotent_mem ε_sub.2 hε_idem' (fun h ↦ absurd h hx₂)
      have hmul_eq : f₂.1.unop (f₁.1.unop x₁) = f₁.1.unop (f₂.1.unop x₁) :=
        congrArg (fun γ : restrictTransSubsemigroup Y S ↦ γ.1.unop x₁) (hcomm hf₁_idem hf₂_idem)
      rw [hf₁_out x₁ hx₁, hf₂_out x₁ hx₁, hf₁_out x₂ hx₂] at hmul_eq
      exact hne hmul_eq.symm
    have hY_sub : Y.Subsingleton := by
      intro y₁ hy₁ y₂ hy₂; by_contra hne
      by_cases hRsub : (Set.range (ε_sub : (Function.End Y)ᵐᵒᵖ).unop).Subsingleton
      · have hex_w : ∃ w : Y, w ∉ Set.range (ε_sub : (Function.End Y)ᵐᵒᵖ).unop := by
          by_contra hall; push Not at hall
          exact hne (congrArg Subtype.val (hRsub (hall ⟨y₁, hy₁⟩) (hall ⟨y₂, hy₂⟩)))
        obtain ⟨w, hw⟩ := hex_w
        let h := extendMem ε_sub.2 (fun _ ↦ w.1)
        have hh_reg := (isVonNeumannRegularElem_restrictTransSubsemigroup_iff h).mp (hreg h)
        obtain ⟨z, hz⟩ := hcompl_ne
        have hw_mem : w.1 ∈ Set.range h.1.unop ∩ Y :=
          ⟨⟨z, extendFun_of_notMem ε_sub.1 (fun _ ↦ w.1) hz⟩, w.2⟩
        rw [hh_reg.2, restrictTransHom_extendMem ε_sub.2 (fun _ ↦ w.1)] at hw_mem
        obtain ⟨_, ⟨u, hu⟩, hu_val⟩ := hw_mem
        exact hw ⟨u, Subtype.ext ((congrArg Subtype.val hu).trans hu_val)⟩
      · rw [Set.not_subsingleton_iff] at hRsub
        obtain ⟨a, ha, b, hb, hab⟩ := hRsub
        have hε_fix : ∀ {c : Y}, c ∈ Set.range (ε_sub : (Function.End Y)ᵐᵒᵖ).unop →
            ∀ h : c.1 ∈ Y, (ε_sub : (Function.End Y)ᵐᵒᵖ).unop ⟨c.1, h⟩ = ⟨c.1, h⟩ := by
          rintro c ⟨u, rfl⟩ _
          exact congrArg (fun γ : (Function.End Y)ᵐᵒᵖ ↦ γ.unop u) hε_idem'.eq
        obtain ⟨f₁, hf₁_in, hf₁_out, hf₁_idem⟩ :=
          extendFun_isIdempotent_mem ε_sub.2 hε_idem' (hε_fix ha)
        obtain ⟨f₂, hf₂_in, hf₂_out, hf₂_idem⟩ :=
          extendFun_isIdempotent_mem ε_sub.2 hε_idem' (hε_fix hb)
        obtain ⟨z, hz⟩ := hcompl_ne
        have hmul_eq : f₂.1.unop (f₁.1.unop z) = f₁.1.unop (f₂.1.unop z) :=
          congrArg (fun γ : restrictTransSubsemigroup Y S ↦ γ.1.unop z) (hcomm hf₁_idem hf₂_idem)
        rw [hf₁_out z hz, hf₂_in a.1 a.2, hf₂_out z hz, hf₁_in b.1 b.2,
          congrArg Subtype.val (hε_fix ha a.2), congrArg Subtype.val (hε_fix hb b.2)] at hmul_eq
        exact hab (Subtype.ext hmul_eq)
    obtain ⟨y₀, hy₀⟩ := hY; obtain ⟨z₀, hz₀⟩ := hcompl_ne
    have hyz : y₀ ≠ z₀ := fun h ↦ hz₀ (h ▸ hy₀)
    have hall : ∀ x : X, x = y₀ ∨ x = z₀ := fun x ↦ by
      by_cases hx : x ∈ Y
      · exact Or.inl (hY_sub hx hy₀)
      · exact Or.inr (hcompl_sub hx hz₀)
    let e : X ≃ Fin 2 :=
      { toFun := fun x ↦ if x = y₀ then 0 else 1
        invFun := fun i ↦ if i = 0 then y₀ else z₀
        left_inv := fun x ↦ by
          rcases hall x with rfl | rfl
          · simp only [↓reduceIte]
          · simp only [hyz.symm, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        right_inv := fun i ↦ by
          fin_cases i
          · change (if (if (0 : Fin 2) = 0 then y₀ else z₀) = y₀ then (0 : Fin 2) else 1) = 0
            simp only [↓reduceIte]
          · change (if (if (1 : Fin 2) = 0 then y₀ else z₀) = y₀ then (0 : Fin 2) else 1) = 1
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [h10, ↓reduceIte, hyz.symm] }
    simpa only [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_ofNat,
      Cardinal.lift_ofNat] using Cardinal.mk_congr (e.trans Equiv.ulift.symm)

private lemma hasUniqueInverses_restrictTrans_mpr {X : Type*} {Y : Set X} (hY : Y.Nonempty)
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (hS : (S : Set (Function.End Y)ᵐᵒᵖ).Nonempty)
    (hSinv : HasUniqueInverses S) (hcase : Y = Set.univ ∨ Cardinal.mk X = 2) :
    HasUniqueInverses (restrictTransSubsemigroup Y S) := by
  classical
  rcases hcase with rfl | hcard
  · exact hSinv.of_surjective (restrictTransUnivMulEquiv S).symm
      (restrictTransUnivMulEquiv S).symm.surjective
  · by_cases hYuniv : Y = Set.univ
    · subst hYuniv
      exact hSinv.of_surjective (restrictTransUnivMulEquiv S).symm
        (restrictTransUnivMulEquiv S).symm.surjective
    · have hfinX : Finite X := Cardinal.lt_aleph0_iff_finite.mp
        (hcard ▸ (by norm_num : (2 : Cardinal) < Cardinal.aleph0))
      let _ : Fintype X := Fintype.ofFinite X
      have hcardX : Fintype.card X = 2 := Nat.cast_injective
        ((Cardinal.mk_fintype X).symm.trans hcard)
      obtain ⟨y₀, hy₀⟩ := hY
      have hcompl_ne : (Yᶜ : Set X).Nonempty := by
        by_contra hbot; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hbot
        exact hYuniv hbot
      obtain ⟨z₀, hz₀⟩ := hcompl_ne
      have hyz : y₀ ≠ z₀ := fun h ↦ hz₀ (h ▸ hy₀)
      have hall : ∀ x : X, x = y₀ ∨ x = z₀ := fun x ↦ by
        have huniv : ({y₀, z₀} : Finset X) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair hyz, hcardX])
        have hx : x ∈ ({y₀, z₀} : Finset X) := huniv ▸ Finset.mem_univ x
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
      have hY_sub : Y.Subsingleton := fun a ha b hb ↦ by
        rcases hall a with h1 | h1 <;> rcases hall b with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd (h2 ▸ hb) hz₀
        · exact absurd (h1 ▸ ha) hz₀
        · exact absurd (h1 ▸ ha) hz₀
      have hSubY : Subsingleton Y := ⟨fun a b ↦ Subtype.ext (hY_sub a.2 b.2)⟩
      have hsubEnd : Subsingleton (Function.End Y)ᵐᵒᵖ :=
        ⟨fun _ _ ↦ MulOpposite.unop_injective (funext fun _ ↦ Subsingleton.elim _ _)⟩
      have hG : IsPermSubgroup S := by
        obtain ⟨α₀, hα₀⟩ := hS
        refine ⟨(Subsingleton.elim (1 : (Function.End Y)ᵐᵒᵖ) α₀).symm ▸ hα₀,
          fun _ _ ↦ ⟨1, (Subsingleton.elim (1 : (Function.End Y)ᵐᵒᵖ) α₀).symm ▸ hα₀,
            Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      rw [hasUniqueInverses_iff_isRegular_and_comm]
      refine ⟨isRegular_restrictTransSubsemigroup_of_isPermSubgroup hG, fun e₁ e₂ _ _ ↦ ?_⟩
      apply Subtype.ext; apply MulOpposite.unop_injective; refine funext fun x ↦ ?_
      change e₂.1.unop (e₁.1.unop x) = e₁.1.unop (e₂.1.unop x)
      have he1y : e₁.1.unop y₀ = y₀ :=
        hY_sub (mapsTo_of_mem_restrictTransSubsemigroup e₁.2 hy₀) hy₀
      have he2y : e₂.1.unop y₀ = y₀ :=
        hY_sub (mapsTo_of_mem_restrictTransSubsemigroup e₂.2 hy₀) hy₀
      rcases hall x with rfl | hxz
      · rw [he1y, he2y, he1y]
      · rw [hxz]
        rcases hall (e₁.1.unop z₀) with h1 | h1 <;> rcases hall (e₂.1.unop z₀) with h2 | h2 <;>
          simp only [h1, h2, he1y, he2y]

/-- Characterization of when `restrictTransSubsemigroup Y S` is an inverse semigroup
(for nonempty `Y` and nonempty `S`): `restrictTransSubsemigroup Y S` has unique inverses iff `S`
has unique inverses and either `Y = Set.univ` or `Cardinal.mk X = 2`. -/
theorem hasUniqueInverses_restrictTransSubsemigroup_iff {X : Type*} {Y : Set X}
    (hY : Y.Nonempty) {S : Subsemigroup (Function.End Y)ᵐᵒᵖ}
    (hS : (S : Set (Function.End Y)ᵐᵒᵖ).Nonempty) :
    HasUniqueInverses (restrictTransSubsemigroup Y S) ↔
      HasUniqueInverses S ∧ (Y = Set.univ ∨ Cardinal.mk X = 2) :=
  ⟨hasUniqueInverses_restrictTrans_mp hY hS,
    fun ⟨hSinv, hcase⟩ ↦ hasUniqueInverses_restrictTrans_mpr hY hS hSinv hcase⟩

end InverseSemigroupChar

end Papers.arxiv_2303_03861
