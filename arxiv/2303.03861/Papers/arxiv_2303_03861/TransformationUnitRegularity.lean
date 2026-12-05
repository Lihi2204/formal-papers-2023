module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mosarof Sarkar and Shubh N. Singh, "Semigroups of (linear) transformations whose restrictions
belong to a given semigroup", arXiv:2303.03861 (v1), https://arxiv.org/abs/2303.03861v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2303_03861.TransformationRegularity

import Mathlib.Tactic.NormNum

/-!
# Kernel Transversals and Unit-Regularity of $T_{\mathbb{S}(Y)}(X)$

This module formalizes the second half of Section 3 of Mosarof Sarkar and Shubh N. Singh
(`arXiv:2303.03861v1`), establishing compatible kernel transversals, the monoid lift
`restrictTransSubmonoid` when $I_Y \in \mathbb{S}(Y)$, elementwise and global unit-regularity
criteria for $T_{\mathbb{S}(Y)}(X)$, and concrete non-vacuity and sharpness witnesses.

## Main declarations

- `exists_isTransversal_ker_and_preimage`, `exists_isTransversal_restrictTrans`.
- `submonoidOfOneMem`, `restrictTransSubmonoid`, `restrictTransMonoidHom`,
  `surjective_restrictTransMonoidHom`, `restrictTransUnivMonoidEquiv`,
  `isUnit_restrictTransSubmonoid_iff`, `IsPermSubgroup.isUnitRegular_submonoidOfOneMem`.
- `isUnitRegularElem_restrictTransSubmonoid_iff`,
  `isUnitRegular_restrictTransSubmonoid_of_isPermSubgroup`,
  `isUnitRegular_restrictTransSubmonoid_iff`.
- `isRegular_restrictTrans_fin4Lt2_perm`, `isUnitRegular_restrictTrans_fin4Lt2_perm`,
  `not_hasUniqueInverses_restrictTrans_fin4Lt2_perm`, `not_isRegular_restrictTrans_fin4Lt2_top`,
  `hasUniqueInverses_restrictTrans_fin2Zero_top`,
  `isRegular_and_not_isUnitRegular_restrictTrans_natLt2_perm`,
  `empty_subset_punit_hasUniqueInverses_ne_univ_card_ne_two`.

## Source correspondence

- `main.tex` (`arXiv:2303.03861v1`), Section 3 (L423–553):
  - : `exists_isTransversal_ker_and_preimage`,
    `exists_isTransversal_restrictTrans`.
  - : `isUnitRegularElem_restrictTransSubmonoid_iff`.
  - : `isUnitRegular_restrictTransSubmonoid_of_isPermSubgroup`.
  - Unlabeled unit-regularity theorem (L520–526): `isUnitRegular_restrictTransSubmonoid_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03861

open Semigroup Monoid

section TransversalsAndUnitRegular

/-- Every self-map `f : Function.End X` mapping `Y` into `Y` admits a kernel transversal
`T : Set X` such that `Subtype.val ⁻¹' T` is a kernel transversal of
`(restrictEndOp f hf).unop`. -/
theorem exists_isTransversal_ker_and_preimage {X : Type*} {Y : Set X} {f : Function.End X}
    (hf : Set.MapsTo f Y Y) :
    ∃ T : Set X, (Setoid.ker f).IsTransversal T ∧
      (Setoid.ker (restrictEndOp f hf).unop).IsTransversal (Subtype.val ⁻¹' T) := by
  classical
  obtain ⟨T₁, hT₁⟩ := Setoid.exists_isTransversal (Setoid.ker (restrictEndOp f hf).unop)
  let T₂ : Set X :=
    (fun z : {x : X // x ∈ Set.range f \ f '' Y} ↦ Classical.choose z.2.1) '' Set.univ
  let T : Set X := (Subtype.val '' T₁) ∪ T₂
  have hpre : Subtype.val ⁻¹' T = T₁ := by
    ext y; refine ⟨?_, fun hy ↦ Or.inl ⟨y, hy, rfl⟩⟩
    rintro (⟨y', hy', hy_eq⟩ | ⟨z, -, hz_eq⟩)
    · exact (Subtype.ext hy_eq) ▸ hy'
    · exact absurd ⟨y.1, y.2, hz_eq ▸ Classical.choose_spec z.2.1⟩ z.2.2
  refine ⟨T, ?_, hpre ▸ hT₁⟩
  rw [Setoid.isTransversal_ker_iff (f := f)]
  have ⟨hT₁_inj, hT₁_img⟩ := (Setoid.isTransversal_ker_iff (f := (restrictEndOp f hf).unop)).mp hT₁
  refine ⟨?_, Set.Subset.antisymm (Set.image_subset_range f T) ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hfeq
    rcases ht₁ with ⟨y₁, hy₁, rfl⟩ | ⟨z₁, -, rfl⟩ <;>
      rcases ht₂ with ⟨y₂, hy₂, rfl⟩ | ⟨z₂, -, rfl⟩
    · exact congrArg Subtype.val (hT₁_inj hy₁ hy₂ (Subtype.ext hfeq))
    · exact absurd ⟨y₁.1, y₁.2, hfeq.trans (Classical.choose_spec z₂.2.1)⟩ z₂.2.2
    · exact absurd ⟨y₂.1, y₂.2, hfeq.symm.trans (Classical.choose_spec z₁.2.1)⟩ z₁.2.2
    · have hz_eq : z₁ = z₂ := Subtype.ext
        ((Classical.choose_spec z₁.2.1).symm.trans (hfeq.trans (Classical.choose_spec z₂.2.1)))
      rw [hz_eq]
  · rintro _ ⟨a, rfl⟩
    by_cases hfa : f a ∈ f '' Y
    · obtain ⟨y, hyY, hy_eq⟩ := hfa
      have hy_range : ⟨f y, hf hyY⟩ ∈ Set.range (restrictEndOp f hf).unop := ⟨⟨y, hyY⟩, rfl⟩
      rw [← hT₁_img] at hy_range
      obtain ⟨t, htT₁, hft⟩ := hy_range
      exact ⟨t.1, Or.inl ⟨t, htT₁, rfl⟩, (congrArg Subtype.val hft).trans hy_eq⟩
    · exact ⟨Classical.choose (⟨a, rfl⟩ : f a ∈ Set.range f),
        Or.inr ⟨⟨f a, ⟨⟨a, rfl⟩, hfa⟩⟩, Set.mem_univ _, rfl⟩,
        Classical.choose_spec (⟨a, rfl⟩ : f a ∈ Set.range f)⟩

/-- Every element `f` of `restrictTransSubsemigroup Y S` admits a kernel transversal `T`
whose preimage in `Y` is a kernel transversal of `(restrictTransHom f).1.unop`. -/
theorem exists_isTransversal_restrictTrans {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (f : restrictTransSubsemigroup Y S) :
    ∃ T : Set X, (Setoid.ker f.1.unop).IsTransversal T ∧
      (Setoid.ker (restrictTransHom f).1.unop).IsTransversal (Subtype.val ⁻¹' T) :=
  exists_isTransversal_ker_and_preimage (mapsTo_of_mem_restrictTransSubsemigroup f.2)

/-- Promotes a subsemigroup `S ≤ M` of a monoid `M` containing `1` to a `Submonoid M`. -/
def submonoidOfOneMem {M : Type*} [Monoid M] (S : Subsemigroup M) (h1 : (1 : M) ∈ S) :
    Submonoid M where
  carrier := S
  mul_mem' := S.mul_mem'
  one_mem' := h1
/-- Definitional unfolding of `submonoidOfOneMem`. -/
lemma submonoidOfOneMem_def {M : Type*} [Monoid M] (S : Subsemigroup M) (h1 : (1 : M) ∈ S) :
    (submonoidOfOneMem S h1 : Set M) = S := rfl
/-- Membership characterization for `submonoidOfOneMem`. -/
@[simp, grind =] theorem mem_submonoidOfOneMem_iff {M : Type*} [Monoid M]
    {S : Subsemigroup M} (h1 : (1 : M) ∈ S) {x : M} :
    x ∈ submonoidOfOneMem S h1 ↔ x ∈ S := Iff.rfl
/-- If `1 ∈ S`, then `1 ∈ restrictTransSubsemigroup Y S`. -/
theorem one_mem_restrictTransSubsemigroup {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S) :
    (1 : (Function.End X)ᵐᵒᵖ) ∈ restrictTransSubsemigroup Y S :=
  mem_restrictTransSubsemigroup_iff.mpr
    ⟨Set.mapsTo_id Y, by simpa only [MulOpposite.unop_one, restrictEndOp_one] using h1⟩
/-- When `1 ∈ S`, Konieczny's restriction subsemigroup `restrictTransSubsemigroup Y S`
viewed as a `Submonoid (Function.End X)ᵐᵒᵖ`. -/
def restrictTransSubmonoid {X : Type*} (Y : Set X) (S : Subsemigroup (Function.End Y)ᵐᵒᵖ)
    (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S) : Submonoid (Function.End X)ᵐᵒᵖ :=
  submonoidOfOneMem (restrictTransSubsemigroup Y S) (one_mem_restrictTransSubsemigroup h1)
/-- Definitional unfolding of `restrictTransSubmonoid`. -/
lemma restrictTransSubmonoid_def {X : Type*} (Y : Set X)
    (S : Subsemigroup (Function.End Y)ᵐᵒᵖ) (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S) :
    (restrictTransSubmonoid Y S h1 : Set (Function.End X)ᵐᵒᵖ) =
      restrictTransSubsemigroup Y S := rfl
/-- Membership characterization for `restrictTransSubmonoid`. -/
@[simp, grind =] theorem mem_restrictTransSubmonoid_iff {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S)
    {f : (Function.End X)ᵐᵒᵖ} :
    f ∈ restrictTransSubmonoid Y S h1 ↔
      ∃ hf : Set.MapsTo f.unop Y Y, restrictEndOp f.unop hf ∈ S := Iff.rfl
/-- When `1 ∈ S`, the canonical restriction monoid homomorphism from
`restrictTransSubmonoid Y S h1` to `submonoidOfOneMem S h1`. -/
def restrictTransMonoidHom {X : Type*} {Y : Set X} {S : Subsemigroup (Function.End Y)ᵐᵒᵖ}
    (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S) :
    restrictTransSubmonoid Y S h1 →* submonoidOfOneMem S h1 where
  toFun f :=
    ⟨restrictEndOp f.1.unop (mapsTo_of_mem_restrictTransSubsemigroup f.2),
      restrictEndOp_mem_of_mem_restrictTransSubsemigroup f.2⟩
  map_one' := Subtype.ext (restrictEndOp_one Y)
  map_mul' _ _ := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))
/-- Definitional unfolding of `restrictTransMonoidHom`. -/
lemma restrictTransMonoidHom_def {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S)
    (f : restrictTransSubmonoid Y S h1) :
    (restrictTransMonoidHom h1 f : submonoidOfOneMem S h1) =
      ⟨restrictEndOp f.1.unop (mapsTo_of_mem_restrictTransSubsemigroup f.2),
        restrictEndOp_mem_of_mem_restrictTransSubsemigroup f.2⟩ := rfl
/-- Evaluation of `(restrictTransMonoidHom h1 f).1.unop` at a point of `Y`. -/
@[simp, grind =] theorem unop_coe_restrictTransMonoidHom_apply {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S)
    (f : restrictTransSubmonoid Y S h1) (y : Y) :
    ((restrictTransMonoidHom h1 f : submonoidOfOneMem S h1) : (Function.End Y)ᵐᵒᵖ).unop y =
      ⟨f.1.unop y.1, mapsTo_of_mem_restrictTransSubsemigroup f.2 y.2⟩ := rfl
/-- Surjectivity of `restrictTransMonoidHom`. -/
theorem surjective_restrictTransMonoidHom {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S) :
    Function.Surjective (restrictTransMonoidHom (Y := Y) h1) := by
  intro ⟨α, hαS⟩
  obtain ⟨⟨f, hf⟩, hEq⟩ := surjective_restrictTransHom (Y := Y) (S := S) ⟨α, hαS⟩
  exact ⟨⟨f, hf⟩, Subtype.ext (congrArg Subtype.val hEq)⟩
/-- When `Y = Set.univ` and `1 ∈ S`, `restrictTransMonoidHom` promotes to a monoid
isomorphism `restrictTransSubmonoid Set.univ S h1 ≃* submonoidOfOneMem S h1`. -/
def restrictTransUnivMonoidEquiv {X : Type*}
    {S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ}
    (h1 : (1 : (Function.End (Set.univ : Set X))ᵐᵒᵖ) ∈ S) :
    restrictTransSubmonoid (Set.univ : Set X) S h1 ≃* submonoidOfOneMem S h1 where
  toFun := restrictTransMonoidHom h1
  invFun α :=
    ⟨MulOpposite.op (fun x ↦ (α.1.unop ⟨x, Set.mem_univ x⟩).1),
      (mem_restrictTransSubmonoid_iff h1).mpr ⟨Set.mapsTo_univ _ _, by
        have hEq : restrictEndOp (fun x ↦ (α.1.unop ⟨x, Set.mem_univ x⟩).1)
            (Set.mapsTo_univ _ _) = α.1 := MulOpposite.unop_injective (funext fun ⟨_, _⟩ ↦ rfl)
        exact hEq ▸ α.2⟩⟩
  left_inv _ := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))
  right_inv _ := Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))
  map_mul' := (restrictTransMonoidHom h1).map_mul'
/-- Definitional unfolding of `restrictTransUnivMonoidEquiv`. -/
lemma restrictTransUnivMonoidEquiv_def {X : Type*}
    {S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ}
    (h1 : (1 : (Function.End (Set.univ : Set X))ᵐᵒᵖ) ∈ S) :
    (restrictTransUnivMonoidEquiv h1 :
      restrictTransSubmonoid (Set.univ : Set X) S h1 → submonoidOfOneMem S h1) =
      restrictTransMonoidHom h1 := rfl
/-- Forward application of `restrictTransUnivMonoidEquiv`. -/
@[simp, grind =] theorem restrictTransUnivMonoidEquiv_apply {X : Type*}
    {S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ}
    (h1 : (1 : (Function.End (Set.univ : Set X))ᵐᵒᵖ) ∈ S)
    (f : restrictTransSubmonoid (Set.univ : Set X) S h1) :
    restrictTransUnivMonoidEquiv h1 f = restrictTransMonoidHom h1 f := rfl
/-- Backward application of `restrictTransUnivMonoidEquiv`. -/
@[simp, grind =] theorem unop_coe_restrictTransUnivMonoidEquiv_symm_apply {X : Type*}
    {S : Subsemigroup (Function.End (Set.univ : Set X))ᵐᵒᵖ}
    (h1 : (1 : (Function.End (Set.univ : Set X))ᵐᵒᵖ) ∈ S)
    (α : submonoidOfOneMem S h1) (x : X) :
    ((restrictTransUnivMonoidEquiv h1).symm α).1.unop x =
      (α.1.unop ⟨x, Set.mem_univ x⟩).1 := rfl

/-- Characterization of units in `restrictTransSubmonoid Y S h1`: `g` is a unit iff
`g.1.unop` is bijective and `restrictTransMonoidHom h1 g` is a unit in
`submonoidOfOneMem S h1`. -/
theorem isUnit_restrictTransSubmonoid_iff {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S)
    (g : restrictTransSubmonoid Y S h1) :
    IsUnit g ↔ Function.Bijective g.1.unop ∧ IsUnit (restrictTransMonoidHom h1 g) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hbij, ⟨u₀, hu₀⟩⟩ ↦ ?_⟩
  · refine ⟨?_, IsUnit.map (restrictTransMonoidHom h1) ⟨u, hu⟩⟩
    have hu1 : IsUnit g.1 := IsUnit.map (restrictTransSubmonoid Y S h1).subtype ⟨u, hu⟩
    rwa [← MulOpposite.op_unop g.1, isUnit_endOp_iff_bijective] at hu1
  · let e : X ≃ X := Equiv.ofBijective g.1.unop hbij
    have he_inv_Y : ∀ y : Y, e.symm y.1 = ((↑u₀⁻¹ : submonoidOfOneMem S h1).1.unop y).1 :=
      fun y ↦ e.injective <| by
        rw [e.apply_symm_apply]
        have hmul : ((u₀⁻¹ : (submonoidOfOneMem S h1)ˣ) : submonoidOfOneMem S h1) *
            restrictTransMonoidHom h1 g = 1 := hu₀ ▸ u₀.inv_mul
        exact (congrArg (fun γ : submonoidOfOneMem S h1 ↦ (γ.1.unop y).1) hmul).symm
    have hg'_mem_Y : Set.MapsTo (⇑e.symm : Function.End X) Y Y := fun y hy ↦ by
      rw [he_inv_Y ⟨y, hy⟩]; exact ((↑u₀⁻¹ : submonoidOfOneMem S h1).1.unop ⟨y, hy⟩).2
    have hg'_res : restrictEndOp (⇑e.symm : Function.End X) hg'_mem_Y =
        (↑u₀⁻¹ : submonoidOfOneMem S h1).1 :=
      MulOpposite.unop_injective (funext fun y ↦ Subtype.ext (he_inv_Y y))
    let g' : restrictTransSubmonoid Y S h1 :=
      ⟨MulOpposite.op (⇑e.symm : Function.End X),
        (mem_restrictTransSubmonoid_iff h1).mpr
          ⟨hg'_mem_Y, hg'_res ▸ (↑u₀⁻¹ : submonoidOfOneMem S h1).2⟩⟩
    refine ⟨{ val := g, inv := g',
              val_inv := Subtype.ext (MulOpposite.unop_injective (funext e.symm_apply_apply)),
              inv_val := Subtype.ext (MulOpposite.unop_injective (funext e.apply_symm_apply)) },
      rfl⟩

/-- Every permutation subgroup `S` yields a unit-regular monoid
`submonoidOfOneMem S hG.1`. -/
theorem IsPermSubgroup.isUnitRegular_submonoidOfOneMem {Z : Type*}
    {S : Subsemigroup (Function.End Z)ᵐᵒᵖ} (hG : IsPermSubgroup S) :
    IsUnitRegular (submonoidOfOneMem S hG.1) := by
  rintro ⟨f, hfS⟩; obtain ⟨g, hgS, hfg, hgf⟩ := hG.2 f hfS
  exact IsUnit.isUnitRegularElem
    ⟨Units.mk ⟨f, hfS⟩ ⟨g, hgS⟩ (Subtype.ext hfg) (Subtype.ext hgf), rfl⟩

private lemma mem_Y_iff_of_isUnit {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} {h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S}
    (u : (restrictTransSubmonoid Y S h1)ˣ) (x : X) :
    (u : restrictTransSubmonoid Y S h1).1.unop x ∈ Y ↔ x ∈ Y := by
  refine ⟨fun hx ↦ ?_, fun hx ↦
    mapsTo_of_mem_restrictTransSubsemigroup (u : restrictTransSubmonoid Y S h1).2 hx⟩
  have hinv := mapsTo_of_mem_restrictTransSubsemigroup
    (↑u⁻¹ : restrictTransSubmonoid Y S h1).2 hx
  have hpt : (↑u⁻¹ : restrictTransSubmonoid Y S h1).1.unop
      ((u : restrictTransSubmonoid Y S h1).1.unop x) = x :=
    congrArg (fun γ : restrictTransSubmonoid Y S h1 ↦ γ.1.unop x)
      (show (u : restrictTransSubmonoid Y S h1) * ↑u⁻¹ = 1 from u.mul_inv)
  exact hpt ▸ hinv

private lemma mem_compl_sdiff_image_compl_iff {X : Type*} {Y : Set X}
    {A : Set X} {B : Set Y} (hAB : Y ∩ A = Subtype.val '' B) (x : X) :
    x ∈ (Aᶜ : Set X) \ (Subtype.val '' (Bᶜ : Set Y)) ↔ x ∉ Y ∧ x ∉ A := by
  simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_image, Subtype.exists, not_exists, not_and]
  refine ⟨fun ⟨hxA, hxnot⟩ ↦ ⟨fun hxY ↦ ?_, hxA⟩,
    fun ⟨hxY, hxA⟩ ↦ ⟨hxA, fun _ hxY' _ hEq ↦ hxY (hEq ▸ hxY')⟩⟩
  have hmem : x ∈ Subtype.val '' B := by
    by_contra hnot; exact hxnot x hxY (fun hB ↦ hnot ⟨⟨x, hxY⟩, hB, rfl⟩) rfl
  exact hxA (hAB ▸ hmem).2

private lemma isUnitRegularElem_restrictTrans_mp {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S)
    (f : restrictTransSubmonoid Y S h1) (hf : IsUnitRegularElem f) :
    IsUnitRegularElem (restrictTransMonoidHom h1 f) ∧
      Set.range f.1.unop ∩ Y =
        Subtype.val '' Set.range (restrictTransMonoidHom h1 f).1.unop ∧
      ∃ (T_f : Set X) (T_Y : Set Y),
        (Setoid.ker f.1.unop).IsTransversal T_f ∧
        (Setoid.ker (restrictTransMonoidHom h1 f).1.unop).IsTransversal T_Y ∧
        Y ∩ T_f = Subtype.val '' T_Y ∧
        Cardinal.mk ↥((T_fᶜ : Set X) \ (Subtype.val '' (T_Yᶜ : Set Y))) =
          Cardinal.mk ↥(((Set.range f.1.unop)ᶜ : Set X) \
            (Subtype.val '' ((Set.range (restrictTransMonoidHom h1 f).1.unop)ᶜ : Set Y))) := by
  classical
  obtain ⟨u, hu⟩ := hf
  let f₀ : Function.End X := f.1.unop
  let fY : Function.End Y := (restrictTransMonoidHom h1 f).1.unop
  have hfY : Set.MapsTo f₀ Y Y := mapsTo_of_mem_restrictTransSubsemigroup f.2
  have hbij_u : Function.Bijective (u : restrictTransSubmonoid Y S h1).1.unop :=
    ((isUnit_restrictTransSubmonoid_iff h1 (u : _)).mp u.isUnit).1
  let e : X ≃ X := Equiv.ofBijective (u : restrictTransSubmonoid Y S h1).1.unop hbij_u
  have he_mem_Y : ∀ x : X, e x ∈ Y ↔ x ∈ Y := mem_Y_iff_of_isUnit u
  have hfuf : ∀ x : X, f₀ (e (f₀ x)) = f₀ x := fun x ↦
    congrArg (fun γ : restrictTransSubmonoid Y S h1 ↦ γ.1.unop x) hu
  have h_ii : Set.range f₀ ∩ Y = Subtype.val '' Set.range fY := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, hyY⟩
      have hey : e (f₀ x) ∈ Y := (he_mem_Y (f₀ x)).mpr hyY
      exact ⟨⟨f₀ (e (f₀ x)), hfY hey⟩, ⟨⟨e (f₀ x), hey⟩, rfl⟩, hfuf x⟩
    · change Subtype.val '' Set.range (restrictEndOp f₀ hfY).unop ⊆ Set.range f₀ ∩ Y
      rw [coe_image_range_unop_restrictEndOp f₀ hfY]
      rintro _ ⟨y, hyY, rfl⟩; exact ⟨⟨y, rfl⟩, hfY hyY⟩
  let T_f : Set X := e '' Set.range f₀
  let T_Y : Set Y := Subtype.val ⁻¹' T_f
  have hT_f : (Setoid.ker f₀).IsTransversal T_f := by
    rw [Setoid.isTransversal_ker_iff (f := f₀)]
    refine ⟨?_, Set.Subset.antisymm (Set.image_subset_range f₀ T_f) ?_⟩
    · rintro _ ⟨_, ⟨x₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, rfl⟩, rfl⟩ hfeq
      change f₀ (e (f₀ x₁)) = f₀ (e (f₀ x₂)) at hfeq
      rw [hfuf x₁, hfuf x₂] at hfeq; exact congrArg e hfeq
    · rintro _ ⟨x, rfl⟩; exact ⟨e (f₀ x), ⟨f₀ x, ⟨x, rfl⟩, rfl⟩, hfuf x⟩
  have hT_Y : (Setoid.ker fY).IsTransversal T_Y := by
    rw [Setoid.isTransversal_ker_iff (f := fY)]
    refine ⟨?_, Set.Subset.antisymm (Set.image_subset_range fY T_Y) ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hfeq
      exact Subtype.ext (((Setoid.isTransversal_ker_iff (f := f₀)).mp hT_f).1
        hy₁ hy₂ (congrArg Subtype.val hfeq))
    · rintro _ ⟨y, rfl⟩
      exact ⟨⟨e (f₀ y.1), (he_mem_Y (f₀ y.1)).mpr (hfY y.2)⟩, ⟨f₀ y.1, ⟨y.1, rfl⟩, rfl⟩,
        Subtype.ext (hfuf y.1)⟩
  have h_inter : Y ∩ T_f = Subtype.val '' T_Y := by
    ext x; exact ⟨fun ⟨hxY, hxT⟩ ↦ ⟨⟨x, hxY⟩, hxT, rfl⟩, fun ⟨y, hyT, hyx⟩ ↦ hyx ▸ ⟨y.2, hyT⟩⟩
  have he_map : ∀ x : X,
      x ∈ ((Set.range f₀)ᶜ : Set X) \ (Subtype.val '' ((Set.range fY)ᶜ : Set Y)) ↔
        e x ∈ (T_fᶜ : Set X) \ (Subtype.val '' (T_Yᶜ : Set Y)) := fun x ↦ by
    rw [mem_compl_sdiff_image_compl_iff ((Set.inter_comm _ _).trans h_ii),
      mem_compl_sdiff_image_compl_iff h_inter, he_mem_Y]
    exact and_congr_right fun _ ↦ not_congr
      ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hz, hze⟩ ↦ e.injective hze ▸ hz⟩
  let φ : ↥(((Set.range f₀)ᶜ : Set X) \ (Subtype.val '' ((Set.range fY)ᶜ : Set Y))) ≃
      ↥((T_fᶜ : Set X) \ (Subtype.val '' (T_Yᶜ : Set Y))) :=
    { toFun := fun x ↦ ⟨e x.1, (he_map x.1).mp x.2⟩
      invFun := fun z ↦ ⟨e.symm z.1, (he_map (e.symm z.1)).mpr
        (by simpa only [Equiv.apply_symm_apply] using z.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1) }
  exact ⟨IsUnitRegularElem.map (restrictTransMonoidHom h1) ⟨u, hu⟩, h_ii, T_f, T_Y, hT_f, hT_Y,
    h_inter, (Cardinal.mk_congr φ).symm⟩

private lemma isUnitRegularElem_restrictTrans_mpr {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S)
    (f : restrictTransSubmonoid Y S h1)
    (h_i : IsUnitRegularElem (restrictTransMonoidHom h1 f))
    (h_ii : Set.range f.1.unop ∩ Y =
      Subtype.val '' Set.range (restrictTransMonoidHom h1 f).1.unop)
    {T_f : Set X} {T_Y : Set Y}
    (hT_f : (Setoid.ker f.1.unop).IsTransversal T_f)
    (hT_Y : (Setoid.ker (restrictTransMonoidHom h1 f).1.unop).IsTransversal T_Y)
    (h_inter : Y ∩ T_f = Subtype.val '' T_Y)
    (h_iii : Cardinal.mk ↥((T_fᶜ : Set X) \ (Subtype.val '' (T_Yᶜ : Set Y))) =
      Cardinal.mk ↥(((Set.range f.1.unop)ᶜ : Set X) \
        (Subtype.val '' ((Set.range (restrictTransMonoidHom h1 f).1.unop)ᶜ : Set Y)))) :
    IsUnitRegularElem f := by
  classical
  obtain ⟨u₀, hu₀⟩ := h_i
  let f₀ : Function.End X := f.1.unop
  let fY : Function.End Y := (restrictTransMonoidHom h1 f).1.unop
  have hfY : Set.MapsTo f₀ Y Y := mapsTo_of_mem_restrictTransSubsemigroup f.2
  have hg₀_bij : Function.Bijective (u₀ : submonoidOfOneMem S h1).1.unop := by
    have hu1 : IsUnit (u₀ : submonoidOfOneMem S h1).1 :=
      IsUnit.map (submonoidOfOneMem S h1).subtype u₀.isUnit
    rwa [← MulOpposite.op_unop (u₀ : submonoidOfOneMem S h1).1, isUnit_endOp_iff_bijective] at hu1
  let e₀ : Y ≃ Y := Equiv.ofBijective (u₀ : submonoidOfOneMem S h1).1.unop hg₀_bij
  have hfuf_Y : ∀ y : Y, fY (e₀ (fY y)) = fY y := fun y ↦
    congrArg (fun γ : submonoidOfOneMem S h1 ↦ γ.1.unop y) hu₀
  have hsub_T : ∀ y : Y, y.1 ∈ T_f ↔ y ∈ T_Y := fun y ↦ by
    have hy : y.1 ∈ Y ∩ T_f ↔ y.1 ∈ Subtype.val '' T_Y := by rw [h_inter]
    simpa only [Set.mem_inter_iff, y.2, true_and, Set.mem_image, Subtype.coe_inj,
      exists_eq_right] using hy
  have hsub_R : ∀ y : Y, y.1 ∈ Set.range f₀ ↔ y ∈ Set.range fY := fun y ↦ by
    have hy : y.1 ∈ Set.range f₀ ∩ Y ↔ y.1 ∈ Subtype.val '' Set.range fY := by rw [h_ii]
    simpa only [Set.mem_inter_iff, y.2, and_true, Set.mem_image, Subtype.coe_inj,
      exists_eq_right] using hy
  have hT_map : ∀ t : T_f, f₀ t.1 ∈ Y ↔ t.1 ∈ Y := fun t ↦ by
    refine ⟨fun hftY ↦ ?_, fun htY ↦ hfY htY⟩
    have hmem : ⟨f₀ t.1, hftY⟩ ∈ Set.range fY := (hsub_R ⟨f₀ t.1, hftY⟩).mp ⟨t.1, rfl⟩
    rw [← ((Setoid.isTransversal_ker_iff (f := fY)).mp hT_Y).2] at hmem
    obtain ⟨y, hyT_Y, hy_eq⟩ := hmem
    exact (((Setoid.isTransversal_ker_iff (f := f₀)).mp hT_f).1
      ((hsub_T y).mpr hyT_Y) t.2 (congrArg Subtype.val hy_eq)) ▸ y.2
  let e_RY_TY : ↥(Set.range f₀ \ Y) ≃ ↥(T_f \ Y) :=
    { toFun := fun x ↦
        let t := hT_f.equivRange.symm ⟨x.1, x.2.1⟩
        ⟨t.1, t.2, fun htY ↦ x.2.2 (hT_f.apply_equivRange_symm ⟨x.1, x.2.1⟩ ▸ hfY htY)⟩
      invFun := fun t ↦ ⟨f₀ t.1, ⟨t.1, rfl⟩, fun hftY ↦ t.2.2 ((hT_map ⟨t.1, t.2.1⟩).mp hftY)⟩
      left_inv := fun x ↦ Subtype.ext (hT_f.apply_equivRange_symm ⟨x.1, x.2.1⟩)
      right_inv := fun t ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (hT_f.equivRange_symm_apply t.2.1 ⟨t.1, rfl⟩)) }
  obtain ⟨e_compl⟩ := Cardinal.eq.mp h_iii.symm
  have hcT := mem_compl_sdiff_image_compl_iff h_inter
  have hcR := mem_compl_sdiff_image_compl_iff ((Set.inter_comm _ _).trans h_ii)
  let R_out : Set ↥(Yᶜ : Set X) := {y | y.1 ∈ Set.range f₀}
  let T_out : Set ↥(Yᶜ : Set X) := {y | y.1 ∈ T_f}
  let e_R_split : ↥(Yᶜ : Set X) ≃ ↥(Set.range f₀ \ Y) ⊕
      ↥(((Set.range f₀)ᶜ : Set X) \ (Subtype.val '' ((Set.range fY)ᶜ : Set Y))) :=
    (Equiv.Set.sumCompl R_out).symm.trans <| Equiv.sumCongr
      ⟨fun y ↦ ⟨y.1.1, y.2, y.1.2⟩, fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      ⟨fun y ↦ ⟨y.1.1, (hcR y.1.1).mpr ⟨y.1.2, y.2⟩⟩,
        fun x ↦ ⟨⟨x.1, ((hcR x.1).mp x.2).1⟩, ((hcR x.1).mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e_T_split : ↥(T_f \ Y) ⊕ ↥((T_fᶜ : Set X) \ (Subtype.val '' (T_Yᶜ : Set Y))) ≃
      ↥(Yᶜ : Set X) :=
    (Equiv.sumCongr
      ⟨fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun y ↦ ⟨y.1.1, y.2, y.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      ⟨fun x ↦ ⟨⟨x.1, ((hcT x.1).mp x.2).1⟩, ((hcT x.1).mp x.2).2⟩,
        fun y ↦ ⟨y.1.1, (hcT y.1.1).mpr ⟨y.1.2, y.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
      (Equiv.Set.sumCompl T_out)
  let e_out : ↥(Yᶜ : Set X) ≃ ↥(Yᶜ : Set X) :=
    e_R_split.trans ((e_RY_TY.sumCongr e_compl).trans e_T_split)
  let e : X ≃ X :=
    (Equiv.Set.sumCompl Y).symm.trans ((e₀.sumCongr e_out).trans (Equiv.Set.sumCompl Y))
  have he_Y : ∀ y : Y, e y.1 = (e₀ y).1 := fun y ↦ by
    simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem y.2,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]
  have he_RY : ∀ x (hxR : x ∈ Set.range f₀) (hxY : x ∉ Y),
      e x = (e_RY_TY ⟨x, hxR, hxY⟩).1 := fun x hxR hxY ↦ by
    have h1x : e x = (e_out ⟨x, hxY⟩).1 := by
      simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hxY,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.Set.sumCompl_apply_inr]
    have h2x : e_R_split ⟨x, hxY⟩ = Sum.inl ⟨x, hxR, hxY⟩ := by
      simp only [e_R_split, Equiv.trans_apply,
        Equiv.Set.sumCompl_symm_apply_of_mem (show (⟨x, hxY⟩ : ↥(Yᶜ : Set X)) ∈ R_out from hxR),
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk]
    rw [h1x]; simp only [e_out, Equiv.trans_apply, h2x, Equiv.sumCongr_apply, Sum.map_inl]; rfl
  have hgY : Set.MapsTo (⇑e : Function.End X) Y Y := fun y hy ↦ by
    rw [he_Y ⟨y, hy⟩]; exact (e₀ ⟨y, hy⟩).2
  have hg_res : restrictEndOp (⇑e : Function.End X) hgY = (u₀ : submonoidOfOneMem S h1).1 :=
    MulOpposite.unop_injective (funext fun ⟨y, hy⟩ ↦ Subtype.ext <| by
      change e y = (e₀ ⟨y, hy⟩).1; exact he_Y ⟨y, hy⟩)
  let g : restrictTransSubmonoid Y S h1 :=
    ⟨MulOpposite.op (⇑e : Function.End X),
      (mem_restrictTransSubmonoid_iff h1).mpr ⟨hgY, hg_res ▸ (u₀ : submonoidOfOneMem S h1).2⟩⟩
  obtain ⟨ug, hug⟩ := (isUnit_restrictTransSubmonoid_iff h1 g).mpr
    ⟨e.bijective, ⟨u₀, Subtype.ext hg_res.symm⟩⟩
  refine ⟨ug, Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))⟩
  change f₀ ((ug : restrictTransSubmonoid Y S h1).1.unop (f₀ x)) = f₀ x
  rw [hug]
  change f₀ (e (f₀ x)) = f₀ x
  by_cases hfxY : f₀ x ∈ Y
  · obtain ⟨y, hy⟩ := (hsub_R ⟨f₀ x, hfxY⟩).mp ⟨x, rfl⟩
    rw [he_Y ⟨f₀ x, hfxY⟩]
    calc f₀ (e₀ ⟨f₀ x, hfxY⟩).1 = (fY (e₀ ⟨f₀ x, hfxY⟩)).1 := rfl
      _ = (fY (e₀ (fY y))).1 := congrArg (fun z ↦ (fY (e₀ z)).1) hy.symm
      _ = (fY y).1 := congrArg Subtype.val (hfuf_Y y)
      _ = f₀ x := congrArg Subtype.val hy
  · rw [he_RY (f₀ x) ⟨x, rfl⟩ hfxY]
    exact hT_f.apply_equivRange_symm ⟨f₀ x, ⟨x, rfl⟩⟩

/-- **Unit-regular element criterion in `restrictTransSubmonoid Y S h1`**: an element `f`
is unit-regular iff `restrictTransMonoidHom h1 f` is unit-regular, `Set.range f.1.unop ∩ Y` equals
the embedded range of `(restrictTransMonoidHom h1 f).1.unop`, and there exist compatible kernel
transversals `T_f` and `T_Y` with `Y ∩ T_f = Subtype.val '' T_Y` whose complement differences
`C(f) \ C(f|_Y)` and `D(f) \ D(f|_Y)` have equal cardinality. -/
theorem isUnitRegularElem_restrictTransSubmonoid_iff {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S)
    (f : restrictTransSubmonoid Y S h1) :
    IsUnitRegularElem f ↔
      IsUnitRegularElem (restrictTransMonoidHom h1 f) ∧
        Set.range f.1.unop ∩ Y =
          Subtype.val '' Set.range (restrictTransMonoidHom h1 f).1.unop ∧
        ∃ (T_f : Set X) (T_Y : Set Y),
          (Setoid.ker f.1.unop).IsTransversal T_f ∧
          (Setoid.ker (restrictTransMonoidHom h1 f).1.unop).IsTransversal T_Y ∧
          Y ∩ T_f = Subtype.val '' T_Y ∧
          Cardinal.mk ↥((T_fᶜ : Set X) \ (Subtype.val '' (T_Yᶜ : Set Y))) =
            Cardinal.mk ↥(((Set.range f.1.unop)ᶜ : Set X) \
              (Subtype.val '' ((Set.range (restrictTransMonoidHom h1 f).1.unop)ᶜ : Set Y))) :=
  ⟨fun hf ↦ isUnitRegularElem_restrictTrans_mp h1 f hf,
    fun ⟨hi, hii, _, _, hTf, hTY, hinter, hiii⟩ ↦
      isUnitRegularElem_restrictTrans_mpr h1 f hi hii hTf hTY hinter hiii⟩

private lemma cardinal_mk_sdiff_add_compl {X : Type*} {Y A : Set X} (hYA : Y ⊆ A) :
    Cardinal.mk ↥(A \ Y) + Cardinal.mk ↥(Aᶜ : Set X) = Cardinal.mk ↥(Yᶜ : Set X) := by
  classical
  let e : ↥(A \ Y) ⊕ ↥(Aᶜ : Set X) ≃ ↥(Yᶜ : Set X) :=
    { toFun := Sum.elim (fun a ↦ ⟨a.1, a.2.2⟩) (fun a ↦ ⟨a.1, fun hy ↦ a.2 (hYA hy)⟩)
      invFun := fun x ↦
        if hxA : x.1 ∈ A then Sum.inl ⟨x.1, hxA, x.2⟩ else Sum.inr ⟨x.1, hxA⟩
      left_inv := by
        rintro (a | a)
        · simp only [Sum.elim_inl, a.2.1, ↓reduceDIte]
        · dsimp only [Sum.elim_inr]
          split_ifs with h
          · exact absurd h a.2
          · rfl
      right_inv := fun x ↦ by
        by_cases hxA : x.1 ∈ A
        · simp only [hxA, ↓reduceDIte, Sum.elim_inl]
        · simp only [hxA, ↓reduceDIte, Sum.elim_inr] }
  simpa only [Cardinal.mk_sum, Cardinal.lift_id] using Cardinal.mk_congr e

/-- If `S` is a permutation subgroup of `(Function.End Y)ᵐᵒᵖ` and `Yᶜ` is finite, then
`restrictTransSubmonoid Y S hG.1` is a unit-regular monoid. -/
theorem isUnitRegular_restrictTransSubmonoid_of_isPermSubgroup {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (hG : IsPermSubgroup S)
    (hfin : (Yᶜ : Set X).Finite) :
    IsUnitRegular (restrictTransSubmonoid Y S hG.1) := by
  classical
  intro f
  rw [isUnitRegularElem_restrictTransSubmonoid_iff]
  let f₀ : Function.End X := f.1.unop
  let fY : Function.End Y := (restrictTransMonoidHom hG.1 f).1.unop
  have hfY : Set.MapsTo f₀ Y Y := mapsTo_of_mem_restrictTransSubsemigroup f.2
  have hbij : Function.Bijective fY := hG.bijective (restrictTransMonoidHom hG.1 f).2
  have hrangeY : Set.range fY = Set.univ := hbij.2.range_eq
  have h_ii : Set.range f₀ ∩ Y = Subtype.val '' Set.range fY := by
    rw [hrangeY, Set.image_univ, Subtype.range_coe]
    refine Set.inter_eq_self_of_subset_right fun y hy ↦ ?_
    obtain ⟨u, hu⟩ := hbij.2 ⟨y, hy⟩
    exact ⟨u.1, congrArg Subtype.val hu⟩
  obtain ⟨T, hT, hTY⟩ := exists_isTransversal_ker_and_preimage hfY
  have hTY_univ : Subtype.val ⁻¹' T = Set.univ :=
    Setoid.isTransversal_ker_eq_univ_of_injective hbij.1 hTY
  have hY_sub_T : Y ⊆ T := fun y hy ↦ (hTY_univ ▸ Set.mem_univ _ : (⟨y, hy⟩ : Y) ∈ _)
  have hY_sub_R : Y ⊆ Set.range f₀ := fun y hy ↦ by
    have : y ∈ Subtype.val '' Set.range fY := by rw [hrangeY]; exact ⟨⟨y, hy⟩, trivial, rfl⟩
    exact (h_ii ▸ this).1
  have h_inter : Y ∩ T = Subtype.val '' (Subtype.val ⁻¹' T : Set Y) := by
    rw [hTY_univ, Set.image_univ, Subtype.range_coe, Set.inter_eq_self_of_subset_left hY_sub_T]
  have hT_map : ∀ t : T, f₀ t.1 ∈ Y ↔ t.1 ∈ Y := fun t ↦ by
    refine ⟨fun hftY ↦ ?_, fun htY ↦ hfY htY⟩
    obtain ⟨y, hy⟩ := hbij.2 ⟨f₀ t.1, hftY⟩
    exact (((Setoid.isTransversal_ker_iff (f := f₀)).mp hT).1
      (hY_sub_T y.2) t.2 (congrArg Subtype.val hy)) ▸ y.2
  let e_TR : ↥(T \ Y) ≃ ↥(Set.range f₀ \ Y) :=
    { toFun := fun t ↦ ⟨f₀ t.1, ⟨t.1, rfl⟩, fun hftY ↦ t.2.2 ((hT_map ⟨t.1, t.2.1⟩).mp hftY)⟩
      invFun := fun x ↦
        let t := hT.equivRange.symm ⟨x.1, x.2.1⟩
        ⟨t.1, t.2, fun htY ↦ x.2.2 (hT.apply_equivRange_symm ⟨x.1, x.2.1⟩ ▸ hfY htY)⟩
      left_inv := fun t ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (hT.equivRange_symm_apply t.2.1 ⟨t.1, rfl⟩))
      right_inv := fun x ↦ Subtype.ext (hT.apply_equivRange_symm ⟨x.1, x.2.1⟩) }
  have hfin_TY : Finite ↥(T \ Y) := (hfin.subset fun _ (hx : _ ∈ T \ Y) ↦ hx.2).to_subtype
  have hcard_compl : Cardinal.mk ↥(Tᶜ : Set X) = Cardinal.mk ↥((Set.range f₀)ᶜ : Set X) := by
    refine Cardinal.eq_of_add_eq_add_left ?_ (Cardinal.lt_aleph0_of_finite ↥(T \ Y))
    rw [cardinal_mk_sdiff_add_compl hY_sub_T, Cardinal.mk_congr e_TR,
      cardinal_mk_sdiff_add_compl hY_sub_R]
  refine ⟨hG.isUnitRegular_submonoidOfOneMem _, h_ii, T, Subtype.val ⁻¹' T, hT, hTY, h_inter, ?_⟩
  change Cardinal.mk ↥((Tᶜ : Set X) \ Subtype.val '' (Subtype.val ⁻¹' T : Set Y)ᶜ) =
    Cardinal.mk ↥((Set.range f₀)ᶜ \ Subtype.val '' (Set.range fY)ᶜ)
  simp only [hTY_univ, hrangeY, Set.compl_univ, Set.image_empty, Set.sdiff_empty]
  exact hcard_compl

private lemma exists_inj_not_surj_of_infinite {Z : Type*} [Infinite Z] :
    ∃ (α : Z → Z) (z₀ : Z), Function.Injective α ∧ z₀ ∉ Set.range α := by
  classical
  let e : ℕ ↪ Z := Infinite.natEmbedding Z
  let α : Z → Z := fun x ↦ if hx : x ∈ Set.range e then e (Classical.choose hx + 1) else x
  refine ⟨α, e 0, fun x₁ x₂ h ↦ ?_, ?_⟩
  · by_cases h1e : x₁ ∈ Set.range e <;> by_cases h2e : x₂ ∈ Set.range e
    · simp only [α, h1e, h2e, ↓reduceDIte] at h
      have hnat : Classical.choose h1e = Classical.choose h2e := Nat.succ.inj (e.injective h)
      exact (Classical.choose_spec h1e).symm.trans (hnat ▸ Classical.choose_spec h2e)
    · simp only [α, h1e, h2e, ↓reduceDIte] at h
      exact absurd ⟨Classical.choose h1e + 1, h⟩ h2e
    · simp only [α, h1e, h2e, ↓reduceDIte] at h
      exact absurd ⟨Classical.choose h2e + 1, h.symm⟩ h1e
    · simpa only [α, h1e, h2e, ↓reduceDIte] using h
  · rintro ⟨x, hx⟩
    by_cases hxe : x ∈ Set.range e
    · simp only [α, hxe, ↓reduceDIte] at hx; exact Nat.succ_ne_zero _ (e.injective hx)
    · simp only [α, hxe, ↓reduceDIte] at hx; exact hxe ⟨0, hx.symm⟩

/-- Characterization of unit-regularity for `restrictTransSubmonoid Y S h1`:
`restrictTransSubmonoid Y S h1` is unit-regular iff either `S` is a permutation subgroup and `Yᶜ`
is finite, or `submonoidOfOneMem S h1` is unit-regular and `Y = Set.univ`. -/
theorem isUnitRegular_restrictTransSubmonoid_iff {X : Type*} {Y : Set X}
    {S : Subsemigroup (Function.End Y)ᵐᵒᵖ} (h1 : (1 : (Function.End Y)ᵐᵒᵖ) ∈ S) :
    IsUnitRegular (restrictTransSubmonoid Y S h1) ↔
      (IsPermSubgroup S ∧ (Yᶜ : Set X).Finite) ∨
        (IsUnitRegular (submonoidOfOneMem S h1) ∧ Y = Set.univ) := by
  classical
  refine ⟨fun hUR ↦ ?_, ?_⟩
  · have hSUR : IsUnitRegular (submonoidOfOneMem S h1) :=
      hUR.of_surjective (restrictTransMonoidHom h1) (surjective_restrictTransMonoidHom h1)
    by_cases hYuniv : Y = Set.univ
    · exact Or.inr ⟨hSUR, hYuniv⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rcases (isRegular_restrictTransSubsemigroup_iff ⟨1, h1⟩).mp hUR.isRegular with
          hG | ⟨_, hEq⟩
        · exact hG
        · exact absurd hEq hYuniv
      · by_contra hinf_compl
        let _ : Infinite (Yᶜ : Set X) := Set.infinite_coe_iff.mpr hinf_compl
        obtain ⟨α, z₀, hα_inj, hz₀_nmem⟩ := exists_inj_not_surj_of_infinite (Z := (Yᶜ : Set X))
        let fFun : Function.End X := fun x ↦ if hx : x ∈ Y then x else (α ⟨x, hx⟩).1
        have hfY : Set.MapsTo fFun Y Y := fun y hy ↦ by simp only [fFun, hy, ↓reduceDIte]
        have hf_res : restrictEndOp fFun hfY = 1 := MulOpposite.unop_injective
          (funext fun ⟨y, hy⟩ ↦ Subtype.ext (by
            change (if hx : y ∈ Y then y else (α ⟨y, hx⟩).1) = y
            simp only [hy, ↓reduceDIte]))
        let f : restrictTransSubmonoid Y S h1 :=
          ⟨MulOpposite.op fFun, (mem_restrictTransSubmonoid_iff h1).mpr ⟨hfY, hf_res ▸ h1⟩⟩
        have hf_inj : Function.Injective fFun := fun x₁ x₂ h ↦ by
          by_cases hx₁ : x₁ ∈ Y <;> by_cases hx₂ : x₂ ∈ Y
          · simpa only [fFun, hx₁, hx₂, ↓reduceDIte] using h
          · simp only [fFun, hx₁, hx₂, ↓reduceDIte] at h
            exact absurd (h ▸ hx₁) (α ⟨x₂, hx₂⟩).2
          · simp only [fFun, hx₁, hx₂, ↓reduceDIte] at h
            exact absurd (h.symm ▸ hx₂) (α ⟨x₁, hx₁⟩).2
          · simp only [fFun, hx₁, hx₂, ↓reduceDIte] at h
            exact congrArg Subtype.val (hα_inj (Subtype.ext h))
        have hz₀_not_range : z₀.1 ∉ Set.range fFun := by
          rintro ⟨x, hx⟩
          by_cases hxY : x ∈ Y
          · simp only [fFun, hxY, ↓reduceDIte] at hx; exact z₀.2 (hx ▸ hxY)
          · simp only [fFun, hxY, ↓reduceDIte] at hx; exact hz₀_nmem ⟨⟨x, hxY⟩, Subtype.ext hx⟩
        obtain ⟨_, _, T_f, T_Y, hT_f, _, h_inter, h_card⟩ :=
          (isUnitRegularElem_restrictTransSubmonoid_iff h1 f).mp (hUR f)
        have hT_f_univ : T_f = Set.univ := Setoid.isTransversal_ker_eq_univ_of_injective hf_inj hT_f
        have hT_Y_univ : T_Y = Set.univ := by
          ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
          have hy_mem : y.1 ∈ Y ∩ T_f := ⟨y.2, hT_f_univ ▸ trivial⟩
          rw [h_inter] at hy_mem
          obtain ⟨y', hy', hy_eq⟩ := hy_mem
          exact (Subtype.ext hy_eq) ▸ hy'
        have hfY_surj : Function.Surjective (restrictTransMonoidHom h1 f).1.unop := fun y ↦
          ⟨y, Subtype.ext (by
            change (if hx : y.1 ∈ Y then y.1 else (α ⟨y.1, hx⟩).1) = y.1
            simp only [y.2, ↓reduceDIte])⟩
        simp only [hT_f_univ, hT_Y_univ, hfY_surj.range_eq, Set.compl_univ, Set.image_empty,
          Set.sdiff_empty, Cardinal.mk_eq_zero] at h_card
        let _ : Nonempty ↥((Set.range fFun)ᶜ : Set X) := ⟨⟨z₀.1, hz₀_not_range⟩⟩
        exact Cardinal.mk_ne_zero ↥((Set.range fFun)ᶜ : Set X) h_card.symm
  · rintro (⟨hG, hfin⟩ | ⟨hSUR, rfl⟩)
    · exact isUnitRegular_restrictTransSubmonoid_of_isPermSubgroup hG hfin
    · exact ((restrictTransUnivMonoidEquiv h1).isUnitRegular_iff).mpr hSUR

end TransversalsAndUnitRegular

section Witnesses

private lemma fin4Lt2_ne_univ : ({x : Fin 4 | x.1 < 2} : Set (Fin 4)) ≠ Set.univ := fun h ↦ by
  have : (2 : Fin 4) ∈ ({x : Fin 4 | x.1 < 2} : Set (Fin 4)) := h ▸ Set.mem_univ _
  simp only [Set.mem_ofPred_eq] at this; exact absurd this (by decide)

private def fin4Lt2SwapFun : Function.End ({x : Fin 4 | x.1 < 2} : Set (Fin 4)) := fun y ↦
  if y.1.1 = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private lemma fin4Lt2Swap_bijective : Function.Bijective fin4Lt2SwapFun :=
  Function.bijective_iff_has_inverse.mpr ⟨fin4Lt2SwapFun,
    fun ⟨y, hy⟩ ↦ by
      have hy' : y.1 < 2 := hy
      fin_cases y <;> first | exact absurd hy' (by decide) | simp [fin4Lt2SwapFun],
    fun ⟨y, hy⟩ ↦ by
      have hy' : y.1 < 2 := hy
      fin_cases y <;> first | exact absurd hy' (by decide) | simp [fin4Lt2SwapFun]⟩

/-- On `Fin 4` with the proper 2-element subset `{x : Fin 4 | x.1 < 2}` and `S = permSubsemigroup`,
`restrictTransSubsemigroup` is nontrivial and regular. -/
theorem isRegular_restrictTrans_fin4Lt2_perm :
    Nontrivial (restrictTransSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4))
        (permSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))) ∧
      IsRegular (restrictTransSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4))
        (permSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))) := by
  refine ⟨?_, isRegular_restrictTransSubsemigroup_of_isPermSubgroup
    (isPermSubgroup_permSubsemigroup _)⟩
  obtain ⟨a', ha'⟩ := surjective_restrictTransHom (Y := ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))
    (S := permSubsemigroup _) ⟨1, Function.bijective_id⟩
  obtain ⟨b', hb'⟩ := surjective_restrictTransHom (Y := ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))
    (S := permSubsemigroup _) ⟨MulOpposite.op fin4Lt2SwapFun, fin4Lt2Swap_bijective⟩
  refine ⟨a', b', fun h ↦ ?_⟩
  have h0 := congrArg (fun γ : permSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4)) ↦
    (γ.1.unop ⟨0, by decide⟩).1) (ha'.symm.trans ((congrArg restrictTransHom h).trans hb'))
  simp only [MulOpposite.unop_one, MulOpposite.unop_op, fin4Lt2SwapFun, Fin.val_zero,
    ↓reduceIte] at h0
  exact absurd h0 (by decide)

/-- On `Fin 4` with `{x : Fin 4 | x.1 < 2}` and `S = permSubsemigroup`,
`restrictTransSubmonoid` is unit-regular. -/
theorem isUnitRegular_restrictTrans_fin4Lt2_perm :
    IsUnitRegular (restrictTransSubmonoid ({x : Fin 4 | x.1 < 2} : Set (Fin 4))
      (permSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))
      (isPermSubgroup_permSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4))).one_mem) :=
  isUnitRegular_restrictTransSubmonoid_of_isPermSubgroup
    (isPermSubgroup_permSubsemigroup _) (Set.toFinite _)

/-- On `Fin 4` with `{x : Fin 4 | x.1 < 2}` and `S = permSubsemigroup`,
`restrictTransSubsemigroup` is not an inverse semigroup (separating regularity and
unit-regularity from unique inverses). -/
theorem not_hasUniqueInverses_restrictTrans_fin4Lt2_perm :
    ¬ HasUniqueInverses (restrictTransSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4))
        (permSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))) := by
  rw [hasUniqueInverses_restrictTransSubsemigroup_iff ⟨0, by decide⟩
    ⟨1, (isPermSubgroup_permSubsemigroup _).one_mem⟩]
  rintro ⟨_, huniv | hcard⟩
  · exact fin4Lt2_ne_univ huniv
  · rw [Cardinal.mk_fintype, Fintype.card_fin] at hcard; norm_num at hcard

/-- Sharpness of the regularity classification: although `⊤` on `{x : Fin 4 | x.1 < 2}` is
regular, `restrictTransSubsemigroup {x : Fin 4 | x.1 < 2} ⊤` is not regular. -/
theorem not_isRegular_restrictTrans_fin4Lt2_top :
    IsRegular (⊤ : Subsemigroup (Function.End ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))ᵐᵒᵖ) ∧
      ¬ IsRegular (restrictTransSubsemigroup ({x : Fin 4 | x.1 < 2} : Set (Fin 4))
          (⊤ : Subsemigroup (Function.End ({x : Fin 4 | x.1 < 2} : Set (Fin 4)))ᵐᵒᵖ)) := by
  refine ⟨fun ⟨f, _⟩ ↦ ?_, fun hreg ↦ ?_⟩
  · obtain ⟨g, hg⟩ := isRegular_endOp ({x : Fin 4 | x.1 < 2} : Set (Fin 4)) f
    exact ⟨⟨g, trivial⟩, Subtype.ext hg.eq⟩
  · rw [isRegular_restrictTransSubsemigroup_iff ⟨1, trivial⟩] at hreg
    rcases hreg with hG | ⟨_, hEq⟩
    · let const0 : Function.End ({x : Fin 4 | x.1 < 2} : Set (Fin 4)) := fun _ ↦ ⟨0, by decide⟩
      have h01 : (⟨0, by decide⟩ : ({x : Fin 4 | x.1 < 2} : Set (Fin 4))) = ⟨1, by decide⟩ :=
        (hG.bijective (f := MulOpposite.op const0) trivial).1 rfl
      exact absurd (congrArg (fun x ↦ x.1.1) h01) (by decide)
    · exact fin4Lt2_ne_univ hEq

/-- Non-degenerate 2-element inverse-semigroup witness: on `Fin 2` with `Y = {0}`,
`restrictTransSubsemigroup {0} ⊤` is nontrivial and has unique inverses. -/
theorem hasUniqueInverses_restrictTrans_fin2Zero_top :
    Nontrivial (restrictTransSubsemigroup ({(0 : Fin 2)} : Set (Fin 2))
        (⊤ : Subsemigroup (Function.End ({(0 : Fin 2)} : Set (Fin 2)))ᵐᵒᵖ)) ∧
      HasUniqueInverses (restrictTransSubsemigroup ({(0 : Fin 2)} : Set (Fin 2))
        (⊤ : Subsemigroup (Function.End ({(0 : Fin 2)} : Set (Fin 2)))ᵐᵒᵖ)) := by
  refine ⟨?_, ?_⟩
  · let f0 : Function.End (Fin 2) := fun _ ↦ 0
    refine ⟨⟨1, mem_restrictTransSubsemigroup_iff.mpr ⟨Set.mapsTo_id _, trivial⟩⟩,
      ⟨MulOpposite.op f0, mem_restrictTransSubsemigroup_iff.mpr ⟨fun _ _ ↦ rfl, trivial⟩⟩,
      fun h ↦ absurd (congrArg (fun γ : restrictTransSubsemigroup ({(0 : Fin 2)} : Set (Fin 2)) ⊤
        ↦ γ.1.unop 1) h) (by decide)⟩
  · rw [hasUniqueInverses_restrictTransSubsemigroup_iff ⟨0, rfl⟩ ⟨1, trivial⟩]
    let _ : Subsingleton (Function.End ({(0 : Fin 2)} : Set (Fin 2)))ᵐᵒᵖ :=
      ⟨fun α β ↦ MulOpposite.unop_injective (funext fun x ↦
        Subtype.ext ((α.unop x).2.trans (β.unop x).2.symm))⟩
    refine ⟨fun _ ↦ ⟨⟨1, trivial⟩, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
      Or.inr (by simp only [Cardinal.mk_fin]; norm_num)⟩

/-- On `ℕ` with `{n : ℕ | n < 2}` and `S = permSubsemigroup`,
`restrictTransSubsemigroup` is regular, yet its monoid lift is not unit-regular
(demonstrating sharpness of the finite-complement hypothesis). -/
theorem isRegular_and_not_isUnitRegular_restrictTrans_natLt2_perm :
    IsRegular (restrictTransSubsemigroup ({n : ℕ | n < 2} : Set ℕ)
        (permSubsemigroup ({n : ℕ | n < 2} : Set ℕ))) ∧
      ¬ IsUnitRegular (restrictTransSubmonoid ({n : ℕ | n < 2} : Set ℕ)
        (permSubsemigroup ({n : ℕ | n < 2} : Set ℕ))
        (isPermSubgroup_permSubsemigroup ({n : ℕ | n < 2} : Set ℕ)).one_mem) := by
  refine ⟨isRegular_restrictTransSubsemigroup_of_isPermSubgroup
    (isPermSubgroup_permSubsemigroup _), fun hUR ↦ ?_⟩
  rw [isUnitRegular_restrictTransSubmonoid_iff] at hUR
  rcases hUR with ⟨_, hfin⟩ | ⟨_, hEq⟩
  · have hinf : (({n : ℕ | n < 2} : Set ℕ)ᶜ).Infinite :=
      Set.infinite_of_forall_exists_gt fun n ↦ ⟨max n 2 + 1, by
        simp only [Set.mem_compl_iff]; change ¬ max n 2 + 1 < 2; omega, by omega⟩
    exact hinf hfin
  · have h2 : (2 : ℕ) ∈ ({n : ℕ | n < 2} : Set ℕ) := hEq ▸ Set.mem_univ _
    change (2 : ℕ) < 2 at h2; omega

/-- Sharpness of the nonemptiness hypothesis on `Y` in the inverse-semigroup characterization:
for `X = PUnit` and `Y = ∅`, `restrictTransSubsemigroup (∅ : Set PUnit) ⊤` has unique inverses
even though `(∅ : Set PUnit) ≠ Set.univ` and `Cardinal.mk PUnit ≠ 2`. -/
theorem empty_subset_punit_hasUniqueInverses_ne_univ_card_ne_two :
    ((⊤ : Subsemigroup (Function.End (∅ : Set PUnit))ᵐᵒᵖ) :
        Set (Function.End (∅ : Set PUnit))ᵐᵒᵖ).Nonempty ∧
      HasUniqueInverses (restrictTransSubsemigroup (∅ : Set PUnit)
        (⊤ : Subsemigroup (Function.End (∅ : Set PUnit))ᵐᵒᵖ)) ∧
      (∅ : Set PUnit) ≠ Set.univ ∧ Cardinal.mk PUnit ≠ 2 := by
  refine ⟨⟨1, trivial⟩, fun _ ↦
    ⟨⟨1, mem_restrictTransSubsemigroup_iff.mpr ⟨Set.mapsTo_empty _ _, trivial⟩⟩,
      ⟨Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl)),
       Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))⟩,
      fun _ _ ↦ Subtype.ext (MulOpposite.unop_injective (funext fun _ ↦ rfl))⟩, ?_, ?_⟩
  · intro h; exact (h ▸ Set.mem_univ _ : PUnit.unit ∈ (∅ : Set PUnit))
  · rw [Cardinal.mk_punit]; norm_num

end Witnesses

end Papers.arxiv_2303_03861
