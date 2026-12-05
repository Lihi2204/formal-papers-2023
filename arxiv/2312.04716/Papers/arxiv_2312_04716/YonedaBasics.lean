module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo J. Dubuc, "From Yoneda to Topoi
   morphisms", arXiv:2312.04716 (v1), https://arxiv.org/abs/2312.04716v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.CanonicalTopology
public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Universal
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Strict Epimorphic Families, Yoneda I, and Yoneda II

Formalization of Sections 2–4 of Eduardo J. Dubuc, *From Yoneda to Topoi morphisms*,
`arXiv:2312.04716v1`:

1. **Strict and universal strict epimorphic families**: equivalence between Mathlib's
   `EffectiveEpiFamily` and the explicit unique-factorization condition over generalized
   elements, universal strict epimorphic families via `UniversalEffectiveEpiFamily`, and
   characterizations via pullback stability and the canonical topology `Sheaf.canonicalTopology`.
2. **Yoneda I (Yoneda's Lemma)**: bijective correspondence `(yoneda.obj C ⟶ F) ≃ F.obj (op C)`,
   existence-uniqueness for the unit element `ξ = θ.app (op C) (𝟙 C)`, naturality in both the
   object and functor variables, and full faithfulness of `yoneda`.
3. **Yoneda II (Density of Yoneda and Co-Yoneda)**: identification of the category of elements
   `(π F).leftOp`, the bijective correspondence between natural transformations `F ⟶ H` and
   cocones over `(π F).leftOp ⋙ yoneda` with vertex `H`, the colimit cocone
   `Functor.Elements.yonedaCocone`, and the dual covariant colimit cocone `coyonedaCocone` over
   `(π p).op ⋙ coyoneda`.

## Main declarations

* **Section 2 (Strict epimorphic families)**:
  `Papers.arxiv_2312_04716.IsStrictEpiFamily`,
  `Papers.arxiv_2312_04716.isStrictEpiFamily_iff_effectiveEpiFamily`,
  `Papers.arxiv_2312_04716.effectiveEpiFamily_iff_unique_desc`,
  `Papers.arxiv_2312_04716.IsUniversalEffectiveEpiFamily`,
  `Papers.arxiv_2312_04716.universalEffectiveEpiFamily_iff_forall_isPullback_isStrictEpiFamily`,
  `Papers.arxiv_2312_04716.universalEffectiveEpiFamily_iff_mem_canonicalTopology`,
  `Papers.arxiv_2312_04716.isUniversalEffectiveEpiFamily_iff_universalEffectiveEpiFamily`,
  `Papers.arxiv_2312_04716.isUniversalEffectiveEpiFamily_iff_forall_pullback_effectiveEpimorphic`,
  `Papers.arxiv_2312_04716.isUniversalEffectiveEpiFamily_iff_pullback`.
* **Section 3 (Yoneda I)**:
  `Papers.arxiv_2312_04716.yonedaI_equiv`,
  `Papers.arxiv_2312_04716.yonedaI_equiv_apply`,
  `Papers.arxiv_2312_04716.yonedaI_equiv_symm_app`,
  `Papers.arxiv_2312_04716.yonedaI_existsUnique`,
  `Papers.arxiv_2312_04716.yonedaI_naturality_obj`,
  `Papers.arxiv_2312_04716.yonedaI_naturality_functor`,
  `Papers.arxiv_2312_04716.yoneda_fullyFaithful`.
* **Section 4 (Yoneda II and dual)**:
  `Papers.arxiv_2312_04716.yonedaII_natTransToCocone`,
  `Papers.arxiv_2312_04716.yonedaII_coconeToNatTrans`,
  `Papers.arxiv_2312_04716.yonedaII_natTransEquivCocone`,
  `Papers.arxiv_2312_04716.yonedaII_existsUnique`,
  `Papers.arxiv_2312_04716.yonedaII_isColimit`,
  `Papers.arxiv_2312_04716.coyonedaCocone`,
  `Papers.arxiv_2312_04716.isColimitCoyonedaCoconeObj`,
  `Papers.arxiv_2312_04716.isColimitCoyonedaCocone`,
  `Papers.arxiv_2312_04716.coyonedaII_natTransEquivCocone`,
  `Papers.arxiv_2312_04716.coyonedaII_existsUnique`.

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`):
  - Section `\ref{cat_prelim}`, `\label{sef}`: `IsStrictEpiFamily`,
    `isStrictEpiFamily_iff_effectiveEpiFamily`, `effectiveEpiFamily_iff_unique_desc`,
    `IsUniversalEffectiveEpiFamily`,
    `universalEffectiveEpiFamily_iff_forall_isPullback_isStrictEpiFamily`,
    `universalEffectiveEpiFamily_iff_mem_canonicalTopology`,
    `isUniversalEffectiveEpiFamily_iff_universalEffectiveEpiFamily`,
    `isUniversalEffectiveEpiFamily_iff_forall_pullback_effectiveEpimorphic`,
    `isUniversalEffectiveEpiFamily_iff_pullback`.
  - Section `\ref{sec_yoneda1}`, `\label{yoneda1}`: `yonedaI_equiv`, `yonedaI_existsUnique`,
    `yonedaI_naturality_obj`, `yonedaI_naturality_functor`; Corollary 3.2: `yoneda_fullyFaithful`.
  - Section `\ref{sec_yoneda2}`, `\label{yoneda2}`: `yonedaII_natTransEquivCocone`,
    `yonedaII_existsUnique`, `yonedaII_isColimit`.
  - Section `\ref{sec_yoneda7}` (dual case of Yoneda II): `coyonedaCocone`,
    `isColimitCoyonedaCoconeObj`, `isColimitCoyonedaCocone`, `coyonedaII_natTransEquivCocone`,
    `coyonedaII_existsUnique`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits Opposite ConcreteCategory PaperLib.CategoryTheory

/-! ## 1. Strict and universal strict epimorphic families -/

section StrictEpimorphicFamilies

variable {C : Type u} [Category.{v} C]

/-- A family of morphisms `π : (i : ι) → X i ⟶ B` is *strict epimorphic* (Definition `sef`) if
every compatible family `f : (i : ι) → X i ⟶ Y` (meaning `x ≫ π i = y ≫ π j → x ≫ f i = y ≫ f j`
for all `Z`, `i`, `j`, `x : Z ⟶ X i`, `y : Z ⟶ X j`) factors uniquely through `π` via a morphism
`m : B ⟶ Y`. -/
def IsStrictEpiFamily {B : C} {ι : Type w} (X : ι → C) (π : (i : ι) → X i ⟶ B) : Prop :=
  ∀ {Y : C} (f : (i : ι) → X i ⟶ Y),
    (∀ {Z : C} (i j : ι) (x : Z ⟶ X i) (y : Z ⟶ X j),
      x ≫ π i = y ≫ π j → x ≫ f i = y ≫ f j) →
    ∃! m : B ⟶ Y, ∀ i : ι, π i ≫ m = f i

@[simp]
lemma isStrictEpiFamily_def {B : C} {ι : Type w} (X : ι → C) (π : (i : ι) → X i ⟶ B) :
    IsStrictEpiFamily X π ↔
      ∀ {Y : C} (f : (i : ι) → X i ⟶ Y),
        (∀ {Z : C} (i j : ι) (x : Z ⟶ X i) (y : Z ⟶ X j),
          x ≫ π i = y ≫ π j → x ≫ f i = y ≫ f j) →
        ∃! m : B ⟶ Y, ∀ i : ι, π i ≫ m = f i :=
  Iff.rfl

/-- `IsStrictEpiFamily X π` agrees with Mathlib's `EffectiveEpiFamily X π`. -/
theorem isStrictEpiFamily_iff_effectiveEpiFamily {B : C} {ι : Type w} (X : ι → C)
    (π : (i : ι) → X i ⟶ B) :
    IsStrictEpiFamily X π ↔ EffectiveEpiFamily X π := by
  constructor
  · intro h
    classical
    refine ⟨⟨{
      desc := fun f hf => (h f hf).choose
      fac := fun f hf i => (h f hf).choose_spec.1 i
      uniq := fun f hf m hm => (h f hf).choose_spec.2 m hm }⟩⟩
  · intro _ Y f hf
    exact ⟨EffectiveEpiFamily.desc X π f hf,
      fun i => EffectiveEpiFamily.fac X π f hf i,
      fun m hm => EffectiveEpiFamily.uniq X π f hf m hm⟩

/-- An `EffectiveEpiFamily X π` is characterized by unique descent of every compatible family
`f : (i : ι) → X i ⟶ Y`. -/
theorem effectiveEpiFamily_iff_unique_desc {B : C} {ι : Type w} (X : ι → C)
    (π : (i : ι) → X i ⟶ B) :
    EffectiveEpiFamily X π ↔ IsStrictEpiFamily X π :=
  (isStrictEpiFamily_iff_effectiveEpiFamily X π).symm

/-- A family `π : (i : ι) → X i ⟶ B` is *universally strict epimorphic* (Definition `sef`),
identified with the canonical carrier `CategoryTheory.UniversalEffectiveEpiFamily X π`. -/
abbrev IsUniversalEffectiveEpiFamily {B : C} {ι : Type w} (X : ι → C) (π : (i : ι) → X i ⟶ B) :
    Prop :=
  UniversalEffectiveEpiFamily X π

lemma isUniversalEffectiveEpiFamily_def {B : C} {ι : Type w} (X : ι → C)
    (π : (i : ι) → X i ⟶ B) :
    IsUniversalEffectiveEpiFamily X π ↔ UniversalEffectiveEpiFamily X π :=
  Iff.rfl

/-- Characterization of `UniversalEffectiveEpiFamily` matching Dubuc's definition (Definition
`sef`): every pullback family along any base change `g : B' ⟶ B` is a strict epimorphic family
(`IsStrictEpiFamily`). -/
theorem universalEffectiveEpiFamily_iff_forall_isPullback_isStrictEpiFamily {B : C} {ι : Type w}
    (X : ι → C) (π : (i : ι) → X i ⟶ B) :
    UniversalEffectiveEpiFamily X π ↔
      ∀ {B' : C} {g : B' ⟶ B} {P : ι → C} {fst : (i : ι) → P i ⟶ B'}
        {snd : (i : ι) → P i ⟶ X i},
        (∀ i, IsPullback (fst i) (snd i) g (π i)) → IsStrictEpiFamily P fst := by
  rw [universalEffectiveEpiFamily_iff]
  simp only [isStrictEpiFamily_iff_effectiveEpiFamily]

/-- In a category with pullbacks, `UniversalEffectiveEpiFamily X π` holds if and only if the
generated sieve `Sieve.ofArrows X π` belongs to `Sheaf.canonicalTopology C B`. -/
theorem universalEffectiveEpiFamily_iff_mem_canonicalTopology [HasPullbacks C] {B : C} {ι : Type w}
    (X : ι → C) (π : (i : ι) → X i ⟶ B) :
    UniversalEffectiveEpiFamily X π ↔ Sieve.ofArrows X π ∈ Sheaf.canonicalTopology C B :=
  (Sheaf.ofArrows_mem_canonicalTopology_iff X π).symm

/-- In a category with pullbacks, `IsUniversalEffectiveEpiFamily X π` is equivalent to every
pullback of the generated sieve `Sieve.ofArrows X π` along any morphism `g : B' ⟶ B` being
effective epimorphic. -/
theorem isUniversalEffectiveEpiFamily_iff_forall_pullback_effectiveEpimorphic [HasPullbacks C]
    {B : C} {ι : Type w} (X : ι → C) (π : (i : ι) → X i ⟶ B) :
    IsUniversalEffectiveEpiFamily X π ↔
      ∀ {B' : C} (g : B' ⟶ B), ((Sieve.ofArrows X π).pullback g).EffectiveEpimorphic := by
  rw [isUniversalEffectiveEpiFamily_def, universalEffectiveEpiFamily_iff_mem_canonicalTopology,
    Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic,
    Sieve.universallyEffectiveEpimorphic_iff]

/-- Every universally effective epimorphic family is strict epimorphic (`EffectiveEpiFamily`). -/
theorem isUniversalEffectiveEpiFamily_to_effectiveEpiFamily {B : C} {ι : Type w} (X : ι → C)
    (π : (i : ι) → X i ⟶ B) (h : IsUniversalEffectiveEpiFamily X π) :
    EffectiveEpiFamily X π :=
  @UniversalEffectiveEpiFamily.toEffectiveEpiFamily C _ B ι X π h

/-- `IsUniversalEffectiveEpiFamily X π` is definitionally `UniversalEffectiveEpiFamily X π`. -/
theorem isUniversalEffectiveEpiFamily_iff_universalEffectiveEpiFamily {B : C} {ι : Type w}
    (X : ι → C) (π : (i : ι) → X i ⟶ B) :
    IsUniversalEffectiveEpiFamily X π ↔ UniversalEffectiveEpiFamily X π :=
  Iff.rfl

/-- In a category with pullbacks, `IsUniversalEffectiveEpiFamily X π` holds if and only if for
every base change `g : B' ⟶ B`, the pulled-back family `fun i ↦ pullback.fst g (π i)` is an
`EffectiveEpiFamily` (equivalently `IsStrictEpiFamily`). -/
theorem isUniversalEffectiveEpiFamily_iff_pullback [HasPullbacks C] {B : C} {ι : Type w}
    (X : ι → C) (π : (i : ι) → X i ⟶ B) :
    IsUniversalEffectiveEpiFamily X π ↔
      ∀ {B' : C} (g : B' ⟶ B),
        EffectiveEpiFamily (fun i ↦ Limits.pullback g (π i))
          (fun i ↦ pullback.fst g (π i)) :=
  universalEffectiveEpiFamily_iff_forall_pullback_fst X π

end StrictEpimorphicFamilies

/-! ## 2. Yoneda I: Yoneda's Lemma -/

section YonedaI

variable {C : Type u} [Category.{v} C]

/-- **Yoneda I (Yoneda's Lemma).** For any `X : C` and `F : Cᵒᵖ ⥤ Type v`, natural
transformations `yoneda.obj X ⟶ F` are in canonical bijection with elements of `F.obj (op X)`. -/
def yonedaI_equiv (X : C) (F : Cᵒᵖ ⥤ Type v) : (yoneda.obj X ⟶ F) ≃ F.obj (op X) :=
  yonedaEquiv

@[simp]
lemma yonedaI_equiv_apply (X : C) (F : Cᵒᵖ ⥤ Type v) (θ : yoneda.obj X ⟶ F) :
    yonedaI_equiv X F θ = θ.app (op X) (𝟙 X) :=
  rfl

@[simp]
lemma yonedaI_equiv_symm_app (X : C) (F : Cᵒᵖ ⥤ Type v) (ξ : F.obj (op X)) (Y : Cᵒᵖ) :
    ((yonedaI_equiv X F).symm ξ).app Y = ↾fun f ↦ F.map f.op ξ :=
  rfl

/-- Existence and uniqueness form of Yoneda's lemma: for every `ξ : F.obj (op X)`, there exists a
unique natural transformation `θ : yoneda.obj X ⟶ F` such that `θ.app (op X) (𝟙 X) = ξ`. -/
theorem yonedaI_existsUnique (X : C) (F : Cᵒᵖ ⥤ Type v) (ξ : F.obj (op X)) :
    ∃! θ : yoneda.obj X ⟶ F, θ.app (op X) (𝟙 X) = ξ :=
  ⟨(yonedaI_equiv X F).symm ξ, by simp [yonedaI_equiv], fun θ hθ =>
    (yonedaI_equiv X F).injective (by simpa [yonedaI_equiv_apply] using hθ)⟩

/-- Naturality of Yoneda's bijection in the object variable: for `g : Y ⟶ X` and
`θ : yoneda.obj X ⟶ F`, applying `F.map g.op` to `yonedaI_equiv X F θ` equals
`yonedaI_equiv Y F (yoneda.map g ≫ θ)`. -/
theorem yonedaI_naturality_obj {X Y : C} (F : Cᵒᵖ ⥤ Type v) (g : Y ⟶ X)
    (θ : yoneda.obj X ⟶ F) :
    F.map g.op (yonedaI_equiv X F θ) = yonedaI_equiv Y F (yoneda.map g ≫ θ) :=
  yonedaEquiv_naturality θ g

/-- Inverse naturality in the object variable: for `g : Y ⟶ X` and `ξ : F.obj (op X)`,
`(yonedaI_equiv Y F).symm (F.map g.op ξ) = yoneda.map g ≫ (yonedaI_equiv X F).symm ξ`. -/
theorem yonedaI_symm_naturality_obj {X Y : C} (F : Cᵒᵖ ⥤ Type v) (g : Y ⟶ X)
    (ξ : F.obj (op X)) :
    (yonedaI_equiv Y F).symm (F.map g.op ξ) = yoneda.map g ≫ (yonedaI_equiv X F).symm ξ :=
  (yonedaEquiv_symm_naturality_left g F ξ).symm

/-- Naturality of Yoneda's bijection in the functor variable: for `φ : F ⟶ G` and
`θ : yoneda.obj X ⟶ F`, `yonedaI_equiv X G (θ ≫ φ) = φ.app (op X) (yonedaI_equiv X F θ)`. -/
theorem yonedaI_naturality_functor (X : C) {F G : Cᵒᵖ ⥤ Type v} (φ : F ⟶ G)
    (θ : yoneda.obj X ⟶ F) :
    yonedaI_equiv X G (θ ≫ φ) = φ.app (op X) (yonedaI_equiv X F θ) :=
  yonedaEquiv_comp θ φ

/-- Inverse naturality in the functor variable: for `φ : F ⟶ G` and `ξ : F.obj (op X)`,
`(yonedaI_equiv X G).symm (φ.app (op X) ξ) = (yonedaI_equiv X F).symm ξ ≫ φ`. -/
theorem yonedaI_symm_naturality_functor (X : C) {F G : Cᵒᵖ ⥤ Type v} (φ : F ⟶ G)
    (ξ : F.obj (op X)) :
    (yonedaI_equiv X G).symm (φ.app (op X) ξ) = (yonedaI_equiv X F).symm ξ ≫ φ :=
  (yonedaEquiv_symm_naturality_right X φ ξ).symm

/-- **Corollary of Yoneda I.** The Yoneda functor `yoneda : C ⥤ Cᵒᵖ ⥤ Type v` is fully
faithful. -/
def yoneda_fullyFaithful : (yoneda (C := C)).FullyFaithful :=
  Yoneda.fullyFaithful

end YonedaI

/-! ## 3. Yoneda II: Density of Yoneda and Co-Yoneda -/

section YonedaII

variable {C : Type u} [Category.{v} C]

/-- Given a natural transformation `φ : F ⟶ H` between presheaves `F H : Cᵒᵖ ⥤ Type v`, the
induced cocone over `(Functor.Elements.π F).leftOp ⋙ yoneda` with vertex `H`, obtained by
postcomposing `Functor.Elements.yonedaCocone F` with `φ`. -/
def yonedaII_natTransToCocone {F H : Cᵒᵖ ⥤ Type v} (φ : F ⟶ H) :
    Cocone ((Functor.Elements.π F).leftOp ⋙ yoneda) where
  pt := H
  ι :=
    { app := fun e => (Functor.Elements.yonedaCocone F).ι.app e ≫ φ
      naturality := fun e₁ e₂ f => by
        dsimp
        rw [Category.comp_id, ← Category.assoc]
        have hw := (Functor.Elements.yonedaCocone F).w f
        dsimp at hw
        rw [hw] }

@[simp]
lemma yonedaII_natTransToCocone_ι_app {F H : Cᵒᵖ ⥤ Type v} (φ : F ⟶ H)
    (e : F.Elementsᵒᵖ) :
    (yonedaII_natTransToCocone φ).ι.app e =
      yonedaEquiv.symm e.unop.val ≫ φ :=
  rfl

/-- Given a cocone `μ` over `(Functor.Elements.π F).leftOp ⋙ yoneda` with vertex `H`, the
unique natural transformation `F ⟶ H` defined on `x : F.obj X` by
`yonedaEquiv (μ.ι.app (op (F.elementsMk X x)))`. -/
def yonedaII_coconeToNatTrans {F H : Cᵒᵖ ⥤ Type v}
    (μ : Cocone ((Functor.Elements.π F).leftOp ⋙ yoneda))
    (hpt : μ.pt = H) : F ⟶ H where
  app X := ↾fun x => hpt ▸ yonedaEquiv (μ.ι.app (op (F.elementsMk X x)))
  naturality {X Y} f := by
    ext x
    dsimp
    subst hpt
    let e₁ : F.Elements := F.elementsMk X x
    let e₂ : F.Elements := F.elementsMk Y (F.map f x)
    let α : e₁ ⟶ e₂ := Functor.Elements.homMk f rfl
    have hw := μ.w α.op
    dsimp at hw
    have hnat : yonedaEquiv (μ.ι.app (op e₂)) =
        yonedaEquiv (yoneda.map f.unop ≫ μ.ι.app (op e₁)) :=
      congrArg yonedaEquiv hw.symm
    dsimp [e₁, e₂] at hnat
    rw [hnat]
    exact (yonedaEquiv_naturality (μ.ι.app (op e₁)) f.unop).symm

/-- **Yoneda II (bijective correspondence).** For presheaves `F H : Cᵒᵖ ⥤ Type v`, natural
transformations `F ⟶ H` are in bijection with cocones over `(Functor.Elements.π F).leftOp ⋙ yoneda`
whose vertex is `H`. -/
def yonedaII_natTransEquivCocone (F H : Cᵒᵖ ⥤ Type v) :
    (F ⟶ H) ≃ { μ : Cocone ((Functor.Elements.π F).leftOp ⋙ yoneda) // μ.pt = H } where
  toFun φ := ⟨yonedaII_natTransToCocone φ, rfl⟩
  invFun μ := yonedaII_coconeToNatTrans μ.1 μ.2
  left_inv φ := by
    ext X x
    change yonedaEquiv (yonedaEquiv.symm x ≫ φ) = φ.app X x
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  right_inv μ := by
    rcases μ with ⟨⟨pt, ι⟩, rfl⟩
    refine Subtype.ext ?_
    change Cocone.mk pt _ = Cocone.mk pt ι
    congr 1
    ext e : 2
    apply yonedaEquiv.injective
    dsimp [yonedaII_natTransToCocone, yonedaII_coconeToNatTrans]
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- Existence and uniqueness form of Yoneda II: for every cocone `μ` over
`(Functor.Elements.π F).leftOp ⋙ yoneda`, there exists a unique natural transformation
`φ : F ⟶ μ.pt` factoring `μ` through `Functor.Elements.yonedaCocone F`. -/
theorem yonedaII_existsUnique {F : Cᵒᵖ ⥤ Type v}
    (μ : Cocone ((Functor.Elements.π F).leftOp ⋙ yoneda)) :
    ∃! φ : F ⟶ μ.pt, ∀ e : F.Elementsᵒᵖ,
      (Functor.Elements.yonedaCocone F).ι.app e ≫ φ = μ.ι.app e := by
  refine ⟨yonedaII_coconeToNatTrans μ rfl, fun e => ?_, fun φ hφ => ?_⟩
  · apply yonedaEquiv.injective
    dsimp [yonedaII_coconeToNatTrans]
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · ext X x
    have hcomp := hφ (op (F.elementsMk X x))
    dsimp [yonedaII_coconeToNatTrans]
    rw [← hcomp, yonedaEquiv_comp, Functor.Elements.yonedaCocone_ι_app, Equiv.apply_symm_apply]

/-- Every presheaf `F : Cᵒᵖ ⥤ Type v` is the colimit of `yoneda` over the opposite of its
category of elements via `Functor.Elements.yonedaCocone F`. -/
noncomputable def yonedaII_isColimit (F : Cᵒᵖ ⥤ Type v) :
    IsColimit (Functor.Elements.yonedaCocone F) :=
  Functor.Elements.isColimitYonedaCocone F

/-- Dual (covariant) Yoneda II cocone: for `p : C ⥤ Type v`, the cocone with vertex `p` over
`(Functor.Elements.π p).op ⋙ coyoneda`, whose leg at `op (X, x)` is `coyonedaEquiv.symm x`. -/
@[implicit_reducible, simps]
def coyonedaCocone (p : C ⥤ Type v) :
    Cocone ((Functor.Elements.π p).op ⋙ coyoneda) where
  pt := p
  ι.app e := coyonedaEquiv.symm e.unop.val
  ι.naturality e₁ e₂ f := by
    dsimp
    rw [Category.comp_id, ← f.unop.map_val, coyonedaEquiv_symm_map]

/-- Evaluated at any `Y : C`, the covariant cocone `coyonedaCocone p` is a colimit cocone in
`Type v`. -/
noncomputable def isColimitCoyonedaCoconeObj (p : C ⥤ Type v) (Y : C) :
    IsColimit (((evaluation C (Type v)).obj Y).mapCocone (coyonedaCocone p)) := by
  refine Nonempty.some ?_
  rw [Types.isColimit_iff_coconeTypesIsColimit]
  refine ⟨⟨fun y₁ y₂ hy => ?_, fun z => ?_⟩⟩
  · obtain ⟨⟨e₁⟩, f₁, rfl⟩ := Functor.ιColimitType_jointly_surjective _ y₁
    obtain ⟨⟨e₂⟩, f₂, rfl⟩ := Functor.ιColimitType_jointly_surjective _ y₂
    have hred (e : p.Elements) (f : e.obj ⟶ Y) :
        (((Functor.Elements.π p).op ⋙ coyoneda) ⋙
          (evaluation C (Type v)).obj Y).ιColimitType (op e) f =
        Functor.ιColimitType _
          (op (p.elementsMk Y (p.map f e.val))) (𝟙 Y) :=
      Functor.ιColimitType_eq_of_map_eq_map _ _ _ (𝟙 _)
        ((Functor.Elements.homMk f rfl : e ⟶ p.elementsMk Y (p.map f e.val)).op) (by
          simp)
    rw [hred e₁ f₁, hred e₂ f₂]
    dsimp [Functor.coconeTypesEquiv] at hy
    have hy' : p.map f₁ e₁.val = p.map f₂ e₂.val := by simpa using hy
    congr 3
  · refine ⟨Functor.ιColimitType _ (op (p.elementsMk Y z)) (𝟙 Y), ?_⟩
    simp [Functor.coconeTypesEquiv]

/-- **Dual of Yoneda II.** Any covariant functor `p : C ⥤ Type v` is the colimit of
`(Functor.Elements.π p).op ⋙ coyoneda` via `coyonedaCocone p`. -/
noncomputable def isColimitCoyonedaCocone (p : C ⥤ Type v) :
    IsColimit (coyonedaCocone p) :=
  evaluationJointlyReflectsColimits _ (isColimitCoyonedaCoconeObj p)

/-- Bijective correspondence for covariant functors `p q : C ⥤ Type v`: natural transformations
`p ⟶ q` correspond bijectively to cocones over `(Functor.Elements.π p).op ⋙ coyoneda` with
vertex `q`. -/
def coyonedaII_natTransEquivCocone (p q : C ⥤ Type v) :
    (p ⟶ q) ≃ { μ : Cocone ((Functor.Elements.π p).op ⋙ coyoneda) // μ.pt = q } where
  toFun φ :=
    ⟨{ pt := q
       ι :=
         { app := fun e => (coyonedaCocone p).ι.app e ≫ φ
           naturality := fun e₁ e₂ f => by
             dsimp
             rw [Category.comp_id, ← Category.assoc]
             have hw := (coyonedaCocone p).w f
             dsimp at hw
             rw [hw] } }, rfl⟩
  invFun μ :=
    { app := fun X => ↾fun x => μ.2 ▸ coyonedaEquiv (μ.1.ι.app (op (p.elementsMk X x)))
      naturality := fun {X Y} f => by
        ext x
        dsimp
        obtain ⟨μ, hpt⟩ := μ
        dsimp at hpt ⊢
        subst hpt
        let e₁ : p.Elements := p.elementsMk X x
        let e₂ : p.Elements := p.elementsMk Y (p.map f x)
        let α : e₁ ⟶ e₂ := Functor.Elements.homMk f rfl
        have hw := μ.w α.op
        dsimp at hw
        have hnat : coyonedaEquiv (μ.ι.app (op e₂)) =
            coyonedaEquiv (coyoneda.map f.op ≫ μ.ι.app (op e₁)) :=
          congrArg coyonedaEquiv hw.symm
        dsimp [e₁, e₂] at hnat
        rw [hnat]
        exact (coyonedaEquiv_naturality (μ.ι.app (op e₁)) f).symm }
  left_inv φ := by
    ext X x
    dsimp
    rw [coyonedaEquiv_comp, Equiv.apply_symm_apply]
  right_inv μ := by
    rcases μ with ⟨⟨pt, ι⟩, rfl⟩
    refine Subtype.ext ?_
    change Cocone.mk pt _ = Cocone.mk pt ι
    congr 1
    ext e : 2
    apply coyonedaEquiv.injective
    dsimp
    rw [coyonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- Existence and uniqueness form of the dual (covariant) Yoneda II: for every cocone `μ` over
`(Functor.Elements.π p).op ⋙ coyoneda`, there exists a unique natural transformation `φ : p ⟶ μ.pt`
factoring `μ` through `coyonedaCocone p`. -/
theorem coyonedaII_existsUnique {p : C ⥤ Type v}
    (μ : Cocone ((Functor.Elements.π p).op ⋙ coyoneda)) :
    ∃! φ : p ⟶ μ.pt, ∀ e : p.Elementsᵒᵖ,
      (coyonedaCocone p).ι.app e ≫ φ = μ.ι.app e := by
  refine ⟨(coyonedaII_natTransEquivCocone p μ.pt).symm ⟨μ, rfl⟩, fun e => ?_, fun φ hφ => ?_⟩
  · apply coyonedaEquiv.injective
    dsimp [coyonedaII_natTransEquivCocone]
    rw [coyonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · ext X x
    have hcomp := hφ (op (p.elementsMk X x))
    dsimp [coyonedaII_natTransEquivCocone]
    rw [← hcomp, coyonedaEquiv_comp, coyonedaCocone_ι_app, Equiv.apply_symm_apply]

end YonedaII

end Papers.arxiv_2312_04716
