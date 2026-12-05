module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Categories with dependent
   arrows", arXiv:2303.14754 (v1), https://arxiv.org/abs/2303.14754. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2303_14754/README.md.
-/

public import Papers.arxiv_2303_14754.FamCategory
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.SingleObj
import Mathlib.Tactic.Ring

/-!
# Categories with Family-Arrows and Sigma-Objects

Formalization of categories with family-arrows and Sigma-objects (`(fam, Σ)`-categories),
structure-preserving `(fam, Σ)`-functors, canonical examples (trivial Sigma-objects, constant
families and coslices with binary products, weak Sigma-objects in slice categories, and
commutative-ring single-object groupoids lacking terminal objects), and transport isomorphisms
between global fibers over terminal objects.

## Main declarations

- `Papers.arxiv_2303_14754.FamSigmaCategory`: `(fam, Σ)`-category structure extending
  `FamCategory` with `sigmaObj`, `pr₁`, `sigmaMap`, pullback squares, and strict
  identity/composition laws, plus `sigmaMap_comp_pr₁` and `isPullback_paste`.
- `Papers.arxiv_2303_14754.FamSigmaFunctor`: `(fam, Σ)`-functor extending `FamFunctor` and
  preserving `sigmaObj`, `pr₁`, and `sigmaMap`, together with identity and composition.
- `Papers.arxiv_2303_14754.FamSigmaCategory.trivial`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.const`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.coslice`: trivial Sigma-objects on any `FamCategory`
  and constant-family and coslice Sigma-objects via binary products.
- `Papers.arxiv_2303_14754.sliceSigmaObj`, `Papers.arxiv_2303_14754.slicePr₁`,
  `Papers.arxiv_2303_14754.sliceSigmaMap`,
  `Papers.arxiv_2303_14754.sliceWeakSigma_isPullback`: weak Sigma-objects in `Over a` under
  `Over.pullback`, with weak coherence isomorphisms `sliceWeakSigmaIdIso` and
  `sliceWeakSigmaCompIso`.
- `Papers.arxiv_2303_14754.isPullback_of_commSq_singleObj_addGroup`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.commRing`,
  `Papers.arxiv_2303_14754.FamSigmaFunctor.ofRingHom`,
  `Papers.arxiv_2303_14754.not_hasTerminal_singleObj_multiplicative_of_nontrivial`,
  `Papers.arxiv_2303_14754.not_hasTerminal_singleObj_multiplicative_int`,
  `Papers.arxiv_2303_14754.witness_commRing_int_no_terminal`: pullbacks in single-object
  additive-group categories, `(fam, Σ)`-structure on `SingleObj (Multiplicative R)` for a
  commutative ring `R`, induced `(fam, Σ)`-functors from ring homomorphisms, and nonexistence of
  terminal objects for nontrivial rings (with `ℤ` witness).
- `Papers.arxiv_2303_14754.FamSigmaCategory.transportArrow`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.transportIso`, and their `[Limits.HasTerminal C]`
  specializations (`transportArrowTerminal`, `transportIsoTerminal`): monicity of `sigmaMap` from
  a terminal object, projection uniqueness, and transport isomorphisms between fibers over equal
  global elements.

## Source correspondence

- `\label{def: fscat}` (Section 3): `Papers.arxiv_2303_14754.FamSigmaCategory`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.sigmaMap_comp_pr₁`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.isPullback_paste`.
- `\label{ex: strivial}` (Section 3): `Papers.arxiv_2303_14754.FamSigmaCategory.trivial`.
- `\label{ex: sconst}` and coslice prose (Section 3):
  `Papers.arxiv_2303_14754.FamSigmaCategory.const`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.coslice`.
- `\label{ex: fslice}` (Section 3, second occurrence): `Papers.arxiv_2303_14754.sliceSigmaObj`,
  `Papers.arxiv_2303_14754.slicePr₁`, `Papers.arxiv_2303_14754.sliceSigmaMap`,
  `Papers.arxiv_2303_14754.sliceWeakSigma_isPullback`,
  `Papers.arxiv_2303_14754.sliceWeakSigmaIdIso`,
  `Papers.arxiv_2303_14754.sliceWeakSigmaCompIso`.
- `\label{ex: crings}` and prose on `(fam, Σ)`-functors (Section 3):
  `Papers.arxiv_2303_14754.FamSigmaFunctor`,
  `Papers.arxiv_2303_14754.isPullback_of_commSq_singleObj_addGroup`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.commRing`,
  `Papers.arxiv_2303_14754.FamSigmaFunctor.ofRingHom`,
  `Papers.arxiv_2303_14754.FamSigmaFunctor.ofRingHom_id`,
  `Papers.arxiv_2303_14754.FamSigmaFunctor.ofRingHom_comp`,
  `Papers.arxiv_2303_14754.not_hasTerminal_singleObj_multiplicative_of_nontrivial`,
  `Papers.arxiv_2303_14754.not_hasTerminal_singleObj_multiplicative_int`,
  `Papers.arxiv_2303_14754.witness_commRing_int_no_terminal`.
- `\label{prp: transp1}` (Section 3):
  `Papers.arxiv_2303_14754.FamSigmaCategory.mono_sigmaMap_of_isTerminal`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.pr₁_comp_eq_terminal_from_of_isTerminal`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.transportArrow`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.transportArrow_comp_sigmaMap`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.transportArrow_comp_inv`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.inv_comp_transportArrow`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.isIso_transportArrow`,
  `Papers.arxiv_2303_14754.FamSigmaCategory.transportIso`, and their `[Limits.HasTerminal C]`
  specializations at `⊤_ C`.

## Formalization Notes

None in the declarations of this module. (Note: in Mathlib, the single-object category of the
additive group `(R, +, 0)` of a ring `R` is `SingleObj (Multiplicative R)`, since `SingleObj`
takes a multiplicative monoid.)
-/

public section

namespace Papers.arxiv_2303_14754

open CategoryTheory

universe w w₁ w₂ w' v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. `(fam, Σ)`-Categories -/

/-- A `(fam, Σ)`-category structure on a category `C` extends a `FamCategory` structure with
Sigma-objects `sigmaObj a l : C`, first projections `pr₁ a l : sigmaObj a l ⟶ a`, and pullback
morphisms `sigmaMap l f : sigmaObj b (comp l f) ⟶ sigmaObj a l` satisfying the strict identity
law `(σ₁)` and strict associativity law `(σ₂)`. -/
structure FamSigmaCategory (C : Type u) [Category.{v} C] : Type (max u v (w + 1))
    extends FamCategory.{w} C where
  /-- The Sigma-object `∑_a λ` associated to a family-arrow `λ : fHom a`. -/
  sigmaObj : ∀ (a : C), fHom a → C
  /-- The first-projection arrow `pr₁^{a, λ} : ∑_a λ ⟶ a`. -/
  pr₁ : ∀ (a : C) (l : fHom a), sigmaObj a l ⟶ a
  /-- The pullback morphism `Σ_λ f : ∑_b (λ ∘ f) ⟶ ∑_a λ` along `f : b ⟶ a`. -/
  sigmaMap : ∀ {a b : C} (l : fHom a) (f : b ⟶ a), sigmaObj b (comp l f) ⟶ sigmaObj a l
  /-- The commutative square formed by `sigmaMap l f`, `pr₁`, and `f` is a pullback. -/
  isPullback : ∀ {a b : C} (l : fHom a) (f : b ⟶ a),
    IsPullback (sigmaMap l f) (pr₁ b (comp l f)) (pr₁ a l) f
  /-- Strict identity law `(σ₁)`: `Σ_λ (𝟙 a) = 𝟙 (∑_a λ)` up to `comp_id`. -/
  sigmaMap_id : ∀ {a : C} (l : fHom a),
    sigmaMap l (𝟙 a) = eqToHom (congrArg (sigmaObj a) (comp_id l)) := by cat_disch
  /-- Strict associativity law `(σ₂)`: `Σ_λ (g ≫ f) = Σ_{λ ∘ f} g ≫ Σ_λ f` up to `comp_assoc`. -/
  sigmaMap_comp : ∀ {a b c : C} (l : fHom a) (f : b ⟶ a) (g : c ⟶ b),
    sigmaMap l (g ≫ f) =
      eqToHom (congrArg (sigmaObj c) (comp_assoc l f g)) ≫
        sigmaMap (comp l f) g ≫ sigmaMap l f := by cat_disch

attribute [scoped simp] FamSigmaCategory.sigmaMap_id FamSigmaCategory.sigmaMap_comp

namespace FamSigmaCategory

section Basic

variable {C : Type u} [Category.{v} C] (FS : FamSigmaCategory.{w} C)

/-- Commutativity of the Sigma pullback square: `Σ_λ f ≫ pr₁^{a, λ} = pr₁^{b, λ ∘ f} ≫ f`. -/
@[reassoc (attr := simp)]
lemma sigmaMap_comp_pr₁ {a b : C} (l : FS.fHom a) (f : b ⟶ a) :
    FS.sigmaMap l f ≫ FS.pr₁ a l = FS.pr₁ b (FS.comp l f) ≫ f :=
  (FS.isPullback l f).w

/-- Compatibility of `eqToHom` along equal family-arrows with `pr₁`. -/
@[reassoc (attr := simp)]
lemma eqToHom_comp_pr₁ {a : C} {l₁ l₂ : FS.fHom a} (h : l₁ = l₂) :
    eqToHom (congrArg (FS.sigmaObj a) h) ≫ FS.pr₁ a l₂ = FS.pr₁ a l₁ := by
  subst h
  simp

/-- Horizontal pullback pasting of two Sigma pullback squares along `f : b ⟶ a` and `g : c ⟶ b`. -/
lemma isPullback_paste {a b c : C} (l : FS.fHom a) (f : b ⟶ a) (g : c ⟶ b) :
    IsPullback (FS.sigmaMap (FS.comp l f) g ≫ FS.sigmaMap l f)
      (FS.pr₁ c (FS.comp (FS.comp l f) g)) (FS.pr₁ a l) (g ≫ f) :=
  (FS.isPullback (FS.comp l f) g).paste_horiz (FS.isPullback l f)

end Basic

end FamSigmaCategory

/-! ### 2. `(fam, Σ)`-Functors -/

/-- A `(fam, Σ)`-functor between `(fam, Σ)`-categories `FS₁` and `FS₂` is a `FamFunctor` whose
underlying functor strictly preserves `sigmaObj` and commutes with `pr₁` and `sigmaMap` via the
resulting `eqToHom` identifications. -/
structure FamSigmaFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (FS₁ : FamSigmaCategory.{w₁} C) (FS₂ : FamSigmaCategory.{w₂} D) :
    Type (max u₁ v₁ u₂ v₂ w₁ w₂)
    extends FamFunctor FS₁.toFamCategory FS₂.toFamCategory where
  /-- Strict preservation of Sigma-objects: `∑_{F a} F(λ) = F(∑_a λ)`. -/
  map_sigmaObj : ∀ {a : C} (l : FS₁.fHom a),
    FS₂.sigmaObj (toFunctor.obj a) (mapFam l) = toFunctor.obj (FS₁.sigmaObj a l) := by cat_disch
  /-- Compatibility of `pr₁` with `toFunctor` and `map_sigmaObj`. -/
  map_pr₁ : ∀ {a : C} (l : FS₁.fHom a),
    eqToHom (map_sigmaObj l) ≫ toFunctor.map (FS₁.pr₁ a l) =
      FS₂.pr₁ (toFunctor.obj a) (mapFam l) := by cat_disch
  /-- Compatibility of `sigmaMap` with `toFunctor`, `mapFam_comp`, and `map_sigmaObj`. -/
  map_sigmaMap : ∀ {a b : C} (l : FS₁.fHom a) (f : b ⟶ a),
    eqToHom ((congrArg (FS₂.sigmaObj (toFunctor.obj b)) (mapFam_comp l f).symm).trans
        (map_sigmaObj (FS₁.comp l f))) ≫
      toFunctor.map (FS₁.sigmaMap l f) =
      FS₂.sigmaMap (mapFam l) (toFunctor.map f) ≫ eqToHom (map_sigmaObj l) := by cat_disch

namespace FamSigmaFunctor

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {FS₁ : FamSigmaCategory.{w₁} C} {FS₂ : FamSigmaCategory.{w₂} D}
  {FS₃ : FamSigmaCategory.{w'} E}

/-- Extensionality for `(fam, Σ)`-functors. -/
@[ext (iff := false)]
theorem ext {F G : FamSigmaFunctor FS₁ FS₂} (h : F.toFamFunctor = G.toFamFunctor) : F = G := by
  cases F
  cases G
  dsimp at h
  subst h
  rfl

/-- The identity `(fam, Σ)`-functor on `FS₁`. -/
@[expose, simps!]
def id (FS₁ : FamSigmaCategory.{w₁} C) : FamSigmaFunctor FS₁ FS₁ where
  toFunctor := 𝟭 C
  mapFam l := l
  map_sigmaObj _ := rfl
  map_pr₁ _ := by simp
  map_sigmaMap _ _ := by simp

/-- Composition of `(fam, Σ)`-functors. -/
@[expose, simps!]
def comp (F : FamSigmaFunctor FS₁ FS₂) (G : FamSigmaFunctor FS₂ FS₃) :
    FamSigmaFunctor FS₁ FS₃ where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  mapFam l := G.mapFam (F.mapFam l)
  mapFam_comp l f := by
    rw [F.mapFam_comp, G.mapFam_comp]
    rfl
  map_sigmaObj l :=
    (G.map_sigmaObj (F.mapFam l)).trans (congrArg G.toFunctor.obj (F.map_sigmaObj l))
  map_pr₁ {a} l := by
    calc
      eqToHom ((G.map_sigmaObj (F.mapFam l)).trans
          (congrArg G.toFunctor.obj (F.map_sigmaObj l))) ≫
        (F.toFunctor ⋙ G.toFunctor).map (FS₁.pr₁ a l)
      _ = eqToHom (G.map_sigmaObj (F.mapFam l)) ≫
          eqToHom (congrArg G.toFunctor.obj (F.map_sigmaObj l)) ≫
            G.toFunctor.map (F.toFunctor.map (FS₁.pr₁ a l)) := by
          rw [← eqToHom_trans, Category.assoc]; rfl
      _ = eqToHom (G.map_sigmaObj (F.mapFam l)) ≫
          G.toFunctor.map (eqToHom (F.map_sigmaObj l) ≫ F.toFunctor.map (FS₁.pr₁ a l)) := by
          rw [← eqToHom_map G.toFunctor (F.map_sigmaObj l), G.toFunctor.map_comp]
      _ = eqToHom (G.map_sigmaObj (F.mapFam l)) ≫
          G.toFunctor.map (FS₂.pr₁ (F.toFunctor.obj a) (F.mapFam l)) := by
          rw [F.map_pr₁]
      _ = FS₃.pr₁ ((F.toFunctor ⋙ G.toFunctor).obj a) (G.mapFam (F.mapFam l)) := by
          rw [G.map_pr₁]; rfl
  map_sigmaMap {a b} l f := by
    have hp₁ :
        eqToHom ((congrArg (FS₃.sigmaObj (G.toFunctor.obj (F.toFunctor.obj b)))
            (Eq.trans (congrArg G.mapFam (F.mapFam_comp l f))
              (G.mapFam_comp (F.mapFam l) (F.toFunctor.map f))).symm).trans
          ((G.map_sigmaObj (F.mapFam (FS₁.comp l f))).trans
            (congrArg G.toFunctor.obj (F.map_sigmaObj (FS₁.comp l f))))) =
        eqToHom (congrArg (FS₃.sigmaObj (G.toFunctor.obj (F.toFunctor.obj b)))
            (G.mapFam_comp (F.mapFam l) (F.toFunctor.map f)).symm) ≫
          eqToHom (G.map_sigmaObj (FS₂.comp (F.mapFam l) (F.toFunctor.map f))) ≫
          eqToHom (congrArg G.toFunctor.obj
            ((congrArg (FS₂.sigmaObj (F.toFunctor.obj b)) (F.mapFam_comp l f).symm).trans
              (F.map_sigmaObj (FS₁.comp l f)))) := by
      rw [eqToHom_trans, eqToHom_trans]
    have hp₂ :
        eqToHom ((G.map_sigmaObj (F.mapFam l)).trans
          (congrArg G.toFunctor.obj (F.map_sigmaObj l))) =
        eqToHom (G.map_sigmaObj (F.mapFam l)) ≫
          eqToHom (congrArg G.toFunctor.obj (F.map_sigmaObj l)) := by
      rw [eqToHom_trans]
    calc
      eqToHom _ ≫ (F.toFunctor ⋙ G.toFunctor).map (FS₁.sigmaMap l f)
      _ = eqToHom (congrArg (FS₃.sigmaObj (G.toFunctor.obj (F.toFunctor.obj b)))
            (G.mapFam_comp (F.mapFam l) (F.toFunctor.map f)).symm) ≫
          eqToHom (G.map_sigmaObj (FS₂.comp (F.mapFam l) (F.toFunctor.map f))) ≫
          G.toFunctor.map (eqToHom ((congrArg (FS₂.sigmaObj (F.toFunctor.obj b))
              (F.mapFam_comp l f).symm).trans (F.map_sigmaObj (FS₁.comp l f))) ≫
            F.toFunctor.map (FS₁.sigmaMap l f)) := by
          rw [hp₁, Category.assoc, Category.assoc,
            ← eqToHom_map G.toFunctor ((congrArg (FS₂.sigmaObj (F.toFunctor.obj b))
              (F.mapFam_comp l f).symm).trans (F.map_sigmaObj (FS₁.comp l f))),
            G.toFunctor.map_comp]; rfl
      _ = eqToHom (congrArg (FS₃.sigmaObj (G.toFunctor.obj (F.toFunctor.obj b)))
            (G.mapFam_comp (F.mapFam l) (F.toFunctor.map f)).symm) ≫
          eqToHom (G.map_sigmaObj (FS₂.comp (F.mapFam l) (F.toFunctor.map f))) ≫
          G.toFunctor.map (FS₂.sigmaMap (F.mapFam l) (F.toFunctor.map f) ≫
            eqToHom (F.map_sigmaObj l)) := by
          rw [F.map_sigmaMap]
      _ = (eqToHom (congrArg (FS₃.sigmaObj (G.toFunctor.obj (F.toFunctor.obj b)))
              (G.mapFam_comp (F.mapFam l) (F.toFunctor.map f)).symm) ≫
            eqToHom (G.map_sigmaObj (FS₂.comp (F.mapFam l) (F.toFunctor.map f))) ≫
            G.toFunctor.map (FS₂.sigmaMap (F.mapFam l) (F.toFunctor.map f))) ≫
          eqToHom (congrArg G.toFunctor.obj (F.map_sigmaObj l)) := by
          simp only [G.toFunctor.map_comp, eqToHom_map, Category.assoc]
      _ = FS₃.sigmaMap (G.mapFam (F.mapFam l)) (G.toFunctor.map (F.toFunctor.map f)) ≫
          eqToHom ((G.map_sigmaObj (F.mapFam l)).trans
            (congrArg G.toFunctor.obj (F.map_sigmaObj l))) := by
          rw [eqToHom_trans_assoc, G.map_sigmaMap, Category.assoc, hp₂]

/-- Left identity law for `FamSigmaFunctor.comp`. -/
@[simp]
theorem id_comp (F : FamSigmaFunctor FS₁ FS₂) : (FamSigmaFunctor.id FS₁).comp F = F := by
  cases F with | mk F_fam _ _ _ => cases F_fam; rfl

/-- Right identity law for `FamSigmaFunctor.comp`. -/
@[simp]
theorem comp_id (F : FamSigmaFunctor FS₁ FS₂) : F.comp (FamSigmaFunctor.id FS₂) = F := by
  cases F with | mk F_fam _ _ _ => cases F_fam; rfl

/-- Associativity of `FamSigmaFunctor.comp`. -/
@[simp]
theorem comp_assoc {B : Type*} [Category* B] {FS₄ : FamSigmaCategory B}
    (F : FamSigmaFunctor FS₁ FS₂) (G : FamSigmaFunctor FS₂ FS₃)
    (H : FamSigmaFunctor FS₃ FS₄) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  cases F with | mk F_fam _ _ _ =>
  cases G with | mk G_fam _ _ _ =>
  cases H with | mk H_fam _ _ _ =>
  cases F_fam; cases G_fam; cases H_fam; rfl

end

end FamSigmaFunctor

/-! ### 3. Trivial, Constant, Coslice, and Slice Examples -/

namespace FamSigmaCategory

section Examples

variable {C : Type u} [Category.{v} C]

/-- Trivial `(fam, Σ)`-category structure on any `FamCategory`, setting `∑_a λ := a`,
`pr₁^{a, λ} := 𝟙 a`, and `Σ_λ f := f`. -/
@[expose, simps]
def trivial (F : FamCategory.{w} C) : FamSigmaCategory.{w} C where
  fHom := F.fHom
  comp := F.comp
  comp_id := F.comp_id
  comp_assoc := F.comp_assoc
  sigmaObj a _ := a
  pr₁ a _ := 𝟙 a
  sigmaMap _ f := f
  isPullback _ f := IsPullback.id_vert f
  sigmaMap_id _ := by simp
  sigmaMap_comp _ _ _ := by simp

/-- Constant-family `(fam, Σ)`-category structure on a category `C` with binary products, setting
`fHom _ := C`, `comp b _ := b`, `∑_a b := a ⨯ b`, `pr₁^{a, b} := prod.fst`, and
`Σ_b f := prod.map f (𝟙 b)`. -/
@[expose, simps]
noncomputable def const (C : Type u) [Category.{v} C] [Limits.HasBinaryProducts C] :
    FamSigmaCategory.{u} C where
  fHom _ := C
  comp b _ := b
  sigmaObj a b := Limits.prod a b
  pr₁ _ _ := Limits.prod.fst
  sigmaMap b f := Limits.prod.map f (𝟙 b)
  isPullback b f := (IsPullback.of_prod_fst_with_id f b).flip
  sigmaMap_id _ := by simp
  sigmaMap_comp _ _ _ := by simp

/-- Coslice `(fam, Σ)`-category structure on a category `C` with binary products, setting
`fHom a := Under a`, `comp l f := Under.mk (f ≫ l.hom)`, `∑_a l := a ⨯ l.right`,
`pr₁^{a, l} := prod.fst`, and `Σ_l f := prod.map f (𝟙 l.right)`. -/
@[expose, simps]
noncomputable def coslice (C : Type u) [Category.{v} C] [Limits.HasBinaryProducts C] :
    FamSigmaCategory.{max u v} C where
  fHom a := Under a
  comp l f := Under.mk (f ≫ l.hom)
  comp_id l := by
    cases l with | mk left right hom =>
    cases left
    simp [Under.mk, StructuredArrow.mk]
  comp_assoc l f g := by
    simp [Under.mk, Category.assoc]
  sigmaObj a l := Limits.prod a l.right
  pr₁ _ _ := Limits.prod.fst
  sigmaMap l f := Limits.prod.map f (𝟙 l.right)
  isPullback l f := (IsPullback.of_prod_fst_with_id f l.right).flip
  sigmaMap_id _ := by
    rw [eqToHom_refl]
    simp
  sigmaMap_comp _ _ _ := by
    rw [eqToHom_refl]
    simp

end Examples

end FamSigmaCategory

section SliceWeakSigma

variable {C : Type u} [Category.{v} C]

/-- The weak Sigma-object `∑_a λ := c` of a slice object `λ : c ⟶ a` in `Over a`. -/
@[expose]
def sliceSigmaObj {a : C} (l : Over a) : C := l.left

/-- Unfolding lemma for `sliceSigmaObj`. -/
@[simp]
lemma sliceSigmaObj_eq {a : C} (l : Over a) : sliceSigmaObj l = l.left := rfl

/-- The weak first projection `pr₁^{a, λ} := λ : ∑_a λ ⟶ a` of `λ` in `Over a`. -/
@[expose]
def slicePr₁ {a : C} (l : Over a) : sliceSigmaObj l ⟶ a := l.hom

/-- Unfolding lemma for `slicePr₁`. -/
@[simp]
lemma slicePr₁_eq {a : C} (l : Over a) : slicePr₁ l = l.hom := rfl

/-- The weak Sigma-morphism `Σ_λ f : ∑_b (λ ∘ f) ⟶ ∑_a λ` given by the first pullback
projection `Limits.pullback.fst l.hom f`. -/
@[expose]
noncomputable def sliceSigmaMap [Limits.HasPullbacks C] {a b : C} (l : Over a) (f : b ⟶ a) :
    sliceSigmaObj ((Over.pullback f).obj l) ⟶ sliceSigmaObj l :=
  Limits.pullback.fst l.hom f

/-- Unfolding lemma for `sliceSigmaMap`. -/
@[simp]
lemma sliceSigmaMap_eq [Limits.HasPullbacks C] {a b : C} (l : Over a) (f : b ⟶ a) :
    sliceSigmaMap l f = Limits.pullback.fst l.hom f := rfl

/-- The defining square of the weak Sigma-structure on `Over a` is a pullback square. -/
lemma sliceWeakSigma_isPullback [Limits.HasPullbacks C] {a b : C} (l : Over a) (f : b ⟶ a) :
    IsPullback (sliceSigmaMap l f) (slicePr₁ ((Over.pullback f).obj l)) (slicePr₁ l) f :=
  IsPullback.of_hasPullback l.hom f

/-- Weak identity isomorphism `(σ₁)` up to canonical isomorphism in `C` for slice Sigma-objects. -/
@[expose]
noncomputable def sliceWeakSigmaIdIso [Limits.HasPullbacks C] {a : C} (l : Over a) :
    sliceSigmaObj ((Over.pullback (𝟙 a)).obj l) ≅ sliceSigmaObj l :=
  (Over.forget a).mapIso (Over.pullbackId.app l)

/-- Definitional unfolding of `sliceWeakSigmaIdIso`. -/
lemma sliceWeakSigmaIdIso_def [Limits.HasPullbacks C] {a : C} (l : Over a) :
    sliceWeakSigmaIdIso l = (Over.forget a).mapIso (Over.pullbackId.app l) := rfl

/-- Weak associativity isomorphism `(σ₂)` up to canonical isomorphism in `C` for slice
Sigma-objects. -/
@[expose]
noncomputable def sliceWeakSigmaCompIso [Limits.HasPullbacks C] {a b c : C}
    (l : Over a) (f : b ⟶ a) (g : c ⟶ b) :
    sliceSigmaObj ((Over.pullback (g ≫ f)).obj l) ≅
      sliceSigmaObj ((Over.pullback g).obj ((Over.pullback f).obj l)) :=
  (Over.forget c).mapIso ((Over.pullbackComp g f).app l)

/-- Definitional unfolding of `sliceWeakSigmaCompIso`. -/
lemma sliceWeakSigmaCompIso_def [Limits.HasPullbacks C] {a b c : C}
    (l : Over a) (f : b ⟶ a) (g : c ⟶ b) :
    sliceWeakSigmaCompIso l f g = (Over.forget c).mapIso ((Over.pullbackComp g f).app l) := rfl

end SliceWeakSigma

/-! ### 4. Commutative Rings as `(fam, Σ)`-Categories Without Terminal Objects -/

/-- Every commutative square in the single-object category `SingleObj (Multiplicative G)` of an
additive group `G` is a pullback square. -/
theorem isPullback_of_commSq_singleObj_addGroup {G : Type u} [AddGroup G]
    (a b c d : SingleObj.star (Multiplicative G) ⟶ SingleObj.star (Multiplicative G))
    (h : CommSq a d b c) : IsPullback a d b c :=
  IsPullback.of_horiz_isIso h

namespace FamSigmaCategory

/-- The `(fam, Σ)`-category structure on the single-object groupoid `SingleObj (Multiplicative R)`
of the additive group of a commutative ring `R`, with `fHom _ := R × R`,
`comp (a, b) c := (c + a, c + b)`, `∑_* (a, b) := *`, `pr₁ := a * b`, and
`Σ_{(a, b)} c := c * (1 + c + b + a)`. -/
@[expose, simps]
def commRing (R : Type u) [CommRing R] : FamSigmaCategory.{u} (SingleObj (Multiplicative R)) where
  fHom _ := R × R
  comp p c := (Multiplicative.toAdd c + p.1, Multiplicative.toAdd c + p.2)
  comp_id p := by
    change (Multiplicative.toAdd (1 : Multiplicative R) + p.1,
      Multiplicative.toAdd (1 : Multiplicative R) + p.2) = p
    simp
  comp_assoc p f g := by
    change ((f.toAdd + g.toAdd) + p.1, (f.toAdd + g.toAdd) + p.2) =
      (g.toAdd + (f.toAdd + p.1), g.toAdd + (f.toAdd + p.2))
    ext <;> ring
  sigmaObj _ _ := SingleObj.star (Multiplicative R)
  pr₁ _ p := Multiplicative.ofAdd (p.1 * p.2)
  sigmaMap p c := Multiplicative.ofAdd (Multiplicative.toAdd c * (1 + Multiplicative.toAdd c +
    p.2 + p.1))
  isPullback p c := by
    refine isPullback_of_commSq_singleObj_addGroup _ _ _ _ ⟨?_⟩
    change Multiplicative.ofAdd (p.1 * p.2 + c.toAdd * (1 + c.toAdd + p.2 + p.1)) =
      Multiplicative.ofAdd (c.toAdd + (c.toAdd + p.1) * (c.toAdd + p.2))
    congr 1
    ring
  sigmaMap_id p := by
    rw [eqToHom_refl]
    change Multiplicative.ofAdd ((0 : R) * (1 + 0 + p.2 + p.1)) = Multiplicative.ofAdd (0 : R)
    simp
  sigmaMap_comp p f g := by
    rw [eqToHom_refl, Category.id_comp]
    change Multiplicative.ofAdd ((f.toAdd + g.toAdd) * (1 + (f.toAdd + g.toAdd) + p.2 + p.1)) =
      Multiplicative.ofAdd (f.toAdd * (1 + f.toAdd + p.2 + p.1) +
        g.toAdd * (1 + g.toAdd + (f.toAdd + p.2) + (f.toAdd + p.1)))
    congr 1
    ring

end FamSigmaCategory

namespace FamSigmaFunctor

/-- A ring homomorphism `φ : R →+* S` induces a `(fam, Σ)`-functor between the single-object
`(fam, Σ)`-categories `FamSigmaCategory.commRing R` and `FamSigmaCategory.commRing S`. -/
@[expose, simps!]
def ofRingHom {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] (φ : R →+* S) :
    FamSigmaFunctor (FamSigmaCategory.commRing R) (FamSigmaCategory.commRing S) where
  toFunctor := φ.toAddMonoidHom.toMultiplicative.toFunctor
  mapFam p := (φ p.1, φ p.2)
  mapFam_comp p c := by
    dsimp [FamSigmaCategory.commRing]
    simp
  map_sigmaObj _ := rfl
  map_pr₁ p := by
    dsimp [FamSigmaCategory.commRing]
    simp
  map_sigmaMap p c := by
    dsimp [FamSigmaCategory.commRing]
    simp

/-- The `(fam, Σ)`-functor induced by the identity ring homomorphism is the identity
`(fam, Σ)`-functor on `FamSigmaCategory.commRing R`. -/
@[simp]
theorem ofRingHom_id (R : Type u) [CommRing R] :
    ofRingHom (RingHom.id R) = FamSigmaFunctor.id (FamSigmaCategory.commRing R) :=
  rfl

/-- Composition of ring homomorphisms commutes with `FamSigmaFunctor.ofRingHom`. -/
@[simp]
theorem ofRingHom_comp {R : Type u₁} {S : Type u₂} {T : Type u₃}
    [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T) :
    ofRingHom (ψ.comp φ) = (ofRingHom φ).comp (ofRingHom ψ) :=
  rfl

end FamSigmaFunctor

/-- The single-object category `SingleObj (Multiplicative M)` of any nontrivial additive monoid `M`
does not have a terminal object. -/
theorem not_hasTerminal_singleObj_multiplicative_of_nontrivial
    (M : Type u) [AddMonoid M] [Nontrivial M] :
    IsEmpty (Limits.HasTerminal (SingleObj (Multiplicative M))) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hT : Limits.IsTerminal (@Limits.terminal (SingleObj (Multiplicative M)) _ h) :=
    @Limits.terminalIsTerminal _ _ h
  let f : SingleObj.star (Multiplicative M) ⟶ @Limits.terminal (SingleObj (Multiplicative M)) _ h :=
    Multiplicative.ofAdd x
  let g : SingleObj.star (Multiplicative M) ⟶ @Limits.terminal (SingleObj (Multiplicative M)) _ h :=
    Multiplicative.ofAdd y
  have heq : f = g := hT.hom_ext f g
  exact hxy (Multiplicative.ofAdd.injective heq)

/-- Concrete witness: `SingleObj (Multiplicative ℤ)` carries `FamSigmaCategory.commRing ℤ` and
has no terminal object. -/
theorem not_hasTerminal_singleObj_multiplicative_int :
    IsEmpty (Limits.HasTerminal (SingleObj (Multiplicative ℤ))) :=
  not_hasTerminal_singleObj_multiplicative_of_nontrivial ℤ

/-- Non-degenerate witness: `SingleObj (Multiplicative ℤ)` carries a `(fam, Σ)`-category structure
and has no terminal object. -/
theorem witness_commRing_int_no_terminal :
    Nonempty (FamSigmaCategory.{0} (SingleObj (Multiplicative ℤ))) ∧
      IsEmpty (Limits.HasTerminal (SingleObj (Multiplicative ℤ))) :=
  ⟨⟨FamSigmaCategory.commRing ℤ⟩, not_hasTerminal_singleObj_multiplicative_int⟩

/-! ### 5. Transport Arrows and Isomorphisms over Terminal Objects -/

namespace FamSigmaCategory

section Transport

variable {C : Type u} [Category.{v} C] (FS : FamSigmaCategory.{w} C)

/-- Part (i) of transport over a terminal object `T`: for `i : T ⟶ a`, the morphism
`Σ_λ i : ∑_T (λ ∘ i) ⟶ ∑_a λ` is a monomorphism. -/
lemma mono_sigmaMap_of_isTerminal {T a : C} (hT : Limits.IsTerminal T)
    (l : FS.fHom a) (i : T ⟶ a) : Mono (FS.sigmaMap l i) :=
  (FS.isPullback l i).mono_fst_of_mono (hT.mono_from i)

/-- Part (i) of transport over a terminal object `T`: `pr₁^{T, λ ∘ i}` equals the unique morphism
`hT.from (∑_T (λ ∘ i))` into `T`. -/
lemma pr₁_comp_eq_terminal_from_of_isTerminal {T a : C} (hT : Limits.IsTerminal T)
    (l : FS.fHom a) (i : T ⟶ a) :
    FS.pr₁ T (FS.comp l i) = hT.from (FS.sigmaObj T (FS.comp l i)) :=
  hT.hom_ext _ _

/-- Part (ii) of transport over a terminal object `T`: given global elements `i, j : T ⟶ a` with
`h : i = j`, the transport arrow `λ_{ij} : ∑_T (λ ∘ i) ⟶ ∑_T (λ ∘ j)` induced by the pullback
square for `j`. -/
@[expose]
noncomputable def transportArrow {T a : C} (hT : Limits.IsTerminal T) (l : FS.fHom a)
    {i j : T ⟶ a} (h : i = j) :
    FS.sigmaObj T (FS.comp l i) ⟶ FS.sigmaObj T (FS.comp l j) :=
  (FS.isPullback l j).lift (FS.sigmaMap l i) (hT.from (FS.sigmaObj T (FS.comp l i)))
    (by rw [FS.sigmaMap_comp_pr₁, hT.hom_ext (FS.pr₁ T (FS.comp l i)) (hT.from _), h])

/-- Characteristic upper triangle of `transportArrow`: `λ_{ij} ≫ Σ_λ j = Σ_λ i`. -/
@[reassoc (attr := simp)]
lemma transportArrow_comp_sigmaMap {T a : C} (hT : Limits.IsTerminal T) (l : FS.fHom a)
    {i j : T ⟶ a} (h : i = j) :
    FS.transportArrow hT l h ≫ FS.sigmaMap l j = FS.sigmaMap l i :=
  (FS.isPullback l j).lift_fst _ _ _

/-- Characteristic left triangle of `transportArrow`: `λ_{ij} ≫ pr₁^{T, λ ∘ j} = !`. -/
@[reassoc (attr := simp)]
lemma transportArrow_comp_pr₁ {T a : C} (hT : Limits.IsTerminal T) (l : FS.fHom a)
    {i j : T ⟶ a} (h : i = j) :
    FS.transportArrow hT l h ≫ FS.pr₁ T (FS.comp l j) = hT.from (FS.sigmaObj T (FS.comp l i)) :=
  (FS.isPullback l j).lift_snd _ _ _

/-- Right-inverse law for transport arrows: `λ_{ij} ≫ λ_{ji} = 𝟙 (∑_T (λ ∘ i))`. -/
@[simp]
lemma transportArrow_comp_inv {T a : C} (hT : Limits.IsTerminal T) (l : FS.fHom a)
    {i j : T ⟶ a} (h : i = j) :
    FS.transportArrow hT l h ≫ FS.transportArrow hT l h.symm =
      𝟙 (FS.sigmaObj T (FS.comp l i)) := by
  have hmono : Mono (FS.sigmaMap l i) := FS.mono_sigmaMap_of_isTerminal hT l i
  rw [← cancel_mono (FS.sigmaMap l i), Category.assoc, transportArrow_comp_sigmaMap,
    transportArrow_comp_sigmaMap, Category.id_comp]

/-- Left-inverse law for transport arrows: `λ_{ji} ≫ λ_{ij} = 𝟙 (∑_T (λ ∘ j))`. -/
lemma inv_comp_transportArrow {T a : C} (hT : Limits.IsTerminal T) (l : FS.fHom a)
    {i j : T ⟶ a} (h : i = j) :
    FS.transportArrow hT l h.symm ≫ FS.transportArrow hT l h =
      𝟙 (FS.sigmaObj T (FS.comp l j)) :=
  FS.transportArrow_comp_inv hT l h.symm

/-- Every transport arrow `λ_{ij}` is an isomorphism. -/
lemma isIso_transportArrow {T a : C} (hT : Limits.IsTerminal T) (l : FS.fHom a)
    {i j : T ⟶ a} (h : i = j) : IsIso (FS.transportArrow hT l h) :=
  ⟨⟨FS.transportArrow hT l h.symm,
    FS.transportArrow_comp_inv hT l h,
    FS.inv_comp_transportArrow hT l h⟩⟩

/-- Bundled transport isomorphism `∑_T (λ ∘ i) ≅ ∑_T (λ ∘ j)` over a terminal object `T`. -/
@[expose, simps]
noncomputable def transportIso {T a : C} (hT : Limits.IsTerminal T) (l : FS.fHom a)
    {i j : T ⟶ a} (h : i = j) :
    FS.sigmaObj T (FS.comp l i) ≅ FS.sigmaObj T (FS.comp l j) where
  hom := FS.transportArrow hT l h
  inv := FS.transportArrow hT l h.symm
  hom_inv_id := FS.transportArrow_comp_inv hT l h
  inv_hom_id := FS.inv_comp_transportArrow hT l h

section HasTerminal

variable [Limits.HasTerminal C]

/-- Specialization of `mono_sigmaMap_of_isTerminal` to the chosen terminal object `⊤_ C`. -/
lemma mono_sigmaMap_terminal {a : C} (l : FS.fHom a) (i : ⊤_ C ⟶ a) :
    Mono (FS.sigmaMap l i) :=
  FS.mono_sigmaMap_of_isTerminal Limits.terminalIsTerminal l i

/-- Specialization of `pr₁_comp_eq_terminal_from_of_isTerminal` to `⊤_ C`. -/
@[simp]
lemma pr₁_comp_eq_terminal_from {a : C} (l : FS.fHom a) (i : ⊤_ C ⟶ a) :
    FS.pr₁ (⊤_ C) (FS.comp l i) =
      Limits.terminal.from (FS.sigmaObj (⊤_ C) (FS.comp l i)) :=
  Limits.terminal.hom_ext _ _

/-- Specialization of `transportArrow` to the chosen terminal object `⊤_ C`. -/
@[expose]
noncomputable def transportArrowTerminal {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    FS.sigmaObj (⊤_ C) (FS.comp l i) ⟶ FS.sigmaObj (⊤_ C) (FS.comp l j) :=
  FS.transportArrow Limits.terminalIsTerminal l h

/-- Definitional unfolding of `transportArrowTerminal`. -/
lemma transportArrowTerminal_def {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    FS.transportArrowTerminal l h = FS.transportArrow Limits.terminalIsTerminal l h := rfl

/-- Characteristic upper triangle for `transportArrowTerminal`. -/
@[reassoc (attr := simp)]
lemma transportArrowTerminal_comp_sigmaMap {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    FS.transportArrowTerminal l h ≫ FS.sigmaMap l j = FS.sigmaMap l i :=
  FS.transportArrow_comp_sigmaMap Limits.terminalIsTerminal l h

/-- Characteristic left triangle for `transportArrowTerminal`. -/
@[reassoc]
lemma transportArrowTerminal_comp_pr₁ {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    FS.transportArrowTerminal l h ≫ FS.pr₁ (⊤_ C) (FS.comp l j) =
      Limits.terminal.from (FS.sigmaObj (⊤_ C) (FS.comp l i)) :=
  FS.transportArrow_comp_pr₁ Limits.terminalIsTerminal l h

/-- Right-inverse law for `transportArrowTerminal`. -/
@[simp]
lemma transportArrowTerminal_comp_inv {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    FS.transportArrowTerminal l h ≫ FS.transportArrowTerminal l h.symm =
      𝟙 (FS.sigmaObj (⊤_ C) (FS.comp l i)) :=
  FS.transportArrow_comp_inv Limits.terminalIsTerminal l h

/-- Left-inverse law for `transportArrowTerminal`. -/
lemma inv_comp_transportArrowTerminal {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    FS.transportArrowTerminal l h.symm ≫ FS.transportArrowTerminal l h =
      𝟙 (FS.sigmaObj (⊤_ C) (FS.comp l j)) :=
  FS.inv_comp_transportArrow Limits.terminalIsTerminal l h

/-- Every `transportArrowTerminal` is an isomorphism. -/
lemma isIso_transportArrowTerminal {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    IsIso (FS.transportArrowTerminal l h) :=
  FS.isIso_transportArrow Limits.terminalIsTerminal l h

/-- Bundled transport isomorphism at `⊤_ C`. -/
@[expose, simps]
noncomputable def transportIsoTerminal {a : C} (l : FS.fHom a) {i j : ⊤_ C ⟶ a} (h : i = j) :
    FS.sigmaObj (⊤_ C) (FS.comp l i) ≅ FS.sigmaObj (⊤_ C) (FS.comp l j) where
  hom := FS.transportArrowTerminal l h
  inv := FS.transportArrowTerminal l h.symm
  hom_inv_id := FS.transportArrowTerminal_comp_inv l h
  inv_hom_id := FS.inv_comp_transportArrowTerminal l h

end HasTerminal

end Transport

end FamSigmaCategory

end Papers.arxiv_2303_14754
