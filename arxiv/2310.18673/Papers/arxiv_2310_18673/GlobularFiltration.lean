/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import Mathlib.Data.ENat.Lattice

/-!
# Vertically Trivial Double Categories, Globularly Generated Pieces, and Vertical Length

This module formalizes the foundational definitions and results on decorated horizontalizations,
globularly generated double categories, vertical filtrations, vertical length, and canonical
decompositions (`main.tex`, Sections 2–3):

1. **Vertically trivial double category $\mathbb{H} B$ (`Papers.arxiv_2310_18673.VertTrivial`)**:
   Equips any strict bicategory `B` with a discrete vertical category
   (`Hom a b := PLift (a.as = b.as)`) and a `StrictDoubleCategory.{w, 0, v}` structure whose
   squares are transported 2-cells in `B`, together with an explicit isomorphism of strict
   2-categories `VertTrivial.toHor` and `VertTrivial.ofHor` between `HorBicat (VertTrivial B)`
   and `B`.
2. **Decorated horizontalization and internalization
   (`Papers.arxiv_2310_18673.IsInternalization`)**:
   Defines when a strict double category `D` is an internalization of a decorated strict
   2-category `(V, B)` along an object equivalence `e : V ≃ B`, and verifies
   `VertTrivial.isInternalization` for `(Discrete B, B)`.
3. **Total squares, globularly generated piece $\gamma D$, vertical filtration, and length**:
   - `Papers.arxiv_2310_18673.TotalSq` bundles squares of `D` across arbitrary boundaries, with
     globular and horizontal-identity embeddings `TotalSq.ofGlobular`, `TotalSq.ofHId`,
     predicates `IsGlobular`, `IsHIdSq`, `IsZeroMarked`, composability `VComposable`,
     `HComposable`, and compositions `TotalSq.vComp`, `TotalSq.hComp`.
   - `Papers.arxiv_2310_18673.InGlobGen` and `Papers.arxiv_2310_18673.IsGlobularlyGenerated`
     define globular generation; `Papers.arxiv_2310_18673.GlobGenPiece` ($\gamma D$) constructs
     the globularly generated piece as a strict double category, proves
     `isGlobularlyGenerated_globGenPiece`, `isInternalization_globGenPiece`, and minimality
     `inGlobGen_minimal`.
   - `Papers.arxiv_2310_18673.InV` and `Papers.arxiv_2310_18673.InH` construct the vertical
     filtration $V^k_D, H^k_D$, establishing `inGlobGen_iff_exists_inV`, `inV_mono`, and
     `Papers.arxiv_2310_18673.verticalLength`.
   - `Papers.arxiv_2310_18673.HasCanonicalDecomp` formalizes canonical decompositions, proves
     closure under horizontal square composition `HasCanonicalDecomp.hComp`, proves
     `verticalLength_eq_one_of_forall_canonicalDecomp`, and deduces
     `verticalLength_vertTrivial`.

## Main declarations

- `VertTrivial`, `VertTrivial.instCategory`, `VertTrivial.instStrictDoubleCategory`,
  `VertTrivial.toHor`, `VertTrivial.ofHor`, `VertTrivial.toHor_comp_ofHor`,
  `VertTrivial.ofHor_comp_toHor`.
- `IsInternalization`, `VertTrivial.isInternalization`.
- `TotalSq`, `TotalSq.ofGlobular`, `TotalSq.ofHId`, `IsGlobular`, `IsHIdSq`, `IsZeroMarked`,
  `VComposable`, `TotalSq.vComp`, `HComposable`, `TotalSq.hComp`.
- `InGlobGen`, `IsGlobularlyGenerated`, `GlobGenPiece`, `isGlobularlyGenerated_globGenPiece`,
  `isInternalization_globGenPiece`, `inGlobGen_minimal`.
- `InV`, `InH`, `inGlobGen_iff_exists_inV`, `inV_mono`, `verticalLength`.
- `HasCanonicalDecomp`, `HasCanonicalDecomp.hComp`,
  `verticalLength_eq_one_of_forall_canonicalDecomp`, `verticalLength_vertTrivial`.

## Source correspondence

Formalizes Section 2 (`\label{s:Prel}`, Subsections `\label{ss:Doubelcats}`) and Subsection 3.2
of `arXiv:2310.18673` (`main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w w' w₁ w₂ v v₁ v₁' v₂ v₂' u u₁ u₂

section StrictPseudofunctorExt

private lemma strictPseudofunctor_ext {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {F G : StrictPseudofunctor B C}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) :
    F = G := by
  rcases F with ⟨⟨⟨⟨⟨⟨Fobj, Fmap⟩, Fmap₂⟩, _, _⟩, FmapId, FmapComp, _, _, _, _, _⟩,
    Fmap_id, FmapId_eq⟩, Fmap_comp, FmapComp_eq⟩
  rcases G with ⟨⟨⟨⟨⟨⟨Gobj, Gmap⟩, Gmap₂⟩, _, _⟩, GmapId, GmapComp, _, _, _, _, _⟩,
    Gmap_id, GmapId_eq⟩, Gmap_comp, GmapComp_eq⟩
  dsimp only at hobj
  subst hobj
  have hmap' : @Fmap = @Gmap := by
    funext a b f
    exact eq_of_heq (hmap f)
  subst hmap'
  have hmap₂' : @Fmap₂ = @Gmap₂ := by
    funext a b f g η
    exact eq_of_heq (hmap₂ η)
  subst hmap₂'
  have hmapId : FmapId = GmapId := by
    funext x
    exact (FmapId_eq x).trans (GmapId_eq x).symm
  subst hmapId
  have hmapComp : @FmapComp = @GmapComp := by
    funext a b c f g
    exact (FmapComp_eq f g).trans (GmapComp_eq f g).symm
  subst hmapComp
  rfl

private lemma strictPseudofunctor_comp_assoc
    {B : Type u} [Bicategory.{w, v₁} B]
    {C : Type u₁} [Bicategory.{w', v₂} C]
    {D : Type u₂} [Bicategory.{v₁', v₂'} D]
    {E : Type*} [Bicategory E]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D)
    (H : StrictPseudofunctor D E) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

private lemma strictPseudofunctor_id_comp
    {B : Type u} [Bicategory.{w, v₁} B] {C : Type u₁} [Bicategory.{w', v₂} C]
    (F : StrictPseudofunctor B C) :
    (StrictPseudofunctor.id B).comp F = F :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end StrictPseudofunctorExt

section VertTrivialSection

/-- Object wrapper for the vertically trivial strict double category `VertTrivial B`
($\mathbb{H} B$) associated to a strict bicategory `B`, whose vertical morphisms are lifted
equalities of objects, whose proarrows are 1-morphisms of `B`, and whose squares are transported
2-morphisms of `B`. -/
@[ext]
structure VertTrivial (B : Type u) where
  /-- Wrap an object of `B` as an object of `VertTrivial B`. -/
  mk ::
  /-- Underlying object in `B`. -/
  as : B

namespace VertTrivial

@[simp]
lemma mk_as {B : Type u} (a : VertTrivial B) : mk a.as = a := rfl

/-- Discrete vertical category structure on `VertTrivial B` with
`Hom a b := PLift (a.as = b.as)`. -/
instance instCategory (B : Type u) : Category.{0} (VertTrivial B) where
  Hom a b := PLift (a.as = b.as)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

/-- Vertical hom-types in `VertTrivial B` are subsingletons. -/
instance instSubsingletonHom {B : Type u} (a b : VertTrivial B) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Vertical morphisms in `VertTrivial B` induce equalities of wrapped objects. -/
lemma eq_of_hom {B : Type u} {a b : VertTrivial B} (u : a ⟶ b) : a = b :=
  VertTrivial.ext u.down

section DoubleCategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Strict double category structure on `VertTrivial B` ($\mathbb{H} B$), with proarrows given by
1-morphisms of `B` and squares `Sq M u v M'` given by `u.down ▸ v.down ▸ M ⟶ M'`. -/
instance instStrictDoubleCategory : StrictDoubleCategory.{w, 0, v} (VertTrivial B) where
  Pro a b := a.as ⟶ b.as
  hId a := 𝟙 a.as
  hComp M N := M ≫ N
  hId_hComp M := Strict.id_comp M
  hComp_hId M := Strict.comp_id M
  hComp_assoc M N P := Strict.assoc M N P
  Sq M u v M' := u.down ▸ v.down ▸ M ⟶ M'
  vIdSq M := 𝟙 M
  vCompSq {a b a' b' a'' b''} {M M' M''} {u v u' v'} α β := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩
    rcases a'' with ⟨a''⟩; rcases b'' with ⟨b''⟩
    rcases u with ⟨hu⟩; rcases v with ⟨hv⟩
    rcases u' with ⟨hu'⟩; rcases v' with ⟨hv'⟩
    dsimp only at hu hv hu' hv' M M' M'' α β ⊢
    subst hu hv hu' hv'
    exact α ≫ β
  vIdSq_vCompSq {a b a' b'} {M M'} {u v} α := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩
    rcases u with ⟨hu⟩; rcases v with ⟨hv⟩
    dsimp only at hu hv M M' α ⊢
    subst hu hv
    exact heq_of_eq (Category.id_comp α)
  vCompSq_vIdSq {a b a' b'} {M M'} {u v} α := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩
    rcases u with ⟨hu⟩; rcases v with ⟨hv⟩
    dsimp only at hu hv M M' α ⊢
    subst hu hv
    exact heq_of_eq (Category.comp_id α)
  vCompSq_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃} {M₀ M₁ M₂ M₃}
      {u₀ v₀ u₁ v₁ u₂ v₂} α β γ := by
    rcases a₀ with ⟨a₀⟩; rcases b₀ with ⟨b₀⟩; rcases a₁ with ⟨a₁⟩; rcases b₁ with ⟨b₁⟩
    rcases a₂ with ⟨a₂⟩; rcases b₂ with ⟨b₂⟩; rcases a₃ with ⟨a₃⟩; rcases b₃ with ⟨b₃⟩
    rcases u₀ with ⟨hu₀⟩; rcases v₀ with ⟨hv₀⟩
    rcases u₁ with ⟨hu₁⟩; rcases v₁ with ⟨hv₁⟩
    rcases u₂ with ⟨hu₂⟩; rcases v₂ with ⟨hv₂⟩
    dsimp only at hu₀ hv₀ hu₁ hv₁ hu₂ hv₂ M₀ M₁ M₂ M₃ α β γ ⊢
    subst hu₀ hv₀ hu₁ hv₁ hu₂ hv₂
    exact heq_of_eq (Category.assoc α β γ)
  hIdSq {a a'} u := by
    rcases a with ⟨a⟩; rcases a' with ⟨a'⟩
    rcases u with ⟨hu⟩
    dsimp only at hu ⊢
    subst hu
    exact 𝟙 (𝟙 a)
  hIdSq_id _ := rfl
  hIdSq_comp {a a' a''} u u' := by
    rcases a with ⟨a⟩; rcases a' with ⟨a'⟩; rcases a'' with ⟨a''⟩
    rcases u with ⟨hu⟩; rcases u' with ⟨hu'⟩
    dsimp only at hu hu' ⊢
    subst hu hu'
    exact (Category.id_comp (𝟙 (𝟙 a))).symm
  hCompSq {a b c a' b' c'} {M N M' N'} {u v w} α γ := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩; rcases c' with ⟨c'⟩
    rcases u with ⟨hu⟩; rcases v with ⟨hv⟩; rcases w with ⟨hw⟩
    dsimp only at hu hv hw M N M' N' α γ ⊢
    subst hu hv hw
    exact α ▷ N ≫ M' ◁ γ
  hIdSq_hCompSq {a b a' b'} {M M'} {u v} α := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩
    rcases u with ⟨hu⟩; rcases v with ⟨hv⟩
    dsimp only at hu hv M M' α ⊢
    subst hu hv
    change HEq ((𝟙 (𝟙 a)) ▷ M ≫ 𝟙 a ◁ α) α
    refine (conj_eqToHom_iff_heq _ _ (Strict.id_comp M) (Strict.id_comp M')).mp ?_
    have hl : 𝟙 (𝟙 a) ▷ M ≫ 𝟙 a ◁ α = 𝟙 a ◁ α := by
      simp only [id_whiskerRight, Category.id_comp]
    rw [hl]
    have hnat := leftUnitor_naturality α
    rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
    calc
      𝟙 a ◁ α = (𝟙 a ◁ α ≫ eqToHom (Strict.id_comp M')) ≫ eqToHom (Strict.id_comp M').symm := by
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = eqToHom (Strict.id_comp M) ≫ α ≫ eqToHom (Strict.id_comp M').symm := by
        rw [hnat, Category.assoc]
  hCompSq_hIdSq {a b a' b'} {M M'} {u v} α := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩
    rcases u with ⟨hu⟩; rcases v with ⟨hv⟩
    dsimp only at hu hv M M' α ⊢
    subst hu hv
    change HEq (α ▷ (𝟙 b) ≫ M' ◁ 𝟙 (𝟙 b)) α
    refine (conj_eqToHom_iff_heq _ _ (Strict.comp_id M) (Strict.comp_id M')).mp ?_
    have hr : α ▷ 𝟙 b ≫ M' ◁ 𝟙 (𝟙 b) = α ▷ 𝟙 b := by
      simp only [whiskerLeft_id, Category.comp_id]
    rw [hr]
    have hnat := rightUnitor_naturality α
    rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
    calc
      α ▷ 𝟙 b = (α ▷ 𝟙 b ≫ eqToHom (Strict.comp_id M')) ≫ eqToHom (Strict.comp_id M').symm := by
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = eqToHom (Strict.comp_id M) ≫ α ≫ eqToHom (Strict.comp_id M').symm := by
        rw [hnat, Category.assoc]
  hCompSq_assoc {a b c d a' b' c' d'} {M N P M' N' P'} {u v x y} α β γ := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; rcases d with ⟨d⟩
    rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩; rcases c' with ⟨c'⟩; rcases d' with ⟨d'⟩
    rcases u with ⟨hu⟩; rcases v with ⟨hv⟩; rcases x with ⟨hx⟩; rcases y with ⟨hy⟩
    dsimp only at hu hv hx hy M N P M' N' P' α β γ ⊢
    subst hu hv hx hy
    change HEq (((α ▷ N ≫ M' ◁ β) ▷ P ≫ (M' ≫ N') ◁ γ))
      (α ▷ (N ≫ P) ≫ M' ◁ (β ▷ P ≫ N' ◁ γ))
    have hl : (α ▷ N ≫ M' ◁ β) ▷ P ≫ (M' ≫ N') ◁ γ =
        (α ▷ N) ▷ P ≫ (M' ◁ β) ▷ P ≫ (M' ≫ N') ◁ γ := by
      simp only [comp_whiskerRight, Category.assoc]
    have hr : α ▷ (N ≫ P) ≫ M' ◁ (β ▷ P ≫ N' ◁ γ) =
        α ▷ (N ≫ P) ≫ M' ◁ (β ▷ P) ≫ M' ◁ (N' ◁ γ) := by
      simp only [whiskerLeft_comp]
    rw [hl, hr]
    refine (conj_eqToHom_iff_heq _ _ (Strict.assoc M N P) (Strict.assoc M' N' P')).mp ?_
    have hw : (α ▷ N) ▷ P ≫ eqToHom (Strict.assoc M' N P) =
        eqToHom (Strict.assoc M N P) ≫ α ▷ (N ≫ P) := by
      simpa only [Strict.associator_eqToIso, eqToIso.hom] using
        associator_naturality_left α N P
    have hm : (M' ◁ β) ▷ P ≫ eqToHom (Strict.assoc M' N' P) =
        eqToHom (Strict.assoc M' N P) ≫ M' ◁ (β ▷ P) := by
      simpa only [Strict.associator_eqToIso, eqToIso.hom] using
        associator_naturality_middle M' β P
    have hc : (M' ≫ N') ◁ γ ≫ eqToHom (Strict.assoc M' N' P') =
        eqToHom (Strict.assoc M' N' P) ≫ M' ◁ (N' ◁ γ) := by
      simpa only [Strict.associator_eqToIso, eqToIso.hom] using
        associator_naturality_right M' N' γ
    have hstep :
        ((α ▷ N) ▷ P ≫ (M' ◁ β) ▷ P ≫ (M' ≫ N') ◁ γ) ≫ eqToHom (Strict.assoc M' N' P') =
          eqToHom (Strict.assoc M N P) ≫
            (α ▷ (N ≫ P) ≫ M' ◁ (β ▷ P) ≫ M' ◁ (N' ◁ γ)) := by
      calc
        ((α ▷ N) ▷ P ≫ (M' ◁ β) ▷ P ≫ (M' ≫ N') ◁ γ) ≫ eqToHom (Strict.assoc M' N' P')
          = (α ▷ N) ▷ P ≫ (M' ◁ β) ▷ P ≫
              ((M' ≫ N') ◁ γ ≫ eqToHom (Strict.assoc M' N' P')) := by
            simp only [Category.assoc]
        _ = (α ▷ N) ▷ P ≫
              ((M' ◁ β) ▷ P ≫ eqToHom (Strict.assoc M' N' P)) ≫ M' ◁ (N' ◁ γ) := by
            rw [hc]; simp only [Category.assoc]
        _ = ((α ▷ N) ▷ P ≫ eqToHom (Strict.assoc M' N P)) ≫
              M' ◁ (β ▷ P) ≫ M' ◁ (N' ◁ γ) := by
            rw [hm]; simp only [Category.assoc]
        _ = eqToHom (Strict.assoc M N P) ≫
              (α ▷ (N ≫ P) ≫ M' ◁ (β ▷ P) ≫ M' ◁ (N' ◁ γ)) := by
            rw [hw]; simp only [Category.assoc]
    calc
      (α ▷ N) ▷ P ≫ (M' ◁ β) ▷ P ≫ (M' ≫ N') ◁ γ
        = (((α ▷ N) ▷ P ≫ (M' ◁ β) ▷ P ≫ (M' ≫ N') ◁ γ) ≫
            eqToHom (Strict.assoc M' N' P')) ≫ eqToHom (Strict.assoc M' N' P').symm := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = (eqToHom (Strict.assoc M N P) ≫
            (α ▷ (N ≫ P) ≫ M' ◁ (β ▷ P) ≫ M' ◁ (N' ◁ γ))) ≫
            eqToHom (Strict.assoc M' N' P').symm :=
          congrArg (· ≫ eqToHom (Strict.assoc M' N' P').symm) hstep
      _ = eqToHom (Strict.assoc M N P) ≫
            (α ▷ (N ≫ P) ≫ M' ◁ (β ▷ P) ≫ M' ◁ (N' ◁ γ)) ≫
            eqToHom (Strict.assoc M' N' P').symm := Category.assoc _ _ _
  hCompSq_vIdSq M N := by
    change (𝟙 M) ▷ N ≫ M ◁ (𝟙 N) = 𝟙 (M ≫ N)
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  interchange {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂} {M₀ M₁ M₂ N₀ N₁ N₂}
      {u₁ v₁ w₁ u₂ v₂ w₂} α₁ α₂ γ₁ γ₂ := by
    rcases a₀ with ⟨a₀⟩; rcases b₀ with ⟨b₀⟩; rcases c₀ with ⟨c₀⟩
    rcases a₁ with ⟨a₁⟩; rcases b₁ with ⟨b₁⟩; rcases c₁ with ⟨c₁⟩
    rcases a₂ with ⟨a₂⟩; rcases b₂ with ⟨b₂⟩; rcases c₂ with ⟨c₂⟩
    rcases u₁ with ⟨hu₁⟩; rcases v₁ with ⟨hv₁⟩; rcases w₁ with ⟨hw₁⟩
    rcases u₂ with ⟨hu₂⟩; rcases v₂ with ⟨hv₂⟩; rcases w₂ with ⟨hw₂⟩
    dsimp only at hu₁ hv₁ hw₁ hu₂ hv₂ hw₂ M₀ M₁ M₂ N₀ N₁ N₂ α₁ α₂ γ₁ γ₂ ⊢
    subst hu₁ hv₁ hw₁ hu₂ hv₂ hw₂
    change (α₁ ≫ α₂) ▷ N₀ ≫ M₂ ◁ (γ₁ ≫ γ₂) =
      (α₁ ▷ N₀ ≫ M₁ ◁ γ₁) ≫ (α₂ ▷ N₁ ≫ M₂ ◁ γ₂)
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

private lemma vCompGlobular_eq {a b : VertTrivial B} {M₁ M₂ M₃ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) :
    (vCompGlobular α β : (M₁ : a.as ⟶ b.as) ⟶ M₃) =
      (α : (M₁ : a.as ⟶ b.as) ⟶ M₂) ≫ (β : (M₂ : a.as ⟶ b.as) ⟶ M₃) :=
  eq_of_heq ((vCompGlobular_heq α β).trans HEq.rfl)

private lemma hCompSq_globular_eq {a b c : VertTrivial B}
    {M M' : Pro a b} {N N' : Pro b c}
    (α : GlobularHorSq M M') (γ : GlobularHorSq N N') :
    (hCompSq α γ : (M : a.as ⟶ b.as) ≫ N ⟶ (M' : a.as ⟶ b.as) ≫ N') =
      (α : (M : a.as ⟶ b.as) ⟶ M') ▷ (N : b.as ⟶ c.as) ≫
        (M' : a.as ⟶ b.as) ◁ (γ : (N : b.as ⟶ c.as) ⟶ N') :=
  rfl

/-- Canonical isomorphism from the horizontal strict bicategory `HorBicat (VertTrivial B)`
to `B`. -/
def toHor : StrictPseudofunctor (HorBicat (VertTrivial B)) B :=
  StrictPseudofunctor.mk''
    { obj := fun a ↦ a.as.as
      map := fun M ↦ HorBicat.toPro M
      map₂ := fun α ↦ HorBicat.toSq α
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun {_ _ _ _ _} α β ↦ by
        rw [HorBicat.toSq_comp]
        exact vCompGlobular_eq (HorBicat.toSq α) (HorBicat.toSq β)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun {_ _ _} M {_ _} η ↦ by
        rw [HorBicat.toSq_whiskerLeft]
        change hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq η) = _
        rw [hCompSq_globular_eq]
        simp only [vIdSq, id_whiskerRight, Category.id_comp, eqToHom_refl, Category.comp_id]
      map₂_whisker_right := fun {_ _ _} {_ _} η N ↦ by
        rw [HorBicat.toSq_whiskerRight]
        change hCompSq (HorBicat.toSq η) (vIdSq (HorBicat.toPro N)) = _
        rw [hCompSq_globular_eq]
        simp only [vIdSq, whiskerLeft_id, Category.comp_id, eqToHom_refl, Category.id_comp] }

/-- Canonical inverse isomorphism from `B` to `HorBicat (VertTrivial B)`. -/
def ofHor : StrictPseudofunctor B (HorBicat (VertTrivial B)) :=
  StrictPseudofunctor.mk''
    { obj := fun a ↦ HorBicat.mk (VertTrivial.mk a)
      map := fun f ↦ HorBicat.ofPro (D := VertTrivial B) (a := mk _) (b := mk _) f
      map₂ := fun η ↦ η
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun {a b f g h} η θ ↦ by
        symm
        let α : HorBicat.ofPro (D := VertTrivial B) (a := mk a) (b := mk b) f ⟶
            HorBicat.ofPro (D := VertTrivial B) (a := mk a) (b := mk b) g := η
        let β : HorBicat.ofPro (D := VertTrivial B) (a := mk a) (b := mk b) g ⟶
            HorBicat.ofPro (D := VertTrivial B) (a := mk a) (b := mk b) h := θ
        have hcomp := HorBicat.toSq_comp α β
        change HorBicat.toSq (α ≫ β) = η ≫ θ
        rw [hcomp]
        exact vCompGlobular_eq (HorBicat.toSq α) (HorBicat.toSq β)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun {a b c} f {g g'} η ↦ by
        symm
        let f' : HorBicat.mk (mk a) ⟶ HorBicat.mk (mk b) :=
          HorBicat.ofPro (D := VertTrivial B) f
        let η' : HorBicat.ofPro (D := VertTrivial B) (a := mk b) (b := mk c) g ⟶
            HorBicat.ofPro (D := VertTrivial B) (a := mk b) (b := mk c) g' := η
        have hwl := HorBicat.toSq_whiskerLeft f' η'
        change HorBicat.toSq (eqToHom rfl ≫ (f' ◁ η') ≫ eqToHom rfl) = f ◁ η
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hwl]
        change (𝟙 f) ▷ g ≫ f ◁ η = f ◁ η
        simp only [id_whiskerRight, Category.id_comp]
      map₂_whisker_right := fun {a b c} {f f'} η g ↦ by
        symm
        let g' : HorBicat.mk (mk b) ⟶ HorBicat.mk (mk c) :=
          HorBicat.ofPro (D := VertTrivial B) g
        let η' : HorBicat.ofPro (D := VertTrivial B) (a := mk a) (b := mk b) f ⟶
            HorBicat.ofPro (D := VertTrivial B) (a := mk a) (b := mk b) f' := η
        have hwr := HorBicat.toSq_whiskerRight η' g'
        change HorBicat.toSq (eqToHom rfl ≫ (η' ▷ g') ≫ eqToHom rfl) = η ▷ g
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hwr]
        change η ▷ g ≫ f' ◁ (𝟙 g) = η ▷ g
        simp only [whiskerLeft_id, Category.comp_id] }

@[simp]
lemma toHor_obj (a : HorBicat (VertTrivial B)) :
    (toHor (B := B)).obj a = a.as.as := rfl

@[simp]
lemma toHor_map {a b : HorBicat (VertTrivial B)} (M : a ⟶ b) :
    (toHor (B := B)).map M = HorBicat.toPro M := rfl

@[simp]
lemma toHor_map₂ {a b : HorBicat (VertTrivial B)} {M M' : a ⟶ b} (α : M ⟶ M') :
    (toHor (B := B)).map₂ α = HorBicat.toSq α := rfl

@[simp]
lemma ofHor_obj (a : B) :
    (ofHor (B := B)).obj a = HorBicat.mk (VertTrivial.mk a) := rfl

@[simp]
lemma ofHor_map {a b : B} (f : a ⟶ b) :
    (ofHor (B := B)).map f = HorBicat.ofPro (D := VertTrivial B) f := rfl

@[simp]
lemma ofHor_map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (ofHor (B := B)).map₂ η = η := rfl

/-- Left inverse identity `toHor.comp ofHor = StrictPseudofunctor.id _`. -/
@[simp]
theorem toHor_comp_ofHor :
    (toHor (B := B)).comp ofHor = StrictPseudofunctor.id (HorBicat (VertTrivial B)) :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Right inverse identity `ofHor.comp toHor = StrictPseudofunctor.id _`. -/
@[simp]
theorem ofHor_comp_toHor :
    (ofHor (B := B)).comp toHor = StrictPseudofunctor.id B :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end DoubleCategory

end VertTrivial

end VertTrivialSection

section InternalizationSection

/-- A strict double category `D` is an internalization of a decorated bicategory `(V, B)`
along an object equivalence `e : V ≃ B` if its vertical category is strictly isomorphic to `V`,
its horizontal strict bicategory `HorBicat D` is strictly isomorphic to `B`, and these
isomorphisms intertwine objects compatibly with `e`. -/
def IsInternalization (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D]
    (V : Type u₁) [Category.{v₁'} V]
    (B : Type u₂) [Bicategory.{w', v₂'} B]
    (e : V ≃ B) : Prop :=
  ∃ (F₀ : D ⥤ V) (G₀ : V ⥤ D)
    (F₁ : StrictPseudofunctor (HorBicat D) B)
    (G₁ : StrictPseudofunctor B (HorBicat D)),
    F₀ ⋙ G₀ = 𝟭 D ∧
    G₀ ⋙ F₀ = 𝟭 V ∧
    F₁.comp G₁ = StrictPseudofunctor.id (HorBicat D) ∧
    G₁.comp F₁ = StrictPseudofunctor.id B ∧
    ∀ a : D, F₁.obj (HorBicat.mk a) = e (F₀.obj a)

/-- Any strict double category `D` is an internalization of its own decorated horizontalization
`(D, HorBicat D)`. -/
theorem isInternalization_self (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    IsInternalization D D (HorBicat D)
      ⟨HorBicat.mk, HorBicat.as, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  ⟨𝟭 D, 𝟭 D, StrictPseudofunctor.id (HorBicat D), StrictPseudofunctor.id (HorBicat D),
    rfl, rfl, strictPseudofunctor_id_comp _, strictPseudofunctor_id_comp _, fun _ ↦ rfl⟩

/-- The vertically trivial double category `VertTrivial B` is an internalization of
`(Discrete B, B)` along `discreteEquiv`. -/
theorem VertTrivial.isInternalization {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] :
    _root_.Papers.arxiv_2310_18673.IsInternalization (VertTrivial B) (Discrete B) B
      discreteEquiv := by
  let F₀ : VertTrivial B ⥤ Discrete B :=
    { obj := fun a ↦ Discrete.mk a.as
      map := fun u ↦ Discrete.eqToHom u.down
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let G₀ : Discrete B ⥤ VertTrivial B :=
    { obj := fun x ↦ VertTrivial.mk x.as
      map := fun f ↦ ⟨f.eq⟩
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨F₀, G₀, VertTrivial.toHor, VertTrivial.ofHor, ?_, ?_,
    VertTrivial.toHor_comp_ofHor, VertTrivial.ofHor_comp_toHor, fun _ ↦ rfl⟩
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

end InternalizationSection

section TotalSqSection

/-- Bundled total square of a strict double category `D`, packing the four corner objects,
four boundary 1-cells, and the square cell itself. -/
@[ext]
structure TotalSq (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] where
  /-- Left-top corner object. -/
  {a : D}
  /-- Right-top corner object. -/
  {b : D}
  /-- Left-bottom corner object. -/
  {a' : D}
  /-- Right-bottom corner object. -/
  {b' : D}
  /-- Top horizontal proarrow. -/
  (M : Pro a b)
  /-- Left vertical morphism. -/
  (u : a ⟶ a')
  /-- Right vertical morphism. -/
  (v : b ⟶ b')
  /-- Bottom horizontal proarrow. -/
  (M' : Pro a' b')
  /-- Underlying square cell. -/
  (sq : Sq M u v M')

namespace TotalSq

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- View a globular horizontal 2-cell `α : GlobularHorSq M M'` as a `TotalSq D`. -/
def ofGlobular {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') : TotalSq D :=
  ⟨M, 𝟙 a, 𝟙 b, M', α⟩

/-- View a horizontal identity square `hIdSq u` on `u : a ⟶ a'` as a `TotalSq D`. -/
def ofHId {a a' : D} (u : a ⟶ a') : TotalSq D :=
  ⟨hId a, u, u, hId a', hIdSq u⟩

@[simp] lemma ofGlobular_a {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).a = a := rfl
@[simp] lemma ofGlobular_b {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).b = b := rfl
@[simp] lemma ofGlobular_a' {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).a' = a := rfl
@[simp] lemma ofGlobular_b' {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).b' = b := rfl
@[simp] lemma ofGlobular_M {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).M = M := rfl
@[simp] lemma ofGlobular_u {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).u = 𝟙 a := rfl
@[simp] lemma ofGlobular_v {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).v = 𝟙 b := rfl
@[simp] lemma ofGlobular_M' {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).M' = M' := rfl
@[simp] lemma ofGlobular_sq {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    (ofGlobular α).sq = α := rfl

@[simp] lemma ofHId_a {a a' : D} (u : a ⟶ a') : (ofHId u).a = a := rfl
@[simp] lemma ofHId_b {a a' : D} (u : a ⟶ a') : (ofHId u).b = a := rfl
@[simp] lemma ofHId_a' {a a' : D} (u : a ⟶ a') : (ofHId u).a' = a' := rfl
@[simp] lemma ofHId_b' {a a' : D} (u : a ⟶ a') : (ofHId u).b' = a' := rfl
@[simp] lemma ofHId_u {a a' : D} (u : a ⟶ a') : (ofHId u).u = u := rfl
@[simp] lemma ofHId_v {a a' : D} (u : a ⟶ a') : (ofHId u).v = u := rfl

end TotalSq

section SquarePredicates

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- A total square `s : TotalSq D` is globular if it arises from a globular horizontal 2-cell
`GlobularHorSq M M'`. -/
def IsGlobular (s : TotalSq D) : Prop :=
  ∃ (a b : D) (M M' : Pro a b) (α : GlobularHorSq M M'), s = TotalSq.ofGlobular α

/-- A total square `s : TotalSq D` is a horizontal identity square if it arises as `hIdSq u` for
some vertical morphism `u : a ⟶ a'`. -/
def IsHIdSq (s : TotalSq D) : Prop :=
  ∃ (a a' : D) (u : a ⟶ a'), s = TotalSq.ofHId u

/-- A total square is 0-marked if it is either globular or a horizontal identity square. -/
def IsZeroMarked (s : TotalSq D) : Prop :=
  IsGlobular s ∨ IsHIdSq s

@[simp]
lemma isGlobular_ofGlobular {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    IsGlobular (TotalSq.ofGlobular α) :=
  ⟨a, b, M, M', α, rfl⟩

@[simp]
lemma isHIdSq_ofHId {a a' : D} (u : a ⟶ a') :
    IsHIdSq (TotalSq.ofHId u) :=
  ⟨a, a', u, rfl⟩

/-- A globular square embeds as a 0-marked total square. -/
lemma isZeroMarked_ofGlobular {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    IsZeroMarked (TotalSq.ofGlobular α) :=
  Or.inl (isGlobular_ofGlobular α)

/-- A horizontal identity square embeds as a 0-marked total square. -/
lemma isZeroMarked_ofHId {a a' : D} (u : a ⟶ a') :
    IsZeroMarked (TotalSq.ofHId u) :=
  Or.inr (isHIdSq_ofHId u)

/-- Two total squares `s₁` and `s₂` are vertically composable when the bottom boundary of `s₁`
agrees with the top boundary of `s₂`. -/
def VComposable (s₁ s₂ : TotalSq D) : Prop :=
  s₁.a' = s₂.a ∧ s₁.b' = s₂.b ∧ HEq s₁.M' s₂.M

/-- Two total squares `s₁` and `s₂` are horizontally composable when the right boundary of `s₁`
agrees with the left boundary of `s₂`. -/
def HComposable (s₁ s₂ : TotalSq D) : Prop :=
  s₁.b = s₂.a ∧ s₁.b' = s₂.a' ∧ HEq s₁.v s₂.u

end SquarePredicates

namespace TotalSq

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Vertical composition of vertically composable total squares `s₁` and `s₂`. -/
def vComp {s₁ s₂ : TotalSq D} (h : VComposable s₁ s₂) : TotalSq D :=
  match s₁, s₂, h with
  | @TotalSq.mk _ _ _ _ _ _ M₁ u₁ v₁ _ sq₁,
    @TotalSq.mk _ _ _ _ _ _ _ u₂ v₂ M₂' sq₂,
    ⟨rfl, rfl, HEq.rfl⟩ =>
    ⟨M₁, u₁ ≫ u₂, v₁ ≫ v₂, M₂', vCompSq sq₁ sq₂⟩

/-- Horizontal composition of horizontally composable total squares `s₁` and `s₂`. -/
def hComp {s₁ s₂ : TotalSq D} (h : HComposable s₁ s₂) : TotalSq D :=
  match s₁, s₂, h with
  | @TotalSq.mk _ _ _ _ _ _ M u _ M' sq₁,
    @TotalSq.mk _ _ _ _ _ _ N _ w N' sq₂,
    ⟨rfl, rfl, HEq.rfl⟩ =>
    ⟨StrictDoubleCategory.hComp M N, u, w, StrictDoubleCategory.hComp M' N', hCompSq sq₁ sq₂⟩

@[simp]
lemma vComp_mk {a b a' b' a'' b'' : D}
    {M : Pro a b} {M' : Pro a' b'} {M'' : Pro a'' b''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    (sq₁ : Sq M u v M') (sq₂ : Sq M' u' v' M'')
    (h : VComposable ⟨M, u, v, M', sq₁⟩ ⟨M', u', v', M'', sq₂⟩) :
    vComp h = ⟨M, u ≫ u', v ≫ v', M'', vCompSq sq₁ sq₂⟩ := rfl

@[simp]
lemma hComp_mk {a b c a' b' c' : D}
    {M : Pro a b} {N : Pro b c} {M' : Pro a' b'} {N' : Pro b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    (sq₁ : Sq M u v M') (sq₂ : Sq N v w N')
    (h : HComposable ⟨M, u, v, M', sq₁⟩ ⟨N, v, w, N', sq₂⟩) :
    hComp h = ⟨StrictDoubleCategory.hComp M N, u, w,
      StrictDoubleCategory.hComp M' N', hCompSq sq₁ sq₂⟩ := rfl

end TotalSq

end TotalSqSection

section GlobGenSection

/-- Predicate characterizing squares in the globularly generated piece $\gamma D$ of `D`: the
inductive closure of 0-marked squares (`IsZeroMarked`) under vertical and horizontal square
composition. -/
inductive InGlobGen (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : TotalSq D → Prop where
  /-- Every 0-marked square belongs to `InGlobGen D`. -/
  | of_zeroMarked {s : TotalSq D} : IsZeroMarked s → InGlobGen D s
  /-- Vertical composition of squares in `InGlobGen D` stays in `InGlobGen D`. -/
  | vComp {s₁ s₂ : TotalSq D} (h : VComposable s₁ s₂) :
      InGlobGen D s₁ → InGlobGen D s₂ → InGlobGen D (TotalSq.vComp h)
  /-- Horizontal composition of squares in `InGlobGen D` stays in `InGlobGen D`. -/
  | hComp {s₁ s₂ : TotalSq D} (h : HComposable s₁ s₂) :
      InGlobGen D s₁ → InGlobGen D s₂ → InGlobGen D (TotalSq.hComp h)

/-- A strict double category `D` is globularly generated if every square of `D` belongs to
`InGlobGen D`. -/
def IsGlobularlyGenerated (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : Prop :=
  ∀ s : TotalSq D, InGlobGen D s

/-- A predicate `P : TotalSq D → Prop` defines a wide sub-double category of `D` when it contains
all vertical and horizontal identity squares and is closed under vertical and horizontal
composition. -/
def IsSubDoubleCategory {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (P : TotalSq D → Prop) : Prop :=
  (∀ {a b : D} (M : Pro a b), P (TotalSq.ofGlobular (vIdSq M))) ∧
  (∀ {a a' : D} (u : a ⟶ a'), P (TotalSq.ofHId u)) ∧
  (∀ {s₁ s₂ : TotalSq D} (h : VComposable s₁ s₂), P s₁ → P s₂ → P (TotalSq.vComp h)) ∧
  (∀ {s₁ s₂ : TotalSq D} (h : HComposable s₁ s₂), P s₁ → P s₂ → P (TotalSq.hComp h))

/-- `InGlobGen D` defines a wide sub-double category of `D`. -/
theorem isSubDoubleCategory_inGlobGen (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    IsSubDoubleCategory (InGlobGen D) :=
  ⟨fun M ↦ InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular (vIdSq M)),
   fun u ↦ InGlobGen.of_zeroMarked (isZeroMarked_ofHId u),
   fun h h₁ h₂ ↦ InGlobGen.vComp h h₁ h₂,
   fun h h₁ h₂ ↦ InGlobGen.hComp h h₁ h₂⟩

/-- Minimality of the globularly generated piece: every wide sub-double category predicate
`P : TotalSq D → Prop` containing all globular squares contains `InGlobGen D`. -/
theorem inGlobGen_minimal {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {P : TotalSq D → Prop} (hP : IsSubDoubleCategory P)
    (hglob : ∀ {s : TotalSq D}, IsGlobular s → P s) :
    ∀ s : TotalSq D, InGlobGen D s → P s := by
  intro s hs
  induction hs with
  | of_zeroMarked hz =>
    rcases hz with hg | hh
    · exact hglob hg
    · rcases hh with ⟨a, a', u, rfl⟩
      exact hP.2.1 u
  | vComp h _ _ ih₁ ih₂ => exact hP.2.2.1 h ih₁ ih₂
  | hComp h _ _ ih₁ ih₂ => exact hP.2.2.2 h ih₁ ih₂

/-- Object wrapper for the globularly generated piece `GlobGenPiece D` ($\gamma D$) of a strict
double category `D`, keeping the same objects, vertical morphisms, and proarrows as `D` and
restricting squares to those in `InGlobGen D`. -/
@[ext]
structure GlobGenPiece (D : Type u) where
  /-- Wrap an object of `D` as an object of `GlobGenPiece D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace GlobGenPiece

@[simp]
lemma mk_as {D : Type u} (a : GlobGenPiece D) : mk a.as = a := rfl

section DoubleCategory

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Vertical category on `GlobGenPiece D` coinciding with `D`. -/
instance instCategory : Category.{v₁} (GlobGenPiece D) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- Heterogeneous equality of squares in `GlobGenPiece D` follows from boundary equalities and
heterogeneous equality of the underlying squares in `D`. -/
lemma sq_heq {a b a' b' : GlobGenPiece D}
    {M₁ M₂ : Pro (D := D) a.as b.as} {u₁ u₂ : a.as ⟶ a'.as} {v₁ v₂ : b.as ⟶ b'.as}
    {M₁' M₂' : Pro (D := D) a'.as b'.as}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α : { s : Sq (D := D) M₁ u₁ v₁ M₁' // InGlobGen D ⟨M₁, u₁, v₁, M₁', s⟩ }}
    {β : { s : Sq (D := D) M₂ u₂ v₂ M₂' // InGlobGen D ⟨M₂, u₂, v₂, M₂', s⟩ }}
    (hval : HEq α.1 β.1) :
    HEq α β := by
  subst hM hu hv hM'
  exact heq_of_eq (Subtype.ext (eq_of_heq hval))

/-- Strict double category structure on `GlobGenPiece D` ($\gamma D$) whose squares are
`{ s : Sq M u v M' // InGlobGen D ⟨M, u, v, M', s⟩ }`. -/
instance instStrictDoubleCategory : StrictDoubleCategory.{w, v₁, v₂} (GlobGenPiece D) where
  Pro a b := Pro (D := D) a.as b.as
  hId a := hId (D := D) a.as
  hComp M N := StrictDoubleCategory.hComp (D := D) M N
  hId_hComp M := hId_hComp (D := D) M
  hComp_hId M := hComp_hId (D := D) M
  hComp_assoc M N P := hComp_assoc (D := D) M N P
  Sq M u v M' := { s : Sq (D := D) M u v M' // InGlobGen D ⟨M, u, v, M', s⟩ }
  vIdSq M := ⟨vIdSq (D := D) M, InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular (vIdSq M))⟩
  vCompSq α β :=
    ⟨vCompSq (D := D) α.1 β.1,
      InGlobGen.vComp (⟨rfl, rfl, HEq.rfl⟩ : VComposable ⟨_, _, _, _, α.1⟩ ⟨_, _, _, _, β.1⟩)
        α.2 β.2⟩
  vIdSq_vCompSq α :=
    sq_heq rfl (Category.id_comp _) (Category.id_comp _) rfl (vIdSq_vCompSq (D := D) α.1)
  vCompSq_vIdSq α :=
    sq_heq rfl (Category.comp_id _) (Category.comp_id _) rfl (vCompSq_vIdSq (D := D) α.1)
  vCompSq_assoc α β γ :=
    sq_heq rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl
      (vCompSq_assoc (D := D) α.1 β.1 γ.1)
  hIdSq u := ⟨hIdSq (D := D) u, InGlobGen.of_zeroMarked (isZeroMarked_ofHId u)⟩
  hIdSq_id a := Subtype.ext (hIdSq_id (D := D) a.as)
  hIdSq_comp u u' := Subtype.ext (hIdSq_comp (D := D) u u')
  hCompSq α γ :=
    ⟨hCompSq (D := D) α.1 γ.1,
      InGlobGen.hComp (⟨rfl, rfl, HEq.rfl⟩ : HComposable ⟨_, _, _, _, α.1⟩ ⟨_, _, _, _, γ.1⟩)
        α.2 γ.2⟩
  hIdSq_hCompSq α :=
    sq_heq (hId_hComp (D := D) _) rfl rfl (hId_hComp (D := D) _) (hIdSq_hCompSq (D := D) α.1)
  hCompSq_hIdSq α :=
    sq_heq (hComp_hId (D := D) _) rfl rfl (hComp_hId (D := D) _) (hCompSq_hIdSq (D := D) α.1)
  hCompSq_assoc α β γ :=
    sq_heq (hComp_assoc (D := D) _ _ _) rfl rfl (hComp_assoc (D := D) _ _ _)
      (hCompSq_assoc (D := D) α.1 β.1 γ.1)
  hCompSq_vIdSq M N := Subtype.ext (hCompSq_vIdSq (D := D) M N)
  interchange α₁ α₂ γ₁ γ₂ := Subtype.ext (interchange (D := D) α₁.1 α₂.1 γ₁.1 γ₂.1)

private lemma val_heq_of_sq_heq {a b a' b' : GlobGenPiece D}
    {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α : Sq M₁ u₁ v₁ M₁'} {β : Sq M₂ u₂ v₂ M₂'} (h : HEq α β) :
    HEq α.1 β.1 := by
  subst hM hu hv hM'
  cases h
  rfl

private lemma val_vCompGlobular {a b : GlobGenPiece D} {M₁ M₂ M₃ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) :
    (vCompGlobular α β).1 = vCompGlobular (D := D) α.1 β.1 := by
  refine eq_of_heq ?_
  have h0 : HEq (vCompGlobular α β) (vCompSq α β) := vCompGlobular_heq α β
  have h1 := val_heq_of_sq_heq rfl (Category.id_comp (𝟙 a)).symm
    (Category.id_comp (𝟙 b)).symm rfl h0
  have h2 := (vCompGlobular_heq (D := D) α.1 β.1).symm
  exact h1.trans h2

/-- Inclusion strict double functor `GlobGenPiece D → D`. -/
def incl (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    StrictDoubleFunctor (GlobGenPiece D) D where
  obj a := a.as
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := α.1
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- Inverse horizontal strict pseudofunctor `HorBicat D → HorBicat (GlobGenPiece D)`. -/
def ofHor (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    StrictPseudofunctor (HorBicat D) (HorBicat (GlobGenPiece D)) :=
  StrictPseudofunctor.mk''
    { obj := fun a ↦ HorBicat.mk (GlobGenPiece.mk a.as)
      map := fun M ↦ HorBicat.ofPro (D := GlobGenPiece D) (a := mk _) (b := mk _)
        (HorBicat.toPro M)
      map₂ := fun α ↦ ⟨HorBicat.toSq α,
        InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular (HorBicat.toSq α))⟩
      map₂_id := fun _ ↦ Subtype.ext rfl
      map₂_comp := fun {a b f g h} α β ↦ Subtype.ext (by
        have hL : HorBicat.toSq (α ≫ β) = vCompGlobular (HorBicat.toSq α) (HorBicat.toSq β) :=
          HorBicat.toSq_comp α β
        let α' : (HorBicat.ofPro (D := GlobGenPiece D) (a := mk a.as) (b := mk b.as)
            (HorBicat.toPro f)) ⟶
            (HorBicat.ofPro (D := GlobGenPiece D) (a := mk a.as) (b := mk b.as)
              (HorBicat.toPro g)) :=
          ⟨HorBicat.toSq α, InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular (HorBicat.toSq α))⟩
        let β' : (HorBicat.ofPro (D := GlobGenPiece D) (a := mk a.as) (b := mk b.as)
            (HorBicat.toPro g)) ⟶
            (HorBicat.ofPro (D := GlobGenPiece D) (a := mk a.as) (b := mk b.as)
              (HorBicat.toPro h)) :=
          ⟨HorBicat.toSq β, InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular (HorBicat.toSq β))⟩
        have hR : HorBicat.toSq (α' ≫ β') = vCompGlobular (HorBicat.toSq α') (HorBicat.toSq β') :=
          HorBicat.toSq_comp α' β'
        change HorBicat.toSq (α ≫ β) = (HorBicat.toSq (α' ≫ β')).1
        rw [hL, hR, val_vCompGlobular]
        rfl)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun {a b c} M {N N'} η ↦ Subtype.ext (by
        have hL : HorBicat.toSq (M ◁ η) = hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq η) :=
          HorBicat.toSq_whiskerLeft M η
        let M' : HorBicat.mk (mk a.as) ⟶ HorBicat.mk (mk b.as) :=
          HorBicat.ofPro (D := GlobGenPiece D) (HorBicat.toPro M)
        let η' : HorBicat.ofPro (D := GlobGenPiece D) (a := mk b.as) (b := mk c.as)
            (HorBicat.toPro N) ⟶
            HorBicat.ofPro (D := GlobGenPiece D) (a := mk b.as) (b := mk c.as)
              (HorBicat.toPro N') :=
          ⟨HorBicat.toSq η, InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular (HorBicat.toSq η))⟩
        have hR : HorBicat.toSq (M' ◁ η') =
            hCompSq (vIdSq (HorBicat.toPro M')) (HorBicat.toSq η') :=
          HorBicat.toSq_whiskerLeft M' η'
        change HorBicat.toSq (M ◁ η) =
          (HorBicat.toSq (eqToHom rfl ≫ (M' ◁ η') ≫ eqToHom rfl)).1
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hL, hR]
        rfl)
      map₂_whisker_right := fun {a b c} {M M'} η N ↦ Subtype.ext (by
        have hL : HorBicat.toSq (η ▷ N) = hCompSq (HorBicat.toSq η) (vIdSq (HorBicat.toPro N)) :=
          HorBicat.toSq_whiskerRight η N
        let N' : HorBicat.mk (mk b.as) ⟶ HorBicat.mk (mk c.as) :=
          HorBicat.ofPro (D := GlobGenPiece D) (HorBicat.toPro N)
        let η' : HorBicat.ofPro (D := GlobGenPiece D) (a := mk a.as) (b := mk b.as)
            (HorBicat.toPro M) ⟶
            HorBicat.ofPro (D := GlobGenPiece D) (a := mk a.as) (b := mk b.as)
              (HorBicat.toPro M') :=
          ⟨HorBicat.toSq η, InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular (HorBicat.toSq η))⟩
        have hR : HorBicat.toSq (η' ▷ N') =
            hCompSq (HorBicat.toSq η') (vIdSq (HorBicat.toPro N')) :=
          HorBicat.toSq_whiskerRight η' N'
        change HorBicat.toSq (η ▷ N) =
          (HorBicat.toSq (eqToHom rfl ≫ (η' ▷ N') ≫ eqToHom rfl)).1
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hL, hR]
        rfl) }

/-- Left inverse identity showing `(incl D).toHorStrictPseudofunctor` and `ofHor D` compose to
the identity strict pseudofunctor on `HorBicat (GlobGenPiece D)`. -/
lemma incl_toHor_comp_ofHor :
    (incl D).toHorStrictPseudofunctor.comp (ofHor D) =
      StrictPseudofunctor.id (HorBicat (GlobGenPiece D)) :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ heq_of_eq (Subtype.ext rfl))

/-- Right inverse identity showing `ofHor D` and `(incl D).toHorStrictPseudofunctor` compose to
the identity strict pseudofunctor on `HorBicat D`. -/
lemma ofHor_comp_incl_toHor :
    (ofHor D).comp (incl D).toHorStrictPseudofunctor =
      StrictPseudofunctor.id (HorBicat D) :=
  strictPseudofunctor_ext rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end DoubleCategory

end GlobGenPiece

section GlobGenTheorems

private lemma inGlobGen_liftAux {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {s : TotalSq D} (hs : InGlobGen D s) :
    ∀ {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
      (sq : Sq M u v M') (hseq : s = ⟨M, u, v, M', sq⟩),
      InGlobGen (GlobGenPiece D)
        (@TotalSq.mk (GlobGenPiece D) _
          (GlobGenPiece.mk a) (GlobGenPiece.mk b) (GlobGenPiece.mk a') (GlobGenPiece.mk b')
          M u v M' ⟨sq, hseq ▸ hs⟩) := by
  induction hs with
  | of_zeroMarked hz =>
    intro a b a' b' M u v M' sq hseq
    rcases hz with ⟨a₀, b₀, M₀, M₀', α, rfl⟩ | ⟨a₀, a₀', u₀, rfl⟩
    · let α' : GlobularHorSq (D := GlobGenPiece D)
          (a := GlobGenPiece.mk a₀) (b := GlobGenPiece.mk b₀) M₀ M₀' :=
        ⟨α, InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular α)⟩
      have hres := InGlobGen.of_zeroMarked (isZeroMarked_ofGlobular α')
      simp only [TotalSq.ofGlobular] at hseq
      cases hseq
      exact hres
    · have hres := InGlobGen.of_zeroMarked (isZeroMarked_ofHId
        (D := GlobGenPiece D) (a := GlobGenPiece.mk a₀) (a' := GlobGenPiece.mk a₀') u₀)
      simp only [TotalSq.ofHId] at hseq
      cases hseq
      exact hres
  | @vComp s₁ s₂ h h₁ h₂ ih₁ ih₂ =>
    intro a b a' b' M u v M' sq hseq
    rcases s₁ with ⟨M₁, u₁, v₁, M₁', sq₁⟩
    rcases s₂ with ⟨M₂, u₂, v₂, M₂', sq₂⟩
    have ha : _ = _ := h.1
    have hb : _ = _ := h.2.1
    have hM : HEq _ _ := h.2.2
    dsimp only at ha hb hM
    subst ha hb
    have hMeq : M₁' = M₂ := eq_of_heq hM
    subst hMeq
    have ih₁' := ih₁ sq₁ rfl
    have ih₂' := ih₂ sq₂ rfl
    have hv : VComposable
        (@TotalSq.mk (GlobGenPiece D) _
          (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _)
          M₁ u₁ v₁ M₁' ⟨sq₁, h₁⟩)
        (@TotalSq.mk (GlobGenPiece D) _
          (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _)
          M₁' u₂ v₂ M₂' ⟨sq₂, h₂⟩) := ⟨rfl, rfl, HEq.rfl⟩
    have hres := InGlobGen.vComp hv ih₁' ih₂'
    rw [TotalSq.vComp_mk] at hres
    have hvcomp : TotalSq.vComp h = ⟨M₁, u₁ ≫ u₂, v₁ ≫ v₂, M₂', vCompSq sq₁ sq₂⟩ :=
      TotalSq.vComp_mk sq₁ sq₂ h
    rw [hvcomp] at hseq
    cases hseq
    exact hres
  | @hComp s₁ s₂ h h₁ h₂ ih₁ ih₂ =>
    intro a b a' b' M u v M' sq hseq
    rcases s₁ with ⟨M₁, u₁, v₁, M₁', sq₁⟩
    rcases s₂ with ⟨M₂, u₂, v₂, M₂', sq₂⟩
    have ha : _ = _ := h.1
    have ha' : _ = _ := h.2.1
    have hvu : HEq _ _ := h.2.2
    dsimp only at ha ha' hvu
    subst ha ha'
    have hveq : v₁ = u₂ := eq_of_heq hvu
    subst hveq
    have ih₁' := ih₁ sq₁ rfl
    have ih₂' := ih₂ sq₂ rfl
    have hh : HComposable
        (@TotalSq.mk (GlobGenPiece D) _
          (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _)
          M₁ u₁ v₁ M₁' ⟨sq₁, h₁⟩)
        (@TotalSq.mk (GlobGenPiece D) _
          (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _) (GlobGenPiece.mk _)
          M₂ v₁ v₂ M₂' ⟨sq₂, h₂⟩) := ⟨rfl, rfl, HEq.rfl⟩
    have hres := InGlobGen.hComp hh ih₁' ih₂'
    rw [TotalSq.hComp_mk] at hres
    have hhcomp : TotalSq.hComp h = ⟨StrictDoubleCategory.hComp M₁ M₂, u₁, v₂,
        StrictDoubleCategory.hComp M₁' M₂', hCompSq sq₁ sq₂⟩ :=
      TotalSq.hComp_mk sq₁ sq₂ h
    rw [hhcomp] at hseq
    cases hseq
    exact hres

/-- The globularly generated piece `GlobGenPiece D` ($\gamma D$) is globularly generated. -/
theorem isGlobularlyGenerated_globGenPiece {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] :
    IsGlobularlyGenerated (GlobGenPiece D) := by
  rintro ⟨M, u, v, M', ⟨sq, hsq⟩⟩
  exact inGlobGen_liftAux hsq sq rfl

/-- If `D` is an internalization of `(V, B)` along `e`, then `GlobGenPiece D` ($\gamma D$) is
also an internalization of `(V, B)` along `e` (so $H^*(\gamma D) = H^*(D)$). -/
theorem isInternalization_globGenPiece {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {V : Type u₁} [Category.{v₁'} V]
    {B : Type u₂} [Bicategory.{w', v₂'} B]
    {e : V ≃ B} (h : IsInternalization D V B e) :
    IsInternalization (GlobGenPiece D) V B e := by
  rcases h with ⟨F₀, G₀, F₁, G₁, hFG₀, hGF₀, hFG₁, hGF₁, hobj⟩
  let toVer : GlobGenPiece D ⥤ D :=
    { obj := fun a ↦ a.as
      map := fun u ↦ u }
  let ofVer : D ⥤ GlobGenPiece D :=
    { obj := fun a ↦ GlobGenPiece.mk a
      map := fun u ↦ u }
  let F₀' : GlobGenPiece D ⥤ V := toVer ⋙ F₀
  let G₀' : V ⥤ GlobGenPiece D := G₀ ⋙ ofVer
  let F₁' : StrictPseudofunctor (HorBicat (GlobGenPiece D)) B :=
    (GlobGenPiece.incl D).toHorStrictPseudofunctor.comp F₁
  let G₁' : StrictPseudofunctor B (HorBicat (GlobGenPiece D)) :=
    G₁.comp (GlobGenPiece.ofHor D)
  refine ⟨F₀', G₀', F₁', G₁', ?_, ?_, ?_, ?_, fun a ↦ hobj a.as⟩
  · have hFG' : F₀ ⋙ G₀ ⋙ ofVer = 𝟭 D ⋙ ofVer := congrArg (· ⋙ ofVer) hFG₀
    calc
      (toVer ⋙ F₀) ⋙ (G₀ ⋙ ofVer) = toVer ⋙ (F₀ ⋙ G₀ ⋙ ofVer) := rfl
      _ = toVer ⋙ (𝟭 D ⋙ ofVer) := by rw [hFG']
      _ = 𝟭 (GlobGenPiece D) := rfl
  · have hGF' : (G₀ ⋙ ofVer) ⋙ (toVer ⋙ F₀) = G₀ ⋙ F₀ := rfl
    rw [hGF', hGF₀]
  · calc
      F₁'.comp G₁' =
          (GlobGenPiece.incl D).toHorStrictPseudofunctor.comp
            (F₁.comp (G₁.comp (GlobGenPiece.ofHor D))) :=
        strictPseudofunctor_comp_assoc _ _ _
      _ = (GlobGenPiece.incl D).toHorStrictPseudofunctor.comp
            ((F₁.comp G₁).comp (GlobGenPiece.ofHor D)) := by
        rw [strictPseudofunctor_comp_assoc F₁ G₁ (GlobGenPiece.ofHor D)]
      _ = (GlobGenPiece.incl D).toHorStrictPseudofunctor.comp
            ((StrictPseudofunctor.id (HorBicat D)).comp (GlobGenPiece.ofHor D)) := by
        rw [hFG₁]
      _ = (GlobGenPiece.incl D).toHorStrictPseudofunctor.comp (GlobGenPiece.ofHor D) := by
        rw [strictPseudofunctor_id_comp]
      _ = StrictPseudofunctor.id (HorBicat (GlobGenPiece D)) :=
        GlobGenPiece.incl_toHor_comp_ofHor
  · calc
      G₁'.comp F₁' =
          G₁.comp ((GlobGenPiece.ofHor D).comp
            ((GlobGenPiece.incl D).toHorStrictPseudofunctor.comp F₁)) :=
        strictPseudofunctor_comp_assoc _ _ _
      _ = G₁.comp (((GlobGenPiece.ofHor D).comp
            (GlobGenPiece.incl D).toHorStrictPseudofunctor).comp F₁) := by
        rw [strictPseudofunctor_comp_assoc (GlobGenPiece.ofHor D)
          (GlobGenPiece.incl D).toHorStrictPseudofunctor F₁]
      _ = G₁.comp ((StrictPseudofunctor.id (HorBicat D)).comp F₁) := by
        rw [GlobGenPiece.ofHor_comp_incl_toHor]
      _ = G₁.comp F₁ := by rw [strictPseudofunctor_id_comp]
      _ = StrictPseudofunctor.id B := hGF₁

end GlobGenTheorems

end GlobGenSection

section FiltrationSection

/-- Closure of a predicate `P : TotalSq D → Prop` under vertical square composition
`TotalSq.vComp`. -/
inductive VClosure {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (P : TotalSq D → Prop) : TotalSq D → Prop where
  /-- Inclusion of generators from `P` into `VClosure P`. -/
  | of {s : TotalSq D} : P s → VClosure P s
  /-- Closure under vertical square composition `TotalSq.vComp`. -/
  | vComp {s₁ s₂ : TotalSq D} (h : VComposable s₁ s₂) :
      VClosure P s₁ → VClosure P s₂ → VClosure P (TotalSq.vComp h)

/-- Closure of a predicate `P : TotalSq D → Prop` under horizontal square composition
`TotalSq.hComp`. -/
inductive HClosure {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (P : TotalSq D → Prop) : TotalSq D → Prop where
  /-- Inclusion of generators from `P` into `HClosure P`. -/
  | of {s : TotalSq D} : P s → HClosure P s
  /-- Closure under horizontal square composition `TotalSq.hComp`. -/
  | hComp {s₁ s₂ : TotalSq D} (h : HComposable s₁ s₂) :
      HClosure P s₁ → HClosure P s₂ → HClosure P (TotalSq.hComp h)

/-- Pair `(V^k_D, H^k_D)` of the vertical filtration on `TotalSq D`. -/
def filtrationStage (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    ℕ → (TotalSq D → Prop) × (TotalSq D → Prop)
  | 0 => (IsZeroMarked, IsZeroMarked)
  | k + 1 =>
    let Vnext := VClosure (filtrationStage D k).2
    (Vnext, HClosure Vnext)

/-- The `k`-th vertical stage `V^k_D` of the vertical filtration on `TotalSq D`: `InV D 0` is
`IsZeroMarked`, and `InV D (k + 1)` is the closure of `InH D k` under vertical composition. -/
def InV (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] (k : ℕ) : TotalSq D → Prop :=
  (filtrationStage D k).1

/-- The `k`-th horizontal stage `H^k_D` of the vertical filtration on `TotalSq D`: `InH D 0` is
`IsZeroMarked`, and `InH D (k + 1)` is the closure of `InV D (k + 1)` under horizontal
composition. -/
def InH (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] (k : ℕ) : TotalSq D → Prop :=
  (filtrationStage D k).2

@[simp]
lemma inV_zero (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    InV D 0 = IsZeroMarked := rfl

@[simp]
lemma inH_zero (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    InH D 0 = IsZeroMarked := rfl

@[simp]
lemma inV_succ (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] (k : ℕ) :
    InV D (k + 1) = VClosure (InH D k) := rfl

@[simp]
lemma inH_succ (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] (k : ℕ) :
    InH D (k + 1) = HClosure (InV D (k + 1)) := rfl

/-- Every square in `InV D k` lies in `InH D k`. -/
lemma inV_le_inH {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] :
    ∀ (k : ℕ) {s : TotalSq D}, InV D k s → InH D k s
  | 0, _, hs => hs
  | _ + 1, _, hs => HClosure.of hs

/-- Every square in `InH D k` lies in `InV D (k + 1)`. -/
lemma inH_le_inV_succ {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] (k : ℕ) {s : TotalSq D}
    (hs : InH D k s) : InV D (k + 1) s :=
  VClosure.of hs

/-- Monotonicity of the vertical filtration `InV D`: if `m ≤ n`, then `InV D m s → InV D n s`. -/
theorem inV_mono {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {m n : ℕ} (hmn : m ≤ n) {s : TotalSq D} (hs : InV D m s) : InV D n s := by
  induction hmn with
  | refl => exact hs
  | step _ ih => exact inH_le_inV_succ _ (inV_le_inH _ ih)

/-- Monotonicity of the horizontal filtration `InH D`: if `m ≤ n`, then `InH D m s → InH D n s`. -/
theorem inH_mono {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {m n : ℕ} (hmn : m ≤ n) {s : TotalSq D} (hs : InH D m s) : InH D n s := by
  induction hmn with
  | refl => exact hs
  | step _ ih => exact inV_le_inH _ (inH_le_inV_succ _ ih)

private lemma inV_le_inGlobGen_aux {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] :
    ∀ (k : ℕ), (∀ s, InV D k s → InGlobGen D s) ∧ (∀ s, InH D k s → InGlobGen D s)
  | 0 => ⟨fun _ hs ↦ InGlobGen.of_zeroMarked hs, fun _ hs ↦ InGlobGen.of_zeroMarked hs⟩
  | k + 1 => by
    have ih := (inV_le_inGlobGen_aux (D := D) k).2
    have hV : ∀ s, InV D (k + 1) s → InGlobGen D s := by
      intro s hs
      change VClosure (InH D k) s at hs
      induction hs with
      | of hh => exact ih _ hh
      | vComp h _ _ ih₁ ih₂ => exact InGlobGen.vComp h ih₁ ih₂
    have hH : ∀ s, InH D (k + 1) s → InGlobGen D s := by
      intro s hs
      change HClosure (InV D (k + 1)) s at hs
      induction hs with
      | of hv => exact hV _ hv
      | hComp h _ _ ih₁ ih₂ => exact InGlobGen.hComp h ih₁ ih₂
    exact ⟨hV, hH⟩

/-- Characterization of globular generation by the vertical filtration: a square `s : TotalSq D`
is in `InGlobGen D` if and only if it lies in `InV D (n + 1)` for some `n : ℕ`. -/
theorem inGlobGen_iff_exists_inV {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {s : TotalSq D} : InGlobGen D s ↔ ∃ n : ℕ, InV D (n + 1) s := by
  constructor
  · intro hs
    induction hs with
    | of_zeroMarked hz => exact ⟨0, VClosure.of hz⟩
    | vComp h _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, hn₁⟩
      rcases ih₂ with ⟨n₂, hn₂⟩
      refine ⟨max n₁ n₂, ?_⟩
      change VClosure (InH D (max n₁ n₂)) (TotalSq.vComp h)
      exact VClosure.vComp h
        (inV_mono (Nat.add_le_add_right (le_max_left n₁ n₂) 1) hn₁)
        (inV_mono (Nat.add_le_add_right (le_max_right n₁ n₂) 1) hn₂)
    | @hComp s₁ s₂ h _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, hn₁⟩
      rcases ih₂ with ⟨n₂, hn₂⟩
      let n := max n₁ n₂
      have hn₁' : InV D (n + 1) s₁ :=
        inV_mono (Nat.add_le_add_right (le_max_left n₁ n₂) 1) hn₁
      have hn₂' : InV D (n + 1) s₂ :=
        inV_mono (Nat.add_le_add_right (le_max_right n₁ n₂) 1) hn₂
      exact ⟨n + 1, VClosure.of (HClosure.hComp h (HClosure.of hn₁') (HClosure.of hn₂'))⟩
  · rintro ⟨n, hn⟩
    exact (inV_le_inGlobGen_aux (n + 1)).1 s hn

/-- Vertical length $\ell D \in \mathbb{N} \cup \{\infty\}$ of a strict double category `D`,
defined as the least `n + 1` such that every globularly generated square of `D` belongs to
`InV D (n + 1)` (and `⊤` when no such finite `n` exists). -/
noncomputable def verticalLength (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n + 1 : ℕ) ∧ ∀ s, InGlobGen D s → InV D (n + 1) s}

/-- Every strict double category has vertical length at least `1`. -/
lemma one_le_verticalLength (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    1 ≤ verticalLength D := by
  refine le_sInf ?_
  rintro k ⟨n, rfl, _⟩
  exact_mod_cast Nat.succ_pos n

/-- If every globularly generated square lies in `InV D 1`, then `verticalLength D = 1`. -/
lemma verticalLength_eq_one_of_forall_inV_one {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (h : ∀ s : TotalSq D, InGlobGen D s → InV D 1 s) :
    verticalLength D = 1 := by
  refine le_antisymm ?_ (one_le_verticalLength D)
  exact sInf_le ⟨0, rfl, h⟩

end FiltrationSection

section CanonicalDecompSection

/-- A square `s : TotalSq D` admits a canonical decomposition if it factors vertically as a top
globular square `φ₁ : GlobularHorSq M (hId a)`, a horizontal identity square `ofHId f` on
`f : a ⟶ a'`, and a bottom globular square `φ₂ : GlobularHorSq (hId a') M'`. -/
def HasCanonicalDecomp {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (s : TotalSq D) : Prop :=
  ∃ (a a' : D) (f : a ⟶ a') (M : Pro a a) (M' : Pro a' a')
    (φ₁ : GlobularHorSq M (hId a)) (φ₂ : GlobularHorSq (hId a') M'),
    s = TotalSq.vComp
      (s₁ := TotalSq.vComp (s₁ := TotalSq.ofGlobular φ₁) (s₂ := TotalSq.ofHId f)
        ⟨rfl, rfl, HEq.rfl⟩)
      (s₂ := TotalSq.ofGlobular φ₂) ⟨rfl, rfl, HEq.rfl⟩

private lemma hasCanonicalDecomp_iff {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {s : TotalSq D} :
    HasCanonicalDecomp s ↔
      ∃ (a a' : D) (f : a ⟶ a') (M : Pro a a) (M' : Pro a' a')
        (φ₁ : GlobularHorSq M (hId a)) (φ₂ : GlobularHorSq (hId a') M'),
        s = ⟨M, (𝟙 a ≫ f) ≫ 𝟙 a', (𝟙 a ≫ f) ≫ 𝟙 a', M',
          vCompSq (vCompSq φ₁ (hIdSq f)) φ₂⟩ := by
  constructor
  · rintro ⟨a, a', f, M, M', φ₁, φ₂, rfl⟩
    refine ⟨a, a', f, M, M', φ₁, φ₂, ?_⟩
    simp only [TotalSq.ofGlobular, TotalSq.ofHId, TotalSq.vComp_mk]
  · rintro ⟨a, a', f, M, M', φ₁, φ₂, rfl⟩
    refine ⟨a, a', f, M, M', φ₁, φ₂, ?_⟩
    simp only [TotalSq.ofGlobular, TotalSq.ofHId, TotalSq.vComp_mk]

/-- Every square admitting a canonical decomposition lies in `InV D 1`. -/
lemma hasCanonicalDecomp_inV_one {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {s : TotalSq D} (hs : HasCanonicalDecomp s) : InV D 1 s := by
  rcases hs with ⟨a, a', f, M, M', φ₁, φ₂, rfl⟩
  change VClosure IsZeroMarked (TotalSq.vComp _)
  refine VClosure.vComp _ ?_ (VClosure.of (isZeroMarked_ofGlobular φ₂))
  exact VClosure.vComp _ (VClosure.of (isZeroMarked_ofGlobular φ₁))
    (VClosure.of (isZeroMarked_ofHId f))

/-- Horizontal composition of two squares admitting canonical decompositions admits a canonical
decomposition. -/
theorem HasCanonicalDecomp.hComp {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {s₁ s₂ : TotalSq D} (hc : HComposable s₁ s₂)
    (h₁ : HasCanonicalDecomp s₁) (h₂ : HasCanonicalDecomp s₂) :
    HasCanonicalDecomp (TotalSq.hComp hc) := by
  rw [hasCanonicalDecomp_iff] at h₁ h₂
  rcases h₁ with ⟨a, a', f, M₁, M₁', φ₁, φ₁', rfl⟩
  rcases h₂ with ⟨b, b', g, M₂, M₂', φ₂, φ₂', rfl⟩
  rcases hc with ⟨hab, ha'b', hfg⟩
  dsimp only at hab ha'b' hfg
  subst hab ha'b'
  have hf : f = g := by
    have hfg' := eq_of_heq hfg
    simpa only [Category.id_comp, Category.comp_id] using hfg'
  subst hf
  let ψ₁ : GlobularHorSq (StrictDoubleCategory.hComp M₁ M₂) (hId a) :=
    castSq rfl rfl rfl (hId_hComp (hId a)) (hCompSq φ₁ φ₂)
  let ψ₂ : GlobularHorSq (hId a') (StrictDoubleCategory.hComp M₁' M₂') :=
    castSq (hId_hComp (hId a')) rfl rfl rfl (hCompSq φ₁' φ₂')
  rw [hasCanonicalDecomp_iff]
  refine ⟨a, a', f, StrictDoubleCategory.hComp M₁ M₂, StrictDoubleCategory.hComp M₁' M₂',
    ψ₁, ψ₂, ?_⟩
  let sL : TotalSq D := ⟨M₁, (𝟙 a ≫ f) ≫ 𝟙 a', (𝟙 a ≫ f) ≫ 𝟙 a', M₁',
    vCompSq (vCompSq φ₁ (hIdSq f)) φ₁'⟩
  let sR : TotalSq D := ⟨M₂, (𝟙 a ≫ f) ≫ 𝟙 a', (𝟙 a ≫ f) ≫ 𝟙 a', M₂',
    vCompSq (vCompSq φ₂ (hIdSq f)) φ₂'⟩
  have hc' : HComposable sL sR := ⟨rfl, rfl, hfg⟩
  change TotalSq.hComp hc' = _
  rw [TotalSq.hComp_mk]
  refine TotalSq.ext rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
  refine heq_of_eq (eq_of_heq ?_)
  have hI :
      hCompSq (vCompSq (vCompSq φ₁ (hIdSq f)) φ₁')
        (vCompSq (vCompSq φ₂ (hIdSq f)) φ₂') =
      vCompSq (vCompSq (hCompSq φ₁ φ₂) (hCompSq (hIdSq f) (hIdSq f)))
        (hCompSq φ₁' φ₂') := by
    rw [interchange, interchange]
  have hψ₁ : HEq ψ₁ (hCompSq φ₁ φ₂) := castSq_heq _ _ _ _ _
  have hψ₂ : HEq ψ₂ (hCompSq φ₁' φ₂') := castSq_heq _ _ _ _ _
  have hU : HEq (hIdSq f) (hCompSq (hIdSq f) (hIdSq f)) := (hIdSq_hCompSq (hIdSq f)).symm
  have hV₁ := vCompSq_heq rfl (hId_hComp (hId a)).symm (hId_hComp (hId a')).symm
    rfl rfl rfl rfl hψ₁ hU
  have hV₂ := vCompSq_heq rfl (hId_hComp (hId a')).symm rfl rfl rfl rfl rfl hV₁ hψ₂
  exact (heq_of_eq hI).trans hV₂.symm

private lemma isGlobular_of_canonical_left_id {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {M₀ M₀' : Pro a b} (α₀ : GlobularHorSq M₀ M₀')
    {s : TotalSq D} (hs : HasCanonicalDecomp s) (hc : HComposable (TotalSq.ofGlobular α₀) s) :
    IsGlobular s := by
  rw [hasCanonicalDecomp_iff] at hs
  rcases hs with ⟨c, c', f, M, M', φ₁, φ₂, rfl⟩
  rcases hc with ⟨hbc, hbc', hvu⟩
  simp only [TotalSq.ofGlobular_b, TotalSq.ofGlobular_b', TotalSq.ofGlobular_v] at hbc hbc' hvu
  subst c c'
  have hf : f = 𝟙 b := by
    have h := (eq_of_heq hvu).symm
    simpa only [Category.id_comp, Category.comp_id] using h
  subst hf
  let α : GlobularHorSq M M' :=
    castSq rfl (by simp only [Category.id_comp])
      (by simp only [Category.id_comp]) rfl
      (vCompSq (vCompSq φ₁ (hIdSq (𝟙 b))) φ₂)
  refine ⟨b, b, M, M', α, TotalSq.ext rfl rfl rfl rfl HEq.rfl ?_ ?_ HEq.rfl ?_⟩
  · exact heq_of_eq (by simp only [Category.id_comp, TotalSq.ofGlobular_u])
  · exact heq_of_eq (by simp only [Category.id_comp, TotalSq.ofGlobular_v])
  · dsimp only [TotalSq.ofGlobular]
    exact (castSq_heq rfl (by simp only [Category.id_comp])
      (by simp only [Category.id_comp]) rfl (vCompSq (vCompSq φ₁ (hIdSq (𝟙 b))) φ₂)).symm

private lemma isGlobular_of_canonical_right_id {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b : D} {M₀ M₀' : Pro a b} (α₀ : GlobularHorSq M₀ M₀')
    {s : TotalSq D} (hs : HasCanonicalDecomp s) (hc : HComposable s (TotalSq.ofGlobular α₀)) :
    IsGlobular s := by
  rw [hasCanonicalDecomp_iff] at hs
  rcases hs with ⟨c, c', f, M, M', φ₁, φ₂, rfl⟩
  rcases hc with ⟨hca, hca', hvu⟩
  simp only [TotalSq.ofGlobular_a, TotalSq.ofGlobular_a', TotalSq.ofGlobular_u] at hca hca' hvu
  subst c c'
  have hf : f = 𝟙 a := by
    have h := eq_of_heq hvu
    simpa only [Category.id_comp, Category.comp_id] using h
  subst hf
  let α : GlobularHorSq M M' :=
    castSq rfl (by simp only [Category.id_comp])
      (by simp only [Category.id_comp]) rfl
      (vCompSq (vCompSq φ₁ (hIdSq (𝟙 a))) φ₂)
  refine ⟨a, a, M, M', α, TotalSq.ext rfl rfl rfl rfl HEq.rfl ?_ ?_ HEq.rfl ?_⟩
  · exact heq_of_eq (by simp only [Category.id_comp, TotalSq.ofGlobular_u])
  · exact heq_of_eq (by simp only [Category.id_comp, TotalSq.ofGlobular_v])
  · dsimp only [TotalSq.ofGlobular]
    exact (castSq_heq rfl (by simp only [Category.id_comp])
      (by simp only [Category.id_comp]) rfl (vCompSq (vCompSq φ₁ (hIdSq (𝟙 a))) φ₂)).symm

/-- If every non-globular square in `V^1_D` admits a canonical decomposition, then the vertical
length of `D` equals `1`. -/
theorem verticalLength_eq_one_of_forall_canonicalDecomp
    {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (hcanon : ∀ s : TotalSq D, InV D 1 s → ¬ IsGlobular s → HasCanonicalDecomp s) :
    verticalLength D = 1 := by
  classical
  refine verticalLength_eq_one_of_forall_inV_one fun s hs ↦ ?_
  induction hs with
  | of_zeroMarked hz => exact VClosure.of hz
  | vComp h _ _ ih₁ ih₂ => exact VClosure.vComp h ih₁ ih₂
  | @hComp s₁ s₂ hc _ _ ih₁ ih₂ =>
    by_cases hg₁ : IsGlobular s₁
    · by_cases hg₂ : IsGlobular s₂
      · rcases hg₁ with ⟨a, b, M₁, M₁', α₁, rfl⟩
        rcases hg₂ with ⟨b', c, M₂, M₂', α₂, rfl⟩
        rcases hc with ⟨hbb', hbb'', hvu⟩
        simp only [TotalSq.ofGlobular_b, TotalSq.ofGlobular_b', TotalSq.ofGlobular_a,
          TotalSq.ofGlobular_a', TotalSq.ofGlobular_v, TotalSq.ofGlobular_u] at hbb' hbb'' hvu
        subst hbb'
        have hc' : HComposable (TotalSq.ofGlobular α₁) (TotalSq.ofGlobular α₂) :=
          ⟨rfl, rfl, hvu⟩
        change InV D 1 (TotalSq.hComp hc')
        simp only [TotalSq.ofGlobular]
        rw [TotalSq.hComp_mk]
        exact VClosure.of (isZeroMarked_ofGlobular (hCompSq α₁ α₂))
      · rcases hg₁ with ⟨a, b, M₁, M₁', α₁, rfl⟩
        exact absurd (isGlobular_of_canonical_left_id α₁ (hcanon s₂ ih₂ hg₂) hc) hg₂
    · by_cases hg₂ : IsGlobular s₂
      · rcases hg₂ with ⟨a, b, M₂, M₂', α₂, rfl⟩
        exact absurd (isGlobular_of_canonical_right_id α₂ (hcanon s₁ ih₁ hg₁) hc) hg₁
      · exact hasCanonicalDecomp_inV_one
          (HasCanonicalDecomp.hComp hc (hcanon s₁ ih₁ hg₁) (hcanon s₂ ih₂ hg₂))

/-- Every total square of `VertTrivial B` ($\mathbb{H} B$) is globular. -/
theorem VertTrivial.isGlobular_totalSq {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    (s : TotalSq (VertTrivial B)) : IsGlobular s := by
  rcases s with ⟨M, u, v, M', sq⟩
  rcases u with ⟨hu⟩; rcases v with ⟨hv⟩
  rename_i a b a' b'
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases a' with ⟨a'⟩; rcases b' with ⟨b'⟩
  dsimp only at hu hv M M' sq
  subst hu hv
  exact ⟨⟨a⟩, ⟨b⟩, M, M', sq, rfl⟩

/-- `VertTrivial B` ($\mathbb{H} B$) is globularly generated. -/
theorem VertTrivial.isGlobularlyGenerated {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] :
    IsGlobularlyGenerated (VertTrivial B) := fun s ↦
  InGlobGen.of_zeroMarked (Or.inl (VertTrivial.isGlobular_totalSq s))

/-- `VertTrivial B` ($\mathbb{H} B$) has vertical length `1`. -/
theorem verticalLength_vertTrivial {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] :
    verticalLength (VertTrivial B) = 1 :=
  verticalLength_eq_one_of_forall_inV_one fun s _ ↦
    VClosure.of (Or.inl (VertTrivial.isGlobular_totalSq s))

end CanonicalDecompSection

end Papers.arxiv_2310_18673
