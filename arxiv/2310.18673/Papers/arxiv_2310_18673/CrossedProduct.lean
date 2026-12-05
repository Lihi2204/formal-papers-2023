/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.CrossedProductBase

/-!
# Strict Double Category Structure and Theorem 1.1 for $B \rtimes_\Phi B^*$

Equips `CrossedProduct V B e Φ` ($B \rtimes_\Phi B^*$) with its `StrictDoubleCategory` instance,
constructs the strict 2-category isomorphism `HorBicat (CrossedProduct V B e Φ) ≅ B`, and proves
that `CrossedProduct V B e Φ` is a globularly generated internalization of `(V, B)` along `e`
of vertical length `1` (Section 4 of Orendain–Maldonado-Herrera, `arXiv:2310.18673`).

## Main declarations

- `CrossedProduct.instStrictDoubleCategory`: strict double category structure on
  $B \rtimes_\Phi B^*$.
- `CrossedProduct.toHor`, `CrossedProduct.ofHor`, `CrossedProduct.isInternalization`:
  horizontal strict 2-category isomorphism and internalization proof.
- `CrossedProduct.hasCanonicalDecomp_of_not_isGlobular`, `CrossedProduct.isGlobularlyGenerated`,
  `CrossedProduct.verticalLength_eq_one`: canonical decomposition of non-globular squares,
  globular generation, and `verticalLength (CrossedProduct V B e Φ) = 1`.

## Source correspondence

Formalizes Section 4 (`\label{sec:internalizationsendindex}`, step 5 and final
proof) of `arXiv:2310.18673` (`main.tex`, lines 2741–2811).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u₁ u₂

namespace CrossedProduct

section DoubleCategory

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Φ : PiTwoIndexing V B e}

private lemma strictPseudofunctor_ext {C : Type*} [Bicategory C]
    {D : Type*} [Bicategory D] {F G : StrictPseudofunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : C} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) :
    F = G := by
  rcases F with ⟨⟨⟨⟨⟨⟨Fobj, Fmap⟩, Fmap₂⟩, _, _⟩, FmapId, FmapComp, _, _, _, _, _⟩,
    Fmap_id, FmapId_eq⟩, Fmap_comp, FmapComp_eq⟩
  rcases G with ⟨⟨⟨⟨⟨⟨Gobj, Gmap⟩, Gmap₂⟩, _, _⟩, GmapId, GmapComp, _, _, _, _, _⟩,
    Gmap_id, GmapId_eq⟩, Gmap_comp, GmapComp_eq⟩
  dsimp only at hobj; subst hobj
  have hmap' : @Fmap = @Gmap := funext fun a ↦ funext fun b ↦ funext fun f ↦ eq_of_heq (hmap f)
  subst hmap'
  have hmap₂' : @Fmap₂ = @Gmap₂ :=
    funext fun a ↦ funext fun b ↦ funext fun f ↦ funext fun g ↦ funext fun η ↦ eq_of_heq (hmap₂ η)
  subst hmap₂'
  have hmapId : FmapId = GmapId := funext fun x ↦ (FmapId_eq x).trans (GmapId_eq x).symm
  subst hmapId
  have hmapComp : @FmapComp = @GmapComp :=
    funext fun a ↦ funext fun b ↦ funext fun c ↦ funext fun f ↦ funext fun g ↦
      (FmapComp_eq f g).trans (GmapComp_eq f g).symm
  subst hmapComp; rfl

/-- Heterogeneous equality of functorial action on morphisms with equal endpoints. -/
lemma functor_map_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₁ X₂ Y₁ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hfg : HEq f g) :
    HEq (F.map f) (F.map g) := by
  subst hX hY; cases hfg; rfl

private lemma comp3_heq {C : Type*} [Category* C] {W₁ W₂ X Y Z₁ Z₂ : C}
    {f₁ : W₁ ⟶ X} {f₂ : W₂ ⟶ X} {g : X ⟶ Y} {k₁ : Y ⟶ Z₁} {k₂ : Y ⟶ Z₂}
    (hf : HEq f₁ f₂) (hk : HEq k₁ k₂) (hW : W₁ = W₂) (hZ : Z₁ = Z₂) :
    HEq (f₁ ≫ g ≫ k₁) (f₂ ≫ g ≫ k₂) := by
  subst hW hZ; cases hf; cases hk; rfl

omit [Strict B] in
private lemma twoCellHom_heq_of_hom {a b : B} {M₁ M₂ N₁ N₂ : a ⟶ b}
    (hM : M₁ = M₂) (hN : N₁ = N₂)
    (f : (⟨a, b, M₁⟩ : OneCell B) ⟶ ⟨a, b, N₁⟩)
    (g : (⟨a, b, M₂⟩ : OneCell B) ⟶ ⟨a, b, N₂⟩)
    (hhom : f.hom ≫ eqToHom hN = eqToHom hM ≫ g.hom) :
    HEq f g := by
  subst hM hN
  refine heq_of_eq (TwoCellHom.ext_mk ?_)
  simpa using hhom

/-- Left unit law `hCompCell (ofHId u) α ≍ α` for horizontal square composition. -/
lemma hId_hCompCell_left {a b a' b' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M') :
    HEq (hCompCell (ofHId u) α) α := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
    (oneCellToCrossed e Φ).map φ = α.val
  by_cases hP : Pα
  · rcases hP with ⟨φ, hφ⟩
    have ha : a = a' := CrossedProduct.ext (e.injective φ.hsrc)
    subst ha
    have hu : u = 𝟙 a.as := by
      have hL := α.hL; rw [← hφ, crossedSquareCatFrameHom_oneCell] at hL
      simp only [eqToHom_refl] at hL
      exact eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
    subst hu
    have hid : (oneCellToCrossed e Φ).map (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) =
        (ofHId (e := e) (Φ := Φ) (𝟙 a.as)).val := by
      rw [ofHId_val, ← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl
    refine sqCell_heq (Strict.id_comp M) rfl rfl (Strict.id_comp M') ?_
    rw [hCompCell_val_of_oneCell (ofHId (𝟙 a.as)) α _ φ hid hφ]
    have hb : b = b' := CrossedProduct.ext (e.injective φ.htgt)
    subst hb
    have htwo : HEq (hCompTwoCell (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) φ) φ := by
      refine twoCellHom_heq_of_hom (Strict.id_comp M) (Strict.id_comp M') _ _ ?_
      have hnat := leftUnitor_naturality φ.hom
      rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hhom : (hCompTwoCell (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) φ).hom =
          𝟙 (e a.as) ◁ φ.hom := by simp [hCompTwoCell_hom]
      rw [hhom]
      simpa using hnat
    have hmap := functor_map_heq (oneCellToCrossed e Φ)
      (X₁ := ⟨e a.as, e b.as, 𝟙 (e a.as) ≫ M⟩) (X₂ := ⟨e a.as, e b.as, M⟩)
      (Y₁ := ⟨e a.as, e b.as, 𝟙 (e a.as) ≫ M'⟩) (Y₂ := ⟨e a.as, e b.as, M'⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M)))
      (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M'))) _ _ htwo
    exact hmap.trans (heq_of_eq hφ)
  · obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α hP
    subst hab ha'b'; cases huv
    have hα := eq_of_heq hαcanon
    refine sqCell_heq (Strict.id_comp M) rfl rfl (Strict.id_comp M') ?_
    have hidcanon : (ofHId (e := e) (Φ := Φ) u).val =
        (oneCellToCrossed e Φ).map (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) ≫
          (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1) ≫
          (oneCellToCrossed e Φ).map (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B)) := by
      rw [ofHId_val, CategoryTheory.Functor.map_id (oneCellToCrossed e Φ),
        CategoryTheory.Functor.map_id (oneCellToCrossed e Φ)]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hCompCell_val_of_canon (ofHId u) α (𝟙 _) (𝟙 _) φUp φDown hidcanon hα, hα, hCompCanon_def]
    have hup : HEq (hCompTwoCell (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) φUp ≫
        unitMulHom (e a.as)) φUp := by
      refine twoCellHom_heq_of_hom (Strict.id_comp M) rfl _ _ ?_
      have hnat := leftUnitor_naturality φUp.hom
      rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hid_eq : Strict.id_comp (𝟙 (e a.as)) = Strict.comp_id (𝟙 (e a.as)) :=
        Subsingleton.elim _ _
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        Category.comp_id, hCompTwoCell_hom, TwoCellHom.id_hom, id_whiskerRight, unitMulHom_hom]
      simpa [hid_eq] using hnat
    have hdn : HEq (unitMulInv (e a'.as) ≫
        hCompTwoCell (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B)) φDown) φDown := by
      refine twoCellHom_heq_of_hom rfl (Strict.id_comp M') _ _ ?_
      have hnat := leftUnitor_naturality φDown.hom
      rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hid_eq : Strict.id_comp (𝟙 (e a'.as)) = Strict.comp_id (𝟙 (e a'.as)) :=
        Subsingleton.elim _ _
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        hCompTwoCell_hom, TwoCellHom.id_hom, id_whiskerRight, unitMulInv_hom, Category.assoc]
      rw [hnat, ← Category.assoc, hid_eq]
      simp
    have hmap1 := functor_map_heq (oneCellToCrossed e Φ)
      (X₁ := ⟨e a.as, e a.as, 𝟙 (e a.as) ≫ M⟩) (X₂ := ⟨e a.as, e a.as, M⟩)
      (Y₁ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩) (Y₂ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M))) rfl _ _ hup
    have hmap2 := functor_map_heq (oneCellToCrossed e Φ)
      (X₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩) (X₂ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩)
      (Y₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as) ≫ M'⟩) (Y₂ := ⟨e a'.as, e a'.as, M'⟩)
      rfl (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M'))) _ _ hdn
    exact comp3_heq hmap1 hmap2
      (congrArg (oneCellToCrossed e Φ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M))))
      (congrArg (oneCellToCrossed e Φ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M'))))

/-- Right unit law `hCompCell α (ofHId v) ≍ α` for horizontal square composition. -/
lemma hCompCell_right_id {a b a' b' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M') :
    HEq (hCompCell α (ofHId v)) α := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
    (oneCellToCrossed e Φ).map φ = α.val
  by_cases hP : Pα
  · rcases hP with ⟨φ, hφ⟩
    have hb : b = b' := CrossedProduct.ext (e.injective φ.htgt)
    subst hb
    have hv : v = 𝟙 b.as := by
      have hR := α.hR; rw [← hφ, crossedSquareCatFrameHom_oneCell] at hR
      simp only [eqToHom_refl] at hR
      exact eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    subst hv
    have hid : (oneCellToCrossed e Φ).map (𝟙 (⟨e b.as, e b.as, 𝟙 (e b.as)⟩ : OneCell B)) =
        (ofHId (e := e) (Φ := Φ) (𝟙 b.as)).val := by
      rw [ofHId_val, ← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl
    refine sqCell_heq (Strict.comp_id M) rfl rfl (Strict.comp_id M') ?_
    rw [hCompCell_val_of_oneCell α (ofHId (𝟙 b.as)) φ _ hφ hid]
    have ha : a = a' := CrossedProduct.ext (e.injective φ.hsrc)
    subst ha
    have htwo : HEq (hCompTwoCell φ (𝟙 (⟨e b.as, e b.as, 𝟙 (e b.as)⟩ : OneCell B))) φ := by
      refine twoCellHom_heq_of_hom (Strict.comp_id M) (Strict.comp_id M') _ _ ?_
      have hnat := rightUnitor_naturality φ.hom
      rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hhom : (hCompTwoCell φ (𝟙 (⟨e b.as, e b.as, 𝟙 (e b.as)⟩ : OneCell B))).hom =
          φ.hom ▷ 𝟙 (e b.as) := by simp [hCompTwoCell_hom]
      rw [hhom]
      simpa using hnat
    have hmap := functor_map_heq (oneCellToCrossed e Φ)
      (X₁ := ⟨e a.as, e b.as, M ≫ 𝟙 (e b.as)⟩) (X₂ := ⟨e a.as, e b.as, M⟩)
      (Y₁ := ⟨e a.as, e b.as, M' ≫ 𝟙 (e b.as)⟩) (Y₂ := ⟨e a.as, e b.as, M'⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M)))
      (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M'))) _ _ htwo
    exact hmap.trans (heq_of_eq hφ)
  · obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α hP
    subst hab ha'b'; cases huv
    have hα := eq_of_heq hαcanon
    refine sqCell_heq (Strict.comp_id M) rfl rfl (Strict.comp_id M') ?_
    have hidcanon : (ofHId (e := e) (Φ := Φ) u).val =
        (oneCellToCrossed e Φ).map (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) ≫
          (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1) ≫
          (oneCellToCrossed e Φ).map (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B)) := by
      rw [ofHId_val, CategoryTheory.Functor.map_id (oneCellToCrossed e Φ),
        CategoryTheory.Functor.map_id (oneCellToCrossed e Φ)]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hCompCell_val_of_canon α (ofHId u) φUp φDown (𝟙 _) (𝟙 _) hα hidcanon, hα, hCompCanon_def]
    have hup : HEq (hCompTwoCell φUp (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) ≫
        unitMulHom (e a.as)) φUp := by
      refine twoCellHom_heq_of_hom (Strict.comp_id M) rfl _ _ ?_
      have hnat := rightUnitor_naturality φUp.hom
      rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        Category.comp_id, hCompTwoCell_hom, TwoCellHom.id_hom, whiskerLeft_id, unitMulHom_hom]
      simpa using hnat
    have hdn : HEq (unitMulInv (e a'.as) ≫
        hCompTwoCell φDown (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B))) φDown := by
      refine twoCellHom_heq_of_hom rfl (Strict.comp_id M') _ _ ?_
      have hnat := rightUnitor_naturality φDown.hom
      rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        hCompTwoCell_hom, TwoCellHom.id_hom, whiskerLeft_id, Category.comp_id, unitMulInv_hom,
        Category.assoc]
      rw [hnat, ← Category.assoc]
      simp
    have hmap1 := functor_map_heq (oneCellToCrossed e Φ)
      (X₁ := ⟨e a.as, e a.as, M ≫ 𝟙 (e a.as)⟩) (X₂ := ⟨e a.as, e a.as, M⟩)
      (Y₁ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩) (Y₂ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M))) rfl _ _ hup
    have hmap2 := functor_map_heq (oneCellToCrossed e Φ)
      (X₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩) (X₂ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩)
      (Y₁ := ⟨e a'.as, e a'.as, M' ≫ 𝟙 (e a'.as)⟩) (Y₂ := ⟨e a'.as, e a'.as, M'⟩)
      rfl (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M'))) _ _ hdn
    exact comp3_heq hmap1 hmap2
      (congrArg (oneCellToCrossed e Φ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M))))
      (congrArg (oneCellToCrossed e Φ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M'))))

/-- Associativity law `hCompCell (hCompCell α β) γ ≍ hCompCell α (hCompCell β γ)`. -/
lemma hCompCell_assoc {a b c d a' b' c' d' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as} {P : e c.as ⟶ e d.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as} {P' : e c'.as ⟶ e d'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {x : c.as ⟶ c'.as} {y : d.as ⟶ d'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (β : SqCell (e := e) (Φ := Φ) N v x N')
    (γ : SqCell (e := e) (Φ := Φ) P x y P') :
    HEq (hCompCell (hCompCell α β) γ) (hCompCell α (hCompCell β γ)) := by
    classical
    let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
      (oneCellToCrossed e Φ).map φ = α.val
    by_cases hP : Pα
    · rcases hP with ⟨φ, hφ⟩
      have hb : b = b' := CrossedProduct.ext (e.injective φ.htgt)
      subst hb
      have hv : v = 𝟙 b.as := by
        have hR := α.hR; rw [← hφ, crossedSquareCatFrameHom_oneCell] at hR
        simp only [eqToHom_refl] at hR
        exact eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
      subst hv
      have hβex : ∃ ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b.as, e c'.as, N'⟩,
          (oneCellToCrossed e Φ).map ψ = β.val :=
        oneCellToCrossed_exists_of_leftFrame e β.val rfl (by rw [β.hL]; simp; rfl)
      rcases hβex with ⟨ψ, hψ⟩
      have hc : c = c' := CrossedProduct.ext (e.injective ψ.htgt)
      subst hc
      have hx : x = 𝟙 c.as := by
        have hR := β.hR; rw [← hψ, crossedSquareCatFrameHom_oneCell] at hR
        simp only [eqToHom_refl] at hR
        exact eq_id_of_conj_eqToHom (e.symm_apply_apply c.as) hR.symm
      subst hx
      have hγex : ∃ χ : (⟨e c.as, e d.as, P⟩ : OneCell B) ⟶ ⟨e c.as, e d'.as, P'⟩,
          (oneCellToCrossed e Φ).map χ = γ.val :=
        oneCellToCrossed_exists_of_leftFrame e γ.val rfl (by rw [γ.hL]; simp; rfl)
      rcases hγex with ⟨χ, hχ⟩
      refine sqCell_heq (Strict.assoc M N P) rfl rfl (Strict.assoc M' N' P') ?_
      rw [hCompCell_val_of_oneCell (hCompCell α β) γ (hCompTwoCell φ ψ) χ
            (hCompCell_val_of_oneCell α β φ ψ hφ hψ).symm hχ,
          hCompCell_val_of_oneCell α (hCompCell β γ) φ (hCompTwoCell ψ χ)
            hφ (hCompCell_val_of_oneCell β γ ψ χ hψ hχ).symm]
      have ha : a = a' := CrossedProduct.ext (e.injective φ.hsrc)
      have hd : d = d' := CrossedProduct.ext (e.injective χ.htgt)
      subst ha hd
      have hassoc : HEq (hCompTwoCell (hCompTwoCell φ ψ) χ)
          (hCompTwoCell φ (hCompTwoCell ψ χ)) := by
        refine twoCellHom_heq_of_hom (Strict.assoc M N P) (Strict.assoc M' N' P') _ _ ?_
        have hw := associator_naturality_left φ.hom N P
        have hm := associator_naturality_middle M' ψ.hom P
        have hc' := associator_naturality_right M' N' χ.hom
        rw [Strict.associator_eqToIso, Strict.associator_eqToIso,
          eqToIso.hom, eqToIso.hom] at hw hm hc'
        simp only [hCompTwoCell_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        calc (φ.hom ▷ N) ▷ P ≫ (M' ◁ ψ.hom) ▷ P ≫ (M' ≫ N') ◁ χ.hom ≫
              eqToHom (Strict.assoc M' N' P')
            = (φ.hom ▷ N) ▷ P ≫ ((M' ◁ ψ.hom) ▷ P ≫ eqToHom (Strict.assoc M' N' P)) ≫
                M' ◁ N' ◁ χ.hom := by
                rw [hc']; simp only [Category.assoc]
          _ = ((φ.hom ▷ N) ▷ P ≫ eqToHom (Strict.assoc M' N P)) ≫
                (M' ◁ ψ.hom ▷ P) ≫ M' ◁ N' ◁ χ.hom := by
                rw [hm]; simp only [Category.assoc]
          _ = eqToHom (Strict.assoc M N P) ≫ φ.hom ▷ (N ≫ P) ≫
                M' ◁ ψ.hom ▷ P ≫ M' ◁ N' ◁ χ.hom := by
                rw [hw]; simp only [Category.assoc]
      exact functor_map_heq (oneCellToCrossed e Φ)
        (X₁ := ⟨e a.as, e d.as, (M ≫ N) ≫ P⟩) (X₂ := ⟨e a.as, e d.as, M ≫ N ≫ P⟩)
        (Y₁ := ⟨e a.as, e d.as, (M' ≫ N') ≫ P'⟩) (Y₂ := ⟨e a.as, e d.as, M' ≫ N' ≫ P'⟩)
        (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M N P)))
        (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M' N' P'))) _ _ hassoc
    · obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α hP
      subst hab ha'b'; cases huv
      have hnotβ : ¬ ∃ ψ : (⟨e a.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e a'.as, e c'.as, N'⟩,
          (oneCellToCrossed e Φ).map ψ = β.val := by
        rintro ⟨ψ, hψ⟩
        have ha : a = a' := CrossedProduct.ext (e.injective ψ.hsrc)
        subst ha
        have hu : u = 𝟙 a.as := by
          have hL := β.hL; rw [← hψ, crossedSquareCatFrameHom_oneCell] at hL
          simp only [eqToHom_refl] at hL
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
        subst hu
        exact hP (oneCellToCrossed_exists_of_leftFrame e α.val rfl (by rw [α.hL]; simp; rfl))
      obtain ⟨hbc, hb'c', hvx, ψUp, ψDown, hβcanon⟩ := exists_canon_of_not_oneCell β hnotβ
      subst hbc hb'c'; cases hvx
      have hnotγ : ¬ ∃ χ : (⟨e a.as, e d.as, P⟩ : OneCell B) ⟶ ⟨e a'.as, e d'.as, P'⟩,
          (oneCellToCrossed e Φ).map χ = γ.val := by
        rintro ⟨χ, hχ⟩
        have ha : a = a' := CrossedProduct.ext (e.injective χ.hsrc)
        subst ha
        have hu : u = 𝟙 a.as := by
          have hL := γ.hL; rw [← hχ, crossedSquareCatFrameHom_oneCell] at hL
          simp only [eqToHom_refl] at hL
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
        subst hu
        exact hP (oneCellToCrossed_exists_of_leftFrame e α.val rfl (by rw [α.hL]; simp; rfl))
      obtain ⟨hcd, hc'd', hxy, χUp, χDown, hγcanon⟩ := exists_canon_of_not_oneCell γ hnotγ
      subst hcd hc'd'; cases hxy
      have hα := eq_of_heq hαcanon; have hβ := eq_of_heq hβcanon; have hγ := eq_of_heq hγcanon
      refine sqCell_heq (Strict.assoc M N P) rfl rfl (Strict.assoc M' N' P') ?_
      rw [hCompCell_val_of_canon (hCompCell α β) γ
            (hCompTwoCell φUp ψUp ≫ unitMulHom (e a.as))
            (unitMulInv (e a'.as) ≫ hCompTwoCell φDown ψDown)
            χUp χDown (hCompCell_val_of_canon α β φUp φDown ψUp ψDown hα hβ) hγ,
          hCompCell_val_of_canon α (hCompCell β γ) φUp φDown
            (hCompTwoCell ψUp χUp ≫ unitMulHom (e a.as))
            (unitMulInv (e a'.as) ≫ hCompTwoCell ψDown χDown)
            hα (hCompCell_val_of_canon β γ ψUp ψDown χUp χDown hβ hγ),
          hCompCanon_def, hCompCanon_def]
      have hup : HEq (hCompTwoCell (hCompTwoCell φUp ψUp ≫ unitMulHom (e a.as)) χUp ≫
          unitMulHom (e a.as))
        (hCompTwoCell φUp (hCompTwoCell ψUp χUp ≫ unitMulHom (e a.as)) ≫
          unitMulHom (e a.as)) := by
        refine twoCellHom_heq_of_hom (Strict.assoc M N P) rfl _ _ ?_
        have hw := associator_naturality_left φUp.hom N P
        have hm := associator_naturality_middle (𝟙 (e a.as)) ψUp.hom P
        have hc' := associator_naturality_right (𝟙 (e a.as)) (𝟙 (e a.as)) χUp.hom
        rw [Strict.associator_eqToIso, Strict.associator_eqToIso,
          eqToIso.hom, eqToIso.hom] at hw hm hc'
        have hunit : eqToHom (Strict.comp_id (𝟙 (e a.as))) ▷ 𝟙 (e a.as) ≫
            eqToHom (Strict.comp_id (𝟙 (e a.as))) =
            eqToHom (Strict.assoc (𝟙 (e a.as)) (𝟙 (e a.as)) (𝟙 (e a.as))) ≫
            𝟙 (e a.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a.as))) ≫
            eqToHom (Strict.comp_id (𝟙 (e a.as))) := by
          have hl := Strict.leftUnitor_eqToIso (𝟙 (e a.as))
          have hr := Strict.rightUnitor_eqToIso (𝟙 (e a.as))
          have hcomp : eqToHom (Strict.comp_id (𝟙 (e a.as))) = (ρ_ (𝟙 (e a.as))).hom := by
            rw [hr]; rfl
          have hcompL : eqToHom (Strict.id_comp (𝟙 (e a.as))) = (λ_ (𝟙 (e a.as))).hom := by
            rw [hl]; rfl
          have hid_eq : Strict.id_comp (𝟙 (e a.as)) = Strict.comp_id (𝟙 (e a.as)) :=
            Subsingleton.elim _ _
          have htri := triangle (𝟙 (e a.as)) (𝟙 (e a.as))
          rw [Strict.associator_eqToIso, eqToIso.hom, ← hcomp, ← hcompL, hid_eq] at htri
          rw [← Category.assoc, htri]
        have hexch : eqToHom (Strict.comp_id (𝟙 (e a.as))) ▷ P ≫ 𝟙 (e a.as) ◁ χUp.hom =
            (𝟙 (e a.as) ≫ 𝟙 (e a.as)) ◁ χUp.hom ≫
              eqToHom (Strict.comp_id (𝟙 (e a.as))) ▷ 𝟙 (e a.as) :=
          (whisker_exchange (eqToHom (Strict.comp_id (𝟙 (e a.as)))) χUp.hom).symm
        simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
          Category.comp_id, hCompTwoCell_hom, unitMulHom_hom, comp_whiskerRight, whiskerLeft_comp,
          Category.assoc]
        calc (φUp.hom ▷ N) ▷ P ≫ (𝟙 (e a.as) ◁ ψUp.hom) ▷ P ≫
              eqToHom (Strict.comp_id (𝟙 (e a.as))) ▷ P ≫ 𝟙 (e a.as) ◁ χUp.hom ≫
              eqToHom (Strict.comp_id (𝟙 (e a.as)))
            = (φUp.hom ▷ N) ▷ P ≫ (𝟙 (e a.as) ◁ ψUp.hom) ▷ P ≫
                (𝟙 (e a.as) ≫ 𝟙 (e a.as)) ◁ χUp.hom ≫
                eqToHom (Strict.comp_id (𝟙 (e a.as))) ▷ 𝟙 (e a.as) ≫
                eqToHom (Strict.comp_id (𝟙 (e a.as))) := by
                rw [← Category.assoc (eqToHom (Strict.comp_id (𝟙 (e a.as))) ▷ P), hexch]
                simp only [Category.assoc]
          _ = (φUp.hom ▷ N) ▷ P ≫ (𝟙 (e a.as) ◁ ψUp.hom) ▷ P ≫
                ((𝟙 (e a.as) ≫ 𝟙 (e a.as)) ◁ χUp.hom ≫
                  eqToHom (Strict.assoc (𝟙 (e a.as)) (𝟙 (e a.as)) (𝟙 (e a.as)))) ≫
                𝟙 (e a.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a.as))) ≫
                eqToHom (Strict.comp_id (𝟙 (e a.as))) := by
                rw [hunit]; simp only [Category.assoc]
          _ = (φUp.hom ▷ N) ▷ P ≫
                ((𝟙 (e a.as) ◁ ψUp.hom) ▷ P ≫
                  eqToHom (Strict.assoc (𝟙 (e a.as)) (𝟙 (e a.as)) P)) ≫
                𝟙 (e a.as) ◁ 𝟙 (e a.as) ◁ χUp.hom ≫
                𝟙 (e a.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a.as))) ≫
                eqToHom (Strict.comp_id (𝟙 (e a.as))) := by
                rw [hc']; simp only [Category.assoc]
          _ = ((φUp.hom ▷ N) ▷ P ≫ eqToHom (Strict.assoc (𝟙 (e a.as)) N P)) ≫
                𝟙 (e a.as) ◁ ψUp.hom ▷ P ≫ 𝟙 (e a.as) ◁ 𝟙 (e a.as) ◁ χUp.hom ≫
                𝟙 (e a.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a.as))) ≫
                eqToHom (Strict.comp_id (𝟙 (e a.as))) := by
                rw [hm]; simp only [Category.assoc]
          _ = _ := by
                rw [hw]; simp only [Category.assoc]
      have hdn : HEq (unitMulInv (e a'.as) ≫
          hCompTwoCell (unitMulInv (e a'.as) ≫ hCompTwoCell φDown ψDown) χDown)
        (unitMulInv (e a'.as) ≫
          hCompTwoCell φDown (unitMulInv (e a'.as) ≫ hCompTwoCell ψDown χDown)) := by
        refine twoCellHom_heq_of_hom rfl (Strict.assoc M' N' P') _ _ ?_
        have hw0 : eqToHom (Strict.assoc (𝟙 (e a'.as)) (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm ≫
            (φDown.hom ▷ 𝟙 (e a'.as)) ▷ 𝟙 (e a'.as) =
            φDown.hom ▷ (𝟙 (e a'.as) ≫ 𝟙 (e a'.as)) ≫
            eqToHom (Strict.assoc M' (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm := by
          have hw := associator_naturality_left φDown.hom (𝟙 (e a'.as)) (𝟙 (e a'.as))
          rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at hw
          have := congrArg (fun k ↦
            eqToHom (Strict.assoc (𝟙 (e a'.as)) (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm ≫
            k ≫ eqToHom (Strict.assoc M' (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm) hw
          simpa [Category.assoc] using this
        have hm0 : eqToHom (Strict.assoc M' (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm ≫
            (M' ◁ ψDown.hom) ▷ 𝟙 (e a'.as) =
            M' ◁ (ψDown.hom ▷ 𝟙 (e a'.as)) ≫
            eqToHom (Strict.assoc M' N' (𝟙 (e a'.as))).symm := by
          have hm := associator_naturality_middle M' ψDown.hom (𝟙 (e a'.as))
          rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at hm
          have := congrArg (fun k ↦
            eqToHom (Strict.assoc M' (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm ≫
            k ≫ eqToHom (Strict.assoc M' N' (𝟙 (e a'.as))).symm) hm
          simpa [Category.assoc] using this
        have hc0 : eqToHom (Strict.assoc M' N' (𝟙 (e a'.as))).symm ≫
            (M' ≫ N') ◁ χDown.hom =
            M' ◁ (N' ◁ χDown.hom) ≫
            eqToHom (Strict.assoc M' N' P').symm := by
          have hc := associator_naturality_right M' N' χDown.hom
          rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at hc
          have := congrArg (fun k ↦
            eqToHom (Strict.assoc M' N' (𝟙 (e a'.as))).symm ≫
            k ≫ eqToHom (Strict.assoc M' N' P').symm) hc
          simpa [Category.assoc] using this
        have htri_inv : eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ▷ 𝟙 (e a'.as) =
            𝟙 (e a'.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
              eqToHom (Strict.assoc (𝟙 (e a'.as)) (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm := by
          have hl := Strict.leftUnitor_eqToIso (𝟙 (e a'.as))
          have hr := Strict.rightUnitor_eqToIso (𝟙 (e a'.as))
          have hcomp : eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm = (ρ_ (𝟙 (e a'.as))).inv := by
            rw [hr]; rfl
          have hcompL : eqToHom (Strict.id_comp (𝟙 (e a'.as))).symm = (λ_ (𝟙 (e a'.as))).inv := by
            rw [hl]; rfl
          have hid_eq : Strict.id_comp (𝟙 (e a'.as)) = Strict.comp_id (𝟙 (e a'.as)) :=
            Subsingleton.elim _ _
          have htri := triangle (𝟙 (e a'.as)) (𝟙 (e a'.as))
          have hinv : (ρ_ (𝟙 (e a'.as))).inv ▷ 𝟙 (e a'.as) =
              𝟙 (e a'.as) ◁ (λ_ (𝟙 (e a'.as))).inv ≫
                (α_ (𝟙 (e a'.as)) (𝟙 (e a'.as)) (𝟙 (e a'.as))).inv := by
            rw [← cancel_mono ((ρ_ (𝟙 (e a'.as))).hom ▷ 𝟙 (e a'.as)), ← comp_whiskerRight,
              Iso.inv_hom_id, id_whiskerRight, Category.assoc, ← htri]
            simp [-whiskerLeft_comp]
          rw [Strict.associator_eqToIso, eqToIso.inv, ← hcomp, ← hcompL, hid_eq] at hinv
          exact hinv
        have hexch : 𝟙 (e a'.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
            φDown.hom ▷ (𝟙 (e a'.as) ≫ 𝟙 (e a'.as)) =
            φDown.hom ▷ 𝟙 (e a'.as) ≫
            M' ◁ eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm :=
          whisker_exchange φDown.hom (eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm)
        simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
          hCompTwoCell_hom, unitMulInv_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        calc eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
              eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ▷ 𝟙 (e a'.as) ≫
              (φDown.hom ▷ 𝟙 (e a'.as)) ▷ 𝟙 (e a'.as) ≫
              (M' ◁ ψDown.hom) ▷ 𝟙 (e a'.as) ≫
              (M' ≫ N') ◁ χDown.hom ≫ eqToHom (Strict.assoc M' N' P')
            = eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
                𝟙 (e a'.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
                (eqToHom (Strict.assoc (𝟙 (e a'.as)) (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm ≫
                  (φDown.hom ▷ 𝟙 (e a'.as)) ▷ 𝟙 (e a'.as)) ≫
                (M' ◁ ψDown.hom) ▷ 𝟙 (e a'.as) ≫
                (M' ≫ N') ◁ χDown.hom ≫ eqToHom (Strict.assoc M' N' P') := by
                rw [htri_inv]; simp only [Category.assoc]
          _ = eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
                (𝟙 (e a'.as) ◁ eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
                  φDown.hom ▷ (𝟙 (e a'.as) ≫ 𝟙 (e a'.as))) ≫
                (eqToHom (Strict.assoc M' (𝟙 (e a'.as)) (𝟙 (e a'.as))).symm ≫
                  (M' ◁ ψDown.hom) ▷ 𝟙 (e a'.as)) ≫
                (M' ≫ N') ◁ χDown.hom ≫ eqToHom (Strict.assoc M' N' P') := by
                rw [hw0]; simp only [Category.assoc]
          _ = eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
                φDown.hom ▷ 𝟙 (e a'.as) ≫
                M' ◁ eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
                M' ◁ ψDown.hom ▷ 𝟙 (e a'.as) ≫
                (eqToHom (Strict.assoc M' N' (𝟙 (e a'.as))).symm ≫
                  (M' ≫ N') ◁ χDown.hom) ≫ eqToHom (Strict.assoc M' N' P') := by
                rw [hexch, hm0]; simp only [Category.assoc]
          _ = _ := by
                rw [hc0]; simp [Category.assoc]
      have hmap1 := functor_map_heq (oneCellToCrossed e Φ)
        (X₁ := ⟨e a.as, e a.as, (M ≫ N) ≫ P⟩) (X₂ := ⟨e a.as, e a.as, M ≫ N ≫ P⟩)
        (Y₁ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩) (Y₂ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
        (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M N P))) rfl _ _ hup
      have hmap2 := functor_map_heq (oneCellToCrossed e Φ)
        (X₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩) (X₂ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩)
        (Y₁ := ⟨e a'.as, e a'.as, (M' ≫ N') ≫ P'⟩) (Y₂ := ⟨e a'.as, e a'.as, M' ≫ N' ≫ P'⟩)
        rfl (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M' N' P'))) _ _ hdn
      exact comp3_heq hmap1 hmap2
        (congrArg (oneCellToCrossed e Φ).obj
          (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M N P))))
        (congrArg (oneCellToCrossed e Φ).obj
          (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M' N' P'))))

/-- Middle-four interchange law for `hCompCell` and `vCompCell`. -/
lemma hCompCell_interchange {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : CrossedProduct V B e Φ}
    {M₀ : e a₀.as ⟶ e b₀.as} {M₁ : e a₁.as ⟶ e b₁.as} {M₂ : e a₂.as ⟶ e b₂.as}
    {N₀ : e b₀.as ⟶ e c₀.as} {N₁ : e b₁.as ⟶ e c₁.as} {N₂ : e b₂.as ⟶ e c₂.as}
    {u₁ : a₀.as ⟶ a₁.as} {v₁ : b₀.as ⟶ b₁.as} {w₁ : c₀.as ⟶ c₁.as}
    {u₂ : a₁.as ⟶ a₂.as} {v₂ : b₁.as ⟶ b₂.as} {w₂ : c₁.as ⟶ c₂.as}
    (α₁ : SqCell (e := e) (Φ := Φ) M₀ u₁ v₁ M₁)
    (α₂ : SqCell (e := e) (Φ := Φ) M₁ u₂ v₂ M₂)
    (γ₁ : SqCell (e := e) (Φ := Φ) N₀ v₁ w₁ N₁)
    (γ₂ : SqCell (e := e) (Φ := Φ) N₁ v₂ w₂ N₂) :
    hCompCell (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) =
      vCompCell (hCompCell α₁ γ₁) (hCompCell α₂ γ₂) := by
    classical
    let P₁ := ∃ φ : (⟨e a₀.as, e b₀.as, M₀⟩ : OneCell B) ⟶ ⟨e a₁.as, e b₁.as, M₁⟩,
      (oneCellToCrossed e Φ).map φ = α₁.val
    let P₂ := ∃ φ : (⟨e a₁.as, e b₁.as, M₁⟩ : OneCell B) ⟶ ⟨e a₂.as, e b₂.as, M₂⟩,
      (oneCellToCrossed e Φ).map φ = α₂.val
    by_cases hP₁ : P₁
    · rcases hP₁ with ⟨φ₁, hφ₁⟩
      have hb₀ : b₀ = b₁ := CrossedProduct.ext (e.injective φ₁.htgt)
      subst hb₀
      have hv₁ : v₁ = 𝟙 b₀.as := by
        have hR := α₁.hR; rw [← hφ₁, crossedSquareCatFrameHom_oneCell] at hR
        simp only [eqToHom_refl] at hR
        exact eq_id_of_conj_eqToHom (e.symm_apply_apply b₀.as) hR.symm
      subst hv₁
      have hγ₁ex : ∃ ψ : (⟨e b₀.as, e c₀.as, N₀⟩ : OneCell B) ⟶ ⟨e b₀.as, e c₁.as, N₁⟩,
          (oneCellToCrossed e Φ).map ψ = γ₁.val :=
        oneCellToCrossed_exists_of_leftFrame e γ₁.val rfl (by rw [γ₁.hL]; simp; rfl)
      rcases hγ₁ex with ⟨ψ₁, hψ₁⟩
      by_cases hP₂ : P₂
      · rcases hP₂ with ⟨φ₂, hφ₂⟩
        have hb₁ : b₀ = b₂ := CrossedProduct.ext (e.injective φ₂.htgt)
        subst hb₁
        have hv₂ : v₂ = 𝟙 b₀.as := by
          have hR := α₂.hR; rw [← hφ₂, crossedSquareCatFrameHom_oneCell] at hR
          simp only [eqToHom_refl] at hR
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply b₀.as) hR.symm
        subst hv₂
        have hγ₂ex : ∃ ψ : (⟨e b₀.as, e c₁.as, N₁⟩ : OneCell B) ⟶ ⟨e b₀.as, e c₂.as, N₂⟩,
            (oneCellToCrossed e Φ).map ψ = γ₂.val :=
          oneCellToCrossed_exists_of_leftFrame e γ₂.val rfl (by rw [γ₂.hL]; simp; rfl)
        rcases hγ₂ex with ⟨ψ₂, hψ₂⟩
        apply SqCell.ext
        have hvα : (oneCellToCrossed e Φ).map (φ₁ ≫ φ₂) = (vCompCell α₁ α₂).val := by
          rw [Functor.map_comp, hφ₁, hφ₂]; rfl
        have hvγ : (oneCellToCrossed e Φ).map (ψ₁ ≫ ψ₂) = (vCompCell γ₁ γ₂).val := by
          rw [Functor.map_comp, hψ₁, hψ₂]; rfl
        rw [hCompCell_val_of_oneCell (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ hvα hvγ]
        change _ = (hCompCell α₁ γ₁).val ≫ (hCompCell α₂ γ₂).val
        rw [hCompCell_val_of_oneCell α₁ γ₁ φ₁ ψ₁ hφ₁ hψ₁,
          hCompCell_val_of_oneCell α₂ γ₂ φ₂ ψ₂ hφ₂ hψ₂, ← Functor.map_comp]
        have ha₀ : a₀ = a₁ := CrossedProduct.ext (e.injective φ₁.hsrc)
        have ha₁ : a₁ = a₂ := CrossedProduct.ext (e.injective φ₂.hsrc)
        have hc₀ : c₀ = c₁ := CrossedProduct.ext (e.injective ψ₁.htgt)
        have hc₁ : c₁ = c₂ := CrossedProduct.ext (e.injective ψ₂.htgt)
        subst ha₀ ha₁ hc₀ hc₁
        rw [hCompTwoCell_comp]
      · obtain ⟨hab₁, hab₂, hv₂u₂, φ₂Up, φ₂Down, hα₂canon⟩ := exists_canon_of_not_oneCell α₂ hP₂
        subst hab₁ hab₂; cases hv₂u₂
        have ha₀ : a₀ = a₁ := CrossedProduct.ext (e.injective φ₁.hsrc)
        have hc₀ : c₀ = c₁ := CrossedProduct.ext (e.injective ψ₁.htgt)
        subst ha₀ hc₀
        have hw₁ : w₁ = 𝟙 c₀.as := by
          have hR := γ₁.hR; rw [← hψ₁, crossedSquareCatFrameHom_oneCell] at hR
          simp only [eqToHom_refl] at hR
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply c₀.as) hR.symm
        subst hw₁
        have hnotγ₂ : ¬ ∃ ψ : (⟨e a₀.as, e c₀.as, N₁⟩ : OneCell B) ⟶ ⟨e a₂.as, e c₂.as, N₂⟩,
            (oneCellToCrossed e Φ).map ψ = γ₂.val := by
          rintro ⟨ψ, hψ⟩
          have ha : a₀ = a₂ := CrossedProduct.ext (e.injective ψ.hsrc)
          subst ha
          have hu₂ : u₂ = 𝟙 a₀.as := by
            have hL := γ₂.hL; rw [← hψ, crossedSquareCatFrameHom_oneCell] at hL
            simp only [eqToHom_refl] at hL
            exact eq_id_of_conj_eqToHom (e.symm_apply_apply a₀.as) hL.symm
          subst hu₂
          exact hP₂ (oneCellToCrossed_exists_of_leftFrame e α₂.val rfl (by rw [α₂.hL]; simp; rfl))
        obtain ⟨hbc₂, hb'c₂, hvw₂, ψ₂Up, ψ₂Down, hγ₂canon⟩ := exists_canon_of_not_oneCell γ₂ hnotγ₂
        subst hbc₂ hb'c₂; cases hvw₂
        have hu₁ : u₁ = 𝟙 a₀.as := by
          have hL := α₁.hL; rw [← hφ₁, crossedSquareCatFrameHom_oneCell] at hL
          simp only [eqToHom_refl] at hL
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply a₀.as) hL.symm
        subst hu₁
        have hα₂ := eq_of_heq hα₂canon; have hγ₂ := eq_of_heq hγ₂canon
        apply SqCell.ext
        have hvα : (vCompCell α₁ α₂).val =
            (oneCellToCrossed e Φ).map (φ₁ ≫ φ₂Up) ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (𝟙 a₀.as ≫ u₂) 1) ≫
              (oneCellToCrossed e Φ).map φ₂Down := by
          rw [vCompCell_val, ← hφ₁, hα₂, Functor.map_comp, Category.assoc, Category.id_comp]
        have hvγ : (vCompCell γ₁ γ₂).val =
            (oneCellToCrossed e Φ).map (ψ₁ ≫ ψ₂Up) ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (𝟙 a₀.as ≫ u₂) 1) ≫
              (oneCellToCrossed e Φ).map ψ₂Down := by
          rw [vCompCell_val, ← hψ₁, hγ₂, Functor.map_comp, Category.assoc, Category.id_comp]
        rw [hCompCell_val_of_canon (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ _ _ hvα hvγ]
        change _ = (hCompCell α₁ γ₁).val ≫ (hCompCell α₂ γ₂).val
        have hu₂id : (𝟙 a₀.as ≫ u₂) = u₂ := Category.id_comp u₂
        rw [hCompCell_val_of_oneCell α₁ γ₁ φ₁ ψ₁ hφ₁ hψ₁,
          hCompCell_val_of_canon α₂ γ₂ φ₂Up φ₂Down ψ₂Up ψ₂Down hα₂ hγ₂,
          hCompCanon_def, hCompCanon_def, hu₂id,
          ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
          hCompTwoCell_comp, Category.assoc, Category.assoc]
    · obtain ⟨hab₀, hab₁, hv₁u₁, φ₁Up, φ₁Down, hα₁canon⟩ := exists_canon_of_not_oneCell α₁ hP₁
      subst hab₀ hab₁; cases hv₁u₁
      have hnotγ₁ : ¬ ∃ ψ : (⟨e a₀.as, e c₀.as, N₀⟩ : OneCell B) ⟶ ⟨e a₁.as, e c₁.as, N₁⟩,
          (oneCellToCrossed e Φ).map ψ = γ₁.val := by
        rintro ⟨ψ, hψ⟩
        have ha : a₀ = a₁ := CrossedProduct.ext (e.injective ψ.hsrc)
        subst ha
        have hu₁ : u₁ = 𝟙 a₀.as := by
          have hL := γ₁.hL; rw [← hψ, crossedSquareCatFrameHom_oneCell] at hL
          simp only [eqToHom_refl] at hL
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply a₀.as) hL.symm
        subst hu₁
        exact hP₁ (oneCellToCrossed_exists_of_leftFrame e α₁.val rfl (by rw [α₁.hL]; simp; rfl))
      obtain ⟨hbc₀, hbc₁, hvw₁, ψ₁Up, ψ₁Down, hγ₁canon⟩ := exists_canon_of_not_oneCell γ₁ hnotγ₁
      subst hbc₀ hbc₁; cases hvw₁
      have hα₁ := eq_of_heq hα₁canon; have hγ₁ := eq_of_heq hγ₁canon
      by_cases hP₂ : P₂
      · rcases hP₂ with ⟨φ₂, hφ₂⟩
        have ha₁ : a₁ = a₂ := CrossedProduct.ext (e.injective φ₂.hsrc)
        have hb₁ : a₁ = b₂ := CrossedProduct.ext (e.injective φ₂.htgt)
        subst ha₁ hb₁
        have hu₂ : u₂ = 𝟙 a₁.as := by
          have hL := α₂.hL; rw [← hφ₂, crossedSquareCatFrameHom_oneCell] at hL
          simp only [eqToHom_refl] at hL
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hL.symm
        have hv₂ : v₂ = 𝟙 a₁.as := by
          have hR := α₂.hR; rw [← hφ₂, crossedSquareCatFrameHom_oneCell] at hR
          simp only [eqToHom_refl] at hR
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hR.symm
        subst hu₂ hv₂
        have hγ₂ex : ∃ ψ : (⟨e a₁.as, e a₁.as, N₁⟩ : OneCell B) ⟶ ⟨e a₁.as, e c₂.as, N₂⟩,
            (oneCellToCrossed e Φ).map ψ = γ₂.val :=
          oneCellToCrossed_exists_of_leftFrame e γ₂.val rfl (by rw [γ₂.hL]; simp; rfl)
        rcases hγ₂ex with ⟨ψ₂, hψ₂⟩
        have hc₁ : a₁ = c₂ := CrossedProduct.ext (e.injective ψ₂.htgt)
        subst hc₁
        have hw₂ : w₂ = 𝟙 a₁.as := by
          have hR := γ₂.hR; rw [← hψ₂, crossedSquareCatFrameHom_oneCell] at hR
          simp only [eqToHom_refl] at hR
          exact eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hR.symm
        subst hw₂
        apply SqCell.ext
        have hvα : (vCompCell α₁ α₂).val =
            (oneCellToCrossed e Φ).map φ₁Up ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (u₁ ≫ 𝟙 a₁.as) 1) ≫
              (oneCellToCrossed e Φ).map (φ₁Down ≫ φ₂) := by
          rw [vCompCell_val, hα₁, ← hφ₂, Functor.map_comp]; simp [Category.assoc]
        have hvγ : (vCompCell γ₁ γ₂).val =
            (oneCellToCrossed e Φ).map ψ₁Up ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (u₁ ≫ 𝟙 a₁.as) 1) ≫
              (oneCellToCrossed e Φ).map (ψ₁Down ≫ ψ₂) := by
          rw [vCompCell_val, hγ₁, ← hψ₂, Functor.map_comp]; simp [Category.assoc]
        rw [hCompCell_val_of_canon (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ _ _ hvα hvγ]
        change _ = (hCompCell α₁ γ₁).val ≫ (hCompCell α₂ γ₂).val
        rw [hCompCell_val_of_canon α₁ γ₁ φ₁Up φ₁Down ψ₁Up ψ₁Down hα₁ hγ₁,
          hCompCell_val_of_oneCell α₂ γ₂ φ₂ ψ₂ hφ₂ hψ₂, hCompCanon_def, hCompCanon_def]
        simp only [Category.comp_id, Category.assoc]; congr 2
        rw [← Functor.map_comp, hCompTwoCell_comp, Category.assoc]
      · obtain ⟨hab₂, ha'b₂, hv₂u₂, φ₂Up, φ₂Down, hα₂canon⟩ := exists_canon_of_not_oneCell α₂ hP₂
        cases hab₂; subst ha'b₂; cases hv₂u₂
        have hnotγ₂ : ¬ ∃ ψ : (⟨e a₁.as, e a₁.as, N₁⟩ : OneCell B) ⟶ ⟨e a₂.as, e c₂.as, N₂⟩,
            (oneCellToCrossed e Φ).map ψ = γ₂.val := by
          rintro ⟨ψ, hψ⟩
          have ha : a₁ = a₂ := CrossedProduct.ext (e.injective ψ.hsrc)
          subst ha
          have hu₂ : u₂ = 𝟙 a₁.as := by
            have hL := γ₂.hL; rw [← hψ, crossedSquareCatFrameHom_oneCell] at hL
            simp only [eqToHom_refl] at hL
            exact eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hL.symm
          subst hu₂
          exact hP₂ (oneCellToCrossed_exists_of_leftFrame e α₂.val rfl (by rw [α₂.hL]; simp; rfl))
        obtain ⟨hbc₂, hb'c₂, hvw₂, ψ₂Up, ψ₂Down, hγ₂canon⟩ := exists_canon_of_not_oneCell γ₂ hnotγ₂
        cases hbc₂; subst hb'c₂; cases hvw₂
        have hα₂ := eq_of_heq hα₂canon; have hγ₂ := eq_of_heq hγ₂canon
        apply SqCell.ext
        have hslide_gen : ∀ (ζ : PiTwo B (e a₁.as)),
            (oneCellToCrossed e Φ).map (piTwoToTwoCell ζ) ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) =
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) ≫
                (oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ ζ)) := by
          intro ζ
          have hs := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToCrossed e Φ)
            (⟨rfl, Φ.map u₂ ζ⟩ : (⟨a₂.as⟩ : PiTwoUnion V B e) ⟶ ⟨a₂.as⟩)
          have hs₁ := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToCrossed e Φ)
            (⟨rfl, ζ⟩ : (⟨a₁.as⟩ : PiTwoUnion V B e) ⟶ ⟨a₁.as⟩)
          simp only [Functor.comp_map, piTwoUnionToOneCell_map_rfl,
            piTwoUnionToGrothendieck_map, eqToHom_refl] at hs hs₁
          have hsl := congrArg (grothendieckToCrossed e Φ).map
            (piTwoGrothendieck_slide_down (Φ := Φ) u₂ ζ)
          simp only [Functor.map_comp] at hsl
          exact (congrArg (· ≫ _) hs₁).trans (hsl.trans (congrArg (_ ≫ ·) hs.symm))
        let θ₁ : PiTwo B (e a₁.as) := ⟨(φ₁Down ≫ φ₂Up).hom⟩
        let η₁ : PiTwo B (e a₁.as) := ⟨(ψ₁Down ≫ ψ₂Up).hom⟩
        have hθ₁ : φ₁Down ≫ φ₂Up = piTwoToTwoCell θ₁ := by ext; rfl
        have hη₁ : ψ₁Down ≫ ψ₂Up = piTwoToTwoCell η₁ := by ext; rfl
        have hslideα : (oneCellToCrossed e Φ).map (φ₁Down ≫ φ₂Up) ≫
            (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) =
            (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) ≫
              (oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ θ₁)) := by
          rw [hθ₁]; exact hslide_gen θ₁
        have hslideγ : (oneCellToCrossed e Φ).map (ψ₁Down ≫ ψ₂Up) ≫
            (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) =
            (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) ≫
              (oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ η₁)) := by
          rw [hη₁]; exact hslide_gen η₁
        have hmk_comp : PiTwoGrothendieck.mkHom (Φ := Φ) u₁ 1 ≫
            PiTwoGrothendieck.mkHom u₂ 1 = PiTwoGrothendieck.mkHom (u₁ ≫ u₂) 1 := by
          rw [PiTwoGrothendieck.comp_eq, map_one, mul_one]
        have hvα : (vCompCell α₁ α₂).val =
            (oneCellToCrossed e Φ).map φ₁Up ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (u₁ ≫ u₂) 1) ≫
              (oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ θ₁) ≫ φ₂Down) := by
          rw [vCompCell_val, hα₁, hα₂]
          calc ((oneCellToCrossed e Φ).map φ₁Up ≫
                (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                (oneCellToCrossed e Φ).map φ₁Down) ≫
                ((oneCellToCrossed e Φ).map φ₂Up ≫
                (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) ≫
                (oneCellToCrossed e Φ).map φ₂Down)
              = (oneCellToCrossed e Φ).map φ₁Up ≫
                  (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                  ((oneCellToCrossed e Φ).map (φ₁Down ≫ φ₂Up) ≫
                  (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1)) ≫
                  (oneCellToCrossed e Φ).map φ₂Down := by
                  rw [Functor.map_comp]; simp [Category.assoc]
            _ = (oneCellToCrossed e Φ).map φ₁Up ≫
                  ((grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                  (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1)) ≫
                  ((oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ θ₁)) ≫
                  (oneCellToCrossed e Φ).map φ₂Down) := by
                  rw [hslideα]; simp [Category.assoc]
            _ = _ := by
                  rw [← Functor.map_comp, hmk_comp, Functor.map_comp]
        have hvγ : (vCompCell γ₁ γ₂).val =
            (oneCellToCrossed e Φ).map ψ₁Up ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (u₁ ≫ u₂) 1) ≫
              (oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ η₁) ≫ ψ₂Down) := by
          rw [vCompCell_val, hγ₁, hγ₂]
          calc ((oneCellToCrossed e Φ).map ψ₁Up ≫
                (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                (oneCellToCrossed e Φ).map ψ₁Down) ≫
                ((oneCellToCrossed e Φ).map ψ₂Up ≫
                (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) ≫
                (oneCellToCrossed e Φ).map ψ₂Down)
              = (oneCellToCrossed e Φ).map ψ₁Up ≫
                  (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                  ((oneCellToCrossed e Φ).map (ψ₁Down ≫ ψ₂Up) ≫
                  (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1)) ≫
                  (oneCellToCrossed e Φ).map ψ₂Down := by
                  rw [Functor.map_comp]; simp [Category.assoc]
            _ = (oneCellToCrossed e Φ).map ψ₁Up ≫
                  ((grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                  (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1)) ≫
                  ((oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ η₁)) ≫
                  (oneCellToCrossed e Φ).map ψ₂Down) := by
                  rw [hslideγ]; simp [Category.assoc]
            _ = _ := by
                  rw [← Functor.map_comp, hmk_comp, Functor.map_comp]
        rw [hCompCell_val_of_canon (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ _ _ hvα hvγ]
        change _ = (hCompCell α₁ γ₁).val ≫ (hCompCell α₂ γ₂).val
        rw [hCompCell_val_of_canon α₁ γ₁ φ₁Up φ₁Down ψ₁Up ψ₁Down hα₁ hγ₁,
          hCompCell_val_of_canon α₂ γ₂ φ₂Up φ₂Down ψ₂Up ψ₂Down hα₂ hγ₂,
          hCompCanon_def, hCompCanon_def, hCompCanon_def]
        let ξ₁ : PiTwo B (e a₁.as) :=
          ⟨(unitMulInv (e a₁.as) ≫ hCompTwoCell (φ₁Down ≫ φ₂Up) (ψ₁Down ≫ ψ₂Up) ≫
            unitMulHom (e a₁.as)).hom⟩
        have hξ₁ : unitMulInv (e a₁.as) ≫ hCompTwoCell (φ₁Down ≫ φ₂Up) (ψ₁Down ≫ ψ₂Up) ≫
            unitMulHom (e a₁.as) = piTwoToTwoCell ξ₁ := by ext; rfl
        have hslideξ := hslide_gen ξ₁
        have hξ_eq : Φ.map u₂ ξ₁ = Φ.map u₂ θ₁ * Φ.map u₂ η₁ := by
          rw [← map_mul]; congr 1; apply piTwoToTwoCell_injective
          rw [piTwoToTwoCell_mul, ← hξ₁, hθ₁, hη₁,
            unitMulHom_hCompTwoCell_left (piTwoToTwoCell θ₁) (piTwoToTwoCell η₁),
            ← Category.assoc, conj_hCompTwoCell_piTwo_left]
        have hmid_one : (unitMulInv (e a₁.as) ≫ hCompTwoCell φ₁Down ψ₁Down) ≫
            (hCompTwoCell φ₂Up ψ₂Up ≫ unitMulHom (e a₁.as)) = piTwoToTwoCell ξ₁ := by
          rw [← hξ₁, hCompTwoCell_comp]; simp [Category.assoc]
        have hbot_one : unitMulInv (e a₂.as) ≫
            hCompTwoCell (piTwoToTwoCell (Φ.map u₂ θ₁) ≫ φ₂Down)
              (piTwoToTwoCell (Φ.map u₂ η₁) ≫ ψ₂Down) =
            piTwoToTwoCell (Φ.map u₂ ξ₁) ≫
              (unitMulInv (e a₂.as) ≫ hCompTwoCell φ₂Down ψ₂Down) := by
          rw [hξ_eq, piTwoToTwoCell_mul, hCompTwoCell_comp]
          have hfac : hCompTwoCell (piTwoToTwoCell (Φ.map u₂ θ₁))
              (piTwoToTwoCell (Φ.map u₂ η₁)) =
              hCompTwoCell (piTwoToTwoCell (Φ.map u₂ θ₁))
                  (𝟙 (⟨e a₂.as, e a₂.as, 𝟙 (e a₂.as)⟩ : OneCell B)) ≫
                hCompTwoCell (𝟙 (⟨e a₂.as, e a₂.as, 𝟙 (e a₂.as)⟩ : OneCell B))
                  (piTwoToTwoCell (Φ.map u₂ η₁)) := by
            ext; simp [hCompTwoCell_hom]
          calc unitMulInv (e a₂.as) ≫
                hCompTwoCell (piTwoToTwoCell (Φ.map u₂ θ₁)) (piTwoToTwoCell (Φ.map u₂ η₁)) ≫
                hCompTwoCell φ₂Down ψ₂Down
              = unitMulInv (e a₂.as) ≫
                  (hCompTwoCell (piTwoToTwoCell (Φ.map u₂ θ₁)) (𝟙 _) ≫
                  (unitMulHom (e a₂.as) ≫ unitMulInv (e a₂.as)) ≫
                  hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map u₂ η₁)) ≫
                  (unitMulHom (e a₂.as) ≫ unitMulInv (e a₂.as))) ≫
                  hCompTwoCell φ₂Down ψ₂Down := by
                  rw [hfac]; simp [Category.assoc]
            _ = (unitMulInv (e a₂.as) ≫
                  hCompTwoCell (piTwoToTwoCell (Φ.map u₂ θ₁)) (𝟙 _) ≫
                  unitMulHom (e a₂.as)) ≫
                  (unitMulInv (e a₂.as) ≫
                  hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map u₂ η₁)) ≫
                  unitMulHom (e a₂.as)) ≫
                  (unitMulInv (e a₂.as) ≫ hCompTwoCell φ₂Down ψ₂Down) := by
                  simp only [Category.assoc]
            _ = _ := by
                  rw [conj_hCompTwoCell_piTwo_left, conj_hCompTwoCell_piTwo_right]
                  simp [Category.assoc]
        calc (oneCellToCrossed e Φ).map (hCompTwoCell φ₁Up ψ₁Up ≫ unitMulHom (e a₀.as)) ≫
              (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (u₁ ≫ u₂) 1) ≫
              (oneCellToCrossed e Φ).map
                (unitMulInv (e a₂.as) ≫
                  hCompTwoCell (piTwoToTwoCell (Φ.map u₂ θ₁) ≫ φ₂Down)
                    (piTwoToTwoCell (Φ.map u₂ η₁) ≫ ψ₂Down))
            = (oneCellToCrossed e Φ).map (hCompTwoCell φ₁Up ψ₁Up ≫ unitMulHom (e a₀.as)) ≫
                (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                ((grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1) ≫
                (oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map u₂ ξ₁))) ≫
                (oneCellToCrossed e Φ).map (unitMulInv (e a₂.as) ≫ hCompTwoCell φ₂Down ψ₂Down) := by
                rw [hbot_one, ← hmk_comp, Functor.map_comp, Functor.map_comp]
                simp [Category.assoc]
          _ = (oneCellToCrossed e Φ).map (hCompTwoCell φ₁Up ψ₁Up ≫ unitMulHom (e a₀.as)) ≫
                (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₁ 1) ≫
                ((oneCellToCrossed e Φ).map (piTwoToTwoCell ξ₁) ≫
                (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₂ 1)) ≫
                (oneCellToCrossed e Φ).map (unitMulInv (e a₂.as) ≫ hCompTwoCell φ₂Down ψ₂Down) := by
                rw [hslideξ]
          _ = _ := by rw [← hmid_one, Functor.map_comp]; simp [Category.assoc]

/-- Strict double category structure on `CrossedProduct V B e Φ` ($B \rtimes_\Phi B^*$). -/
@[implicit_reducible]
noncomputable instance instStrictDoubleCategory :
    StrictDoubleCategory.{max u₁ u₂ v₁ v₂ w, v₁, v₂} (CrossedProduct V B e Φ) where
  Pro a b := e a.as ⟶ e b.as
  hId a := 𝟙 (e a.as)
  hComp M N := M ≫ N
  hId_hComp M := Strict.id_comp M
  hComp_hId M := Strict.comp_id M
  hComp_assoc M N P := Strict.assoc M N P
  Sq := SqCell (e := e) (Φ := Φ)
  vIdSq := vIdCell
  vCompSq := vCompCell
  vIdSq_vCompSq α := sqCell_heq rfl (Category.id_comp _) (Category.id_comp _) rfl
    (heq_of_eq (Category.id_comp α.val))
  vCompSq_vIdSq α := sqCell_heq rfl (Category.comp_id _) (Category.comp_id _) rfl
    (heq_of_eq (Category.comp_id α.val))
  vCompSq_assoc α β γ := sqCell_heq rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl
    (heq_of_eq (Category.assoc α.val β.val γ.val))
  hIdSq {_ _} u := ofHId (e := e) (Φ := Φ) u
  hIdSq_id a := SqCell.ext (by
    change (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (𝟙 a.as) 1) = _
    rw [← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id]; rfl)
  hIdSq_comp {a a' a''} u u' := SqCell.ext (by
    let u₀ : a.as ⟶ a'.as := u
    let u₀' : a'.as ⟶ a''.as := u'
    change (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (u₀ ≫ u₀') 1) =
      (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₀ 1) ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₀' 1)
    rw [← Functor.map_comp, PiTwoGrothendieck.comp_eq, map_one, mul_one])
  hCompSq := hCompCell
  hIdSq_hCompSq α := hId_hCompCell_left α
  hCompSq_hIdSq α := hCompCell_right_id α
  hCompSq_assoc α β γ := hCompCell_assoc α β γ
  hCompSq_vIdSq {a b c} M N := SqCell.ext (by
    have hM : (oneCellToCrossed e Φ).map (𝟙 (⟨e a.as, e b.as, M⟩ : OneCell B)) =
        (vIdCell M).val := CategoryTheory.Functor.map_id (oneCellToCrossed e Φ) _
    have hN : (oneCellToCrossed e Φ).map (𝟙 (⟨e b.as, e c.as, N⟩ : OneCell B)) =
        (vIdCell N).val := CategoryTheory.Functor.map_id (oneCellToCrossed e Φ) _
    exact (hCompCell_val_of_oneCell (vIdCell M) (vIdCell N) (𝟙 _) (𝟙 _) hM hN).trans
      ((congrArg (oneCellToCrossed e Φ).map (hCompTwoCell_id M N)).trans
        (CategoryTheory.Functor.map_id (oneCellToCrossed e Φ) _)))
  interchange α₁ α₂ γ₁ γ₂ := hCompCell_interchange α₁ α₂ γ₁ γ₂

/-- Extract the underlying 2-cell in `B` from a globular horizontal square in
`CrossedProduct V B e Φ`. -/
noncomputable def globularToTwoCell {a b : CrossedProduct V B e Φ}
    {M M' : e a.as ⟶ e b.as} (α : GlobularHorSq (D := CrossedProduct V B e Φ) M M') :
    M ⟶ M' := by
  classical
  have hex : ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e b.as, M'⟩,
      (oneCellToCrossed e Φ).map φ = α.val :=
    oneCellToCrossed_exists_of_leftFrame e α.val rfl (by
      rw [α.hL]
      change eqToHom (e.symm_apply_apply a.as) ≫ 𝟙 a.as ≫
        eqToHom (e.symm_apply_apply a.as).symm = eqToHom rfl
      simp)
  exact eqToHom (by
    have h := Classical.choose hex
    have hs := h.hsrc; have ht := h.htgt
    have : (⟨e a.as, e b.as, M⟩ : OneCell B).src = (⟨e a.as, e b.as, M'⟩ : OneCell B).src := hs
    rfl) ≫ (Classical.choose hex).hom

lemma ofGlobular2Cell_globularToTwoCell {a b : CrossedProduct V B e Φ}
    {M M' : e a.as ⟶ e b.as} (α : GlobularHorSq (D := CrossedProduct V B e Φ) M M') :
    ofGlobular2Cell (globularToTwoCell α) = α := by
  classical
  have hex : ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e b.as, M'⟩,
      (oneCellToCrossed e Φ).map φ = α.val :=
    oneCellToCrossed_exists_of_leftFrame e α.val rfl (by
      rw [α.hL]
      change eqToHom (e.symm_apply_apply a.as) ≫ 𝟙 a.as ≫
        eqToHom (e.symm_apply_apply a.as).symm = eqToHom rfl
      simp)
  apply SqCell.ext
  change (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (globularToTwoCell α)) = α.val
  dsimp only [globularToTwoCell]
  have htwo : TwoCellHom.ofHom (eqToHom rfl ≫ (Classical.choose hex).hom) =
      Classical.choose hex := by ext; simp
  rw [htwo, Classical.choose_spec hex]

lemma globularToTwoCell_ofGlobular2Cell {a b : CrossedProduct V B e Φ}
    {M M' : e a.as ⟶ e b.as} (η : M ⟶ M') :
    globularToTwoCell (ofGlobular2Cell (e := e) (Φ := Φ) η) = η := by
  classical
  have hex : ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e b.as, M'⟩,
      (oneCellToCrossed e Φ).map φ = (ofGlobular2Cell (e := e) (Φ := Φ) η).val :=
    ⟨TwoCellHom.ofHom η, rfl⟩
  have hch : Classical.choose hex = TwoCellHom.ofHom η :=
    (oneCellToCrossed e Φ).map_injective (Classical.choose_spec hex)
  dsimp only [globularToTwoCell]
  rw [hch]; simp

private lemma val_heq_of_sq_heq {a b a' b' : CrossedProduct V B e Φ}
    {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α : Sq M₁ u₁ v₁ M₁'} {β : Sq M₂ u₂ v₂ M₂'} (h : HEq α β) :
    HEq α.val β.val := by
  subst hM hu hv hM'; cases h; rfl

/-- Canonical isomorphism `HorBicat (CrossedProduct V B e Φ) ⟶ B`. -/
@[simps! obj map map₂]
noncomputable def toHor : StrictPseudofunctor (HorBicat (CrossedProduct V B e Φ)) B :=
  StrictPseudofunctor.mk''
    { obj := fun a ↦ e a.as.as
      map := fun M ↦ HorBicat.toPro M
      map₂ := fun α ↦ globularToTwoCell (HorBicat.toSq α)
      map₂_id := fun {a b} M ↦ by
        let M₀ : e a.as.as ⟶ e b.as.as := HorBicat.toPro M
        have h : HorBicat.toSq (𝟙 M) = ofGlobular2Cell (𝟙 M₀) := by
          apply SqCell.ext
          change 𝟙 _ = (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (𝟙 M₀))
          rw [TwoCellHom.ofHom_id, CategoryTheory.Functor.map_id]
        exact (congrArg globularToTwoCell h).trans (globularToTwoCell_ofGlobular2Cell (𝟙 M₀))
      map₂_comp := fun {a b f g k} α β ↦ by
        let f₀ : e a.as.as ⟶ e b.as.as := HorBicat.toPro f
        let g₀ : e a.as.as ⟶ e b.as.as := HorBicat.toPro g
        let k₀ : e a.as.as ⟶ e b.as.as := HorBicat.toPro k
        let α₀ : f₀ ⟶ g₀ := globularToTwoCell (HorBicat.toSq α)
        let β₀ : g₀ ⟶ k₀ := globularToTwoCell (HorBicat.toSq β)
        have hcomp : HorBicat.toSq (α ≫ β) = ofGlobular2Cell (α₀ ≫ β₀) := by
          rw [HorBicat.toSq_comp]
          have h1 : ofGlobular2Cell α₀ = HorBicat.toSq α :=
            ofGlobular2Cell_globularToTwoCell (HorBicat.toSq α)
          have h2 : ofGlobular2Cell β₀ = HorBicat.toSq β :=
            ofGlobular2Cell_globularToTwoCell (HorBicat.toSq β)
          have hv := vCompGlobular_heq (HorBicat.toSq α) (HorBicat.toSq β)
          apply SqCell.ext
          have hv' : (vCompGlobular (HorBicat.toSq α) (HorBicat.toSq β)).val =
              (HorBicat.toSq α).val ≫ (HorBicat.toSq β).val :=
            eq_of_heq (val_heq_of_sq_heq rfl (Category.id_comp _).symm
              (Category.id_comp _).symm rfl hv)
          rw [hv', ← h1, ← h2]
          change (oneCellToCrossed e Φ).map (TwoCellHom.ofHom α₀) ≫
              (oneCellToCrossed e Φ).map (TwoCellHom.ofHom β₀) =
            (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (α₀ ≫ β₀))
          rw [← Functor.map_comp, TwoCellHom.ofHom_comp]
        exact (congrArg globularToTwoCell hcomp).trans (globularToTwoCell_ofGlobular2Cell (α₀ ≫ β₀))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun {a b c} M {N N'} η ↦ by
        rw [HorBicat.toSq_whiskerLeft]
        let M₀ : e a.as.as ⟶ e b.as.as := HorBicat.toPro M
        let N₀ : e b.as.as ⟶ e c.as.as := HorBicat.toPro N
        let N₀' : e b.as.as ⟶ e c.as.as := HorBicat.toPro N'
        let η₀ : N₀ ⟶ N₀' := globularToTwoCell (HorBicat.toSq η)
        have h1 : ofGlobular2Cell η₀ = HorBicat.toSq η :=
          ofGlobular2Cell_globularToTwoCell (HorBicat.toSq η)
        have h : hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq η) =
            ofGlobular2Cell (M₀ ◁ η₀) := by
          apply SqCell.ext
          change (hCompCell (vIdCell M₀) (HorBicat.toSq η)).val =
            (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (M₀ ◁ η₀))
          have hM : (oneCellToCrossed e Φ).map (𝟙 _) = (vIdCell M₀).val :=
            CategoryTheory.Functor.map_id (oneCellToCrossed e Φ) _
          rw [hCompCell_val_of_oneCell (vIdCell M₀) (HorBicat.toSq η)
            (𝟙 _) (TwoCellHom.ofHom η₀) hM (congrArg SqCell.val h1)]
          congr 1; apply TwoCellHom.ext_mk
          change (𝟙 M₀ ▷ N₀) ≫ (M₀ ◁ η₀) = M₀ ◁ η₀
          rw [id_whiskerRight, Category.id_comp]
        have hres : globularToTwoCell (hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq η)) =
            M₀ ◁ η₀ :=
          (congrArg globularToTwoCell h).trans (globularToTwoCell_ofGlobular2Cell (M₀ ◁ η₀))
        change globularToTwoCell (hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq η)) =
          eqToHom (rfl : M₀ ≫ N₀ = M₀ ≫ N₀) ≫ (M₀ ◁ η₀) ≫ eqToHom (rfl : M₀ ≫ N₀' = M₀ ≫ N₀')
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hres
      map₂_whisker_right := fun {a b c} {M M'} η N ↦ by
        rw [HorBicat.toSq_whiskerRight]
        let M₀ : e a.as.as ⟶ e b.as.as := HorBicat.toPro M
        let M₀' : e a.as.as ⟶ e b.as.as := HorBicat.toPro M'
        let N₀ : e b.as.as ⟶ e c.as.as := HorBicat.toPro N
        let η₀ : M₀ ⟶ M₀' := globularToTwoCell (HorBicat.toSq η)
        have h1 : ofGlobular2Cell η₀ = HorBicat.toSq η :=
          ofGlobular2Cell_globularToTwoCell (HorBicat.toSq η)
        have h : hCompSq (HorBicat.toSq η) (vIdSq (HorBicat.toPro N)) =
            ofGlobular2Cell (η₀ ▷ N₀) := by
          apply SqCell.ext
          change (hCompCell (HorBicat.toSq η) (vIdCell N₀)).val =
            (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (η₀ ▷ N₀))
          have hN : (oneCellToCrossed e Φ).map (𝟙 _) = (vIdCell N₀).val :=
            CategoryTheory.Functor.map_id (oneCellToCrossed e Φ) _
          rw [hCompCell_val_of_oneCell (HorBicat.toSq η) (vIdCell N₀)
            (TwoCellHom.ofHom η₀) (𝟙 _) (congrArg SqCell.val h1) hN]
          congr 1; apply TwoCellHom.ext_mk
          change (η₀ ▷ N₀) ≫ (M₀' ◁ 𝟙 N₀) = η₀ ▷ N₀
          rw [whiskerLeft_id, Category.comp_id]
        have hres : globularToTwoCell (hCompSq (HorBicat.toSq η) (vIdSq (HorBicat.toPro N))) =
            η₀ ▷ N₀ :=
          (congrArg globularToTwoCell h).trans (globularToTwoCell_ofGlobular2Cell (η₀ ▷ N₀))
        change globularToTwoCell (hCompSq (HorBicat.toSq η) (vIdSq (HorBicat.toPro N))) =
          eqToHom (rfl : M₀ ≫ N₀ = M₀ ≫ N₀) ≫ (η₀ ▷ N₀) ≫ eqToHom (rfl : M₀' ≫ N₀ = M₀' ≫ N₀)
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact hres }

end DoubleCategory

section Transport

section CastHelpers

variable {B : Type u₂} [Bicategory.{w, v₂} B]

/-- Transport a 1-cell along endpoint equalities. -/
def cast1 {a a' b b' : B} : a' = a → b' = b → (a ⟶ b) → (a' ⟶ b')
  | rfl, rfl, f => f

/-- Transport a 2-cell along endpoint equalities. -/
def cast2 {a a' b b' : B} :
    ∀ (ha : a' = a) (hb : b' = b) {f g : a ⟶ b}, (f ⟶ g) → (cast1 ha hb f ⟶ cast1 ha hb g)
  | rfl, rfl, _, _, η => η

lemma cast1_id {a a' : B} (ha : a' = a) :
    cast1 ha ha (𝟙 a) = 𝟙 a' := by subst ha; rfl

lemma cast1_comp {a a' b b' c c' : B} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (f : a ⟶ b) (g : b ⟶ c) :
    cast1 ha hc (f ≫ g) = cast1 ha hb f ≫ cast1 hb hc g := by subst ha hb hc; rfl

lemma cast2_id {a a' b b' : B} (ha : a' = a) (hb : b' = b) (f : a ⟶ b) :
    cast2 ha hb (𝟙 f) = 𝟙 (cast1 ha hb f) := by subst ha hb; rfl

lemma cast2_comp {a a' b b' : B} (ha : a' = a) (hb : b' = b)
    {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cast2 ha hb (η ≫ θ) = cast2 ha hb η ≫ cast2 ha hb θ := by subst ha hb; rfl

lemma cast2_whiskerLeft {a a' b b' c c' : B} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    cast2 ha hc (f ◁ η) =
      eqToHom (cast1_comp ha hb hc f g) ≫
        (cast1 ha hb f ◁ cast2 hb hc η) ≫
        eqToHom (cast1_comp ha hb hc f g').symm := by
  subst ha hb hc
  change f ◁ η = eqToHom (rfl : f ≫ g = f ≫ g) ≫ (f ◁ η) ≫ eqToHom (rfl : f ≫ g' = f ≫ g')
  simp

lemma cast2_whiskerRight {a a' b b' c c' : B} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    cast2 ha hc (η ▷ g) =
      eqToHom (cast1_comp ha hb hc f g) ≫
        (cast2 ha hb η ▷ cast1 hb hc g) ≫
        eqToHom (cast1_comp ha hb hc f' g).symm := by
  subst ha hb hc
  change η ▷ g = eqToHom (rfl : f ≫ g = f ≫ g) ≫ (η ▷ g) ≫ eqToHom (rfl : f' ≫ g = f' ≫ g)
  simp

lemma cast1_heq {a a' b b' : B} (ha : a' = a) (hb : b' = b) (f : a ⟶ b) :
    HEq (cast1 ha hb f) f := by subst ha hb; rfl

lemma cast2_heq {a a' b b' : B} (ha : a' = a) (hb : b' = b) {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (cast2 ha hb η) η := by subst ha hb; rfl

end CastHelpers

section EquivHelpers

variable {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}

/-- Transport a 1-cell in `B` to `e (e.symm _)`. -/
abbrev transport1 {a b : B} (f : a ⟶ b) : e (e.symm a) ⟶ e (e.symm b) :=
  cast1 (e.apply_symm_apply a) (e.apply_symm_apply b) f

/-- Transport a 2-cell in `B` to `e (e.symm _)`. -/
abbrev transport2 {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    transport1 (e := e) f ⟶ transport1 (e := e) g :=
  cast2 (e.apply_symm_apply a) (e.apply_symm_apply b) η

lemma transport1_id (a : B) :
    transport1 (e := e) (𝟙 a) = 𝟙 (e (e.symm a)) :=
  cast1_id (e.apply_symm_apply a)

lemma transport1_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    transport1 (e := e) (f ≫ g) = transport1 (e := e) f ≫ transport1 (e := e) g :=
  cast1_comp (e.apply_symm_apply a) (e.apply_symm_apply b) (e.apply_symm_apply c) f g

lemma transport2_id {a b : B} (f : a ⟶ b) :
    transport2 (e := e) (𝟙 f) = 𝟙 (transport1 (e := e) f) :=
  cast2_id (e.apply_symm_apply a) (e.apply_symm_apply b) f

lemma transport2_comp {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    transport2 (e := e) (η ≫ θ) = transport2 (e := e) η ≫ transport2 (e := e) θ :=
  cast2_comp (e.apply_symm_apply a) (e.apply_symm_apply b) η θ

lemma transport2_whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    transport2 (e := e) (f ◁ η) =
      eqToHom (transport1_comp (e := e) f g) ≫
        (transport1 (e := e) f ◁ transport2 (e := e) η) ≫
        eqToHom (transport1_comp (e := e) f g').symm :=
  cast2_whiskerLeft (e.apply_symm_apply a) (e.apply_symm_apply b) (e.apply_symm_apply c) f η

lemma transport2_whiskerRight {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    transport2 (e := e) (η ▷ g) =
      eqToHom (transport1_comp (e := e) f g) ≫
        (transport2 (e := e) η ▷ transport1 (e := e) g) ≫
        eqToHom (transport1_comp (e := e) f' g).symm :=
  cast2_whiskerRight (e.apply_symm_apply a) (e.apply_symm_apply b) (e.apply_symm_apply c) η g

lemma transport1_heq {a b : B} (f : a ⟶ b) :
    HEq (transport1 (e := e) f) f :=
  cast1_heq (e.apply_symm_apply a) (e.apply_symm_apply b) f

lemma transport2_heq {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (transport2 (e := e) η) η :=
  cast2_heq (e.apply_symm_apply a) (e.apply_symm_apply b) η

end EquivHelpers

end Transport

section DoubleCategory

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Φ : PiTwoIndexing V B e}

private lemma toSq_eqToHom_conj {x y : HorBicat (CrossedProduct V B e Φ)}
    {M₁ M₂ M₃ M₄ : x ⟶ y} (p : M₁ = M₂) (q : M₃ = M₄) (θ : M₂ ⟶ M₃) :
    HEq (HorBicat.toSq (eqToHom p ≫ θ ≫ eqToHom q)) (HorBicat.toSq θ) := by
  subst p q; simp

private lemma ofGlobular2Cell_eqToHom_conj {a b : CrossedProduct V B e Φ}
    {M₁ M₂ M₃ M₄ : e a.as ⟶ e b.as} (p : M₁ = M₂) (q : M₃ = M₄) (θ : M₂ ⟶ M₃) :
    HEq (ofGlobular2Cell (e := e) (Φ := Φ) (a := a) (b := b) (eqToHom p ≫ θ ≫ eqToHom q))
      (ofGlobular2Cell (e := e) (Φ := Φ) (a := a) (b := b) θ) := by
  subst p q; simp

/-- Canonical inverse isomorphism `B ⟶ HorBicat (CrossedProduct V B e Φ)`. -/
@[simps! obj map map₂]
noncomputable def ofHor : StrictPseudofunctor B (HorBicat (CrossedProduct V B e Φ)) :=
  StrictPseudofunctor.mk''
    { obj := fun b ↦ HorBicat.mk (CrossedProduct.mk (e.symm b))
      map := fun {a b} f ↦ HorBicat.ofPro (D := CrossedProduct V B e Φ)
        (a := mk (e.symm a)) (b := mk (e.symm b)) (transport1 (e := e) f)
      map₂ := fun {a b f g} η ↦
        (ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm b))
          (transport2 (e := e) η) :
          GlobularHorSq (D := CrossedProduct V B e Φ) (a := mk (e.symm a)) (b := mk (e.symm b))
            (transport1 (e := e) f) (transport1 (e := e) g))
      map₂_id := fun {a b} f ↦ by
        apply SqCell.ext
        change (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (transport2 (e := e) (𝟙 f))) = 𝟙 _
        rw [transport2_id, TwoCellHom.ofHom_id, CategoryTheory.Functor.map_id]
      map₂_comp := fun {a b f g h} η θ ↦ by
        symm
        let α : HorBicat.ofPro (D := CrossedProduct V B e Φ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (transport1 (e := e) f) ⟶
            HorBicat.ofPro (D := CrossedProduct V B e Φ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (transport1 (e := e) g) :=
          ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm b))
            (transport2 (e := e) η)
        let β : HorBicat.ofPro (D := CrossedProduct V B e Φ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (transport1 (e := e) g) ⟶
            HorBicat.ofPro (D := CrossedProduct V B e Φ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (transport1 (e := e) h) :=
          ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm b))
            (transport2 (e := e) θ)
        have hc := HorBicat.toSq_comp α β
        change HorBicat.toSq (α ≫ β) = _
        rw [hc]
        apply SqCell.ext
        have hv : (vCompGlobular (HorBicat.toSq α) (HorBicat.toSq β)).val =
            (HorBicat.toSq α).val ≫ (HorBicat.toSq β).val :=
          eq_of_heq (val_heq_of_sq_heq rfl (Category.id_comp _).symm
            (Category.id_comp _).symm rfl (vCompGlobular_heq _ _))
        rw [hv]
        change (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (transport2 (e := e) η)) ≫
            (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (transport2 (e := e) θ)) =
          (oneCellToCrossed e Φ).map (TwoCellHom.ofHom (transport2 (e := e) (η ≫ θ)))
        rw [← Functor.map_comp, TwoCellHom.ofHom_comp, transport2_comp]
      map_id := fun a ↦
        congrArg (HorBicat.ofPro (D := CrossedProduct V B e Φ)
          (a := mk (e.symm a)) (b := mk (e.symm a))) (transport1_id (e := e) a)
      map_comp := fun {a b c} f g ↦
        congrArg (HorBicat.ofPro (D := CrossedProduct V B e Φ)
          (a := mk (e.symm a)) (b := mk (e.symm c))) (transport1_comp (e := e) f g)
      map₂_whisker_left := fun {a b c} f {g g'} η ↦ by
        symm
        let mkH : ∀ {x y : B}, (e (e.symm x) ⟶ e (e.symm y)) →
            (HorBicat.mk (CrossedProduct.mk (e.symm x) : CrossedProduct V B e Φ) ⟶
              HorBicat.mk (CrossedProduct.mk (e.symm y))) :=
          fun m ↦ HorBicat.ofPro (D := CrossedProduct V B e Φ) m
        let f' := mkH (transport1 (e := e) f)
        let η' : mkH (transport1 (e := e) g) ⟶ mkH (transport1 (e := e) g') :=
          ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm b)) (b := mk (e.symm c))
            (transport2 (e := e) η)
        have hp : mkH (transport1 (e := e) (f ≫ g)) = f' ≫ mkH (transport1 (e := e) g) :=
          congrArg mkH (transport1_comp (e := e) f g)
        have hq : f' ≫ mkH (transport1 (e := e) g') = mkH (transport1 (e := e) (f ≫ g')) :=
          (congrArg mkH (transport1_comp (e := e) f g')).symm
        change HorBicat.toSq (eqToHom hp ≫ (f' ◁ η') ≫ eqToHom hq) =
          ofGlobular2Cell (transport2 (e := e) (f ◁ η))
        have h1 : HEq (HorBicat.toSq (eqToHom hp ≫ (f' ◁ η') ≫ eqToHom hq))
            (HorBicat.toSq (f' ◁ η')) := toSq_eqToHom_conj hp hq (f' ◁ η')
        have h2 : HorBicat.toSq (f' ◁ η') =
            ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (transport1 (e := e) f ◁ transport2 (e := e) η) := by
          rw [HorBicat.toSq_whiskerLeft]
          apply SqCell.ext
          change (hCompCell (vIdCell (transport1 (e := e) f)) (HorBicat.toSq η')).val =
            (oneCellToCrossed e Φ).map
              (TwoCellHom.ofHom (transport1 (e := e) f ◁ transport2 (e := e) η))
          have hf' : (oneCellToCrossed e Φ).map (𝟙 _) =
              (vIdCell (transport1 (e := e) f)).val :=
            CategoryTheory.Functor.map_id (oneCellToCrossed e Φ) _
          rw [hCompCell_val_of_oneCell (vIdCell (transport1 (e := e) f)) (HorBicat.toSq η')
            (𝟙 _) (TwoCellHom.ofHom (transport2 (e := e) η)) hf' rfl]
          congr 1; apply TwoCellHom.ext_mk
          change (𝟙 (transport1 (e := e) f) ▷ transport1 (e := e) g) ≫
            transport1 (e := e) f ◁ transport2 (e := e) η = _; simp
        have h3 : HEq (ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm c))
            (transport2 (e := e) (f ◁ η)))
            (ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (transport1 (e := e) f ◁ transport2 (e := e) η)) := by
          rw [transport2_whiskerLeft]
          exact ofGlobular2Cell_eqToHom_conj _ _ _
        exact eq_of_heq (h1.trans ((heq_of_eq h2).trans h3.symm))
      map₂_whisker_right := fun {a b c} {f f'} η g ↦ by
        symm
        let mkH : ∀ {x y : B}, (e (e.symm x) ⟶ e (e.symm y)) →
            (HorBicat.mk (CrossedProduct.mk (e.symm x) : CrossedProduct V B e Φ) ⟶
              HorBicat.mk (CrossedProduct.mk (e.symm y))) :=
          fun m ↦ HorBicat.ofPro (D := CrossedProduct V B e Φ) m
        let g' := mkH (transport1 (e := e) g)
        let η' : mkH (transport1 (e := e) f) ⟶ mkH (transport1 (e := e) f') :=
          ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm b))
            (transport2 (e := e) η)
        have hp : mkH (transport1 (e := e) (f ≫ g)) = mkH (transport1 (e := e) f) ≫ g' :=
          congrArg mkH (transport1_comp (e := e) f g)
        have hq : mkH (transport1 (e := e) f') ≫ g' = mkH (transport1 (e := e) (f' ≫ g)) :=
          (congrArg mkH (transport1_comp (e := e) f' g)).symm
        change HorBicat.toSq (eqToHom hp ≫ (η' ▷ g') ≫ eqToHom hq) =
          ofGlobular2Cell (transport2 (e := e) (η ▷ g))
        have h1 : HEq (HorBicat.toSq (eqToHom hp ≫ (η' ▷ g') ≫ eqToHom hq))
            (HorBicat.toSq (η' ▷ g')) := toSq_eqToHom_conj hp hq (η' ▷ g')
        have h2 : HorBicat.toSq (η' ▷ g') =
            ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (transport2 (e := e) η ▷ transport1 (e := e) g) := by
          rw [HorBicat.toSq_whiskerRight]
          apply SqCell.ext
          change (hCompCell (HorBicat.toSq η') (vIdCell (transport1 (e := e) g))).val =
            (oneCellToCrossed e Φ).map
              (TwoCellHom.ofHom (transport2 (e := e) η ▷ transport1 (e := e) g))
          have hg' : (oneCellToCrossed e Φ).map (𝟙 _) =
              (vIdCell (transport1 (e := e) g)).val :=
            CategoryTheory.Functor.map_id (oneCellToCrossed e Φ) _
          rw [hCompCell_val_of_oneCell (HorBicat.toSq η') (vIdCell (transport1 (e := e) g))
            (TwoCellHom.ofHom (transport2 (e := e) η)) (𝟙 _) rfl hg']
          congr 1; apply TwoCellHom.ext_mk
          change (transport2 (e := e) η ▷ transport1 (e := e) g) ≫
            transport1 (e := e) f' ◁ 𝟙 (transport1 (e := e) g) = _; simp
        have h3 : HEq (ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm c))
            (transport2 (e := e) (η ▷ g)))
            (ofGlobular2Cell (e := e) (Φ := Φ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (transport2 (e := e) η ▷ transport1 (e := e) g)) := by
          rw [transport2_whiskerRight]
          exact ofGlobular2Cell_eqToHom_conj _ _ _
        exact eq_of_heq (h1.trans ((heq_of_eq h2).trans h3.symm)) }

/-- Left inverse identity `(toHor).comp ofHor = StrictPseudofunctor.id _`. -/
theorem toHor_comp_ofHor :
    (toHor (e := e) (Φ := Φ)).comp ofHor =
      StrictPseudofunctor.id (HorBicat (CrossedProduct V B e Φ)) := by
  refine strictPseudofunctor_ext
    (funext fun a ↦ HorBicat.ext (CrossedProduct.ext (by simp)))
    (fun {a b} M ↦ ?_) (fun {a b} {M M'} α ↦ ?_)
  · rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
    simp only [StrictPseudofunctor.comp_map, StrictPseudofunctor.id_map, toHor_map]
    have ht := transport1_heq (e := e) (HorBicat.toPro M)
    have h1 : e.symm (e a) = a := e.symm_apply_apply a
    have h2 : e.symm (e b) = b := e.symm_apply_apply b
    have hof : ∀ {x y : CrossedProduct V B e Φ} (hx : x = mk a) (hy : y = mk b)
        (P : Pro x y) (Q : Pro (mk a) (mk b)), HEq P Q →
        HEq (HorBicat.ofPro (D := CrossedProduct V B e Φ) P)
          (HorBicat.ofPro (D := CrossedProduct V B e Φ) Q) := by
      intro _ _ hx hy P Q hPQ; subst hx hy; cases hPQ; rfl
    exact hof (CrossedProduct.ext h1) (CrossedProduct.ext h2) _ _ ht
  · rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
    simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂, toHor_map₂]
    have h1 : e.symm (e a) = a := e.symm_apply_apply a
    have h2 : e.symm (e b) = b := e.symm_apply_apply b
    have haux : ∀ (a' b' : V) (ha : a' = a) (hb : b' = b)
        (M₁ M₁' : e a' ⟶ e b') (hM : HEq M₁ (HorBicat.toPro M))
        (hM' : HEq M₁' (HorBicat.toPro M'))
        (η : M₁ ⟶ M₁') (hη : HEq η (globularToTwoCell (HorBicat.toSq α))),
        HEq (ofGlobular2Cell (e := e) (Φ := Φ) (a := mk a') (b := mk b') η) α := by
      intro a' b' ha hb M₁ M₁' hM hM' η hη
      subst ha hb; cases hM; cases hM'; cases hη
      exact heq_of_eq (ofGlobular2Cell_globularToTwoCell (HorBicat.toSq α))
    exact haux (e.symm (e a)) (e.symm (e b)) h1 h2 _ _
      (transport1_heq (e := e) (HorBicat.toPro M))
      (transport1_heq (e := e) (HorBicat.toPro M'))
      (transport2 (e := e) (globularToTwoCell (HorBicat.toSq α)))
      (transport2_heq (e := e) (globularToTwoCell (HorBicat.toSq α)))

/-- Right inverse identity `(ofHor).comp toHor = StrictPseudofunctor.id _`. -/
theorem ofHor_comp_toHor :
    (ofHor (e := e) (Φ := Φ)).comp toHor = StrictPseudofunctor.id B := by
  refine strictPseudofunctor_ext (funext fun b ↦ by simp)
    (fun {a b} f ↦ ?_) (fun {a b} {f g} η ↦ ?_)
  · simp only [StrictPseudofunctor.comp_map, StrictPseudofunctor.id_map, ofHor_map]
    exact transport1_heq (e := e) f
  · simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂, ofHor_map₂]
    change HEq (globularToTwoCell (ofGlobular2Cell (e := e) (Φ := Φ)
      (a := mk (e.symm a)) (b := mk (e.symm b)) (transport2 (e := e) η))) η
    rw [globularToTwoCell_ofGlobular2Cell]
    exact transport2_heq (e := e) η

/-- `CrossedProduct V B e Φ` ($B \rtimes_\Phi B^*$) is an internalization of `(V, B)` along `e`. -/
theorem isInternalization :
    IsInternalization (CrossedProduct V B e Φ) V B e := by
  let F₀ : CrossedProduct V B e Φ ⥤ V := { obj := fun a ↦ a.as, map := fun u ↦ u }
  let G₀ : V ⥤ CrossedProduct V B e Φ := { obj := fun a ↦ mk a, map := fun u ↦ u }
  refine ⟨F₀, G₀, toHor, ofHor, rfl, rfl, toHor_comp_ofHor, ofHor_comp_toHor, ?_⟩
  intro a
  simp [F₀]

/-- Every non-globular square in `CrossedProduct V B e Φ` admits a canonical decomposition
`φ₁ ⋆_v U_f ⋆_v φ₂`. -/
theorem hasCanonicalDecomp_of_not_isGlobular
    (s : TotalSq (CrossedProduct V B e Φ)) (hng : ¬ IsGlobular s) :
    HasCanonicalDecomp s := by
  rcases s with ⟨M, u, v, M', α⟩
  rename_i a b a' b'
  let M₀ : e a.as ⟶ e b.as := M
  let M₀' : e a'.as ⟶ e b'.as := M'
  let u₀ : a.as ⟶ a'.as := u
  let v₀ : b.as ⟶ b'.as := v
  let α₀ : SqCell (e := e) (Φ := Φ) M₀ u₀ v₀ M₀' := α
  have hnot : ¬ ∃ φ : (⟨e a.as, e b.as, M₀⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M₀'⟩,
      (oneCellToCrossed e Φ).map φ = α₀.val := by
    rintro ⟨φ, hφ⟩
    have ha : a = a' := CrossedProduct.ext (e.injective φ.hsrc)
    have hb : b = b' := CrossedProduct.ext (e.injective φ.htgt)
    subst ha hb
    have hu : u₀ = 𝟙 a.as := by
      have hL := α₀.hL; rw [← hφ, crossedSquareCatFrameHom_oneCell] at hL
      simp only [eqToHom_refl] at hL
      exact eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
    have hv : v₀ = 𝟙 b.as := by
      have hR := α₀.hR; rw [← hφ, crossedSquareCatFrameHom_oneCell] at hR
      simp only [eqToHom_refl] at hR
      exact eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    have hu' : u = 𝟙 a := hu
    have hv' : v = 𝟙 b := hv
    subst hu' hv'
    exact hng ⟨a, b, M, M', α, rfl⟩
  obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α₀ hnot
  subst hab ha'b'
  have huv' : u₀ = v₀ := eq_of_heq huv
  have huv_cat : u = v := huv'
  subst huv_cat
  have hid_eq : ∀ x : CrossedProduct V B e Φ,
      eqToHom (e.symm_apply_apply x.as) ≫ 𝟙 x.as ≫
        eqToHom (e.symm_apply_apply x.as).symm = eqToHom rfl := fun x ↦ by simp
  let φ₁ : GlobularHorSq (D := CrossedProduct V B e Φ) M (hId a) :=
    SqCell.mk ((oneCellToCrossed e Φ).map φUp)
      ((congrArg Prod.fst (crossedSquareCatFrameHom_oneCell e φUp)).trans (hid_eq a).symm)
      ((congrArg Prod.snd (crossedSquareCatFrameHom_oneCell e φUp)).trans (hid_eq a).symm)
  let φ₂ : GlobularHorSq (D := CrossedProduct V B e Φ) (hId a') M' :=
    SqCell.mk ((oneCellToCrossed e Φ).map φDown)
      ((congrArg Prod.fst (crossedSquareCatFrameHom_oneCell e φDown)).trans (hid_eq a').symm)
      ((congrArg Prod.snd (crossedSquareCatFrameHom_oneCell e φDown)).trans (hid_eq a').symm)
  refine ⟨a, a', u, M, M', φ₁, φ₂, ?_⟩
  change TotalSq.mk M u u M' α =
    TotalSq.mk M ((𝟙 a ≫ u) ≫ 𝟙 a') ((𝟙 a ≫ u) ≫ 𝟙 a') M'
      (vCompSq (vCompSq φ₁ (hIdSq u)) φ₂)
  refine TotalSq.ext rfl rfl (by simp) (by simp) HEq.rfl
    (heq_of_eq (by simp)) (heq_of_eq (by simp)) HEq.rfl ?_
  have hu_comp : u₀ = (𝟙 a.as ≫ u₀) ≫ 𝟙 a'.as := by simp
  refine sqCell_heq rfl hu_comp hu_comp rfl ?_
  exact hαcanon.trans (heq_of_eq (by
    change _ = ((oneCellToCrossed e Φ).map φUp ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u₀ 1)) ≫
      (oneCellToCrossed e Φ).map φDown
    simp [Category.assoc]))

/-- `CrossedProduct V B e Φ` ($B \rtimes_\Phi B^*$) is globularly generated
(Theorem `\label{thm:main}`, `π₂`-indexing case). -/
theorem isGlobularlyGenerated :
    IsGlobularlyGenerated (CrossedProduct V B e Φ) := by
  intro s
  by_cases hg : IsGlobular s
  · exact InGlobGen.of_zeroMarked (Or.inl hg)
  · exact (inGlobGen_iff_exists_inV.mpr ⟨0,
      hasCanonicalDecomp_inV_one (hasCanonicalDecomp_of_not_isGlobular s hg)⟩)

/-- `CrossedProduct V B e Φ` ($B \rtimes_\Phi B^*$) has vertical length `1`
(Theorem `\label{thm:main}`, `π₂`-indexing case). -/
theorem verticalLength_eq_one :
    verticalLength (CrossedProduct V B e Φ) = 1 :=
  verticalLength_eq_one_of_forall_canonicalDecomp fun s _ hng ↦
    hasCanonicalDecomp_of_not_isGlobular s hng

end DoubleCategory

end CrossedProduct

end Papers.arxiv_2310_18673
