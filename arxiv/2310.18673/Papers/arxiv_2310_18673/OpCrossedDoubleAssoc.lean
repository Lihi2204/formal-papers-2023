/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.OpCrossedHComp

/-!
# Horizontal Unit and Associativity Laws for `OpCrossedProduct`

Proves the horizontal left unit, right unit, and associativity laws for `SqCell` horizontal
composition `hCompCell` in the opindexing crossed-product double category
`OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$).

## Main declarations

- `OpCrossedProduct.hId_hCompCell_left`: left horizontal unit law `hCompCell (ofHId u) α ≍ α`.
- `OpCrossedProduct.hCompCell_right_id`: right horizontal unit law `hCompCell α (ofHId v) ≍ α`.
- `OpCrossedProduct.hCompCell_assoc`: horizontal associativity law.

## Source correspondence

Formalizes the horizontal unit and associativity laws in the dual `π₂`-opindexing construction of
Section 4 (`\label{sec:internalizationsendindex}`, note at lines 2813–2814)
of `arXiv:2310.18673` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u₁ u₂

namespace OpCrossedProduct

section DoubleCategoryLaws

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Ψ : PiTwoOpindexing V B e}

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
lemma hId_hCompCell_left {a b a' b' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M') :
    HEq (hCompCell (ofHId u) α) α := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
    (oneCellToOpCrossed e Ψ).map φ = α.val
  by_cases hP : Pα
  · rcases hP with ⟨φ, hφ⟩
    have ha : a = a' := OpCrossedProduct.ext (e.injective φ.hsrc)
    subst ha
    have hu : u = 𝟙 a.as := by
      have hL := α.hL; rw [← hφ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
      simp only [eqToHom_refl] at hL
      change 𝟙 (e.symm (e a.as)) = eqToHom (e.symm_apply_apply a.as) ≫ u ≫
        eqToHom (e.symm_apply_apply a.as).symm at hL
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
    subst hu
    have hid : (oneCellToOpCrossed e Ψ).map
        (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) =
        (ofHId (e := e) (Ψ := Ψ) (𝟙 a.as)).val := by
      rw [ofHId_val, ← PiTwoOpGrothendieck.id_eq, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl
    refine sqCell_heq (Strict.id_comp M) rfl rfl (Strict.id_comp M') ?_
    rw [hCompCell_val_of_oneCell (ofHId (𝟙 a.as)) α _ φ hid hφ]
    have hb : b = b' := OpCrossedProduct.ext (e.injective φ.htgt)
    subst hb
    have htwo : HEq (CrossedProduct.hCompTwoCell
        (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) φ) φ := by
      refine twoCellHom_heq_of_hom (Strict.id_comp M) (Strict.id_comp M') _ _ ?_
      have hnat := leftUnitor_naturality φ.hom
      rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hhom : (CrossedProduct.hCompTwoCell
            (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) φ).hom = 𝟙 (e a.as) ◁ φ.hom := by
        simp [CrossedProduct.hCompTwoCell_hom]
      rw [hhom]
      simpa using hnat
    have hmap := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a.as, e b.as, 𝟙 (e a.as) ≫ M⟩) (X₂ := ⟨e a.as, e b.as, M⟩)
      (Y₁ := ⟨e a.as, e b.as, 𝟙 (e a.as) ≫ M'⟩) (Y₂ := ⟨e a.as, e b.as, M'⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M)))
      (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M'))) _ _ htwo
    exact hmap.trans (heq_of_eq hφ)
  · obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α hP
    subst hab ha'b'; cases huv
    have hα := eq_of_heq hαcanon
    refine sqCell_heq (Strict.id_comp M) rfl rfl (Strict.id_comp M') ?_
    have hidcanon : (ofHId (e := e) (Ψ := Ψ) u).val =
        (oneCellToOpCrossed e Ψ).map (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) ≫
          (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1) ≫
          (oneCellToOpCrossed e Ψ).map (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B)) := by
      rw [ofHId_val,
        CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) ⟨e a.as, e a.as, 𝟙 (e a.as)⟩,
        CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hCompCell_val_of_canon (ofHId u) α (𝟙 _) (𝟙 _) φUp φDown hidcanon hα, hα, hCompCanon_def]
    have hup : HEq (CrossedProduct.hCompTwoCell
        (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) φUp ≫
        CrossedProduct.unitMulHom (e a.as)) φUp := by
      refine twoCellHom_heq_of_hom (Strict.id_comp M) rfl _ _ ?_
      have hnat := leftUnitor_naturality φUp.hom
      rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hid_eq : Strict.id_comp (𝟙 (e a.as)) = Strict.comp_id (𝟙 (e a.as)) :=
        Subsingleton.elim _ _
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        Category.comp_id, CrossedProduct.hCompTwoCell_hom, TwoCellHom.id_hom, id_whiskerRight,
        CrossedProduct.unitMulHom_hom]
      simpa [hid_eq] using hnat
    have hdn : HEq (CrossedProduct.unitMulInv (e a'.as) ≫
        CrossedProduct.hCompTwoCell
          (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B)) φDown) φDown := by
      refine twoCellHom_heq_of_hom rfl (Strict.id_comp M') _ _ ?_
      have hnat := leftUnitor_naturality φDown.hom
      rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hid_eq : Strict.id_comp (𝟙 (e a'.as)) = Strict.comp_id (𝟙 (e a'.as)) :=
        Subsingleton.elim _ _
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        CrossedProduct.hCompTwoCell_hom, TwoCellHom.id_hom, id_whiskerRight,
        CrossedProduct.unitMulInv_hom, Category.assoc]
      rw [hnat, ← Category.assoc, hid_eq]
      simp
    have hmap1 := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a.as, e a.as, 𝟙 (e a.as) ≫ M⟩) (X₂ := ⟨e a.as, e a.as, M⟩)
      (Y₁ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩) (Y₂ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M))) rfl _ _ hup
    have hmap2 := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩) (X₂ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩)
      (Y₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as) ≫ M'⟩) (Y₂ := ⟨e a'.as, e a'.as, M'⟩)
      rfl (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M'))) _ _ hdn
    exact comp3_heq hmap1 hmap2
      (congrArg (oneCellToOpCrossed e Ψ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M))))
      (congrArg (oneCellToOpCrossed e Ψ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.id_comp M'))))

/-- Right unit law `hCompCell α (ofHId v) ≍ α` for horizontal square composition. -/
lemma hCompCell_right_id {a b a' b' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M') :
    HEq (hCompCell α (ofHId v)) α := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
    (oneCellToOpCrossed e Ψ).map φ = α.val
  by_cases hP : Pα
  · rcases hP with ⟨φ, hφ⟩
    have hb : b = b' := OpCrossedProduct.ext (e.injective φ.htgt)
    subst hb
    have hv : v = 𝟙 b.as := by
      have hR := α.hR; rw [← hφ, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
      simp only [eqToHom_refl] at hR
      change 𝟙 (e.symm (e b.as)) = eqToHom (e.symm_apply_apply b.as) ≫ v ≫
        eqToHom (e.symm_apply_apply b.as).symm at hR
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    subst hv
    have hid : (oneCellToOpCrossed e Ψ).map
        (𝟙 (⟨e b.as, e b.as, 𝟙 (e b.as)⟩ : OneCell B)) =
        (ofHId (e := e) (Ψ := Ψ) (𝟙 b.as)).val := by
      rw [ofHId_val, ← PiTwoOpGrothendieck.id_eq, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
      rfl
    refine sqCell_heq (Strict.comp_id M) rfl rfl (Strict.comp_id M') ?_
    rw [hCompCell_val_of_oneCell α (ofHId (𝟙 b.as)) φ _ hφ hid]
    have ha : a = a' := OpCrossedProduct.ext (e.injective φ.hsrc)
    subst ha
    have htwo : HEq (CrossedProduct.hCompTwoCell φ
        (𝟙 (⟨e b.as, e b.as, 𝟙 (e b.as)⟩ : OneCell B))) φ := by
      refine twoCellHom_heq_of_hom (Strict.comp_id M) (Strict.comp_id M') _ _ ?_
      have hnat := rightUnitor_naturality φ.hom
      rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      have hhom : (CrossedProduct.hCompTwoCell φ
            (𝟙 (⟨e b.as, e b.as, 𝟙 (e b.as)⟩ : OneCell B))).hom = φ.hom ▷ 𝟙 (e b.as) := by
        simp [CrossedProduct.hCompTwoCell_hom]
      rw [hhom]
      simpa using hnat
    have hmap := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a.as, e b.as, M ≫ 𝟙 (e b.as)⟩) (X₂ := ⟨e a.as, e b.as, M⟩)
      (Y₁ := ⟨e a.as, e b.as, M' ≫ 𝟙 (e b.as)⟩) (Y₂ := ⟨e a.as, e b.as, M'⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M)))
      (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M'))) _ _ htwo
    exact hmap.trans (heq_of_eq hφ)
  · obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α hP
    subst hab ha'b'; cases huv
    have hα := eq_of_heq hαcanon
    refine sqCell_heq (Strict.comp_id M) rfl rfl (Strict.comp_id M') ?_
    have hidcanon : (ofHId (e := e) (Ψ := Ψ) u).val =
        (oneCellToOpCrossed e Ψ).map (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) ≫
          (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1) ≫
          (oneCellToOpCrossed e Ψ).map (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B)) := by
      rw [ofHId_val,
        CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ)
          ⟨e a.as, e a.as, 𝟙 (e a.as)⟩,
        CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ)
          ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hCompCell_val_of_canon α (ofHId u) φUp φDown (𝟙 _) (𝟙 _) hα hidcanon, hα, hCompCanon_def]
    have hup : HEq (CrossedProduct.hCompTwoCell φUp
        (𝟙 (⟨e a.as, e a.as, 𝟙 (e a.as)⟩ : OneCell B)) ≫
        CrossedProduct.unitMulHom (e a.as)) φUp := by
      refine twoCellHom_heq_of_hom (Strict.comp_id M) rfl _ _ ?_
      have hnat := rightUnitor_naturality φUp.hom
      rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        Category.comp_id, CrossedProduct.hCompTwoCell_hom, TwoCellHom.id_hom, whiskerLeft_id,
        CrossedProduct.unitMulHom_hom]
      simpa using hnat
    have hdn : HEq (CrossedProduct.unitMulInv (e a'.as) ≫
        CrossedProduct.hCompTwoCell φDown
          (𝟙 (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B))) φDown := by
      refine twoCellHom_heq_of_hom rfl (Strict.comp_id M') _ _ ?_
      have hnat := rightUnitor_naturality φDown.hom
      rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at hnat
      simp only [TwoCellHom.comp_hom, TwoCellHom.transport_rfl, eqToHom_refl, Category.id_comp,
        CrossedProduct.hCompTwoCell_hom, TwoCellHom.id_hom, whiskerLeft_id, Category.comp_id,
        CrossedProduct.unitMulInv_hom, Category.assoc]
      rw [hnat, ← Category.assoc]
      simp
    have hmap1 := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a.as, e a.as, M ≫ 𝟙 (e a.as)⟩) (X₂ := ⟨e a.as, e a.as, M⟩)
      (Y₁ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩) (Y₂ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M))) rfl _ _ hup
    have hmap2 := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩) (X₂ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩)
      (Y₁ := ⟨e a'.as, e a'.as, M' ≫ 𝟙 (e a'.as)⟩) (Y₂ := ⟨e a'.as, e a'.as, M'⟩)
      rfl (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M'))) _ _ hdn
    exact comp3_heq hmap1 hmap2
      (congrArg (oneCellToOpCrossed e Ψ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M))))
      (congrArg (oneCellToOpCrossed e Ψ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.comp_id M'))))

/-- Associativity law `hCompCell (hCompCell α β) γ ≍ hCompCell α (hCompCell β γ)`. -/
lemma hCompCell_assoc {a b c d a' b' c' d' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as} {P : e c.as ⟶ e d.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as} {P' : e c'.as ⟶ e d'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {x : c.as ⟶ c'.as} {y : d.as ⟶ d'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (β : SqCell (e := e) (Ψ := Ψ) N v x N')
    (γ : SqCell (e := e) (Ψ := Ψ) P x y P') :
    HEq (hCompCell (hCompCell α β) γ) (hCompCell α (hCompCell β γ)) := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
    (oneCellToOpCrossed e Ψ).map φ = α.val
  by_cases hP : Pα
  · rcases hP with ⟨φ, hφ⟩
    have hb : b = b' := OpCrossedProduct.ext (e.injective φ.htgt)
    subst hb
    have hv : v = 𝟙 b.as := by
      have hR := α.hR; rw [← hφ, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
      simp only [eqToHom_refl] at hR
      change 𝟙 (e.symm (e b.as)) = eqToHom (e.symm_apply_apply b.as) ≫ v ≫
        eqToHom (e.symm_apply_apply b.as).symm at hR
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    subst hv
    have hβex : ∃ ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b.as, e c'.as, N'⟩,
        (oneCellToOpCrossed e Ψ).map ψ = β.val :=
      oneCellToOpCrossed_exists_of_leftFrame e β.val rfl (by
        rw [β.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
    rcases hβex with ⟨ψ, hψ⟩
    have hc : c = c' := OpCrossedProduct.ext (e.injective ψ.htgt)
    subst hc
    have hx : x = 𝟙 c.as := by
      have hR := β.hR; rw [← hψ, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
      simp only [eqToHom_refl] at hR
      change 𝟙 (e.symm (e c.as)) = eqToHom (e.symm_apply_apply c.as) ≫ x ≫
        eqToHom (e.symm_apply_apply c.as).symm at hR
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply c.as) hR.symm
    subst hx
    have hγex : ∃ χ : (⟨e c.as, e d.as, P⟩ : OneCell B) ⟶ ⟨e c.as, e d'.as, P'⟩,
        (oneCellToOpCrossed e Ψ).map χ = γ.val :=
      oneCellToOpCrossed_exists_of_leftFrame e γ.val rfl (by
        rw [γ.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
    rcases hγex with ⟨χ, hχ⟩
    refine sqCell_heq (Strict.assoc M N P) rfl rfl (Strict.assoc M' N' P') ?_
    rw [hCompCell_val_of_oneCell (hCompCell α β) γ (CrossedProduct.hCompTwoCell φ ψ) χ
          (hCompCell_val_of_oneCell α β φ ψ hφ hψ).symm hχ,
        hCompCell_val_of_oneCell α (hCompCell β γ) φ (CrossedProduct.hCompTwoCell ψ χ)
          hφ (hCompCell_val_of_oneCell β γ ψ χ hψ hχ).symm]
    have ha : a = a' := OpCrossedProduct.ext (e.injective φ.hsrc)
    have hd : d = d' := OpCrossedProduct.ext (e.injective χ.htgt)
    subst ha hd
    have hassoc : HEq (CrossedProduct.hCompTwoCell (CrossedProduct.hCompTwoCell φ ψ) χ)
        (CrossedProduct.hCompTwoCell φ (CrossedProduct.hCompTwoCell ψ χ)) := by
      refine twoCellHom_heq_of_hom (Strict.assoc M N P) (Strict.assoc M' N' P') _ _ ?_
      have hw := associator_naturality_left φ.hom N P
      have hm := associator_naturality_middle M' ψ.hom P
      have hc' := associator_naturality_right M' N' χ.hom
      rw [Strict.associator_eqToIso, Strict.associator_eqToIso,
        eqToIso.hom, eqToIso.hom] at hw hm hc'
      simp only [CrossedProduct.hCompTwoCell_hom, comp_whiskerRight, whiskerLeft_comp,
        Category.assoc]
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
    exact CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a.as, e d.as, (M ≫ N) ≫ P⟩) (X₂ := ⟨e a.as, e d.as, M ≫ N ≫ P⟩)
      (Y₁ := ⟨e a.as, e d.as, (M' ≫ N') ≫ P'⟩) (Y₂ := ⟨e a.as, e d.as, M' ≫ N' ≫ P'⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M N P)))
      (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M' N' P'))) _ _ hassoc
  · obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α hP
    subst hab ha'b'; cases huv
    have hnotβ : ¬ ∃ ψ : (⟨e a.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e a'.as, e c'.as, N'⟩,
        (oneCellToOpCrossed e Ψ).map ψ = β.val := by
      rintro ⟨ψ, hψ⟩
      have ha : a = a' := OpCrossedProduct.ext (e.injective ψ.hsrc)
      subst ha
      have hu : u = 𝟙 a.as := by
        have hL := β.hL; rw [← hψ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
        simp only [eqToHom_refl] at hL
        change 𝟙 (e.symm (e a.as)) = eqToHom (e.symm_apply_apply a.as) ≫ u ≫
          eqToHom (e.symm_apply_apply a.as).symm at hL
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
      subst hu
      exact hP (oneCellToOpCrossed_exists_of_leftFrame e α.val rfl (by
        rw [α.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl))
    obtain ⟨hbc, hb'c', hvx, ψUp, ψDown, hβcanon⟩ := exists_canon_of_not_oneCell β hnotβ
    subst hbc hb'c'; cases hvx
    have hnotγ : ¬ ∃ χ : (⟨e a.as, e d.as, P⟩ : OneCell B) ⟶ ⟨e a'.as, e d'.as, P'⟩,
        (oneCellToOpCrossed e Ψ).map χ = γ.val := by
      rintro ⟨χ, hχ⟩
      have ha : a = a' := OpCrossedProduct.ext (e.injective χ.hsrc)
      subst ha
      have hu : u = 𝟙 a.as := by
        have hL := γ.hL; rw [← hχ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
        simp only [eqToHom_refl] at hL
        change 𝟙 (e.symm (e a.as)) = eqToHom (e.symm_apply_apply a.as) ≫ u ≫
          eqToHom (e.symm_apply_apply a.as).symm at hL
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
      subst hu
      exact hP (oneCellToOpCrossed_exists_of_leftFrame e α.val rfl (by
        rw [α.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl))
    obtain ⟨hcd, hc'd', hxy, χUp, χDown, hγcanon⟩ := exists_canon_of_not_oneCell γ hnotγ
    subst hcd hc'd'; cases hxy
    have hα := eq_of_heq hαcanon; have hβ := eq_of_heq hβcanon; have hγ := eq_of_heq hγcanon
    refine sqCell_heq (Strict.assoc M N P) rfl rfl (Strict.assoc M' N' P') ?_
    rw [hCompCell_val_of_canon (hCompCell α β) γ
          (CrossedProduct.hCompTwoCell φUp ψUp ≫ CrossedProduct.unitMulHom (e a.as))
          (CrossedProduct.unitMulInv (e a'.as) ≫ CrossedProduct.hCompTwoCell φDown ψDown)
          χUp χDown
          ((hCompCell_val_of_canon α β φUp φDown ψUp ψDown hα hβ).trans
            (hCompCanon_def _ _ _ _ _)) hγ,
        hCompCell_val_of_canon α (hCompCell β γ) φUp φDown
          (CrossedProduct.hCompTwoCell ψUp χUp ≫ CrossedProduct.unitMulHom (e a.as))
          (CrossedProduct.unitMulInv (e a'.as) ≫ CrossedProduct.hCompTwoCell ψDown χDown)
          hα ((hCompCell_val_of_canon β γ ψUp ψDown χUp χDown hβ hγ).trans
            (hCompCanon_def _ _ _ _ _)),
        hCompCanon_def, hCompCanon_def]
    have hup : HEq (CrossedProduct.hCompTwoCell
          (CrossedProduct.hCompTwoCell φUp ψUp ≫ CrossedProduct.unitMulHom (e a.as)) χUp ≫
        CrossedProduct.unitMulHom (e a.as))
      (CrossedProduct.hCompTwoCell φUp
          (CrossedProduct.hCompTwoCell ψUp χUp ≫ CrossedProduct.unitMulHom (e a.as)) ≫
        CrossedProduct.unitMulHom (e a.as)) := by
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
        Category.comp_id, CrossedProduct.hCompTwoCell_hom, CrossedProduct.unitMulHom_hom,
        comp_whiskerRight, whiskerLeft_comp, Category.assoc]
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
    have hdn : HEq (CrossedProduct.unitMulInv (e a'.as) ≫
        CrossedProduct.hCompTwoCell
          (CrossedProduct.unitMulInv (e a'.as) ≫ CrossedProduct.hCompTwoCell φDown ψDown) χDown)
      (CrossedProduct.unitMulInv (e a'.as) ≫
        CrossedProduct.hCompTwoCell φDown
          (CrossedProduct.unitMulInv (e a'.as) ≫ CrossedProduct.hCompTwoCell ψDown χDown)) := by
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
        CrossedProduct.hCompTwoCell_hom, CrossedProduct.unitMulInv_hom, comp_whiskerRight,
        whiskerLeft_comp, Category.assoc]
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
    have hmap1 := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a.as, e a.as, (M ≫ N) ≫ P⟩) (X₂ := ⟨e a.as, e a.as, M ≫ N ≫ P⟩)
      (Y₁ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩) (Y₂ := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
      (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M N P))) rfl _ _ hup
    have hmap2 := CrossedProduct.functor_map_heq (oneCellToOpCrossed e Ψ)
      (X₁ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩) (X₂ := ⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩)
      (Y₁ := ⟨e a'.as, e a'.as, (M' ≫ N') ≫ P'⟩) (Y₂ := ⟨e a'.as, e a'.as, M' ≫ N' ≫ P'⟩)
      rfl (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M' N' P'))) _ _ hdn
    exact comp3_heq hmap1 hmap2
      (congrArg (oneCellToOpCrossed e Ψ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M N P))))
      (congrArg (oneCellToOpCrossed e Ψ).obj
        (OneCell.ext rfl rfl (heq_of_eq (Strict.assoc M' N' P'))))

end DoubleCategoryLaws

end OpCrossedProduct

end Papers.arxiv_2310_18673
