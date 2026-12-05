/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.OpCrossedDoubleAssoc

/-!
# Interchange Law and Strict Double Category Instance for `OpCrossedProduct`

Proves the middle-four interchange law `hCompCell_interchange` (sliding junction 2-cells up across
the upper unit square via `piTwoOpGrothendieck_slide_up`) and equips `OpCrossedProduct V B e Ψ`
($B \rtimes_\Psi B^*$) with its `StrictDoubleCategory` instance.

## Main declarations

- `OpCrossedProduct.hCompCell_interchange`: middle-four interchange law for `hCompCell` and
  `vCompCell`.
- `OpCrossedProduct.instStrictDoubleCategory`: strict double category structure on
  `OpCrossedProduct V B e Ψ`.

## Source correspondence

Formalizes the interchange check and strict double category structure in the dual `π₂`-opindexing
construction of Section 4 (`\label{sec:internalizationsendindex}`, note at
lines 2813–2814) of `arXiv:2310.18673` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u₁ u₂

namespace OpCrossedProduct

section DoubleCategory

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Ψ : PiTwoOpindexing V B e}

/-- Middle-four interchange law for `hCompCell` and `vCompCell`. -/
lemma hCompCell_interchange {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : OpCrossedProduct V B e Ψ}
    {M₀ : e a₀.as ⟶ e b₀.as} {M₁ : e a₁.as ⟶ e b₁.as} {M₂ : e a₂.as ⟶ e b₂.as}
    {N₀ : e b₀.as ⟶ e c₀.as} {N₁ : e b₁.as ⟶ e c₁.as} {N₂ : e b₂.as ⟶ e c₂.as}
    {u₁ : a₀.as ⟶ a₁.as} {v₁ : b₀.as ⟶ b₁.as} {w₁ : c₀.as ⟶ c₁.as}
    {u₂ : a₁.as ⟶ a₂.as} {v₂ : b₁.as ⟶ b₂.as} {w₂ : c₁.as ⟶ c₂.as}
    (α₁ : SqCell (e := e) (Ψ := Ψ) M₀ u₁ v₁ M₁)
    (α₂ : SqCell (e := e) (Ψ := Ψ) M₁ u₂ v₂ M₂)
    (γ₁ : SqCell (e := e) (Ψ := Ψ) N₀ v₁ w₁ N₁)
    (γ₂ : SqCell (e := e) (Ψ := Ψ) N₁ v₂ w₂ N₂) :
    hCompCell (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) =
      vCompCell (hCompCell α₁ γ₁) (hCompCell α₂ γ₂) := by
  classical
  let P₁ := ∃ φ : (⟨e a₀.as, e b₀.as, M₀⟩ : OneCell B) ⟶ ⟨e a₁.as, e b₁.as, M₁⟩,
    (oneCellToOpCrossed e Ψ).map φ = α₁.val
  let P₂ := ∃ φ : (⟨e a₁.as, e b₁.as, M₁⟩ : OneCell B) ⟶ ⟨e a₂.as, e b₂.as, M₂⟩,
    (oneCellToOpCrossed e Ψ).map φ = α₂.val
  by_cases hP₁ : P₁
  · rcases hP₁ with ⟨φ₁, hφ₁⟩
    have hb₀ : b₀ = b₁ := OpCrossedProduct.ext (e.injective φ₁.htgt)
    subst hb₀
    have hv₁ : v₁ = 𝟙 b₀.as := by
      have hR := α₁.hR; rw [← hφ₁, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
      simp only [eqToHom_refl] at hR
      change 𝟙 (e.symm (e b₀.as)) = eqToHom (e.symm_apply_apply b₀.as) ≫ v₁ ≫
        eqToHom (e.symm_apply_apply b₀.as).symm at hR
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b₀.as) hR.symm
    subst hv₁
    have hγ₁ex : ∃ ψ : (⟨e b₀.as, e c₀.as, N₀⟩ : OneCell B) ⟶ ⟨e b₀.as, e c₁.as, N₁⟩,
        (oneCellToOpCrossed e Ψ).map ψ = γ₁.val :=
      oneCellToOpCrossed_exists_of_leftFrame e γ₁.val rfl (by
        rw [γ₁.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
    rcases hγ₁ex with ⟨ψ₁, hψ₁⟩
    by_cases hP₂ : P₂
    · rcases hP₂ with ⟨φ₂, hφ₂⟩
      have hb₁ : b₀ = b₂ := OpCrossedProduct.ext (e.injective φ₂.htgt)
      subst hb₁
      have hv₂ : v₂ = 𝟙 b₀.as := by
        have hR := α₂.hR; rw [← hφ₂, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
        simp only [eqToHom_refl] at hR
        change 𝟙 (e.symm (e b₀.as)) = eqToHom (e.symm_apply_apply b₀.as) ≫ v₂ ≫
          eqToHom (e.symm_apply_apply b₀.as).symm at hR
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b₀.as) hR.symm
      subst hv₂
      have hγ₂ex : ∃ ψ : (⟨e b₀.as, e c₁.as, N₁⟩ : OneCell B) ⟶ ⟨e b₀.as, e c₂.as, N₂⟩,
          (oneCellToOpCrossed e Ψ).map ψ = γ₂.val :=
        oneCellToOpCrossed_exists_of_leftFrame e γ₂.val rfl (by
          rw [γ₂.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
      rcases hγ₂ex with ⟨ψ₂, hψ₂⟩
      apply SqCell.ext
      have hvα : (oneCellToOpCrossed e Ψ).map (φ₁ ≫ φ₂) = (vCompCell α₁ α₂).val := by
        rw [Functor.map_comp, hφ₁, hφ₂, vCompCell_val]
      have hvγ : (oneCellToOpCrossed e Ψ).map (ψ₁ ≫ ψ₂) = (vCompCell γ₁ γ₂).val := by
        rw [Functor.map_comp, hψ₁, hψ₂, vCompCell_val]
      rw [hCompCell_val_of_oneCell (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ hvα hvγ, vCompCell_val]
      rw [hCompCell_val_of_oneCell α₁ γ₁ φ₁ ψ₁ hφ₁ hψ₁,
        hCompCell_val_of_oneCell α₂ γ₂ φ₂ ψ₂ hφ₂ hψ₂, ← Functor.map_comp]
      have ha₀ : a₀ = a₁ := OpCrossedProduct.ext (e.injective φ₁.hsrc)
      have ha₁ : a₁ = a₂ := OpCrossedProduct.ext (e.injective φ₂.hsrc)
      have hc₀ : c₀ = c₁ := OpCrossedProduct.ext (e.injective ψ₁.htgt)
      have hc₁ : c₁ = c₂ := OpCrossedProduct.ext (e.injective ψ₂.htgt)
      subst ha₀ ha₁ hc₀ hc₁
      rw [CrossedProduct.hCompTwoCell_comp]
    · obtain ⟨hab₁, hab₂, hv₂u₂, φ₂Up, φ₂Down, hα₂canon⟩ := exists_canon_of_not_oneCell α₂ hP₂
      subst hab₁ hab₂; cases hv₂u₂
      have ha₀ : a₀ = a₁ := OpCrossedProduct.ext (e.injective φ₁.hsrc)
      have hc₀ : c₀ = c₁ := OpCrossedProduct.ext (e.injective ψ₁.htgt)
      subst ha₀ hc₀
      have hw₁ : w₁ = 𝟙 c₀.as := by
        have hR := γ₁.hR; rw [← hψ₁, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
        simp only [eqToHom_refl] at hR
        change 𝟙 (e.symm (e c₀.as)) = eqToHom (e.symm_apply_apply c₀.as) ≫ w₁ ≫
          eqToHom (e.symm_apply_apply c₀.as).symm at hR
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply c₀.as) hR.symm
      subst hw₁
      have hnotγ₂ : ¬ ∃ ψ : (⟨e a₀.as, e c₀.as, N₁⟩ : OneCell B) ⟶ ⟨e a₂.as, e c₂.as, N₂⟩,
          (oneCellToOpCrossed e Ψ).map ψ = γ₂.val := by
        rintro ⟨ψ, hψ⟩
        have ha : a₀ = a₂ := OpCrossedProduct.ext (e.injective ψ.hsrc)
        subst ha
        have hu₂ : u₂ = 𝟙 a₀.as := by
          have hL := γ₂.hL; rw [← hψ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
          simp only [eqToHom_refl] at hL
          change 𝟙 (e.symm (e a₀.as)) = eqToHom (e.symm_apply_apply a₀.as) ≫ u₂ ≫
            eqToHom (e.symm_apply_apply a₀.as).symm at hL
          exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a₀.as) hL.symm
        subst hu₂
        exact hP₂ (oneCellToOpCrossed_exists_of_leftFrame e α₂.val rfl (by
          rw [α₂.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl))
      obtain ⟨hbc₂, hb'c₂, hvw₂, ψ₂Up, ψ₂Down, hγ₂canon⟩ :=
        exists_canon_of_not_oneCell γ₂ hnotγ₂
      subst hbc₂ hb'c₂; cases hvw₂
      have hu₁ : u₁ = 𝟙 a₀.as := by
        have hL := α₁.hL; rw [← hφ₁, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
        simp only [eqToHom_refl] at hL
        change 𝟙 (e.symm (e a₀.as)) = eqToHom (e.symm_apply_apply a₀.as) ≫ u₁ ≫
          eqToHom (e.symm_apply_apply a₀.as).symm at hL
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a₀.as) hL.symm
      subst hu₁
      have hα₂ := eq_of_heq hα₂canon; have hγ₂ := eq_of_heq hγ₂canon
      apply SqCell.ext
      have hvα : (vCompCell α₁ α₂).val =
          (oneCellToOpCrossed e Ψ).map (φ₁ ≫ φ₂Up) ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom (𝟙 a₀.as ≫ u₂) 1) ≫
            (oneCellToOpCrossed e Ψ).map φ₂Down := by
        rw [vCompCell_val, ← hφ₁, hα₂, Functor.map_comp, Category.assoc, Category.id_comp]
      have hvγ : (vCompCell γ₁ γ₂).val =
          (oneCellToOpCrossed e Ψ).map (ψ₁ ≫ ψ₂Up) ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom (𝟙 a₀.as ≫ u₂) 1) ≫
            (oneCellToOpCrossed e Ψ).map ψ₂Down := by
        rw [vCompCell_val, ← hψ₁, hγ₂, Functor.map_comp, Category.assoc, Category.id_comp]
      rw [hCompCell_val_of_canon (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ _ _ hvα hvγ,
        vCompCell_val]
      have hu₂id : (𝟙 a₀.as ≫ u₂) = u₂ := Category.id_comp u₂
      rw [hCompCell_val_of_oneCell α₁ γ₁ φ₁ ψ₁ hφ₁ hψ₁,
        hCompCell_val_of_canon α₂ γ₂ φ₂Up φ₂Down ψ₂Up ψ₂Down hα₂ hγ₂,
        hCompCanon_def, hCompCanon_def, hu₂id,
        ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
        CrossedProduct.hCompTwoCell_comp, Category.assoc, Category.assoc]
  · obtain ⟨hab₀, hab₁, hv₁u₁, φ₁Up, φ₁Down, hα₁canon⟩ := exists_canon_of_not_oneCell α₁ hP₁
    subst hab₀ hab₁; cases hv₁u₁
    have hnotγ₁ : ¬ ∃ ψ : (⟨e a₀.as, e c₀.as, N₀⟩ : OneCell B) ⟶ ⟨e a₁.as, e c₁.as, N₁⟩,
        (oneCellToOpCrossed e Ψ).map ψ = γ₁.val := by
      rintro ⟨ψ, hψ⟩
      have ha : a₀ = a₁ := OpCrossedProduct.ext (e.injective ψ.hsrc)
      subst ha
      have hu₁ : u₁ = 𝟙 a₀.as := by
        have hL := γ₁.hL; rw [← hψ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
        simp only [eqToHom_refl] at hL
        change 𝟙 (e.symm (e a₀.as)) = eqToHom (e.symm_apply_apply a₀.as) ≫ u₁ ≫
          eqToHom (e.symm_apply_apply a₀.as).symm at hL
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a₀.as) hL.symm
      subst hu₁
      exact hP₁ (oneCellToOpCrossed_exists_of_leftFrame e α₁.val rfl (by
        rw [α₁.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl))
    obtain ⟨hbc₀, hbc₁, hvw₁, ψ₁Up, ψ₁Down, hγ₁canon⟩ :=
      exists_canon_of_not_oneCell γ₁ hnotγ₁
    subst hbc₀ hbc₁; cases hvw₁
    have hα₁ := eq_of_heq hα₁canon; have hγ₁ := eq_of_heq hγ₁canon
    by_cases hP₂ : P₂
    · rcases hP₂ with ⟨φ₂, hφ₂⟩
      have ha₁ : a₁ = a₂ := OpCrossedProduct.ext (e.injective φ₂.hsrc)
      have hb₁ : a₁ = b₂ := OpCrossedProduct.ext (e.injective φ₂.htgt)
      subst ha₁ hb₁
      have hu₂ : u₂ = 𝟙 a₁.as := by
        have hL := α₂.hL; rw [← hφ₂, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
        simp only [eqToHom_refl] at hL
        change 𝟙 (e.symm (e a₁.as)) = eqToHom (e.symm_apply_apply a₁.as) ≫ u₂ ≫
          eqToHom (e.symm_apply_apply a₁.as).symm at hL
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hL.symm
      have hv₂ : v₂ = 𝟙 a₁.as := by
        have hR := α₂.hR; rw [← hφ₂, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
        simp only [eqToHom_refl] at hR
        change 𝟙 (e.symm (e a₁.as)) = eqToHom (e.symm_apply_apply a₁.as) ≫ v₂ ≫
          eqToHom (e.symm_apply_apply a₁.as).symm at hR
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hR.symm
      subst hu₂ hv₂
      have hγ₂ex : ∃ ψ : (⟨e a₁.as, e a₁.as, N₁⟩ : OneCell B) ⟶ ⟨e a₁.as, e c₂.as, N₂⟩,
          (oneCellToOpCrossed e Ψ).map ψ = γ₂.val :=
        oneCellToOpCrossed_exists_of_leftFrame e γ₂.val rfl (by
          rw [γ₂.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
      rcases hγ₂ex with ⟨ψ₂, hψ₂⟩
      have hc₁ : a₁ = c₂ := OpCrossedProduct.ext (e.injective ψ₂.htgt)
      subst hc₁
      have hw₂ : w₂ = 𝟙 a₁.as := by
        have hR := γ₂.hR; rw [← hψ₂, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
        simp only [eqToHom_refl] at hR
        change 𝟙 (e.symm (e a₁.as)) = eqToHom (e.symm_apply_apply a₁.as) ≫ w₂ ≫
          eqToHom (e.symm_apply_apply a₁.as).symm at hR
        exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hR.symm
      subst hw₂
      apply SqCell.ext
      have hvα : (vCompCell α₁ α₂).val =
          (oneCellToOpCrossed e Ψ).map φ₁Up ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom (u₁ ≫ 𝟙 a₁.as) 1) ≫
            (oneCellToOpCrossed e Ψ).map (φ₁Down ≫ φ₂) := by
        rw [vCompCell_val, hα₁, ← hφ₂, Functor.map_comp]; simp [Category.assoc]
      have hvγ : (vCompCell γ₁ γ₂).val =
          (oneCellToOpCrossed e Ψ).map ψ₁Up ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom (u₁ ≫ 𝟙 a₁.as) 1) ≫
            (oneCellToOpCrossed e Ψ).map (ψ₁Down ≫ ψ₂) := by
        rw [vCompCell_val, hγ₁, ← hψ₂, Functor.map_comp]; simp [Category.assoc]
      rw [hCompCell_val_of_canon (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ _ _ hvα hvγ,
        vCompCell_val]
      rw [hCompCell_val_of_canon α₁ γ₁ φ₁Up φ₁Down ψ₁Up ψ₁Down hα₁ hγ₁,
        hCompCell_val_of_oneCell α₂ γ₂ φ₂ ψ₂ hφ₂ hψ₂, hCompCanon_def, hCompCanon_def]
      simp only [Category.comp_id, Category.assoc]; congr 2
      rw [← Functor.map_comp, CrossedProduct.hCompTwoCell_comp, Category.assoc]
    · obtain ⟨hab₂, ha'b₂, hv₂u₂, φ₂Up, φ₂Down, hα₂canon⟩ := exists_canon_of_not_oneCell α₂ hP₂
      cases hab₂; subst ha'b₂; cases hv₂u₂
      have hnotγ₂ : ¬ ∃ ψ : (⟨e a₁.as, e a₁.as, N₁⟩ : OneCell B) ⟶ ⟨e a₂.as, e c₂.as, N₂⟩,
          (oneCellToOpCrossed e Ψ).map ψ = γ₂.val := by
        rintro ⟨ψ, hψ⟩
        have ha : a₁ = a₂ := OpCrossedProduct.ext (e.injective ψ.hsrc)
        subst ha
        have hu₂ : u₂ = 𝟙 a₁.as := by
          have hL := γ₂.hL; rw [← hψ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
          simp only [eqToHom_refl] at hL
          change 𝟙 (e.symm (e a₁.as)) = eqToHom (e.symm_apply_apply a₁.as) ≫ u₂ ≫
            eqToHom (e.symm_apply_apply a₁.as).symm at hL
          exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a₁.as) hL.symm
        subst hu₂
        exact hP₂ (oneCellToOpCrossed_exists_of_leftFrame e α₂.val rfl (by
          rw [α₂.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl))
      obtain ⟨hbc₂, hb'c₂, hvw₂, ψ₂Up, ψ₂Down, hγ₂canon⟩ :=
        exists_canon_of_not_oneCell γ₂ hnotγ₂
      cases hbc₂; subst hb'c₂; cases hvw₂
      have hα₂ := eq_of_heq hα₂canon; have hγ₂ := eq_of_heq hγ₂canon
      apply SqCell.ext
      have hslide_gen : ∀ (ζ : PiTwo B (e a₁.as)),
          (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
            (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell ζ) =
            (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp u₁ ζ)) ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) := by
        intro ζ
        have hs₀ := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToOpCrossed e Ψ)
          (⟨rfl, Ψ.mapOp u₁ ζ⟩ : (⟨a₀.as⟩ : PiTwoUnion V B e) ⟶ ⟨a₀.as⟩)
        have hs₁ := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToOpCrossed e Ψ)
          (⟨rfl, ζ⟩ : (⟨a₁.as⟩ : PiTwoUnion V B e) ⟶ ⟨a₁.as⟩)
        simp only [Functor.comp_map, piTwoUnionToOneCell_map_rfl,
          piTwoUnionToOpGrothendieck_map, eqToHom_refl] at hs₀ hs₁
        have hsl := congrArg (opGrothendieckToOpCrossed e Ψ).map
          (piTwoOpGrothendieck_slide_up (Ψ := Ψ) u₁ ζ)
        simp only [Functor.map_comp] at hsl
        exact (congrArg (_ ≫ ·) hs₁).trans (hsl.trans (congrArg (· ≫ _) hs₀.symm))
      let θ₁ : PiTwo B (e a₁.as) := ⟨(φ₁Down ≫ φ₂Up).hom⟩
      let η₁ : PiTwo B (e a₁.as) := ⟨(ψ₁Down ≫ ψ₂Up).hom⟩
      have hθ₁ : φ₁Down ≫ φ₂Up = piTwoToTwoCell θ₁ := by ext; rfl
      have hη₁ : ψ₁Down ≫ ψ₂Up = piTwoToTwoCell η₁ := by ext; rfl
      have hslideα : (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
          (oneCellToOpCrossed e Ψ).map (φ₁Down ≫ φ₂Up) =
          (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp u₁ θ₁)) ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) := by
        rw [hθ₁]; exact hslide_gen θ₁
      have hslideγ : (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
          (oneCellToOpCrossed e Ψ).map (ψ₁Down ≫ ψ₂Up) =
          (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp u₁ η₁)) ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) := by
        rw [hη₁]; exact hslide_gen η₁
      have hmk_comp : PiTwoOpGrothendieck.mkHom (Ψ := Ψ) u₁ 1 ≫
          PiTwoOpGrothendieck.mkHom u₂ 1 = PiTwoOpGrothendieck.mkHom (u₁ ≫ u₂) 1 := by
        rw [PiTwoOpGrothendieck.comp_eq, map_one, one_mul]
      have hvα : (vCompCell α₁ α₂).val =
          (oneCellToOpCrossed e Ψ).map (φ₁Up ≫ piTwoToTwoCell (Ψ.mapOp u₁ θ₁)) ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom (u₁ ≫ u₂) 1) ≫
            (oneCellToOpCrossed e Ψ).map φ₂Down := by
        rw [vCompCell_val, hα₁, hα₂]
        calc ((oneCellToOpCrossed e Ψ).map φ₁Up ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
              (oneCellToOpCrossed e Ψ).map φ₁Down) ≫
              ((oneCellToOpCrossed e Ψ).map φ₂Up ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1) ≫
              (oneCellToOpCrossed e Ψ).map φ₂Down)
            = (oneCellToOpCrossed e Ψ).map φ₁Up ≫
                ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
                (oneCellToOpCrossed e Ψ).map (φ₁Down ≫ φ₂Up)) ≫
                (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1) ≫
                (oneCellToOpCrossed e Ψ).map φ₂Down := by
                rw [Functor.map_comp]; simp [Category.assoc]
          _ = ((oneCellToOpCrossed e Ψ).map φ₁Up ≫
                (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp u₁ θ₁))) ≫
                ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
                (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1)) ≫
                (oneCellToOpCrossed e Ψ).map φ₂Down := by
                rw [hslideα]; simp [Category.assoc]
          _ = _ := by
                rw [← Functor.map_comp, ← Functor.map_comp, hmk_comp]
      have hvγ : (vCompCell γ₁ γ₂).val =
          (oneCellToOpCrossed e Ψ).map (ψ₁Up ≫ piTwoToTwoCell (Ψ.mapOp u₁ η₁)) ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom (u₁ ≫ u₂) 1) ≫
            (oneCellToOpCrossed e Ψ).map ψ₂Down := by
        rw [vCompCell_val, hγ₁, hγ₂]
        calc ((oneCellToOpCrossed e Ψ).map ψ₁Up ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
              (oneCellToOpCrossed e Ψ).map ψ₁Down) ≫
              ((oneCellToOpCrossed e Ψ).map ψ₂Up ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1) ≫
              (oneCellToOpCrossed e Ψ).map ψ₂Down)
            = (oneCellToOpCrossed e Ψ).map ψ₁Up ≫
                ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
                (oneCellToOpCrossed e Ψ).map (ψ₁Down ≫ ψ₂Up)) ≫
                (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1) ≫
                (oneCellToOpCrossed e Ψ).map ψ₂Down := by
                rw [Functor.map_comp]; simp [Category.assoc]
          _ = ((oneCellToOpCrossed e Ψ).map ψ₁Up ≫
                (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp u₁ η₁))) ≫
                ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
                (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1)) ≫
                (oneCellToOpCrossed e Ψ).map ψ₂Down := by
                rw [hslideγ]; simp [Category.assoc]
          _ = _ := by
                rw [← Functor.map_comp, ← Functor.map_comp, hmk_comp]
      rw [hCompCell_val_of_canon (vCompCell α₁ α₂) (vCompCell γ₁ γ₂) _ _ _ _ hvα hvγ,
        vCompCell_val]
      rw [hCompCell_val_of_canon α₁ γ₁ φ₁Up φ₁Down ψ₁Up ψ₁Down hα₁ hγ₁,
        hCompCell_val_of_canon α₂ γ₂ φ₂Up φ₂Down ψ₂Up ψ₂Down hα₂ hγ₂,
        hCompCanon_def, hCompCanon_def, hCompCanon_def]
      let ξ₁ : PiTwo B (e a₁.as) :=
        ⟨(CrossedProduct.unitMulInv (e a₁.as) ≫
          CrossedProduct.hCompTwoCell (φ₁Down ≫ φ₂Up) (ψ₁Down ≫ ψ₂Up) ≫
          CrossedProduct.unitMulHom (e a₁.as)).hom⟩
      have hξ₁ : CrossedProduct.unitMulInv (e a₁.as) ≫
          CrossedProduct.hCompTwoCell (φ₁Down ≫ φ₂Up) (ψ₁Down ≫ ψ₂Up) ≫
          CrossedProduct.unitMulHom (e a₁.as) = piTwoToTwoCell ξ₁ := by ext; rfl
      have hslideξ := hslide_gen ξ₁
      have hξ_eq : Ψ.mapOp u₁ ξ₁ = Ψ.mapOp u₁ θ₁ * Ψ.mapOp u₁ η₁ := by
        rw [← map_mul]; congr 1; apply piTwoToTwoCell_injective
        rw [piTwoToTwoCell_mul, ← hξ₁, hθ₁, hη₁,
          CrossedProduct.unitMulHom_hCompTwoCell_left (piTwoToTwoCell θ₁) (piTwoToTwoCell η₁),
          ← Category.assoc, CrossedProduct.conj_hCompTwoCell_piTwo_left]
      have hmid_one : (CrossedProduct.unitMulInv (e a₁.as) ≫
            CrossedProduct.hCompTwoCell φ₁Down ψ₁Down) ≫
          (CrossedProduct.hCompTwoCell φ₂Up ψ₂Up ≫ CrossedProduct.unitMulHom (e a₁.as)) =
          piTwoToTwoCell ξ₁ := by
        rw [← hξ₁, CrossedProduct.hCompTwoCell_comp]; simp [Category.assoc]
      have htop_one : CrossedProduct.hCompTwoCell (φ₁Up ≫ piTwoToTwoCell (Ψ.mapOp u₁ θ₁))
            (ψ₁Up ≫ piTwoToTwoCell (Ψ.mapOp u₁ η₁)) ≫
          CrossedProduct.unitMulHom (e a₀.as) =
          (CrossedProduct.hCompTwoCell φ₁Up ψ₁Up ≫ CrossedProduct.unitMulHom (e a₀.as)) ≫
            piTwoToTwoCell (Ψ.mapOp u₁ ξ₁) := by
        rw [hξ_eq, piTwoToTwoCell_mul, CrossedProduct.hCompTwoCell_comp]
        have hfac : CrossedProduct.hCompTwoCell (piTwoToTwoCell (Ψ.mapOp u₁ θ₁))
            (piTwoToTwoCell (Ψ.mapOp u₁ η₁)) =
            CrossedProduct.hCompTwoCell (piTwoToTwoCell (Ψ.mapOp u₁ θ₁))
                (𝟙 (⟨e a₀.as, e a₀.as, 𝟙 (e a₀.as)⟩ : OneCell B)) ≫
              CrossedProduct.hCompTwoCell (𝟙 (⟨e a₀.as, e a₀.as, 𝟙 (e a₀.as)⟩ : OneCell B))
                (piTwoToTwoCell (Ψ.mapOp u₁ η₁)) := by
          ext; simp [CrossedProduct.hCompTwoCell_hom]
        calc (CrossedProduct.hCompTwoCell φ₁Up ψ₁Up ≫
              CrossedProduct.hCompTwoCell (piTwoToTwoCell (Ψ.mapOp u₁ θ₁))
                (piTwoToTwoCell (Ψ.mapOp u₁ η₁))) ≫
              CrossedProduct.unitMulHom (e a₀.as)
            = CrossedProduct.hCompTwoCell φ₁Up ψ₁Up ≫
                ((CrossedProduct.unitMulHom (e a₀.as) ≫
                  CrossedProduct.unitMulInv (e a₀.as)) ≫
                CrossedProduct.hCompTwoCell (piTwoToTwoCell (Ψ.mapOp u₁ θ₁)) (𝟙 _) ≫
                (CrossedProduct.unitMulHom (e a₀.as) ≫
                  CrossedProduct.unitMulInv (e a₀.as)) ≫
                CrossedProduct.hCompTwoCell (𝟙 _) (piTwoToTwoCell (Ψ.mapOp u₁ η₁))) ≫
                CrossedProduct.unitMulHom (e a₀.as) := by
                rw [hfac]; simp [Category.assoc]
          _ = (CrossedProduct.hCompTwoCell φ₁Up ψ₁Up ≫ CrossedProduct.unitMulHom (e a₀.as)) ≫
                (CrossedProduct.unitMulInv (e a₀.as) ≫
                CrossedProduct.hCompTwoCell (piTwoToTwoCell (Ψ.mapOp u₁ θ₁)) (𝟙 _) ≫
                CrossedProduct.unitMulHom (e a₀.as)) ≫
                (CrossedProduct.unitMulInv (e a₀.as) ≫
                CrossedProduct.hCompTwoCell (𝟙 _) (piTwoToTwoCell (Ψ.mapOp u₁ η₁)) ≫
                CrossedProduct.unitMulHom (e a₀.as)) := by
                simp only [Category.assoc]
          _ = _ := by
                rw [CrossedProduct.conj_hCompTwoCell_piTwo_left,
                  CrossedProduct.conj_hCompTwoCell_piTwo_right]
      calc (oneCellToOpCrossed e Ψ).map
            (CrossedProduct.hCompTwoCell (φ₁Up ≫ piTwoToTwoCell (Ψ.mapOp u₁ θ₁))
                (ψ₁Up ≫ piTwoToTwoCell (Ψ.mapOp u₁ η₁)) ≫
              CrossedProduct.unitMulHom (e a₀.as)) ≫
            (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom (u₁ ≫ u₂) 1) ≫
            (oneCellToOpCrossed e Ψ).map
              (CrossedProduct.unitMulInv (e a₂.as) ≫
                CrossedProduct.hCompTwoCell φ₂Down ψ₂Down)
          = (oneCellToOpCrossed e Ψ).map
              (CrossedProduct.hCompTwoCell φ₁Up ψ₁Up ≫ CrossedProduct.unitMulHom (e a₀.as)) ≫
              ((oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp u₁ ξ₁)) ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1)) ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1) ≫
              (oneCellToOpCrossed e Ψ).map
                (CrossedProduct.unitMulInv (e a₂.as) ≫
                  CrossedProduct.hCompTwoCell φ₂Down ψ₂Down) := by
              rw [htop_one, ← hmk_comp, Functor.map_comp, Functor.map_comp]
              simp [Category.assoc]
        _ = (oneCellToOpCrossed e Ψ).map
              (CrossedProduct.hCompTwoCell φ₁Up ψ₁Up ≫ CrossedProduct.unitMulHom (e a₀.as)) ≫
              ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₁ 1) ≫
              (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell ξ₁)) ≫
              (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₂ 1) ≫
              (oneCellToOpCrossed e Ψ).map
                (CrossedProduct.unitMulInv (e a₂.as) ≫
                  CrossedProduct.hCompTwoCell φ₂Down ψ₂Down) := by
              rw [hslideξ]
        _ = _ := by rw [← hmid_one, Functor.map_comp]; simp [Category.assoc]

/-- Left vertical unit law for `vCompCell`. -/
lemma vIdCell_vCompCell {a b a' b' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M') :
    HEq (vCompCell (vIdCell M) α) α :=
  sqCell_heq rfl (Category.id_comp u) (Category.id_comp v) rfl
    (heq_of_eq (by rw [vCompCell_val, vIdCell_val, Category.id_comp]))

/-- Right vertical unit law for `vCompCell`. -/
lemma vCompCell_vIdCell {a b a' b' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M') :
    HEq (vCompCell α (vIdCell M')) α :=
  sqCell_heq rfl (Category.comp_id u) (Category.comp_id v) rfl
    (heq_of_eq (by rw [vCompCell_val, vIdCell_val, Category.comp_id]))

/-- Vertical associativity law for `vCompCell`. -/
lemma vCompCell_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : OpCrossedProduct V B e Ψ}
    {M₀ : e a₀.as ⟶ e b₀.as} {M₁ : e a₁.as ⟶ e b₁.as}
    {M₂ : e a₂.as ⟶ e b₂.as} {M₃ : e a₃.as ⟶ e b₃.as}
    {u₀ : a₀.as ⟶ a₁.as} {v₀ : b₀.as ⟶ b₁.as}
    {u₁ : a₁.as ⟶ a₂.as} {v₁ : b₁.as ⟶ b₂.as}
    {u₂ : a₂.as ⟶ a₃.as} {v₂ : b₂.as ⟶ b₃.as}
    (α : SqCell (e := e) (Ψ := Ψ) M₀ u₀ v₀ M₁)
    (β : SqCell (e := e) (Ψ := Ψ) M₁ u₁ v₁ M₂)
    (γ : SqCell (e := e) (Ψ := Ψ) M₂ u₂ v₂ M₃) :
    HEq (vCompCell (vCompCell α β) γ) (vCompCell α (vCompCell β γ)) :=
  sqCell_heq rfl (Category.assoc u₀ u₁ u₂) (Category.assoc v₀ v₁ v₂) rfl
    (heq_of_eq (by
      rw [vCompCell_val, vCompCell_val, vCompCell_val, vCompCell_val, Category.assoc]))

/-- Horizontal identity square on a vertical identity equals the vertical identity square. -/
lemma ofHId_id (a : OpCrossedProduct V B e Ψ) :
    ofHId (e := e) (Ψ := Ψ) (𝟙 a.as) = vIdCell (𝟙 (e a.as)) :=
  SqCell.ext (by
    rw [ofHId_val, vIdCell_val, ← PiTwoOpGrothendieck.id_eq, CategoryTheory.Functor.map_id]; rfl)

/-- Horizontal identity squares preserve vertical composition. -/
lemma ofHId_comp {a a' a'' : OpCrossedProduct V B e Ψ}
    (u : a.as ⟶ a'.as) (u' : a'.as ⟶ a''.as) :
    ofHId (e := e) (Ψ := Ψ) (u ≫ u') = vCompCell (ofHId u) (ofHId u') :=
  SqCell.ext (by
    rw [ofHId_val, vCompCell_val, ofHId_val, ofHId_val,
      ← Functor.map_comp, PiTwoOpGrothendieck.comp_eq, map_one, one_mul])

/-- Horizontal composition of vertical identity squares equals the vertical identity square. -/
lemma hCompCell_vIdCell {a b c : OpCrossedProduct V B e Ψ}
    (M : e a.as ⟶ e b.as) (N : e b.as ⟶ e c.as) :
    hCompCell (vIdCell (e := e) (Ψ := Ψ) M) (vIdCell N) = vIdCell (M ≫ N) :=
  SqCell.ext (by
    have hM : (oneCellToOpCrossed e Ψ).map (𝟙 (⟨e a.as, e b.as, M⟩ : OneCell B)) =
        (vIdCell M).val := by
      rw [vIdCell_val]; exact CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) _
    have hN : (oneCellToOpCrossed e Ψ).map (𝟙 (⟨e b.as, e c.as, N⟩ : OneCell B)) =
        (vIdCell N).val := by
      rw [vIdCell_val]; exact CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) _
    exact (hCompCell_val_of_oneCell (vIdCell M) (vIdCell N) (𝟙 _) (𝟙 _) hM hN).trans
      ((congrArg (oneCellToOpCrossed e Ψ).map (CrossedProduct.hCompTwoCell_id M N)).trans
        ((CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) _).trans
          (vIdCell_val _).symm)))

/-- Strict double category structure on `OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$). -/
@[implicit_reducible]
noncomputable instance instStrictDoubleCategory :
    StrictDoubleCategory.{max u₁ u₂ v₁ v₂ w, v₁, v₂} (OpCrossedProduct V B e Ψ) where
  Pro a b := e a.as ⟶ e b.as
  hId a := 𝟙 (e a.as)
  hComp M N := M ≫ N
  hId_hComp M := Strict.id_comp M
  hComp_hId M := Strict.comp_id M
  hComp_assoc M N P := Strict.assoc M N P
  Sq := SqCell (e := e) (Ψ := Ψ)
  vIdSq := vIdCell
  vCompSq := vCompCell
  vIdSq_vCompSq α := vIdCell_vCompCell α
  vCompSq_vIdSq α := vCompCell_vIdCell α
  vCompSq_assoc α β γ := vCompCell_assoc α β γ
  hIdSq {_ _} u := ofHId (e := e) (Ψ := Ψ) u
  hIdSq_id a := ofHId_id a
  hIdSq_comp {a a' a''} u u' :=
    let u₀ : a.as ⟶ a'.as := u
    let u₀' : a'.as ⟶ a''.as := u'
    ofHId_comp (e := e) (Ψ := Ψ) u₀ u₀'
  hCompSq := hCompCell
  hIdSq_hCompSq α := hId_hCompCell_left α
  hCompSq_hIdSq α := hCompCell_right_id α
  hCompSq_assoc α β γ := hCompCell_assoc α β γ
  hCompSq_vIdSq M N := hCompCell_vIdCell M N
  interchange α₁ α₂ γ₁ γ₂ := hCompCell_interchange α₁ α₂ γ₁ γ₂

end DoubleCategory

end OpCrossedProduct

end Papers.arxiv_2310_18673
