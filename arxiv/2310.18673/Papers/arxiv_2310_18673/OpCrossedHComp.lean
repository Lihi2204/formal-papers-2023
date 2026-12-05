/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.OpCrossedProductBase

/-!
# Horizontal Composition for the Opindexing Crossed-Product Double Category

Defines normal-form whiskering on `OpCrossedNormalCat e Ψ`, proves invariance under the
quotient relation `CrossedNormalBaseRel` in `OpCrossedNormalBase e Ψ`, and constructs canonical
horizontal composition `hCompCanon` and square composition `hCompCell` for
`OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$).

## Main declarations

- `OpCrossedProduct.hCompCanon`, `OpCrossedProduct.hCompCanon_def`:
  canonical normal-form horizontal composition in `OpCrossedSquareCat e Ψ`.
- `OpCrossedProduct.hCompCanon_congr_left`, `OpCrossedProduct.hCompCanon_congr_right`:
  well-definedness of `hCompCanon` modulo `OpCrossedSquareCat` equivalence.
- `OpCrossedProduct.hCompCell`, `OpCrossedProduct.hCompCell_val_of_oneCell`,
  `OpCrossedProduct.hCompCell_val_of_canon`:
  horizontal composition of `SqCell`s and its normal-form characterizations.

## Source correspondence

Formalizes horizontal composition in the dual `π₂`-opindexing construction of Section 4
(`\label{sec:internalizationsendindex}`, note at lines 2813–2814) of
`arXiv:2310.18673` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u₁ u₂

namespace OpCrossedProduct

section HorizontalComposition

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Ψ : PiTwoOpindexing V B e}

omit [Strict B] in
private lemma twoCellHom_mk_eq {M₁ M₂ : OneCell B} (f : M₁ ⟶ M₂)
    (hsrc : M₁.src = M₂.src) (htgt : M₁.tgt = M₂.tgt)
    {h' : hsrc ▸ htgt ▸ M₁.hom ⟶ M₂.hom} (hh : h' = f.hom) :
    TwoCellHom.mk hsrc htgt h' = f := by
  cases f; cases hh; rfl

private lemma hCompTwoCell_comp_left_unitMulHom {x : B} {M N : x ⟶ x}
    (φUp : (⟨x, x, M⟩ : OneCell B) ⟶ ⟨x, x, 𝟙 x⟩) (θ : PiTwo B x)
    (ψUp : (⟨x, x, N⟩ : OneCell B) ⟶ ⟨x, x, 𝟙 x⟩) :
    CrossedProduct.hCompTwoCell (φUp ≫ piTwoToTwoCell θ) ψUp ≫ CrossedProduct.unitMulHom x =
      (CrossedProduct.hCompTwoCell φUp ψUp ≫ CrossedProduct.unitMulHom x) ≫
        piTwoToTwoCell θ := by
  have hfac1 : CrossedProduct.hCompTwoCell (φUp ≫ piTwoToTwoCell θ) ψUp =
      CrossedProduct.hCompTwoCell φUp (𝟙 _) ≫
        CrossedProduct.hCompTwoCell (piTwoToTwoCell θ) ψUp := by
    rw [← CrossedProduct.hCompTwoCell_comp, Category.id_comp ψUp]
  have hfac2 : CrossedProduct.hCompTwoCell φUp ψUp =
      CrossedProduct.hCompTwoCell φUp (𝟙 _) ≫ CrossedProduct.hCompTwoCell (𝟙 _) ψUp := by
    rw [← CrossedProduct.hCompTwoCell_comp, Category.comp_id φUp, Category.id_comp ψUp]
  rw [hfac1, Category.assoc, CrossedProduct.unitMulHom_hCompTwoCell_right, hfac2]
  simp only [Category.assoc]

private lemma hCompTwoCell_comp_right_unitMulHom {x : B} {M N : x ⟶ x}
    (φUp : (⟨x, x, M⟩ : OneCell B) ⟶ ⟨x, x, 𝟙 x⟩)
    (ψUp : (⟨x, x, N⟩ : OneCell B) ⟶ ⟨x, x, 𝟙 x⟩) (θ : PiTwo B x) :
    CrossedProduct.hCompTwoCell φUp (ψUp ≫ piTwoToTwoCell θ) ≫ CrossedProduct.unitMulHom x =
      (CrossedProduct.hCompTwoCell φUp ψUp ≫ CrossedProduct.unitMulHom x) ≫
        piTwoToTwoCell θ := by
  have hfac : CrossedProduct.hCompTwoCell φUp (ψUp ≫ piTwoToTwoCell θ) =
      CrossedProduct.hCompTwoCell φUp ψUp ≫
        CrossedProduct.hCompTwoCell (𝟙 _) (piTwoToTwoCell θ) := by
    rw [← CrossedProduct.hCompTwoCell_comp, Category.comp_id φUp]
  rw [hfac, Category.assoc, CrossedProduct.unitMulHom_hCompTwoCell_left,
    CrossedProduct.hCompTwoCell_id]
  simp only [Category.id_comp, Category.assoc]

private lemma unitMulInv_hCompTwoCell_comp_left {x : B} {M' N' : x ⟶ x}
    (θ : PiTwo B x) (φDown : (⟨x, x, 𝟙 x⟩ : OneCell B) ⟶ ⟨x, x, M'⟩)
    (ψDown : (⟨x, x, 𝟙 x⟩ : OneCell B) ⟶ ⟨x, x, N'⟩) :
    CrossedProduct.unitMulInv x ≫ CrossedProduct.hCompTwoCell (piTwoToTwoCell θ ≫ φDown) ψDown =
      piTwoToTwoCell θ ≫
        (CrossedProduct.unitMulInv x ≫ CrossedProduct.hCompTwoCell φDown ψDown) := by
  have hfac1 : CrossedProduct.hCompTwoCell (piTwoToTwoCell θ ≫ φDown) ψDown =
      CrossedProduct.hCompTwoCell (piTwoToTwoCell θ) ψDown ≫
        CrossedProduct.hCompTwoCell φDown (𝟙 _) := by
    rw [← CrossedProduct.hCompTwoCell_comp, Category.comp_id ψDown]
  have hfac2 : CrossedProduct.hCompTwoCell φDown ψDown =
      CrossedProduct.hCompTwoCell (𝟙 _) ψDown ≫ CrossedProduct.hCompTwoCell φDown (𝟙 _) := by
    rw [← CrossedProduct.hCompTwoCell_comp, Category.id_comp φDown, Category.comp_id ψDown]
  rw [hfac1, ← Category.assoc, CrossedProduct.unitMulInv_hCompTwoCell_right, hfac2]
  simp only [Category.assoc]

private lemma unitMulInv_hCompTwoCell_comp_right {x : B} {M' N' : x ⟶ x}
    (φDown : (⟨x, x, 𝟙 x⟩ : OneCell B) ⟶ ⟨x, x, M'⟩)
    (θ : PiTwo B x) (ψDown : (⟨x, x, 𝟙 x⟩ : OneCell B) ⟶ ⟨x, x, N'⟩) :
    CrossedProduct.unitMulInv x ≫ CrossedProduct.hCompTwoCell φDown (piTwoToTwoCell θ ≫ ψDown) =
      piTwoToTwoCell θ ≫
        (CrossedProduct.unitMulInv x ≫ CrossedProduct.hCompTwoCell φDown ψDown) := by
  have hfac : CrossedProduct.hCompTwoCell φDown (piTwoToTwoCell θ ≫ ψDown) =
      CrossedProduct.hCompTwoCell (𝟙 _) (piTwoToTwoCell θ) ≫
        CrossedProduct.hCompTwoCell φDown ψDown := by
    rw [← CrossedProduct.hCompTwoCell_comp, Category.id_comp φDown]
  rw [hfac, ← Category.assoc, CrossedProduct.unitMulInv_hCompTwoCell_left,
    CrossedProduct.hCompTwoCell_id]
  simp only [Category.comp_id, Category.assoc]

private def whiskerLeftNormalPreOp {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩) :
    CrossedNormalPreHom
        (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
        (Opposite.op ⟨e a', e a', M'⟩) (Opposite.op ⟨e a, e a, M⟩) →
      CrossedNormalPreHom
        (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
        (Opposite.op ⟨e a', e a', M' ≫ N'⟩) (Opposite.op ⟨e a, e a, M ≫ N⟩)
  | .inl φOp =>
      let φ : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩ := φOp.unop
      have haa' : a = a' := e.injective φ.hsrc
      let ψDown' : (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩ :=
        TwoCellHom.mk (by rw [haa']) (by rw [haa']) (eqToHom (by subst haa'; rfl) ≫ ψDown.hom)
      .inl (CrossedProduct.hCompTwoCell φ (ψUp ≫ ψDown')).op
  | .inr ⟨d₂, d₁, φDownOp, gOp, φUpOp⟩ => by
      have hd₂ : d₂ = Opposite.op a' :=
        Opposite.unop_injective (e.injective φDownOp.unop.htgt)
      have hd₁ : d₁ = Opposite.op a :=
        Opposite.unop_injective (e.injective φUpOp.unop.hsrc).symm
      subst hd₂ hd₁
      exact .inr ⟨Opposite.op a', Opposite.op a,
        (CrossedProduct.unitMulInv (e a') ≫
          CrossedProduct.hCompTwoCell φDownOp.unop ψDown).op,
        gOp,
        (CrossedProduct.hCompTwoCell φUpOp.unop ψUp ≫
          CrossedProduct.unitMulHom (e a)).op⟩

private lemma whiskerLeftNormalPreOp_respects {a a' : V} {M N : e a ⟶ e a}
    {M' N' : e a' ⟶ e a'}
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    {x₁ x₂ : CrossedNormalPreHom
      (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (Opposite.op ⟨e a', e a', M'⟩) (Opposite.op ⟨e a, e a, M⟩)}
    (h : CrossedNormalBaseRel Ψ.toFunctor
      (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (bwdEndEquiv e Ψ) (Opposite.op ⟨e a', e a', M'⟩) (Opposite.op ⟨e a, e a, M⟩) x₁ x₂) :
    (Quot.mk (CrossedNormalBaseRel Ψ.toFunctor
        (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
        (bwdEndEquiv e Ψ) (Opposite.op ⟨e a', e a', M' ≫ N'⟩)
        (Opposite.op ⟨e a, e a, M ≫ N⟩))
      (whiskerLeftNormalPreOp ψUp ψDown x₁)) =
      Quot.mk _ (whiskerLeftNormalPreOp ψUp ψDown x₂) := by
  cases h with
  | inl_comp d φDownOp φUpOp =>
    let φDown₀ : (⟨e d.unop, e d.unop, 𝟙 (e d.unop)⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩ :=
      φDownOp.unop
    let φUp₀ : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e d.unop, e d.unop, 𝟙 (e d.unop)⟩ :=
      φUpOp.unop
    have hd₁ : d = Opposite.op a := Opposite.unop_injective (e.injective φUp₀.hsrc).symm
    subst hd₁
    have haa' : a = a' := e.injective φDown₀.htgt
    subst haa'
    have h1 : CrossedProduct.hCompTwoCell (φUp₀ ≫ φDown₀) (ψUp ≫ ψDown) =
        (CrossedProduct.hCompTwoCell φUp₀ ψUp ≫ CrossedProduct.unitMulHom (e a)) ≫
          (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown₀ ψDown) := by
      rw [CrossedProduct.hCompTwoCell_comp, Category.assoc,
        ← Category.assoc (CrossedProduct.unitMulHom (e a)), CrossedProduct.unitMulHom_comp_inv]
      simp only [Category.id_comp]
    have hψ : (TwoCellHom.mk rfl rfl (eqToHom rfl ≫ ψDown.hom) :
        (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a, e a, N'⟩) = ψDown :=
      twoCellHom_mk_eq ψDown rfl rfl (by simp)
    have hLval : whiskerLeftNormalPreOp ψUp ψDown (.inl (φDownOp ≫ φUpOp)) =
        .inl ((CrossedProduct.hCompTwoCell φUp₀ ψUp ≫ CrossedProduct.unitMulHom (e a)) ≫
          (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown₀ ψDown)).op := by
      dsimp only [whiskerLeftNormalPreOp]
      change Sum.inl (CrossedProduct.hCompTwoCell (φDownOp ≫ φUpOp).unop
          (ψUp ≫ TwoCellHom.mk rfl rfl (eqToHom rfl ≫ ψDown.hom) :
            (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, N'⟩)).op = _
      rw [show (φDownOp ≫ φUpOp).unop = φUp₀ ≫ φDown₀ from rfl, hψ, h1]
    have hRval : whiskerLeftNormalPreOp ψUp ψDown
          (.inr ⟨Opposite.op a, Opposite.op a, φDownOp, 𝟙 (Opposite.op a), φUpOp⟩) =
        .inr ⟨Opposite.op a, Opposite.op a,
          (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown₀ ψDown).op,
          𝟙 (Opposite.op a),
          (CrossedProduct.hCompTwoCell φUp₀ ψUp ≫ CrossedProduct.unitMulHom (e a)).op⟩ := rfl
    rw [hLval, hRval, op_comp]
    exact Quot.sound (CrossedNormalBaseRel.inl_comp (Φ := Ψ.toFunctor)
      (cObj := fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (endEquiv := bwdEndEquiv e Ψ) (M₁ := Opposite.op ⟨e a, e a, M' ≫ N'⟩)
      (M₂ := Opposite.op ⟨e a, e a, M ≫ N⟩) (Opposite.op a)
      (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown₀ ψDown).op
      (CrossedProduct.hCompTwoCell φUp₀ ψUp ≫ CrossedProduct.unitMulHom (e a)).op)
  | slide d₂ d₁ φDownOp θ gOp φUpOp =>
    let φDown₀ : (⟨e d₂.unop, e d₂.unop, 𝟙 (e d₂.unop)⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩ :=
      φDownOp.unop
    let φUp₀ : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e d₁.unop, e d₁.unop, 𝟙 (e d₁.unop)⟩ :=
      φUpOp.unop
    have hd₂ : d₂ = Opposite.op a' := Opposite.unop_injective (e.injective φDown₀.htgt)
    have hd₁ : d₁ = Opposite.op a := Opposite.unop_injective (e.injective φUp₀.hsrc).symm
    subst hd₂ hd₁
    let θ' : PiTwo B (e a') := θ
    let θ'' : PiTwo B (e a) := Ψ.toFunctor.map gOp θ
    have hD : (φDownOp ≫ (bwdEndEquiv e Ψ (Opposite.op a') θ).asHom).unop =
        piTwoToTwoCell θ' ≫ φDown₀ := by
      rw [unop_comp, bwdEndEquiv_asHom]; rfl
    have hU : ((bwdEndEquiv e Ψ (Opposite.op a) (Ψ.toFunctor.map gOp θ)).asHom ≫ φUpOp).unop =
        φUp₀ ≫ piTwoToTwoCell θ'' := by
      rw [unop_comp, bwdEndEquiv_asHom]; rfl
    have hR' : (CrossedProduct.unitMulInv (e a') ≫
          CrossedProduct.hCompTwoCell
            (φDownOp ≫ (bwdEndEquiv e Ψ (Opposite.op a') θ).asHom).unop ψDown).op =
        (CrossedProduct.unitMulInv (e a') ≫ CrossedProduct.hCompTwoCell φDown₀ ψDown).op ≫
          (bwdEndEquiv e Ψ (Opposite.op a') θ).asHom := by
      rw [hD, unitMulInv_hCompTwoCell_comp_left θ' φDown₀ ψDown, op_comp, bwdEndEquiv_asHom]; rfl
    have hL' : (CrossedProduct.hCompTwoCell
          ((bwdEndEquiv e Ψ (Opposite.op a) (Ψ.toFunctor.map gOp θ)).asHom ≫ φUpOp).unop
            ψUp ≫ CrossedProduct.unitMulHom (e a)).op =
        (bwdEndEquiv e Ψ (Opposite.op a) (Ψ.toFunctor.map gOp θ)).asHom ≫
          (CrossedProduct.hCompTwoCell φUp₀ ψUp ≫ CrossedProduct.unitMulHom (e a)).op := by
      rw [hU, hCompTwoCell_comp_left_unitMulHom φUp₀ θ'' ψUp, op_comp, bwdEndEquiv_asHom]; rfl
    dsimp only [whiskerLeftNormalPreOp]
    rw [hR', hL']
    exact Quot.sound (CrossedNormalBaseRel.slide (Φ := Ψ.toFunctor)
      (cObj := fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (endEquiv := bwdEndEquiv e Ψ) (M₁ := Opposite.op ⟨e a', e a', M' ≫ N'⟩)
      (M₂ := Opposite.op ⟨e a, e a, M ≫ N⟩) (Opposite.op a') (Opposite.op a)
      (CrossedProduct.unitMulInv (e a') ≫ CrossedProduct.hCompTwoCell φDown₀ ψDown).op θ gOp
      (CrossedProduct.hCompTwoCell φUp₀ ψUp ≫ CrossedProduct.unitMulHom (e a)).op)

private def whiskerRightNormalPreOp {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩) :
    CrossedNormalPreHom
        (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
        (Opposite.op ⟨e a', e a', N'⟩) (Opposite.op ⟨e a, e a, N⟩) →
      CrossedNormalPreHom
        (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
        (Opposite.op ⟨e a', e a', M' ≫ N'⟩) (Opposite.op ⟨e a, e a, M ≫ N⟩)
  | .inl ψOp =>
      let ψ : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩ := ψOp.unop
      have haa' : a = a' := e.injective ψ.hsrc
      let φDown' : (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩ :=
        TwoCellHom.mk (by rw [haa']) (by rw [haa']) (eqToHom (by subst haa'; rfl) ≫ φDown.hom)
      .inl (CrossedProduct.hCompTwoCell (φUp ≫ φDown') ψ).op
  | .inr ⟨d₂, d₁, ψDownOp, gOp, ψUpOp⟩ => by
      have hd₂ : d₂ = Opposite.op a' :=
        Opposite.unop_injective (e.injective ψDownOp.unop.htgt)
      have hd₁ : d₁ = Opposite.op a :=
        Opposite.unop_injective (e.injective ψUpOp.unop.hsrc).symm
      subst hd₂ hd₁
      exact .inr ⟨Opposite.op a', Opposite.op a,
        (CrossedProduct.unitMulInv (e a') ≫
          CrossedProduct.hCompTwoCell φDown ψDownOp.unop).op,
        gOp,
        (CrossedProduct.hCompTwoCell φUp ψUpOp.unop ≫
          CrossedProduct.unitMulHom (e a)).op⟩

private lemma whiskerRightNormalPreOp_respects {a a' : V} {M N : e a ⟶ e a}
    {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    {x₁ x₂ : CrossedNormalPreHom
      (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (Opposite.op ⟨e a', e a', N'⟩) (Opposite.op ⟨e a, e a, N⟩)}
    (h : CrossedNormalBaseRel Ψ.toFunctor
      (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (bwdEndEquiv e Ψ) (Opposite.op ⟨e a', e a', N'⟩) (Opposite.op ⟨e a, e a, N⟩) x₁ x₂) :
    (Quot.mk (CrossedNormalBaseRel Ψ.toFunctor
        (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
        (bwdEndEquiv e Ψ) (Opposite.op ⟨e a', e a', M' ≫ N'⟩)
        (Opposite.op ⟨e a, e a, M ≫ N⟩))
      (whiskerRightNormalPreOp φUp φDown x₁)) =
      Quot.mk _ (whiskerRightNormalPreOp φUp φDown x₂) := by
  cases h with
  | inl_comp d ψDownOp ψUpOp =>
    let ψDown₀ : (⟨e d.unop, e d.unop, 𝟙 (e d.unop)⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩ :=
      ψDownOp.unop
    let ψUp₀ : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e d.unop, e d.unop, 𝟙 (e d.unop)⟩ :=
      ψUpOp.unop
    have hd₁ : d = Opposite.op a := Opposite.unop_injective (e.injective ψUp₀.hsrc).symm
    subst hd₁
    have haa' : a = a' := e.injective ψDown₀.htgt
    subst haa'
    have h1 : CrossedProduct.hCompTwoCell (φUp ≫ φDown) (ψUp₀ ≫ ψDown₀) =
        (CrossedProduct.hCompTwoCell φUp ψUp₀ ≫ CrossedProduct.unitMulHom (e a)) ≫
          (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown ψDown₀) := by
      rw [CrossedProduct.hCompTwoCell_comp, Category.assoc,
        ← Category.assoc (CrossedProduct.unitMulHom (e a)), CrossedProduct.unitMulHom_comp_inv]
      simp only [Category.id_comp]
    have hφ : (TwoCellHom.mk rfl rfl (eqToHom rfl ≫ φDown.hom) :
        (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a, e a, M'⟩) = φDown :=
      twoCellHom_mk_eq φDown rfl rfl (by simp)
    have hLval : whiskerRightNormalPreOp φUp φDown (.inl (ψDownOp ≫ ψUpOp)) =
        .inl ((CrossedProduct.hCompTwoCell φUp ψUp₀ ≫ CrossedProduct.unitMulHom (e a)) ≫
          (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown ψDown₀)).op := by
      dsimp only [whiskerRightNormalPreOp]
      change Sum.inl
        (CrossedProduct.hCompTwoCell
          ((φUp ≫ TwoCellHom.mk rfl rfl (eqToHom rfl ≫ φDown.hom)) :
            (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, M'⟩)
          (ψDownOp ≫ ψUpOp).unop).op = _
      rw [show (ψDownOp ≫ ψUpOp).unop = ψUp₀ ≫ ψDown₀ from rfl, hφ, h1]
    have hRval : whiskerRightNormalPreOp φUp φDown
          (.inr ⟨Opposite.op a, Opposite.op a, ψDownOp, 𝟙 (Opposite.op a), ψUpOp⟩) =
        .inr ⟨Opposite.op a, Opposite.op a,
          (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown ψDown₀).op,
          𝟙 (Opposite.op a),
          (CrossedProduct.hCompTwoCell φUp ψUp₀ ≫ CrossedProduct.unitMulHom (e a)).op⟩ := rfl
    rw [hLval, hRval, op_comp]
    exact Quot.sound (CrossedNormalBaseRel.inl_comp (Φ := Ψ.toFunctor)
      (cObj := fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (endEquiv := bwdEndEquiv e Ψ) (M₁ := Opposite.op ⟨e a, e a, M' ≫ N'⟩)
      (M₂ := Opposite.op ⟨e a, e a, M ≫ N⟩) (Opposite.op a)
      (CrossedProduct.unitMulInv (e a) ≫ CrossedProduct.hCompTwoCell φDown ψDown₀).op
      (CrossedProduct.hCompTwoCell φUp ψUp₀ ≫ CrossedProduct.unitMulHom (e a)).op)
  | slide d₂ d₁ ψDownOp θ gOp ψUpOp =>
    let ψDown₀ : (⟨e d₂.unop, e d₂.unop, 𝟙 (e d₂.unop)⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩ :=
      ψDownOp.unop
    let ψUp₀ : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e d₁.unop, e d₁.unop, 𝟙 (e d₁.unop)⟩ :=
      ψUpOp.unop
    have hd₂ : d₂ = Opposite.op a' := Opposite.unop_injective (e.injective ψDown₀.htgt)
    have hd₁ : d₁ = Opposite.op a := Opposite.unop_injective (e.injective ψUp₀.hsrc).symm
    subst hd₂ hd₁
    let θ' : PiTwo B (e a') := θ
    let θ'' : PiTwo B (e a) := Ψ.toFunctor.map gOp θ
    have hD : (ψDownOp ≫ (bwdEndEquiv e Ψ (Opposite.op a') θ).asHom).unop =
        piTwoToTwoCell θ' ≫ ψDown₀ := by
      rw [unop_comp, bwdEndEquiv_asHom]; rfl
    have hU : ((bwdEndEquiv e Ψ (Opposite.op a) (Ψ.toFunctor.map gOp θ)).asHom ≫ ψUpOp).unop =
        ψUp₀ ≫ piTwoToTwoCell θ'' := by
      rw [unop_comp, bwdEndEquiv_asHom]; rfl
    have hR' : (CrossedProduct.unitMulInv (e a') ≫
          CrossedProduct.hCompTwoCell φDown
            (ψDownOp ≫ (bwdEndEquiv e Ψ (Opposite.op a') θ).asHom).unop).op =
        (CrossedProduct.unitMulInv (e a') ≫ CrossedProduct.hCompTwoCell φDown ψDown₀).op ≫
          (bwdEndEquiv e Ψ (Opposite.op a') θ).asHom := by
      rw [hD, unitMulInv_hCompTwoCell_comp_right φDown θ' ψDown₀, op_comp, bwdEndEquiv_asHom]; rfl
    have hL' : (CrossedProduct.hCompTwoCell φUp
          ((bwdEndEquiv e Ψ (Opposite.op a) (Ψ.toFunctor.map gOp θ)).asHom ≫ ψUpOp).unop ≫
            CrossedProduct.unitMulHom (e a)).op =
        (bwdEndEquiv e Ψ (Opposite.op a) (Ψ.toFunctor.map gOp θ)).asHom ≫
          (CrossedProduct.hCompTwoCell φUp ψUp₀ ≫ CrossedProduct.unitMulHom (e a)).op := by
      rw [hU, hCompTwoCell_comp_right_unitMulHom φUp ψUp₀ θ'', op_comp, bwdEndEquiv_asHom]; rfl
    dsimp only [whiskerRightNormalPreOp]
    rw [hR', hL']
    exact Quot.sound (CrossedNormalBaseRel.slide (Φ := Ψ.toFunctor)
      (cObj := fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
      (endEquiv := bwdEndEquiv e Ψ) (M₁ := Opposite.op ⟨e a', e a', M' ≫ N'⟩)
      (M₂ := Opposite.op ⟨e a, e a, M ≫ N⟩) (Opposite.op a') (Opposite.op a)
      (CrossedProduct.unitMulInv (e a') ≫ CrossedProduct.hCompTwoCell φDown ψDown₀).op θ gOp
      (CrossedProduct.hCompTwoCell φUp ψUp₀ ≫ CrossedProduct.unitMulHom (e a)).op)

/-- Canonical horizontal composition of two `.inr` decompositions on equal endpoints `a = b = c`
and `a' = b' = c'`. -/
noncomputable def hCompCanon {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    (v : a ⟶ a') :
    (oneCellToOpCrossed e Ψ).obj ⟨e a, e a, M ≫ N⟩ ⟶
      (oneCellToOpCrossed e Ψ).obj ⟨e a', e a', M' ≫ N'⟩ :=
  (oneCellToOpCrossed e Ψ).map (CrossedProduct.hCompTwoCell φUp ψUp ≫
      CrossedProduct.unitMulHom (e a)) ≫
    (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
    (oneCellToOpCrossed e Ψ).map (CrossedProduct.unitMulInv (e a') ≫
      CrossedProduct.hCompTwoCell φDown ψDown)

/-- Definitional expansion of `hCompCanon`. -/
lemma hCompCanon_def {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    (v : a ⟶ a') :
    hCompCanon (Ψ := Ψ) φUp φDown ψUp ψDown v =
      (oneCellToOpCrossed e Ψ).map (CrossedProduct.hCompTwoCell φUp ψUp ≫
          CrossedProduct.unitMulHom (e a)) ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
        (oneCellToOpCrossed e Ψ).map (CrossedProduct.unitMulInv (e a') ≫
          CrossedProduct.hCompTwoCell φDown ψDown) := by rfl

omit [Strict B] in
private lemma opCrossedToNormal_canonical {a a' : V} {M : e a ⟶ e a} {M' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (v : a ⟶ a')
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩) :
    (opCrossedToNormal e Ψ).map
      ((oneCellToOpCrossed e Ψ).map φUp ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
        (oneCellToOpCrossed e Ψ).map φDown) =
      Quiver.Hom.op (CrossedNormalBase.homMk
        (M₁ := (⟨Opposite.op ⟨e a', e a', M'⟩⟩ : OpCrossedNormalBase e Ψ))
        (M₂ := ⟨Opposite.op ⟨e a, e a, M⟩⟩)
        (.inr ⟨Opposite.op a', Opposite.op a, φDown.op, v.op, φUp.op⟩)) := by
  have hcFun : oneCellToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ = oneCellToOpNormal e Ψ :=
    OpCrossedSquareCat.oneCellToOpCrossed_comp_pushoutLift _ _ _ _ _
  have hgFun : opGrothendieckToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ =
      opGrothendieckToOpNormal e Ψ :=
    OpCrossedSquareCat.opGrothendieckToOpCrossed_comp_pushoutLift _ _ _ _ _
  have hc1 := Functor.congr_hom hcFun φUp
  have hg := Functor.congr_hom hgFun (PiTwoOpGrothendieck.mkHom v 1)
  have hc2 := Functor.congr_hom hcFun φDown
  simp only [Functor.comp_map] at hc1 hg hc2
  change (opCrossedToNormal e Ψ).map ((oneCellToOpCrossed e Ψ).map φUp) = _ at hc1
  change (opCrossedToNormal e Ψ).map ((opGrothendieckToOpCrossed e Ψ).map _) = _ at hg
  change (opCrossedToNormal e Ψ).map ((oneCellToOpCrossed e Ψ).map φDown) = _ at hc2
  rw [Functor.map_comp, Functor.map_comp, hc1, hg, hc2]
  repeat erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Quiver.Hom.unop_inj
  change (CrossedNormalBase.homMk (.inl φDown.op) :
      (⟨Opposite.op ⟨e a', e a', M'⟩⟩ : OpCrossedNormalBase e Ψ) ⟶ _) ≫
    CrossedNormalBase.homMk (.inr ⟨Opposite.op a', Opposite.op a, 𝟙 _, v.op,
      (bwdEndEquiv e Ψ (Opposite.op a) 1).asHom⟩) ≫
    CrossedNormalBase.homMk (.inl φUp.op) =
    CrossedNormalBase.homMk (.inr ⟨Opposite.op a', Opposite.op a, φDown.op, v.op, φUp.op⟩)
  rw [CrossedNormalBase.comp_mk, CrossedNormalBase.comp_mk]
  refine congrArg CrossedNormalBase.homMk ?_
  have hone : (bwdEndEquiv e Ψ (Opposite.op a) 1).asHom =
      𝟙 (Opposite.op (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B)) := by
    rw [map_one]; rfl
  rw [hone]
  change (Sum.inr ⟨Opposite.op a', Opposite.op a, φDown.op ≫ 𝟙 _, v.op, 𝟙 _ ≫ φUp.op⟩ :
      CrossedNormalPreHom
        (fun x : Vᵒᵖ ↦ Opposite.op (⟨e x.unop, e x.unop, 𝟙 (e x.unop)⟩ : OneCell B))
        (Opposite.op ⟨e a', e a', M'⟩) (Opposite.op ⟨e a, e a, M⟩)) =
    Sum.inr ⟨Opposite.op a', Opposite.op a, φDown.op, v.op, φUp.op⟩
  rw [Category.comp_id, Category.id_comp]

omit [Strict B] in
private lemma normalToOpCrossed_inr_mk {a a' : V} {M : e a ⟶ e a} {M' : e a' ⟶ e a'}
    (fUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (v : a ⟶ a')
    (fDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩) :
    (normalToOpCrossed e Ψ).map (Quiver.Hom.op (CrossedNormalBase.homMk
        (M₁ := (⟨Opposite.op ⟨e a', e a', M'⟩⟩ : OpCrossedNormalBase e Ψ))
        (M₂ := ⟨Opposite.op ⟨e a, e a, M⟩⟩)
        (.inr ⟨Opposite.op a', Opposite.op a, fDown.op, v.op, fUp.op⟩))) =
      (oneCellToOpCrossed e Ψ).map fUp ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
        (oneCellToOpCrossed e Ψ).map fDown := by
  change ((oneCellToOpCrossed e Ψ).op.map fDown.op ≫ eqToHom rfl ≫
    (opGrothendieckToOpCrossed e Ψ).rightOp.map (CrossedNormalBase.grothHom v.op 1) ≫
    eqToHom rfl ≫ (oneCellToOpCrossed e Ψ).op.map fUp.op).unop = _
  simp only [eqToHom_refl, Category.id_comp, unop_comp, Functor.op_map,
    Functor.rightOp_map, Quiver.Hom.unop_op]
  rfl

/-- `hCompCanon` depends only on the `OpCrossedSquareCat` morphism represented by
`(φUp, v, φDown)`. -/
theorem hCompCanon_congr_left {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    {φUp₁ φUp₂ : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩}
    {φDown₁ φDown₂ : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩}
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    (v : a ⟶ a')
    (heq : (oneCellToOpCrossed e Ψ).map φUp₁ ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
        (oneCellToOpCrossed e Ψ).map φDown₁ =
      (oneCellToOpCrossed e Ψ).map φUp₂ ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
        (oneCellToOpCrossed e Ψ).map φDown₂) :
    hCompCanon (Ψ := Ψ) φUp₁ φDown₁ ψUp ψDown v =
      hCompCanon (Ψ := Ψ) φUp₂ φDown₂ ψUp ψDown v := by
  have hquot : CrossedNormalBase.homMk
        (M₁ := (⟨Opposite.op ⟨e a', e a', M'⟩⟩ : OpCrossedNormalBase e Ψ))
        (M₂ := ⟨Opposite.op ⟨e a, e a, M⟩⟩)
        (.inr ⟨Opposite.op a', Opposite.op a, φDown₁.op, v.op, φUp₁.op⟩) =
      CrossedNormalBase.homMk
        (.inr ⟨Opposite.op a', Opposite.op a, φDown₂.op, v.op, φUp₂.op⟩) := by
    apply Quiver.Hom.op_inj
    rw [← opCrossedToNormal_canonical, ← opCrossedToNormal_canonical, heq]
  let liftOp :
      ((⟨Opposite.op ⟨e a', e a', M'⟩⟩ : OpCrossedNormalBase e Ψ) ⟶
        ⟨Opposite.op ⟨e a, e a, M⟩⟩) →
      ((⟨Opposite.op ⟨e a', e a', M' ≫ N'⟩⟩ : OpCrossedNormalBase e Ψ) ⟶
        ⟨Opposite.op ⟨e a, e a, M ≫ N⟩⟩) :=
    Quot.lift (fun x ↦ CrossedNormalBase.homMk
        (M₁ := (⟨Opposite.op ⟨e a', e a', M' ≫ N'⟩⟩ : OpCrossedNormalBase e Ψ))
        (M₂ := ⟨Opposite.op ⟨e a, e a, M ≫ N⟩⟩) (whiskerLeftNormalPreOp ψUp ψDown x))
      (fun _ _ r ↦ whiskerLeftNormalPreOp_respects ψUp ψDown r)
  have hlift := congrArg liftOp hquot
  have hmap := congrArg (fun q ↦ (normalToOpCrossed e Ψ).map (Quiver.Hom.op q)) hlift
  dsimp only [liftOp, whiskerLeftNormalPreOp] at hmap
  rw [normalToOpCrossed_inr_mk, normalToOpCrossed_inr_mk] at hmap
  exact hmap

/-- `hCompCanon` depends only on the `OpCrossedSquareCat` morphism represented by
`(ψUp, v, ψDown)`. -/
theorem hCompCanon_congr_right {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    {ψUp₁ ψUp₂ : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩}
    {ψDown₁ ψDown₂ : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩}
    (v : a ⟶ a')
    (heq : (oneCellToOpCrossed e Ψ).map ψUp₁ ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
        (oneCellToOpCrossed e Ψ).map ψDown₁ =
      (oneCellToOpCrossed e Ψ).map ψUp₂ ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
        (oneCellToOpCrossed e Ψ).map ψDown₂) :
    hCompCanon (Ψ := Ψ) φUp φDown ψUp₁ ψDown₁ v =
      hCompCanon (Ψ := Ψ) φUp φDown ψUp₂ ψDown₂ v := by
  have hquot : CrossedNormalBase.homMk
        (M₁ := (⟨Opposite.op ⟨e a', e a', N'⟩⟩ : OpCrossedNormalBase e Ψ))
        (M₂ := ⟨Opposite.op ⟨e a, e a, N⟩⟩)
        (.inr ⟨Opposite.op a', Opposite.op a, ψDown₁.op, v.op, ψUp₁.op⟩) =
      CrossedNormalBase.homMk
        (.inr ⟨Opposite.op a', Opposite.op a, ψDown₂.op, v.op, ψUp₂.op⟩) := by
    apply Quiver.Hom.op_inj
    rw [← opCrossedToNormal_canonical, ← opCrossedToNormal_canonical, heq]
  let liftOp :
      ((⟨Opposite.op ⟨e a', e a', N'⟩⟩ : OpCrossedNormalBase e Ψ) ⟶
        ⟨Opposite.op ⟨e a, e a, N⟩⟩) →
      ((⟨Opposite.op ⟨e a', e a', M' ≫ N'⟩⟩ : OpCrossedNormalBase e Ψ) ⟶
        ⟨Opposite.op ⟨e a, e a, M ≫ N⟩⟩) :=
    Quot.lift (fun x ↦ CrossedNormalBase.homMk
        (M₁ := (⟨Opposite.op ⟨e a', e a', M' ≫ N'⟩⟩ : OpCrossedNormalBase e Ψ))
        (M₂ := ⟨Opposite.op ⟨e a, e a, M ≫ N⟩⟩) (whiskerRightNormalPreOp φUp φDown x))
      (fun _ _ r ↦ whiskerRightNormalPreOp_respects φUp φDown r)
  have hlift := congrArg liftOp hquot
  have hmap := congrArg (fun q ↦ (normalToOpCrossed e Ψ).map (Quiver.Hom.op q)) hlift
  dsimp only [liftOp, whiskerRightNormalPreOp] at hmap
  rw [normalToOpCrossed_inr_mk, normalToOpCrossed_inr_mk] at hmap
  exact hmap

/-- Horizontal composition of `SqCell`s in `OpCrossedProduct V B e Ψ`. -/
noncomputable def hCompCell {a b c a' b' c' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (γ : SqCell (e := e) (Ψ := Ψ) N v w N') :
    SqCell (e := e) (Ψ := Ψ) (M ≫ N) u w (M' ≫ N') := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
    (oneCellToOpCrossed e Ψ).map φ = α.val
  have hPα_imp : Pα → ∃ ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩,
      (oneCellToOpCrossed e Ψ).map ψ = γ.val := by
    rintro ⟨φ, hφ⟩
    have hb : b = b' := OpCrossedProduct.ext (e.injective φ.htgt)
    have hv : v = eqToHom (congrArg OpCrossedProduct.as hb) := by
      subst hb
      have hR := α.hR; rw [← hφ, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
      simp only [eqToHom_refl] at hR
      change 𝟙 (e.symm (e b.as)) = eqToHom (e.symm_apply_apply b.as) ≫ v ≫
        eqToHom (e.symm_apply_apply b.as).symm at hR
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    refine oneCellToOpCrossed_exists_of_leftFrame e γ.val
      (congrArg e (congrArg OpCrossedProduct.as hb)) ?_
    rw [γ.hL, hv]; simp only [eqToHom_trans]; rfl
  by_cases hα : Pα
  · set φ := Classical.choose hα
    set ψ := Classical.choose (hPα_imp hα)
    refine ⟨(oneCellToOpCrossed e Ψ).map (CrossedProduct.hCompTwoCell φ ψ), ?_, ?_⟩
    · rw [opCrossedSquareCatFrameHom_oneCell, ← α.hL, ← Classical.choose_spec hα,
        opCrossedSquareCatFrameHom_oneCell]
    · rw [opCrossedSquareCatFrameHom_oneCell, ← γ.hR, ← Classical.choose_spec (hPα_imp hα),
        opCrossedSquareCatFrameHom_oneCell]
  · obtain ⟨hab, ha'b', hbc, hb'c', huv, hvw, φUp, φDown, ψUp, ψDown, _, _⟩ :=
      Classical.choice (canonPairWitness_of_not_oneCell α γ hα)
    subst hab ha'b' hbc hb'c'; cases huv; cases hvw
    refine ⟨hCompCanon φUp φDown ψUp ψDown u, ?_, ?_⟩
    · dsimp only [hCompCanon]
      rw [opCrossedSquareCatFrameHom_comp_fst, opCrossedSquareCatFrameHom_comp_fst]
      simp only [opCrossedSquareCatFrameHom_oneCell, opCrossedSquareCatFrameHom_opGrothendieck,
        PiTwoOpGrothendieck.mkHom_unop, eqToHom_refl]
      change eqToHom rfl ≫ (eqToHom (e.symm_apply_apply a.as) ≫ u ≫
          eqToHom (e.symm_apply_apply a'.as).symm) ≫ eqToHom rfl = _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    · dsimp only [hCompCanon]
      rw [opCrossedSquareCatFrameHom_comp_snd, opCrossedSquareCatFrameHom_comp_snd]
      simp only [opCrossedSquareCatFrameHom_oneCell, opCrossedSquareCatFrameHom_opGrothendieck,
        PiTwoOpGrothendieck.mkHom_unop, eqToHom_refl]
      change eqToHom rfl ≫ (eqToHom (e.symm_apply_apply a.as) ≫ u ≫
          eqToHom (e.symm_apply_apply a'.as).symm) ≫ eqToHom rfl = _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Characterization of `(hCompCell α γ).val` whenever both `α` and `γ` lie in `OneCell B`. -/
theorem hCompCell_val_of_oneCell {a b c a' b' c' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (γ : SqCell (e := e) (Ψ := Ψ) N v w N')
    (φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩)
    (ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩)
    (hφ : (oneCellToOpCrossed e Ψ).map φ = α.val)
    (hψ : (oneCellToOpCrossed e Ψ).map ψ = γ.val) :
    (hCompCell α γ).val = (oneCellToOpCrossed e Ψ).map (CrossedProduct.hCompTwoCell φ ψ) := by
  classical
  dsimp [hCompCell]
  have hα : ∃ φ', (oneCellToOpCrossed e Ψ).map φ' = α.val := ⟨φ, hφ⟩
  rw [dite_eq_left hα]; dsimp only
  have hφ' : Classical.choose hα = φ := (oneCellToOpCrossed e Ψ).map_injective
    ((Classical.choose_spec hα).trans hφ.symm)
  have hψ' : ∀ (hex : ∃ ψ' : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩,
      (oneCellToOpCrossed e Ψ).map ψ' = γ.val), Classical.choose hex = ψ := fun hex ↦
    (oneCellToOpCrossed e Ψ).map_injective ((Classical.choose_spec hex).trans hψ.symm)
  rw [hφ', hψ']

/-- Characterization of `(hCompCell α γ).val` whenever both `α` and `γ` are given in canonical
`.inr` form on equal endpoints `a = b = c`, `a' = b' = c'`, and `u = v = w`. -/
theorem hCompCell_val_of_canon {a a' : OpCrossedProduct V B e Ψ}
    {M N : e a.as ⟶ e a.as} {M' N' : e a'.as ⟶ e a'.as} {u : a.as ⟶ a'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u u M')
    (γ : SqCell (e := e) (Ψ := Ψ) N u u N')
    (φUp : (⟨e a.as, e a.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
    (φDown : (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, M'⟩)
    (ψUp : (⟨e a.as, e a.as, N⟩ : OneCell B) ⟶ ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
    (ψDown : (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, N'⟩)
    (hα : α.val = (oneCellToOpCrossed e Ψ).map φUp ≫
      (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1) ≫
      (oneCellToOpCrossed e Ψ).map φDown)
    (hγ : γ.val = (oneCellToOpCrossed e Ψ).map ψUp ≫
      (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1) ≫
      (oneCellToOpCrossed e Ψ).map ψDown) :
    (hCompCell α γ).val = hCompCanon φUp φDown ψUp ψDown u := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e a.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, M'⟩,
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
    have hLγ : (opCrossedSquareCatFrameHom e γ.val).1 =
        eqToHom (congrArg e.symm (rfl : e a.as = e a.as)) := by
      rw [γ.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl
    rcases oneCellToOpCrossed_exists_of_leftFrame e γ.val rfl hLγ with ⟨ψ, hψ⟩
    rw [hCompCell_val_of_oneCell α γ φ ψ hφ hψ]
    have hφeq : φUp ≫ φDown = φ := by
      apply (oneCellToOpCrossed e Ψ).map_injective
      simp only [Functor.map_comp, hφ, hα, ← PiTwoOpGrothendieck.id_eq,
        CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
    have hψeq : ψUp ≫ ψDown = ψ := by
      apply (oneCellToOpCrossed e Ψ).map_injective
      simp only [Functor.map_comp, hψ, hγ, ← PiTwoOpGrothendieck.id_eq,
        CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
    calc (oneCellToOpCrossed e Ψ).map (CrossedProduct.hCompTwoCell φ ψ)
        = (oneCellToOpCrossed e Ψ).map
            (CrossedProduct.hCompTwoCell (φUp ≫ φDown) (ψUp ≫ ψDown)) := by
            rw [hφeq, hψeq]
      _ = (oneCellToOpCrossed e Ψ).map (CrossedProduct.hCompTwoCell φUp ψUp ≫
            CrossedProduct.hCompTwoCell φDown ψDown) := by
            rw [CrossedProduct.hCompTwoCell_comp]
      _ = (oneCellToOpCrossed e Ψ).map
            ((CrossedProduct.hCompTwoCell φUp ψUp ≫ CrossedProduct.unitMulHom (e a.as)) ≫
            (CrossedProduct.unitMulInv (e a.as) ≫ CrossedProduct.hCompTwoCell φDown ψDown)) := by
            rw [Category.assoc, ← Category.assoc (CrossedProduct.unitMulHom (e a.as)),
              CrossedProduct.unitMulHom_comp_inv]
            simp only [Category.id_comp]
      _ = hCompCanon φUp φDown ψUp ψDown (𝟙 a.as) := by
            dsimp [hCompCanon]
            rw [← PiTwoOpGrothendieck.id_eq, CategoryTheory.Functor.map_id]
            have hid : (𝟙 ((opGrothendieckToOpCrossed e Ψ).obj (PiTwoOpGrothendieck.mk a.as)) ≫
                (oneCellToOpCrossed e Ψ).map (CrossedProduct.unitMulInv (e a.as) ≫
                  CrossedProduct.hCompTwoCell φDown ψDown)) =
                (oneCellToOpCrossed e Ψ).map (CrossedProduct.unitMulInv (e a.as) ≫
                  CrossedProduct.hCompTwoCell φDown ψDown) := Category.id_comp _
            exact ((oneCellToOpCrossed e Ψ).map_comp _ _).trans
              (congrArg ((oneCellToOpCrossed e Ψ).map
                (CrossedProduct.hCompTwoCell φUp ψUp ≫
                  CrossedProduct.unitMulHom (e a.as)) ≫ ·) hid.symm)
  · dsimp [hCompCell]
    rw [dite_eq_right hP]; dsimp only
    set w := Classical.choice (canonPairWitness_of_not_oneCell α γ
      (hP : ¬ ∃ φ : (⟨e a.as, e a.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, M'⟩,
        (oneCellToOpCrossed e Ψ).map φ = α.val))
    have huv := w.huv; have hvw := w.hvw; cases huv; cases hvw
    exact (hCompCanon_congr_left w.ψUp w.ψDown u ((eq_of_heq w.hαc).symm.trans hα)).trans
      (hCompCanon_congr_right φUp φDown u ((eq_of_heq w.hγc).symm.trans hγ))

end HorizontalComposition

end OpCrossedProduct

end Papers.arxiv_2310_18673
