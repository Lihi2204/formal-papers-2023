/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Orendain, Ruben Maldonado,
   "Internalizations of decorated bicategories via $\pi_2$-indexings", arXiv:2310.18673,
   https://arxiv.org/abs/2310.18673, DOI: https://doi.org/10.1007/s10485-024-09774-z. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_18673/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2310_18673.IndexingExamples
public import Papers.arxiv_2310_18673.MatCatStrictMonoidal
public import Papers.arxiv_2310_18673.OpCrossedProduct

/-!
# Bra-Ket Calculus and Monoidal Matrix Double Categories

Formalizes the bra-ket calculus of Section 5 of Orendain–Maldonado-Herrera (`arXiv:2310.18673`),
both in the forward `π₂`-indexing crossed-product double category `CrossedProduct V B e Φ` and in
its dual `π₂`-opindexing crossed-product double category `OpCrossedProduct V B e Ψ`, together with
specializations to `MonoidalSingleObj C` and `MatCat K` and disproofs of two source discrepancies.

## Main declarations

- `CrossedProduct.ketBra`, `CrossedProduct.ketBra_val`, `CrossedProduct.ketBra_eq_vComp`,
  `CrossedProduct.ketBra_hComp`, `CrossedProduct.ketBra_vComp`:
  bra-ket squares `|φ_↓⟩ f ⟨φ_↑|` in `B ⋊_Φ B*`, their canonical vertical factorization, horizontal
  composition, and sharp vertical composition sliding `φ_↓ ≫ ψ_↑` down along `Φ`.
- `OpCrossedProduct.opKetBra`, `OpCrossedProduct.opKetBra_val`,
  `OpCrossedProduct.opKetBra_eq_vComp`, `OpCrossedProduct.opKetBra_hComp`,
  `OpCrossedProduct.opKetBra_vComp`:
  dual bra-ket squares in `B ⋊_Ψ B*` sliding `φ_↓ ≫ ψ_↑` up along `Ψ`.
- `matCatUnitChar`, `tensorCatKetBra_vComp`, `matCatKetBra_vComp`:
  specializations to `MonoidalSingleObj C` and `MatCat K` with character `χ₀ : G →* MulAut K`.
- `matCat_piTwoIndexing_nonempty`, `matCat_piTwoIndexing_nontrivial`,
  `not_exists_ketBra_vId_matCat_two`:
  non-vacuity of `π₂`-indexings on `MatCat ℚ` and refutation showing the `2 × 2` identity matrix
  vertical-identity square cannot be written as a bra-ket square over `MatCat ℚ`.
- `zmod2SignAut`, `obs_bracket_unindexed_counterexample`:
  refutation of un-indexed vertical bra-ket composition over `G = Multiplicative (ZMod 2)` and
  `A = Multiplicative ℤ`.

## Source correspondence

Formalizes Section 5, Example `\label{ex:tensorcatsdoublecats}` and Observation
`\label{obs:bracket}` (`main.tex`, `arXiv:2310.18673`), under
standard Lean axioms.

## Formalization Notes

- In `\label{ex:tensorcatsdoublecats}`, the text states that every square in `Ω G ⋊_Φ Ω C` is of
  bra-ket form `|φ_↓⟩ g ⟨φ_↑|` factoring through the monoidal unit `𝕂`. Over `MatCat ℚ`, the
  vertical identity square on the rank-2 object `⟨2⟩` cannot have this rank-1 factorization
  (`not_exists_ketBra_vId_matCat_two`), since `φ_↑ * φ_↓ = 1` contradicts `det (φ_↑ * φ_↓) = 0`.
  Moreover, the scalar multiplier in vertical composition acts via `Φ_h` (`χ₀ h`) rather than
  the unsubscripted `Φ` printed in the diagram label (`tensorCatKetBra_vComp`,
  `matCatKetBra_vComp`).
- In `\label{obs:bracket}`, the un-indexed symbolic composite
  `⟨ψ_↑|φ_↓⟩|ψ_↓⟩ gf ⟨φ_↑|` omits the action of `Φ` (or `Ψ`) on the inner pairing `φ_↓ ≫ ψ_↑`;
  `ketBra_vComp` and `opKetBra_vComp` prove the exact indexed formulas, and
  `obs_bracket_unindexed_counterexample` exhibits a concrete failure of both naive un-indexed
  placements.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v v₁ v₂ u u₁ u₂

namespace CrossedProduct

section KetBra

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Φ : PiTwoIndexing V B e}

omit [Strict B] in
private lemma crossedSquareCatFrameHom_comp_fst
    {M₁ M₂ M₃ : CrossedSquareCat e Φ} (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃) :
    (crossedSquareCatFrameHom e (α ≫ β)).1 =
      (crossedSquareCatFrameHom e α).1 ≫ (crossedSquareCatFrameHom e β).1 :=
  (crossedSquareCatLeftFrame e Φ).map_comp α β

omit [Strict B] in
private lemma crossedSquareCatFrameHom_comp_snd
    {M₁ M₂ M₃ : CrossedSquareCat e Φ} (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃) :
    (crossedSquareCatFrameHom e (α ≫ β)).2 =
      (crossedSquareCatFrameHom e α).2 ≫ (crossedSquareCatFrameHom e β).2 :=
  (crossedSquareCatRightFrame e Φ).map_comp α β

/-- Bra-ket square `|φ_↓⟩ f ⟨φ_↑|` in `CrossedProduct V B e Φ` formed from a top cap
`φ_↑ : M ⟶ 𝟙 (e a.as)`, horizontal-identity middle morphism `f : a.as ⟶ a'.as`, and bottom cap
`φ_↓ : 𝟙 (e a'.as) ⟶ M'`. -/
noncomputable def ketBra {a a' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M') :
    SqCell (e := e) (Φ := Φ) M f f M' where
  val := (oneCellToCrossed e Φ).map (TwoCellHom.ofHom φUp) ≫
    (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom f 1) ≫
    (oneCellToCrossed e Φ).map (TwoCellHom.ofHom φDown)
  hL := by
    rw [crossedSquareCatFrameHom_comp_fst, crossedSquareCatFrameHom_comp_fst]
    simp only [crossedSquareCatFrameHom_oneCell, crossedSquareCatFrameHom_grothendieck,
      PiTwoGrothendieck.mkHom_base, eqToHom_refl]
    change eqToHom rfl ≫ (eqToHom (e.symm_apply_apply a.as) ≫ f ≫
        eqToHom (e.symm_apply_apply a'.as).symm) ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  hR := by
    rw [crossedSquareCatFrameHom_comp_snd, crossedSquareCatFrameHom_comp_snd]
    simp only [crossedSquareCatFrameHom_oneCell, crossedSquareCatFrameHom_grothendieck,
      PiTwoGrothendieck.mkHom_base, eqToHom_refl]
    change eqToHom rfl ≫ (eqToHom (e.symm_apply_apply a.as) ≫ f ≫
        eqToHom (e.symm_apply_apply a'.as).symm) ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Definitional expansion of `(ketBra φUp f φDown).val` in `CrossedSquareCat e Φ`. -/
@[simp]
lemma ketBra_val {a a' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M') :
    (ketBra (e := e) (Φ := Φ) φUp f φDown).val =
      (oneCellToCrossed e Φ).map (TwoCellHom.ofHom φUp) ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom f 1) ≫
        (oneCellToCrossed e Φ).map (TwoCellHom.ofHom φDown) := by
  rfl

/-- Every bra-ket square `ketBra φUp f φDown` equals the vertical composite of
`ofGlobular2Cell φUp`, `ofHId f`, and `ofGlobular2Cell φDown` after transporting boundaries. -/
theorem ketBra_eq_vComp {a a' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M') :
    castSq (D := CrossedProduct V B e Φ)
        (M₂ := (M : Pro a a)) (u₂ := (f : a ⟶ a')) (v₂ := (f : a ⟶ a'))
        (M₂' := (M' : Pro a' a'))
        rfl (by simp only [Category.id_comp, Category.comp_id]; rfl)
        (by simp only [Category.id_comp, Category.comp_id]; rfl) rfl
        (vCompCell (vCompCell (ofGlobular2Cell (e := e) (Φ := Φ) φUp) (ofHId f))
          (ofGlobular2Cell φDown)) =
      ketBra φUp f φDown := by
  refine (castSq_eq_iff_heq _ _ _ _ _ _).mpr ?_
  refine sqCell_heq rfl (by simp only [Category.id_comp, Category.comp_id])
    (by simp only [Category.id_comp, Category.comp_id]) rfl (heq_of_eq ?_)
  rw [vCompCell_val, vCompCell_val, ofGlobular2Cell_val, ofHId_val, ofGlobular2Cell_val,
    ketBra_val, Category.assoc]

/-- Horizontal composition of bra-ket squares sharing a vertical boundary `f`. -/
theorem ketBra_hComp {a a' : CrossedProduct V B e Φ}
    {M N : e a.as ⟶ e a.as} {M' N' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M')
    (ψUp : N ⟶ 𝟙 (e a.as)) (ψDown : 𝟙 (e a'.as) ⟶ N') :
    hCompCell (ketBra (e := e) (Φ := Φ) φUp f φDown)
        (ketBra (e := e) (Φ := Φ) ψUp f ψDown) =
      ketBra ((φUp ▷ N ≫ 𝟙 (e a.as) ◁ ψUp) ≫ eqToHom (Strict.comp_id (𝟙 (e a.as)))) f
        (eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫ (φDown ▷ 𝟙 (e a'.as) ≫ M' ◁ ψDown)) := by
  apply SqCell.ext
  rw [hCompCell_val_of_canon (ketBra φUp f φDown) (ketBra ψUp f ψDown)
      (TwoCellHom.ofHom φUp) (TwoCellHom.ofHom φDown)
      (TwoCellHom.ofHom ψUp) (TwoCellHom.ofHom ψDown)
      (ketBra_val φUp f φDown) (ketBra_val ψUp f ψDown),
    hCompCanon_def, ketBra_val]
  have htop : hCompTwoCell (TwoCellHom.ofHom φUp) (TwoCellHom.ofHom ψUp) ≫
      unitMulHom (e a.as) =
      TwoCellHom.ofHom ((φUp ▷ N ≫ 𝟙 (e a.as) ◁ ψUp) ≫
        eqToHom (Strict.comp_id (𝟙 (e a.as)))) := by
    ext
    simp [hCompTwoCell_hom, unitMulHom_hom]
  have hbot : unitMulInv (e a'.as) ≫
      hCompTwoCell (TwoCellHom.ofHom φDown) (TwoCellHom.ofHom ψDown) =
      TwoCellHom.ofHom (eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
        (φDown ▷ 𝟙 (e a'.as) ≫ M' ◁ ψDown)) := by
    ext
    simp [hCompTwoCell_hom, unitMulInv_hom]
  rw [htop, hbot]

omit [Strict B] in
private lemma slide_down_crossed {a' a'' : V} (g : a' ⟶ a'') (ζ : PiTwo B (e a')) :
    (oneCellToCrossed e Φ).map (piTwoToTwoCell ζ) ≫
      (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom g 1) =
      (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom g 1) ≫
        (oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map g ζ)) := by
  have hs₀ := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToCrossed e Φ)
    (⟨rfl, ζ⟩ : (⟨a'⟩ : PiTwoUnion V B e) ⟶ ⟨a'⟩)
  have hs₁ := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToCrossed e Φ)
    (⟨rfl, Φ.map g ζ⟩ : (⟨a''⟩ : PiTwoUnion V B e) ⟶ ⟨a''⟩)
  simp only [Functor.comp_map, piTwoUnionToOneCell_map_rfl,
    piTwoUnionToGrothendieck_map, eqToHom_refl] at hs₀ hs₁
  have hsl := congrArg (grothendieckToCrossed e Φ).map
    (piTwoGrothendieck_slide_down (Φ := Φ) g ζ)
  simp only [Functor.map_comp] at hsl
  exact (congrArg (· ≫ _) hs₀).trans (hsl.trans (congrArg (_ ≫ ·) hs₁.symm))

/-- Sharp vertical composition of bra-ket squares in `CrossedProduct V B e Φ`: the inner pairing
`φDown ≫ ψUp : 𝟙 (e a'.as) ⟶ 𝟙 (e a'.as)` slides downward across `g` via `Φ.map g`. -/
theorem ketBra_vComp {a a' a'' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as} {M'' : e a''.as ⟶ e a''.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M')
    (ψUp : M' ⟶ 𝟙 (e a'.as)) (g : a'.as ⟶ a''.as) (ψDown : 𝟙 (e a''.as) ⟶ M'') :
    vCompCell (ketBra (e := e) (Φ := Φ) φUp f φDown)
        (ketBra (e := e) (Φ := Φ) ψUp g ψDown) =
      ketBra φUp (f ≫ g) ((Φ.map g ⟨φDown ≫ ψUp⟩).val ≫ ψDown) := by
  apply SqCell.ext
  rw [vCompCell_val, ketBra_val, ketBra_val, ketBra_val]
  let θ : PiTwo B (e a'.as) := ⟨φDown ≫ ψUp⟩
  have hθ : TwoCellHom.ofHom φDown ≫ TwoCellHom.ofHom ψUp = piTwoToTwoCell θ := by
    ext; simp [θ]
  have hbot : TwoCellHom.ofHom ((Φ.map g θ).val ≫ ψDown) =
      piTwoToTwoCell (Φ.map g θ) ≫ TwoCellHom.ofHom ψDown := by
    ext; simp
  have hmk : PiTwoGrothendieck.mkHom (Φ := Φ) f 1 ≫ PiTwoGrothendieck.mkHom g 1 =
      PiTwoGrothendieck.mkHom (f ≫ g) 1 := by
    rw [PiTwoGrothendieck.comp_eq, map_one, mul_one]
  calc ((oneCellToCrossed e Φ).map (TwoCellHom.ofHom φUp) ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom f 1) ≫
        (oneCellToCrossed e Φ).map (TwoCellHom.ofHom φDown)) ≫
        ((oneCellToCrossed e Φ).map (TwoCellHom.ofHom ψUp) ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom g 1) ≫
        (oneCellToCrossed e Φ).map (TwoCellHom.ofHom ψDown))
      = (oneCellToCrossed e Φ).map (TwoCellHom.ofHom φUp) ≫
          (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom f 1) ≫
          ((oneCellToCrossed e Φ).map (piTwoToTwoCell θ) ≫
          (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom g 1)) ≫
          (oneCellToCrossed e Φ).map (TwoCellHom.ofHom ψDown) := by
          rw [← hθ, Functor.map_comp]; simp [Category.assoc]
    _ = (oneCellToCrossed e Φ).map (TwoCellHom.ofHom φUp) ≫
          ((grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom f 1) ≫
          (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom g 1)) ≫
          ((oneCellToCrossed e Φ).map (piTwoToTwoCell (Φ.map g θ)) ≫
          (oneCellToCrossed e Φ).map (TwoCellHom.ofHom ψDown)) := by
          rw [slide_down_crossed]; simp [Category.assoc]
    _ = _ := by
          rw [← Functor.map_comp, hmk, ← Functor.map_comp, ← hbot]

end KetBra

end CrossedProduct

namespace OpCrossedProduct

section KetBra

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Ψ : PiTwoOpindexing V B e}

/-- Dual bra-ket square `|φ_↓⟩ f ⟨φ_↑|` in `OpCrossedProduct V B e Ψ`. -/
noncomputable def opKetBra {a a' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M') :
    SqCell (e := e) (Ψ := Ψ) M f f M' where
  val := (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φUp) ≫
    (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
    (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φDown)
  hL := by
    rw [opCrossedSquareCatFrameHom_comp_fst, opCrossedSquareCatFrameHom_comp_fst]
    simp only [opCrossedSquareCatFrameHom_oneCell, opCrossedSquareCatFrameHom_opGrothendieck,
      PiTwoOpGrothendieck.mkHom_unop, eqToHom_refl]
    change eqToHom rfl ≫ (eqToHom (e.symm_apply_apply a.as) ≫ f ≫
        eqToHom (e.symm_apply_apply a'.as).symm) ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  hR := by
    rw [opCrossedSquareCatFrameHom_comp_snd, opCrossedSquareCatFrameHom_comp_snd]
    simp only [opCrossedSquareCatFrameHom_oneCell, opCrossedSquareCatFrameHom_opGrothendieck,
      PiTwoOpGrothendieck.mkHom_unop, eqToHom_refl]
    change eqToHom rfl ≫ (eqToHom (e.symm_apply_apply a.as) ≫ f ≫
        eqToHom (e.symm_apply_apply a'.as).symm) ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Definitional expansion of `(opKetBra φUp f φDown).val` in `OpCrossedSquareCat e Ψ`. -/
@[simp]
lemma opKetBra_val {a a' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M') :
    (opKetBra (e := e) (Ψ := Ψ) φUp f φDown).val =
      (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φUp) ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
        (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φDown) := by
  rfl

/-- Every dual bra-ket square `opKetBra φUp f φDown` is heterogeneously equal to the vertical
composite of `ofGlobular2Cell φUp`, `ofHId f`, and `ofGlobular2Cell φDown`. -/
theorem opKetBra_eq_vComp {a a' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M') :
    HEq (vCompCell (vCompCell (ofGlobular2Cell (e := e) (Ψ := Ψ) φUp) (ofHId f))
          (ofGlobular2Cell φDown))
      (opKetBra φUp f φDown) := by
  refine sqCell_heq rfl (by simp) (by simp) rfl (heq_of_eq ?_)
  rw [vCompCell_val, vCompCell_val, ofGlobular2Cell_val, ofHId_val, ofGlobular2Cell_val,
    opKetBra_val, Category.assoc]

/-- Horizontal composition of dual bra-ket squares sharing a vertical boundary `f`. -/
theorem opKetBra_hComp {a a' : OpCrossedProduct V B e Ψ}
    {M N : e a.as ⟶ e a.as} {M' N' : e a'.as ⟶ e a'.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M')
    (ψUp : N ⟶ 𝟙 (e a.as)) (ψDown : 𝟙 (e a'.as) ⟶ N') :
    hCompCell (opKetBra (e := e) (Ψ := Ψ) φUp f φDown)
        (opKetBra (e := e) (Ψ := Ψ) ψUp f ψDown) =
      opKetBra ((φUp ▷ N ≫ 𝟙 (e a.as) ◁ ψUp) ≫ eqToHom (Strict.comp_id (𝟙 (e a.as)))) f
        (eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫ (φDown ▷ 𝟙 (e a'.as) ≫ M' ◁ ψDown)) := by
  apply SqCell.ext
  rw [hCompCell_val_of_canon (opKetBra φUp f φDown) (opKetBra ψUp f ψDown)
      (TwoCellHom.ofHom φUp) (TwoCellHom.ofHom φDown)
      (TwoCellHom.ofHom ψUp) (TwoCellHom.ofHom ψDown)
      (opKetBra_val φUp f φDown) (opKetBra_val ψUp f ψDown),
    hCompCanon_def, opKetBra_val]
  have htop : CrossedProduct.hCompTwoCell (TwoCellHom.ofHom φUp) (TwoCellHom.ofHom ψUp) ≫
      CrossedProduct.unitMulHom (e a.as) =
      TwoCellHom.ofHom ((φUp ▷ N ≫ 𝟙 (e a.as) ◁ ψUp) ≫
        eqToHom (Strict.comp_id (𝟙 (e a.as)))) := by
    ext
    simp [CrossedProduct.hCompTwoCell_hom, CrossedProduct.unitMulHom_hom]
  have hbot : CrossedProduct.unitMulInv (e a'.as) ≫
      CrossedProduct.hCompTwoCell (TwoCellHom.ofHom φDown) (TwoCellHom.ofHom ψDown) =
      TwoCellHom.ofHom (eqToHom (Strict.comp_id (𝟙 (e a'.as))).symm ≫
        (φDown ▷ 𝟙 (e a'.as) ≫ M' ◁ ψDown)) := by
    ext
    simp [CrossedProduct.hCompTwoCell_hom, CrossedProduct.unitMulInv_hom]
  rw [htop, hbot]

omit [Strict B] in
private lemma slide_up_opCrossed {a a' : V} (f : a ⟶ a') (ζ : PiTwo B (e a')) :
    (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
      (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell ζ) =
      (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp f ζ)) ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) := by
  have hs₀ := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToOpCrossed e Ψ)
    (⟨rfl, Ψ.mapOp f ζ⟩ : (⟨a⟩ : PiTwoUnion V B e) ⟶ ⟨a⟩)
  have hs₁ := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToOpCrossed e Ψ)
    (⟨rfl, ζ⟩ : (⟨a'⟩ : PiTwoUnion V B e) ⟶ ⟨a'⟩)
  simp only [Functor.comp_map, piTwoUnionToOneCell_map_rfl,
    piTwoUnionToOpGrothendieck_map, eqToHom_refl] at hs₀ hs₁
  have hsl := congrArg (opGrothendieckToOpCrossed e Ψ).map
    (piTwoOpGrothendieck_slide_up (Ψ := Ψ) f ζ)
  simp only [Functor.map_comp] at hsl
  exact (congrArg (_ ≫ ·) hs₁).trans (hsl.trans (congrArg (· ≫ _) hs₀.symm))

/-- Sharp vertical composition of dual bra-ket squares in `OpCrossedProduct V B e Ψ`: the inner
pairing `φDown ≫ ψUp : 𝟙 (e a'.as) ⟶ 𝟙 (e a'.as)` slides upward across `f` via `Ψ.mapOp f`. -/
theorem opKetBra_vComp {a a' a'' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e a.as} {M' : e a'.as ⟶ e a'.as} {M'' : e a''.as ⟶ e a''.as}
    (φUp : M ⟶ 𝟙 (e a.as)) (f : a.as ⟶ a'.as) (φDown : 𝟙 (e a'.as) ⟶ M')
    (ψUp : M' ⟶ 𝟙 (e a'.as)) (g : a'.as ⟶ a''.as) (ψDown : 𝟙 (e a''.as) ⟶ M'') :
    vCompCell (opKetBra (e := e) (Ψ := Ψ) φUp f φDown)
        (opKetBra (e := e) (Ψ := Ψ) ψUp g ψDown) =
      opKetBra (φUp ≫ (Ψ.mapOp f ⟨φDown ≫ ψUp⟩).val) (f ≫ g) ψDown := by
  apply SqCell.ext
  rw [vCompCell_val, opKetBra_val, opKetBra_val, opKetBra_val]
  let θ : PiTwo B (e a'.as) := ⟨φDown ≫ ψUp⟩
  have hθ : TwoCellHom.ofHom φDown ≫ TwoCellHom.ofHom ψUp = piTwoToTwoCell θ := by
    ext; simp [θ]
  have htop : TwoCellHom.ofHom (φUp ≫ (Ψ.mapOp f θ).val) =
      TwoCellHom.ofHom φUp ≫ piTwoToTwoCell (Ψ.mapOp f θ) := by
    ext; simp
  have hmk : PiTwoOpGrothendieck.mkHom (Ψ := Ψ) f 1 ≫ PiTwoOpGrothendieck.mkHom g 1 =
      PiTwoOpGrothendieck.mkHom (f ≫ g) 1 := by
    rw [PiTwoOpGrothendieck.comp_eq, map_one, one_mul]
  calc ((oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φUp) ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
        (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φDown)) ≫
        ((oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom ψUp) ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom g 1) ≫
        (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom ψDown))
      = (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φUp) ≫
          ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
          (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell θ)) ≫
          (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom g 1) ≫
          (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom ψDown) := by
          rw [← hθ, Functor.map_comp]; simp [Category.assoc]
    _ = ((oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom φUp) ≫
          (oneCellToOpCrossed e Ψ).map (piTwoToTwoCell (Ψ.mapOp f θ))) ≫
          ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
          (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom g 1)) ≫
          (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom ψDown) := by
          rw [slide_up_opCrossed]; simp [Category.assoc]
    _ = _ := by
          rw [← Functor.map_comp, ← htop, ← Functor.map_comp, hmk]

end KetBra

end OpCrossedProduct

section MonoidalSpecialization

open scoped MonoidalCategory

/-- Transport a group homomorphism `χ₀ : G →* MulAut K` along `matCatEndUnitEquiv K` to a group
action `G →* MulAut (End (𝟙_ (MatCat K)))`. -/
def matCatUnitChar {G : Type u₁} [Group G] (K : Type u) [CommRing K] (χ₀ : G →* MulAut K) :
    G →* MulAut (End (𝟙_ (MatCat K))) where
  toFun g := (matCatEndUnitEquiv K).trans ((χ₀ g).trans (matCatEndUnitEquiv K).symm)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change (matCatEndUnitEquiv K).symm (χ₀ 1 (matCatEndUnitEquiv K x)) = x
    rw [map_one, MulAut.one_apply, MulEquiv.symm_apply_apply]
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    simp

/-- Pointwise evaluation of `matCatUnitChar K χ₀ g f`. -/
lemma matCatUnitChar_apply {G : Type u₁} [Group G] (K : Type u) [CommRing K]
    (χ₀ : G →* MulAut K) (g : G) (f : End (𝟙_ (MatCat K))) :
    matCatUnitChar K χ₀ g f = (matCatEndUnitEquiv K).symm (χ₀ g (matCatEndUnitEquiv K f)) := by
  rfl

/-- Vertical composition of bra-ket squares in `CrossedProduct` over a strict monoidal category
`MonoidalSingleObj C` indexed by `χ : G →* MulAut (End (𝟙_ C))`. -/
theorem tensorCatKetBra_vComp
    {G : Type u₁} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Bicategory.Strict (MonoidalSingleObj C)] (χ : G →* MulAut (End (𝟙_ C)))
    {a a' a'' : CrossedProduct (SingleObj G) (MonoidalSingleObj C)
      (Equiv.refl Unit : SingleObj G ≃ MonoidalSingleObj C)
      ((tensorCatPiTwoIndexingEquiv G C).symm χ)}
    {M : MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C}
    {M' : MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C}
    {M'' : MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C}
    (φUp : M ⟶ 𝟙 (MonoidalSingleObj.star C)) (g : a.as ⟶ a'.as)
    (φDown : 𝟙 (MonoidalSingleObj.star C) ⟶ M')
    (ψUp : M' ⟶ 𝟙 (MonoidalSingleObj.star C)) (h : a'.as ⟶ a''.as)
    (ψDown : 𝟙 (MonoidalSingleObj.star C) ⟶ M'') :
    CrossedProduct.vCompCell (CrossedProduct.ketBra φUp g φDown)
        (CrossedProduct.ketBra ψUp h ψDown) =
      CrossedProduct.ketBra φUp (g ≫ h)
        ((χ h (End.of (φDown ≫ ψUp))).asHom ≫ ψDown) := by
  have hv := CrossedProduct.ketBra_vComp φUp g φDown ψUp h ψDown
  have hid : (((tensorCatPiTwoIndexingEquiv G C).symm χ).map h ⟨φDown ≫ ψUp⟩).val =
      (χ h (End.of (φDown ≫ ψUp))).asHom :=
    congrArg PiTwo.val
      (tensorCatPiTwoIndexingEquiv_symm_apply_map G C χ h ⟨φDown ≫ ψUp⟩)
  exact hv.trans (congrArg (CrossedProduct.ketBra φUp (g ≫ h)) (congrArg (· ≫ ψDown) hid))

/-- Vertical composition of bra-ket squares in `CrossedProduct` over the strict monoidal matrix
category `MatCat K`, with the scalar entry `(φDown * ψUp) 0 0` transformed by `χ₀ h`. -/
theorem matCatKetBra_vComp
    {G : Type u₁} [Group G] (K : Type u) [CommRing K] (χ₀ : G →* MulAut K)
    {a a' a'' : CrossedProduct (SingleObj G) (MonoidalSingleObj (MatCat K))
      (Equiv.refl Unit : SingleObj G ≃ MonoidalSingleObj (MatCat K))
      ((tensorCatPiTwoIndexingEquiv G (MatCat K)).symm (matCatUnitChar K χ₀))}
    {M : MonoidalSingleObj.star (MatCat K) ⟶ MonoidalSingleObj.star (MatCat K)}
    {M' : MonoidalSingleObj.star (MatCat K) ⟶ MonoidalSingleObj.star (MatCat K)}
    {M'' : MonoidalSingleObj.star (MatCat K) ⟶ MonoidalSingleObj.star (MatCat K)}
    (φUp : M ⟶ 𝟙 (MonoidalSingleObj.star (MatCat K))) (g : a.as ⟶ a'.as)
    (φDown : 𝟙 (MonoidalSingleObj.star (MatCat K)) ⟶ M')
    (ψUp : M' ⟶ 𝟙 (MonoidalSingleObj.star (MatCat K))) (h : a'.as ⟶ a''.as)
    (ψDown : 𝟙 (MonoidalSingleObj.star (MatCat K)) ⟶ M'') :
    CrossedProduct.vCompCell (CrossedProduct.ketBra φUp g φDown)
        (CrossedProduct.ketBra ψUp h ψDown) =
      CrossedProduct.ketBra φUp (g ≫ h)
        (show 𝟙 (MonoidalSingleObj.star (MatCat K)) ⟶ M'' from
          (χ₀ h (((show Matrix (Fin 1) (Fin M'.dim) K from φDown) *
            (show Matrix (Fin M'.dim) (Fin 1) K from ψUp)) 0 0) •
            (show Matrix (Fin 1) (Fin M''.dim) K from ψDown))) := by
  have hv := tensorCatKetBra_vComp (matCatUnitChar K χ₀) φUp g φDown ψUp h ψDown
  refine hv.trans (congrArg (CrossedProduct.ketBra φUp (g ≫ h)) ?_)
  rw [matCatUnitChar_apply, matCatEndUnitEquiv_symm_apply, matCatEndUnitEquiv_smul]
  have h00 : (show Matrix (Fin 1) (Fin 1) K from
      (χ₀ h (matCatEndUnitEquiv K (End.of (φDown ≫ ψUp))) •
        (1 : Matrix (Fin 1) (Fin 1) K))) 0 0 =
      χ₀ h (matCatEndUnitEquiv K (End.of (φDown ≫ ψUp))) := by
    simp
  have hcomp : matCatEndUnitEquiv K (End.of (φDown ≫ ψUp)) =
      ((show Matrix (Fin 1) (Fin M'.dim) K from φDown) *
        (show Matrix (Fin M'.dim) (Fin 1) K from ψUp)) 0 0 := by
    rw [matCatEndUnitEquiv_apply]
    exact congrArg (fun (X : 𝟙_ (MatCat K) ⟶ 𝟙_ (MatCat K)) ↦
      (show Matrix (Fin 1) (Fin 1) K from X) 0 0)
      (MatCat.comp_eq_mul (m := 𝟙_ (MatCat K)) (n := M') (p := 𝟙_ (MatCat K)) φDown ψUp)
  rw [h00, hcomp]

end MonoidalSpecialization

section ErrataAndNonVacuity

open scoped MonoidalCategory

/-- Every group `G` admits a `π₂`-indexing on `(SingleObj G, MonoidalSingleObj (MatCat ℚ))`. -/
theorem matCat_piTwoIndexing_nonempty (G : Type u₁) [Group G] :
    Nonempty
      (PiTwoIndexing (SingleObj G) (MonoidalSingleObj (MatCat ℚ)) (Equiv.refl Unit)) :=
  ⟨(tensorCatPiTwoIndexingEquiv G (MatCat ℚ)).symm 1⟩

private def zmod2RatAut : Multiplicative (ZMod 2) →* MulAut ℚ where
  toFun x := if x.toAdd = 0 then 1 else MulEquiv.inv ℚ
  map_one' := by simp
  map_mul' x y := by
    have hpow : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : MulAut ℚ) else MulEquiv.inv ℚ) =
          (if a = 0 then 1 else MulEquiv.inv ℚ) *
            (if b = 0 then 1 else MulEquiv.inv ℚ) := by
      intro a b
      have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h20 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
      · simp
      · simp [h10]
      · simp [h10]
      · simp only [h20, one_ne_zero, ↓reduceIte]
        exact MulEquiv.ext fun q ↦ by
          simp only [MulAut.one_apply, MulAut.mul_apply, MulEquiv.inv_apply, inv_inv]
    exact hpow x.toAdd y.toAdd

/-- For `G = Multiplicative (ZMod 2)`, `MatCat ℚ` admits at least two distinct `π₂`-indexings. -/
theorem matCat_piTwoIndexing_nontrivial :
    Nontrivial
      (PiTwoIndexing (SingleObj (Multiplicative (ZMod 2)))
        (MonoidalSingleObj (MatCat ℚ)) (Equiv.refl Unit)) := by
  refine ⟨⟨(tensorCatPiTwoIndexingEquiv _ (MatCat ℚ)).symm (matCatUnitChar ℚ 1),
    (tensorCatPiTwoIndexingEquiv _ (MatCat ℚ)).symm (matCatUnitChar ℚ zmod2RatAut), ?_⟩⟩
  intro h
  have h1 := DFunLike.congr_fun
    ((tensorCatPiTwoIndexingEquiv _ (MatCat ℚ)).symm.injective h)
    (Multiplicative.ofAdd (1 : ZMod 2))
  have h2 := congrArg (matCatEndUnitEquiv ℚ)
    (DFunLike.congr_fun h1 ((matCatEndUnitEquiv ℚ).symm (2 : ℚ)))
  simp only [matCatUnitChar_apply, MonoidHom.one_apply, MulAut.one_apply,
    MulEquiv.apply_symm_apply, zmod2RatAut, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd] at h2
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by decide)), MulEquiv.inv_apply] at h2
  norm_num at h2

/-- Erratum disproof: in `CrossedProduct` over `MatCat ℚ`,
the vertical identity square `vIdCell` on the rank-`2` object `(⟨2⟩ : MatCat ℚ)` cannot have the
same underlying `CrossedSquareCat` morphism as any bra-ket square `ketBra φUp g φDown`, because
factoring through `𝟙_ (MatCat ℚ)` (`dim = 1`) forces `det (φUp * φDown) = 0 ≠ 1 = det 1`. -/
theorem not_exists_ketBra_vId_matCat_two
    (G : Type u₁) [Group G]
    (Φ : PiTwoIndexing (SingleObj G) (MonoidalSingleObj (MatCat ℚ)) (Equiv.refl Unit)) :
    ¬ ∃ (g : SingleObj.star G ⟶ SingleObj.star G)
        (φUp : ((⟨2⟩ : MatCat ℚ) :
            MonoidalSingleObj.star (MatCat ℚ) ⟶ MonoidalSingleObj.star (MatCat ℚ)) ⟶
          𝟙 (MonoidalSingleObj.star (MatCat ℚ)))
        (φDown : 𝟙 (MonoidalSingleObj.star (MatCat ℚ)) ⟶
          ((⟨2⟩ : MatCat ℚ) :
            MonoidalSingleObj.star (MatCat ℚ) ⟶ MonoidalSingleObj.star (MatCat ℚ))),
        (CrossedProduct.vIdCell (Φ := Φ)
            (a := CrossedProduct.mk (SingleObj.star G))
            (b := CrossedProduct.mk (SingleObj.star G))
            ((⟨2⟩ : MatCat ℚ) :
              MonoidalSingleObj.star (MatCat ℚ) ⟶ MonoidalSingleObj.star (MatCat ℚ))).val =
          (CrossedProduct.ketBra φUp g φDown).val := by
  rintro ⟨g, φUp, φDown, hval⟩
  let e₀ : SingleObj G ≃ MonoidalSingleObj (MatCat ℚ) := Equiv.refl Unit
  let a₀ : CrossedProduct (SingleObj G) (MonoidalSingleObj (MatCat ℚ)) e₀ Φ :=
    CrossedProduct.mk (SingleObj.star G)
  have hg1 : g = 𝟙 (SingleObj.star G) := by
    have hL := congrArg (fun m ↦ (crossedSquareCatFrameHom e₀ m).1) hval
    have hLv := (CrossedProduct.vIdCell (Φ := Φ) (a := a₀) (b := a₀) (⟨2⟩ : MatCat ℚ)).hL
    have hLk := (CrossedProduct.ketBra (Φ := Φ) φUp g φDown).hL
    have hconj : eqToHom (e₀.symm_apply_apply a₀.as) ≫ 𝟙 (SingleObj.star G) ≫
          eqToHom (e₀.symm_apply_apply a₀.as).symm =
        eqToHom (e₀.symm_apply_apply a₀.as) ≫ g ≫
          eqToHom (e₀.symm_apply_apply a₀.as).symm :=
      hLv.symm.trans (hL.trans hLk)
    exact (CrossedProduct.eq_of_conj_eqToHom (e₀.symm_apply_apply a₀.as)
      (e₀.symm_apply_apply a₀.as) hconj).symm
  subst hg1
  have hval' :
      𝟙 ((oneCellToCrossed e₀ Φ).obj ⟨MonoidalSingleObj.star (MatCat ℚ),
          MonoidalSingleObj.star (MatCat ℚ), (⟨2⟩ : MatCat ℚ)⟩) =
      (oneCellToCrossed e₀ Φ).map (TwoCellHom.ofHom φUp) ≫
        (grothendieckToCrossed e₀ Φ).map (PiTwoGrothendieck.mkHom (𝟙 (SingleObj.star G)) 1) ≫
        (oneCellToCrossed e₀ Φ).map (TwoCellHom.ofHom φDown) :=
    hval
  have hid : (grothendieckToCrossed e₀ Φ).map
      (PiTwoGrothendieck.mkHom (𝟙 (SingleObj.star G)) 1) =
      𝟙 ((grothendieckToCrossed e₀ Φ).obj ⟨SingleObj.star G, ()⟩) := by
    rw [← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id]
  have hmid :
      (grothendieckToCrossed e₀ Φ).map (PiTwoGrothendieck.mkHom (𝟙 (SingleObj.star G)) 1) ≫
        (oneCellToCrossed e₀ Φ).map (TwoCellHom.ofHom φDown) =
      (oneCellToCrossed e₀ Φ).map (TwoCellHom.ofHom φDown) := by
    rw [hid]
    exact Category.id_comp _
  have hmap : (oneCellToCrossed e₀ Φ).map
      (𝟙 (⟨MonoidalSingleObj.star (MatCat ℚ), MonoidalSingleObj.star (MatCat ℚ),
        (⟨2⟩ : MatCat ℚ)⟩ : OneCell (MonoidalSingleObj (MatCat ℚ)))) =
      (oneCellToCrossed e₀ Φ).map (TwoCellHom.ofHom (φUp ≫ φDown)) := by
    rw [CategoryTheory.Functor.map_id, ← TwoCellHom.ofHom_comp, Functor.map_comp]
    exact hval'.trans
      (congrArg ((oneCellToCrossed e₀ Φ).map (TwoCellHom.ofHom φUp) ≫ ·) hmid)
  have htwo : (𝟙 (⟨MonoidalSingleObj.star (MatCat ℚ), MonoidalSingleObj.star (MatCat ℚ),
        (⟨2⟩ : MatCat ℚ)⟩ : OneCell (MonoidalSingleObj (MatCat ℚ)))) =
      TwoCellHom.ofHom (φUp ≫ φDown) :=
    (oneCellToCrossed e₀ Φ).map_injective hmap
  have hhom : (1 : Matrix (Fin 2) (Fin 2) ℚ) =
      (show Matrix (Fin 2) (Fin 1) ℚ from φUp) *
        (show Matrix (Fin 1) (Fin 2) ℚ from φDown) := by
    have h : 𝟙 ((⟨2⟩ : MatCat ℚ) :
        MonoidalSingleObj.star (MatCat ℚ) ⟶ MonoidalSingleObj.star (MatCat ℚ)) =
        φUp ≫ φDown := by
      have h' := congrArg (fun k :
          (⟨MonoidalSingleObj.star (MatCat ℚ), MonoidalSingleObj.star (MatCat ℚ),
            (⟨2⟩ : MatCat ℚ)⟩ : OneCell (MonoidalSingleObj (MatCat ℚ))) ⟶
          ⟨MonoidalSingleObj.star (MatCat ℚ), MonoidalSingleObj.star (MatCat ℚ),
            (⟨2⟩ : MatCat ℚ)⟩ ↦
          eqToHom (by rw [Subsingleton.elim k.hsrc rfl, Subsingleton.elim k.htgt rfl]) ≫
            k.hom) htwo
      simpa using h'
    exact h
  have hdet0 : ((show Matrix (Fin 2) (Fin 1) ℚ from φUp) *
      (show Matrix (Fin 1) (Fin 2) ℚ from φDown)).det = 0 :=
    Matrix.det_mul_eq_zero_of_card_lt _ _ (by simp)
  have hdet1 : (1 : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := Matrix.det_one
  rw [← hhom, hdet1] at hdet0
  norm_num at hdet0

/-- Sign automorphism action `Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ)` sending the
generator `ofAdd 1` to inversion `MulEquiv.inv (Multiplicative ℤ)`. -/
def zmod2SignAut : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ) where
  toFun x := if x.toAdd = 0 then 1 else MulEquiv.inv (Multiplicative ℤ)
  map_one' := by simp
  map_mul' x y := by
    have hpow : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : MulAut (Multiplicative ℤ))
            else MulEquiv.inv (Multiplicative ℤ)) =
          (if a = 0 then 1 else MulEquiv.inv (Multiplicative ℤ)) *
            (if b = 0 then 1 else MulEquiv.inv (Multiplicative ℤ)) := by
      intro a b
      have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h20 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
      · simp
      · simp [h10]
      · simp [h10]
      · simp only [h20, one_ne_zero, ↓reduceIte]
        exact MulEquiv.ext fun z ↦ by
          simp only [MulAut.one_apply, MulAut.mul_apply, MulEquiv.inv_apply, inv_inv]
    exact hpow x.toAdd y.toAdd

@[simp]
lemma zmod2SignAut_ofAdd_one (z : Multiplicative ℤ) :
    zmod2SignAut (Multiplicative.ofAdd (1 : ZMod 2)) z = z⁻¹ := by
  change (if (1 : ZMod 2) = 0 then (1 : MulAut (Multiplicative ℤ))
    else MulEquiv.inv (Multiplicative ℤ)) z = z⁻¹
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by decide)), MulEquiv.inv_apply]

/-- Erratum disproof: over `V = SingleObj (Multiplicative (ZMod 2))` and
`B = TwoSingleObj (Multiplicative ℤ)` with `π₂`-indexing `Φsign` induced by `zmod2SignAut`, the
vertical composite of `ketBra 1 g θ` and `ketBra 1 g 1` disagrees with both naive un-indexed
bra-ket placements (`ketBra (1 * (θ * 1)) (g ≫ g) 1` and `ketBra 1 (g ≫ g) ((θ * 1) * 1)`). -/
theorem obs_bracket_unindexed_counterexample :
    let e₀ : SingleObj (Multiplicative (ZMod 2)) ≃ TwoSingleObj (Multiplicative ℤ) :=
      Equiv.refl Unit
    let Φsign : PiTwoIndexing (SingleObj (Multiplicative (ZMod 2)))
        (TwoSingleObj (Multiplicative ℤ)) e₀ :=
      (abelianGroupPiTwoIndexingEquiv (Multiplicative (ZMod 2)) (Multiplicative ℤ)).symm
        zmod2SignAut
    let g : SingleObj.star (Multiplicative (ZMod 2)) ⟶
        SingleObj.star (Multiplicative (ZMod 2)) :=
      Multiplicative.ofAdd (1 : ZMod 2)
    let u₀ : TwoSingleObj (Multiplicative ℤ) := ()
    let θ : (𝟙 u₀ : u₀ ⟶ u₀) ⟶ 𝟙 u₀ := Multiplicative.ofAdd (1 : ℤ)
    let id₂ : (𝟙 u₀ : u₀ ⟶ u₀) ⟶ 𝟙 u₀ := (1 : Multiplicative ℤ)
    (CrossedProduct.vCompCell
        (CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
          (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
          (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) id₂ g θ)
        (CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
          (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
          (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) id₂ g id₂) ≠
      CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
        (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        (id₂ ≫ (θ ≫ id₂)) (g ≫ g) id₂) ∧
    (CrossedProduct.vCompCell
        (CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
          (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
          (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) id₂ g θ)
        (CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
          (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
          (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) id₂ g id₂) ≠
      CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
        (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        id₂ (g ≫ g) ((θ ≫ id₂) ≫ id₂)) := by
  intro e₀ Φsign g u₀ θ id₂
  have hg2 : g ≫ g = 𝟙 (SingleObj.star (Multiplicative (ZMod 2))) := by
    change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
    rw [← ofAdd_add]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, ofAdd_zero]
  have hval_eq : ∀ (a₁ a₂ b₁ b₂ : (𝟙 u₀ : u₀ ⟶ u₀) ⟶ 𝟙 u₀),
      CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
          (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
          (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) a₁ (g ≫ g) b₁ =
        CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
          (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
          (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) a₂ (g ≫ g) b₂ →
      a₁ ≫ b₁ = a₂ ≫ b₂ := by
    intro a₁ a₂ b₁ b₂ hEq
    have hv := congrArg CrossedProduct.SqCell.val hEq
    have htoG : ∀ c : (𝟙 u₀ : u₀ ⟶ u₀) ⟶ 𝟙 u₀,
        (oneCellToCrossed e₀ Φsign).map (TwoCellHom.ofHom c) =
          (grothendieckToCrossed e₀ Φsign).map
            (PiTwoGrothendieck.mkHom (𝟙 (SingleObj.star (Multiplicative (ZMod 2))))
              ⟨c⟩) := by
      intro c
      have hs := Functor.congr_hom
        (piTwoUnionToOneCell_comp_oneCellToCrossed e₀ Φsign)
        (⟨rfl, ⟨c⟩⟩ : (⟨SingleObj.star (Multiplicative (ZMod 2))⟩ :
          PiTwoUnion (SingleObj (Multiplicative (ZMod 2)))
            (TwoSingleObj (Multiplicative ℤ)) e₀) ⟶ ⟨_⟩)
      have h1 : (piTwoUnionToOneCell e₀).map (⟨rfl, ⟨c⟩⟩ :
          (⟨SingleObj.star (Multiplicative (ZMod 2))⟩ :
            PiTwoUnion (SingleObj (Multiplicative (ZMod 2)))
              (TwoSingleObj (Multiplicative ℤ)) e₀) ⟶ ⟨_⟩) =
          TwoCellHom.ofHom c :=
        piTwoUnionToOneCell_map_rfl e₀ _ ⟨c⟩
      simpa [Functor.comp_map, h1, piTwoUnionToGrothendieck_map, eqToHom_refl] using hs
    rw [CrossedProduct.ketBra_val, CrossedProduct.ketBra_val,
      htoG a₁, htoG b₁, htoG a₂, htoG b₂,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp] at hv
    have hgf := (grothendieckToCrossed e₀ Φsign).map_injective hv
    have hfib := congrArg Grothendieck.Hom.fiber hgf
    rw [PiTwoGrothendieck.comp_eq, PiTwoGrothendieck.comp_eq,
      PiTwoGrothendieck.comp_eq, PiTwoGrothendieck.comp_eq] at hfib
    let x₁ : PiTwo (TwoSingleObj (Multiplicative ℤ)) u₀ := ⟨a₁⟩
    let y₁ : PiTwo (TwoSingleObj (Multiplicative ℤ)) u₀ := ⟨b₁⟩
    let x₂ : PiTwo (TwoSingleObj (Multiplicative ℤ)) u₀ := ⟨a₂⟩
    let y₂ : PiTwo (TwoSingleObj (Multiplicative ℤ)) u₀ := ⟨b₂⟩
    have hfib' : y₁ * x₁ = y₂ * x₂ := by
      simpa [x₁, y₁, x₂, y₂, hg2, Φsign.map_id, MonoidHom.id_apply, mul_one, one_mul]
        using hfib
    rw [mul_comm y₁ x₁, mul_comm y₂ x₂] at hfib'
    exact congrArg PiTwo.val hfib'
  have hcomp : CrossedProduct.vCompCell
      (CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
        (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) id₂ g θ)
      (CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
        (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2)))) id₂ g id₂) =
      CrossedProduct.ketBra (e := e₀) (Φ := Φsign)
        (a := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        (a' := CrossedProduct.mk (SingleObj.star (Multiplicative (ZMod 2))))
        id₂ (g ≫ g) (Multiplicative.ofAdd (-1 : ℤ)) := by
    have hv := CrossedProduct.ketBra_vComp (e := e₀) (Φ := Φsign) id₂ g θ id₂ g id₂
    refine hv.trans (congrArg (CrossedProduct.ketBra (e := e₀) (Φ := Φsign) id₂ (g ≫ g)) ?_)
    dsimp [Φsign, θ, id₂, g]
    rw [abelianGroupPiTwoIndexingEquiv_symm_apply_map]
    simp only [twoSingleObjPiTwoEquiv_apply, twoSingleObjPiTwoEquiv_symm_apply,
      zmod2SignAut_ofAdd_one]
    rfl
  rw [hcomp]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hmul := hval_eq _ _ _ _ h1
    change (1 : Multiplicative ℤ) * Multiplicative.ofAdd (-1 : ℤ) =
      (1 : Multiplicative ℤ) * (Multiplicative.ofAdd (1 : ℤ) * 1) * 1 at hmul
    simp only [one_mul, mul_one] at hmul
    exact absurd (congrArg Multiplicative.toAdd hmul) (by decide)
  · have hmul := hval_eq _ _ _ _ h2
    change (1 : Multiplicative ℤ) * Multiplicative.ofAdd (-1 : ℤ) =
      (1 : Multiplicative ℤ) * (Multiplicative.ofAdd (1 : ℤ) * 1 * 1) at hmul
    simp only [one_mul, mul_one] at hmul
    exact absurd (congrArg Multiplicative.toAdd hmul) (by decide)

end ErrataAndNonVacuity

end Papers.arxiv_2310_18673
