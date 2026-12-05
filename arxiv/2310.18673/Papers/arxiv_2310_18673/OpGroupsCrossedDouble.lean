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

public import Papers.arxiv_2310_18673.GroupsCrossedDouble
public import Papers.arxiv_2310_18673.FreeDoubleCounterexample
public import Papers.arxiv_2310_18673.OpCrossedProduct

/-!
# Opindexing Group Crossed-Product Double Categories and Dual Non-Crossed-Product Result

Formalizes the dual `π₂`-opindexing group crossed-product double category example and the dual
`π₂`-opindexing half of the free globularly
generated counterexample from Section 5 of
Orendain–Maldonado-Herrera, *Internalizations of decorated bicategories via $\pi_2$-indexings*
(`arXiv:2310.18673`):

1. **Opindexing group crossed product `2Ω A ⋊_Ψ Ω G`**:
   For a contravariant action `ψ : Gᵐᵒᵖ →* MulAut A` corresponding to
   `Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ`, establishes the classification of
   squares (`opCrossedGroupSq_left_eq_right`, `opCrossedGroupSq`, `opCrossedGroupSqEquiv`),
   subdivision (`opCrossedGroupSq_eq_vComp`), horizontal and vertical composition laws
   (`opCrossedGroupSq_hComp`, `opCrossedGroupSq_vComp`), and strict category isomorphisms
   `opCrossedGroupMorCatIsoSemidirect` and `opCrossedGroupMorCatIsoSemidirectOp` with
   `SingleObj (A ⋊[ψ] Gᵐᵒᵖ)` and `(SingleObj (A ⋊[ψ] Gᵐᵒᵖ))ᵒᵖ`.
2. **Dual non-crossed-product theorem**:
   `isEmpty_strictDoubleIso_opCrossedProduct` proves that `FreeDouble` ($Q_{(B^*, B)}$) is not
   strictly isomorphic to any `OpCrossedProduct V B e Ψ`, completing `\label{ex:notcrossedprod}`.

## Source correspondence

Formalizes Section 5, Example `\label{ex:groupsdoublecat}` (`main.tex`, lines 3011–3135) and
the `π₂`-opindexing conclusion of Example `\label{ex:notcrossedprod}` (`main.tex`, lines
3612–3692) of `arXiv:2310.18673`, under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u u₁ u₂

section OpindexingGroupCrossedProduct

variable {G : Type u₁} [Group G] {A : Type u₂} [CommGroup A]

private lemma oneCellToOpCrossed_piTwo_eq {ψ : Gᵐᵒᵖ →* MulAut A} (a : A) :
    (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map
      (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩) =
    (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map
      (PiTwoOpGrothendieck.mkHom (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ)
        (a := SingleObj.star G) (b := SingleObj.star G) (𝟙 (SingleObj.star G)) ⟨a⟩) := by
  have hs := Functor.congr_hom
    (piTwoUnionToOneCell_comp_oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A)
      (Equiv.refl Unit) ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ))
    (⟨rfl, ⟨a⟩⟩ :
      (⟨SingleObj.star G⟩ : PiTwoUnion (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)) ⟶
        ⟨SingleObj.star G⟩)
  simpa only [Functor.comp_map, piTwoUnionToOneCell_map_rfl,
    piTwoUnionToOpGrothendieck_map, eqToHom_refl, Category.id_comp, Category.comp_id] using hs

/-- Canonical square in `2Ω A ⋊_Ψ Ω G` parameterized by `(g, a) ∈ G × A`, with vertical
boundaries `g` and `g` and underlying op-Grothendieck morphism `mkHom g ⟨a⟩`. -/
def opCrossedGroupSq {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) (a : A) :
    OpCrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
      (e := Equiv.refl Unit) (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ)
      (a := OpCrossedProduct.mk (SingleObj.star G))
      (b := OpCrossedProduct.mk (SingleObj.star G))
      (a' := OpCrossedProduct.mk (SingleObj.star G))
      (b' := OpCrossedProduct.mk (SingleObj.star G))
      () (g : SingleObj.star G ⟶ SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G) () where
  val := (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map
    (PiTwoOpGrothendieck.mkHom (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ)
      (a := SingleObj.star G) (b := SingleObj.star G) g ⟨a⟩)
  hL := by simp
  hR := by simp

@[simp]
lemma opCrossedGroupSq_val {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) (a : A) :
    (opCrossedGroupSq (ψ := ψ) g a).val =
      (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map
        (PiTwoOpGrothendieck.mkHom (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ)
          (a := SingleObj.star G) (b := SingleObj.star G) g ⟨a⟩) := by
  rfl

/-- Subdivision of a square `(g, a)` in `2Ω A ⋊_Ψ Ω G` as the vertical composite of the globular
2-cell `a` followed by the horizontal identity square `U_g`. -/
theorem opCrossedGroupSq_eq_vComp {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) (a : A) :
    castSq (D := OpCrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ))
      rfl
      (Category.id_comp (X := SingleObj.star G) (Y := SingleObj.star G)
        (g : SingleObj.star G ⟶ SingleObj.star G))
      (Category.id_comp (X := SingleObj.star G) (Y := SingleObj.star G)
        (g : SingleObj.star G ⟶ SingleObj.star G))
      rfl
      (OpCrossedProduct.vCompCell
        (OpCrossedProduct.ofGlobular2Cell (V := SingleObj G) (B := TwoSingleObj A)
          (e := Equiv.refl Unit)
          (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ)
          (a := OpCrossedProduct.mk (SingleObj.star G))
          (b := OpCrossedProduct.mk (SingleObj.star G))
          (M := ()) (M' := ()) a)
        (OpCrossedProduct.ofHId (V := SingleObj G) (B := TwoSingleObj A) (e := Equiv.refl Unit)
          (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ)
          (a := OpCrossedProduct.mk (SingleObj.star G))
          (a' := OpCrossedProduct.mk (SingleObj.star G))
          (g : SingleObj.star G ⟶ SingleObj.star G))) =
    opCrossedGroupSq (ψ := ψ) g a := by
  refine (castSq_eq_iff_heq _ _ _ _ _ _).mpr ?_
  refine OpCrossedProduct.sqCell_heq rfl
    (Category.id_comp (X := SingleObj.star G) (Y := SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G))
    (Category.id_comp (X := SingleObj.star G) (Y := SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G))
    rfl (heq_of_eq ?_)
  rw [OpCrossedProduct.vCompCell_val, OpCrossedProduct.ofGlobular2Cell_val,
    OpCrossedProduct.ofHId_val, opCrossedGroupSq_val]
  change (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map
      (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩) ≫
    (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map
      (PiTwoOpGrothendieck.mkHom (a := SingleObj.star G) (b := SingleObj.star G)
        (g : SingleObj.star G ⟶ SingleObj.star G) 1) = _
  rw [oneCellToOpCrossed_piTwo_eq, ← Functor.map_comp, ← PiTwoOpGrothendieck.mkHom_eq_comp_unit]

/-- Every square in `2Ω A ⋊_Ψ Ω G` has equal left and right vertical boundaries. -/
theorem opCrossedGroupSq_left_eq_right {ψ : Gᵐᵒᵖ →* MulAut A}
    {a b a' b' : OpCrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)}
    {M : Pro a b}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    {M' : Pro a' b'}
    (α : OpCrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
      (e := Equiv.refl Unit) (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ) M u v M') :
    u = v := by
  classical
  rcases a with ⟨⟨⟩⟩; rcases b with ⟨⟨⟩⟩; rcases a' with ⟨⟨⟩⟩; rcases b' with ⟨⟨⟩⟩
  by_cases hP : ∃ χ : (⟨(), (), M⟩ : OneCell (TwoSingleObj A)) ⟶ ⟨(), (), M'⟩,
      (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map χ = α.val
  · rcases hP with ⟨χ, hχ⟩
    have hu : (u : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (SingleObj.star G) := by
      have hL := α.hL
      rw [← hχ, opCrossedSquareCatFrameHom_oneCell] at hL
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL
      exact hL.symm
    have hv : (v : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (SingleObj.star G) := by
      have hR := α.hR
      rw [← hχ, opCrossedSquareCatFrameHom_oneCell] at hR
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hR
      exact hR.symm
    exact hu.trans hv.symm
  · obtain ⟨_, _, huv, _, _, _⟩ := OpCrossedProduct.exists_canon_of_not_oneCell α hP
    exact eq_of_heq huv

private lemma opCrossedGroupSq_injective {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) :
    Function.Injective (opCrossedGroupSq (ψ := ψ) g) := by
  intro a₁ a₂ h
  have hval : (opCrossedGroupSq (ψ := ψ) g a₁).val = (opCrossedGroupSq (ψ := ψ) g a₂).val :=
    congrArg OpCrossedProduct.SqCell.val h
  simp only [opCrossedGroupSq_val] at hval
  have hmk := (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
    ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)).map_injective hval
  exact congrArg (fun k ↦ k.unop.fiber.val) hmk

private lemma opCrossedGroupSq_surjective {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) :
    Function.Surjective (opCrossedGroupSq (ψ := ψ) g) := by
  classical
  intro α
  let Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ
  by_cases hP : ∃ χ : (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)) ⟶ ⟨(), (), ()⟩,
      (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map χ =
        α.val
  · rcases hP with ⟨χ, hχ⟩
    have hg : (g : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (SingleObj.star G) := by
      have hL := α.hL
      rw [← hχ, opCrossedSquareCatFrameHom_oneCell] at hL
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL
      exact hL.symm
    refine ⟨χ.hom, ?_⟩
    apply OpCrossedProduct.SqCell.ext
    rw [opCrossedGroupSq_val, ← hχ]
    have hχ' : χ = piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨χ.hom⟩ := by ext; rfl
    calc (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).map (PiTwoOpGrothendieck.mkHom (Ψ := Ψ)
            (a := SingleObj.star G) (b := SingleObj.star G) g ⟨χ.hom⟩)
        = (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
            Ψ).map (PiTwoOpGrothendieck.mkHom (Ψ := Ψ)
              (a := SingleObj.star G) (b := SingleObj.star G)
              (𝟙 (SingleObj.star G)) ⟨χ.hom⟩) := by
            rw [hg]
      _ = (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map
            (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨χ.hom⟩) :=
          (oneCellToOpCrossed_piTwo_eq χ.hom).symm
      _ = (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map
            χ :=
          congrArg _ hχ'.symm
  · obtain ⟨_, _, _, φUp, φDown, hαcanon⟩ := OpCrossedProduct.exists_canon_of_not_oneCell α hP
    have hα := eq_of_heq hαcanon
    refine ⟨φUp.hom * ψ (MulOpposite.op g) φDown.hom, ?_⟩
    apply OpCrossedProduct.SqCell.ext
    rw [opCrossedGroupSq_val, hα]
    have hup : (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).map φUp =
        (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).map (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨φUp.hom⟩) :=
      congrArg _ (by ext; rfl)
    have hdn : (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).map φDown =
        (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).map (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨φDown.hom⟩) :=
      congrArg _ (by ext; rfl)
    rw [hup, hdn, oneCellToOpCrossed_piTwo_eq, oneCellToOpCrossed_piTwo_eq,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [PiTwoOpGrothendieck.comp_eq, PiTwoOpGrothendieck.comp_eq, Category.id_comp,
      Category.comp_id]
    simp only [abelianGroupPiTwoOpindexingEquiv_symm_apply_mapOp, twoSingleObjPiTwoEquiv_apply,
      twoSingleObjPiTwoEquiv_symm_apply, SingleObj.id_as_one, MulOpposite.op_one, map_one,
      MulAut.one_apply, one_mul]
    rfl

private lemma opCrossedGroupSq_bijective {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) :
    Function.Bijective (opCrossedGroupSq (ψ := ψ) g) :=
  ⟨opCrossedGroupSq_injective g, opCrossedGroupSq_surjective g⟩

/-- Bijection identifying squares in `2Ω A ⋊_Ψ Ω G` with vertical boundaries `g, g` with
elements of `A`. -/
noncomputable def opCrossedGroupSqEquiv {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) :
    A ≃ OpCrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
      (e := Equiv.refl Unit) (Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ)
      (a := OpCrossedProduct.mk (SingleObj.star G))
      (b := OpCrossedProduct.mk (SingleObj.star G))
      (a' := OpCrossedProduct.mk (SingleObj.star G))
      (b' := OpCrossedProduct.mk (SingleObj.star G))
      () (g : SingleObj.star G ⟶ SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G) () :=
  Equiv.ofBijective (opCrossedGroupSq (ψ := ψ) g) (opCrossedGroupSq_bijective g)

@[simp]
lemma opCrossedGroupSqEquiv_apply {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) (a : A) :
    opCrossedGroupSqEquiv (ψ := ψ) g a = opCrossedGroupSq (ψ := ψ) g a :=
  Equiv.ofBijective_apply (opCrossedGroupSq (ψ := ψ) g) (opCrossedGroupSq_bijective g) a

@[simp]
lemma opCrossedGroupSqEquiv_symm_opCrossedGroupSq {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) (a : A) :
    (opCrossedGroupSqEquiv (ψ := ψ) g).symm (opCrossedGroupSq (ψ := ψ) g a) = a :=
  (opCrossedGroupSqEquiv (ψ := ψ) g).symm_apply_apply a

/-- Horizontal composition in `2Ω A ⋊_Ψ Ω G`: `(g, a) ⋆_h (g, b) = (g, a * b)`. -/
theorem opCrossedGroupSq_hComp {ψ : Gᵐᵒᵖ →* MulAut A} (g : G) (a b : A) :
    OpCrossedProduct.hCompCell
        (opCrossedGroupSq (ψ := ψ) g a) (opCrossedGroupSq (ψ := ψ) g b) =
      opCrossedGroupSq (ψ := ψ) g (a * b) := by
  let Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ
  have hcanon : ∀ x : A, (opCrossedGroupSq (ψ := ψ) g x).val =
      (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map
          (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨x⟩) ≫
        (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).map (PiTwoOpGrothendieck.mkHom (a := SingleObj.star G) (b := SingleObj.star G) g 1) ≫
        (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map
          (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A))) := by
    intro x
    have hid : (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).map (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A))) =
        𝟙 ((oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          Ψ).obj ⟨(), (), ()⟩) :=
      CategoryTheory.Functor.map_id _ _
    rw [opCrossedGroupSq_val, PiTwoOpGrothendieck.mkHom_eq_comp_unit, Functor.map_comp,
      ← oneCellToOpCrossed_piTwo_eq, hid]
    exact congrArg
      ((oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map
        (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨x⟩) ≫ ·)
      (Category.comp_id _).symm
  apply OpCrossedProduct.SqCell.ext
  rw [OpCrossedProduct.hCompCell_val_of_canon (opCrossedGroupSq (ψ := ψ) g a)
      (opCrossedGroupSq (ψ := ψ) g b) (piTwoToTwoCell ⟨a⟩) (𝟙 _) (piTwoToTwoCell ⟨b⟩) (𝟙 _)
      (hcanon a) (hcanon b), OpCrossedProduct.hCompCanon_def, hcanon (a * b)]
  have htop : CrossedProduct.hCompTwoCell
        (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩)
        (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨b⟩) ≫
      CrossedProduct.unitMulHom (B := TwoSingleObj A) () =
      piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a * b⟩ := by
    ext
    simp only [TwoCellHom.comp_hom, eqToHom_refl, CrossedProduct.unitMulHom_hom,
      TwoCellHom.transport_rfl, CrossedProduct.hCompTwoCell_hom, piTwoToTwoCell_hom,
      Category.id_comp, Category.comp_id]
    rfl
  have hbot : CrossedProduct.unitMulInv (B := TwoSingleObj A) () ≫
      CrossedProduct.hCompTwoCell (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)))
        (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A))) =
      𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)) := by
    ext
    simp only [TwoCellHom.comp_hom, eqToHom_refl, CrossedProduct.unitMulInv_hom,
      TwoCellHom.transport_rfl, CrossedProduct.hCompTwoCell_hom, TwoCellHom.id_hom,
      Category.id_comp]
    change (1 : A) * (1 : A) = (1 : A)
    exact mul_one 1
  change (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map
      (CrossedProduct.hCompTwoCell
        (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩)
        (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨b⟩) ≫
        CrossedProduct.unitMulHom (B := TwoSingleObj A) ()) ≫ _ ≫
    (oneCellToOpCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Ψ).map
      (CrossedProduct.unitMulInv (B := TwoSingleObj A) () ≫
        CrossedProduct.hCompTwoCell (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)))
          (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)))) = _
  rw [htop, hbot]

/-- Vertical composition in `2Ω A ⋊_Ψ Ω G`: `(g, a) ⋆_v (h, b) = (h * g, a * ψ (op g) b)`
where `h * g = g ≫ h` in `SingleObj G`. -/
theorem opCrossedGroupSq_vComp {ψ : Gᵐᵒᵖ →* MulAut A} (g h : G) (a b : A) :
    OpCrossedProduct.vCompCell
        (opCrossedGroupSq (ψ := ψ) g a) (opCrossedGroupSq (ψ := ψ) h b) =
      opCrossedGroupSq (ψ := ψ) (h * g) (a * ψ (MulOpposite.op g) b) := by
  apply OpCrossedProduct.SqCell.ext
  rw [OpCrossedProduct.vCompCell_val, opCrossedGroupSq_val, opCrossedGroupSq_val,
    opCrossedGroupSq_val, ← Functor.map_comp, PiTwoOpGrothendieck.comp_eq]
  rfl

/-- Strict isomorphism between the category of morphisms `(2Ω A ⋊_Ψ Ω G)₁` and the delooping
groupoid `SingleObj (A ⋊[ψ] Gᵐᵒᵖ)` (`\label{ex:groupsdoublecat}`, opindexing case). -/
noncomputable def opCrossedGroupMorCatIsoSemidirect (ψ : Gᵐᵒᵖ →* MulAut A) :
    StrictFunctorIso
      (DoubleMorObj (OpCrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)))
      (SingleObj (A ⋊[ψ] Gᵐᵒᵖ)) := by
  let Ψ := (abelianGroupPiTwoOpindexingEquiv G A).symm ψ
  let D := OpCrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit) Ψ
  let a₀ : D := OpCrossedProduct.mk (SingleObj.star G)
  let X₀ : DoubleMorObj D := ⟨a₀, a₀, hId a₀⟩
  let mor : ∀ {X Y : DoubleMorObj D}, G → (X.src ⟶ Y.src) := fun g ↦ g
  let morR : ∀ {X Y : DoubleMorObj D}, G → (X.tgt ⟶ Y.tgt) := fun g ↦ g
  let toG : ∀ {X Y : DoubleMorObj D}, (X.src ⟶ Y.src) → G := fun f ↦ f
  let toSem : ∀ {X Y : SingleObj (A ⋊[ψ] Gᵐᵒᵖ)}, (X ⟶ Y) → A ⋊[ψ] Gᵐᵒᵖ := fun x ↦ x
  let morSem : (A ⋊[ψ] Gᵐᵒᵖ) →
      (SingleObj.star (A ⋊[ψ] Gᵐᵒᵖ) ⟶ SingleObj.star (A ⋊[ψ] Gᵐᵒᵖ)) := fun x ↦ x
  have hobj : ∀ X : DoubleMorObj D, X = X₀ := by
    rintro ⟨⟨xs⟩, ⟨xt⟩, xp⟩
    have hxs : xs = SingleObj.star G := Unit.ext xs (SingleObj.star G)
    have hxt : xt = SingleObj.star G := Unit.ext xt (SingleObj.star G)
    subst hxs hxt
    have hxp : xp = hId a₀ := Unit.ext xp (hId a₀)
    exact DoubleMorObj.ext rfl rfl (heq_of_eq hxp)
  let mkCell : ∀ (g : G) (a : A),
      Sq X₀.pro (mor (X := X₀) (Y := X₀) g) (morR (X := X₀) (Y := X₀) g) X₀.pro := fun g a ↦
    castSq (D := D) rfl rfl rfl rfl (opCrossedGroupSq (ψ := ψ) g a)
  let extract : ∀ {X Y : DoubleMorObj D}, (X ⟶ Y) → A := fun {X Y} α ↦
    (opCrossedGroupSqEquiv (ψ := ψ) (toG α.left)).symm
      (castSq (D := D) rfl rfl (opCrossedGroupSq_left_eq_right (ψ := ψ) α.sq).symm rfl α.sq)
  have hextract_spec : ∀ {X Y : DoubleMorObj D} (α : X ⟶ Y),
      HEq α.sq (opCrossedGroupSq (ψ := ψ) (toG α.left) (extract α)) := by
    intro X Y α
    have hlr : α.left = α.right := opCrossedGroupSq_left_eq_right (ψ := ψ) α.sq
    let sq' : OpCrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
        (e := Equiv.refl Unit) (Ψ := Ψ)
        (a := OpCrossedProduct.mk (SingleObj.star G))
        (b := OpCrossedProduct.mk (SingleObj.star G))
        (a' := OpCrossedProduct.mk (SingleObj.star G))
        (b' := OpCrossedProduct.mk (SingleObj.star G))
        () (toG α.left) (toG α.left) () :=
      castSq (D := D) rfl rfl hlr.symm rfl α.sq
    have h1 : opCrossedGroupSq (ψ := ψ) (toG α.left) (extract α) = sq' :=
      (opCrossedGroupSqEquiv (ψ := ψ) (toG α.left)).apply_symm_apply sq'
    rw [h1]
    exact (castSq_heq rfl rfl hlr.symm rfl α.sq).symm
  have hextract_eq : ∀ (g : G) (a : A),
      extract (X := X₀) (Y := X₀) ⟨mor g, morR g, mkCell g a⟩ = a := by
    intro g a
    have h1 : HEq (⟨mor g, morR g, mkCell g a⟩ : X₀ ⟶ X₀).sq
        (opCrossedGroupSq (ψ := ψ) g
          (extract (X := X₀) (Y := X₀) ⟨mor g, morR g, mkCell g a⟩)) :=
      hextract_spec ⟨mor g, morR g, mkCell g a⟩
    have h2 : HEq (⟨mor g, morR g, mkCell g a⟩ : X₀ ⟶ X₀).sq
        (opCrossedGroupSq (ψ := ψ) g a) :=
      castSq_heq rfl rfl rfl rfl _
    exact opCrossedGroupSq_injective g (eq_of_heq (h1.symm.trans h2))
  let toF : DoubleMorObj D ⥤ SingleObj (A ⋊[ψ] Gᵐᵒᵖ) :=
    { obj := fun _ ↦ SingleObj.star (A ⋊[ψ] Gᵐᵒᵖ)
      map := fun {X Y} α ↦
        morSem (⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹
      map_id := fun X ↦ by
        have hX : X = X₀ := hobj X
        subst hX
        have hid : vIdSq X₀.pro = mkCell (1 : G) (1 : A) := by
          refine Eq.symm ((castSq_eq_iff_heq _ _ _ _ _ _).mpr ?_)
          refine heq_of_eq (OpCrossedProduct.SqCell.ext ?_)
          change (opCrossedGroupSq (ψ := ψ) (1 : G) (1 : A)).val =
            (OpCrossedProduct.vIdCell (V := SingleObj G) (B := TwoSingleObj A)
              (e := Equiv.refl Unit) (Ψ := Ψ) (a := a₀) (b := a₀) ()).val
          rw [OpCrossedProduct.vIdCell_val, opCrossedGroupSq_val]
          change (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A)
            (Equiv.refl Unit) Ψ).map (PiTwoOpGrothendieck.mkHom (a := SingleObj.star G)
              (b := SingleObj.star G) (𝟙 (SingleObj.star G)) 1) = 𝟙 _
          rw [← PiTwoOpGrothendieck.id_eq, CategoryTheory.Functor.map_id]
        have heq : (𝟙 X₀ : X₀ ⟶ X₀) = ⟨mor (1 : G), morR (1 : G), mkCell (1 : G) (1 : A)⟩ :=
          DoubleMorHom.ext (SingleObj.id_as_one G a₀.as) (SingleObj.id_as_one G a₀.as)
            (heq_of_eq hid)
        change (⟨extract (𝟙 X₀), MulOpposite.op (toG (𝟙 X₀ : X₀ ⟶ X₀).left)⟩ :
          A ⋊[ψ] Gᵐᵒᵖ)⁻¹ = 1
        rw [heq, hextract_eq]
        exact inv_one
      map_comp := fun {X Y Z} α β ↦ by
        have hX : X = X₀ := hobj X
        have hY : Y = X₀ := hobj Y
        have hZ : Z = X₀ := hobj Z
        subst hX hY hZ
        have hlrα : α.left = α.right := opCrossedGroupSq_left_eq_right (ψ := ψ) α.sq
        have hlrβ : β.left = β.right := opCrossedGroupSq_left_eq_right (ψ := ψ) β.sq
        have hα := hextract_spec α
        have hβ := hextract_spec β
        have hcm : α.left ≫ β.left = mor (toG β.left * toG α.left) :=
          SingleObj.comp_as_mul G (x := a₀.as) (y := a₀.as) (z := a₀.as) α.left β.left
        have hcmR : α.right ≫ β.right = morR (toG β.left * toG α.left) := by
          rw [← hlrα, ← hlrβ]; exact hcm
        have hv : HEq (α ≫ β).sq (mkCell (toG β.left * toG α.left)
            (extract α * ψ (MulOpposite.op (toG α.left)) (extract β))) := by
          change HEq (vCompSq α.sq β.sq) (castSq (D := D) rfl rfl rfl rfl _)
          refine HEq.trans ?_ (castSq_heq rfl rfl rfl rfl _).symm
          rw [← opCrossedGroupSq_vComp]
          exact vCompSq_heq rfl rfl rfl rfl hlrα.symm rfl hlrβ.symm hα hβ
        have hcomp : (α ≫ β) = ⟨mor (toG β.left * toG α.left), morR (toG β.left * toG α.left),
            mkCell (toG β.left * toG α.left)
              (extract α * ψ (MulOpposite.op (toG α.left)) (extract β))⟩ :=
          DoubleMorHom.ext hcm hcmR hv
        have hmul : morSem (⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ ≫
            morSem (⟨extract β, MulOpposite.op (toG β.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ =
            (⟨extract β, MulOpposite.op (toG β.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ *
              (⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ :=
          SingleObj.comp_as_mul (A ⋊[ψ] Gᵐᵒᵖ)
            (morSem (⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹)
            (morSem (⟨extract β, MulOpposite.op (toG β.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹)
        change morSem (⟨extract (α ≫ β), MulOpposite.op (toG (α ≫ β).left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ = _
        rw [hcomp, hextract_eq, hmul, ← mul_inv_rev]
        rfl }
  let invF : SingleObj (A ⋊[ψ] Gᵐᵒᵖ) ⥤ DoubleMorObj D :=
    { obj := fun _ ↦ X₀
      map := fun x ↦
        ⟨mor (toSem x)⁻¹.right.unop, morR (toSem x)⁻¹.right.unop,
          mkCell (toSem x)⁻¹.right.unop (toSem x)⁻¹.left⟩
      map_id := fun _ ↦ by
        have h1 : (1 : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ = 1 := inv_one
        have hid : mkCell (1 : G) (1 : A) = vIdSq X₀.pro := by
          refine (castSq_eq_iff_heq _ _ _ _ _ _).mpr ?_
          refine heq_of_eq (OpCrossedProduct.SqCell.ext ?_)
          change (opCrossedGroupSq (ψ := ψ) (1 : G) (1 : A)).val =
            (OpCrossedProduct.vIdCell (V := SingleObj G) (B := TwoSingleObj A)
              (e := Equiv.refl Unit) (Ψ := Ψ) (a := a₀) (b := a₀) ()).val
          rw [opCrossedGroupSq_val, OpCrossedProduct.vIdCell_val]
          change (opGrothendieckToOpCrossed (V := SingleObj G) (B := TwoSingleObj A)
            (Equiv.refl Unit) Ψ).map (PiTwoOpGrothendieck.mkHom (a := SingleObj.star G)
              (b := SingleObj.star G) (𝟙 (SingleObj.star G)) 1) = 𝟙 _
          rw [← PiTwoOpGrothendieck.id_eq, CategoryTheory.Functor.map_id]
        refine DoubleMorHom.ext ?_ ?_ ?_
        · change mor (1 : A ⋊[ψ] Gᵐᵒᵖ)⁻¹.right.unop = 𝟙 a₀.as
          rw [h1]; exact (SingleObj.id_as_one G a₀.as).symm
        · change morR (1 : A ⋊[ψ] Gᵐᵒᵖ)⁻¹.right.unop = 𝟙 a₀.as
          rw [h1]; exact (SingleObj.id_as_one G a₀.as).symm
        · refine HEq.trans ?_ (heq_of_eq hid)
          change HEq (mkCell (1 : A ⋊[ψ] Gᵐᵒᵖ)⁻¹.right.unop (1 : A ⋊[ψ] Gᵐᵒᵖ)⁻¹.left)
            (mkCell (1 : G) (1 : A))
          rw [h1]
          rfl
      map_comp := fun x y ↦ by
        have hxy : (toSem y * toSem x)⁻¹ = (toSem x)⁻¹ * (toSem y)⁻¹ :=
          mul_inv_rev (toSem y) (toSem x)
        have hr : (toSem (x ≫ y))⁻¹.right.unop =
            (toSem y)⁻¹.right.unop * (toSem x)⁻¹.right.unop := by
          change (toSem y * toSem x)⁻¹.right.unop = _
          rw [hxy]; rfl
        have hl : (toSem (x ≫ y))⁻¹.left =
            (toSem x)⁻¹.left * ψ (MulOpposite.op (toSem x)⁻¹.right.unop) (toSem y)⁻¹.left := by
          change (toSem y * toSem x)⁻¹.left = _
          rw [hxy]; rfl
        refine DoubleMorHom.ext hr hr ?_
        change HEq (mkCell (toSem (x ≫ y))⁻¹.right.unop (toSem (x ≫ y))⁻¹.left)
          (vCompSq (mkCell (toSem x)⁻¹.right.unop (toSem x)⁻¹.left)
            (mkCell (toSem y)⁻¹.right.unop (toSem y)⁻¹.left))
        refine (castSq_heq rfl rfl rfl rfl _).trans ?_
        refine HEq.trans ?_
          (vCompSq_heq rfl rfl rfl rfl rfl rfl rfl
            (castSq_heq rfl rfl rfl rfl _).symm (castSq_heq rfl rfl rfl rfl _).symm)
        change HEq _ (OpCrossedProduct.vCompCell
          (opCrossedGroupSq (ψ := ψ) (toSem x)⁻¹.right.unop (toSem x)⁻¹.left)
          (opCrossedGroupSq (ψ := ψ) (toSem y)⁻¹.right.unop (toSem y)⁻¹.left))
        refine HEq.trans ?_
          (heq_of_eq (opCrossedGroupSq_vComp (ψ := ψ)
            (toSem x)⁻¹.right.unop (toSem y)⁻¹.right.unop
            (toSem x)⁻¹.left (toSem y)⁻¹.left).symm)
        refine OpCrossedProduct.sqCell_heq rfl hr hr rfl (heq_of_eq ?_)
        rw [opCrossedGroupSq_val, opCrossedGroupSq_val, hr, hl] }
  refine ⟨toF, invF, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun X ↦ (hobj X).symm) (fun X Y α ↦ ?_)
    have hX : X = X₀ := hobj X
    have hY : Y = X₀ := hobj Y
    subst hX hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hlr : α.left = α.right := opCrossedGroupSq_left_eq_right (ψ := ψ) α.sq
    refine DoubleMorHom.ext ?_ ?_ ?_
    · change ((⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹)⁻¹.right.unop =
        α.left
      rw [inv_inv]; rfl
    · change ((⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹)⁻¹.right.unop =
        α.right
      rw [inv_inv]; exact hlr
    · change HEq (mkCell
          ((⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹)⁻¹.right.unop
          ((⟨extract α, MulOpposite.op (toG α.left)⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹)⁻¹.left)
        α.sq
      rw [inv_inv]
      exact (castSq_heq rfl rfl rfl rfl _).trans (hextract_spec α).symm
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ x ↦ ?_)
    change (⟨extract ⟨mor (toSem x)⁻¹.right.unop, morR (toSem x)⁻¹.right.unop,
        mkCell (toSem x)⁻¹.right.unop (toSem x)⁻¹.left⟩,
      MulOpposite.op (toSem x)⁻¹.right.unop⟩ : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ = 𝟙 _ ≫ x ≫ 𝟙 _
    rw [hextract_eq, MulOpposite.op_unop, Category.id_comp, Category.comp_id]
    exact inv_inv (toSem x)

/-- Strict isomorphism between the category of morphisms `(2Ω A ⋊_Ψ Ω G)₁` and the opposite
delooping groupoid `(SingleObj (A ⋊[ψ] Gᵐᵒᵖ))ᵒᵖ` (`\label{ex:groupsdoublecat}`, opindexing case).
-/
noncomputable def opCrossedGroupMorCatIsoSemidirectOp (ψ : Gᵐᵒᵖ →* MulAut A) :
    StrictFunctorIso
      (DoubleMorObj (OpCrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoOpindexingEquiv G A).symm ψ)))
      (SingleObj (A ⋊[ψ] Gᵐᵒᵖ))ᵒᵖ := by
  let toSem : ∀ {X Y : SingleObj (A ⋊[ψ] Gᵐᵒᵖ)}, (X ⟶ Y) → A ⋊[ψ] Gᵐᵒᵖ := fun x ↦ x
  let morSem : (A ⋊[ψ] Gᵐᵒᵖ) →
      (SingleObj.star (A ⋊[ψ] Gᵐᵒᵖ) ⟶ SingleObj.star (A ⋊[ψ] Gᵐᵒᵖ)) := fun x ↦ x
  let invIso : StrictFunctorIso (SingleObj (A ⋊[ψ] Gᵐᵒᵖ)) (SingleObj (A ⋊[ψ] Gᵐᵒᵖ))ᵒᵖ :=
    { toFunctor :=
        { obj := fun _ ↦ Opposite.op (SingleObj.star (A ⋊[ψ] Gᵐᵒᵖ))
          map := fun x ↦ Quiver.Hom.op (morSem (toSem x)⁻¹)
          map_id := fun _ ↦
            congrArg (fun z ↦ Quiver.Hom.op (morSem z)) (inv_one : (1 : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ = 1)
          map_comp := fun x y ↦
            congrArg (fun z ↦ Quiver.Hom.op (morSem z)) (mul_inv_rev (toSem y) (toSem x)) }
      invFunctor :=
        { obj := fun _ ↦ SingleObj.star (A ⋊[ψ] Gᵐᵒᵖ)
          map := fun x ↦ morSem (toSem x.unop)⁻¹
          map_id := fun _ ↦ congrArg morSem (inv_one : (1 : A ⋊[ψ] Gᵐᵒᵖ)⁻¹ = 1)
          map_comp := fun x y ↦
            congrArg morSem (mul_inv_rev (toSem x.unop) (toSem y.unop)) }
      left_inv := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ x ↦ by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          eqToHom_refl, Category.id_comp, Category.comp_id]
        exact inv_inv (toSem x))
      right_inv := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ x ↦ by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg (fun z ↦ Quiver.Hom.op (morSem z)) (inv_inv (toSem x.unop))) }
  let e := opCrossedGroupMorCatIsoSemidirect ψ
  exact
    { toFunctor := e.toFunctor ⋙ invIso.toFunctor
      invFunctor := invIso.invFunctor ⋙ e.invFunctor
      left_inv := by
        rw [Functor.assoc, ← Functor.assoc invIso.toFunctor, invIso.left_inv, Functor.id_comp,
          e.left_inv]
      right_inv := by
        rw [Functor.assoc, ← Functor.assoc e.invFunctor, e.right_inv, Functor.id_comp,
          invIso.right_inv] }

end OpindexingGroupCrossedProduct

section DualNotCrossedProduct

/-- `FreeDouble` ($Q_{(B^*, B)}$) is not strictly isomorphic to `OpCrossedProduct V B e Ψ` for any
decorated bicategory `(V, B)` and `π₂`-opindexing `Ψ`. -/
theorem isEmpty_strictDoubleIso_opCrossedProduct
    {V : Type u₁} [Category.{v₁} V]
    {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    {e : V ≃ B} {Ψ : PiTwoOpindexing V B e} :
    IsEmpty (StrictDoubleIso FreeDouble (OpCrossedProduct V B e Ψ)) :=
  not_strictDoubleIso_of_forall_canonicalDecomp
    OpCrossedProduct.hasCanonicalDecomp_of_not_isGlobular

end DualNotCrossedProduct

end Papers.arxiv_2310_18673
