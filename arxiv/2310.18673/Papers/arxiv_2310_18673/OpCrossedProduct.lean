/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.OpCrossedDouble

/-!
# Horizontal 2-Category Isomorphism and Dual Theorem 1.1 for $B \rtimes_\Psi B^*$

Constructs the strict 2-category isomorphism `HorBicat (OpCrossedProduct V B e Ψ) ≅ B`, proves
that `OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$) is a globularly generated internalization
of `(V, B)` along `e` of vertical length `1`, and combines both the `π₂`-indexing (`CrossedProduct`)
and `π₂`-opindexing (`OpCrossedProduct`) constructions into the unified summary theorem
`piTwo_internalization_summary` (Section 4 of Orendain–Maldonado-Herrera, `arXiv:2310.18673`,
note at lines 2813–2814).

## Main declarations

- `OpCrossedProduct.globularToTwoCell`, `OpCrossedProduct.ofGlobular2Cell_globularToTwoCell`,
  `OpCrossedProduct.globularToTwoCell_ofGlobular2Cell`:
  correspondence between globular squares in $B \rtimes_\Psi B^*$ and 2-cells in `B`.
- `OpCrossedProduct.toHor`, `OpCrossedProduct.ofHor`, `OpCrossedProduct.toHor_comp_ofHor`,
  `OpCrossedProduct.ofHor_comp_toHor`, `OpCrossedProduct.isInternalization`:
  horizontal strict 2-category isomorphism and internalization proof.
- `OpCrossedProduct.hasCanonicalDecomp_of_not_isGlobular`,
  `OpCrossedProduct.isGlobularlyGenerated`, `OpCrossedProduct.verticalLength_eq_one`:
  canonical decomposition of non-globular squares, globular generation, and
  `verticalLength (OpCrossedProduct V B e Ψ) = 1`.
- `piTwo_internalization_summary`: unified Theorem 1.1 for `π₂`-indexings and `π₂`-opindexings.

## Source correspondence

Formalizes Section 4 (`\label{sec:internalizationsendindex}`, dual
`π₂`-opindexing note at lines 2813–2814) of `arXiv:2310.18673`
(`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u₁ u₂

namespace OpCrossedProduct

section TheoremMain

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Ψ : PiTwoOpindexing V B e}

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

/-- Extract the underlying 2-cell in `B` from a globular horizontal square in
`OpCrossedProduct V B e Ψ`. -/
noncomputable def globularToTwoCell {a b : OpCrossedProduct V B e Ψ}
    {M M' : e a.as ⟶ e b.as} (α : GlobularHorSq (D := OpCrossedProduct V B e Ψ) M M') :
    M ⟶ M' := by
  classical
  have hex : ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e b.as, M'⟩,
      (oneCellToOpCrossed e Ψ).map φ = α.val :=
    oneCellToOpCrossed_exists_of_leftFrame e α.val rfl (by
      rw [α.hL]
      change eqToHom (e.symm_apply_apply a.as) ≫ 𝟙 a.as ≫
        eqToHom (e.symm_apply_apply a.as).symm = eqToHom rfl
      simp)
  exact eqToHom (by
    have h := Classical.choose hex
    have hs := h.hsrc; have ht := h.htgt
    have : (⟨e a.as, e b.as, M⟩ : OneCell B).src = (⟨e a.as, e b.as, M'⟩ : OneCell B).src := hs
    rfl) ≫ (Classical.choose hex).hom

/-- Round-trip from `globularToTwoCell` back to `ofGlobular2Cell`. -/
lemma ofGlobular2Cell_globularToTwoCell {a b : OpCrossedProduct V B e Ψ}
    {M M' : e a.as ⟶ e b.as} (α : GlobularHorSq (D := OpCrossedProduct V B e Ψ) M M') :
    ofGlobular2Cell (globularToTwoCell α) = α := by
  classical
  have hex : ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e b.as, M'⟩,
      (oneCellToOpCrossed e Ψ).map φ = α.val :=
    oneCellToOpCrossed_exists_of_leftFrame e α.val rfl (by
      rw [α.hL]
      change eqToHom (e.symm_apply_apply a.as) ≫ 𝟙 a.as ≫
        eqToHom (e.symm_apply_apply a.as).symm = eqToHom rfl
      simp)
  apply SqCell.ext
  rw [ofGlobular2Cell_val]
  dsimp only [globularToTwoCell]
  have htwo : TwoCellHom.ofHom (eqToHom rfl ≫ (Classical.choose hex).hom) =
      Classical.choose hex := by ext; simp
  rw [htwo, Classical.choose_spec hex]

/-- Round-trip from `ofGlobular2Cell` back to `globularToTwoCell`. -/
lemma globularToTwoCell_ofGlobular2Cell {a b : OpCrossedProduct V B e Ψ}
    {M M' : e a.as ⟶ e b.as} (η : M ⟶ M') :
    globularToTwoCell (ofGlobular2Cell (e := e) (Ψ := Ψ) η) = η := by
  classical
  have hex : ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e b.as, M'⟩,
      (oneCellToOpCrossed e Ψ).map φ = (ofGlobular2Cell (e := e) (Ψ := Ψ) η).val :=
    ⟨TwoCellHom.ofHom η, (ofGlobular2Cell_val η).symm⟩
  have hch : Classical.choose hex = TwoCellHom.ofHom η :=
    (oneCellToOpCrossed e Ψ).map_injective
      ((Classical.choose_spec hex).trans (ofGlobular2Cell_val η))
  dsimp only [globularToTwoCell]
  rw [hch]; simp

private lemma val_heq_of_sq_heq {a b a' b' : OpCrossedProduct V B e Ψ}
    {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α : Sq M₁ u₁ v₁ M₁'} {β : Sq M₂ u₂ v₂ M₂'} (h : HEq α β) :
    HEq α.val β.val := by
  subst hM hu hv hM'; cases h; rfl

private lemma ofGlobular2Cell_vComp {a b : OpCrossedProduct V B e Ψ}
    {f g h : e a.as ⟶ e b.as} (η : f ⟶ g) (θ : g ⟶ h) :
    vCompGlobular (D := OpCrossedProduct V B e Ψ)
        (ofGlobular2Cell (e := e) (Ψ := Ψ) η) (ofGlobular2Cell (e := e) (Ψ := Ψ) θ) =
      ofGlobular2Cell (e := e) (Ψ := Ψ) (η ≫ θ) := by
  apply SqCell.ext
  have hv : (vCompGlobular (D := OpCrossedProduct V B e Ψ)
        (ofGlobular2Cell (e := e) (Ψ := Ψ) η)
        (ofGlobular2Cell (e := e) (Ψ := Ψ) θ)).val =
      (ofGlobular2Cell (e := e) (Ψ := Ψ) η).val ≫
        (ofGlobular2Cell (e := e) (Ψ := Ψ) θ).val :=
    (eq_of_heq (val_heq_of_sq_heq rfl (Category.id_comp _).symm
      (Category.id_comp _).symm rfl (vCompGlobular_heq _ _))).trans (vCompCell_val _ _)
  rw [hv, ofGlobular2Cell_val, ofGlobular2Cell_val, ofGlobular2Cell_val,
    ← Functor.map_comp, TwoCellHom.ofHom_comp]

/-- Canonical isomorphism `HorBicat (OpCrossedProduct V B e Ψ) ⟶ B`. -/
@[expose]
noncomputable def toHor : StrictPseudofunctor (HorBicat (OpCrossedProduct V B e Ψ)) B :=
  StrictPseudofunctor.mk''
    { obj := fun a ↦ e a.as.as
      map := fun M ↦ HorBicat.toPro M
      map₂ := fun α ↦ globularToTwoCell (HorBicat.toSq α)
      map₂_id := fun {a b} M ↦ by
        let M₀ : e a.as.as ⟶ e b.as.as := HorBicat.toPro M
        have h : HorBicat.toSq (𝟙 M) = ofGlobular2Cell (𝟙 M₀) := by
          apply SqCell.ext
          change (vIdCell M₀).val = (ofGlobular2Cell (𝟙 M₀)).val
          rw [vIdCell_val, ofGlobular2Cell_val, TwoCellHom.ofHom_id,
            CategoryTheory.Functor.map_id]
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
              (HorBicat.toSq α).val ≫ (HorBicat.toSq β).val := by
            have he := eq_of_heq (val_heq_of_sq_heq rfl (Category.id_comp _).symm
              (Category.id_comp _).symm rfl hv)
            exact he.trans (vCompCell_val _ _)
          rw [hv', ← h1, ← h2, ofGlobular2Cell_val, ofGlobular2Cell_val, ofGlobular2Cell_val,
            ← Functor.map_comp, TwoCellHom.ofHom_comp]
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
          change (hCompCell (vIdCell M₀) (HorBicat.toSq η)).val = (ofGlobular2Cell (M₀ ◁ η₀)).val
          have hM : (oneCellToOpCrossed e Ψ).map (𝟙 _) = (vIdCell M₀).val :=
            (CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) _).trans (vIdCell_val _).symm
          have hη : (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom η₀) =
              (HorBicat.toSq η).val :=
            (ofGlobular2Cell_val η₀).symm.trans (congrArg SqCell.val h1)
          rw [hCompCell_val_of_oneCell (vIdCell M₀) (HorBicat.toSq η)
            (𝟙 _) (TwoCellHom.ofHom η₀) hM hη, ofGlobular2Cell_val]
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
          change (hCompCell (HorBicat.toSq η) (vIdCell N₀)).val = (ofGlobular2Cell (η₀ ▷ N₀)).val
          have hN : (oneCellToOpCrossed e Ψ).map (𝟙 _) = (vIdCell N₀).val :=
            (CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) _).trans (vIdCell_val _).symm
          have hη : (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom η₀) =
              (HorBicat.toSq η).val :=
            (ofGlobular2Cell_val η₀).symm.trans (congrArg SqCell.val h1)
          rw [hCompCell_val_of_oneCell (HorBicat.toSq η) (vIdCell N₀)
            (TwoCellHom.ofHom η₀) (𝟙 _) hη hN, ofGlobular2Cell_val]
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

/-- Action of `toHor` on objects. -/
@[simp]
lemma toHor_obj (a : HorBicat (OpCrossedProduct V B e Ψ)) :
    (toHor (e := e) (Ψ := Ψ)).obj a = e a.as.as := rfl

/-- Action of `toHor` on 1-cells. -/
@[simp]
lemma toHor_map {a b : HorBicat (OpCrossedProduct V B e Ψ)} (M : a ⟶ b) :
    (toHor (e := e) (Ψ := Ψ)).map M = HorBicat.toPro M := rfl

/-- Action of `toHor` on 2-cells. -/
@[simp]
lemma toHor_map₂ {a b : HorBicat (OpCrossedProduct V B e Ψ)} {M M' : a ⟶ b} (α : M ⟶ M') :
    (toHor (e := e) (Ψ := Ψ)).map₂ α = globularToTwoCell (HorBicat.toSq α) := rfl

private lemma toSq_eqToHom_conj {x y : HorBicat (OpCrossedProduct V B e Ψ)}
    {M₁ M₂ M₃ M₄ : x ⟶ y} (p : M₁ = M₂) (q : M₃ = M₄) (θ : M₂ ⟶ M₃) :
    HEq (HorBicat.toSq (eqToHom p ≫ θ ≫ eqToHom q)) (HorBicat.toSq θ) := by
  subst p q; simp

private lemma ofGlobular2Cell_eqToHom_conj {a b : OpCrossedProduct V B e Ψ}
    {M₁ M₂ M₃ M₄ : e a.as ⟶ e b.as} (p : M₁ = M₂) (q : M₃ = M₄) (θ : M₂ ⟶ M₃) :
    HEq (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := a) (b := b) (eqToHom p ≫ θ ≫ eqToHom q))
      (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := a) (b := b) θ) := by
  subst p q; simp

/-- Canonical inverse isomorphism `B ⟶ HorBicat (OpCrossedProduct V B e Ψ)`. -/
@[expose]
noncomputable def ofHor : StrictPseudofunctor B (HorBicat (OpCrossedProduct V B e Ψ)) :=
  StrictPseudofunctor.mk''
    { obj := fun b ↦ HorBicat.mk (OpCrossedProduct.mk (e.symm b))
      map := fun {a b} f ↦ HorBicat.ofPro (D := OpCrossedProduct V B e Ψ)
        (a := mk (e.symm a)) (b := mk (e.symm b)) (CrossedProduct.transport1 (e := e) f)
      map₂ := fun {a b f g} η ↦
        (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm b))
          (CrossedProduct.transport2 (e := e) η) :
          GlobularHorSq (D := OpCrossedProduct V B e Ψ)
            (a := mk (e.symm a)) (b := mk (e.symm b))
            (CrossedProduct.transport1 (e := e) f) (CrossedProduct.transport1 (e := e) g))
      map₂_id := fun {a b} f ↦ by
        apply SqCell.ext
        rw [ofGlobular2Cell_val]
        change (oneCellToOpCrossed e Ψ).map
            (TwoCellHom.ofHom (CrossedProduct.transport2 (e := e) (𝟙 f))) =
          (vIdCell (CrossedProduct.transport1 (e := e) f)).val
        rw [vIdCell_val, CrossedProduct.transport2_id, TwoCellHom.ofHom_id,
          CategoryTheory.Functor.map_id]
      map₂_comp := fun {a b f g h} η θ ↦ by
        symm
        let α : HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (CrossedProduct.transport1 (e := e) f) ⟶
            HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (CrossedProduct.transport1 (e := e) g) :=
          ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm b))
            (CrossedProduct.transport2 (e := e) η)
        let β : HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (CrossedProduct.transport1 (e := e) g) ⟶
            HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) (a := mk (e.symm a))
            (b := mk (e.symm b)) (CrossedProduct.transport1 (e := e) h) :=
          ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm b))
            (CrossedProduct.transport2 (e := e) θ)
        have hc := HorBicat.toSq_comp α β
        change HorBicat.toSq (α ≫ β) = _
        rw [hc]
        exact (ofGlobular2Cell_vComp (CrossedProduct.transport2 (e := e) η)
          (CrossedProduct.transport2 (e := e) θ)).trans
          (congrArg (ofGlobular2Cell (e := e) (Ψ := Ψ)
            (a := mk (e.symm a)) (b := mk (e.symm b)))
            (CrossedProduct.transport2_comp (e := e) η θ).symm)
      map_id := fun a ↦
        congrArg (HorBicat.ofPro (D := OpCrossedProduct V B e Ψ)
          (a := mk (e.symm a)) (b := mk (e.symm a))) (CrossedProduct.transport1_id (e := e) a)
      map_comp := fun {a b c} f g ↦
        congrArg (HorBicat.ofPro (D := OpCrossedProduct V B e Ψ)
          (a := mk (e.symm a)) (b := mk (e.symm c)))
          (CrossedProduct.transport1_comp (e := e) f g)
      map₂_whisker_left := fun {a b c} f {g g'} η ↦ by
        symm
        let mkH : ∀ {x y : B}, (e (e.symm x) ⟶ e (e.symm y)) →
            (HorBicat.mk (OpCrossedProduct.mk (e.symm x) : OpCrossedProduct V B e Ψ) ⟶
              HorBicat.mk (OpCrossedProduct.mk (e.symm y))) :=
          fun m ↦ HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) m
        let f' := mkH (CrossedProduct.transport1 (e := e) f)
        let η' : mkH (CrossedProduct.transport1 (e := e) g) ⟶
            mkH (CrossedProduct.transport1 (e := e) g') :=
          ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm b)) (b := mk (e.symm c))
            (CrossedProduct.transport2 (e := e) η)
        have hp : mkH (CrossedProduct.transport1 (e := e) (f ≫ g)) =
            f' ≫ mkH (CrossedProduct.transport1 (e := e) g) :=
          congrArg mkH (CrossedProduct.transport1_comp (e := e) f g)
        have hq : f' ≫ mkH (CrossedProduct.transport1 (e := e) g') =
            mkH (CrossedProduct.transport1 (e := e) (f ≫ g')) :=
          (congrArg mkH (CrossedProduct.transport1_comp (e := e) f g')).symm
        change HorBicat.toSq (eqToHom hp ≫ (f' ◁ η') ≫ eqToHom hq) =
          ofGlobular2Cell (CrossedProduct.transport2 (e := e) (f ◁ η))
        have h1 : HEq (HorBicat.toSq (eqToHom hp ≫ (f' ◁ η') ≫ eqToHom hq))
            (HorBicat.toSq (f' ◁ η')) := toSq_eqToHom_conj hp hq (f' ◁ η')
        have h2 : HorBicat.toSq (f' ◁ η') =
            ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (CrossedProduct.transport1 (e := e) f ◁ CrossedProduct.transport2 (e := e) η) := by
          rw [HorBicat.toSq_whiskerLeft]
          apply SqCell.ext
          change (hCompCell (vIdCell (CrossedProduct.transport1 (e := e) f))
              (HorBicat.toSq η')).val =
            (ofGlobular2Cell (e := e) (Ψ := Ψ)
              (CrossedProduct.transport1 (e := e) f ◁ CrossedProduct.transport2 (e := e) η)).val
          have hf' : (oneCellToOpCrossed e Ψ).map (𝟙 _) =
              (vIdCell (CrossedProduct.transport1 (e := e) f)).val :=
            (CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) _).trans
              (vIdCell_val _).symm
          have hη' : (oneCellToOpCrossed e Ψ).map
              (TwoCellHom.ofHom (CrossedProduct.transport2 (e := e) η)) =
              (HorBicat.toSq η').val :=
            (ofGlobular2Cell_val _).symm
          rw [hCompCell_val_of_oneCell (vIdCell (CrossedProduct.transport1 (e := e) f))
            (HorBicat.toSq η') (𝟙 _) (TwoCellHom.ofHom (CrossedProduct.transport2 (e := e) η))
            hf' hη', ofGlobular2Cell_val]
          congr 1; apply TwoCellHom.ext_mk
          change (𝟙 (CrossedProduct.transport1 (e := e) f) ▷
              CrossedProduct.transport1 (e := e) g) ≫
            CrossedProduct.transport1 (e := e) f ◁ CrossedProduct.transport2 (e := e) η = _; simp
        have h3 : HEq (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm c))
            (CrossedProduct.transport2 (e := e) (f ◁ η)))
            (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (CrossedProduct.transport1 (e := e) f ◁ CrossedProduct.transport2 (e := e) η)) := by
          rw [CrossedProduct.transport2_whiskerLeft]
          exact ofGlobular2Cell_eqToHom_conj _ _ _
        exact eq_of_heq (h1.trans ((heq_of_eq h2).trans h3.symm))
      map₂_whisker_right := fun {a b c} {f f'} η g ↦ by
        symm
        let mkH : ∀ {x y : B}, (e (e.symm x) ⟶ e (e.symm y)) →
            (HorBicat.mk (OpCrossedProduct.mk (e.symm x) : OpCrossedProduct V B e Ψ) ⟶
              HorBicat.mk (OpCrossedProduct.mk (e.symm y))) :=
          fun m ↦ HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) m
        let g' := mkH (CrossedProduct.transport1 (e := e) g)
        let η' : mkH (CrossedProduct.transport1 (e := e) f) ⟶
            mkH (CrossedProduct.transport1 (e := e) f') :=
          ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm b))
            (CrossedProduct.transport2 (e := e) η)
        have hp : mkH (CrossedProduct.transport1 (e := e) (f ≫ g)) =
            mkH (CrossedProduct.transport1 (e := e) f) ≫ g' :=
          congrArg mkH (CrossedProduct.transport1_comp (e := e) f g)
        have hq : mkH (CrossedProduct.transport1 (e := e) f') ≫ g' =
            mkH (CrossedProduct.transport1 (e := e) (f' ≫ g)) :=
          (congrArg mkH (CrossedProduct.transport1_comp (e := e) f' g)).symm
        change HorBicat.toSq (eqToHom hp ≫ (η' ▷ g') ≫ eqToHom hq) =
          ofGlobular2Cell (CrossedProduct.transport2 (e := e) (η ▷ g))
        have h1 : HEq (HorBicat.toSq (eqToHom hp ≫ (η' ▷ g') ≫ eqToHom hq))
            (HorBicat.toSq (η' ▷ g')) := toSq_eqToHom_conj hp hq (η' ▷ g')
        have h2 : HorBicat.toSq (η' ▷ g') =
            ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (CrossedProduct.transport2 (e := e) η ▷ CrossedProduct.transport1 (e := e) g) := by
          rw [HorBicat.toSq_whiskerRight]
          apply SqCell.ext
          change (hCompCell (HorBicat.toSq η')
              (vIdCell (CrossedProduct.transport1 (e := e) g))).val =
            (ofGlobular2Cell (e := e) (Ψ := Ψ)
              (CrossedProduct.transport2 (e := e) η ▷ CrossedProduct.transport1 (e := e) g)).val
          have hg' : (oneCellToOpCrossed e Ψ).map (𝟙 _) =
              (vIdCell (CrossedProduct.transport1 (e := e) g)).val :=
            (CategoryTheory.Functor.map_id (oneCellToOpCrossed e Ψ) _).trans
              (vIdCell_val _).symm
          have hη' : (oneCellToOpCrossed e Ψ).map
              (TwoCellHom.ofHom (CrossedProduct.transport2 (e := e) η)) =
              (HorBicat.toSq η').val :=
            (ofGlobular2Cell_val _).symm
          rw [hCompCell_val_of_oneCell (HorBicat.toSq η')
            (vIdCell (CrossedProduct.transport1 (e := e) g))
            (TwoCellHom.ofHom (CrossedProduct.transport2 (e := e) η)) (𝟙 _) hη' hg',
            ofGlobular2Cell_val]
          congr 1; apply TwoCellHom.ext_mk
          change (CrossedProduct.transport2 (e := e) η ▷
              CrossedProduct.transport1 (e := e) g) ≫
            CrossedProduct.transport1 (e := e) f' ◁ 𝟙 (CrossedProduct.transport1 (e := e) g) = _
          simp
        have h3 : HEq (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm c))
            (CrossedProduct.transport2 (e := e) (η ▷ g)))
            (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm c))
              (CrossedProduct.transport2 (e := e) η ▷ CrossedProduct.transport1 (e := e) g)) := by
          rw [CrossedProduct.transport2_whiskerRight]
          exact ofGlobular2Cell_eqToHom_conj _ _ _
        exact eq_of_heq (h1.trans ((heq_of_eq h2).trans h3.symm)) }

/-- Action of `ofHor` on objects. -/
@[simp]
lemma ofHor_obj (b : B) :
    (ofHor (e := e) (Ψ := Ψ)).obj b =
      HorBicat.mk (OpCrossedProduct.mk (e.symm b)) := rfl

/-- Action of `ofHor` on 1-cells. -/
@[simp]
lemma ofHor_map {a b : B} (f : a ⟶ b) :
    (ofHor (e := e) (Ψ := Ψ)).map f =
      HorBicat.ofPro (D := OpCrossedProduct V B e Ψ)
        (a := mk (e.symm a)) (b := mk (e.symm b))
        (CrossedProduct.transport1 (e := e) f) := rfl

/-- Action of `ofHor` on 2-cells. -/
@[simp]
lemma ofHor_map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (ofHor (e := e) (Ψ := Ψ)).map₂ η =
      (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk (e.symm a)) (b := mk (e.symm b))
        (CrossedProduct.transport2 (e := e) η) :
        GlobularHorSq (D := OpCrossedProduct V B e Ψ)
          (a := mk (e.symm a)) (b := mk (e.symm b))
          (CrossedProduct.transport1 (e := e) f)
          (CrossedProduct.transport1 (e := e) g)) := rfl

/-- Left inverse identity `toHor.comp ofHor = StrictPseudofunctor.id _`. -/
theorem toHor_comp_ofHor :
    (toHor (e := e) (Ψ := Ψ)).comp ofHor =
      StrictPseudofunctor.id (HorBicat (OpCrossedProduct V B e Ψ)) := by
  refine strictPseudofunctor_ext
    (funext fun a ↦ HorBicat.ext (OpCrossedProduct.ext (by simp)))
    (fun {a b} M ↦ ?_) (fun {a b} {M M'} α ↦ ?_)
  · rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
    simp only [StrictPseudofunctor.comp_map, StrictPseudofunctor.id_map, toHor_map]
    have ht := CrossedProduct.transport1_heq (e := e) (HorBicat.toPro M)
    have h1 : e.symm (e a) = a := e.symm_apply_apply a
    have h2 : e.symm (e b) = b := e.symm_apply_apply b
    have hof : ∀ {x y : OpCrossedProduct V B e Ψ} (hx : x = mk a) (hy : y = mk b)
        (P : Pro x y) (Q : Pro (mk a) (mk b)), HEq P Q →
        HEq (HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) P)
          (HorBicat.ofPro (D := OpCrossedProduct V B e Ψ) Q) := by
      intro _ _ hx hy P Q hPQ; subst hx hy; cases hPQ; rfl
    exact hof (OpCrossedProduct.ext h1) (OpCrossedProduct.ext h2) _ _ ht
  · rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
    simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂, toHor_map₂]
    have h1 : e.symm (e a) = a := e.symm_apply_apply a
    have h2 : e.symm (e b) = b := e.symm_apply_apply b
    have haux : ∀ (a' b' : V) (ha : a' = a) (hb : b' = b)
        (M₁ M₁' : e a' ⟶ e b') (hM : HEq M₁ (HorBicat.toPro M))
        (hM' : HEq M₁' (HorBicat.toPro M'))
        (η : M₁ ⟶ M₁') (hη : HEq η (globularToTwoCell (HorBicat.toSq α))),
        HEq (ofGlobular2Cell (e := e) (Ψ := Ψ) (a := mk a') (b := mk b') η) α := by
      intro a' b' ha hb M₁ M₁' hM hM' η hη
      subst ha hb; cases hM; cases hM'; cases hη
      exact heq_of_eq (ofGlobular2Cell_globularToTwoCell (HorBicat.toSq α))
    exact haux (e.symm (e a)) (e.symm (e b)) h1 h2 _ _
      (CrossedProduct.transport1_heq (e := e) (HorBicat.toPro M))
      (CrossedProduct.transport1_heq (e := e) (HorBicat.toPro M'))
      (CrossedProduct.transport2 (e := e) (globularToTwoCell (HorBicat.toSq α)))
      (CrossedProduct.transport2_heq (e := e) (globularToTwoCell (HorBicat.toSq α)))

/-- Right inverse identity `ofHor.comp toHor = StrictPseudofunctor.id _`. -/
theorem ofHor_comp_toHor :
    (ofHor (e := e) (Ψ := Ψ)).comp toHor = StrictPseudofunctor.id B := by
  refine strictPseudofunctor_ext (funext fun b ↦ by simp)
    (fun {a b} f ↦ ?_) (fun {a b} {f g} η ↦ ?_)
  · simp only [StrictPseudofunctor.comp_map, StrictPseudofunctor.id_map, ofHor_map]
    exact CrossedProduct.transport1_heq (e := e) f
  · simp only [StrictPseudofunctor.comp_map₂, StrictPseudofunctor.id_map₂, ofHor_map₂]
    change HEq (globularToTwoCell (ofGlobular2Cell (e := e) (Ψ := Ψ)
      (a := mk (e.symm a)) (b := mk (e.symm b)) (CrossedProduct.transport2 (e := e) η))) η
    rw [globularToTwoCell_ofGlobular2Cell]
    exact CrossedProduct.transport2_heq (e := e) η

/-- `OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$) is an internalization of `(V, B)`
along `e`. -/
theorem isInternalization :
    IsInternalization (OpCrossedProduct V B e Ψ) V B e := by
  let F₀ : OpCrossedProduct V B e Ψ ⥤ V := { obj := fun a ↦ a.as, map := fun u ↦ u }
  let G₀ : V ⥤ OpCrossedProduct V B e Ψ := { obj := fun a ↦ mk a, map := fun u ↦ u }
  refine ⟨F₀, G₀, toHor, ofHor, rfl, rfl, toHor_comp_ofHor, ofHor_comp_toHor, ?_⟩
  intro a
  simp [F₀]

/-- Every non-globular square in `OpCrossedProduct V B e Ψ` admits a canonical decomposition
`φ₁ ⋆_v U_f ⋆_v φ₂`. -/
theorem hasCanonicalDecomp_of_not_isGlobular
    (s : TotalSq (OpCrossedProduct V B e Ψ)) (hng : ¬ IsGlobular s) :
    HasCanonicalDecomp s := by
  rcases s with ⟨M, u, v, M', α⟩
  rename_i a b a' b'
  let M₀ : e a.as ⟶ e b.as := M
  let M₀' : e a'.as ⟶ e b'.as := M'
  let u₀ : a.as ⟶ a'.as := u
  let v₀ : b.as ⟶ b'.as := v
  let α₀ : SqCell (e := e) (Ψ := Ψ) M₀ u₀ v₀ M₀' := α
  have hnot : ¬ ∃ φ : (⟨e a.as, e b.as, M₀⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M₀'⟩,
      (oneCellToOpCrossed e Ψ).map φ = α₀.val := by
    rintro ⟨φ, hφ⟩
    have ha : a = a' := OpCrossedProduct.ext (e.injective φ.hsrc)
    have hb : b = b' := OpCrossedProduct.ext (e.injective φ.htgt)
    subst ha hb
    have hu : u₀ = 𝟙 a.as := by
      have hL := α₀.hL; rw [← hφ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
      simp only [eqToHom_refl] at hL
      change 𝟙 (e.symm (e a.as)) = eqToHom (e.symm_apply_apply a.as) ≫ u₀ ≫
        eqToHom (e.symm_apply_apply a.as).symm at hL
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
    have hv : v₀ = 𝟙 b.as := by
      have hR := α₀.hR; rw [← hφ, opCrossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
      simp only [eqToHom_refl] at hR
      change 𝟙 (e.symm (e b.as)) = eqToHom (e.symm_apply_apply b.as) ≫ v₀ ≫
        eqToHom (e.symm_apply_apply b.as).symm at hR
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    have hu' : u = 𝟙 a := hu
    have hv' : v = 𝟙 b := hv
    subst hu' hv'
    exact hng ⟨a, b, M, M', α, rfl⟩
  obtain ⟨hab, ha'b', huv, φUp, φDown, hαcanon⟩ := exists_canon_of_not_oneCell α₀ hnot
  subst hab ha'b'
  have huv' : u₀ = v₀ := eq_of_heq huv
  have huv_cat : u = v := huv'
  subst huv_cat
  have hid_eq : ∀ x : OpCrossedProduct V B e Ψ,
      eqToHom (e.symm_apply_apply x.as) ≫ 𝟙 x.as ≫
        eqToHom (e.symm_apply_apply x.as).symm = eqToHom rfl := fun x ↦ by simp
  let φ₁ : GlobularHorSq (D := OpCrossedProduct V B e Ψ) M (hId a) :=
    SqCell.mk ((oneCellToOpCrossed e Ψ).map φUp)
      ((congrArg Prod.fst (opCrossedSquareCatFrameHom_oneCell e φUp)).trans (hid_eq a).symm)
      ((congrArg Prod.snd (opCrossedSquareCatFrameHom_oneCell e φUp)).trans (hid_eq a).symm)
  let φ₂ : GlobularHorSq (D := OpCrossedProduct V B e Ψ) (hId a') M' :=
    SqCell.mk ((oneCellToOpCrossed e Ψ).map φDown)
      ((congrArg Prod.fst (opCrossedSquareCatFrameHom_oneCell e φDown)).trans (hid_eq a').symm)
      ((congrArg Prod.snd (opCrossedSquareCatFrameHom_oneCell e φDown)).trans (hid_eq a').symm)
  refine ⟨a, a', u, M, M', φ₁, φ₂, ?_⟩
  change TotalSq.mk M u u M' α =
    TotalSq.mk M ((𝟙 a ≫ u) ≫ 𝟙 a') ((𝟙 a ≫ u) ≫ 𝟙 a') M'
      (vCompSq (vCompSq φ₁ (hIdSq u)) φ₂)
  refine TotalSq.ext rfl rfl (by simp) (by simp) HEq.rfl
    (heq_of_eq (by simp)) (heq_of_eq (by simp)) HEq.rfl ?_
  have hu_comp : u₀ = (𝟙 a.as ≫ u₀) ≫ 𝟙 a'.as := by simp
  refine sqCell_heq rfl hu_comp hu_comp rfl ?_
  let φ₁₀ : SqCell (e := e) (Ψ := Ψ) M₀ (𝟙 a.as) (𝟙 a.as) (𝟙 (e a.as)) := φ₁
  let φ₂₀ : SqCell (e := e) (Ψ := Ψ) (𝟙 (e a'.as)) (𝟙 a'.as) (𝟙 a'.as) M₀' := φ₂
  have hcanon_val : (vCompSq (vCompSq φ₁ (hIdSq u)) φ₂).val =
      ((oneCellToOpCrossed e Ψ).map φUp ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u₀ 1)) ≫
      (oneCellToOpCrossed e Ψ).map φDown := by
    change (vCompCell (vCompCell φ₁₀ (ofHId u₀)) φ₂₀).val = _
    rw [vCompCell_val, vCompCell_val, ofHId_val]
    rfl
  exact hαcanon.trans (heq_of_eq (by dsimp only; rw [hcanon_val, Category.assoc]))

/-- `OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$) is globularly generated
(Theorem `\label{thm:main}`, dual `π₂`-opindexing case). -/
theorem isGlobularlyGenerated :
    IsGlobularlyGenerated (OpCrossedProduct V B e Ψ) := by
  intro s
  by_cases hg : IsGlobular s
  · exact InGlobGen.of_zeroMarked (Or.inl hg)
  · exact (inGlobGen_iff_exists_inV.mpr ⟨0,
      hasCanonicalDecomp_inV_one (hasCanonicalDecomp_of_not_isGlobular s hg)⟩)

/-- `OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$) has vertical length `1`
(Theorem `\label{thm:main}`, dual `π₂`-opindexing case). -/
theorem verticalLength_eq_one :
    verticalLength (OpCrossedProduct V B e Ψ) = 1 :=
  verticalLength_eq_one_of_forall_canonicalDecomp fun s _ hng ↦
    hasCanonicalDecomp_of_not_isGlobular s hng

end TheoremMain

end OpCrossedProduct

/-- Summary of Theorem `\label{thm:main}` (Section 4 of `arXiv:2310.18673`, including the dual
`π₂`-opindexing note at lines 2813–2814): every decorated strict 2-category `(V, B)` along
`e : V ≃ B` and every `π₂`-indexing `Φ` or `π₂`-opindexing `Ψ` admits a globularly generated
internalization of vertical length `1`, realized by `CrossedProduct V B e Φ` ($B \rtimes_\Phi B^*$)
and `OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$), respectively. -/
theorem piTwo_internalization_summary
    {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    (e : V ≃ B) :
    (∀ Φ : PiTwoIndexing V B e,
      IsInternalization (CrossedProduct V B e Φ) V B e ∧
        IsGlobularlyGenerated (CrossedProduct V B e Φ) ∧
        verticalLength (CrossedProduct V B e Φ) = 1) ∧
    (∀ Ψ : PiTwoOpindexing V B e,
      IsInternalization (OpCrossedProduct V B e Ψ) V B e ∧
        IsGlobularlyGenerated (OpCrossedProduct V B e Ψ) ∧
        verticalLength (OpCrossedProduct V B e Ψ) = 1) :=
  ⟨fun _ ↦ ⟨CrossedProduct.isInternalization, CrossedProduct.isGlobularlyGenerated,
      CrossedProduct.verticalLength_eq_one⟩,
   fun _ ↦ ⟨OpCrossedProduct.isInternalization, OpCrossedProduct.isGlobularlyGenerated,
      OpCrossedProduct.verticalLength_eq_one⟩⟩

end Papers.arxiv_2310_18673
