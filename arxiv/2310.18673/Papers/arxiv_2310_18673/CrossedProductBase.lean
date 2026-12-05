/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.GlobularFiltration
public import Papers.arxiv_2310_18673.PushoutNormal

/-!
# Carrier and Composition Primitives for the Crossed-Product Double Category

Defines the object wrapper `CrossedProduct V B e Φ`, its vertical category structure, the square
type `CrossedProduct.SqCell` as the frame-compatible fiber of `CrossedSquareCat e Φ`, canonical
normal-form horizontal composition `hCompCanon`, and horizontal square composition `hCompCell`
(Section 4 of Orendain–Maldonado-Herrera, `arXiv:2310.18673`).

## Main declarations

- `CrossedProduct`, `CrossedProduct.instCategory`, `CrossedProduct.SqCell`:
  carrier types and vertical category structure of $B \rtimes_\Phi B^*$.
- `CrossedProduct.ofGlobular2Cell`, `CrossedProduct.ofHId`, `CrossedProduct.vIdCell`,
  `CrossedProduct.vCompCell`, `CrossedProduct.hCompCell`: square constructors and compositions.
- `CrossedProduct.hCompCell_val_of_oneCell`, `CrossedProduct.hCompCell_val_of_canon`:
  normal-form characterization of horizontal square composition.

## Source correspondence

Formalizes Section 4 (`\label{sec:internalizationsendindex}`, steps 1–4) of
`arXiv:2310.18673` (`main.tex`, lines 2595–2740).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u₁ u₂

/-- Object wrapper for the crossed-product strict double category `CrossedProduct V B e Φ`
($B \rtimes_\Phi B^*$) associated to a decorated strict 2-category `(V, B)` along `e : V ≃ B`
and a `π₂`-indexing `Φ : PiTwoIndexing V B e`. -/
@[ext, nolint unusedArguments]
structure CrossedProduct (V : Type u₁) [Category.{v₁} V]
    (B : Type u₂) [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    (e : V ≃ B) (Φ : PiTwoIndexing V B e) : Type u₁ where
  /-- Wrap an object of `V` as an object of `CrossedProduct V B e Φ`. -/
  mk ::
  /-- Underlying object in `V`. -/
  as : V

namespace CrossedProduct

@[simp]
lemma mk_as {V : Type u₁} [Category.{v₁} V]
    {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    {e : V ≃ B} {Φ : PiTwoIndexing V B e} (a : CrossedProduct V B e Φ) :
    mk a.as = a := rfl

section Helpers

variable {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]

/-- Extract `u = 𝟙 X` from a conjugate equality `eqToHom p ≫ u ≫ eqToHom p.symm = 𝟙 Y`. -/
lemma eq_id_of_conj_eqToHom {C : Type*} [Category* C] {X Y : C}
    (p : Y = X) {u : X ⟶ X} (h : eqToHom p ≫ u ≫ eqToHom p.symm = 𝟙 Y) : u = 𝟙 X := by
  subst p; simpa using h

/-- Extract `u = g` from a conjugate equality
`eqToHom p ≫ g ≫ eqToHom q.symm = eqToHom p ≫ u ≫ eqToHom q.symm`. -/
lemma eq_of_conj_eqToHom {C : Type*} [Category* C] {X Y X' Y' : C}
    (p : Y = X) (q : Y' = X') {g u : X ⟶ X'}
    (h : eqToHom p ≫ g ≫ eqToHom q.symm = eqToHom p ≫ u ≫ eqToHom q.symm) : g = u := by
  subst p q; simpa using h

/-- Horizontal composition of parallel 2-cells in `OneCell B`. -/
def hCompTwoCell {a b c a' b' c' : B}
    {M : a ⟶ b} {N : b ⟶ c} {M' : a' ⟶ b'} {N' : b' ⟶ c'}
    (φ : (⟨a, b, M⟩ : OneCell B) ⟶ ⟨a', b', M'⟩)
    (ψ : (⟨b, c, N⟩ : OneCell B) ⟶ ⟨b', c', N'⟩) :
    (⟨a, c, M ≫ N⟩ : OneCell B) ⟶ ⟨a', c', M' ≫ N'⟩ where
  hsrc := φ.hsrc
  htgt := ψ.htgt
  hom := by
    have ha : a = a' := φ.hsrc
    have hb : b = b' := φ.htgt
    have hc : c = c' := ψ.htgt
    subst ha hb hc
    exact φ.hom ▷ N ≫ M' ◁ ψ.hom

omit [Strict B] in
@[simp]
lemma hCompTwoCell_hom {a b c : B} {M M' : a ⟶ b} {N N' : b ⟶ c}
    (φ : (⟨a, b, M⟩ : OneCell B) ⟶ ⟨a, b, M'⟩)
    (ψ : (⟨b, c, N⟩ : OneCell B) ⟶ ⟨b, c, N'⟩) :
    (hCompTwoCell φ ψ).hom = φ.hom ▷ N ≫ M' ◁ ψ.hom := rfl

omit [Strict B] in
lemma hCompTwoCell_id {a b c : B} (M : a ⟶ b) (N : b ⟶ c) :
    hCompTwoCell (𝟙 (⟨a, b, M⟩ : OneCell B)) (𝟙 (⟨b, c, N⟩ : OneCell B)) =
      𝟙 (⟨a, c, M ≫ N⟩ : OneCell B) := by
  ext; simp

omit [Strict B] in
lemma hCompTwoCell_comp {a b c : B} {M₀ M₁ M₂ : a ⟶ b} {N₀ N₁ N₂ : b ⟶ c}
    (φ₁ : (⟨a, b, M₀⟩ : OneCell B) ⟶ ⟨a, b, M₁⟩)
    (φ₂ : (⟨a, b, M₁⟩ : OneCell B) ⟶ ⟨a, b, M₂⟩)
    (ψ₁ : (⟨b, c, N₀⟩ : OneCell B) ⟶ ⟨b, c, N₁⟩)
    (ψ₂ : (⟨b, c, N₁⟩ : OneCell B) ⟶ ⟨b, c, N₂⟩) :
    hCompTwoCell (φ₁ ≫ φ₂) (ψ₁ ≫ ψ₂) = hCompTwoCell φ₁ ψ₁ ≫ hCompTwoCell φ₂ ψ₂ := by
  ext; simp [comp_whiskerRight, whiskerLeft_comp, whisker_exchange_assoc]

/-- Canonical unit multiplication isomorphism `⟨x, x, 𝟙 x ≫ 𝟙 x⟩ ⟶ ⟨x, x, 𝟙 x⟩` in `OneCell B`. -/
def unitMulHom (x : B) :
    (⟨x, x, 𝟙 x ≫ 𝟙 x⟩ : OneCell B) ⟶ ⟨x, x, 𝟙 x⟩ :=
  TwoCellHom.mk rfl rfl (eqToHom (Strict.comp_id (𝟙 x)))

/-- Inverse of `unitMulHom x` in `OneCell B`. -/
def unitMulInv (x : B) :
    (⟨x, x, 𝟙 x⟩ : OneCell B) ⟶ ⟨x, x, 𝟙 x ≫ 𝟙 x⟩ :=
  TwoCellHom.mk rfl rfl (eqToHom (Strict.comp_id (𝟙 x)).symm)

@[simp]
lemma unitMulHom_hom (x : B) :
    (unitMulHom x).hom = eqToHom (Strict.comp_id (𝟙 x)) := rfl

@[simp]
lemma unitMulInv_hom (x : B) :
    (unitMulInv x).hom = eqToHom (Strict.comp_id (𝟙 x)).symm := rfl

@[simp]
lemma unitMulHom_comp_inv (x : B) :
    unitMulHom x ≫ unitMulInv x = 𝟙 (⟨x, x, 𝟙 x ≫ 𝟙 x⟩ : OneCell B) := by
  ext; simp

@[simp]
lemma unitMulInv_comp_hom (x : B) :
    unitMulInv x ≫ unitMulHom x = 𝟙 (⟨x, x, 𝟙 x⟩ : OneCell B) := by
  ext; simp

lemma comp_unitMulHom_comp_inv {X : OneCell B} (x : B)
    (f : X ⟶ ⟨x, x, 𝟙 x ≫ 𝟙 x⟩) :
    f ≫ (unitMulHom x ≫ unitMulInv x) = f :=
  (congrArg (f ≫ ·) (unitMulHom_comp_inv x)).trans (Category.comp_id f)

lemma conj_hCompTwoCell_piTwo_left {x : B} (θ : PiTwo B x) :
    unitMulInv x ≫ hCompTwoCell (piTwoToTwoCell θ) (𝟙 (⟨x, x, 𝟙 x⟩ : OneCell B)) ≫
      unitMulHom x = piTwoToTwoCell θ := by
  ext
  dsimp [unitMulInv, unitMulHom]
  simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]
  have hnat := rightUnitor_naturality θ.val
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom] at hnat
  calc eqToHom (Strict.comp_id (𝟙 x)).symm ≫ (θ.val ▷ 𝟙 x) ≫ eqToHom (Strict.comp_id (𝟙 x))
      = eqToHom (Strict.comp_id (𝟙 x)).symm ≫
          (eqToHom (Strict.comp_id (𝟙 x)) ≫ θ.val) := by rw [hnat]
    _ = θ.val := by simp

lemma conj_hCompTwoCell_piTwo_right {x : B} (θ : PiTwo B x) :
    unitMulInv x ≫ hCompTwoCell (𝟙 (⟨x, x, 𝟙 x⟩ : OneCell B)) (piTwoToTwoCell θ) ≫
      unitMulHom x = piTwoToTwoCell θ := by
  ext
  dsimp [unitMulInv, unitMulHom]
  simp only [id_whiskerRight, Category.id_comp]
  have hnat := leftUnitor_naturality θ.val
  simp only [Strict.leftUnitor_eqToIso, eqToIso.hom] at hnat
  have hid : Strict.id_comp (𝟙 x) = Strict.comp_id (𝟙 x) := Subsingleton.elim _ _
  rw [hid] at hnat
  calc eqToHom (Strict.comp_id (𝟙 x)).symm ≫ (𝟙 x ◁ θ.val) ≫ eqToHom (Strict.comp_id (𝟙 x))
      = eqToHom (Strict.comp_id (𝟙 x)).symm ≫
          (eqToHom (Strict.comp_id (𝟙 x)) ≫ θ.val) := by rw [hnat]
    _ = θ.val := by simp

lemma unitMulHom_hCompTwoCell_left {a : B} {M : a ⟶ a}
    (φUp : (⟨a, a, M⟩ : OneCell B) ⟶ ⟨a, a, 𝟙 a⟩)
    (ψUp : (⟨a, a, 𝟙 a⟩ : OneCell B) ⟶ ⟨a, a, 𝟙 a⟩) :
    hCompTwoCell φUp ψUp ≫ unitMulHom a =
      (hCompTwoCell φUp (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ≫ unitMulHom a) ≫ ψUp := by
  have hfac : hCompTwoCell φUp ψUp =
      hCompTwoCell φUp (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ≫
        hCompTwoCell (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ψUp := by
    rw [← hCompTwoCell_comp, Category.comp_id φUp, Category.id_comp ψUp]
  calc hCompTwoCell φUp ψUp ≫ unitMulHom a
      = hCompTwoCell φUp (𝟙 _) ≫
          (hCompTwoCell (𝟙 _) ψUp ≫ unitMulHom a) := by
          rw [hfac, Category.assoc]
    _ = hCompTwoCell φUp (𝟙 _) ≫
          ((unitMulHom a ≫ unitMulInv a) ≫ hCompTwoCell (𝟙 _) ψUp ≫ unitMulHom a) :=
          congrArg (hCompTwoCell φUp (𝟙 _) ≫ ·)
            ((Category.id_comp _).symm.trans
              (congrArg (· ≫ (hCompTwoCell (𝟙 _) ψUp ≫ unitMulHom a))
                (unitMulHom_comp_inv a).symm))
    _ = (hCompTwoCell φUp (𝟙 _) ≫ unitMulHom a) ≫
          (unitMulInv a ≫ hCompTwoCell (𝟙 _) ψUp ≫ unitMulHom a) := by
          simp only [Category.assoc]
    _ = (hCompTwoCell φUp (𝟙 _) ≫ unitMulHom a) ≫ ψUp := by
          have hp : ψUp = piTwoToTwoCell ⟨ψUp.hom⟩ := by ext; rfl
          rw [hp, conj_hCompTwoCell_piTwo_right]

lemma unitMulHom_hCompTwoCell_right {a : B} {N : a ⟶ a}
    (φUp : (⟨a, a, 𝟙 a⟩ : OneCell B) ⟶ ⟨a, a, 𝟙 a⟩)
    (ψUp : (⟨a, a, N⟩ : OneCell B) ⟶ ⟨a, a, 𝟙 a⟩) :
    hCompTwoCell φUp ψUp ≫ unitMulHom a =
      (hCompTwoCell (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ψUp ≫ unitMulHom a) ≫ φUp := by
  have hfac : hCompTwoCell φUp ψUp =
      hCompTwoCell (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ψUp ≫
        hCompTwoCell φUp (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) := by
    rw [← hCompTwoCell_comp, Category.comp_id ψUp, Category.id_comp φUp]
  calc hCompTwoCell φUp ψUp ≫ unitMulHom a
      = hCompTwoCell (𝟙 _) ψUp ≫
          (hCompTwoCell φUp (𝟙 _) ≫ unitMulHom a) := by
          rw [hfac, Category.assoc]
    _ = hCompTwoCell (𝟙 _) ψUp ≫
          ((unitMulHom a ≫ unitMulInv a) ≫ hCompTwoCell φUp (𝟙 _) ≫ unitMulHom a) :=
          congrArg (hCompTwoCell (𝟙 _) ψUp ≫ ·)
            ((Category.id_comp _).symm.trans
              (congrArg (· ≫ (hCompTwoCell φUp (𝟙 _) ≫ unitMulHom a))
                (unitMulHom_comp_inv a).symm))
    _ = (hCompTwoCell (𝟙 _) ψUp ≫ unitMulHom a) ≫
          (unitMulInv a ≫ hCompTwoCell φUp (𝟙 _) ≫ unitMulHom a) := by
          simp only [Category.assoc]
    _ = (hCompTwoCell (𝟙 _) ψUp ≫ unitMulHom a) ≫ φUp := by
          have hp : φUp = piTwoToTwoCell ⟨φUp.hom⟩ := by ext; rfl
          rw [hp, conj_hCompTwoCell_piTwo_left]

lemma unitMulInv_hCompTwoCell_left {a : B} {M' : a ⟶ a}
    (φDown : (⟨a, a, 𝟙 a⟩ : OneCell B) ⟶ ⟨a, a, M'⟩)
    (ψDown : (⟨a, a, 𝟙 a⟩ : OneCell B) ⟶ ⟨a, a, 𝟙 a⟩) :
    unitMulInv a ≫ hCompTwoCell φDown ψDown =
      ψDown ≫ (unitMulInv a ≫ hCompTwoCell φDown (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B))) := by
  have hfac : hCompTwoCell φDown ψDown =
      hCompTwoCell (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ψDown ≫
        hCompTwoCell φDown (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) := by
    rw [← hCompTwoCell_comp, Category.id_comp φDown, Category.comp_id ψDown]
  calc unitMulInv a ≫ hCompTwoCell φDown ψDown
      = (unitMulInv a ≫ hCompTwoCell (𝟙 _) ψDown) ≫ hCompTwoCell φDown (𝟙 _) := by
          rw [hfac, ← Category.assoc]
    _ = (unitMulInv a ≫ hCompTwoCell (𝟙 _) ψDown ≫ (unitMulHom a ≫ unitMulInv a)) ≫
          hCompTwoCell φDown (𝟙 _) :=
          congrArg (· ≫ hCompTwoCell φDown (𝟙 _))
            ((comp_unitMulHom_comp_inv a _).symm.trans (Category.assoc _ _ _))
    _ = (unitMulInv a ≫ hCompTwoCell (𝟙 _) ψDown ≫ unitMulHom a) ≫
          (unitMulInv a ≫ hCompTwoCell φDown (𝟙 _)) := by
          simp only [Category.assoc]
    _ = ψDown ≫ (unitMulInv a ≫ hCompTwoCell φDown (𝟙 _)) := by
          have hp : ψDown = piTwoToTwoCell ⟨ψDown.hom⟩ := by ext; rfl
          rw [hp, conj_hCompTwoCell_piTwo_right]

lemma unitMulInv_hCompTwoCell_right {a : B} {N' : a ⟶ a}
    (φDown : (⟨a, a, 𝟙 a⟩ : OneCell B) ⟶ ⟨a, a, 𝟙 a⟩)
    (ψDown : (⟨a, a, 𝟙 a⟩ : OneCell B) ⟶ ⟨a, a, N'⟩) :
    unitMulInv a ≫ hCompTwoCell φDown ψDown =
      φDown ≫ (unitMulInv a ≫ hCompTwoCell (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ψDown) := by
  have hfac : hCompTwoCell φDown ψDown =
      hCompTwoCell φDown (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ≫
        hCompTwoCell (𝟙 (⟨a, a, 𝟙 a⟩ : OneCell B)) ψDown := by
    rw [← hCompTwoCell_comp, Category.comp_id φDown, Category.id_comp ψDown]
  calc unitMulInv a ≫ hCompTwoCell φDown ψDown
      = (unitMulInv a ≫ hCompTwoCell φDown (𝟙 _)) ≫ hCompTwoCell (𝟙 _) ψDown := by
          rw [hfac, ← Category.assoc]
    _ = (unitMulInv a ≫ hCompTwoCell φDown (𝟙 _) ≫ (unitMulHom a ≫ unitMulInv a)) ≫
          hCompTwoCell (𝟙 _) ψDown :=
          congrArg (· ≫ hCompTwoCell (𝟙 _) ψDown)
            ((comp_unitMulHom_comp_inv a _).symm.trans (Category.assoc _ _ _))
    _ = (unitMulInv a ≫ hCompTwoCell φDown (𝟙 _) ≫ unitMulHom a) ≫
          (unitMulInv a ≫ hCompTwoCell (𝟙 _) ψDown) := by
          simp only [Category.assoc]
    _ = φDown ≫ (unitMulInv a ≫ hCompTwoCell (𝟙 _) ψDown) := by
          have hp : φDown = piTwoToTwoCell ⟨φDown.hom⟩ := by ext; rfl
          rw [hp, conj_hCompTwoCell_piTwo_left]

end Helpers

section Construction

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Φ : PiTwoIndexing V B e}

/-- Vertical category structure on `CrossedProduct V B e Φ`, coinciding with `V`. -/
@[implicit_reducible]
instance instCategory : Category.{v₁} (CrossedProduct V B e Φ) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- Type of squares in `CrossedProduct V B e Φ`: morphisms in `CrossedSquareCat e Φ` whose left
and right frame morphisms in `V` match `u` and `v` after transporting along `e.symm_apply_apply`. -/
@[ext]
structure SqCell {a b a' b' : CrossedProduct V B e Φ}
    (M : e a.as ⟶ e b.as) (u : a.as ⟶ a'.as) (v : b.as ⟶ b'.as) (M' : e a'.as ⟶ e b'.as) :
    Type (max u₁ u₂ v₁ v₂ w) where
  /-- Underlying morphism in the pushout category `CrossedSquareCat e Φ`. -/
  val : (oneCellToCrossed e Φ).obj ⟨e a.as, e b.as, M⟩ ⟶
    (oneCellToCrossed e Φ).obj ⟨e a'.as, e b'.as, M'⟩
  /-- Left vertical frame compatibility. -/
  hL : (crossedSquareCatFrameHom e val).1 =
    eqToHom (e.symm_apply_apply a.as) ≫ u ≫ eqToHom (e.symm_apply_apply a'.as).symm
  /-- Right vertical frame compatibility. -/
  hR : (crossedSquareCatFrameHom e val).2 =
    eqToHom (e.symm_apply_apply b.as) ≫ v ≫ eqToHom (e.symm_apply_apply b'.as).symm

/-- Heterogeneous equality of `SqCell`s from boundary equalities and `HEq` of underlying
`CrossedSquareCat` morphisms. -/
lemma sqCell_heq {a b a' b' : CrossedProduct V B e Φ}
    {M₁ M₂ : e a.as ⟶ e b.as} {u₁ u₂ : a.as ⟶ a'.as} {v₁ v₂ : b.as ⟶ b'.as}
    {M₁' M₂' : e a'.as ⟶ e b'.as}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α : SqCell (e := e) (Φ := Φ) M₁ u₁ v₁ M₁'}
    {β : SqCell (e := e) (Φ := Φ) M₂ u₂ v₂ M₂'}
    (hval : HEq α.val β.val) :
    HEq α β := by
  subst hM hu hv hM'
  exact heq_of_eq (SqCell.ext (eq_of_heq hval))

/-- View a globular 2-cell `η : M ⟶ M'` in `B` as a `SqCell` with identity vertical boundaries. -/
def ofGlobular2Cell {a b : CrossedProduct V B e Φ}
    {M M' : e a.as ⟶ e b.as} (η : M ⟶ M') :
    SqCell (e := e) (Φ := Φ) M (𝟙 a.as) (𝟙 b.as) M' where
  val := (oneCellToCrossed e Φ).map (TwoCellHom.ofHom η)
  hL := by simp [crossedSquareCatFrameHom_oneCell]; rfl
  hR := by simp [crossedSquareCatFrameHom_oneCell]; rfl

/-- View a vertical morphism `u : a.as ⟶ a'.as` in `V` as the horizontal identity square `U_u`. -/
def ofHId {a a' : CrossedProduct V B e Φ} (u : a.as ⟶ a'.as) :
    SqCell (e := e) (Φ := Φ) (𝟙 (e a.as)) u u (𝟙 (e a'.as)) where
  val := (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1)
  hL := by simp [crossedSquareCatFrameHom_grothendieck]; rfl
  hR := by simp [crossedSquareCatFrameHom_grothendieck]; rfl

/-- Vertical identity square in `CrossedProduct V B e Φ`. -/
def vIdCell {a b : CrossedProduct V B e Φ} (M : e a.as ⟶ e b.as) :
    SqCell (e := e) (Φ := Φ) M (𝟙 a.as) (𝟙 b.as) M where
  val := 𝟙 _
  hL := by
    change (crossedSquareCatLeftFrame e Φ).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]; simp; rfl
  hR := by
    change (crossedSquareCatRightFrame e Φ).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]; simp; rfl

/-- Vertical composition of `SqCell`s in `CrossedProduct V B e Φ`. -/
def vCompCell {a b a' b' a'' b'' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as} {M'' : e a''.as ⟶ e b''.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {u' : a'.as ⟶ a''.as} {v' : b'.as ⟶ b''.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (β : SqCell (e := e) (Φ := Φ) M' u' v' M'') :
    SqCell (e := e) (Φ := Φ) M (u ≫ u') (v ≫ v') M'' where
  val := α.val ≫ β.val
  hL := by
    have h1 : (crossedSquareCatLeftFrame e Φ).map α.val =
        eqToHom (e.symm_apply_apply a.as) ≫ u ≫ eqToHom (e.symm_apply_apply a'.as).symm := α.hL
    have h2 : (crossedSquareCatLeftFrame e Φ).map β.val =
        eqToHom (e.symm_apply_apply a'.as) ≫ u' ≫ eqToHom (e.symm_apply_apply a''.as).symm := β.hL
    change (crossedSquareCatLeftFrame e Φ).map (α.val ≫ β.val) = _
    rw [(crossedSquareCatLeftFrame e Φ).map_comp, h1, h2]
    change (eqToHom (e.symm_apply_apply a.as) ≫ u ≫ eqToHom (e.symm_apply_apply a'.as).symm) ≫
      (eqToHom (e.symm_apply_apply a'.as) ≫ u' ≫ eqToHom (e.symm_apply_apply a''.as).symm) = _
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  hR := by
    have h1 : (crossedSquareCatRightFrame e Φ).map α.val =
        eqToHom (e.symm_apply_apply b.as) ≫ v ≫ eqToHom (e.symm_apply_apply b'.as).symm := α.hR
    have h2 : (crossedSquareCatRightFrame e Φ).map β.val =
        eqToHom (e.symm_apply_apply b'.as) ≫ v' ≫ eqToHom (e.symm_apply_apply b''.as).symm := β.hR
    change (crossedSquareCatRightFrame e Φ).map (α.val ≫ β.val) = _
    rw [(crossedSquareCatRightFrame e Φ).map_comp, h1, h2]
    change (eqToHom (e.symm_apply_apply b.as) ≫ v ≫ eqToHom (e.symm_apply_apply b'.as).symm) ≫
      (eqToHom (e.symm_apply_apply b'.as) ≫ v' ≫ eqToHom (e.symm_apply_apply b''.as).symm) = _
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp]
lemma ofGlobular2Cell_val {a b : CrossedProduct V B e Φ}
    {M M' : e a.as ⟶ e b.as} (η : M ⟶ M') :
    (ofGlobular2Cell (e := e) (Φ := Φ) η).val = (oneCellToCrossed e Φ).map (TwoCellHom.ofHom η) :=
  rfl

@[simp]
lemma ofHId_val {a a' : CrossedProduct V B e Φ} (u : a.as ⟶ a'.as) :
    (ofHId (e := e) (Φ := Φ) u).val =
      (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1) := rfl

@[simp]
lemma vIdCell_val {a b : CrossedProduct V B e Φ} (M : e a.as ⟶ e b.as) :
    (vIdCell (e := e) (Φ := Φ) M).val = 𝟙 _ := rfl

@[simp]
lemma vCompCell_val {a b a' b' a'' b'' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as} {M'' : e a''.as ⟶ e b''.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {u' : a'.as ⟶ a''.as} {v' : b'.as ⟶ b''.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (β : SqCell (e := e) (Φ := Φ) M' u' v' M'') :
    (vCompCell α β).val = α.val ≫ β.val := rfl

private def whiskerLeftNormalPre {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩) :
    CrossedNormalPreHom (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      ⟨e a, e a, M⟩ ⟨e a', e a', M'⟩ →
    CrossedNormalPreHom (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      ⟨e a, e a, M ≫ N⟩ ⟨e a', e a', M' ≫ N'⟩
  | .inl φ =>
      have haa' : a = a' := e.injective φ.hsrc
      let ψDown' : (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩ :=
        TwoCellHom.mk (by rw [haa']) (by rw [haa']) (eqToHom (by subst haa'; rfl) ≫ ψDown.hom)
      .inl (hCompTwoCell φ (ψUp ≫ ψDown'))
  | .inr ⟨d₁, d₂, φUp, g, φDown⟩ => by
      have hd₁ : a = d₁ := e.injective φUp.hsrc
      have hd₂ : a' = d₂ := (e.injective φDown.htgt).symm
      subst hd₁ hd₂
      exact .inr ⟨a, a',
        (TwoCellHom.mk rfl rfl (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)).hom :
          (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩),
        g,
        (TwoCellHom.mk rfl rfl (unitMulInv (e a') ≫ hCompTwoCell φDown ψDown).hom :
          (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M' ≫ N'⟩)⟩

omit [Strict B] in
private lemma twoCellHom_mk_eq {M₁ M₂ : OneCell B} (f : M₁ ⟶ M₂)
    (hsrc : M₁.src = M₂.src) (htgt : M₁.tgt = M₂.tgt)
    {h' : hsrc ▸ htgt ▸ M₁.hom ⟶ M₂.hom} (hh : h' = f.hom) :
    TwoCellHom.mk hsrc htgt h' = f := by
  cases f; cases hh; rfl

private lemma whiskerLeftNormalPre_respects {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    {x₁ x₂ : CrossedNormalPreHom (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      ⟨e a, e a, M⟩ ⟨e a', e a', M'⟩}
    (h : CrossedNormalBaseRel Φ.toFunctor (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      (fwdEndEquiv e Φ) ⟨e a, e a, M⟩ ⟨e a', e a', M'⟩ x₁ x₂) :
    (Quot.mk (CrossedNormalBaseRel Φ.toFunctor (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
        (fwdEndEquiv e Φ) ⟨e a, e a, M ≫ N⟩ ⟨e a', e a', M' ≫ N'⟩)
      (whiskerLeftNormalPre ψUp ψDown x₁)) =
      Quot.mk _ (whiskerLeftNormalPre ψUp ψDown x₂) := by
  cases h with
  | inl_comp d φUp φDown =>
    have hd₁ : a = d := e.injective φUp.hsrc
    have hd₂ : d = a' := e.injective φDown.htgt
    subst hd₁ hd₂
    have h1 : hCompTwoCell (φUp ≫ φDown) (ψUp ≫ ψDown) =
        (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)) ≫
          (unitMulInv (e a) ≫ hCompTwoCell φDown ψDown) :=
      (hCompTwoCell_comp _ _ _ _).trans
        (((Category.assoc _ _ _).trans
          (congrArg (hCompTwoCell φUp ψUp ≫ ·)
            (((Category.assoc _ _ _).symm).trans
              ((congrArg (· ≫ hCompTwoCell φDown ψDown) (unitMulHom_comp_inv (e a))).trans
                (Category.id_comp _))))).symm)
    dsimp [whiskerLeftNormalPre]
    simp only [Category.id_comp]
    have hψ : (TwoCellHom.mk rfl rfl ψDown.hom :
        (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a, e a, N'⟩) = ψDown :=
      twoCellHom_mk_eq ψDown rfl rfl rfl
    have hL0 : (TwoCellHom.mk rfl rfl
        ((φUp.hom ▷ N ≫ 𝟙 (e a) ◁ ψUp.hom) ≫ eqToHom (Strict.comp_id (𝟙 (e a)))) :
        (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩) =
        hCompTwoCell φUp ψUp ≫ unitMulHom (e a) :=
      twoCellHom_mk_eq (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)) rfl rfl (by simp)
    have hR0 : (TwoCellHom.mk rfl rfl
        (eqToHom (Strict.comp_id (𝟙 (e a))).symm ≫ φDown.hom ▷ 𝟙 (e a) ≫ M' ◁ ψDown.hom) :
        (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a, e a, M' ≫ N'⟩) =
        unitMulInv (e a) ≫ hCompTwoCell φDown ψDown :=
      twoCellHom_mk_eq (unitMulInv (e a) ≫ hCompTwoCell φDown ψDown) rfl rfl (by simp)
    rw [hψ, h1, hL0, hR0]
    exact Quot.sound (CrossedNormalBaseRel.inl_comp
      (Φ := Φ.toFunctor) (cObj := fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      (endEquiv := fwdEndEquiv e Φ) (M₁ := ⟨e a, e a, M ≫ N⟩) (M₂ := ⟨e a, e a, M' ≫ N'⟩)
      a (hCompTwoCell φUp ψUp ≫ unitMulHom (e a))
      (unitMulInv (e a) ≫ hCompTwoCell φDown ψDown))
  | slide d₁ d₂ φUp θ g φDown =>
    have hd₁ : a = d₁ := e.injective φUp.hsrc
    have hd₂ : d₂ = a' := e.injective φDown.htgt
    subst hd₁ hd₂
    let θ' : PiTwo B (e a) := θ
    let φUp₀ : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩ := φUp
    let φDown₀ : (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M'⟩ := φDown
    have hL : hCompTwoCell (φUp₀ ≫ piTwoToTwoCell θ') ψUp ≫ unitMulHom (e a) =
        (hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ' := by
      have hfac : hCompTwoCell (φUp₀ ≫ piTwoToTwoCell θ') ψUp =
          hCompTwoCell φUp₀ (𝟙 _) ≫ hCompTwoCell (piTwoToTwoCell θ') ψUp := by
        rw [← hCompTwoCell_comp, Category.id_comp ψUp]
      calc hCompTwoCell (φUp₀ ≫ piTwoToTwoCell θ') ψUp ≫ unitMulHom (e a)
          = hCompTwoCell φUp₀ (𝟙 _) ≫
              (hCompTwoCell (piTwoToTwoCell θ') ψUp ≫ unitMulHom (e a)) := by
              rw [hfac, Category.assoc]
        _ = hCompTwoCell φUp₀ (𝟙 _) ≫
              ((hCompTwoCell (𝟙 _) ψUp ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ') := by
              rw [unitMulHom_hCompTwoCell_right]
        _ = ((hCompTwoCell φUp₀ (𝟙 _) ≫ hCompTwoCell (𝟙 _) ψUp) ≫ unitMulHom (e a)) ≫
              piTwoToTwoCell θ' := by
              rw [← Category.assoc (hCompTwoCell φUp₀ (𝟙 _)), ← Category.assoc]
        _ = (hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ' := by
              have hfac2 : hCompTwoCell φUp₀ ψUp =
                  hCompTwoCell φUp₀ (𝟙 _) ≫ hCompTwoCell (𝟙 _) ψUp := by
                rw [← hCompTwoCell_comp, Category.comp_id φUp₀, Category.id_comp ψUp]
              exact congrArg (fun x ↦ (x ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ') hfac2.symm
    have hR : unitMulInv (e d₂) ≫ hCompTwoCell (piTwoToTwoCell (Φ.map g θ') ≫ φDown₀)
        ψDown = piTwoToTwoCell (Φ.map g θ') ≫
          (unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown) := by
      have hfac : hCompTwoCell (piTwoToTwoCell (Φ.map g θ') ≫ φDown₀) ψDown =
          hCompTwoCell (piTwoToTwoCell (Φ.map g θ')) ψDown ≫ hCompTwoCell φDown₀ (𝟙 _) := by
        rw [← hCompTwoCell_comp, Category.comp_id ψDown]
      calc unitMulInv (e d₂) ≫ hCompTwoCell (piTwoToTwoCell (Φ.map g θ') ≫ φDown₀) ψDown
          = (unitMulInv (e d₂) ≫ hCompTwoCell (piTwoToTwoCell (Φ.map g θ')) ψDown) ≫
              hCompTwoCell φDown₀ (𝟙 _) := by rw [hfac, ← Category.assoc]
        _ = (piTwoToTwoCell (Φ.map g θ') ≫
              (unitMulInv (e d₂) ≫ hCompTwoCell (𝟙 _) ψDown)) ≫
              hCompTwoCell φDown₀ (𝟙 _) := by
              rw [unitMulInv_hCompTwoCell_right]
        _ = piTwoToTwoCell (Φ.map g θ') ≫
              (unitMulInv (e d₂) ≫ hCompTwoCell (𝟙 _) ψDown ≫ hCompTwoCell φDown₀ (𝟙 _)) := by
              simp only [Category.assoc]
        _ = piTwoToTwoCell (Φ.map g θ') ≫
              (unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown) := by
              have hfac2 : hCompTwoCell φDown₀ ψDown =
                  hCompTwoCell (𝟙 _) ψDown ≫ hCompTwoCell φDown₀ (𝟙 _) := by
                rw [← hCompTwoCell_comp, Category.id_comp φDown₀, Category.comp_id ψDown]
              exact congrArg
                (fun x ↦ piTwoToTwoCell (Φ.map g θ') ≫ unitMulInv (e d₂) ≫ x) hfac2.symm
    dsimp [whiskerLeftNormalPre]
    simp only [Category.id_comp]
    have hL' : (TwoCellHom.mk rfl rfl
        (((φUp.hom ≫ ((fwdEndEquiv e Φ a) θ).asHom.hom) ▷ N ≫ 𝟙 (e a) ◁ ψUp.hom) ≫
          (unitMulHom (e a)).hom) :
        (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩) =
        (hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ' :=
      (twoCellHom_mk_eq
        (hCompTwoCell (φUp₀ ≫ piTwoToTwoCell θ') ψUp ≫ unitMulHom (e a)) rfl rfl
        (by rw [fwdEndEquiv_asHom]; simp [φUp₀, θ'])).trans hL
    have hR' : (TwoCellHom.mk rfl rfl
        ((unitMulInv (e d₂)).hom ≫
          (((fwdEndEquiv e Φ d₂) (Φ.map g θ')).asHom.hom ≫ φDown.hom) ▷ 𝟙 (e d₂) ≫
            M' ◁ ψDown.hom) :
        (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩) =
        piTwoToTwoCell (Φ.map g θ') ≫ (unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown) :=
      (twoCellHom_mk_eq
        (unitMulInv (e d₂) ≫ hCompTwoCell (piTwoToTwoCell (Φ.map g θ') ≫ φDown₀) ψDown)
        rfl rfl
        (by rw [fwdEndEquiv_asHom e Φ d₂ (Φ.map g θ')]; simp [φDown₀])).trans hR
    have hR0 : (TwoCellHom.mk rfl rfl
        ((unitMulInv (e d₂)).hom ≫ φDown.hom ▷ 𝟙 (e d₂) ≫ M' ◁ ψDown.hom) :
        (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩) =
        unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown :=
      twoCellHom_mk_eq (unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown) rfl rfl (by simp [φDown₀])
    have hL0 : (TwoCellHom.mk rfl rfl
        ((φUp.hom ▷ N ≫ 𝟙 (e a) ◁ ψUp.hom) ≫ (unitMulHom (e a)).hom) :
        (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩) =
        hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a) :=
      twoCellHom_mk_eq (hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a)) rfl rfl (by simp [φUp₀])
    let R_ab := CrossedNormalBaseRel Φ.toFunctor
      (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B)) (fwdEndEquiv e Φ)
      ⟨e a, e a, M ≫ N⟩ ⟨e d₂, e d₂, M' ≫ N'⟩
    have step1 := congrArg (fun u : (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, u, g, TwoCellHom.mk rfl rfl
        ((unitMulInv (e d₂)).hom ≫ φDown.hom ▷ 𝟙 (e d₂) ≫ M' ◁ ψDown.hom)⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hL'
    have step2 := congrArg (fun v : (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, (hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ',
        g, v⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hR0
    have step3 : (Quot.mk R_ab (.inr ⟨a, d₂,
        (hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ', g,
        unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩) =
        Quot.mk R_ab (.inr ⟨a, d₂, hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a), g,
          piTwoToTwoCell (Φ.map g θ') ≫ (unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown)⟩) :=
      Quot.sound (CrossedNormalBaseRel.slide
        (Φ := Φ.toFunctor) (cObj := fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
        (endEquiv := fwdEndEquiv e Φ) (M₁ := ⟨e a, e a, M ≫ N⟩) (M₂ := ⟨e d₂, e d₂, M' ≫ N'⟩)
        a d₂ (hCompTwoCell φUp₀ ψUp ≫ unitMulHom (e a)) θ g
        (unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown))
    have step4 := congrArg (fun u : (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, u, g,
        piTwoToTwoCell (Φ.map g θ') ≫ (unitMulInv (e d₂) ≫ hCompTwoCell φDown₀ ψDown)⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hL0.symm
    have step5 := congrArg (fun v : (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, TwoCellHom.mk rfl rfl
        ((φUp.hom ▷ N ≫ 𝟙 (e a) ◁ ψUp.hom) ≫ (unitMulHom (e a)).hom), g, v⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hR'.symm
    exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

private def whiskerRightNormalPre {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩) :
    CrossedNormalPreHom (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      ⟨e a, e a, N⟩ ⟨e a', e a', N'⟩ →
    CrossedNormalPreHom (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      ⟨e a, e a, M ≫ N⟩ ⟨e a', e a', M' ≫ N'⟩
  | .inl ψ =>
      have haa' : a = a' := e.injective ψ.hsrc
      let φDown' : (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩ :=
        TwoCellHom.mk (by rw [haa']) (by rw [haa']) (eqToHom (by subst haa'; rfl) ≫ φDown.hom)
      .inl (hCompTwoCell (φUp ≫ φDown') ψ)
  | .inr ⟨d₁, d₂, ψUp, g, ψDown⟩ => by
      have hd₁ : a = d₁ := e.injective ψUp.hsrc
      have hd₂ : a' = d₂ := (e.injective ψDown.htgt).symm
      subst hd₁ hd₂
      exact .inr ⟨a, a',
        (TwoCellHom.mk rfl rfl (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)).hom :
          (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩),
        g,
        (TwoCellHom.mk rfl rfl (unitMulInv (e a') ≫ hCompTwoCell φDown ψDown).hom :
          (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M' ≫ N'⟩)⟩

private lemma whiskerRightNormalPre_respects {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    {x₁ x₂ : CrossedNormalPreHom (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      ⟨e a, e a, N⟩ ⟨e a', e a', N'⟩}
    (h : CrossedNormalBaseRel Φ.toFunctor (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      (fwdEndEquiv e Φ) ⟨e a, e a, N⟩ ⟨e a', e a', N'⟩ x₁ x₂) :
    (Quot.mk (CrossedNormalBaseRel Φ.toFunctor (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
        (fwdEndEquiv e Φ) ⟨e a, e a, M ≫ N⟩ ⟨e a', e a', M' ≫ N'⟩)
      (whiskerRightNormalPre φUp φDown x₁)) =
      Quot.mk _ (whiskerRightNormalPre φUp φDown x₂) := by
  cases h with
  | inl_comp d ψUp ψDown =>
    have hd₁ : a = d := e.injective ψUp.hsrc
    have hd₂ : d = a' := e.injective ψDown.htgt
    subst hd₁ hd₂
    have h1 : hCompTwoCell (φUp ≫ φDown) (ψUp ≫ ψDown) =
        (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)) ≫
          (unitMulInv (e a) ≫ hCompTwoCell φDown ψDown) :=
      (hCompTwoCell_comp _ _ _ _).trans
        (((Category.assoc _ _ _).trans
          (congrArg (hCompTwoCell φUp ψUp ≫ ·)
            (((Category.assoc _ _ _).symm).trans
              ((congrArg (· ≫ hCompTwoCell φDown ψDown) (unitMulHom_comp_inv (e a))).trans
                (Category.id_comp _))))).symm)
    dsimp [whiskerRightNormalPre]
    simp only [Category.id_comp]
    have hφ : (TwoCellHom.mk rfl rfl φDown.hom :
        (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a, e a, M'⟩) = φDown := TwoCellHom.ext_mk rfl
    have hL0 : (TwoCellHom.mk rfl rfl
        ((φUp.hom ▷ N ≫ 𝟙 (e a) ◁ ψUp.hom) ≫ eqToHom (Strict.comp_id (𝟙 (e a)))) :
        (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩) =
        hCompTwoCell φUp ψUp ≫ unitMulHom (e a) :=
      twoCellHom_mk_eq (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)) rfl rfl (by simp)
    have hR0 : (TwoCellHom.mk rfl rfl
        (eqToHom (Strict.comp_id (𝟙 (e a))).symm ≫ φDown.hom ▷ 𝟙 (e a) ≫ M' ◁ ψDown.hom) :
        (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e a, e a, M' ≫ N'⟩) =
        unitMulInv (e a) ≫ hCompTwoCell φDown ψDown :=
      twoCellHom_mk_eq (unitMulInv (e a) ≫ hCompTwoCell φDown ψDown) rfl rfl (by simp)
    rw [hφ, h1, hL0, hR0]
    exact Quot.sound (CrossedNormalBaseRel.inl_comp
      (Φ := Φ.toFunctor) (cObj := fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
      (endEquiv := fwdEndEquiv e Φ) (M₁ := ⟨e a, e a, M ≫ N⟩) (M₂ := ⟨e a, e a, M' ≫ N'⟩)
      a (hCompTwoCell φUp ψUp ≫ unitMulHom (e a))
      (unitMulInv (e a) ≫ hCompTwoCell φDown ψDown))
  | slide d₁ d₂ ψUp θ g ψDown =>
    have hd₁ : a = d₁ := e.injective ψUp.hsrc
    have hd₂ : d₂ = a' := e.injective ψDown.htgt
    subst hd₁ hd₂
    let θ' : PiTwo B (e a) := θ
    let ψUp₀ : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩ := ψUp
    let ψDown₀ : (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, N'⟩ := ψDown
    have hL : hCompTwoCell φUp (ψUp₀ ≫ piTwoToTwoCell θ') ≫ unitMulHom (e a) =
        (hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ' := by
      have hfac : hCompTwoCell φUp (ψUp₀ ≫ piTwoToTwoCell θ') =
          hCompTwoCell φUp ψUp₀ ≫ hCompTwoCell (𝟙 _) (piTwoToTwoCell θ') := by
        rw [← hCompTwoCell_comp, Category.comp_id φUp]
      have hunit : hCompTwoCell (𝟙 _) (piTwoToTwoCell θ') ≫ unitMulHom (e a) =
          unitMulHom (e a) ≫
            (unitMulInv (e a) ≫ hCompTwoCell (𝟙 _) (piTwoToTwoCell θ') ≫ unitMulHom (e a)) :=
        ((Category.id_comp _).symm).trans
          ((congrArg (· ≫ (hCompTwoCell (𝟙 _) (piTwoToTwoCell θ') ≫ unitMulHom (e a)))
            (unitMulHom_comp_inv (e a)).symm).trans
            (Category.assoc _ _ _))
      calc hCompTwoCell φUp (ψUp₀ ≫ piTwoToTwoCell θ') ≫ unitMulHom (e a)
          = hCompTwoCell φUp ψUp₀ ≫
              (hCompTwoCell (𝟙 _) (piTwoToTwoCell θ') ≫ unitMulHom (e a)) := by
              rw [hfac, Category.assoc]
        _ = hCompTwoCell φUp ψUp₀ ≫
              (unitMulHom (e a) ≫
                (unitMulInv (e a) ≫ hCompTwoCell (𝟙 _) (piTwoToTwoCell θ') ≫
                  unitMulHom (e a))) := by
              conv_lhs => rw [hunit]
        _ = (hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ' := by
              rw [conj_hCompTwoCell_piTwo_right, ← Category.assoc]
    have hR : unitMulInv (e d₂) ≫ hCompTwoCell φDown
        (piTwoToTwoCell (Φ.map g θ') ≫ ψDown₀) = piTwoToTwoCell (Φ.map g θ') ≫
          (unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀) := by
      have hfac : hCompTwoCell φDown (piTwoToTwoCell (Φ.map g θ') ≫ ψDown₀) =
          hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map g θ')) ≫ hCompTwoCell φDown ψDown₀ := by
        rw [← hCompTwoCell_comp, Category.id_comp φDown]
      have hunit : unitMulInv (e d₂) ≫
          hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map g θ')) =
          (unitMulInv (e d₂) ≫ hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map g θ')) ≫
            unitMulHom (e d₂)) ≫ unitMulInv (e d₂) :=
        ((comp_unitMulHom_comp_inv (e d₂)
          (unitMulInv (e d₂) ≫ hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map g θ')))).symm.trans
          ((Category.assoc _ (unitMulHom (e d₂)) (unitMulInv (e d₂))).symm)).trans
          (congrArg (· ≫ unitMulInv (e d₂))
            (Category.assoc (unitMulInv (e d₂))
              (hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map g θ'))) (unitMulHom (e d₂))))
      calc unitMulInv (e d₂) ≫ hCompTwoCell φDown (piTwoToTwoCell (Φ.map g θ') ≫ ψDown₀)
          = (unitMulInv (e d₂) ≫ hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map g θ'))) ≫
              hCompTwoCell φDown ψDown₀ := by rw [hfac, ← Category.assoc]
        _ = ((unitMulInv (e d₂) ≫ hCompTwoCell (𝟙 _) (piTwoToTwoCell (Φ.map g θ')) ≫
              unitMulHom (e d₂)) ≫ unitMulInv (e d₂)) ≫
              hCompTwoCell φDown ψDown₀ := by conv_lhs => rw [hunit]
        _ = piTwoToTwoCell (Φ.map g θ') ≫
              (unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀) := by
              rw [conj_hCompTwoCell_piTwo_right, Category.assoc]
    dsimp [whiskerRightNormalPre]
    simp only [Category.id_comp]
    have hL' : (TwoCellHom.mk rfl rfl
        ((φUp.hom ▷ N ≫ 𝟙 (e a) ◁ (ψUp.hom ≫ ((fwdEndEquiv e Φ a) θ).asHom.hom)) ≫
          (unitMulHom (e a)).hom) :
        (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩) =
        (hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ' :=
      (twoCellHom_mk_eq
        (hCompTwoCell φUp (ψUp₀ ≫ piTwoToTwoCell θ') ≫ unitMulHom (e a)) rfl rfl
        (by rw [fwdEndEquiv_asHom]; simp [ψUp₀, θ'])).trans hL
    have hR' : (TwoCellHom.mk rfl rfl
        ((unitMulInv (e d₂)).hom ≫
          φDown.hom ▷ 𝟙 (e d₂) ≫
            M' ◁ (((fwdEndEquiv e Φ d₂) (Φ.map g θ')).asHom.hom ≫ ψDown.hom)) :
        (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩) =
        piTwoToTwoCell (Φ.map g θ') ≫ (unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀) :=
      (twoCellHom_mk_eq
        (unitMulInv (e d₂) ≫ hCompTwoCell φDown (piTwoToTwoCell (Φ.map g θ') ≫ ψDown₀))
        rfl rfl
        (by rw [fwdEndEquiv_asHom e Φ d₂ (Φ.map g θ')]; simp [ψDown₀])).trans hR
    have hR0 : (TwoCellHom.mk rfl rfl
        ((unitMulInv (e d₂)).hom ≫ φDown.hom ▷ 𝟙 (e d₂) ≫ M' ◁ ψDown.hom) :
        (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩) =
        unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀ :=
      twoCellHom_mk_eq (unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀) rfl rfl (by simp [ψDown₀])
    have hL0 : (TwoCellHom.mk rfl rfl
        ((φUp.hom ▷ N ≫ 𝟙 (e a) ◁ ψUp.hom) ≫ (unitMulHom (e a)).hom) :
        (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩) =
        hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a) :=
      twoCellHom_mk_eq (hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a)) rfl rfl (by simp [ψUp₀])
    let R_ab := CrossedNormalBaseRel Φ.toFunctor
      (fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B)) (fwdEndEquiv e Φ)
      ⟨e a, e a, M ≫ N⟩ ⟨e d₂, e d₂, M' ≫ N'⟩
    have step1 := congrArg (fun u : (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, u, g, TwoCellHom.mk rfl rfl
        ((unitMulInv (e d₂)).hom ≫ φDown.hom ▷ 𝟙 (e d₂) ≫ M' ◁ ψDown.hom)⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hL'
    have step2 := congrArg (fun v : (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, (hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ',
        g, v⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hR0
    have step3 : (Quot.mk R_ab (.inr ⟨a, d₂,
        (hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a)) ≫ piTwoToTwoCell θ', g,
        unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩) =
        Quot.mk R_ab (.inr ⟨a, d₂, hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a), g,
          piTwoToTwoCell (Φ.map g θ') ≫ (unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀)⟩) :=
      Quot.sound (CrossedNormalBaseRel.slide
        (Φ := Φ.toFunctor) (cObj := fun x : V ↦ (⟨e x, e x, 𝟙 (e x)⟩ : OneCell B))
        (endEquiv := fwdEndEquiv e Φ) (M₁ := ⟨e a, e a, M ≫ N⟩) (M₂ := ⟨e d₂, e d₂, M' ≫ N'⟩)
        a d₂ (hCompTwoCell φUp ψUp₀ ≫ unitMulHom (e a)) θ g
        (unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀))
    have step4 := congrArg (fun u : (⟨e a, e a, M ≫ N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, u, g,
        piTwoToTwoCell (Φ.map g θ') ≫ (unitMulInv (e d₂) ≫ hCompTwoCell φDown ψDown₀)⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hL0.symm
    have step5 := congrArg (fun v : (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e d₂, e d₂, M' ≫ N'⟩ ↦
      (Quot.mk R_ab (.inr ⟨a, d₂, TwoCellHom.mk rfl rfl
        ((φUp.hom ▷ N ≫ 𝟙 (e a) ◁ ψUp.hom) ≫ (unitMulHom (e a)).hom), g, v⟩) :
        (⟨⟨e a, e a, M ≫ N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e d₂, e d₂, M' ≫ N'⟩⟩)) hR'.symm
    exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

/-- Canonical horizontal composition of two `.inr` decompositions on equal endpoints `a = b = c`
and `a' = b' = c'`. -/
noncomputable def hCompCanon {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    (v : a ⟶ a') :
    (oneCellToCrossed e Φ).obj ⟨e a, e a, M ≫ N⟩ ⟶
      (oneCellToCrossed e Φ).obj ⟨e a', e a', M' ≫ N'⟩ :=
  (oneCellToCrossed e Φ).map (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)) ≫
    (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
    (oneCellToCrossed e Φ).map (unitMulInv (e a') ≫ hCompTwoCell φDown ψDown)

lemma hCompCanon_def {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    (v : a ⟶ a') :
    hCompCanon (Φ := Φ) φUp φDown ψUp ψDown v =
      (oneCellToCrossed e Φ).map (hCompTwoCell φUp ψUp ≫ unitMulHom (e a)) ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
        (oneCellToCrossed e Φ).map (unitMulInv (e a') ≫ hCompTwoCell φDown ψDown) := rfl

omit [Strict B] in
private lemma crossedToNormal_canonical {a a' : V} {M : e a ⟶ e a} {M' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (v : a ⟶ a')
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩) :
    (crossedToNormal e Φ).map
      ((oneCellToCrossed e Φ).map φUp ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
        (oneCellToCrossed e Φ).map φDown) =
      (Quot.mk (CrossedNormalBaseRel Φ.toFunctor
        (fun y : V ↦ (⟨e y, e y, 𝟙 (e y)⟩ : OneCell B)) (fwdEndEquiv e Φ)
        ⟨e a, e a, M⟩ ⟨e a', e a', M'⟩) (.inr ⟨a, a', φUp, v, φDown⟩) :
        (⟨⟨e a, e a, M⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e a', e a', M'⟩⟩) := by
  have hcFun : oneCellToCrossed e Φ ⋙ crossedToNormal e Φ = CrossedNormalBase.cToNormal :=
    CrossedSquareCat.oneCellToCrossed_comp_pushoutLift _ _ _ _ _
  have hgFun : grothendieckToCrossed e Φ ⋙ crossedToNormal e Φ = CrossedNormalBase.gToNormal :=
    CrossedSquareCat.grothendieckToCrossed_comp_pushoutLift _ _ _ _ _
  have hc1 := Functor.congr_hom hcFun φUp
  have hg := Functor.congr_hom hgFun (PiTwoGrothendieck.mkHom v 1)
  have hc2 := Functor.congr_hom hcFun φDown
  simp only [Functor.comp_map] at hc1 hg hc2
  change (crossedToNormal e Φ).map ((oneCellToCrossed e Φ).map φUp) = _ at hc1
  change (crossedToNormal e Φ).map ((grothendieckToCrossed e Φ).map _) = _ at hg
  change (crossedToNormal e Φ).map ((oneCellToCrossed e Φ).map φDown) = _ at hc2
  rw [Functor.map_comp, Functor.map_comp, hc1, hg, hc2]
  repeat erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (CrossedNormalBase.homMk (.inl φUp) :
      (⟨⟨e a, e a, M⟩⟩ : CrossedNormalCat e Φ) ⟶ _) ≫
    CrossedNormalBase.homMk (.inr ⟨a, a', 𝟙 _, v, 𝟙 _⟩) ≫
    CrossedNormalBase.homMk (.inl φDown) =
    CrossedNormalBase.homMk (.inr ⟨a, a', φUp, v, φDown⟩)
  rw [CrossedNormalBase.comp_mk, CrossedNormalBase.comp_mk]
  refine congrArg CrossedNormalBase.homMk ?_
  change (Sum.inr ⟨a, a', φUp ≫ 𝟙 _, v, 𝟙 _ ≫ φDown⟩ :
      CrossedNormalPreHom (fun y : V ↦ (⟨e y, e y, 𝟙 (e y)⟩ : OneCell B))
        ⟨e a, e a, M⟩ ⟨e a', e a', M'⟩) =
    Sum.inr ⟨a, a', φUp, v, φDown⟩
  rw [Category.comp_id, Category.id_comp]

omit [Strict B] in
private lemma normalToCrossed_inr_mk {a a' : V} {M : e a ⟶ e a} {M' : e a' ⟶ e a'}
    (fUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (v : a ⟶ a')
    (fDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩) :
    (normalToCrossed e Φ).map
      (Quot.mk (CrossedNormalBaseRel Φ.toFunctor
        (fun y : V ↦ (⟨e y, e y, 𝟙 (e y)⟩ : OneCell B)) (fwdEndEquiv e Φ)
        ⟨e a, e a, M⟩ ⟨e a', e a', M'⟩)
        (.inr ⟨a, a', fUp, v, fDown⟩)) =
    (oneCellToCrossed e Φ).map fUp ≫
      (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
      (oneCellToCrossed e Φ).map fDown := by
  change (oneCellToCrossed e Φ).map fUp ≫ eqToHom rfl ≫
    (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫ eqToHom rfl ≫
    (oneCellToCrossed e Φ).map fDown = _
  simp only [eqToHom_refl, Category.id_comp]

/-- `hCompCanon` depends only on the `CrossedSquareCat` morphism represented by
`(φUp, v, φDown)`. -/
theorem hCompCanon_congr_left {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    {φUp₁ φUp₂ : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩}
    {φDown₁ φDown₂ : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩}
    (ψUp : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (ψDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩)
    (v : a ⟶ a')
    (heq : (oneCellToCrossed e Φ).map φUp₁ ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
        (oneCellToCrossed e Φ).map φDown₁ =
      (oneCellToCrossed e Φ).map φUp₂ ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
        (oneCellToCrossed e Φ).map φDown₂) :
    hCompCanon (Φ := Φ) φUp₁ φDown₁ ψUp ψDown v =
      hCompCanon (Φ := Φ) φUp₂ φDown₂ ψUp ψDown v := by
  let R₁ := CrossedNormalBaseRel Φ.toFunctor
    (fun y : V ↦ (⟨e y, e y, 𝟙 (e y)⟩ : OneCell B)) (fwdEndEquiv e Φ)
    ⟨e a, e a, M⟩ ⟨e a', e a', M'⟩
  let R₂ := CrossedNormalBaseRel Φ.toFunctor
    (fun y : V ↦ (⟨e y, e y, 𝟙 (e y)⟩ : OneCell B)) (fwdEndEquiv e Φ)
    ⟨e a, e a, M ≫ N⟩ ⟨e a', e a', M' ≫ N'⟩
  have hquot : (Quot.mk R₁ (.inr ⟨a, a', φUp₁, v, φDown₁⟩) :
      (⟨⟨e a, e a, M⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e a', e a', M'⟩⟩) =
      Quot.mk R₁ (.inr ⟨a, a', φUp₂, v, φDown₂⟩) := by
    rw [← crossedToNormal_canonical, ← crossedToNormal_canonical, heq]
  have hlift := congrArg (Quot.lift (fun x ↦ Quot.mk R₂ (whiskerLeftNormalPre ψUp ψDown x))
    (fun _ _ r ↦ whiskerLeftNormalPre_respects ψUp ψDown r)) hquot
  have hmap := congrArg (normalToCrossed e Φ).map hlift
  change (normalToCrossed e Φ).map
      (Quot.mk R₂ (whiskerLeftNormalPre ψUp ψDown (.inr ⟨a, a', φUp₁, v, φDown₁⟩))) =
    (normalToCrossed e Φ).map
      (Quot.mk R₂ (whiskerLeftNormalPre ψUp ψDown (.inr ⟨a, a', φUp₂, v, φDown₂⟩))) at hmap
  dsimp only [whiskerLeftNormalPre] at hmap
  rw [normalToCrossed_inr_mk, normalToCrossed_inr_mk] at hmap
  have h1 : TwoCellHom.mk (rfl : e a = e a) (rfl : e a = e a)
      (hCompTwoCell φUp₁ ψUp ≫ unitMulHom (e a)).hom =
      hCompTwoCell φUp₁ ψUp ≫ unitMulHom (e a) := TwoCellHom.ext_mk rfl
  have h2 : TwoCellHom.mk (rfl : e a' = e a') (rfl : e a' = e a')
      (unitMulInv (e a') ≫ hCompTwoCell φDown₁ ψDown).hom =
      unitMulInv (e a') ≫ hCompTwoCell φDown₁ ψDown := TwoCellHom.ext_mk rfl
  have h3 : TwoCellHom.mk (rfl : e a = e a) (rfl : e a = e a)
      (hCompTwoCell φUp₂ ψUp ≫ unitMulHom (e a)).hom =
      hCompTwoCell φUp₂ ψUp ≫ unitMulHom (e a) := TwoCellHom.ext_mk rfl
  have h4 : TwoCellHom.mk (rfl : e a' = e a') (rfl : e a' = e a')
      (unitMulInv (e a') ≫ hCompTwoCell φDown₂ ψDown).hom =
      unitMulInv (e a') ≫ hCompTwoCell φDown₂ ψDown := TwoCellHom.ext_mk rfl
  rw [h1, h2, h3, h4] at hmap
  exact hmap

/-- `hCompCanon` depends only on the `CrossedSquareCat` morphism represented by
`(ψUp, v, ψDown)`. -/
theorem hCompCanon_congr_right {a a' : V} {M N : e a ⟶ e a} {M' N' : e a' ⟶ e a'}
    (φUp : (⟨e a, e a, M⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩)
    (φDown : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', M'⟩)
    {ψUp₁ ψUp₂ : (⟨e a, e a, N⟩ : OneCell B) ⟶ ⟨e a, e a, 𝟙 (e a)⟩}
    {ψDown₁ ψDown₂ : (⟨e a', e a', 𝟙 (e a')⟩ : OneCell B) ⟶ ⟨e a', e a', N'⟩}
    (v : a ⟶ a')
    (heq : (oneCellToCrossed e Φ).map ψUp₁ ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
        (oneCellToCrossed e Φ).map ψDown₁ =
      (oneCellToCrossed e Φ).map ψUp₂ ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
        (oneCellToCrossed e Φ).map ψDown₂) :
    hCompCanon (Φ := Φ) φUp φDown ψUp₁ ψDown₁ v =
      hCompCanon (Φ := Φ) φUp φDown ψUp₂ ψDown₂ v := by
  let R₁ := CrossedNormalBaseRel Φ.toFunctor
    (fun y : V ↦ (⟨e y, e y, 𝟙 (e y)⟩ : OneCell B)) (fwdEndEquiv e Φ)
    ⟨e a, e a, N⟩ ⟨e a', e a', N'⟩
  let R₂ := CrossedNormalBaseRel Φ.toFunctor
    (fun y : V ↦ (⟨e y, e y, 𝟙 (e y)⟩ : OneCell B)) (fwdEndEquiv e Φ)
    ⟨e a, e a, M ≫ N⟩ ⟨e a', e a', M' ≫ N'⟩
  have hquot : (Quot.mk R₁ (.inr ⟨a, a', ψUp₁, v, ψDown₁⟩) :
      (⟨⟨e a, e a, N⟩⟩ : CrossedNormalCat e Φ) ⟶ ⟨⟨e a', e a', N'⟩⟩) =
      Quot.mk R₁ (.inr ⟨a, a', ψUp₂, v, ψDown₂⟩) := by
    rw [← crossedToNormal_canonical, ← crossedToNormal_canonical, heq]
  have hlift := congrArg (Quot.lift (fun x ↦ Quot.mk R₂ (whiskerRightNormalPre φUp φDown x))
    (fun _ _ r ↦ whiskerRightNormalPre_respects φUp φDown r)) hquot
  have hmap := congrArg (normalToCrossed e Φ).map hlift
  change (normalToCrossed e Φ).map
      (Quot.mk R₂ (whiskerRightNormalPre φUp φDown (.inr ⟨a, a', ψUp₁, v, ψDown₁⟩))) =
    (normalToCrossed e Φ).map
      (Quot.mk R₂ (whiskerRightNormalPre φUp φDown (.inr ⟨a, a', ψUp₂, v, ψDown₂⟩))) at hmap
  dsimp only [whiskerRightNormalPre] at hmap
  rw [normalToCrossed_inr_mk, normalToCrossed_inr_mk] at hmap
  have h1 : TwoCellHom.mk (rfl : e a = e a) (rfl : e a = e a)
      (hCompTwoCell φUp ψUp₁ ≫ unitMulHom (e a)).hom =
      hCompTwoCell φUp ψUp₁ ≫ unitMulHom (e a) := TwoCellHom.ext_mk rfl
  have h2 : TwoCellHom.mk (rfl : e a' = e a') (rfl : e a' = e a')
      (unitMulInv (e a') ≫ hCompTwoCell φDown ψDown₁).hom =
      unitMulInv (e a') ≫ hCompTwoCell φDown ψDown₁ := TwoCellHom.ext_mk rfl
  have h3 : TwoCellHom.mk (rfl : e a = e a) (rfl : e a = e a)
      (hCompTwoCell φUp ψUp₂ ≫ unitMulHom (e a)).hom =
      hCompTwoCell φUp ψUp₂ ≫ unitMulHom (e a) := TwoCellHom.ext_mk rfl
  have h4 : TwoCellHom.mk (rfl : e a' = e a') (rfl : e a' = e a')
      (unitMulInv (e a') ≫ hCompTwoCell φDown ψDown₂).hom =
      unitMulInv (e a') ≫ hCompTwoCell φDown ψDown₂ := TwoCellHom.ext_mk rfl
  rw [h1, h2, h3, h4] at hmap
  exact hmap

omit [Strict B] in
/-- Left frame value on a `OneCell B` morphism. -/
lemma leftFrame_oneCell {M₁ M₂ : OneCell B} (φ : M₁ ⟶ M₂) :
    (crossedSquareCatLeftFrame e Φ).map ((oneCellToCrossed e Φ).map φ) =
      eqToHom (congrArg e.symm φ.hsrc) :=
  congrArg Prod.fst (crossedSquareCatFrameHom_oneCell e φ)

omit [Strict B] in
/-- Left frame value on a `PiTwoGrothendieck Φ` morphism. -/
lemma leftFrame_grothendieck {X Y : PiTwoGrothendieck Φ} (f : X ⟶ Y) :
    (crossedSquareCatLeftFrame e Φ).map ((grothendieckToCrossed e Φ).map f) =
      eqToHom (e.symm_apply_apply X.base) ≫ f.base ≫
        eqToHom (e.symm_apply_apply Y.base).symm :=
  congrArg Prod.fst (crossedSquareCatFrameHom_grothendieck e f)

omit [Strict B] in
/-- Right frame value on a `OneCell B` morphism. -/
lemma rightFrame_oneCell {M₁ M₂ : OneCell B} (φ : M₁ ⟶ M₂) :
    (crossedSquareCatRightFrame e Φ).map ((oneCellToCrossed e Φ).map φ) =
      eqToHom (congrArg e.symm φ.htgt) :=
  congrArg Prod.snd (crossedSquareCatFrameHom_oneCell e φ)

omit [Strict B] in
/-- Right frame value on a `PiTwoGrothendieck Φ` morphism. -/
lemma rightFrame_grothendieck {X Y : PiTwoGrothendieck Φ} (f : X ⟶ Y) :
    (crossedSquareCatRightFrame e Φ).map ((grothendieckToCrossed e Φ).map f) =
      eqToHom (e.symm_apply_apply X.base) ≫ f.base ≫
        eqToHom (e.symm_apply_apply Y.base).symm :=
  congrArg Prod.snd (crossedSquareCatFrameHom_grothendieck e f)

/-- Extract a canonical `.inr` decomposition `(φUp, φDown)` from a `SqCell` whose underlying
morphism in `CrossedSquareCat e Φ` does not lie in `oneCellToCrossed e Φ`. -/
lemma exists_canon_of_not_oneCell {a b a' b' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {M' : e a'.as ⟶ e b'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (hnot : ¬ ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
      (oneCellToCrossed e Φ).map φ = α.val) :
    ∃ (hab : a = b) (ha'b' : a' = b') (_huv : HEq u v)
      (φUp : (⟨e a.as, e a.as, hab ▸ M⟩ : OneCell B) ⟶ ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
      (φDown : (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, ha'b' ▸ M'⟩),
      HEq α.val ((oneCellToCrossed e Φ).map φUp ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1) ≫
        (oneCellToCrossed e Φ).map φDown) := by
  have hcomp1 : ∀ {X Y Z : CrossedSquareCat e Φ} (f : X ⟶ Y) (g : Y ⟶ Z),
      (crossedSquareCatFrameHom e (f ≫ g)).1 =
        (crossedSquareCatFrameHom e f).1 ≫ (crossedSquareCatFrameHom e g).1 :=
    fun f g ↦ (crossedSquareCatLeftFrame e Φ).map_comp f g
  have hcomp2 : ∀ {X Y Z : CrossedSquareCat e Φ} (f : X ⟶ Y) (g : Y ⟶ Z),
      (crossedSquareCatFrameHom e (f ≫ g)).2 =
        (crossedSquareCatFrameHom e f).2 ≫ (crossedSquareCatFrameHom e g).2 :=
    fun f g ↦ (crossedSquareCatRightFrame e Φ).map_comp f g
  rcases crossedSquareCat_cases e α.val with h1 | ⟨d₁, d₂, φUp, g, φDown, hα⟩
  · exact absurd h1 hnot
  · have ha : a = mk d₁ := CrossedProduct.ext (e.injective φUp.hsrc)
    have hb : b = mk d₁ := CrossedProduct.ext (e.injective φUp.htgt)
    have ha' : a' = mk d₂ := CrossedProduct.ext (e.injective φDown.hsrc.symm)
    have hb' : b' = mk d₂ := CrossedProduct.ext (e.injective φDown.htgt.symm)
    subst ha hb ha' hb'
    have hLα : (crossedSquareCatFrameHom e α.val).1 =
        (crossedSquareCatFrameHom e ((oneCellToCrossed e Φ).map φUp)).1 ≫
        (crossedSquareCatFrameHom e
          ((grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom g 1))).1 ≫
        (crossedSquareCatFrameHom e ((oneCellToCrossed e Φ).map φDown)).1 :=
      (congrArg (fun f ↦ (crossedSquareCatFrameHom e f).1) hα).trans
        ((hcomp1 _ _).trans (congrArg (_ ≫ ·) (hcomp1 _ _)))
    have hL := α.hL.symm.trans hLα
    simp [crossedSquareCatFrameHom_oneCell, crossedSquareCatFrameHom_grothendieck,
      PiTwoGrothendieck.mkHom_base] at hL
    have hL' : eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm =
        eqToHom (e.symm_apply_apply d₁) ≫ u ≫ eqToHom (e.symm_apply_apply d₂).symm := by
      have hid : eqToHom (congrArg e.symm φUp.hsrc) ≫
          (eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm) ≫
          eqToHom (congrArg e.symm φDown.hsrc) =
          eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm := by
        rw [show eqToHom (congrArg e.symm φUp.hsrc) = 𝟙 _ from rfl,
          show eqToHom (congrArg e.symm φDown.hsrc) = 𝟙 _ from rfl]
        erw [Category.id_comp, Category.comp_id]
      exact hid.symm.trans hL.symm
    have hg : g = u := eq_of_conj_eqToHom (e.symm_apply_apply d₁) (e.symm_apply_apply d₂) hL'
    have hRα : (crossedSquareCatFrameHom e α.val).2 =
        (crossedSquareCatFrameHom e ((oneCellToCrossed e Φ).map φUp)).2 ≫
        (crossedSquareCatFrameHom e
          ((grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom g 1))).2 ≫
        (crossedSquareCatFrameHom e ((oneCellToCrossed e Φ).map φDown)).2 :=
      (congrArg (fun f ↦ (crossedSquareCatFrameHom e f).2) hα).trans
        ((hcomp2 _ _).trans (congrArg (_ ≫ ·) (hcomp2 _ _)))
    have hR := α.hR.symm.trans hRα
    simp [crossedSquareCatFrameHom_oneCell, crossedSquareCatFrameHom_grothendieck,
      PiTwoGrothendieck.mkHom_base] at hR
    have hR' : eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm =
        eqToHom (e.symm_apply_apply d₁) ≫ v ≫ eqToHom (e.symm_apply_apply d₂).symm := by
      have hid : eqToHom (congrArg e.symm φUp.htgt) ≫
          (eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm) ≫
          eqToHom (congrArg e.symm φDown.htgt) =
          eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm := by
        rw [show eqToHom (congrArg e.symm φUp.htgt) = 𝟙 _ from rfl,
          show eqToHom (congrArg e.symm φDown.htgt) = 𝟙 _ from rfl]
        erw [Category.id_comp, Category.comp_id]
      exact hid.symm.trans hR.symm
    have hv : g = v := eq_of_conj_eqToHom (e.symm_apply_apply d₁) (e.symm_apply_apply d₂) hR'
    subst hg
    exact ⟨rfl, rfl, heq_of_eq hv, φUp, φDown, heq_of_eq hα⟩

/-- Bundled canonical decomposition data for a pair of squares `(α, γ)` not in `OneCell B`. -/
structure CanonPairWitness {a b c a' b' c' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (γ : SqCell (e := e) (Φ := Φ) N v w N') : Type (max u₁ u₂ v₁ v₂ w) where
  /-- Left top endpoint equality. -/
  hab : a = b
  /-- Left bottom endpoint equality. -/
  ha'b' : a' = b'
  /-- Right top endpoint equality. -/
  hbc : b = c
  /-- Right bottom endpoint equality. -/
  hb'c' : b' = c'
  /-- Left-middle vertical morphism agreement. -/
  huv : HEq u v
  /-- Middle-right vertical morphism agreement. -/
  hvw : HEq v w
  /-- Top cap of `α`. -/
  φUp : (⟨e a.as, e a.as, hab ▸ M⟩ : OneCell B) ⟶ ⟨e a.as, e a.as, 𝟙 (e a.as)⟩
  /-- Bottom cap of `α`. -/
  φDown : (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, ha'b' ▸ M'⟩
  /-- Top cap of `γ`. -/
  ψUp : (⟨e b.as, e b.as, hbc ▸ N⟩ : OneCell B) ⟶ ⟨e b.as, e b.as, 𝟙 (e b.as)⟩
  /-- Bottom cap of `γ`. -/
  ψDown : (⟨e b'.as, e b'.as, 𝟙 (e b'.as)⟩ : OneCell B) ⟶ ⟨e b'.as, e b'.as, hb'c' ▸ N'⟩
  /-- Canonical decomposition of `α`. -/
  hαc : HEq α.val ((oneCellToCrossed e Φ).map φUp ≫
    (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1) ≫
    (oneCellToCrossed e Φ).map φDown)
  /-- Canonical decomposition of `γ`. -/
  hγc : HEq γ.val ((oneCellToCrossed e Φ).map ψUp ≫
    (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom v 1) ≫
    (oneCellToCrossed e Φ).map ψDown)

/-- Construct a `CanonPairWitness` whenever `α` does not lie in `OneCell B`. -/
lemma canonPairWitness_of_not_oneCell {a b c a' b' c' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (γ : SqCell (e := e) (Φ := Φ) N v w N')
    (hnot : ¬ ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
      (oneCellToCrossed e Φ).map φ = α.val) :
    Nonempty (CanonPairWitness α γ) := by
  obtain ⟨hab, ha'b', huv, φUp, φDown, hαc⟩ := exists_canon_of_not_oneCell α hnot
  have hnotγ : ¬ ∃ ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩,
      (oneCellToCrossed e Φ).map ψ = γ.val := by
    rintro ⟨ψ, hψ⟩
    have hb : b = b' := CrossedProduct.ext (e.injective ψ.hsrc)
    have ha : a = a' := hab.trans (hb.trans ha'b'.symm)
    have hv : v = eqToHom (congrArg CrossedProduct.as hb) := by
      subst hb
      have hL := γ.hL; rw [← hψ, crossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
      simp only [eqToHom_refl] at hL
      change 𝟙 (e.symm (e b.as)) = eqToHom (e.symm_apply_apply b.as) ≫ v ≫
        eqToHom (e.symm_apply_apply b.as).symm at hL
      exact eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hL.symm
    have hu : u = eqToHom (congrArg CrossedProduct.as ha) := by
      subst hab ha'b' hb; cases huv; exact hv
    exact hnot (oneCellToCrossed_exists_of_leftFrame e α.val
      (congrArg e (congrArg CrossedProduct.as ha))
      (by rw [α.hL, hu]; simp only [eqToHom_trans]; rfl))
  obtain ⟨hbc, hb'c', hvw, ψUp, ψDown, hγc⟩ := exists_canon_of_not_oneCell γ hnotγ
  exact ⟨⟨hab, ha'b', hbc, hb'c', huv, hvw, φUp, φDown, ψUp, ψDown, hαc, hγc⟩⟩

/-- Horizontal composition of `SqCell`s in `CrossedProduct V B e Φ`. -/
noncomputable def hCompCell {a b c a' b' c' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (γ : SqCell (e := e) (Φ := Φ) N v w N') :
    SqCell (e := e) (Φ := Φ) (M ≫ N) u w (M' ≫ N') := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
    (oneCellToCrossed e Φ).map φ = α.val
  have hPα_imp : Pα → ∃ ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩,
      (oneCellToCrossed e Φ).map ψ = γ.val := by
    rintro ⟨φ, hφ⟩
    have hb : b = b' := CrossedProduct.ext (e.injective φ.htgt)
    have hv : v = eqToHom (congrArg CrossedProduct.as hb) := by
      subst hb
      have hR := α.hR; rw [← hφ, crossedSquareCatFrameHom_oneCell] at hR; dsimp only at hR
      simp only [eqToHom_refl] at hR
      change 𝟙 (e.symm (e b.as)) = eqToHom (e.symm_apply_apply b.as) ≫ v ≫
        eqToHom (e.symm_apply_apply b.as).symm at hR
      exact eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hR.symm
    refine oneCellToCrossed_exists_of_leftFrame e γ.val
      (congrArg e (congrArg CrossedProduct.as hb)) ?_
    rw [γ.hL, hv]; simp only [eqToHom_trans]; rfl
  by_cases hα : Pα
  · set φ := Classical.choose hα
    set ψ := Classical.choose (hPα_imp hα)
    refine ⟨(oneCellToCrossed e Φ).map (hCompTwoCell φ ψ), ?_, ?_⟩
    · rw [crossedSquareCatFrameHom_oneCell, ← α.hL, ← Classical.choose_spec hα,
        crossedSquareCatFrameHom_oneCell]
    · rw [crossedSquareCatFrameHom_oneCell, ← γ.hR, ← Classical.choose_spec (hPα_imp hα),
        crossedSquareCatFrameHom_oneCell]
  · obtain ⟨hab, ha'b', hbc, hb'c', huv, hvw, φUp, φDown, ψUp, ψDown, _, _⟩ :=
      Classical.choice (canonPairWitness_of_not_oneCell α γ hα)
    subst hab ha'b' hbc hb'c'; cases huv; cases hvw
    have hcomp1 : ∀ {X Y Z : CrossedSquareCat e Φ} (f : X ⟶ Y) (g : Y ⟶ Z),
        (crossedSquareCatFrameHom e (f ≫ g)).1 =
          (crossedSquareCatFrameHom e f).1 ≫ (crossedSquareCatFrameHom e g).1 :=
      fun f g ↦ (crossedSquareCatLeftFrame e Φ).map_comp f g
    have hcomp2 : ∀ {X Y Z : CrossedSquareCat e Φ} (f : X ⟶ Y) (g : Y ⟶ Z),
        (crossedSquareCatFrameHom e (f ≫ g)).2 =
          (crossedSquareCatFrameHom e f).2 ≫ (crossedSquareCatFrameHom e g).2 :=
      fun f g ↦ (crossedSquareCatRightFrame e Φ).map_comp f g
    refine ⟨hCompCanon φUp φDown ψUp ψDown u, ?_, ?_⟩
    · dsimp only [hCompCanon]
      rw [hcomp1, hcomp1]
      simp only [crossedSquareCatFrameHom_oneCell, crossedSquareCatFrameHom_grothendieck,
        PiTwoGrothendieck.mkHom_base, eqToHom_refl]
      erw [Category.id_comp, Category.comp_id]
    · dsimp only [hCompCanon]
      rw [hcomp2, hcomp2]
      simp only [crossedSquareCatFrameHom_oneCell, crossedSquareCatFrameHom_grothendieck,
        PiTwoGrothendieck.mkHom_base, eqToHom_refl]
      erw [Category.id_comp, Category.comp_id]

/-- Characterization of `(hCompCell α γ).val` whenever both `α` and `γ` lie in `OneCell B`. -/
theorem hCompCell_val_of_oneCell {a b c a' b' c' : CrossedProduct V B e Φ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Φ := Φ) M u v M')
    (γ : SqCell (e := e) (Φ := Φ) N v w N')
    (φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩)
    (ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩)
    (hφ : (oneCellToCrossed e Φ).map φ = α.val)
    (hψ : (oneCellToCrossed e Φ).map ψ = γ.val) :
    (hCompCell α γ).val = (oneCellToCrossed e Φ).map (hCompTwoCell φ ψ) := by
  classical
  dsimp [hCompCell]
  have hα : ∃ φ', (oneCellToCrossed e Φ).map φ' = α.val := ⟨φ, hφ⟩
  rw [dite_eq_left hα]
  have hφ' : Classical.choose hα = φ := (oneCellToCrossed e Φ).map_injective
    ((Classical.choose_spec hα).trans hφ.symm)
  have hψ' : ∀ (hex : ∃ ψ' : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩,
      (oneCellToCrossed e Φ).map ψ' = γ.val), Classical.choose hex = ψ := fun hex ↦
    (oneCellToCrossed e Φ).map_injective ((Classical.choose_spec hex).trans hψ.symm)
  rw [hφ', hψ']

/-- Characterization of `(hCompCell α γ).val` whenever both `α` and `γ` are given in canonical
`.inr` form on equal endpoints `a = b = c`, `a' = b' = c'`, and `u = v = w`. -/
theorem hCompCell_val_of_canon {a a' : CrossedProduct V B e Φ}
    {M N : e a.as ⟶ e a.as} {M' N' : e a'.as ⟶ e a'.as} {u : a.as ⟶ a'.as}
    (α : SqCell (e := e) (Φ := Φ) M u u M')
    (γ : SqCell (e := e) (Φ := Φ) N u u N')
    (φUp : (⟨e a.as, e a.as, M⟩ : OneCell B) ⟶ ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
    (φDown : (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, M'⟩)
    (ψUp : (⟨e a.as, e a.as, N⟩ : OneCell B) ⟶ ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
    (ψDown : (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, N'⟩)
    (hα : α.val = (oneCellToCrossed e Φ).map φUp ≫
      (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1) ≫
      (oneCellToCrossed e Φ).map φDown)
    (hγ : γ.val = (oneCellToCrossed e Φ).map ψUp ≫
      (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom u 1) ≫
      (oneCellToCrossed e Φ).map ψDown) :
    (hCompCell α γ).val = hCompCanon φUp φDown ψUp ψDown u := by
  classical
  let Pα := ∃ φ : (⟨e a.as, e a.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, M'⟩,
    (oneCellToCrossed e Φ).map φ = α.val
  by_cases hP : Pα
  · rcases hP with ⟨φ, hφ⟩
    have ha : a = a' := CrossedProduct.ext (e.injective φ.hsrc)
    subst ha
    have hu : u = 𝟙 a.as := by
      have hL := α.hL; rw [← hφ, crossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
      simp only [eqToHom_refl] at hL
      change 𝟙 (e.symm (e a.as)) = eqToHom (e.symm_apply_apply a.as) ≫ u ≫
        eqToHom (e.symm_apply_apply a.as).symm at hL
      exact eq_id_of_conj_eqToHom (e.symm_apply_apply a.as) hL.symm
    subst hu
    have hLγ : (crossedSquareCatFrameHom e γ.val).1 =
        eqToHom (congrArg e.symm (rfl : e a.as = e a.as)) := by
      rw [γ.hL]; simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl
    rcases oneCellToCrossed_exists_of_leftFrame e γ.val rfl hLγ with ⟨ψ, hψ⟩
    rw [hCompCell_val_of_oneCell α γ φ ψ hφ hψ]
    have hφeq : φUp ≫ φDown = φ := by
      apply (oneCellToCrossed e Φ).map_injective
      simp only [Functor.map_comp, hφ, hα, ← PiTwoGrothendieck.id_eq,
        CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
    have hψeq : ψUp ≫ ψDown = ψ := by
      apply (oneCellToCrossed e Φ).map_injective
      simp only [Functor.map_comp, hψ, hγ, ← PiTwoGrothendieck.id_eq,
        CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
    calc (oneCellToCrossed e Φ).map (hCompTwoCell φ ψ)
        = (oneCellToCrossed e Φ).map (hCompTwoCell (φUp ≫ φDown) (ψUp ≫ ψDown)) := by
            rw [hφeq, hψeq]
      _ = (oneCellToCrossed e Φ).map (hCompTwoCell φUp ψUp ≫ hCompTwoCell φDown ψDown) := by
            rw [hCompTwoCell_comp]
      _ = (oneCellToCrossed e Φ).map ((hCompTwoCell φUp ψUp ≫ unitMulHom (e a.as)) ≫
            (unitMulInv (e a.as) ≫ hCompTwoCell φDown ψDown)) := by
            have hunit : (hCompTwoCell φUp ψUp ≫ unitMulHom (e a.as)) ≫
                (unitMulInv (e a.as) ≫ hCompTwoCell φDown ψDown) =
                hCompTwoCell φUp ψUp ≫ hCompTwoCell φDown ψDown :=
              (Category.assoc _ _ _).trans
                (congrArg (hCompTwoCell φUp ψUp ≫ ·)
                  (((Category.assoc _ _ _).symm).trans
                    ((congrArg (· ≫ hCompTwoCell φDown ψDown) (unitMulHom_comp_inv (e a.as))).trans
                      (Category.id_comp _))))
            exact congrArg (oneCellToCrossed e Φ).map hunit.symm
      _ = hCompCanon φUp φDown ψUp ψDown (𝟙 a.as) := by
            dsimp [hCompCanon]
            rw [← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id]
            have hid : (𝟙 ((grothendieckToCrossed e Φ).obj ⟨a.as, ()⟩) ≫
                (oneCellToCrossed e Φ).map (unitMulInv (e a.as) ≫ hCompTwoCell φDown ψDown)) =
                (oneCellToCrossed e Φ).map (unitMulInv (e a.as) ≫ hCompTwoCell φDown ψDown) :=
              Category.id_comp _
            exact ((oneCellToCrossed e Φ).map_comp _ _).trans
              (congrArg ((oneCellToCrossed e Φ).map
                (hCompTwoCell φUp ψUp ≫ unitMulHom (e a.as)) ≫ ·) hid.symm)
  · dsimp [hCompCell]
    rw [dite_eq_right hP]
    dsimp only
    set w := Classical.choice (canonPairWitness_of_not_oneCell α γ
      (hP : ¬ ∃ φ : (⟨e a.as, e a.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, M'⟩,
        (oneCellToCrossed e Φ).map φ = α.val))
    have huv := w.huv; have hvw := w.hvw
    cases huv; cases hvw
    exact (hCompCanon_congr_left w.ψUp w.ψDown u ((eq_of_heq w.hαc).symm.trans hα)).trans
      (hCompCanon_congr_right φUp φDown u ((eq_of_heq w.hγc).symm.trans hγ))

end Construction

end CrossedProduct

end Papers.arxiv_2310_18673
