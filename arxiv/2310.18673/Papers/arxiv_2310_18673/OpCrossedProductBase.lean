/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.CrossedProduct

/-!
# Carrier and Frame Primitives for the Opindexing Crossed-Product Double Category

Defines the frame extractors on `OpCrossedSquareCat e Ψ`, the object wrapper
`OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$) for a `π₂`-opindexing `Ψ`, its vertical
category structure, the square type `OpCrossedProduct.SqCell`, square constructors, and canonical
normal-form decomposition witnesses for non-globular squares (Section 4 of
Orendain–Maldonado-Herrera, `arXiv:2310.18673`).

## Main declarations

- `opGrothForget`, `opCrossedSquareCatLeftFrame`, `opCrossedSquareCatRightFrame`,
  `opCrossedSquareCatFrameHom`, `oneCellToOpCrossed_exists_of_leftFrame`:
  frame functors and left-frame recognition on `OpCrossedSquareCat e Ψ`.
- `OpCrossedProduct`, `OpCrossedProduct.instCategory`, `OpCrossedProduct.SqCell`:
  carrier types and vertical category structure of $B \rtimes_\Psi B^*$.
- `OpCrossedProduct.ofGlobular2Cell`, `OpCrossedProduct.ofHId`,
  `OpCrossedProduct.vIdCell`, `OpCrossedProduct.vCompCell`:
  square constructors and vertical square composition.
- `OpCrossedProduct.exists_canon_of_not_oneCell`, `OpCrossedProduct.CanonPairWitness`,
  `OpCrossedProduct.canonPairWitness_of_not_oneCell`:
  canonical decomposition extraction for non-globular squares.

## Source correspondence

Formalizes the dual `π₂`-opindexing construction analogous to Section 4
(`\label{sec:internalizationsendindex}`, note at lines 2813–2814) of
`arXiv:2310.18673` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u₁ u₂

section FrameFunctors

/-- Forgetful functor from `PiTwoOpGrothendieck Ψ` to `V`. -/
@[expose, implicit_reducible, simps]
def opGrothForget {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    {e : V ≃ B} (Ψ : PiTwoOpindexing V B e) : PiTwoOpGrothendieck Ψ ⥤ V where
  obj X := X.unop.base.unop
  map f := f.unop.base.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Compatibility of `oneCellSrcFunctor` with `piTwoUnionToOpGrothendieck`. -/
lemma piTwoUnion_src_opComm {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) :
    piTwoUnionToOneCell e ⋙ oneCellSrcFunctor e =
      piTwoUnionToOpGrothendieck Ψ ⋙ opGrothForget Ψ := by
  refine CategoryTheory.Functor.ext (fun a ↦ e.symm_apply_apply a.as) fun a b u ↦ ?_
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases u with ⟨hu, _⟩; dsimp only at hu; subst hu
  simp only [Functor.comp_map, oneCellSrcFunctor_map, piTwoUnionToOpGrothendieck_map,
    opGrothForget_map, PiTwoOpGrothendieck.mkHom_unop]
  change eqToHom (rfl : e.symm (e a) = e.symm (e a)) =
    eqToHom (e.symm_apply_apply a) ≫ eqToHom rfl ≫ eqToHom (e.symm_apply_apply a).symm
  simp

/-- Compatibility of `oneCellTgtFunctor` with `piTwoUnionToOpGrothendieck`. -/
lemma piTwoUnion_tgt_opComm {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) :
    piTwoUnionToOneCell e ⋙ oneCellTgtFunctor e =
      piTwoUnionToOpGrothendieck Ψ ⋙ opGrothForget Ψ := by
  refine CategoryTheory.Functor.ext (fun a ↦ e.symm_apply_apply a.as) fun a b u ↦ ?_
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases u with ⟨hu, _⟩; dsimp only at hu; subst hu
  simp only [Functor.comp_map, oneCellTgtFunctor_map, piTwoUnionToOpGrothendieck_map,
    opGrothForget_map, PiTwoOpGrothendieck.mkHom_unop]
  change eqToHom (rfl : e.symm (e a) = e.symm (e a)) =
    eqToHom (e.symm_apply_apply a) ≫ eqToHom rfl ≫ eqToHom (e.symm_apply_apply a).symm
  simp

/-- Left-source frame functor `L : OpCrossedSquareCat e Ψ ⥤ V`. -/
@[expose]
def opCrossedSquareCatLeftFrame {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) :
    OpCrossedSquareCat e Ψ ⥤ V :=
  OpCrossedSquareCat.pushoutLift e Ψ (oneCellSrcFunctor e) (opGrothForget Ψ)
    (piTwoUnion_src_opComm e Ψ)

/-- Right-target frame functor `R : OpCrossedSquareCat e Ψ ⥤ V`. -/
@[expose]
def opCrossedSquareCatRightFrame {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) :
    OpCrossedSquareCat e Ψ ⥤ V :=
  OpCrossedSquareCat.pushoutLift e Ψ (oneCellTgtFunctor e) (opGrothForget Ψ)
    (piTwoUnion_tgt_opComm e Ψ)

/-- Pair of left and right frame morphisms in `V` for any morphism in
`OpCrossedSquareCat e Ψ`. -/
def opCrossedSquareCatFrameHom {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e}
    {M₁ M₂ : OpCrossedSquareCat e Ψ} (α : M₁ ⟶ M₂) :
    (e.symm M₁.as.as.src ⟶ e.symm M₂.as.as.src) ×
      (e.symm M₁.as.as.tgt ⟶ e.symm M₂.as.as.tgt) :=
  ((opCrossedSquareCatLeftFrame e Ψ).map α, (opCrossedSquareCatRightFrame e Ψ).map α)

/-- First projection of `opCrossedSquareCatFrameHom` equals the left frame functor map. -/
lemma opCrossedSquareCatFrameHom_fst {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e}
    {M₁ M₂ : OpCrossedSquareCat e Ψ} (α : M₁ ⟶ M₂) :
    (opCrossedSquareCatFrameHom e α).1 = (opCrossedSquareCatLeftFrame e Ψ).map α := by rfl

/-- Second projection of `opCrossedSquareCatFrameHom` equals the right frame functor map. -/
lemma opCrossedSquareCatFrameHom_snd {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e}
    {M₁ M₂ : OpCrossedSquareCat e Ψ} (α : M₁ ⟶ M₂) :
    (opCrossedSquareCatFrameHom e α).2 = (opCrossedSquareCatRightFrame e Ψ).map α := by rfl

@[simp]
lemma opCrossedSquareCatFrameHom_comp_fst {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e}
    {M₁ M₂ M₃ : OpCrossedSquareCat e Ψ} (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃) :
    (opCrossedSquareCatFrameHom e (α ≫ β)).1 =
      (opCrossedSquareCatFrameHom e α).1 ≫ (opCrossedSquareCatFrameHom e β).1 :=
  (opCrossedSquareCatLeftFrame e Ψ).map_comp α β

@[simp]
lemma opCrossedSquareCatFrameHom_comp_snd {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e}
    {M₁ M₂ M₃ : OpCrossedSquareCat e Ψ} (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃) :
    (opCrossedSquareCatFrameHom e (α ≫ β)).2 =
      (opCrossedSquareCatFrameHom e α).2 ≫ (opCrossedSquareCatFrameHom e β).2 :=
  (opCrossedSquareCatRightFrame e Ψ).map_comp α β

private lemma functor_congr_heq_op {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y) : HEq (F.map f) (G.map f) := by
  subst h; rfl

@[simp]
lemma opCrossedSquareCatFrameHom_oneCell {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e} {M₁ M₂ : OneCell B}
    (φ : M₁ ⟶ M₂) :
    opCrossedSquareCatFrameHom e ((oneCellToOpCrossed e Ψ).map φ) =
      (eqToHom (congrArg e.symm φ.hsrc), eqToHom (congrArg e.symm φ.htgt)) := by
  have hL := CrossedSpanCat.inl_comp_lift (hgBase := fun _ ↦ rfl)
    (fun X ↦ opGrothendieck_obj_eq X) (oneCellSrcFunctor e) (opGrothForget Ψ)
    (piTwoUnion_src_opComm e Ψ)
  have hR := CrossedSpanCat.inl_comp_lift (hgBase := fun _ ↦ rfl)
    (fun X ↦ opGrothendieck_obj_eq X) (oneCellTgtFunctor e) (opGrothForget Ψ)
    (piTwoUnion_tgt_opComm e Ψ)
  rw [opCrossedSquareCatFrameHom]
  ext
  exacts [eq_of_heq (functor_congr_heq_op hL φ), eq_of_heq (functor_congr_heq_op hR φ)]

@[simp]
lemma opCrossedSquareCatFrameHom_opGrothendieck {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e}
    {X Y : PiTwoOpGrothendieck Ψ} (f : X ⟶ Y) :
    opCrossedSquareCatFrameHom e ((opGrothendieckToOpCrossed e Ψ).map f) =
      (eqToHom (e.symm_apply_apply X.unop.base.unop) ≫ f.unop.base.unop ≫
        eqToHom (e.symm_apply_apply Y.unop.base.unop).symm,
       eqToHom (e.symm_apply_apply X.unop.base.unop) ≫ f.unop.base.unop ≫
        eqToHom (e.symm_apply_apply Y.unop.base.unop).symm) := by
  have hL := CrossedSpanCat.inr_comp_lift (hgBase := fun _ ↦ rfl)
    (fun X ↦ opGrothendieck_obj_eq X) (oneCellSrcFunctor e) (opGrothForget Ψ)
    (piTwoUnion_src_opComm e Ψ)
  have hR := CrossedSpanCat.inr_comp_lift (hgBase := fun _ ↦ rfl)
    (fun X ↦ opGrothendieck_obj_eq X) (oneCellTgtFunctor e) (opGrothForget Ψ)
    (piTwoUnion_tgt_opComm e Ψ)
  rw [opCrossedSquareCatFrameHom]
  ext
  exacts [Functor.congr_hom hL f, Functor.congr_hom hR f]

private lemma eqToHom_mid_eq_id_op {C : Type*} [Category* C] {X Y Z : C}
    (p : X = Y) (q : Y = Z) (r : X = Z) {f : Y ⟶ Y}
    (h : eqToHom p ≫ f ≫ eqToHom q = eqToHom r) : f = 𝟙 Y := by
  subst p q; simpa using h

/-- Every morphism in `OpCrossedSquareCat e Ψ` with trivial left frame lies in the image of
`oneCellToOpCrossed e Ψ`. -/
theorem oneCellToOpCrossed_exists_of_leftFrame {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {Ψ : PiTwoOpindexing V B e} {M₁ M₂ : OneCell B}
    (α : (oneCellToOpCrossed e Ψ).obj M₁ ⟶ (oneCellToOpCrossed e Ψ).obj M₂)
    (hsrc : M₁.src = M₂.src)
    (hL : (opCrossedSquareCatFrameHom e α).1 = eqToHom (congrArg e.symm hsrc)) :
    ∃ φ : M₁ ⟶ M₂, (oneCellToOpCrossed e Ψ).map φ = α := by
  rcases opCrossedSquareCat_cases e α with h1 | ⟨a, b, φUp, f, φDown, hα⟩
  · exact h1
  · let φUp₀ : M₁ ⟶ ⟨e a, e a, 𝟙 (e a)⟩ := φUp
    let φDown₀ : ⟨e b, e b, 𝟙 (e b)⟩ ⟶ M₂ := φDown
    have hα₀ : α = (oneCellToOpCrossed e Ψ).map φUp₀ ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
        (oneCellToOpCrossed e Ψ).map φDown₀ := hα
    have hab : a = b := e.injective (φUp₀.hsrc.symm.trans (hsrc.trans φDown₀.hsrc.symm))
    subst hab
    have hL' : (opCrossedSquareCatFrameHom e ((oneCellToOpCrossed e Ψ).map φUp₀ ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
        (oneCellToOpCrossed e Ψ).map φDown₀)).1 = eqToHom (congrArg e.symm hsrc) := by
      rw [← hα₀, hL]
    simp only [opCrossedSquareCatFrameHom_comp_fst, opCrossedSquareCatFrameHom_oneCell,
      opCrossedSquareCatFrameHom_opGrothendieck, PiTwoOpGrothendieck.mkHom_unop] at hL'
    change eqToHom (congrArg e.symm φUp₀.hsrc) ≫ (eqToHom (e.symm_apply_apply a) ≫ f ≫
      eqToHom (e.symm_apply_apply a).symm) ≫ eqToHom (congrArg e.symm φDown₀.hsrc) =
      eqToHom (congrArg e.symm hsrc) at hL'
    rw [CrossedSpanCat.eqToHom_sandwich] at hL'
    have hf : f = 𝟙 a := eqToHom_mid_eq_id_op _ _ _ hL'
    subst hf
    refine ⟨φUp₀ ≫ φDown₀, ?_⟩
    rw [Functor.map_comp, hα₀, ← PiTwoOpGrothendieck.id_eq, CategoryTheory.Functor.map_id]
    change (oneCellToOpCrossed e Ψ).map φUp₀ ≫ (oneCellToOpCrossed e Ψ).map φDown₀ =
      (oneCellToOpCrossed e Ψ).map φUp₀ ≫
        𝟙 ((oneCellToOpCrossed e Ψ).obj ⟨e a, e a, 𝟙 (e a)⟩) ≫
        (oneCellToOpCrossed e Ψ).map φDown₀
    simp

end FrameFunctors

/-- Object wrapper for the opindexing crossed-product strict double category
`OpCrossedProduct V B e Ψ` ($B \rtimes_\Psi B^*$) associated to a decorated strict 2-category
`(V, B)` along `e : V ≃ B` and a `π₂`-opindexing `Ψ : PiTwoOpindexing V B e`. -/
@[ext, nolint unusedArguments]
structure OpCrossedProduct (V : Type u₁) [Category.{v₁} V]
    (B : Type u₂) [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) : Type u₁ where
  /-- Wrap an object of `V` as an object of `OpCrossedProduct V B e Ψ`. -/
  mk ::
  /-- Underlying object in `V`. -/
  as : V

namespace OpCrossedProduct

@[simp]
lemma mk_as {V : Type u₁} [Category.{v₁} V]
    {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
    {e : V ≃ B} {Ψ : PiTwoOpindexing V B e} (a : OpCrossedProduct V B e Ψ) :
    mk a.as = a := rfl

section Construction

variable {V : Type u₁} [Category.{v₁} V]
  {B : Type u₂} [Bicategory.{w, v₂} B] [Bicategory.Strict B]
  {e : V ≃ B} {Ψ : PiTwoOpindexing V B e}

/-- Vertical category structure on `OpCrossedProduct V B e Ψ`, coinciding with `V`. -/
@[implicit_reducible]
instance instCategory : Category.{v₁} (OpCrossedProduct V B e Ψ) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- Type of squares in `OpCrossedProduct V B e Ψ`: morphisms in `OpCrossedSquareCat e Ψ` whose
left and right frame morphisms in `V` match `u` and `v` after transporting along
`e.symm_apply_apply`. -/
@[ext]
structure SqCell {a b a' b' : OpCrossedProduct V B e Ψ}
    (M : e a.as ⟶ e b.as) (u : a.as ⟶ a'.as) (v : b.as ⟶ b'.as) (M' : e a'.as ⟶ e b'.as) :
    Type (max u₁ u₂ v₁ v₂ w) where
  /-- Underlying morphism in the pushout category `OpCrossedSquareCat e Ψ`. -/
  val : (oneCellToOpCrossed e Ψ).obj ⟨e a.as, e b.as, M⟩ ⟶
    (oneCellToOpCrossed e Ψ).obj ⟨e a'.as, e b'.as, M'⟩
  /-- Left vertical frame compatibility. -/
  hL : (opCrossedSquareCatFrameHom e val).1 =
    eqToHom (e.symm_apply_apply a.as) ≫ u ≫ eqToHom (e.symm_apply_apply a'.as).symm
  /-- Right vertical frame compatibility. -/
  hR : (opCrossedSquareCatFrameHom e val).2 =
    eqToHom (e.symm_apply_apply b.as) ≫ v ≫ eqToHom (e.symm_apply_apply b'.as).symm

/-- Heterogeneous equality of `SqCell`s from boundary equalities and `HEq` of underlying
`OpCrossedSquareCat` morphisms. -/
lemma sqCell_heq {a b a' b' : OpCrossedProduct V B e Ψ}
    {M₁ M₂ : e a.as ⟶ e b.as} {u₁ u₂ : a.as ⟶ a'.as} {v₁ v₂ : b.as ⟶ b'.as}
    {M₁' M₂' : e a'.as ⟶ e b'.as}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α : SqCell (e := e) (Ψ := Ψ) M₁ u₁ v₁ M₁'}
    {β : SqCell (e := e) (Ψ := Ψ) M₂ u₂ v₂ M₂'}
    (hval : HEq α.val β.val) :
    HEq α β := by
  subst hM hu hv hM'
  exact heq_of_eq (SqCell.ext (eq_of_heq hval))

/-- View a globular 2-cell `η : M ⟶ M'` in `B` as a `SqCell` with identity vertical boundaries. -/
def ofGlobular2Cell {a b : OpCrossedProduct V B e Ψ}
    {M M' : e a.as ⟶ e b.as} (η : M ⟶ M') :
    SqCell (e := e) (Ψ := Ψ) M (𝟙 a.as) (𝟙 b.as) M' where
  val := (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom η)
  hL := by simp [opCrossedSquareCatFrameHom_oneCell]; rfl
  hR := by simp [opCrossedSquareCatFrameHom_oneCell]; rfl

/-- View a vertical morphism `u : a.as ⟶ a'.as` in `V` as the horizontal identity square `U_u`. -/
def ofHId {a a' : OpCrossedProduct V B e Ψ} (u : a.as ⟶ a'.as) :
    SqCell (e := e) (Ψ := Ψ) (𝟙 (e a.as)) u u (𝟙 (e a'.as)) where
  val := (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1)
  hL := by simp [opCrossedSquareCatFrameHom_opGrothendieck]; rfl
  hR := by simp [opCrossedSquareCatFrameHom_opGrothendieck]; rfl

/-- Vertical identity square in `OpCrossedProduct V B e Ψ`. -/
def vIdCell {a b : OpCrossedProduct V B e Ψ} (M : e a.as ⟶ e b.as) :
    SqCell (e := e) (Ψ := Ψ) M (𝟙 a.as) (𝟙 b.as) M where
  val := 𝟙 _
  hL := by
    rw [opCrossedSquareCatFrameHom_fst, CategoryTheory.Functor.map_id]; simp; rfl
  hR := by
    rw [opCrossedSquareCatFrameHom_snd, CategoryTheory.Functor.map_id]; simp; rfl

/-- Vertical composition of `SqCell`s in `OpCrossedProduct V B e Ψ`. -/
def vCompCell {a b a' b' a'' b'' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as} {M'' : e a''.as ⟶ e b''.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {u' : a'.as ⟶ a''.as} {v' : b'.as ⟶ b''.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (β : SqCell (e := e) (Ψ := Ψ) M' u' v' M'') :
    SqCell (e := e) (Ψ := Ψ) M (u ≫ u') (v ≫ v') M'' where
  val := α.val ≫ β.val
  hL := by
    have h1 : (opCrossedSquareCatLeftFrame e Ψ).map α.val =
        eqToHom (e.symm_apply_apply a.as) ≫ u ≫ eqToHom (e.symm_apply_apply a'.as).symm :=
      (opCrossedSquareCatFrameHom_fst e α.val).symm.trans α.hL
    have h2 : (opCrossedSquareCatLeftFrame e Ψ).map β.val =
        eqToHom (e.symm_apply_apply a'.as) ≫ u' ≫ eqToHom (e.symm_apply_apply a''.as).symm :=
      (opCrossedSquareCatFrameHom_fst e β.val).symm.trans β.hL
    rw [opCrossedSquareCatFrameHom_fst, (opCrossedSquareCatLeftFrame e Ψ).map_comp, h1, h2]
    change (eqToHom (e.symm_apply_apply a.as) ≫ u ≫ eqToHom (e.symm_apply_apply a'.as).symm) ≫
      (eqToHom (e.symm_apply_apply a'.as) ≫ u' ≫ eqToHom (e.symm_apply_apply a''.as).symm) = _
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  hR := by
    have h1 : (opCrossedSquareCatRightFrame e Ψ).map α.val =
        eqToHom (e.symm_apply_apply b.as) ≫ v ≫ eqToHom (e.symm_apply_apply b'.as).symm :=
      (opCrossedSquareCatFrameHom_snd e α.val).symm.trans α.hR
    have h2 : (opCrossedSquareCatRightFrame e Ψ).map β.val =
        eqToHom (e.symm_apply_apply b'.as) ≫ v' ≫ eqToHom (e.symm_apply_apply b''.as).symm :=
      (opCrossedSquareCatFrameHom_snd e β.val).symm.trans β.hR
    rw [opCrossedSquareCatFrameHom_snd, (opCrossedSquareCatRightFrame e Ψ).map_comp, h1, h2]
    change (eqToHom (e.symm_apply_apply b.as) ≫ v ≫ eqToHom (e.symm_apply_apply b'.as).symm) ≫
      (eqToHom (e.symm_apply_apply b'.as) ≫ v' ≫ eqToHom (e.symm_apply_apply b''.as).symm) = _
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp]
lemma ofGlobular2Cell_val {a b : OpCrossedProduct V B e Ψ}
    {M M' : e a.as ⟶ e b.as} (η : M ⟶ M') :
    (ofGlobular2Cell (e := e) (Ψ := Ψ) η).val =
      (oneCellToOpCrossed e Ψ).map (TwoCellHom.ofHom η) := by rfl

@[simp]
lemma ofHId_val {a a' : OpCrossedProduct V B e Ψ} (u : a.as ⟶ a'.as) :
    (ofHId (e := e) (Ψ := Ψ) u).val =
      (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1) := by rfl

@[simp]
lemma vIdCell_val {a b : OpCrossedProduct V B e Ψ} (M : e a.as ⟶ e b.as) :
    (vIdCell (e := e) (Ψ := Ψ) M).val = 𝟙 _ := by rfl

@[simp]
lemma vCompCell_val {a b a' b' a'' b'' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {M' : e a'.as ⟶ e b'.as} {M'' : e a''.as ⟶ e b''.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {u' : a'.as ⟶ a''.as} {v' : b'.as ⟶ b''.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (β : SqCell (e := e) (Ψ := Ψ) M' u' v' M'') :
    (vCompCell α β).val = α.val ≫ β.val := by rfl

omit [Strict B] in
/-- Left frame value on a `OneCell B` morphism. -/
lemma leftFrame_oneCell {M₁ M₂ : OneCell B} (φ : M₁ ⟶ M₂) :
    (opCrossedSquareCatLeftFrame e Ψ).map ((oneCellToOpCrossed e Ψ).map φ) =
      eqToHom (congrArg e.symm φ.hsrc) :=
  congrArg Prod.fst (opCrossedSquareCatFrameHom_oneCell e φ)

omit [Strict B] in
/-- Left frame value on a `PiTwoOpGrothendieck Ψ` morphism. -/
lemma leftFrame_opGrothendieck {X Y : PiTwoOpGrothendieck Ψ} (f : X ⟶ Y) :
    (opCrossedSquareCatLeftFrame e Ψ).map ((opGrothendieckToOpCrossed e Ψ).map f) =
      eqToHom (e.symm_apply_apply X.unop.base.unop) ≫ f.unop.base.unop ≫
        eqToHom (e.symm_apply_apply Y.unop.base.unop).symm :=
  congrArg Prod.fst (opCrossedSquareCatFrameHom_opGrothendieck e f)

omit [Strict B] in
/-- Right frame value on a `OneCell B` morphism. -/
lemma rightFrame_oneCell {M₁ M₂ : OneCell B} (φ : M₁ ⟶ M₂) :
    (opCrossedSquareCatRightFrame e Ψ).map ((oneCellToOpCrossed e Ψ).map φ) =
      eqToHom (congrArg e.symm φ.htgt) :=
  congrArg Prod.snd (opCrossedSquareCatFrameHom_oneCell e φ)

omit [Strict B] in
/-- Right frame value on a `PiTwoOpGrothendieck Ψ` morphism. -/
lemma rightFrame_opGrothendieck {X Y : PiTwoOpGrothendieck Ψ} (f : X ⟶ Y) :
    (opCrossedSquareCatRightFrame e Ψ).map ((opGrothendieckToOpCrossed e Ψ).map f) =
      eqToHom (e.symm_apply_apply X.unop.base.unop) ≫ f.unop.base.unop ≫
        eqToHom (e.symm_apply_apply Y.unop.base.unop).symm :=
  congrArg Prod.snd (opCrossedSquareCatFrameHom_opGrothendieck e f)

/-- Extract a canonical `.inr` decomposition `(φUp, φDown)` from a `SqCell` whose underlying
morphism in `OpCrossedSquareCat e Ψ` does not lie in `oneCellToOpCrossed e Ψ`. -/
lemma exists_canon_of_not_oneCell {a b a' b' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {M' : e a'.as ⟶ e b'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (hnot : ¬ ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
      (oneCellToOpCrossed e Ψ).map φ = α.val) :
    ∃ (hab : a = b) (ha'b' : a' = b') (_huv : HEq u v)
      (φUp : (⟨e a.as, e a.as, hab ▸ M⟩ : OneCell B) ⟶ ⟨e a.as, e a.as, 𝟙 (e a.as)⟩)
      (φDown : (⟨e a'.as, e a'.as, 𝟙 (e a'.as)⟩ : OneCell B) ⟶ ⟨e a'.as, e a'.as, ha'b' ▸ M'⟩),
      HEq α.val ((oneCellToOpCrossed e Ψ).map φUp ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1) ≫
        (oneCellToOpCrossed e Ψ).map φDown) := by
  rcases opCrossedSquareCat_cases e α.val with h1 | ⟨d₁, d₂, φUp, g, φDown, hα⟩
  · exact absurd h1 hnot
  · let φUp₀ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e d₁, e d₁, 𝟙 (e d₁)⟩ := φUp
    let φDown₀ : (⟨e d₂, e d₂, 𝟙 (e d₂)⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩ := φDown
    have hα₀ : α.val = (oneCellToOpCrossed e Ψ).map φUp₀ ≫
        (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom g 1) ≫
        (oneCellToOpCrossed e Ψ).map φDown₀ := hα
    have ha : a = mk d₁ := OpCrossedProduct.ext (e.injective φUp₀.hsrc)
    have hb : b = mk d₁ := OpCrossedProduct.ext (e.injective φUp₀.htgt)
    have ha' : a' = mk d₂ := OpCrossedProduct.ext (e.injective φDown₀.hsrc.symm)
    have hb' : b' = mk d₂ := OpCrossedProduct.ext (e.injective φDown₀.htgt.symm)
    subst ha hb ha' hb'
    have hLα : (opCrossedSquareCatFrameHom e α.val).1 =
        (opCrossedSquareCatFrameHom e ((oneCellToOpCrossed e Ψ).map φUp₀)).1 ≫
        (opCrossedSquareCatFrameHom e
          ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom g 1))).1 ≫
        (opCrossedSquareCatFrameHom e ((oneCellToOpCrossed e Ψ).map φDown₀)).1 := by
      rw [hα₀, opCrossedSquareCatFrameHom_comp_fst, opCrossedSquareCatFrameHom_comp_fst]
    have hL := α.hL.symm.trans hLα
    simp only [opCrossedSquareCatFrameHom_oneCell, opCrossedSquareCatFrameHom_opGrothendieck,
      PiTwoOpGrothendieck.mkHom_unop] at hL
    have hL' : eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm =
        eqToHom (e.symm_apply_apply d₁) ≫ u ≫ eqToHom (e.symm_apply_apply d₂).symm := by
      have hid : eqToHom (congrArg e.symm φUp₀.hsrc) ≫
          (eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm) ≫
          eqToHom (congrArg e.symm φDown₀.hsrc) =
          eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm := by
        rw [show eqToHom (congrArg e.symm φUp₀.hsrc) = 𝟙 _ from rfl,
          show eqToHom (congrArg e.symm φDown₀.hsrc) = 𝟙 _ from rfl]
        erw [Category.id_comp, Category.comp_id]
      exact hid.symm.trans hL.symm
    have hg : g = u :=
      CrossedProduct.eq_of_conj_eqToHom (e.symm_apply_apply d₁) (e.symm_apply_apply d₂) hL'
    have hRα : (opCrossedSquareCatFrameHom e α.val).2 =
        (opCrossedSquareCatFrameHom e ((oneCellToOpCrossed e Ψ).map φUp₀)).2 ≫
        (opCrossedSquareCatFrameHom e
          ((opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom g 1))).2 ≫
        (opCrossedSquareCatFrameHom e ((oneCellToOpCrossed e Ψ).map φDown₀)).2 := by
      rw [hα₀, opCrossedSquareCatFrameHom_comp_snd, opCrossedSquareCatFrameHom_comp_snd]
    have hR := α.hR.symm.trans hRα
    simp only [opCrossedSquareCatFrameHom_oneCell, opCrossedSquareCatFrameHom_opGrothendieck,
      PiTwoOpGrothendieck.mkHom_unop] at hR
    have hR' : eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm =
        eqToHom (e.symm_apply_apply d₁) ≫ v ≫ eqToHom (e.symm_apply_apply d₂).symm := by
      have hid : eqToHom (congrArg e.symm φUp₀.htgt) ≫
          (eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm) ≫
          eqToHom (congrArg e.symm φDown₀.htgt) =
          eqToHom (e.symm_apply_apply d₁) ≫ g ≫ eqToHom (e.symm_apply_apply d₂).symm := by
        rw [show eqToHom (congrArg e.symm φUp₀.htgt) = 𝟙 _ from rfl,
          show eqToHom (congrArg e.symm φDown₀.htgt) = 𝟙 _ from rfl]
        erw [Category.id_comp, Category.comp_id]
      exact hid.symm.trans hR.symm
    have hv : g = v :=
      CrossedProduct.eq_of_conj_eqToHom (e.symm_apply_apply d₁) (e.symm_apply_apply d₂) hR'
    subst hg
    exact ⟨rfl, rfl, heq_of_eq hv, φUp₀, φDown₀, heq_of_eq hα₀⟩

/-- Bundled canonical decomposition data for a pair of squares `(α, γ)` not in `OneCell B`. -/
structure CanonPairWitness {a b c a' b' c' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (γ : SqCell (e := e) (Ψ := Ψ) N v w N') : Type (max u₁ u₂ v₁ v₂ w) where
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
  hαc : HEq α.val ((oneCellToOpCrossed e Ψ).map φUp ≫
    (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom u 1) ≫
    (oneCellToOpCrossed e Ψ).map φDown)
  /-- Canonical decomposition of `γ`. -/
  hγc : HEq γ.val ((oneCellToOpCrossed e Ψ).map ψUp ≫
    (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom v 1) ≫
    (oneCellToOpCrossed e Ψ).map ψDown)

/-- Construct a `CanonPairWitness` whenever `α` does not lie in `OneCell B`. -/
lemma canonPairWitness_of_not_oneCell {a b c a' b' c' : OpCrossedProduct V B e Ψ}
    {M : e a.as ⟶ e b.as} {N : e b.as ⟶ e c.as}
    {M' : e a'.as ⟶ e b'.as} {N' : e b'.as ⟶ e c'.as}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as} {w : c.as ⟶ c'.as}
    (α : SqCell (e := e) (Ψ := Ψ) M u v M')
    (γ : SqCell (e := e) (Ψ := Ψ) N v w N')
    (hnot : ¬ ∃ φ : (⟨e a.as, e b.as, M⟩ : OneCell B) ⟶ ⟨e a'.as, e b'.as, M'⟩,
      (oneCellToOpCrossed e Ψ).map φ = α.val) :
    Nonempty (CanonPairWitness α γ) := by
  obtain ⟨hab, ha'b', huv, φUp, φDown, hαc⟩ := exists_canon_of_not_oneCell α hnot
  have hnotγ : ¬ ∃ ψ : (⟨e b.as, e c.as, N⟩ : OneCell B) ⟶ ⟨e b'.as, e c'.as, N'⟩,
      (oneCellToOpCrossed e Ψ).map ψ = γ.val := by
    rintro ⟨ψ, hψ⟩
    have hb : b = b' := OpCrossedProduct.ext (e.injective ψ.hsrc)
    have ha : a = a' := hab.trans (hb.trans ha'b'.symm)
    have hv : v = eqToHom (congrArg OpCrossedProduct.as hb) := by
      subst hb
      have hL := γ.hL; rw [← hψ, opCrossedSquareCatFrameHom_oneCell] at hL; dsimp only at hL
      simp only [eqToHom_refl] at hL
      change 𝟙 (e.symm (e b.as)) = eqToHom (e.symm_apply_apply b.as) ≫ v ≫
        eqToHom (e.symm_apply_apply b.as).symm at hL
      exact CrossedProduct.eq_id_of_conj_eqToHom (e.symm_apply_apply b.as) hL.symm
    have hu : u = eqToHom (congrArg OpCrossedProduct.as ha) := by
      subst hab ha'b' hb; cases huv; exact hv
    exact hnot (oneCellToOpCrossed_exists_of_leftFrame e α.val
      (congrArg e (congrArg OpCrossedProduct.as ha))
      (by rw [α.hL, hu]; simp only [eqToHom_trans]; rfl))
  obtain ⟨hbc, hb'c', hvw, ψUp, ψDown, hγc⟩ := exists_canon_of_not_oneCell γ hnotγ
  exact ⟨⟨hab, ha'b', hbc, hb'c', huv, hvw, φUp, φDown, ψUp, ψDown, hαc, hγc⟩⟩

end Construction

end OpCrossedProduct

end Papers.arxiv_2310_18673
