module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "$\gamma$-Chiral is same as
   Chiral", arXiv:2311.12899, https://arxiv.org/abs/2311.12899v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.VerbalConciseness.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Anti-Automorphisms, Word Chirality, Group Chirality, and Weak Chirality

This module establishes the foundational definitions and basic structural API for Shrinit Singh's
"$\gamma$-Chiral is same as Chiral" (`arXiv:2311.12899`), reusing `FreeGroup.evalWord` and
`Group.wordValues`.

## Main declarations

* **Anti-automorphisms (`IsMulAntiAut`, `MulAntiAut`)**:
  - `IsMulAntiAut`, `MulAntiAut`, `instFunLikeMulAntiAut`, `instEquivLikeMulAntiAut`,
    `MulAntiAut.symm`, `MulAntiAut.inv`, `MulAntiAut.transMulAut`, `MulAut.transMulAntiAut`,
    `MulAntiAut.trans`.
  - `mulAntiAutEquivSubtype`, `mulAntiAutEquivMulEquivOp`, `mulAutToMulAntiAut`,
    `mulAntiAutToMulAut`, `mulAutEquivMulAntiAut`, `isMulAntiAut_comp_inv_iff`.
* **Word evaluation and universe invariance**:
  - `exampleWord`, `evalWord_exampleWord`.
  - `wordValues_inv`, `wordValues_eq_wordValues_inv_iff_forall_inv_mem`,
    `wordValues_ne_wordValues_inv_iff_not_forall_inv_mem`,
    `exists_group_wordValues_ne_of_univ`, `exists_group_wordValues_ne_iff_univ`.
* **Word and group chirality / $\gamma$-chirality**:
  - `IsGammaChiralWord`, `IsChiralWord`, `isChiralWord_iff_exists_wordValues_ne`,
    `isChiralWord_iff_isGammaChiralWord_inv`, `isGammaChiralWord_fin_iff_exists_univ`,
    `isChiralWord_fin_iff_exists_univ`.
  - `twistedEvalWord`, `IsGammaChiralGroup`, `IsChiralGroup`,
    `isGammaChiralGroup_iff_wordValues`, `isChiralGroup_iff_exists_wordValues_ne`,
    `isChiralGroup_iff_isGammaChiralGroup_inv`, `wordValues_fin_zero`,
    `isGammaChiralGroup_iff_exists_pos`, `isChiralGroup_iff_exists_pos`.
* **Word fibres and weak $\gamma$-chirality**:
  - `wordFiber`, `twistedWordFiber`, `twistedWordFiber_eq_wordFiber_symm`,
    `twistedWordFiber_inv`, `wordFiber_inv`.
  - `IsWeaklyGammaChiralPair`, `isWeaklyGammaChiralPair_iff_ncard`, `IsWeaklyChiralPair`,
    `isWeaklyChiralPair_iff_ncard`, `IsWeaklyGammaChiralGroup`, `IsWeaklyChiralGroup`,
    `isWeaklyChiralPair_iff_isWeaklyGammaChiralPair_inv`,
    `isWeaklyChiralGroup_iff_isWeaklyGammaChiralGroup_inv`.

## Source correspondence

* `SS_Zerowork.tex`:
  - Introduction (lines 79–80): `exampleWord`, `evalWord_exampleWord`.
  - Introduction (lines 82–83): `IsMulAntiAut`, `MulAntiAut`, `mulAutEquivMulAntiAut`,
    `isMulAntiAut_comp_inv_iff`.
  - Abstract (line 73) & Definition 1(1) (line 89): `IsGammaChiralWord`, `IsChiralWord`,
    `isChiralWord_iff_isGammaChiralWord_inv`.
  - Abstract (line 73) & Definition 1(2) (line 90): `twistedEvalWord`, `IsGammaChiralGroup`,
    `IsChiralGroup`, `isChiralGroup_iff_isGammaChiralGroup_inv`.
  - Weak chirality definition (lines 134–136): `wordFiber`, `twistedWordFiber`,
    `IsWeaklyGammaChiralPair`, `IsWeaklyChiralPair`, `IsWeaklyGammaChiralGroup`,
    `IsWeaklyChiralGroup`.

All statements in this module are proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_12899

universe u v

/-! ### 1. Anti-Automorphisms and the `A(G) ↔ AA(G)` Bijection -/

section AntiAutomorphisms

/-- Predicate asserting that `δ : G → G` is a multiplicative anti-automorphism of a magma `G`:
it is bijective and satisfies `δ (a * b) = δ b * δ a` for all `a, b : G`. -/
def IsMulAntiAut {G : Type*} [Mul G] (δ : G → G) : Prop :=
  Function.Bijective δ ∧ ∀ a b : G, δ (a * b) = δ b * δ a

/-- Definitional unfolding of `IsMulAntiAut`. -/
theorem isMulAntiAut_def {G : Type*} [Mul G] (δ : G → G) :
    IsMulAntiAut δ = (Function.Bijective δ ∧ ∀ a b : G, δ (a * b) = δ b * δ a) :=
  rfl

/-- Characterization of `IsMulAntiAut`. -/
@[simp, grind =]
theorem isMulAntiAut_iff {G : Type*} [Mul G] {δ : G → G} :
    IsMulAntiAut δ ↔ Function.Bijective δ ∧ ∀ a b : G, δ (a * b) = δ b * δ a :=
  Iff.rfl

/-- Bundled multiplicative anti-automorphism of a magma `G`: a bijection `G ≃ G` reversing the
order of multiplication. -/
structure MulAntiAut (G : Type*) [Mul G] extends G ≃ G where
  /-- An anti-automorphism reverses multiplication: `γ (a * b) = γ b * γ a`. -/
  map_mul_rev' : ∀ a b : G, toFun (a * b) = toFun b * toFun a

/-- `EquivLike` instance for `MulAntiAut`. -/
@[macro_inline]
instance instEquivLikeMulAntiAut {G : Type*} [Mul G] : EquivLike (MulAntiAut G) G G where
  coe γ := γ.toFun
  inv γ := γ.invFun
  left_inv γ := γ.left_inv
  right_inv γ := γ.right_inv
  coe_injective' γ₁ γ₂ h₁ _ := by
    cases γ₁
    cases γ₂
    congr
    exact Equiv.coe_fn_injective h₁

/-- `FunLike` instance for `MulAntiAut`. -/
@[macro_inline]
instance instFunLikeMulAntiAut {G : Type*} [Mul G] : FunLike (MulAntiAut G) G G :=
  EquivLike.toFunLike

namespace MulAntiAut

section Magma

variable {G : Type*} [Mul G]

/-- Forgetful map from `MulAntiAut G` to `G ≃ G` is injective. -/
theorem toEquiv_injective : Function.Injective (toEquiv : MulAntiAut G → G ≃ G)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Coercing `γ.toEquiv` to a function agrees with coercing `γ`. -/
@[simp]
theorem coe_toEquiv (γ : MulAntiAut G) : ⇑γ.toEquiv = γ :=
  rfl

/-- Two anti-automorphisms agree iff their underlying equivalences agree. -/
@[simp]
theorem toEquiv_inj {γ₁ γ₂ : MulAntiAut G} : γ₁.toEquiv = γ₂.toEquiv ↔ γ₁ = γ₂ :=
  toEquiv_injective.eq_iff

/-- Two multiplicative anti-automorphisms are equal iff they agree pointwise. -/
@[ext]
theorem ext {γ₁ γ₂ : MulAntiAut G} (h : ∀ x : G, γ₁ x = γ₂ x) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

/-- Coercing `MulAntiAut.mk e he` to a function returns `e`. -/
@[simp]
theorem coe_mk (e : G ≃ G) (he : ∀ a b : G, e (a * b) = e b * e a) :
    (mk e he : G → G) = e :=
  rfl

/-- Every multiplicative anti-automorphism is bijective. -/
protected theorem bijective (γ : MulAntiAut G) : Function.Bijective γ :=
  EquivLike.bijective γ

/-- Every multiplicative anti-automorphism is injective. -/
protected theorem injective (γ : MulAntiAut G) : Function.Injective γ :=
  EquivLike.injective γ

/-- Every multiplicative anti-automorphism is surjective. -/
protected theorem surjective (γ : MulAntiAut G) : Function.Surjective γ :=
  EquivLike.surjective γ

/-- Injectivity equivalence `γ x = γ y ↔ x = y` for a multiplicative anti-automorphism `γ`. -/
theorem apply_eq_iff_eq (γ : MulAntiAut G) {x y : G} : γ x = γ y ↔ x = y :=
  γ.injective.eq_iff

/-- Coercion of a bundled `MulAntiAut G` satisfies `IsMulAntiAut`. -/
protected theorem isMulAntiAut (γ : MulAntiAut G) : IsMulAntiAut (γ : G → G) :=
  ⟨γ.bijective, γ.map_mul_rev'⟩

/-- Every multiplicative anti-automorphism reverses multiplication: `γ (a * b) = γ b * γ a`. -/
@[simp, grind =]
theorem map_mul_rev (γ : MulAntiAut G) (a b : G) : γ (a * b) = γ b * γ a :=
  γ.map_mul_rev' a b

/-- The inverse of a multiplicative anti-automorphism is again a multiplicative
anti-automorphism. -/
def symm (γ : MulAntiAut G) : MulAntiAut G where
  toEquiv := γ.toEquiv.symm
  map_mul_rev' a b := by
    apply γ.injective
    have h (x : G) : γ (γ.toEquiv.symm x) = x := γ.toEquiv.apply_symm_apply x
    change γ (γ.toEquiv.symm (a * b)) = γ (γ.toEquiv.symm b * γ.toEquiv.symm a)
    rw [h, map_mul_rev, h, h]

/-- Taking the inverse of an anti-automorphism twice recovers the original anti-automorphism. -/
@[simp]
theorem symm_symm (γ : MulAntiAut G) : γ.symm.symm = γ :=
  rfl

/-- `γ.symm` is a left inverse to `γ`. -/
@[simp]
theorem symm_apply_apply (γ : MulAntiAut G) (x : G) : γ.symm (γ x) = x :=
  γ.toEquiv.symm_apply_apply x

/-- `γ.symm` is a right inverse to `γ`. -/
@[simp]
theorem apply_symm_apply (γ : MulAntiAut G) (x : G) : γ (γ.symm x) = x :=
  γ.toEquiv.apply_symm_apply x

/-- Equivalence `γ x = y ↔ x = γ.symm y` for a multiplicative anti-automorphism `γ`. -/
theorem apply_eq_iff_eq_symm_apply (γ : MulAntiAut G) {x y : G} : γ x = y ↔ x = γ.symm y :=
  γ.toEquiv.eq_symm_apply.symm

end Magma

section AlgebraicMaps

/-- Every multiplicative anti-automorphism of a `MulOneClass` preserves `1`. -/
@[simp]
theorem map_one {G : Type*} [MulOneClass G] (γ : MulAntiAut G) : γ 1 = 1 := by
  calc
    γ 1 = γ 1 * 1 := (mul_one _).symm
    _ = γ 1 * γ (γ.symm 1) := congrArg (γ 1 * ·) (γ.apply_symm_apply 1).symm
    _ = γ (γ.symm 1 * 1) := (γ.map_mul_rev (γ.symm 1) 1).symm
    _ = 1 := by rw [mul_one, γ.apply_symm_apply]

/-- Every multiplicative anti-automorphism of a `Monoid` commutes with natural-number powers. -/
@[simp]
theorem map_pow {G : Type*} [Monoid G] (γ : MulAntiAut G) (x : G) (n : ℕ) :
    γ (x ^ n) = γ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, γ.map_mul_rev, ih, ← pow_succ']

/-- Every multiplicative anti-automorphism of a `Group` commutes with inversion. -/
@[simp]
theorem map_inv {G : Type*} [Group G] (γ : MulAntiAut G) (x : G) : γ x⁻¹ = (γ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← γ.map_mul_rev, mul_inv_cancel, γ.map_one]

/-- Every multiplicative anti-automorphism of a `Group` commutes with integer powers. -/
@[simp]
theorem map_zpow {G : Type*} [Group G] (γ : MulAntiAut G) (x : G) (n : ℤ) :
    γ (x ^ n) = γ x ^ n := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [zpow_negSucc]

end AlgebraicMaps

section InvAntiAut

/-- The canonical inversion anti-automorphism `x ↦ x⁻¹` on a division monoid `G`. -/
def inv (G : Type*) [DivisionMonoid G] : MulAntiAut G where
  toEquiv := Equiv.inv G
  map_mul_rev' a b := mul_inv_rev a b

/-- Applying `MulAntiAut.inv G` to `x` returns `x⁻¹`. -/
@[simp, grind =]
theorem inv_apply {G : Type*} [DivisionMonoid G] (x : G) : MulAntiAut.inv G x = x⁻¹ :=
  rfl

/-- The inversion anti-automorphism is self-inverse. -/
@[simp]
theorem symm_inv (G : Type*) [DivisionMonoid G] :
    (MulAntiAut.inv G).symm = MulAntiAut.inv G :=
  rfl

end InvAntiAut

section Composition

variable {G : Type*} [Mul G]

/-- Postcomposition of a multiplicative anti-automorphism `γ` by an automorphism `f`, sending
`x ↦ f (γ x)`. -/
def transMulAut (γ : MulAntiAut G) (f : MulAut G) : MulAntiAut G where
  toEquiv := γ.toEquiv.trans f.toEquiv
  map_mul_rev' a b := by
    change f (γ (a * b)) = f (γ b) * f (γ a)
    rw [γ.map_mul_rev, map_mul]

/-- Evaluating `γ.transMulAut f` at `x` returns `f (γ x)`. -/
@[simp, grind =]
theorem transMulAut_apply (γ : MulAntiAut G) (f : MulAut G) (x : G) :
    γ.transMulAut f x = f (γ x) :=
  rfl

/-- Composition of two multiplicative anti-automorphisms `γ₁` and `γ₂`, yielding the
multiplicative automorphism `x ↦ γ₂ (γ₁ x)`. -/
def trans (γ₁ γ₂ : MulAntiAut G) : MulAut G where
  toEquiv := γ₁.toEquiv.trans γ₂.toEquiv
  map_mul' a b := by
    change γ₂ (γ₁ (a * b)) = γ₂ (γ₁ a) * γ₂ (γ₁ b)
    rw [γ₁.map_mul_rev, γ₂.map_mul_rev]

/-- Evaluating `γ₁.trans γ₂` at `x` returns `γ₂ (γ₁ x)`. -/
@[simp, grind =]
theorem trans_apply (γ₁ γ₂ : MulAntiAut G) (x : G) :
    γ₁.trans γ₂ x = γ₂ (γ₁ x) :=
  rfl

end Composition

end MulAntiAut

/-- Every division monoid admits at least the canonical inversion anti-automorphism. -/
instance instInhabitedMulAntiAut (G : Type*) [DivisionMonoid G] : Inhabited (MulAntiAut G) :=
  ⟨MulAntiAut.inv G⟩

/-- Precomposition of a multiplicative anti-automorphism `γ` by an automorphism `f`, sending
`x ↦ γ (f x)`. -/
def MulAut.transMulAntiAut {G : Type*} [Mul G] (f : MulAut G) (γ : MulAntiAut G) :
    MulAntiAut G where
  toEquiv := f.toEquiv.trans γ.toEquiv
  map_mul_rev' a b := by
    change γ (f (a * b)) = γ (f b) * γ (f a)
    rw [map_mul, γ.map_mul_rev]

/-- Evaluating `MulAut.transMulAntiAut f γ` at `x` returns `γ (f x)`. -/
@[simp, grind =]
theorem MulAut.transMulAntiAut_apply {G : Type*} [Mul G] (f : MulAut G) (γ : MulAntiAut G)
    (x : G) :
    MulAut.transMulAntiAut f γ x = γ (f x) :=
  rfl

section Bridges

/-- Bundled anti-automorphisms `MulAntiAut G` are in canonical bijection with the subtype
`{ δ : G → G // IsMulAntiAut δ }`. -/
noncomputable def mulAntiAutEquivSubtype (G : Type*) [Mul G] :
    MulAntiAut G ≃ { δ : G → G // IsMulAntiAut δ } where
  toFun γ := ⟨γ, γ.isMulAntiAut⟩
  invFun δ :=
    { toEquiv := Equiv.ofBijective δ.1 δ.2.1
      map_mul_rev' := δ.2.2 }
  left_inv γ := by ext x; rfl
  right_inv δ := by ext x; rfl

/-- Underlying function of `mulAntiAutEquivSubtype G γ` is `γ`. -/
@[simp]
theorem mulAntiAutEquivSubtype_apply {G : Type*} [Mul G] (γ : MulAntiAut G) :
    (mulAntiAutEquivSubtype G γ).1 = γ :=
  rfl

/-- Evaluating `(mulAntiAutEquivSubtype G).symm δ` at `x` returns `δ.1 x`. -/
@[simp]
theorem mulAntiAutEquivSubtype_symm_apply {G : Type*} [Mul G]
    (δ : { δ : G → G // IsMulAntiAut δ }) (x : G) :
    (mulAntiAutEquivSubtype G).symm δ x = δ.1 x :=
  rfl

/-- Multiplicative anti-automorphisms of `G` are in canonical bijection with multiplicative
isomorphisms `G ≃* Gᵐᵒᵖ`. -/
def mulAntiAutEquivMulEquivOp (G : Type*) [Mul G] : MulAntiAut G ≃ (G ≃* Gᵐᵒᵖ) where
  toFun γ :=
    { toFun := fun x ↦ MulOpposite.op (γ x)
      invFun := fun y ↦ γ.symm y.unop
      left_inv := fun x ↦ γ.symm_apply_apply x
      right_inv := fun y ↦ MulOpposite.unop_injective (γ.apply_symm_apply y.unop)
      map_mul' := fun a b ↦ by
        rw [γ.map_mul_rev, MulOpposite.op_mul] }
  invFun e :=
    { toFun := fun x ↦ (e x).unop
      invFun := fun y ↦ e.symm (MulOpposite.op y)
      left_inv := fun x ↦ e.symm_apply_apply x
      right_inv := fun y ↦ congrArg MulOpposite.unop (e.apply_symm_apply (MulOpposite.op y))
      map_mul_rev' := fun a b ↦ by
        rw [map_mul, MulOpposite.unop_mul] }
  left_inv γ := by ext x; rfl
  right_inv e := by ext x; rfl

/-- Applying `mulAntiAutEquivMulEquivOp G γ` yields `MulOpposite.op (γ x)`. -/
theorem mulAntiAutEquivMulEquivOp_apply {G : Type*} [Mul G] (γ : MulAntiAut G) (x : G) :
    mulAntiAutEquivMulEquivOp G γ x = MulOpposite.op (γ x) :=
  rfl

/-- Unwrapping `(mulAntiAutEquivMulEquivOp G γ x).unop` recovers `γ x`. -/
@[simp]
theorem mulAntiAutEquivMulEquivOp_apply_unop {G : Type*} [Mul G] (γ : MulAntiAut G) (x : G) :
    (mulAntiAutEquivMulEquivOp G γ x).unop = γ x :=
  rfl

/-- Applying `(mulAntiAutEquivMulEquivOp G).symm e` at `x` returns `(e x).unop`. -/
@[simp]
theorem mulAntiAutEquivMulEquivOp_symm_apply {G : Type*} [Mul G] (e : G ≃* Gᵐᵒᵖ) (x : G) :
    ((mulAntiAutEquivMulEquivOp G).symm e) x = (e x).unop :=
  rfl

/-- Sends an automorphism `f : MulAut G` to the anti-automorphism `x ↦ f x⁻¹`. -/
def mulAutToMulAntiAut {G : Type*} [Group G] (f : MulAut G) : MulAntiAut G where
  toEquiv := (Equiv.inv G).trans f.toEquiv
  map_mul_rev' a b := by
    change f (a * b)⁻¹ = f b⁻¹ * f a⁻¹
    rw [mul_inv_rev, map_mul]

/-- Evaluating `mulAutToMulAntiAut f` at `x` returns `f x⁻¹`. -/
@[simp]
theorem mulAutToMulAntiAut_apply {G : Type*} [Group G] (f : MulAut G) (x : G) :
    mulAutToMulAntiAut f x = f x⁻¹ :=
  rfl

/-- Sends an anti-automorphism `γ : MulAntiAut G` to the automorphism `x ↦ γ x⁻¹`. -/
def mulAntiAutToMulAut {G : Type*} [Group G] (γ : MulAntiAut G) : MulAut G where
  toEquiv := (Equiv.inv G).trans γ.toEquiv
  map_mul' a b := by
    change γ (a * b)⁻¹ = γ a⁻¹ * γ b⁻¹
    rw [mul_inv_rev, γ.map_mul_rev]

/-- Evaluating `mulAntiAutToMulAut γ` at `x` returns `γ x⁻¹`. -/
@[simp]
theorem mulAntiAutToMulAut_apply {G : Type*} [Group G] (γ : MulAntiAut G) (x : G) :
    mulAntiAutToMulAut γ x = γ x⁻¹ :=
  rfl

/-- Canonical bijection `MulAut G ≃ MulAntiAut G` sending `f` to `x ↦ f x⁻¹` and `γ` to
`x ↦ γ x⁻¹`. -/
def mulAutEquivMulAntiAut (G : Type*) [Group G] : MulAut G ≃ MulAntiAut G where
  toFun := mulAutToMulAntiAut
  invFun := mulAntiAutToMulAut
  left_inv f := by ext x; simp
  right_inv γ := by ext x; simp

/-- Applying `mulAutEquivMulAntiAut G f` at `x` returns `f x⁻¹`. -/
@[simp, grind =]
theorem mulAutEquivMulAntiAut_apply {G : Type*} [Group G] (f : MulAut G) (x : G) :
    mulAutEquivMulAntiAut G f x = f x⁻¹ :=
  rfl

/-- Applying `(mulAutEquivMulAntiAut G).symm γ` at `x` returns `γ x⁻¹`. -/
@[simp, grind =]
theorem mulAutEquivMulAntiAut_symm_apply {G : Type*} [Group G] (γ : MulAntiAut G) (x : G) :
    (mulAutEquivMulAntiAut G).symm γ x = γ x⁻¹ :=
  rfl

/-- Unbundled correspondence between automorphisms and anti-automorphisms of a group `G`:
`x ↦ f x⁻¹` is a multiplicative anti-automorphism iff `f` is a multiplicative automorphism. -/
theorem isMulAntiAut_comp_inv_iff {G : Type*} [Group G] {f : G → G} :
    IsMulAntiAut (fun x ↦ f x⁻¹) ↔ Function.Bijective f ∧ ∀ a b : G, f (a * b) = f a * f b := by
  rw [isMulAntiAut_iff]
  have hbij : Function.Bijective (fun x : G ↦ f x⁻¹) ↔ Function.Bijective f :=
    (Equiv.inv G).bijective.of_comp_iff f
  rw [hbij]
  refine and_congr_right fun _ ↦ ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · have hab := h b⁻¹ a⁻¹
    rwa [← mul_inv_rev, inv_inv, inv_inv, inv_inv] at hab
  · rw [mul_inv_rev, h]

end Bridges

end AntiAutomorphisms

/-! ### 2. Word Evaluation Example, Verbal Image Inversion, and Universe Invariance -/

section WordValuesAPI

open scoped Pointwise

/-- The concrete three-variable word `x₀ x₂²` in `FreeGroup (Fin 3)` (corresponding to `x₁ x₃²` in
1-based indexing). -/
def exampleWord : FreeGroup (Fin 3) :=
  FreeGroup.of 0 * FreeGroup.of 2 ^ 2

/-- Definitional unfolding of `exampleWord`. -/
theorem exampleWord_def : exampleWord = FreeGroup.of 0 * FreeGroup.of 2 ^ 2 :=
  rfl

/-- Evaluating `exampleWord` at `g : Fin 3 → G` computes `g 0 * g 2 ^ 2`. -/
@[simp]
theorem evalWord_exampleWord {G : Type*} [Group G] (g : Fin 3 → G) :
    FreeGroup.evalWord exampleWord g = g 0 * g 2 ^ 2 := by
  rw [exampleWord_def, FreeGroup.evalWord_mul, FreeGroup.evalWord_of, FreeGroup.evalWord_pow,
    FreeGroup.evalWord_of]

/-- The verbal image of `w⁻¹` in `G` is the pointwise inverse of the verbal image of `w`. -/
theorem wordValues_inv (G : Type*) [Group G] {α : Type*} (w : FreeGroup α) :
    Group.wordValues G w⁻¹ = (Group.wordValues G w)⁻¹ := by
  rw [Group.wordValues_def, Group.wordValues_def, Set.inv_range]
  congr 1
  ext g
  simp

/-- The verbal images of `w` and `w⁻¹` in `G` coincide iff `Group.wordValues G w` is closed
under inversion. -/
theorem wordValues_eq_wordValues_inv_iff_forall_inv_mem {G : Type*} [Group G] {α : Type*}
    {w : FreeGroup α} :
    Group.wordValues G w = Group.wordValues G w⁻¹ ↔
      ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w := by
  rw [wordValues_inv, eq_comm, Set.inv_eq_self_iff_inv_subset]
  simp only [Set.subset_def, Set.mem_inv, Set.forall_inv_mem]

/-- The verbal images of `w` and `w⁻¹` in `G` differ iff `Group.wordValues G w` is not closed
under inversion. -/
theorem wordValues_ne_wordValues_inv_iff_not_forall_inv_mem {G : Type*} [Group G] {α : Type*}
    {w : FreeGroup α} :
    Group.wordValues G w ≠ Group.wordValues G w⁻¹ ↔
      ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w :=
  wordValues_eq_wordValues_inv_iff_forall_inv_mem.not

private theorem exists_group_wordValues_not_subset_of_univ {α : Type u}
    {w₁ w₂ : FreeGroup α} (G : Type v) [Group G]
    (h : ¬ Group.wordValues G w₁ ⊆ Group.wordValues G w₂) :
    ∃ (Q : Type u) (_ : Group Q), ¬ Group.wordValues Q w₁ ⊆ Group.wordValues Q w₂ := by
  rw [Set.not_subset] at h
  obtain ⟨x, ⟨g, rfl⟩, hx⟩ := h
  let φ : FreeGroup α →* G := FreeGroup.lift g
  let Q := FreeGroup α ⧸ φ.ker
  let ι : Q →* G := QuotientGroup.kerLift φ
  let h₀ : α → Q := fun a ↦ QuotientGroup.mk (FreeGroup.of a)
  have hcomp : ι ∘ h₀ = g := funext fun a ↦ by
    change QuotientGroup.kerLift φ (QuotientGroup.mk (FreeGroup.of a)) = g a
    rw [QuotientGroup.kerLift_mk]
    exact FreeGroup.lift_apply_of
  refine ⟨Q, inferInstance, fun hsub ↦ hx ?_⟩
  have hmem : FreeGroup.evalWord w₁ h₀ ∈ Group.wordValues Q w₂ := hsub ⟨h₀, rfl⟩
  obtain ⟨h', hh'⟩ := hmem
  refine ⟨ι ∘ h', ?_⟩
  rw [← FreeGroup.map_evalWord, hh', FreeGroup.map_evalWord, hcomp]

/-- If `w₁, w₂ : FreeGroup α` (`α : Type u`) have distinct verbal images in some group in
`Type v`, then they already have distinct verbal images in a quotient of `FreeGroup α` in
`Type u`. -/
theorem exists_group_wordValues_ne_of_univ {α : Type u} {w₁ w₂ : FreeGroup α}
    (h : ∃ (G : Type v) (_ : Group G), Group.wordValues G w₁ ≠ Group.wordValues G w₂) :
    ∃ (Q : Type u) (_ : Group Q), Group.wordValues Q w₁ ≠ Group.wordValues Q w₂ := by
  obtain ⟨G, _, hne⟩ := h
  by_cases h12 : Group.wordValues G w₁ ⊆ Group.wordValues G w₂
  · have h21 : ¬ Group.wordValues G w₂ ⊆ Group.wordValues G w₁ :=
      fun h21 ↦ hne (Set.Subset.antisymm h12 h21)
    obtain ⟨Q, _, hQ⟩ := exists_group_wordValues_not_subset_of_univ G h21
    exact ⟨Q, inferInstance, fun heq ↦ hQ heq.symm.subset⟩
  · obtain ⟨Q, _, hQ⟩ := exists_group_wordValues_not_subset_of_univ G h12
    exact ⟨Q, inferInstance, fun heq ↦ hQ heq.subset⟩

/-- For words in `FreeGroup (Fin d)`, existence of a separating group with distinct verbal images
is independent of the universe level `v`. -/
theorem exists_group_wordValues_ne_iff_univ {d : ℕ} (w₁ w₂ : FreeGroup (Fin d)) :
    (∃ (G : Type) (_ : Group G), Group.wordValues G w₁ ≠ Group.wordValues G w₂) ↔
      (∃ (G : Type v) (_ : Group G), Group.wordValues G w₁ ≠ Group.wordValues G w₂) := by
  constructor
  · rintro ⟨G, _, hne⟩
    refine ⟨ULift.{v, 0} G, inferInstance, fun heq ↦ hne ?_⟩
    have h₁ := MulEquiv.image_wordValues (MulEquiv.ulift : ULift.{v, 0} G ≃* G) w₁
    have h₂ := MulEquiv.image_wordValues (MulEquiv.ulift : ULift.{v, 0} G ≃* G) w₂
    rw [← h₁, ← h₂, heq]
  · exact exists_group_wordValues_ne_of_univ.{0, v}

end WordValuesAPI

/-! ### 3. Word Chirality and `γ`-Chirality -/

section WordChirality

/-- A word `w : FreeGroup α` is `γ`-chiral (for `γ : MulAntiAut (FreeGroup α)`) if there exists
a group `G` in which `w` and `γ w` have distinct verbal images. -/
def IsGammaChiralWord {α : Type u} (γ : MulAntiAut (FreeGroup α)) (w : FreeGroup α) : Prop :=
  ∃ (G : Type u) (_ : Group G), Group.wordValues G w ≠ Group.wordValues G (γ w)

/-- Definitional unfolding of `IsGammaChiralWord`. -/
theorem isGammaChiralWord_def {α : Type u} (γ : MulAntiAut (FreeGroup α)) (w : FreeGroup α) :
    IsGammaChiralWord γ w =
      (∃ (G : Type u) (_ : Group G), Group.wordValues G w ≠ Group.wordValues G (γ w)) :=
  rfl

/-- Characterization of `IsGammaChiralWord`. -/
@[simp, grind =]
theorem isGammaChiralWord_iff {α : Type u} {γ : MulAntiAut (FreeGroup α)} {w : FreeGroup α} :
    IsGammaChiralWord γ w ↔
      ∃ (G : Type u) (_ : Group G), Group.wordValues G w ≠ Group.wordValues G (γ w) :=
  Iff.rfl

/-- For finitely indexed words `w : FreeGroup (Fin d)`, `γ`-chirality is equivalent to existence
of a separating group in any universe `Type v`. -/
theorem isGammaChiralWord_fin_iff_exists_univ {d : ℕ}
    (γ : MulAntiAut (FreeGroup (Fin d))) (w : FreeGroup (Fin d)) :
    IsGammaChiralWord γ w ↔
      ∃ (G : Type v) (_ : Group G), Group.wordValues G w ≠ Group.wordValues G (γ w) :=
  exists_group_wordValues_ne_iff_univ.{v} w (γ w)

/-- A word `w : FreeGroup α` is chiral if there exists a group `G` whose verbal image
`Group.wordValues G w` is not closed under inversion. -/
def IsChiralWord {α : Type u} (w : FreeGroup α) : Prop :=
  ∃ (G : Type u) (_ : Group G), ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w

/-- Definitional unfolding of `IsChiralWord`. -/
theorem isChiralWord_def {α : Type u} (w : FreeGroup α) :
    IsChiralWord w =
      (∃ (G : Type u) (_ : Group G), ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w) :=
  rfl

/-- Characterization of `IsChiralWord`. -/
@[simp, grind =]
theorem isChiralWord_iff {α : Type u} {w : FreeGroup α} :
    IsChiralWord w ↔
      ∃ (G : Type u) (_ : Group G), ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w :=
  Iff.rfl

/-- A word `w` is chiral iff there exists a group `G` in which `w` and `w⁻¹` have distinct
verbal images. -/
theorem isChiralWord_iff_exists_wordValues_ne {α : Type u} {w : FreeGroup α} :
    IsChiralWord w ↔
      ∃ (G : Type u) (_ : Group G), Group.wordValues G w ≠ Group.wordValues G w⁻¹ := by
  simp only [isChiralWord_iff, wordValues_ne_wordValues_inv_iff_not_forall_inv_mem]

/-- Chirality of a word `w` is the special case of `γ`-chirality for the inversion
anti-automorphism `MulAntiAut.inv (FreeGroup α)`. -/
theorem isChiralWord_iff_isGammaChiralWord_inv {α : Type u} {w : FreeGroup α} :
    IsChiralWord w ↔ IsGammaChiralWord (MulAntiAut.inv (FreeGroup α)) w := by
  rw [isChiralWord_iff_exists_wordValues_ne, isGammaChiralWord_iff, MulAntiAut.inv_apply]

/-- For finitely indexed words `w : FreeGroup (Fin d)`, chirality is equivalent to existence of
a witnessing group in any universe `Type v`. -/
theorem isChiralWord_fin_iff_exists_univ {d : ℕ} (w : FreeGroup (Fin d)) :
    IsChiralWord w ↔
      ∃ (G : Type v) (_ : Group G), ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w := by
  rw [isChiralWord_iff_exists_wordValues_ne, exists_group_wordValues_ne_iff_univ.{v} w w⁻¹]
  simp only [wordValues_ne_wordValues_inv_iff_not_forall_inv_mem]

end WordChirality

/-! ### 4. Twisted Word Map, Group Chirality, and Group `γ`-Chirality -/

section GroupChirality

/-- The `γ`-twisted word evaluation map `w_γ : (α → G) → G` sending `g ↦ γ (FreeGroup.evalWord w g)`
for an anti-automorphism `γ : MulAntiAut G`. -/
def twistedEvalWord {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G) (w : FreeGroup α)
    (g : α → G) : G :=
  γ (FreeGroup.evalWord w g)

/-- Definitional unfolding of `twistedEvalWord`. -/
theorem twistedEvalWord_def {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) :
    twistedEvalWord γ w = fun g ↦ γ (FreeGroup.evalWord w g) :=
  rfl

/-- Applying `twistedEvalWord γ w` at `g : α → G` evaluates `γ (FreeGroup.evalWord w g)`. -/
@[simp, grind =]
theorem twistedEvalWord_apply {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) (g : α → G) :
    twistedEvalWord γ w g = γ (FreeGroup.evalWord w g) :=
  rfl

/-- For the inversion anti-automorphism, `twistedEvalWord (MulAntiAut.inv G) w g` equals
`(FreeGroup.evalWord w g)⁻¹`. -/
theorem twistedEvalWord_inv {G : Type*} [Group G] {α : Type*} (w : FreeGroup α) (g : α → G) :
    twistedEvalWord (MulAntiAut.inv G) w g = (FreeGroup.evalWord w g)⁻¹ :=
  rfl

/-- `twistedEvalWord (MulAntiAut.inv G) w g` equals `FreeGroup.evalWord w⁻¹ g`. -/
theorem twistedEvalWord_inv_eq_evalWord_inv {G : Type*} [Group G] {α : Type*}
    (w : FreeGroup α) (g : α → G) :
    twistedEvalWord (MulAntiAut.inv G) w g = FreeGroup.evalWord w⁻¹ g := by
  rw [twistedEvalWord_inv, FreeGroup.evalWord_inv]

/-- The image of `twistedEvalWord γ w` equals `γ '' Group.wordValues G w`. -/
theorem range_twistedEvalWord {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) :
    Set.range (twistedEvalWord γ w) = γ '' Group.wordValues G w := by
  rw [Group.wordValues_def, ← Set.range_comp]
  rfl

/-- A group `G` is `γ`-chiral (with respect to `γ : MulAntiAut G`) if there exist `d : ℕ` and
a word `w : FreeGroup (Fin d)` such that `FreeGroup.evalWord w` and `twistedEvalWord γ w` have
distinct ranges on `Fin d → G`. -/
def IsGammaChiralGroup {G : Type*} [Group G] (γ : MulAntiAut G) : Prop :=
  ∃ (d : ℕ) (w : FreeGroup (Fin d)),
    Set.range (FreeGroup.evalWord w : (Fin d → G) → G) ≠ Set.range (twistedEvalWord γ w)

/-- Definitional unfolding of `IsGammaChiralGroup`. -/
theorem isGammaChiralGroup_def {G : Type*} [Group G] (γ : MulAntiAut G) :
    IsGammaChiralGroup γ =
      (∃ (d : ℕ) (w : FreeGroup (Fin d)),
        Set.range (FreeGroup.evalWord w : (Fin d → G) → G) ≠ Set.range (twistedEvalWord γ w)) :=
  rfl

/-- Characterization of `IsGammaChiralGroup`. -/
@[simp, grind =]
theorem isGammaChiralGroup_iff {G : Type*} [Group G] {γ : MulAntiAut G} :
    IsGammaChiralGroup γ ↔
      ∃ (d : ℕ) (w : FreeGroup (Fin d)),
        Set.range (FreeGroup.evalWord w : (Fin d → G) → G) ≠ Set.range (twistedEvalWord γ w) :=
  Iff.rfl

/-- A group `G` is `γ`-chiral iff there exist `d : ℕ` and `w : FreeGroup (Fin d)` such that
`Group.wordValues G w ≠ γ '' Group.wordValues G w`. -/
theorem isGammaChiralGroup_iff_wordValues {G : Type*} [Group G] {γ : MulAntiAut G} :
    IsGammaChiralGroup γ ↔
      ∃ (d : ℕ) (w : FreeGroup (Fin d)), Group.wordValues G w ≠ γ '' Group.wordValues G w := by
  simp only [isGammaChiralGroup_iff, Group.wordValues_def, range_twistedEvalWord]

/-- A group `G` is chiral if there exist `d : ℕ` and a word `w : FreeGroup (Fin d)` whose verbal
image `Group.wordValues G w` is not closed under inversion. -/
def IsChiralGroup (G : Type*) [Group G] : Prop :=
  ∃ (d : ℕ) (w : FreeGroup (Fin d)), ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w

/-- Definitional unfolding of `IsChiralGroup`. -/
theorem isChiralGroup_def (G : Type*) [Group G] :
    IsChiralGroup G =
      (∃ (d : ℕ) (w : FreeGroup (Fin d)),
        ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w) :=
  rfl

/-- Characterization of `IsChiralGroup`. -/
@[simp, grind =]
theorem isChiralGroup_iff {G : Type*} [Group G] :
    IsChiralGroup G ↔
      ∃ (d : ℕ) (w : FreeGroup (Fin d)),
        ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w :=
  Iff.rfl

/-- A group `G` is chiral iff there exist `d : ℕ` and `w : FreeGroup (Fin d)` with
`Group.wordValues G w ≠ Group.wordValues G w⁻¹`. -/
theorem isChiralGroup_iff_exists_wordValues_ne (G : Type*) [Group G] :
    IsChiralGroup G ↔
      ∃ (d : ℕ) (w : FreeGroup (Fin d)), Group.wordValues G w ≠ Group.wordValues G w⁻¹ := by
  simp only [isChiralGroup_iff, wordValues_ne_wordValues_inv_iff_not_forall_inv_mem]

/-- Chirality of a group `G` is the special case of `γ`-chirality for the inversion
anti-automorphism `MulAntiAut.inv G`. -/
theorem isChiralGroup_iff_isGammaChiralGroup_inv (G : Type*) [Group G] :
    IsChiralGroup G ↔ IsGammaChiralGroup (MulAntiAut.inv G) := by
  rw [isChiralGroup_iff_exists_wordValues_ne, isGammaChiralGroup_iff_wordValues]
  have himg (d : ℕ) (w : FreeGroup (Fin d)) :
      (MulAntiAut.inv G : G → G) '' Group.wordValues G w = Group.wordValues G w⁻¹ := by
    open scoped Pointwise in
    rw [wordValues_inv, ← Set.image_inv_eq_inv]
    exact Set.image_congr fun x _ ↦ MulAntiAut.inv_apply x
  simp only [himg]

/-- Every word on the empty alphabet `Fin 0` has verbal image `{1}` in any group `G`. -/
theorem wordValues_fin_zero (G : Type*) [Group G] (w : FreeGroup (Fin 0)) :
    Group.wordValues G w = {1} := by
  ext x
  simp only [Group.mem_wordValues_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    have hg : g = fun _ ↦ 1 := funext fun i ↦ i.elim0
    have htriv : FreeGroup.lift (fun _ : Fin 0 ↦ (1 : G)) = 1 := by
      ext a
      exact a.elim0
    rw [hg, FreeGroup.evalWord_def, DFunLike.congr_fun htriv w]
    rfl
  · rintro rfl
    exact Group.one_mem_wordValues G w

/-- A group `G` is `γ`-chiral iff it admits a witnessing word on a strictly positive number of
variables `d > 0`. -/
theorem isGammaChiralGroup_iff_exists_pos {G : Type*} [Group G] (γ : MulAntiAut G) :
    IsGammaChiralGroup γ ↔
      ∃ d > 0, ∃ w : FreeGroup (Fin d),
        Set.range (FreeGroup.evalWord w : (Fin d → G) → G) ≠ Set.range (twistedEvalWord γ w) := by
  constructor
  · rintro ⟨d, w, hne⟩
    cases d with
    | zero =>
      exfalso
      apply hne
      rw [← Group.wordValues_def, range_twistedEvalWord, wordValues_fin_zero G w]
      simp [MulAntiAut.map_one]
    | succ k =>
      exact ⟨k + 1, Nat.succ_pos k, w, hne⟩
  · rintro ⟨d, _, w, hne⟩
    exact ⟨d, w, hne⟩

/-- A group `G` is chiral iff it admits a witnessing word on a strictly positive number of
variables `d > 0`. -/
theorem isChiralGroup_iff_exists_pos (G : Type*) [Group G] :
    IsChiralGroup G ↔
      ∃ d > 0, ∃ w : FreeGroup (Fin d),
        ¬ ∀ x ∈ Group.wordValues G w, x⁻¹ ∈ Group.wordValues G w := by
  constructor
  · rintro ⟨d, w, hnot⟩
    cases d with
    | zero =>
      exfalso
      apply hnot
      rw [wordValues_fin_zero G w]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, inv_one]
      exact Set.mem_singleton 1
    | succ k =>
      exact ⟨k + 1, Nat.succ_pos k, w, hnot⟩
  · rintro ⟨d, _, w, hnot⟩
    exact ⟨d, w, hnot⟩

end GroupChirality

/-! ### 5. Word Fibres and Weak `γ`-Chirality -/

section WeakChirality

/-- The fibre of `g : G` under the word map `FreeGroup.evalWord w : (α → G) → G`. -/
def wordFiber {G : Type*} [Group G] {α : Type*} (w : FreeGroup α) (g : G) : Set (α → G) :=
  FreeGroup.evalWord w ⁻¹' {g}

/-- Definitional unfolding of `wordFiber`. -/
theorem wordFiber_def {G : Type*} [Group G] {α : Type*} (w : FreeGroup α) (g : G) :
    wordFiber w g = FreeGroup.evalWord w ⁻¹' {g} :=
  rfl

/-- Membership characterization for `wordFiber`. -/
@[simp, grind =]
theorem mem_wordFiber_iff {G : Type*} [Group G] {α : Type*} {w : FreeGroup α} {g : G}
    {x : α → G} :
    x ∈ wordFiber w g ↔ FreeGroup.evalWord w x = g :=
  Iff.rfl

/-- The fibre of `g : G` under the `γ`-twisted word map `twistedEvalWord γ w : (α → G) → G`. -/
def twistedWordFiber {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G) (w : FreeGroup α)
    (g : G) : Set (α → G) :=
  twistedEvalWord γ w ⁻¹' {g}

/-- Definitional unfolding of `twistedWordFiber`. -/
theorem twistedWordFiber_def {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) (g : G) :
    twistedWordFiber γ w g = twistedEvalWord γ w ⁻¹' {g} :=
  rfl

/-- Membership characterization for `twistedWordFiber`. -/
@[simp, grind =]
theorem mem_twistedWordFiber_iff {G : Type*} [Group G] {α : Type*} {γ : MulAntiAut G}
    {w : FreeGroup α} {g : G} {x : α → G} :
    x ∈ twistedWordFiber γ w g ↔ twistedEvalWord γ w x = g :=
  Iff.rfl

/-- The `γ`-twisted word fibre at `g` equals the untwisted word fibre at `γ.symm g`. -/
theorem twistedWordFiber_eq_wordFiber_symm {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) (g : G) :
    twistedWordFiber γ w g = wordFiber w (γ.symm g) := by
  ext x
  simp only [mem_twistedWordFiber_iff, twistedEvalWord_apply, mem_wordFiber_iff]
  exact γ.apply_eq_iff_eq_symm_apply

/-- For the inversion anti-automorphism, the twisted word fibre at `g` equals the untwisted
word fibre at `g⁻¹`. -/
@[simp]
theorem twistedWordFiber_inv {G : Type*} [Group G] {α : Type*} (w : FreeGroup α) (g : G) :
    twistedWordFiber (MulAntiAut.inv G) w g = wordFiber w g⁻¹ := by
  rw [twistedWordFiber_eq_wordFiber_symm, MulAntiAut.symm_inv, MulAntiAut.inv_apply]

/-- The word fibre of `w⁻¹` at `g` equals the word fibre of `w` at `g⁻¹`. -/
@[simp]
theorem wordFiber_inv {G : Type*} [Group G] {α : Type*} (w : FreeGroup α) (g : G) :
    wordFiber w⁻¹ g = wordFiber w g⁻¹ := by
  ext x
  simp [inv_eq_iff_eq_inv]

/-- A pair `(G, w)` of a finite group `G` and a word `w : FreeGroup (Fin d)` is weakly
`γ`-chiral (for `γ : MulAntiAut G`) if some element `g : G` has distinct fibre cardinalities
under `FreeGroup.evalWord w` and `twistedEvalWord γ w`. -/
def IsWeaklyGammaChiralPair {G : Type*} [Group G] [Finite G] {d : ℕ}
    (γ : MulAntiAut G) (w : FreeGroup (Fin d)) : Prop :=
  ∃ g : G,
    (Set.toFinite (wordFiber w g)).toFinset.card ≠
      (Set.toFinite (twistedWordFiber γ w g)).toFinset.card

/-- Definitional unfolding of `IsWeaklyGammaChiralPair`. -/
theorem isWeaklyGammaChiralPair_def {G : Type*} [Group G] [Finite G] {d : ℕ}
    (γ : MulAntiAut G) (w : FreeGroup (Fin d)) :
    IsWeaklyGammaChiralPair γ w =
      (∃ g : G,
        (Set.toFinite (wordFiber w g)).toFinset.card ≠
          (Set.toFinite (twistedWordFiber γ w g)).toFinset.card) :=
  rfl

/-- Characterization of `IsWeaklyGammaChiralPair`. -/
@[simp, grind =]
theorem isWeaklyGammaChiralPair_iff {G : Type*} [Group G] [Finite G] {d : ℕ}
    {γ : MulAntiAut G} {w : FreeGroup (Fin d)} :
    IsWeaklyGammaChiralPair γ w ↔
      ∃ g : G,
        (Set.toFinite (wordFiber w g)).toFinset.card ≠
          (Set.toFinite (twistedWordFiber γ w g)).toFinset.card :=
  Iff.rfl

/-- Characterization of `IsWeaklyGammaChiralPair` in terms of `Set.ncard`. -/
theorem isWeaklyGammaChiralPair_iff_ncard {G : Type*} [Group G] [Finite G] {d : ℕ}
    {γ : MulAntiAut G} {w : FreeGroup (Fin d)} :
    IsWeaklyGammaChiralPair γ w ↔
      ∃ g : G, (wordFiber w g).ncard ≠ (twistedWordFiber γ w g).ncard := by
  refine exists_congr fun g ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- A pair `(G, w)` of a finite group `G` and a word `w : FreeGroup (Fin d)` is weakly chiral if
some element `g : G` has distinct fibre cardinalities at `g` and `g⁻¹` under `w`. -/
def IsWeaklyChiralPair (G : Type*) [Group G] [Finite G] {d : ℕ}
    (w : FreeGroup (Fin d)) : Prop :=
  ∃ g : G,
    (Set.toFinite (wordFiber w g)).toFinset.card ≠
      (Set.toFinite (wordFiber w g⁻¹)).toFinset.card

/-- Definitional unfolding of `IsWeaklyChiralPair`. -/
theorem isWeaklyChiralPair_def (G : Type*) [Group G] [Finite G] {d : ℕ}
    (w : FreeGroup (Fin d)) :
    IsWeaklyChiralPair G w =
      (∃ g : G,
        (Set.toFinite (wordFiber w g)).toFinset.card ≠
          (Set.toFinite (wordFiber w g⁻¹)).toFinset.card) :=
  rfl

/-- Characterization of `IsWeaklyChiralPair`. -/
@[simp, grind =]
theorem isWeaklyChiralPair_iff {G : Type*} [Group G] [Finite G] {d : ℕ}
    {w : FreeGroup (Fin d)} :
    IsWeaklyChiralPair G w ↔
      ∃ g : G,
        (Set.toFinite (wordFiber w g)).toFinset.card ≠
          (Set.toFinite (wordFiber w g⁻¹)).toFinset.card :=
  Iff.rfl

/-- Characterization of `IsWeaklyChiralPair` in terms of `Set.ncard`. -/
theorem isWeaklyChiralPair_iff_ncard {G : Type*} [Group G] [Finite G] {d : ℕ}
    {w : FreeGroup (Fin d)} :
    IsWeaklyChiralPair G w ↔ ∃ g : G, (wordFiber w g).ncard ≠ (wordFiber w g⁻¹).ncard := by
  refine exists_congr fun g ↦ ?_
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- A finite group `G` is weakly `γ`-chiral (for `γ : MulAntiAut G`) if there exist `d : ℕ` and
`w : FreeGroup (Fin d)` such that `(G, w)` is weakly `γ`-chiral. -/
def IsWeaklyGammaChiralGroup {G : Type*} [Group G] [Finite G] (γ : MulAntiAut G) : Prop :=
  ∃ (d : ℕ) (w : FreeGroup (Fin d)), IsWeaklyGammaChiralPair γ w

/-- Definitional unfolding of `IsWeaklyGammaChiralGroup`. -/
theorem isWeaklyGammaChiralGroup_def {G : Type*} [Group G] [Finite G] (γ : MulAntiAut G) :
    IsWeaklyGammaChiralGroup γ = (∃ (d : ℕ) (w : FreeGroup (Fin d)), IsWeaklyGammaChiralPair γ w) :=
  rfl

/-- Characterization of `IsWeaklyGammaChiralGroup`. -/
@[simp, grind =]
theorem isWeaklyGammaChiralGroup_iff {G : Type*} [Group G] [Finite G] {γ : MulAntiAut G} :
    IsWeaklyGammaChiralGroup γ ↔
      ∃ (d : ℕ) (w : FreeGroup (Fin d)), IsWeaklyGammaChiralPair γ w :=
  Iff.rfl

/-- A finite group `G` is weakly chiral if there exist `d : ℕ` and `w : FreeGroup (Fin d)` such
that `(G, w)` is weakly chiral. -/
def IsWeaklyChiralGroup (G : Type*) [Group G] [Finite G] : Prop :=
  ∃ (d : ℕ) (w : FreeGroup (Fin d)), IsWeaklyChiralPair G w

/-- Definitional unfolding of `IsWeaklyChiralGroup`. -/
theorem isWeaklyChiralGroup_def (G : Type*) [Group G] [Finite G] :
    IsWeaklyChiralGroup G = (∃ (d : ℕ) (w : FreeGroup (Fin d)), IsWeaklyChiralPair G w) :=
  rfl

/-- Characterization of `IsWeaklyChiralGroup`. -/
@[simp, grind =]
theorem isWeaklyChiralGroup_iff {G : Type*} [Group G] [Finite G] :
    IsWeaklyChiralGroup G ↔ ∃ (d : ℕ) (w : FreeGroup (Fin d)), IsWeaklyChiralPair G w :=
  Iff.rfl

/-- Weak chirality of a pair `(G, w)` is the special case of weak `γ`-chirality for the
inversion anti-automorphism `MulAntiAut.inv G`. -/
theorem isWeaklyChiralPair_iff_isWeaklyGammaChiralPair_inv {G : Type*} [Group G] [Finite G]
    {d : ℕ} (w : FreeGroup (Fin d)) :
    IsWeaklyChiralPair G w ↔ IsWeaklyGammaChiralPair (MulAntiAut.inv G) w := by
  simp only [isWeaklyChiralPair_iff_ncard, isWeaklyGammaChiralPair_iff_ncard, twistedWordFiber_inv]

/-- Weak chirality of a finite group `G` is the special case of weak `γ`-chirality for the
inversion anti-automorphism `MulAntiAut.inv G`. -/
theorem isWeaklyChiralGroup_iff_isWeaklyGammaChiralGroup_inv (G : Type*) [Group G] [Finite G] :
    IsWeaklyChiralGroup G ↔ IsWeaklyGammaChiralGroup (MulAntiAut.inv G) := by
  simp only [isWeaklyChiralGroup_iff, isWeaklyGammaChiralGroup_iff,
    isWeaklyChiralPair_iff_isWeaklyGammaChiralPair_inv]

end WeakChirality

end Papers.arxiv_2311_12899
