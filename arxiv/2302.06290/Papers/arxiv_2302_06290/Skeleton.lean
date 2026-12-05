module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salma Kuhlmann, Michele Serra,
   "Automorphisms of valued Hahn groups", arXiv:2302.06290 (v4),
   https://arxiv.org/abs/2302.06290v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.OrderedGroup
public import PaperLib.GroupTheory.Automorphism.HahnGroup.LexOrder
public import Mathlib.Algebra.Order.Monoid.Prod

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Skeletons, Induced Automorphisms, and Lexicographic Valuation Preservation

This module formalizes Section 2 (`sec:definitions-and-notation`) of Kuhlmann and Serra,
*Automorphisms of valued Hahn groups* (`arXiv:2302.06290`):

1. Hahn sums, Hahn products, Hahn groups (`HahnProduct.hahnSumSubgroup`, `HahnProduct`,
   `HahnProduct.IsHahnGroup`), and balanced Hahn groups (`IsBalancedHahnGroup`).
2. Skeleton isomorphisms and automorphisms (`SkeletonIso`, `SkeletonAut`) for general Hahn
   groups with `AddCommGroup` components, as well as ordered skeleton isomorphisms and
   automorphisms (`OrderSkeletonIso`, `OrderSkeletonAut`) with `OrderAddMonoidIso` components,
   identifying the canonical embedding `OrderSkeletonAut.toSkeletonAutHom`.
3. The alternating `ℚ`/`ℝ` skeleton example showing that a rank automorphism `n ↦ n + 1` on `ℤ`
   need not lift to any automorphism of the skeleton.
4. The induced rank automorphism (`rmk:induced-autom`) and induced skeleton isomorphism and
   automorphism homomorphism `inducedSkeletonAutHom : valAutSubgroup G →* SkeletonAut Γ A`
   (`lemma:induced-autom-skeleton`).
5. Inclusion `oAutSubgroup G ≤ valAutSubgroup G` when all components are Archimedean nontrivial
   ordered abelian groups (`rmk:oAut<vAut`), together with the non-Archimedean half-step shift
   counterexample on `∐ ℤ, ℚ ×ₗ ℚ` showing that the inclusion fails without Archimedean fibers.

## Source correspondence

- `paper_grp_2026-02-26.tex`:
  - , , :
    `HahnProduct.hahnSumSubgroup`, `HahnProduct`, `HahnProduct.IsHahnGroup`,
    `IsBalancedHahnGroup`.
  - Unlabelled skeleton isomorphism/automorphism definition (L428–434):
    `fiberCast`, `orderFiberCast`, `SkeletonIso`, `SkeletonAut`, `OrderSkeletonIso`,
    `OrderSkeletonAut`, `OrderSkeletonAut.toSkeletonAutHom`.
  - Unlabelled `ℚ`/`ℝ` alternating example (L437–439):
    `altRatRealFiber`, `shiftOneOrderIso`, `not_exists_skeletonAut_rank_eq_shiftOne`.
  - –:
    `HahnProduct.val`, `HahnProduct.valAutSubgroup`, `mem_valAutSubgroup_iff_wellDefined_rank`.
  - –:
    `HahnProduct.IsValPresEquiv`, `inducedSkeletonIso`, `inducedSkeletonIso_rank_single`,
    `inducedSkeletonAutHom`, `inducedOrderSkeletonIso`.
  - , : `HahnProduct.lexSubgroup`,
    `HahnProduct.oAutSubgroup`.
  - : `val_le_iff_exists_abs_le_nsmul`,
    `oAutSubgroup_le_valAutSubgroup`, `oAutOrderSkeletonAutHom`,
    `halfStepShift_mem_oAut_notMem_valAut`.

## Formalization Notes

- `paper_grp_2026-02-26.tex` L428–434 defines skeleton automorphisms with ordered component
  isomorphisms even though `v-Aut G` in general acts on unordered Hahn groups (e.g., `-id` on
  `∐_{Unit} ℤ` induces `-id ∉ oAut ℤ`); we model general skeletons by `SkeletonAut` (`AddEquiv`
  components) and ordered skeletons by `OrderSkeletonAut` (`OrderAddMonoidIso` components). See
  `Papers/arxiv_2302_06290/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_06290

open PaperLib HahnProduct
open scoped PaperLib.OrderAddMonoidIso

section Balanced

universe u v

/-- A Hahn group `G ≤ HahnProduct Γ A` is *balanced* if all component groups `A γ` are
additively isomorphic to a single abelian group `B`. -/
def IsBalancedHahnGroup {Γ : Type v} {A : Γ → Type u} [PartialOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (G : AddSubgroup (HahnProduct Γ A)) : Prop :=
  IsHahnGroup G ∧ ∃ B : Type u, ∃ _ : AddCommGroup B, ∀ γ : Γ, Nonempty (A γ ≃+ B)

/-- Unfolding characterization of `IsBalancedHahnGroup`. -/
theorem isBalancedHahnGroup_iff {Γ : Type v} {A : Γ → Type u} [PartialOrder Γ]
    [∀ γ, AddCommGroup (A γ)] (G : AddSubgroup (HahnProduct Γ A)) :
    IsBalancedHahnGroup G ↔
      IsHahnGroup G ∧ ∃ B : Type u, ∃ _ : AddCommGroup B, ∀ γ : Γ, Nonempty (A γ ≃+ B) :=
  Iff.rfl

/-- Any Hahn group with constant component family `fun _ ↦ B` is balanced. -/
theorem isBalancedHahnGroup_const {Γ : Type v} {B : Type u} [PartialOrder Γ] [AddCommGroup B]
    {G : AddSubgroup (HahnProduct Γ (fun _ ↦ B))} (hG : IsHahnGroup G) :
    IsBalancedHahnGroup G :=
  ⟨hG, B, inferInstance, fun _ ↦ ⟨AddEquiv.refl B⟩⟩

end Balanced

section FiberCast

/-- Additive isomorphism between fibers `A γ₁` and `A γ₂` along an index equality `γ₁ = γ₂`. -/
@[expose]
def fiberCast {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) : A γ₁ ≃+ A γ₂ :=
  h ▸ AddEquiv.refl (A γ₁)

@[simp]
theorem fiberCast_rfl {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    (γ : Γ) (a : A γ) : fiberCast A (rfl : γ = γ) a = a := by
  rfl

@[simp]
theorem fiberCast_trans {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    {γ₁ γ₂ γ₃ : Γ} (h₁ : γ₁ = γ₂) (h₂ : γ₂ = γ₃) (a : A γ₁) :
    fiberCast A h₂ (fiberCast A h₁ a) = fiberCast A (h₁.trans h₂) a := by
  cases h₁
  cases h₂
  rfl

@[simp]
theorem fiberCast_symm {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) : (fiberCast A h).symm = fiberCast A h.symm := by
  cases h
  rfl

/-- Ordered additive isomorphism between fibers `A γ₁` and `A γ₂` along `γ₁ = γ₂`. -/
@[expose]
def orderFiberCast {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    [∀ γ, PartialOrder (A γ)] {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) : A γ₁ ≃+o A γ₂ :=
  h ▸ OrderAddMonoidIso.refl (A γ₁)

@[simp]
theorem orderFiberCast_rfl {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    [∀ γ, PartialOrder (A γ)] (γ : Γ) (a : A γ) :
    orderFiberCast A (rfl : γ = γ) a = a := by
  rfl

@[simp]
theorem orderFiberCast_trans {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    [∀ γ, PartialOrder (A γ)] {γ₁ γ₂ γ₃ : Γ} (h₁ : γ₁ = γ₂) (h₂ : γ₂ = γ₃) (a : A γ₁) :
    orderFiberCast A h₂ (orderFiberCast A h₁ a) = orderFiberCast A (h₁.trans h₂) a := by
  cases h₁
  cases h₂
  rfl

@[simp]
theorem orderFiberCast_symm {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    [∀ γ, PartialOrder (A γ)] {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) :
    (orderFiberCast A h).symm = orderFiberCast A h.symm := by
  cases h
  rfl

@[simp]
theorem orderFiberCast_toAddEquiv {Γ : Type*} (A : Γ → Type*) [∀ γ, AddCommGroup (A γ)]
    [∀ γ, PartialOrder (A γ)] {γ₁ γ₂ : Γ} (h : γ₁ = γ₂) :
    (orderFiberCast A h : A γ₁ ≃+ A γ₂) = fiberCast A h := by
  cases h
  rfl

end FiberCast

section SkeletonIso

/-- An isomorphism between skeletons `[Γ₁; {A₁ γ}]` and `[Γ₂; {A₂ δ}]`, consisting of an order
isomorphism `rank : Γ₁ ≃o Γ₂` and additive component isomorphisms `comp γ : A₁ γ ≃+ A₂ (rank γ)`.
-/
structure SkeletonIso (Γ₁ : Type*) (A₁ : Γ₁ → Type*) (Γ₂ : Type*) (A₂ : Γ₂ → Type*)
    [LinearOrder Γ₁] [LinearOrder Γ₂]
    [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)] where
  /-- Order isomorphism between rank chains. -/
  rank : Γ₁ ≃o Γ₂
  /-- Additive component isomorphisms `A₁ γ ≃+ A₂ (rank γ)`. -/
  comp : ∀ γ : Γ₁, A₁ γ ≃+ A₂ (rank γ)

/-- Extensionality for `SkeletonIso`. -/
@[ext (iff := false)]
theorem SkeletonIso.ext {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type*} {A₂ : Γ₂ → Type*}
    [LinearOrder Γ₁] [LinearOrder Γ₂] [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)]
    {τ₁ τ₂ : SkeletonIso Γ₁ A₁ Γ₂ A₂} (hr : τ₁.rank = τ₂.rank)
    (hc : ∀ γ a, τ₁.comp γ a = fiberCast A₂ (congrArg (fun f : Γ₁ ≃o Γ₂ ↦ f γ) hr).symm
      (τ₂.comp γ a)) :
    τ₁ = τ₂ := by
  cases τ₁ with | mk r₁ c₁ =>
  cases τ₂ with | mk r₂ c₂ =>
  dsimp only at hr hc
  subst hr
  congr 1
  funext γ
  ext a
  simpa using hc γ a

namespace SkeletonIso

variable {Γ₁ Γ₂ Γ₃ : Type*} {A₁ : Γ₁ → Type*} {A₂ : Γ₂ → Type*} {A₃ : Γ₃ → Type*}
variable [LinearOrder Γ₁] [LinearOrder Γ₂] [LinearOrder Γ₃]
variable [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)] [∀ γ, AddCommGroup (A₃ γ)]

/-- Identity skeleton isomorphism on `(Γ, A)`. -/
@[expose]
def refl (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] :
    SkeletonIso Γ A Γ A where
  rank := OrderIso.refl Γ
  comp γ := AddEquiv.refl (A γ)

@[simp]
theorem refl_rank {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] :
    (refl Γ A).rank = OrderIso.refl Γ := by
  rfl

@[simp]
theorem refl_comp {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
    (γ : Γ) (a : A γ) : (refl Γ A).comp γ a = a := by
  rfl

/-- Composition of skeleton isomorphisms `τ₁` followed by `τ₂`. -/
@[expose]
def trans (τ₁ : SkeletonIso Γ₁ A₁ Γ₂ A₂) (τ₂ : SkeletonIso Γ₂ A₂ Γ₃ A₃) :
    SkeletonIso Γ₁ A₁ Γ₃ A₃ where
  rank := τ₁.rank.trans τ₂.rank
  comp γ := (τ₁.comp γ).trans (τ₂.comp (τ₁.rank γ))

@[simp]
theorem trans_rank (τ₁ : SkeletonIso Γ₁ A₁ Γ₂ A₂) (τ₂ : SkeletonIso Γ₂ A₂ Γ₃ A₃) :
    (τ₁.trans τ₂).rank = τ₁.rank.trans τ₂.rank := by
  rfl

@[simp]
theorem trans_comp (τ₁ : SkeletonIso Γ₁ A₁ Γ₂ A₂) (τ₂ : SkeletonIso Γ₂ A₂ Γ₃ A₃)
    (γ : Γ₁) (a : A₁ γ) :
    (τ₁.trans τ₂).comp γ a = τ₂.comp (τ₁.rank γ) (τ₁.comp γ a) := by
  rfl

/-- Inverse of a skeleton isomorphism. -/
@[expose]
def symm (τ : SkeletonIso Γ₁ A₁ Γ₂ A₂) : SkeletonIso Γ₂ A₂ Γ₁ A₁ where
  rank := τ.rank.symm
  comp γ := (fiberCast A₂ (τ.rank.apply_symm_apply γ).symm).trans (τ.comp (τ.rank.symm γ)).symm

@[simp]
theorem symm_rank (τ : SkeletonIso Γ₁ A₁ Γ₂ A₂) : τ.symm.rank = τ.rank.symm := by
  rfl

theorem symm_comp_apply (τ : SkeletonIso Γ₁ A₁ Γ₂ A₂) (γ : Γ₁) (a : A₁ γ) :
    τ.symm.comp (τ.rank γ) (τ.comp γ a) = fiberCast A₁ (τ.rank.symm_apply_apply γ).symm a := by
  have helper : ∀ (δ : Γ₁) (hδ : δ = γ) (h2 : τ.rank δ = τ.rank γ),
      (τ.comp δ).symm (fiberCast A₂ h2.symm (τ.comp γ a)) = fiberCast A₁ hδ.symm a := by
    intro δ hδ h2
    subst hδ
    simp
  exact helper (τ.rank.symm (τ.rank γ)) (τ.rank.symm_apply_apply γ)
    (τ.rank.apply_symm_apply (τ.rank γ))

theorem comp_symm_apply (τ : SkeletonIso Γ₁ A₁ Γ₂ A₂) (γ : Γ₂) (b : A₂ γ) :
    τ.comp (τ.rank.symm γ) (τ.symm.comp γ b) =
      fiberCast A₂ (τ.rank.apply_symm_apply γ).symm b := by
  change τ.comp (τ.rank.symm γ) ((τ.comp (τ.rank.symm γ)).symm
    (fiberCast A₂ (τ.rank.apply_symm_apply γ).symm b)) = _
  rw [AddEquiv.apply_symm_apply]

end SkeletonIso

/-- Automorphism group `Aut S(G)` of the unordered skeleton `[Γ; {A γ}]`. -/
abbrev SkeletonAut (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] :=
  SkeletonIso Γ A Γ A

namespace SkeletonAut

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]

/-- Multiplicative group structure on `SkeletonAut Γ A` under composition
(`τ₁ * τ₂ := τ₂.trans τ₁`). -/
instance instGroup : Group (SkeletonAut Γ A) where
  one := SkeletonIso.refl Γ A
  mul τ₁ τ₂ := τ₂.trans τ₁
  inv := SkeletonIso.symm
  mul_assoc τ₁ τ₂ τ₃ := by
    refine SkeletonIso.ext (by ext γ; rfl) fun γ a ↦ ?_
    rfl
  one_mul τ := by
    refine SkeletonIso.ext (by ext γ; rfl) fun γ a ↦ ?_
    rfl
  mul_one τ := by
    refine SkeletonIso.ext (by ext γ; rfl) fun γ a ↦ ?_
    rfl
  inv_mul_cancel τ := by
    refine SkeletonIso.ext (by ext γ; exact τ.rank.symm_apply_apply γ) fun γ a ↦ ?_
    change τ.symm.comp (τ.rank γ) (τ.comp γ a) = _
    rw [τ.symm_comp_apply γ a]
    rfl

@[simp]
theorem one_rank : (1 : SkeletonAut Γ A).rank = OrderIso.refl Γ := by
  rfl

@[simp]
theorem one_comp (γ : Γ) (a : A γ) : (1 : SkeletonAut Γ A).comp γ a = a := by
  rfl

@[simp]
theorem mul_rank (τ₁ τ₂ : SkeletonAut Γ A) : (τ₁ * τ₂).rank = τ₂.rank.trans τ₁.rank := by
  rfl

@[simp]
theorem mul_comp (τ₁ τ₂ : SkeletonAut Γ A) (γ : Γ) (a : A γ) :
    (τ₁ * τ₂).comp γ a = τ₁.comp (τ₂.rank γ) (τ₂.comp γ a) := by
  rfl

@[simp]
theorem inv_rank (τ : SkeletonAut Γ A) : τ⁻¹.rank = τ.rank.symm := by
  rfl

/-- Rank projection homomorphism `SkeletonAut Γ A →* (Γ ≃o Γ)`. -/
@[expose]
def rankHom : SkeletonAut Γ A →* (Γ ≃o Γ) where
  toFun τ := τ.rank
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem rankHom_apply (τ : SkeletonAut Γ A) : rankHom τ = τ.rank := by
  rfl

end SkeletonAut

/-- Ordered isomorphism between skeletons `[Γ₁; {A₁ γ}]` and `[Γ₂; {A₂ δ}]` with ordered
component isomorphisms `A₁ γ ≃+o A₂ (rank γ)`. -/
structure OrderSkeletonIso (Γ₁ : Type*) (A₁ : Γ₁ → Type*) (Γ₂ : Type*) (A₂ : Γ₂ → Type*)
    [LinearOrder Γ₁] [LinearOrder Γ₂]
    [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)]
    [∀ γ, PartialOrder (A₁ γ)] [∀ γ, PartialOrder (A₂ γ)] where
  /-- Order isomorphism between rank chains. -/
  rank : Γ₁ ≃o Γ₂
  /-- Ordered additive component isomorphisms `A₁ γ ≃+o A₂ (rank γ)`. -/
  comp : ∀ γ : Γ₁, A₁ γ ≃+o A₂ (rank γ)

/-- Extensionality for `OrderSkeletonIso`. -/
@[ext (iff := false)]
theorem OrderSkeletonIso.ext {Γ₁ Γ₂ : Type*} {A₁ : Γ₁ → Type*} {A₂ : Γ₂ → Type*}
    [LinearOrder Γ₁] [LinearOrder Γ₂] [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)]
    [∀ γ, PartialOrder (A₁ γ)] [∀ γ, PartialOrder (A₂ γ)]
    {τ₁ τ₂ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂} (hr : τ₁.rank = τ₂.rank)
    (hc : ∀ γ a, τ₁.comp γ a = orderFiberCast A₂
      (congrArg (fun f : Γ₁ ≃o Γ₂ ↦ f γ) hr).symm (τ₂.comp γ a)) :
    τ₁ = τ₂ := by
  cases τ₁ with | mk r₁ c₁ =>
  cases τ₂ with | mk r₂ c₂ =>
  dsimp only at hr hc
  subst hr
  congr 1
  funext γ
  ext a
  simpa using hc γ a

namespace OrderSkeletonIso

variable {Γ₁ Γ₂ Γ₃ : Type*} {A₁ : Γ₁ → Type*} {A₂ : Γ₂ → Type*} {A₃ : Γ₃ → Type*}
variable [LinearOrder Γ₁] [LinearOrder Γ₂] [LinearOrder Γ₃]
variable [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)] [∀ γ, AddCommGroup (A₃ γ)]
variable [∀ γ, PartialOrder (A₁ γ)] [∀ γ, PartialOrder (A₂ γ)] [∀ γ, PartialOrder (A₃ γ)]

/-- Forget order preservation to obtain the underlying `SkeletonIso`. -/
@[expose]
def toSkeletonIso (τ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) : SkeletonIso Γ₁ A₁ Γ₂ A₂ where
  rank := τ.rank
  comp γ := (τ.comp γ).toAddEquiv

@[simp]
theorem toSkeletonIso_rank (τ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) : τ.toSkeletonIso.rank = τ.rank := by
  rfl

@[simp]
theorem toSkeletonIso_comp (τ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) (γ : Γ₁) (a : A₁ γ) :
    τ.toSkeletonIso.comp γ a = τ.comp γ a := by
  rfl

/-- Identity ordered skeleton isomorphism. -/
@[expose]
def refl (Γ : Type*) (A : Γ → Type*) [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] :
    OrderSkeletonIso Γ A Γ A where
  rank := OrderIso.refl Γ
  comp γ := OrderAddMonoidIso.refl (A γ)

/-- Composition of ordered skeleton isomorphisms `τ₁` followed by `τ₂`. -/
@[expose]
def trans (τ₁ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) (τ₂ : OrderSkeletonIso Γ₂ A₂ Γ₃ A₃) :
    OrderSkeletonIso Γ₁ A₁ Γ₃ A₃ where
  rank := τ₁.rank.trans τ₂.rank
  comp γ := (τ₁.comp γ).trans (τ₂.comp (τ₁.rank γ))

/-- Inverse of an ordered skeleton isomorphism. -/
@[expose]
def symm (τ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) : OrderSkeletonIso Γ₂ A₂ Γ₁ A₁ where
  rank := τ.rank.symm
  comp γ :=
    (orderFiberCast A₂ (τ.rank.apply_symm_apply γ).symm).trans (τ.comp (τ.rank.symm γ)).symm

@[simp]
theorem refl_rank {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] :
    (refl Γ A).rank = OrderIso.refl Γ := by
  rfl

@[simp]
theorem refl_comp {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ]
    [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)]
    (γ : Γ) (a : A γ) : (refl Γ A).comp γ a = a := by
  rfl

@[simp]
theorem trans_rank (τ₁ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) (τ₂ : OrderSkeletonIso Γ₂ A₂ Γ₃ A₃) :
    (τ₁.trans τ₂).rank = τ₁.rank.trans τ₂.rank := by
  rfl

@[simp]
theorem trans_comp (τ₁ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) (τ₂ : OrderSkeletonIso Γ₂ A₂ Γ₃ A₃)
    (γ : Γ₁) (a : A₁ γ) :
    (τ₁.trans τ₂).comp γ a = τ₂.comp (τ₁.rank γ) (τ₁.comp γ a) := by
  rfl

@[simp]
theorem symm_rank (τ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) : τ.symm.rank = τ.rank.symm := by
  rfl

theorem symm_comp_apply (τ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) (γ : Γ₁) (a : A₁ γ) :
    τ.symm.comp (τ.rank γ) (τ.comp γ a) =
      orderFiberCast A₁ (τ.rank.symm_apply_apply γ).symm a := by
  have helper : ∀ (δ : Γ₁) (hδ : δ = γ) (h2 : τ.rank δ = τ.rank γ),
      (τ.comp δ).symm (orderFiberCast A₂ h2.symm (τ.comp γ a)) =
        orderFiberCast A₁ hδ.symm a := by
    intro δ hδ h2
    subst hδ
    simp
  exact helper (τ.rank.symm (τ.rank γ)) (τ.rank.symm_apply_apply γ)
    (τ.rank.apply_symm_apply (τ.rank γ))

theorem comp_symm_apply (τ : OrderSkeletonIso Γ₁ A₁ Γ₂ A₂) (γ : Γ₂) (b : A₂ γ) :
    τ.comp (τ.rank.symm γ) (τ.symm.comp γ b) =
      orderFiberCast A₂ (τ.rank.apply_symm_apply γ).symm b := by
  change τ.comp (τ.rank.symm γ) ((τ.comp (τ.rank.symm γ)).symm
    (orderFiberCast A₂ (τ.rank.apply_symm_apply γ).symm b)) = _
  rw [OrderAddMonoidIso.apply_symm_apply]

end OrderSkeletonIso

/-- Automorphism group `Aut^o S(G)` of the ordered skeleton `[Γ; {A γ}]`. -/
abbrev OrderSkeletonAut (Γ : Type*) (A : Γ → Type*)
    [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)] :=
  OrderSkeletonIso Γ A Γ A

namespace OrderSkeletonAut

variable {Γ : Type*} {A : Γ → Type*}
variable [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)] [∀ γ, PartialOrder (A γ)]

/-- Multiplicative group structure on `OrderSkeletonAut Γ A` under composition. -/
instance instGroup : Group (OrderSkeletonAut Γ A) where
  one := OrderSkeletonIso.refl Γ A
  mul τ₁ τ₂ := τ₂.trans τ₁
  inv := OrderSkeletonIso.symm
  mul_assoc τ₁ τ₂ τ₃ := by
    refine OrderSkeletonIso.ext (by ext γ; rfl) fun γ a ↦ ?_
    rfl
  one_mul τ := by
    refine OrderSkeletonIso.ext (by ext γ; rfl) fun γ a ↦ ?_
    rfl
  mul_one τ := by
    refine OrderSkeletonIso.ext (by ext γ; rfl) fun γ a ↦ ?_
    rfl
  inv_mul_cancel τ := by
    refine OrderSkeletonIso.ext (by ext γ; exact τ.rank.symm_apply_apply γ) fun γ a ↦ ?_
    change τ.symm.comp (τ.rank γ) (τ.comp γ a) = _
    rw [τ.symm_comp_apply γ a]
    rfl

@[simp]
theorem one_rank : (1 : OrderSkeletonAut Γ A).rank = OrderIso.refl Γ := by
  rfl

@[simp]
theorem one_comp (γ : Γ) (a : A γ) : (1 : OrderSkeletonAut Γ A).comp γ a = a := by
  rfl

@[simp]
theorem mul_rank (τ₁ τ₂ : OrderSkeletonAut Γ A) : (τ₁ * τ₂).rank = τ₂.rank.trans τ₁.rank := by
  rfl

@[simp]
theorem mul_comp (τ₁ τ₂ : OrderSkeletonAut Γ A) (γ : Γ) (a : A γ) :
    (τ₁ * τ₂).comp γ a = τ₁.comp (τ₂.rank γ) (τ₂.comp γ a) := by
  rfl

@[simp]
theorem inv_rank (τ : OrderSkeletonAut Γ A) : τ⁻¹.rank = τ.rank.symm := by
  rfl

/-- Canonical injective group homomorphism embedding `OrderSkeletonAut Γ A` into
`SkeletonAut Γ A`. -/
@[expose]
def toSkeletonAutHom : OrderSkeletonAut Γ A →* SkeletonAut Γ A where
  toFun := OrderSkeletonIso.toSkeletonIso
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem toSkeletonAutHom_apply (τ : OrderSkeletonAut Γ A) :
    toSkeletonAutHom τ = τ.toSkeletonIso := by
  rfl

/-- `OrderSkeletonAut.toSkeletonAutHom` is injective. -/
theorem toSkeletonAutHom_injective :
    Function.Injective (toSkeletonAutHom (Γ := Γ) (A := A)) := by
  intro τ₁ τ₂ h
  rcases τ₁ with ⟨r₁, c₁⟩
  rcases τ₂ with ⟨r₂, c₂⟩
  have hr : r₁ = r₂ := congrArg SkeletonIso.rank h
  subst hr
  change SkeletonIso.mk r₁ (fun γ ↦ (c₁ γ).toAddEquiv) =
    SkeletonIso.mk r₁ (fun γ ↦ (c₂ γ).toAddEquiv) at h
  have hc : (fun γ ↦ (c₁ γ).toAddEquiv) = (fun γ ↦ (c₂ γ).toAddEquiv) := by
    injection h
  refine OrderSkeletonIso.ext rfl fun γ a ↦ ?_
  have hγ := DFunLike.congr_fun (congrFun hc γ) a
  exact hγ

/-- Rank projection homomorphism `OrderSkeletonAut Γ A →* (Γ ≃o Γ)`. -/
@[expose]
def rankHom : OrderSkeletonAut Γ A →* (Γ ≃o Γ) where
  toFun τ := τ.rank
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem rankHom_apply (τ : OrderSkeletonAut Γ A) : rankHom τ = τ.rank := by
  rfl

end OrderSkeletonAut

end SkeletonIso

section AlternatingExample

/-- Component family on `ℤ` alternating between `ℚ` at even indices and `ℝ` at odd indices. -/
@[expose, reducible]
def altRatRealFiber (n : ℤ) : Type :=
  if n % 2 = 0 then ℚ else ℝ

/-- `AddCommGroup` instance on `altRatRealFiber n`. -/
instance instAddCommGroupAltRatRealFiber (n : ℤ) : AddCommGroup (altRatRealFiber n) := by
  dsimp only [altRatRealFiber]
  split_ifs <;> infer_instance

/-- `LinearOrder` instance on `altRatRealFiber n`. -/
noncomputable instance instLinearOrderAltRatRealFiber (n : ℤ) :
    LinearOrder (altRatRealFiber n) := by
  dsimp only [altRatRealFiber]
  split_ifs <;> infer_instance

/-- The `+1` shift order automorphism on `ℤ`. -/
def shiftOneOrderIso : ℤ ≃o ℤ where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := add_sub_cancel_right n 1
  right_inv n := sub_add_cancel n 1
  map_rel_iff' := by
    intro m n
    change m + 1 ≤ n + 1 ↔ m ≤ n
    omega

@[simp]
theorem shiftOneOrderIso_apply (n : ℤ) : shiftOneOrderIso n = n + 1 := by
  rfl

/-- There is no additive isomorphism between `ℚ` and `ℝ`. -/
theorem not_nonempty_rat_addEquiv_real : IsEmpty (ℚ ≃+ ℝ) := by
  refine ⟨fun e ↦ ?_⟩
  have hcount : Countable ℝ := Function.Injective.countable e.symm.injective
  exact not_countable hcount

/-- The alternating `ℚ`/`ℝ` Hahn sum `∐ ℤ, altRatRealFiber n` admits no skeleton automorphism
whose rank component is the `+1` shift `n ↦ n + 1`. -/
theorem not_exists_skeletonAut_rank_eq_shiftOne :
    ¬ ∃ τ : SkeletonAut ℤ altRatRealFiber, τ.rank = shiftOneOrderIso := by
  rintro ⟨τ, hτ⟩
  have hr0 : τ.rank 0 = (1 : ℤ) := by
    rw [hτ, shiftOneOrderIso_apply]
    norm_num
  have h0 : altRatRealFiber 0 = ℚ := by
    change (if (0 : ℤ) % 2 = 0 then ℚ else ℝ) = ℚ
    simp
  have h1 : altRatRealFiber (τ.rank 0) = ℝ := by
    rw [hr0]
    change (if (1 : ℤ) % 2 = 0 then ℚ else ℝ) = ℝ
    simp
  let e : ℚ ≃ ℝ := (Equiv.cast h0.symm).trans ((τ.comp 0).toEquiv.trans (Equiv.cast h1))
  exact not_countable (Function.Injective.countable e.symm.injective)

/-- The alternating `ℚ`/`ℝ` Hahn sum `∐ ℤ, altRatRealFiber n` admits no ordered skeleton
automorphism whose rank component is the `+1` shift `n ↦ n + 1`. -/
theorem not_exists_orderSkeletonAut_rank_eq_shiftOne :
    ¬ ∃ τ : OrderSkeletonAut ℤ altRatRealFiber, τ.rank = shiftOneOrderIso :=
  fun ⟨τ, hτ⟩ ↦ not_exists_skeletonAut_rank_eq_shiftOne ⟨τ.toSkeletonIso, hτ⟩

end AlternatingExample

section InducedSkeleton

variable {Γ Γ₁ Γ₂ : Type*} [LinearOrder Γ] [LinearOrder Γ₁] [LinearOrder Γ₂]
variable {A : Γ → Type*} {A₁ : Γ₁ → Type*} {A₂ : Γ₂ → Type*}
variable [∀ γ, AddCommGroup (A γ)] [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)]
variable {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)} {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)}

/-- Characterization of valuation-preserving automorphisms (`rmk:induced-autom`): `σ` lies in
`valAutSubgroup G` iff there exists an order automorphism `f` of `Γ` intertwining `val`, which
must agree with `valAutRankHom hG`. -/
theorem mem_valAutSubgroup_iff_wellDefined_rank [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (σ : Multiplicative (AddAut G)) :
    σ ∈ valAutSubgroup G ↔
      ∃ f : Γ ≃o Γ,
        (∀ x : G, WithTop.map f (x : HahnProduct Γ A).val =
          ((σ.toAdd x : G) : HahnProduct Γ A).val) ∧
        (∀ hσ : σ ∈ valAutSubgroup G, f = valAutRankHom hG ⟨σ, hσ⟩) := by
  constructor
  · intro hσ
    refine ⟨valAutRankHom hG ⟨σ, hσ⟩, fun x ↦ valAutRankHom_spec hG ⟨σ, hσ⟩ x, fun hσ' ↦ rfl⟩
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf⟩

/-- Value-equality characterization of `valAutSubgroup G` (`rmk:induced-autom`): `σ` is
valuation-preserving iff there exists `f : Γ ≃o Γ` sending `x.val` to `(σ x).val` on finite
valuations. -/
theorem mem_valAutSubgroup_iff_val_eq
    {G : AddSubgroup (HahnProduct Γ A)} (σ : Multiplicative (AddAut G)) :
    σ ∈ valAutSubgroup G ↔
      ∃ f : Γ ≃o Γ, ∀ (x : G) (γ : Γ),
        (x : HahnProduct Γ A).val = γ →
          ((σ.toAdd x : G) : HahnProduct Γ A).val = f γ := by
  rw [mem_valAutSubgroup_iff, isValPresEquiv_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun x γ hx ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun x ↦ ?_⟩⟩
  · have h := hf x
    rw [hx, WithTop.map_coe] at h
    exact h.symm
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx' : (x : HahnProduct Γ A) ≠ 0 := mt ZeroMemClass.coe_eq_zero.mp hx
      let γ := (x : HahnProduct Γ A).valUntop hx'
      have hγ : (x : HahnProduct Γ A).val = γ := (coe_valUntop hx').symm
      rw [hγ, WithTop.map_coe, hf x γ hγ]

private theorem sub_single_val_gt {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    {g : G} {γ : Γ} (hg : (g : HahnProduct Γ A).val = γ) :
    (γ : WithTop Γ) < ((g - ⟨single γ ((g : HahnProduct Γ A) γ),
      hG.single_mem γ ((g : HahnProduct Γ A) γ)⟩ : G) : HahnProduct Γ A).val := by
  rw [AddSubgroup.coe_sub]
  have hle : (γ : WithTop Γ) ≤ ((g : HahnProduct Γ A) - single γ ((g : HahnProduct Γ A) γ)).val :=
    le_min hg.symm.le (val_single_le γ _) |>.trans (min_val_le_val_sub _ _)
  refine hle.lt_of_ne ?_
  intro heq
  have hne : ((g : HahnProduct Γ A) - single γ ((g : HahnProduct Γ A) γ)) ≠ 0 := by
    intro h0
    rw [h0, val_zero] at heq
    exact WithTop.top_ne_coe heq.symm
  have hval := apply_valUntop_ne_zero hne
  have huntop : ((g : HahnProduct Γ A) - single γ ((g : HahnProduct Γ A) γ)).valUntop hne = γ :=
    WithTop.coe_inj.mp ((coe_valUntop hne).trans heq.symm)
  rw [huntop, HahnProduct.sub_apply, single_apply_same, sub_self] at hval
  exact hval rfl

private theorem withTop_map_lt_iff {α β : Type*} [Preorder α] [Preorder β] (f : α ≃o β)
    {a b : WithTop α} : WithTop.map f a < WithTop.map f b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, WithTop.map_le_iff f fun {_ _} ↦ f.map_rel_iff,
    WithTop.map_le_iff f fun {_ _} ↦ f.map_rel_iff]

/-- Component map `A₁ γ →+ A₂ (hρ.rankIso γ)` induced by a valuation-preserving isomorphism
`ρ : G₁ ≃+ G₂`. -/
@[expose]
noncomputable def inducedCompAddHom
    (hG₁ : IsHahnGroup G₁) (_ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) (γ : Γ₁) : A₁ γ →+ A₂ (hρ.rankIso γ) where
  toFun a := ((ρ ⟨single γ a, hG₁.single_mem γ a⟩ : G₂) : HahnProduct Γ₂ A₂) (hρ.rankIso γ)
  map_zero' := by
    have hz : (⟨single γ (0 : A₁ γ), hG₁.single_mem γ 0⟩ : G₁) = 0 := by
      ext δ; simp
    rw [hz, map_zero, ZeroMemClass.coe_zero, HahnProduct.zero_apply]
  map_add' a b := by
    have hadd : (⟨single γ (a + b), hG₁.single_mem γ (a + b)⟩ : G₁) =
        ⟨single γ a, hG₁.single_mem γ a⟩ + ⟨single γ b, hG₁.single_mem γ b⟩ := by
      ext δ
      simp
    rw [hadd, map_add, AddSubgroup.coe_add, HahnProduct.add_apply]

/-- For `hρ : IsValPresEquiv ρ` between Hahn groups with nontrivial components, the induced
component map `inducedCompAddHom` is injective. -/
theorem inducedCompAddHom_injective
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) (γ : Γ₁) :
    Function.Injective (inducedCompAddHom hG₁ hG₂ hρ γ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hval : ((ρ ⟨single γ a, hG₁.single_mem γ a⟩ : G₂) : HahnProduct Γ₂ A₂).val =
      (hρ.rankIso γ : WithTop Γ₂) := by
    rw [← hρ.rankIso_spec ⟨single γ a, hG₁.single_mem γ a⟩]
    change WithTop.map hρ.rankIso (single γ a).val = _
    rw [val_single ha0, WithTop.map_coe]
  have hne : ((ρ ⟨single γ a, hG₁.single_mem γ a⟩ : G₂) : HahnProduct Γ₂ A₂) ≠ 0 := by
    intro h0
    rw [h0, val_zero] at hval
    exact WithTop.top_ne_coe hval
  have hvalUntop :
      ((ρ ⟨single γ a, hG₁.single_mem γ a⟩ : G₂) : HahnProduct Γ₂ A₂).valUntop hne =
        hρ.rankIso γ :=
    WithTop.coe_inj.mp ((coe_valUntop hne).trans hval)
  have hlead := apply_valUntop_ne_zero hne
  rw [hvalUntop] at hlead
  exact hlead ha

/-- For `hρ : IsValPresEquiv ρ` between Hahn groups, the induced component map
`inducedCompAddHom` is surjective. -/
theorem inducedCompAddHom_surjective
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) (γ : Γ₁) :
    Function.Surjective (inducedCompAddHom hG₁ hG₂ hρ γ) := by
  intro b
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨0, (inducedCompAddHom hG₁ hG₂ hρ γ).map_zero⟩
  · let y : G₂ := ⟨single (hρ.rankIso γ) b, hG₂.single_mem (hρ.rankIso γ) b⟩
    let g : G₁ := ρ.symm y
    have hvg : (g : HahnProduct Γ₁ A₁).val = γ := by
      have hspec := hρ.rankIso_spec g
      rw [ρ.apply_symm_apply] at hspec
      change WithTop.map hρ.rankIso (g : HahnProduct Γ₁ A₁).val =
        (single (hρ.rankIso γ) b).val at hspec
      rw [val_single hb0] at hspec
      have hgne : (g : HahnProduct Γ₁ A₁) ≠ 0 := by
        intro h0
        rw [h0, val_zero, WithTop.map_top] at hspec
        exact WithTop.top_ne_coe hspec
      rw [← coe_valUntop hgne, WithTop.map_coe, WithTop.coe_inj] at hspec
      rw [← coe_valUntop hgne, hρ.rankIso.injective hspec]
    let a : A₁ γ := (g : HahnProduct Γ₁ A₁) γ
    refine ⟨a, ?_⟩
    let r : G₁ := g - ⟨single γ a, hG₁.single_mem γ a⟩
    have hrval : (γ : WithTop Γ₁) < (r : HahnProduct Γ₁ A₁).val := sub_single_val_gt hG₁ hvg
    have hρrval : (hρ.rankIso γ : WithTop Γ₂) < ((ρ r : G₂) : HahnProduct Γ₂ A₂).val := by
      rw [← hρ.rankIso_spec r]
      exact (withTop_map_lt_iff hρ.rankIso).mpr hrval
    have hcoeff0 : ((ρ r : G₂) : HahnProduct Γ₂ A₂) (hρ.rankIso γ) = 0 :=
      apply_eq_zero_of_lt_val hρrval
    have hsub : ρ r = y - ρ ⟨single γ a, hG₁.single_mem γ a⟩ := by
      change ρ (g - ⟨single γ a, hG₁.single_mem γ a⟩) = _
      rw [map_sub, ρ.apply_symm_apply]
    rw [hsub, AddSubgroup.coe_sub, HahnProduct.sub_apply] at hcoeff0
    change (single (hρ.rankIso γ) b) (hρ.rankIso γ) -
      inducedCompAddHom hG₁ hG₂ hρ γ a = 0 at hcoeff0
    rw [single_apply_same] at hcoeff0
    exact (sub_eq_zero.mp hcoeff0).symm

/-- Induced skeleton isomorphism `SkeletonIso Γ₁ A₁ Γ₂ A₂` attached to a valuation-preserving
isomorphism `ρ : G₁ ≃+ G₂` between Hahn groups (`lemma:induced-autom-skeleton`). -/
@[expose]
noncomputable def inducedSkeletonIso
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) : SkeletonIso Γ₁ A₁ Γ₂ A₂ where
  rank := hρ.rankIso
  comp γ := AddEquiv.ofBijective (inducedCompAddHom hG₁ hG₂ hρ γ)
    ⟨inducedCompAddHom_injective hG₁ hG₂ hρ γ, inducedCompAddHom_surjective hG₁ hG₂ hρ γ⟩

@[simp]
theorem inducedSkeletonIso_rank
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) :
    (inducedSkeletonIso hG₁ hG₂ hρ).rank = hρ.rankIso := by
  rfl

@[simp]
theorem inducedSkeletonIso_comp
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) (γ : Γ₁) (a : A₁ γ) :
    (inducedSkeletonIso hG₁ hG₂ hρ).comp γ a =
      ((ρ ⟨single γ a, hG₁.single_mem γ a⟩ : G₂) : HahnProduct Γ₂ A₂) (hρ.rankIso γ) := by
  rfl

/-- For any nonzero element `a : A₁ γ`, the image of the single-coordinate element `single γ a`
under a valuation-preserving isomorphism `ρ : G₁ ≃+ G₂` has valuation equal to the rank image
`(inducedSkeletonIso hG₁ hG₂ hρ).rank γ`. -/
theorem inducedSkeletonIso_rank_single
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ) {γ : Γ₁} {a : A₁ γ} (ha : a ≠ 0) :
    ((ρ ⟨single γ a, hG₁.single_mem γ a⟩ : G₂) : HahnProduct Γ₂ A₂).val =
      ((inducedSkeletonIso hG₁ hG₂ hρ).rank γ : WithTop Γ₂) := by
  rw [inducedSkeletonIso_rank, ← hρ.rankIso_spec]
  change WithTop.map hρ.rankIso (single γ a).val = _
  rw [val_single ha, WithTop.map_coe]

/-- Group homomorphism `valAutSubgroup G →* SkeletonAut Γ A` sending each valuation-preserving
automorphism to its induced skeleton automorphism (`lemma:induced-autom-skeleton`). -/
@[expose]
noncomputable def inducedSkeletonAutHom [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    valAutSubgroup G →* SkeletonAut Γ A where
  toFun σ :=
    { rank := valAutRankHom hG σ
      comp γ := AddEquiv.ofBijective
        ({ toFun a := ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A)
            (valAutRankHom hG σ γ)
           map_zero' := by
            have hz : (⟨single γ (0 : A γ), hG.single_mem γ 0⟩ : G) = 0 := by ext δ; simp
            rw [hz, map_zero, ZeroMemClass.coe_zero, HahnProduct.zero_apply]
           map_add' a b := by
            have hadd : (⟨single γ (a + b), hG.single_mem γ (a + b)⟩ : G) =
                ⟨single γ a, hG.single_mem γ a⟩ + ⟨single γ b, hG.single_mem γ b⟩ := by
              ext δ; simp
            rw [hadd, map_add, AddSubgroup.coe_add, HahnProduct.add_apply] } :
          A γ →+ A (valAutRankHom hG σ γ))
        (by
          have hrank : valAutRankHom hG σ = σ.2.rankIso :=
            valAutRankHom_eq hG σ σ.2.rankIso_spec
          have hbij : ∀ (τ : Γ ≃o Γ) (hτ : τ = σ.2.rankIso),
              Function.Bijective (fun a : A γ ↦
                ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) (τ γ)) := by
            rintro τ rfl
            exact ⟨inducedCompAddHom_injective hG hG σ.2 γ,
              inducedCompAddHom_surjective hG hG σ.2 γ⟩
          exact hbij (valAutRankHom hG σ) hrank) }
  map_one' := by
    have hr : valAutRankHom hG 1 = OrderIso.refl Γ := (valAutRankHom hG).map_one
    refine SkeletonIso.ext hr fun γ a ↦ ?_
    have helper : ∀ (δ : Γ) (hδ : δ = γ),
        (single γ a) δ = fiberCast A hδ.symm a := by
      intro δ hδ
      subst hδ
      simp
    exact helper (valAutRankHom hG 1 γ) (DFunLike.congr_fun hr γ)
  map_mul' σ₁ σ₂ := by
    have hr : valAutRankHom hG (σ₁ * σ₂) =
        (valAutRankHom hG σ₂).trans (valAutRankHom hG σ₁) := (valAutRankHom hG).map_mul σ₁ σ₂
    refine SkeletonIso.ext hr fun γ a ↦ ?_
    have h1 : valAutRankHom hG σ₁ = σ₁.2.rankIso := valAutRankHom_eq hG σ₁ σ₁.2.rankIso_spec
    have h2 : valAutRankHom hG σ₂ = σ₂.2.rankIso := valAutRankHom_eq hG σ₂ σ₂.2.rankIso_spec
    let δ := valAutRankHom hG σ₂ γ
    let b : A δ := ((σ₂.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) δ
    let r : G := σ₂.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ - ⟨single δ b, hG.single_mem δ b⟩
    have hrval : (δ : WithTop Γ) < (r : HahnProduct Γ A).val := by
      by_cases ha : a = 0
      · subst ha
        have hzero : (⟨single γ (0 : A γ), hG.single_mem γ 0⟩ : G) = 0 := by
          ext ε; simp
        have hb0 : b = 0 := by
          dsimp only [b]
          rw [hzero, map_zero, ZeroMemClass.coe_zero, HahnProduct.zero_apply]
        have hr0 : r = 0 := by
          dsimp only [r]
          rw [hzero, map_zero, hb0]
          ext ε; simp
        rw [hr0, ZeroMemClass.coe_zero, val_zero]
        exact WithTop.coe_lt_top δ
      · have hval2 : ((σ₂.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A).val =
            δ := by
          rw [show δ = σ₂.2.rankIso γ from DFunLike.congr_fun h2 γ, ← σ₂.2.rankIso_spec]
          change WithTop.map σ₂.2.rankIso (single γ a).val = _
          rw [val_single ha, WithTop.map_coe]
        exact sub_single_val_gt hG hval2
    have hσ₁r : (valAutRankHom hG σ₁ δ : WithTop Γ) <
        ((σ₁.1.toAdd r : G) : HahnProduct Γ A).val := by
      rw [DFunLike.congr_fun h1 δ, ← σ₁.2.rankIso_spec]
      exact (withTop_map_lt_iff σ₁.2.rankIso).mpr hrval
    have hcoeff0 : ((σ₁.1.toAdd r : G) : HahnProduct Γ A) (valAutRankHom hG σ₁ δ) = 0 :=
      apply_eq_zero_of_lt_val hσ₁r
    have hmul_sub : σ₁.1.toAdd r =
        (σ₁ * σ₂).1.toAdd ⟨single γ a, hG.single_mem γ a⟩ -
          σ₁.1.toAdd ⟨single δ b, hG.single_mem δ b⟩ := by
      dsimp only [r]
      rw [map_sub]
      rfl
    rw [hmul_sub, AddSubgroup.coe_sub, HahnProduct.sub_apply, sub_eq_zero] at hcoeff0
    have hstep : valAutRankHom hG (σ₁ * σ₂) γ = valAutRankHom hG σ₁ δ :=
      DFunLike.congr_fun hr γ
    have helper : ∀ (ε : Γ) (hε : ε = valAutRankHom hG σ₁ δ),
        ((σ₁ * σ₂).1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G).1 ε =
          fiberCast A hε.symm
            ((σ₁.1.toAdd ⟨single δ b, hG.single_mem δ b⟩ : G).1 (valAutRankHom hG σ₁ δ)) := by
      intro ε hε
      subst hε
      simpa using hcoeff0
    exact helper (valAutRankHom hG (σ₁ * σ₂) γ) hstep

@[simp]
theorem inducedSkeletonAutHom_rank [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) (σ : valAutSubgroup G) :
    (inducedSkeletonAutHom hG σ).rank = valAutRankHom hG σ := by
  rfl

@[simp]
theorem inducedSkeletonAutHom_comp [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G)
    (σ : valAutSubgroup G) (γ : Γ) (a : A γ) :
    (inducedSkeletonAutHom hG σ).comp γ a =
      ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A)
        (valAutRankHom hG σ γ) := by
  rfl

end InducedSkeleton

section OrderedAndArchimedean

variable {Γ : Type*} {A : Γ → Type*} [LinearOrder Γ] [∀ γ, AddCommGroup (A γ)]
  [∀ γ, LinearOrder (A γ)] [∀ γ, IsOrderedAddMonoid (A γ)]

omit [∀ γ, IsOrderedAddMonoid (A γ)] in
private lemma nsmul_abs_lex_val_ge (x : Lex (HahnProduct Γ A)) (n : ℕ) :
    (ofLex |x|).val ≤ (ofLex (n • |x|)).val := by
  rw [le_val_iff_forall]
  intro γ hγ
  have h0 : ofLex |x| γ = 0 := apply_eq_zero_of_lt_val hγ
  change n • ofLex |x| γ = 0
  rw [h0, smul_zero]

/-- Archimedean valuation characterization: when every component `A γ` is Archimedean,
`x.val ≤ y.val` holds if and only if `|y| ≤ n • |x|` for some `n : ℕ`. -/
theorem val_le_iff_exists_abs_le_nsmul [∀ γ, Archimedean (A γ)]
    (x y : Lex (HahnProduct Γ A)) :
    (ofLex x).val ≤ (ofLex y).val ↔ ∃ n : ℕ, |y| ≤ n • |x| := by
  constructor
  · intro hle
    rcases eq_or_ne (ofLex y) 0 with hy0 | hy
    · refine ⟨0, ?_⟩
      have hy0' : y = 0 := ofLex.injective hy0
      subst hy0'
      simp
    · have hx : ofLex x ≠ 0 := by
        intro hx0
        rw [hx0, val_zero] at hle
        exact (WithTop.coe_lt_top ((ofLex y).valUntop hy)).not_ge
          (hle.trans_eq (coe_valUntop hy).symm)
      rcases hle.eq_or_lt with heq | hlt
      · let γ := (ofLex x).valUntop hx
        have hγy : (ofLex y).valUntop hy = γ :=
          WithTop.coe_inj.mp ((coe_valUntop hy).trans (heq.symm.trans (coe_valUntop hx).symm))
        have hxpos : 0 < ofLex |x| γ := by
          have h0 : 0 < |x| := abs_pos.mpr fun h ↦ hx (congrArg ofLex h)
          have hlead := (pos_iff_apply_valUntop_pos (abs_lex_ne_zero hx)).mp h0
          rwa [valUntop_abs_lex hx] at hlead
        obtain ⟨m, hm⟩ := Archimedean.arch (ofLex |y| γ) hxpos
        refine ⟨m + 1, ?_⟩
        apply le_of_lt
        rw [lex_lt_iff]
        refine ⟨γ, fun δ hδ ↦ ?_, ?_⟩
        · have hδx : (δ : WithTop Γ) < (ofLex x).val := by
            rw [← coe_valUntop hx, WithTop.coe_lt_coe]
            exact hδ
          have hδy : (δ : WithTop Γ) < (ofLex y).val := lt_of_lt_of_eq hδx heq
          have hdy : ofLex |y| δ = 0 := by
            by_contra hne
            have hmem : δ ∈ (ofLex |y|).support := (mem_support _ _).mpr hne
            rw [support_abs_lex, mem_support] at hmem
            exact hmem (apply_eq_zero_of_lt_val hδy)
          have hdx : ofLex |x| δ = 0 := by
            by_contra hne
            have hmem : δ ∈ (ofLex |x|).support := (mem_support _ _).mpr hne
            rw [support_abs_lex, mem_support] at hmem
            exact hmem (apply_eq_zero_of_lt_val hδx)
          change ofLex |y| δ = (m + 1) • ofLex |x| δ
          rw [hdy, hdx, smul_zero]
        · change ofLex |y| γ < (m + 1) • ofLex |x| γ
          rw [add_nsmul, one_nsmul]
          exact lt_of_le_of_lt hm (lt_add_of_pos_right _ hxpos)
      · exact ⟨1, (one_nsmul |x|).symm ▸ (abs_lex_lt_of_val_lt hlt).le⟩
  · rintro ⟨n, hle⟩
    by_contra! hlt
    have hval : (ofLex y).val < (ofLex (n • |x|)).val :=
      hlt.trans_le ((val_abs_lex x).symm.trans_le (nsmul_abs_lex_val_ge x n))
    have hlt_abs : |(n • |x|)| < |y| := abs_lex_lt_of_val_lt hval
    have hn_nonneg : 0 ≤ n • |x| := nsmul_nonneg (abs_nonneg x) n
    rw [abs_of_nonneg hn_nonneg] at hlt_abs
    exact lt_irrefl _ (hlt_abs.trans_le hle)

private lemma addEquiv_map_abs {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (e : G ≃+o G) (x : G) : e |x| = |e x| := by
  rcases le_total x 0 with hx | hx
  · have hex : e x ≤ 0 := by simpa using OrderHomClass.monotone e hx
    rw [abs_of_nonpos hx, map_neg, abs_of_nonpos hex]
  · have hex : 0 ≤ e x := by simpa using OrderHomClass.monotone e hx
    rw [abs_of_nonneg hx, abs_of_nonneg hex]

private lemma coe_lexSubgroup_abs {G : AddSubgroup (HahnProduct Γ A)} (g : lexSubgroup G) :
    ((|g| : lexSubgroup G) : Lex (HahnProduct Γ A)) = |(g : Lex (HahnProduct Γ A))| := by
  rcases le_total g 0 with h | h
  · have h' : (g : Lex (HahnProduct Γ A)) ≤ 0 := h
    rw [abs_of_nonpos h, AddSubgroup.coe_neg, abs_of_nonpos h']
  · have h' : 0 ≤ (g : Lex (HahnProduct Γ A)) := h
    rw [abs_of_nonneg h, abs_of_nonneg h']

/-- Under Archimedean components (even without `Nontrivial (A γ)` or `IsHahnGroup G`), every
order-preserving automorphism of `G` preserves and reflects the valuation preorder
(`rmk:oAut<vAut`). -/
theorem oAutSubgroup_val_le_iff [∀ γ, Archimedean (A γ)]
    (G : AddSubgroup (HahnProduct Γ A)) (σ : oAutSubgroup G) (x y : G) :
    (x : HahnProduct Γ A).val ≤ (y : HahnProduct Γ A).val ↔
      ((σ.1 x : G) : HahnProduct Γ A).val ≤ ((σ.1 y : G) : HahnProduct Γ A).val := by
  let e : lexSubgroup G ≃+o lexSubgroup G := oAutSubgroupMulEquivOrderAddMonoidIso G σ
  let lx : Lex (HahnProduct Γ A) := toLex (x : HahnProduct Γ A)
  let ly : Lex (HahnProduct Γ A) := toLex (y : HahnProduct Γ A)
  let lσx : Lex (HahnProduct Γ A) := toLex ((σ.1 x : G) : HahnProduct Γ A)
  let lσy : Lex (HahnProduct Γ A) := toLex ((σ.1 y : G) : HahnProduct Γ A)
  have hlx : (e (lexSubgroupEquiv G x) : Lex (HahnProduct Γ A)) = lσx := by
    rw [oAutSubgroupMulEquivOrderAddMonoidIso_apply, AddEquiv.symm_apply_apply,
      lexSubgroupEquiv_apply]
  have hly : (e (lexSubgroupEquiv G y) : Lex (HahnProduct Γ A)) = lσy := by
    rw [oAutSubgroupMulEquivOrderAddMonoidIso_apply, AddEquiv.symm_apply_apply,
      lexSubgroupEquiv_apply]
  rw [show (x : HahnProduct Γ A).val = (ofLex lx).val from rfl,
    show (y : HahnProduct Γ A).val = (ofLex ly).val from rfl,
    show ((σ.1 x : G) : HahnProduct Γ A).val = (ofLex lσx).val from rfl,
    show ((σ.1 y : G) : HahnProduct Γ A).val = (ofLex lσy).val from rfl,
    val_le_iff_exists_abs_le_nsmul lx ly, val_le_iff_exists_abs_le_nsmul lσx lσy]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hn' : |lexSubgroupEquiv G y| ≤ n • |lexSubgroupEquiv G x| := by
      rw [← Subtype.coe_le_coe, AddSubgroup.coe_nsmul, coe_lexSubgroup_abs, coe_lexSubgroup_abs,
        lexSubgroupEquiv_apply, lexSubgroupEquiv_apply]
      exact hn
    have hmap := OrderHomClass.monotone e hn'
    rw [map_nsmul, addEquiv_map_abs, addEquiv_map_abs] at hmap
    rw [← Subtype.coe_le_coe, AddSubgroup.coe_nsmul, coe_lexSubgroup_abs, coe_lexSubgroup_abs,
      hlx, hly] at hmap
    exact hmap
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hn' : |e (lexSubgroupEquiv G y)| ≤ n • |e (lexSubgroupEquiv G x)| := by
      rw [← Subtype.coe_le_coe, AddSubgroup.coe_nsmul, coe_lexSubgroup_abs, coe_lexSubgroup_abs,
        hlx, hly]
      exact hn
    have hmap := OrderHomClass.monotone e.symm hn'
    rw [map_nsmul, addEquiv_map_abs, addEquiv_map_abs,
      OrderAddMonoidIso.symm_apply_apply, OrderAddMonoidIso.symm_apply_apply] at hmap
    rw [← Subtype.coe_le_coe, AddSubgroup.coe_nsmul, coe_lexSubgroup_abs, coe_lexSubgroup_abs,
      lexSubgroupEquiv_apply, lexSubgroupEquiv_apply] at hmap
    exact hmap

/-- Under Archimedean nontrivial components, every order-preserving automorphism of a Hahn group
is valuation-preserving (`rmk:oAut<vAut`). -/
theorem oAutSubgroup_le_valAutSubgroup [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    oAutSubgroup G ≤ valAutSubgroup G := by
  intro σ hσ
  rw [mem_valAutSubgroup_iff_val_le_iff hG]
  exact oAutSubgroup_val_le_iff G ⟨σ, hσ⟩

/-- Induced ordered skeleton isomorphism for a valuation-preserving and order-preserving isomorphism
`ρ : G₁ ≃+ G₂` between Hahn groups with linearly ordered components
(`lemma:induced-autom-skeleton`). -/
@[expose]
noncomputable def inducedOrderSkeletonIso
    {Γ₁ Γ₂ : Type*} [LinearOrder Γ₁] [LinearOrder Γ₂]
    {A₁ : Γ₁ → Type*} {A₂ : Γ₂ → Type*}
    [∀ γ, AddCommGroup (A₁ γ)] [∀ γ, AddCommGroup (A₂ γ)]
    [∀ γ, LinearOrder (A₁ γ)] [∀ γ, LinearOrder (A₂ γ)]
    [∀ γ, IsOrderedAddMonoid (A₁ γ)] [∀ γ, IsOrderedAddMonoid (A₂ γ)]
    {G₁ : AddSubgroup (HahnProduct Γ₁ A₁)} {G₂ : AddSubgroup (HahnProduct Γ₂ A₂)}
    (hG₁ : IsHahnGroup G₁) (hG₂ : IsHahnGroup G₂)
    {ρ : G₁ ≃+ G₂} (hρ : IsValPresEquiv ρ)
    (hord : ∀ x : G₁, (0 : Lex (HahnProduct Γ₁ A₁)) < toLex (x : HahnProduct Γ₁ A₁) →
      (0 : Lex (HahnProduct Γ₂ A₂)) < toLex ((ρ x : G₂) : HahnProduct Γ₂ A₂)) :
    OrderSkeletonIso Γ₁ A₁ Γ₂ A₂ where
  rank := hρ.rankIso
  comp γ :=
    { toAddEquiv := (inducedSkeletonIso hG₁ hG₂ hρ).comp γ
      map_le_map_iff' := by
        intro a b
        change ((inducedSkeletonIso hG₁ hG₂ hρ).comp γ) a ≤
          ((inducedSkeletonIso hG₁ hG₂ hρ).comp γ) b ↔ a ≤ b
        rw [← sub_nonneg, ← map_sub]
        constructor
        · intro hsub
          by_contra hlt
          rw [not_le] at hlt
          have hdiff : a - b ≠ 0 := (sub_pos.mpr hlt).ne'
          have hpos : (0 : Lex (HahnProduct Γ₁ A₁)) <
              toLex ((⟨single γ (a - b), hG₁.single_mem γ (a - b)⟩ : G₁) :
                HahnProduct Γ₁ A₁) := by
            rw [lex_lt_iff]
            exact ⟨γ, fun δ hδ ↦ by simp [ofLex_zero, single_apply_of_ne hδ.ne], by
              simpa [ofLex_zero] using sub_pos.mpr hlt⟩
          have hρpos := hord ⟨single γ (a - b), hG₁.single_mem γ (a - b)⟩ hpos
          have hval : ((ρ ⟨single γ (a - b), hG₁.single_mem γ (a - b)⟩ : G₂) :
              HahnProduct Γ₂ A₂).val = (hρ.rankIso γ : WithTop Γ₂) := by
            rw [← hρ.rankIso_spec]
            change WithTop.map hρ.rankIso (single γ (a - b)).val = _
            rw [val_single hdiff, WithTop.map_coe]
          have hne : ((ρ ⟨single γ (a - b), hG₁.single_mem γ (a - b)⟩ : G₂) :
              HahnProduct Γ₂ A₂) ≠ 0 := by
            intro h0
            rw [h0, val_zero] at hval
            exact WithTop.top_ne_coe hval
          have huntop : ((ρ ⟨single γ (a - b), hG₁.single_mem γ (a - b)⟩ : G₂) :
              HahnProduct Γ₂ A₂).valUntop hne = hρ.rankIso γ :=
            WithTop.coe_inj.mp ((coe_valUntop hne).trans hval)
          have hlead := (pos_iff_apply_valUntop_pos hne).mp hρpos
          change 0 < ((ρ ⟨single γ (a - b), hG₁.single_mem γ (a - b)⟩ : G₂) :
              HahnProduct Γ₂ A₂) (((ρ ⟨single γ (a - b), hG₁.single_mem γ (a - b)⟩ : G₂) :
              HahnProduct Γ₂ A₂).valUntop hne) at hlead
          rw [huntop] at hlead
          have hlead' : 0 < ((inducedSkeletonIso hG₁ hG₂ hρ).comp γ) (a - b) := hlead
          have hneg' : ((inducedSkeletonIso hG₁ hG₂ hρ).comp γ) (a - b) ≤ 0 := by
            have heq : a - b = -(b - a) := by abel
            rw [heq, map_neg, neg_nonpos]
            exact hsub
          exact hlead'.not_ge hneg'
        · intro hsub
          rcases hsub.eq_or_lt with rfl | hlt
          · rw [sub_self, map_zero]
          · have hdiff : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
            have hpos : (0 : Lex (HahnProduct Γ₁ A₁)) <
                toLex ((⟨single γ (b - a), hG₁.single_mem γ (b - a)⟩ : G₁) :
                  HahnProduct Γ₁ A₁) := by
              rw [lex_lt_iff]
              exact ⟨γ, fun δ hδ ↦ by simp [ofLex_zero, single_apply_of_ne hδ.ne], by
                simpa [ofLex_zero] using sub_pos.mpr hlt⟩
            have hρpos := hord ⟨single γ (b - a), hG₁.single_mem γ (b - a)⟩ hpos
            have hval : ((ρ ⟨single γ (b - a), hG₁.single_mem γ (b - a)⟩ : G₂) :
                HahnProduct Γ₂ A₂).val = (hρ.rankIso γ : WithTop Γ₂) := by
              rw [← hρ.rankIso_spec]
              change WithTop.map hρ.rankIso (single γ (b - a)).val = _
              rw [val_single hdiff, WithTop.map_coe]
            have hne : ((ρ ⟨single γ (b - a), hG₁.single_mem γ (b - a)⟩ : G₂) :
                HahnProduct Γ₂ A₂) ≠ 0 := by
              intro h0
              rw [h0, val_zero] at hval
              exact WithTop.top_ne_coe hval
            have huntop : ((ρ ⟨single γ (b - a), hG₁.single_mem γ (b - a)⟩ : G₂) :
                HahnProduct Γ₂ A₂).valUntop hne = hρ.rankIso γ :=
              WithTop.coe_inj.mp ((coe_valUntop hne).trans hval)
            have hlead := (pos_iff_apply_valUntop_pos hne).mp hρpos
            change 0 < ((ρ ⟨single γ (b - a), hG₁.single_mem γ (b - a)⟩ : G₂) :
                HahnProduct Γ₂ A₂) (((ρ ⟨single γ (b - a), hG₁.single_mem γ (b - a)⟩ : G₂) :
                HahnProduct Γ₂ A₂).valUntop hne) at hlead
            rw [huntop] at hlead
            exact hlead.le }

/-- Induced ordered skeleton automorphism homomorphism `oAutSubgroup G →* OrderSkeletonAut Γ A`
under Archimedean nontrivial components. -/
@[expose]
noncomputable def oAutOrderSkeletonAutHom
    [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) :
    oAutSubgroup G →* OrderSkeletonAut Γ A where
  toFun σ :=
    let σv : valAutSubgroup G := ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩
    { rank := valAutRankHom hG σv
      comp γ :=
        { toAddEquiv := (inducedSkeletonAutHom hG σv).comp γ
          map_le_map_iff' {a b} := by
            have hrank : valAutRankHom hG σv = σv.2.rankIso :=
              valAutRankHom_eq hG σv σv.2.rankIso_spec
            have hord : ∀ (τ : Γ ≃o Γ) (hτ : τ = σv.2.rankIso),
                ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A) (τ γ) ≤
                  ((σ.1.toAdd ⟨single γ b, hG.single_mem γ b⟩ : G) : HahnProduct Γ A) (τ γ) ↔
                  a ≤ b := by
              rintro τ rfl
              exact ((inducedOrderSkeletonIso hG hG σv.2
                (mem_oAutSubgroup_iff_pos.mp σ.2)).comp γ).map_le_map_iff'
            exact hord (valAutRankHom hG σv) hrank } }
  map_one' := by
    apply OrderSkeletonAut.toSkeletonAutHom_injective
    change inducedSkeletonAutHom hG 1 = 1
    exact map_one _
  map_mul' σ₁ σ₂ := by
    apply OrderSkeletonAut.toSkeletonAutHom_injective
    simp only [OrderSkeletonAut.toSkeletonAutHom_apply]
    change (inducedSkeletonAutHom hG ⟨(σ₁ * σ₂).1, oAutSubgroup_le_valAutSubgroup hG (σ₁ * σ₂).2⟩) =
      (inducedSkeletonAutHom hG ⟨σ₁.1, oAutSubgroup_le_valAutSubgroup hG σ₁.2⟩) *
        (inducedSkeletonAutHom hG ⟨σ₂.1, oAutSubgroup_le_valAutSubgroup hG σ₂.2⟩)
    rw [← map_mul]
    rfl

@[simp]
theorem oAutOrderSkeletonAutHom_rank [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) (σ : oAutSubgroup G) :
    (oAutOrderSkeletonAutHom hG σ).rank =
      valAutRankHom hG ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩ := by
  rfl

@[simp]
theorem oAutOrderSkeletonAutHom_comp [∀ γ, Archimedean (A γ)] [∀ γ, Nontrivial (A γ)]
    {G : AddSubgroup (HahnProduct Γ A)} (hG : IsHahnGroup G) (σ : oAutSubgroup G)
    (γ : Γ) (a : A γ) :
    (oAutOrderSkeletonAutHom hG σ).comp γ a =
      ((σ.1.toAdd ⟨single γ a, hG.single_mem γ a⟩ : G) : HahnProduct Γ A)
        (valAutRankHom hG ⟨σ.1, oAutSubgroup_le_valAutSubgroup hG σ.2⟩ γ) := by
  rfl

end OrderedAndArchimedean

section NonArchimedeanCounterexample

private lemma halfStep_finSupport {x : hahnSumSubgroup ℤ (fun _ ↦ ℚ ×ₗ ℚ)} :
    { n : ℤ | toLex ((ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1))).2,
      (ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).1) ≠ 0 }.Finite := by
  let S := (x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).support
  have hS : S.Finite := x.2
  refine (hS.union (hS.image (· + 1))).subset ?_
  intro n hn
  by_contra hmem
  rw [Set.mem_union, Set.mem_image, not_or] at hmem
  have hn0 : (x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n = 0 := by
    by_contra hc
    exact hmem.1 ((mem_support _ _).mpr hc)
  have hn1 : (x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1) = 0 := by
    by_contra hc
    exact hmem.2 ⟨n - 1, (mem_support _ _).mpr hc, by ring⟩
  apply hn
  rw [hn0, hn1, ofLex_zero]
  rfl

private lemma halfStepInv_finSupport {x : hahnSumSubgroup ℤ (fun _ ↦ ℚ ×ₗ ℚ)} :
    { n : ℤ | toLex ((ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).2,
      (ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n + 1))).1) ≠ 0 }.Finite := by
  let S := (x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).support
  have hS : S.Finite := x.2
  refine (hS.union (hS.image (· - 1))).subset ?_
  intro n hn
  by_contra hmem
  rw [Set.mem_union, Set.mem_image, not_or] at hmem
  have hn0 : (x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n = 0 := by
    by_contra hc
    exact hmem.1 ((mem_support _ _).mpr hc)
  have hn1 : (x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n + 1) = 0 := by
    by_contra hc
    exact hmem.2 ⟨n + 1, (mem_support _ _).mpr hc, by ring⟩
  apply hn
  rw [hn0, hn1, ofLex_zero]
  rfl

/-- The half-step shift automorphism on `∐ ℤ, (ℚ ×ₗ ℚ)`, sending `(x_n, y_n)_{n ∈ ℤ}` to
`(y_{n-1}, x_n)_{n ∈ ℤ}`. -/
noncomputable def halfStepShiftAut :
    Multiplicative (AddAut (hahnSumSubgroup ℤ (fun _ ↦ ℚ ×ₗ ℚ))) :=
  Multiplicative.ofAdd
    { toFun := fun x ↦
        ⟨HahnProduct.mk
          (fun n ↦ toLex ((ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1))).2,
            (ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).1))
          (halfStep_finSupport.isPWO),
          halfStep_finSupport⟩
      invFun := fun x ↦
        ⟨HahnProduct.mk
          (fun n ↦ toLex ((ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).2,
            (ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n + 1))).1))
          (halfStepInv_finSupport.isPWO),
          halfStepInv_finSupport⟩
      left_inv := fun x ↦ by
        ext n
        apply ofLex.injective
        dsimp only
        simp only [HahnProduct.mk_apply, ofLex_toLex, add_sub_cancel_right]
      right_inv := fun x ↦ by
        ext n
        apply ofLex.injective
        dsimp only
        simp only [HahnProduct.mk_apply, ofLex_toLex, sub_add_cancel]
      map_add' := fun x y ↦ by
        ext n
        apply ofLex.injective
        ext <;> rfl }

/-- The half-step shift on `∐ ℤ, (ℚ ×ₗ ℚ)` is order-preserving yet fails to preserve the
canonical valuation, showing that the Archimedean hypothesis in `oAutSubgroup_le_valAutSubgroup`
cannot be dropped. -/
theorem halfStepShift_mem_oAut_notMem_valAut :
    halfStepShiftAut ∈ oAutSubgroup (hahnSumSubgroup ℤ (fun _ ↦ ℚ ×ₗ ℚ)) ∧
      halfStepShiftAut ∉ valAutSubgroup (hahnSumSubgroup ℤ (fun _ ↦ ℚ ×ₗ ℚ)) := by
  refine ⟨?_, ?_⟩
  · rw [mem_oAutSubgroup_iff_pos]
    intro g hg
    rw [lex_lt_iff] at hg ⊢
    obtain ⟨n, hlt, hn⟩ := hg
    simp only [ofLex_zero, HahnProduct.zero_apply] at hlt hn
    have hlt' : ∀ m < n, (0 : ℚ ×ₗ ℚ) = (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) m := fun m hm ↦
      hlt m hm
    rcases (Prod.Lex.lt_iff.mp hn) with hfst | ⟨hfst, hsnd⟩
    · refine ⟨n, fun m hm ↦ ?_, ?_⟩
      · have hm0 : (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) m = 0 := (hlt' m hm).symm
        have hm1 : (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (m - 1) = 0 :=
          (hlt' (m - 1) (by omega)).symm
        change toLex (0, 0) = toLex ((ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (m - 1))).2,
          (ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) m)).1)
        rw [hm0, hm1, ofLex_zero]
        rfl
      · have hn1 : (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1) = 0 :=
          (hlt' (n - 1) (by omega)).symm
        change toLex (0, 0) < toLex ((ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1))).2,
          (ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).1)
        rw [hn1, ofLex_zero, Prod.Lex.lt_iff]
        right
        exact ⟨rfl, hfst⟩
    · refine ⟨n + 1, fun m hm ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Int.le_of_lt_add_one hm) with hmn_eq | hmn
        · rw [hmn_eq]
          have hn1 : (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1) = 0 :=
            (hlt' (n - 1) (by omega)).symm
          change toLex (0, 0) = toLex ((ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1))).2,
            (ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).1)
          rw [hn1, ofLex_zero]
          apply ofLex.injective
          simp only [ofLex_zero] at hfst
          ext <;> [rfl; exact hfst]
        · have hm0 : (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) m = 0 := (hlt' m hmn).symm
          have hm1 : (g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (m - 1) = 0 :=
            (hlt' (m - 1) (by omega)).symm
          change toLex (0, 0) = toLex ((ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (m - 1))).2,
            (ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) m)).1)
          rw [hm0, hm1, ofLex_zero]
          rfl
      · change toLex (0, 0) < toLex ((ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n + 1 - 1))).2,
          (ofLex ((g : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n + 1))).1)
        rw [add_sub_cancel_right, Prod.Lex.lt_iff]
        left
        exact hsnd
  · intro hval
    obtain ⟨τ, hτ⟩ := hval
    let v10 : ℚ ×ₗ ℚ := toLex ((1 : ℚ), (0 : ℚ))
    let v01 : ℚ ×ₗ ℚ := toLex ((0 : ℚ), (1 : ℚ))
    let x : hahnSumSubgroup ℤ (fun _ ↦ ℚ ×ₗ ℚ) :=
      ⟨single (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 0 v10,
        single_mem_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 0 v10⟩
    let y : hahnSumSubgroup ℤ (fun _ ↦ ℚ ×ₗ ℚ) :=
      ⟨single (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 0 v01,
        single_mem_hahnSumSubgroup (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 0 v01⟩
    have hv10 : v10 ≠ 0 := by
      intro h; have := congrArg (fun p : ℚ ×ₗ ℚ ↦ (ofLex p).1) h; norm_num [v10] at this
    have hv01 : v01 ≠ 0 := by
      intro h; have := congrArg (fun p : ℚ ×ₗ ℚ ↦ (ofLex p).2) h; norm_num [v01] at this
    have hx_val : (x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).val = (0 : ℤ) := val_single hv10
    have hy_val : (y : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)).val = (0 : ℤ) := val_single hv01
    have hσx_eq : (halfStepShiftAut.toAdd x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) =
        single (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 0 v01 := by
      ext n
      apply ofLex.injective
      change ((ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1))).2,
          (ofLex ((x : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).1) =
        ofLex (single (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 0 v01 n)
      rcases eq_or_ne n 0 with rfl | hn
      · have hm1 : ((-1 : ℤ) ≠ 0) := by decide
        simp [x, single_apply_of_ne hm1, v10, v01]
      · rcases eq_or_ne (n - 1) 0 with h1 | h1
        · have hn1 : n = 1 := by omega
          subst hn1
          simp [x, single_apply_of_ne hn, v10, v01]
        · simp [x, single_apply_of_ne hn, single_apply_of_ne h1]
    have hσy_eq : (halfStepShiftAut.toAdd y : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) =
        single (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 1 v10 := by
      ext n
      apply ofLex.injective
      change ((ofLex ((y : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) (n - 1))).2,
          (ofLex ((y : HahnProduct ℤ (fun _ ↦ ℚ ×ₗ ℚ)) n)).1) =
        ofLex (single (Γ := ℤ) (A := fun _ ↦ ℚ ×ₗ ℚ) 1 v10 n)
      rcases eq_or_ne n 1 with rfl | hn1
      · have h0 : (1 : ℤ) ≠ 0 := by decide
        simp [y, single_apply_of_ne h0, v10, v01]
      · have hsub : n - 1 ≠ 0 := by omega
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [y, single_apply_of_ne hn1, v01]
        · simp [y, single_apply_of_ne hn1, single_apply_of_ne hn0, single_apply_of_ne hsub]
    have h1 := hτ x
    have h2 := hτ y
    rw [hx_val, WithTop.map_coe, hσx_eq, val_single hv01] at h1
    rw [hy_val, WithTop.map_coe, hσy_eq, val_single hv10] at h2
    have h01 : ((0 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) := h1.symm.trans h2
    exact absurd (WithTop.coe_inj.mp h01) (by decide)

end NonArchimedeanCounterexample

end Papers.arxiv_2302_06290
