module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Groups of Binary
   Operations and Binary $G$-Spaces", arXiv:2307.06256v1, https://arxiv.org/abs/2307.06256v1, DOI:
   https://doi.org/10.1016/j.topol.2015.12.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.Algebra.Group.Matrix
public import Papers.arxiv_2307_06256.BinaryOperations

/-!
# Binary Actions of Topological Monoids and Groups

This module formalizes Section 3 (*Binary Actions of Groups*) of Pavel S. Gevorgyan,
*Groups of Binary Operations and Binary $G$-Spaces*, `arXiv:2307.06256v1`, in Lean with standard
axioms.

A binary action `α : BinaryAction G X` of a topological monoid (or group) `G` on a topological space
`X` is a continuous ternary map `α : G × X × X → X` satisfying the right-nested composition law
`α (g * h) t x = α g t (α h t x)` and identity law `α 1 t x = x`. Fixing `g : G` yields a continuous
homomorphism `G →ₜ* ContinuousBinaryOp X`, which upgrades when `G` is a group to a continuous
homomorphism `G →ₜ* InvertibleBinaryOp X` for every topological space `X` without requiring local
compactness or separation hypotheses. Fixing `t : X` endows the slice copy `α.SliceSpace t` of `X`
with a continuous `G`-action `g • x = α g t x`.

Concrete examples include the twisted conjugation-multiplication binary action
`BinaryAction.conjMul` of any topological group `G` on itself (`α g h₁ h₂ = h₁ * g * h₁⁻¹ * h₂`) and
the affine binary action `BinaryAction.affineGL` of `GL(n, ℝ)` on `ℝⁿ`
(`α A x y = (1 - A) *ᵥ x + A *ᵥ y`), in both of which all induced slice `G`-actions are mutually
equivalent via `EquivariantHomeomorph`. Finally, for subsets `K ⊆ G` and `A ⊆ X`, the binary-action
image `α.setImageSet K A` (`KA`) preserves openness when `G` is a group and compactness when `A` is
compact and `K` is closed in compact `G`, specializing to `α.groupImageSet A` (`GA`) when
`K = Set.univ`.

## Main declarations

- `BinaryAction`: bundled continuous binary action of a topological monoid or group `G` on `X`, with
  `CoeFun`, `BinaryAction.mul_apply`, `BinaryAction.one_apply`, `BinaryAction.inv_apply_self`,
  `BinaryAction.apply_inv_self`, and `BinaryAction.continuous_uncurry`.
- `BinaryAction.conjMul`: binary action `(g, h₁, h₂) ↦ h₁ * g * h₁⁻¹ * h₂` of a topological group
  `G` on itself.
- `BinaryAction.affineGL`, `BinaryAction.affineGL_eq_add_mulVec_sub`,
  `BinaryAction.affineGL_zero_apply`: affine binary action
  `(A, x, y) ↦ (1 - A.val) *ᵥ x + A.val *ᵥ y` of `Matrix.GeneralLinearGroup (Fin n) ℝ` on
  `Fin n → ℝ`.
- `BinaryAction.toBinaryOp`, `BinaryAction.toBinaryOpMonoidHom`,
  `BinaryAction.continuous_toBinaryOp`, `BinaryAction.toBinaryOpContinuousMonoidHom`,
  `BinaryAction.toInvertibleBinaryOp`, `BinaryAction.toInvertibleBinaryOpMonoidHom`,
  `BinaryAction.continuous_toInvertibleBinaryOp`,
  `BinaryAction.toInvertibleBinaryOpContinuousMonoidHom`: continuous homomorphisms `g ↦ α_g` into
  `ContinuousBinaryOp X` (`C_2(X)`) and `InvertibleBinaryOp X` (`H_2(X)`).
- `BinaryAction.SliceSpace`, `BinaryAction.sliceSpaceHomeomorph`,
  `BinaryAction.instMulActionSliceSpace`, `BinaryAction.instContinuousSMulSliceSpace`: induced
  ordinary continuous `G`-action `α_t` on `X` for each parameter `t : X`.
- `BinaryAction.conjMulSliceEquivariantHomeomorph`,
  `BinaryAction.conjMulSliceInvEquivariantHomeomorph`,
  `BinaryAction.conjMulSliceTransEquivariantHomeomorph`,
  `BinaryAction.exists_conjMul_inv_conj_ne`: equivariant homeomorphisms among all slice actions of
  `BinaryAction.conjMul`, together with a finite compact Hausdorff counterexample to the uninverted
  conjugation direction.
- `BinaryAction.affineGLSliceEquivariantHomeomorph`,
  `BinaryAction.affineGLSliceTransEquivariantHomeomorph`: translation equivariant homeomorphisms
  among all slice actions of `BinaryAction.affineGL`.
- `BinaryAction.elemImageSet`, `BinaryAction.setImageSet`, `BinaryAction.groupImageSet`,
  `BinaryAction.setImageSet_eq_biUnion_sliceHomeomorph`, `BinaryAction.isOpen_setImageSet`,
  `BinaryAction.isCompact_setImageSet`, `BinaryAction.isOpen_and_isCompact_setImageSet`,
  `BinaryAction.isOpen_groupImageSet`, `BinaryAction.isCompact_groupImageSet`,
  `BinaryAction.isOpen_and_isCompact_groupImageSet`: subset images `gA`, `KA`, `GA` and preservation
  of open and compact sets.

## Source correspondence

Formalizes Section 3 of `arXiv:2307.06256v1` (compiled equation numbers):

- Section 3, Definition 2 (Eqs. (11)–(13)): `BinaryAction`, `BinaryAction.mul_apply`,
  `BinaryAction.one_apply`, `BinaryAction.inv_apply_self`, `BinaryAction.apply_inv_self`.
- Section 3, Example 2 (Eq. (14)):
  `BinaryAction.conjMul`, `BinaryAction.conjMul_def`, `BinaryAction.conjMul_apply`.
- Section 3, Example 3 (Eqs. (15)–(16)):
  `BinaryAction.affineGL`, `BinaryAction.affineGL_def`, `BinaryAction.affineGL_apply`,
  `BinaryAction.affineGL_eq_add_mulVec_sub`.
- Section 3, Proposition 3 (Eq. (17)):
  `BinaryAction.toBinaryOp`, `BinaryAction.toBinaryOpContinuousMonoidHom`,
  `BinaryAction.toInvertibleBinaryOp`, `BinaryAction.continuous_toInvertibleBinaryOp`,
  `BinaryAction.toInvertibleBinaryOpContinuousMonoidHom`.
- Section 3, Proposition 4 (Eq. (18)):
  `BinaryAction.SliceSpace`, `BinaryAction.sliceSpaceHomeomorph`,
  `BinaryAction.instMulActionSliceSpace`, `BinaryAction.instContinuousSMulSliceSpace`.
- Section 3, slice equivalences for Examples 2 and 3:
  `BinaryAction.conjMulSliceEquivariantHomeomorph`,
  `BinaryAction.conjMulSliceInvEquivariantHomeomorph`,
  `BinaryAction.conjMulSliceTransEquivariantHomeomorph`,
  `BinaryAction.exists_conjMul_inv_conj_ne`,
  `BinaryAction.affineGLSliceEquivariantHomeomorph`,
  `BinaryAction.affineGLSliceTransEquivariantHomeomorph`,
  `BinaryAction.affineGL_zero_apply`.
- Section 3, subset images `gA`, `KA`, `GA`, Theorem 7, and Corollary 3:
  `BinaryAction.elemImageSet`, `BinaryAction.setImageSet`,
  `BinaryAction.groupImageSet`, `BinaryAction.setImageSet_eq_biUnion_sliceHomeomorph`,
  `BinaryAction.isOpen_setImageSet`, `BinaryAction.isCompact_setImageSet`,
  `BinaryAction.isOpen_and_isCompact_setImageSet`, `BinaryAction.isOpen_groupImageSet`,
  `BinaryAction.isCompact_groupImageSet`, `BinaryAction.isOpen_and_isCompact_groupImageSet`.
-/

public section

open Set Topology
open scoped Matrix

namespace Papers.arxiv_2307_06256

/-! ### 1. Bundled binary actions of topological monoids and groups -/

/-- A continuous binary action of a topological monoid `G` on a topological space `X`, consisting of
a jointly continuous map `act : G → X → X → X` (viewed on `G × X × X`) satisfying
`act (g * h) t x = act g t (act h t x)` and `act 1 t x = x`. -/
structure BinaryAction (G X : Type*) [Monoid G] [TopologicalSpace G] [TopologicalSpace X] where
  /-- Underlying ternary action map `(g, t, x) ↦ α g t x`. -/
  act : G → X → X → X
  /-- Joint continuity of `(g, t, x) ↦ act g t x` on `G × X × X`. -/
  continuous_act : Continuous (fun p : G × X × X ↦ act p.1 p.2.1 p.2.2)
  /-- Right-nested multiplicativity `act (g * h) t x = act g t (act h t x)`. -/
  map_mul' : ∀ (g h : G) (t x : X), act (g * h) t x = act g t (act h t x)
  /-- Identity law `act 1 t x = x`. -/
  map_one' : ∀ (t x : X), act 1 t x = x

namespace BinaryAction

section Basic
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

/-- Underlying ternary function coercion for `BinaryAction G X`. -/
@[coe]
def coeFn (α : BinaryAction G X) : G → X → X → X := α.act

/-- `BinaryAction G X` coerces to functions `G → X → X → X`. -/
instance instCoeFun : CoeFun (BinaryAction G X) (fun _ ↦ G → X → X → X) where
  coe := coeFn

/-- The raw projection `BinaryAction.act` agrees with function coercion. -/
@[simp, grind =]
theorem act_eq_coe (α : BinaryAction G X) : α.act = ⇑α := by rfl

@[simp, grind =]
theorem coe_mk (act : G → X → X → X)
    (hcont : Continuous (fun p : G × X × X ↦ act p.1 p.2.1 p.2.2))
    (hmul : ∀ (g h : G) (t x : X), act (g * h) t x = act g t (act h t x))
    (hone : ∀ (t x : X), act 1 t x = x) :
    ⇑(⟨act, hcont, hmul, hone⟩ : BinaryAction G X) = act := by rfl

/-- Pointwise extensionality for binary actions (`BinaryAction.ext_iff` is generated alongside). -/
@[ext]
theorem ext {α β : BinaryAction G X} (h : ∀ (g : G) (t x : X), α g t x = β g t x) : α = β := by
  cases α
  cases β
  congr
  funext g t x
  exact h g t x

/-- Right-nested multiplicativity `(g * h)(t, x) = g(t, h(t, x))` of a binary action. -/
@[simp, grind =]
theorem mul_apply (α : BinaryAction G X) (g h : G) (t x : X) :
    α (g * h) t x = α g t (α h t x) :=
  α.map_mul' g h t x

/-- Identity law `1(t, x) = x` of a binary action. -/
@[simp, grind =]
theorem one_apply (α : BinaryAction G X) (t x : X) : α 1 t x = x :=
  α.map_one' t x

/-- Joint continuity of the uncurried ternary map `G × X × X → X` of `α : BinaryAction G X`. -/
@[fun_prop]
theorem continuous_uncurry (α : BinaryAction G X) :
    Continuous (fun p : G × X × X ↦ α p.1 p.2.1 p.2.2) :=
  α.continuous_act

/-- Joint continuity of `y ↦ α (fg y) (ft y) (fx y)` for continuous arguments. -/
@[fun_prop]
theorem continuous_comp {Y : Type*} [TopologicalSpace Y] (α : BinaryAction G X)
    {fg : Y → G} {ft fx : Y → X} (hg : Continuous fg) (ht : Continuous ft) (hx : Continuous fx) :
    Continuous (fun y ↦ α (fg y) (ft y) (fx y)) :=
  α.continuous_uncurry.comp (hg.prodMk (ht.prodMk hx))

end Basic

section GroupBasic
variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]

/-- Left cancellation of inverse elements at any fixed first coordinate `t : X`. -/
@[simp, grind =]
theorem inv_apply_self (α : BinaryAction G X) (g : G) (t x : X) :
    α g⁻¹ t (α g t x) = x := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

/-- Right cancellation of inverse elements at any fixed first coordinate `t : X`. -/
@[simp, grind =]
theorem apply_inv_self (α : BinaryAction G X) (g : G) (t x : X) :
    α g t (α g⁻¹ t x) = x := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

end GroupBasic

/-! ### 2. Concrete examples: twisted conjugation on `G` and affine `GL(n, ℝ)` action on `ℝⁿ` -/

section ConjMul

/-- Twisted conjugation-multiplication binary action of a topological group `G` on itself given by
`conjMul G g h₁ h₂ = h₁ * g * h₁⁻¹ * h₂`. -/
def conjMul (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    BinaryAction G G where
  act g h₁ h₂ := h₁ * g * h₁⁻¹ * h₂
  continuous_act := by fun_prop
  map_mul' g h h₁ h₂ := by group
  map_one' h₁ h₂ := by group

/-- Definitional formula for `BinaryAction.conjMul`. -/
theorem conjMul_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ⇑(conjMul G) = fun g h₁ h₂ ↦ h₁ * g * h₁⁻¹ * h₂ := by rfl

@[simp, grind =]
theorem conjMul_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g h₁ h₂ : G) : conjMul G g h₁ h₂ = h₁ * g * h₁⁻¹ * h₂ := by rfl

end ConjMul

section AffineGL

/-- Affine binary action of `Matrix.GeneralLinearGroup (Fin n) ℝ` (`GL(n, ℝ)`) on `Fin n → ℝ`
(`ℝⁿ`) given by `affineGL n A x y = (1 - A.val) *ᵥ x + A.val *ᵥ y`. -/
def affineGL (n : ℕ) :
    BinaryAction (Matrix.GeneralLinearGroup (Fin n) ℝ) (Fin n → ℝ) where
  act A x y := (1 - A.val) *ᵥ x + A.val *ᵥ y
  continuous_act := by
    have hA : Continuous
        (fun p : Matrix.GeneralLinearGroup (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1.val) :=
      Units.continuous_val.comp continuous_fst
    exact ((continuous_const.sub hA).matrix_mulVec (continuous_fst.comp continuous_snd)).add
      (hA.matrix_mulVec (continuous_snd.comp continuous_snd))
  map_mul' A B x y := by
    simp only [Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  map_one' x y := by
    simp

/-- Definitional formula for `BinaryAction.affineGL`. -/
theorem affineGL_def (n : ℕ) :
    ⇑(affineGL n) = fun A x y ↦ (1 - A.val) *ᵥ x + A.val *ᵥ y := by rfl

@[simp, grind =]
theorem affineGL_apply (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) ℝ) (x y : Fin n → ℝ) :
    affineGL n A x y = (1 - A.val) *ᵥ x + A.val *ᵥ y := by rfl

/-- Equivalent displacement form `affineGL n A x y = x + A.val *ᵥ (y - x)` of the affine binary
action of `GL(n, ℝ)` on `ℝⁿ`. -/
theorem affineGL_eq_add_mulVec_sub (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    affineGL n A x y = x + A.val *ᵥ (y - x) := by
  rw [affineGL_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
  abel

/-- Every point `x : Fin n → ℝ` satisfies `affineGL n A x x = x`. -/
theorem affineGL_self (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    affineGL n A x x = x := by
  rw [affineGL_eq_add_mulVec_sub, sub_self, Matrix.mulVec_zero, add_zero]

end AffineGL

/-! ### 3. Continuous homomorphisms into `ContinuousBinaryOp X` and `InvertibleBinaryOp X` -/

section ToBinaryOp
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

/-- The continuous binary operation `α_g : ContinuousBinaryOp X` (`(t, x) ↦ α g t x`) associated
with a monoid element `g : G`. -/
def toBinaryOp (α : BinaryAction G X) (g : G) : ContinuousBinaryOp X :=
  ⟨⟨fun p : X × X ↦ α g p.1 p.2,
    α.continuous_comp continuous_const continuous_fst continuous_snd⟩⟩

/-- Definitional formula for `BinaryAction.toBinaryOp`. -/
theorem toBinaryOp_def (α : BinaryAction G X) (g : G) :
    α.toBinaryOp g =
      ⟨⟨fun p : X × X ↦ α g p.1 p.2,
        α.continuous_comp continuous_const continuous_fst continuous_snd⟩⟩ := by rfl

@[simp, grind =]
theorem toBinaryOp_apply (α : BinaryAction G X) (g : G) (p : X × X) :
    α.toBinaryOp g p = α g p.1 p.2 := by rfl

@[simp, grind =]
theorem toBinaryOp_one (α : BinaryAction G X) : α.toBinaryOp 1 = 1 := by
  ext t x
  simp

@[simp, grind =]
theorem toBinaryOp_mul (α : BinaryAction G X) (g h : G) :
    α.toBinaryOp (g * h) = α.toBinaryOp g * α.toBinaryOp h := by
  ext t x
  simp

/-- Monoid homomorphism `G →* ContinuousBinaryOp X` sending `g ↦ α.toBinaryOp g`. -/
def toBinaryOpMonoidHom (α : BinaryAction G X) : G →* ContinuousBinaryOp X where
  toFun := α.toBinaryOp
  map_one' := α.toBinaryOp_one
  map_mul' := α.toBinaryOp_mul

/-- Underlying-function formula for `BinaryAction.toBinaryOpMonoidHom`. -/
theorem toBinaryOpMonoidHom_def (α : BinaryAction G X) :
    ⇑α.toBinaryOpMonoidHom = α.toBinaryOp := by rfl

@[simp, grind =]
theorem toBinaryOpMonoidHom_apply (α : BinaryAction G X) (g : G) :
    α.toBinaryOpMonoidHom g = α.toBinaryOp g := by rfl

/-- The assignment `g ↦ α.toBinaryOp g` is continuous from `G` into `ContinuousBinaryOp X` equipped
with the compact-open topology, for every topological monoid `G` and topological space `X`. -/
@[fun_prop]
theorem continuous_toBinaryOp (α : BinaryAction G X) : Continuous α.toBinaryOp := by
  rw [ContinuousBinaryOp.isInducing_toContinuousMap.continuous_iff]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact α.continuous_uncurry

/-- Continuous monoid homomorphism `G →ₜ* ContinuousBinaryOp X` sending `g ↦ α.toBinaryOp g`. -/
def toBinaryOpContinuousMonoidHom (α : BinaryAction G X) : G →ₜ* ContinuousBinaryOp X where
  __ := α.toBinaryOpMonoidHom
  continuous_toFun := α.continuous_toBinaryOp

/-- Underlying `MonoidHom` of `BinaryAction.toBinaryOpContinuousMonoidHom`. -/
theorem toBinaryOpContinuousMonoidHom_def (α : BinaryAction G X) :
    α.toBinaryOpContinuousMonoidHom.toMonoidHom = α.toBinaryOpMonoidHom := by rfl

@[simp, grind =]
theorem toBinaryOpContinuousMonoidHom_apply (α : BinaryAction G X) (g : G) :
    α.toBinaryOpContinuousMonoidHom g = α.toBinaryOp g := by rfl

end ToBinaryOp

section ToInvertibleBinaryOp
variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]

/-- For a group `G`, each element `g : G` acts as an invertible continuous binary operation
`α_g : InvertibleBinaryOp X` (`H_2(X)`) with two-sided inverse `α_{g⁻¹}`. -/
def toInvertibleBinaryOp (α : BinaryAction G X) (g : G) : InvertibleBinaryOp X where
  toBinaryOp := α.toBinaryOp g
  invBinaryOp := α.toBinaryOp g⁻¹
  mul_inv := by rw [← α.toBinaryOp_mul, mul_inv_cancel, α.toBinaryOp_one]
  inv_mul := by rw [← α.toBinaryOp_mul, inv_mul_cancel, α.toBinaryOp_one]

/-- Definitional formula for `BinaryAction.toInvertibleBinaryOp`. -/
theorem toInvertibleBinaryOp_def (α : BinaryAction G X) (g : G) :
    (α.toInvertibleBinaryOp g).toBinaryOp = α.toBinaryOp g := by rfl

@[simp, grind =]
theorem toBinaryOp_toInvertibleBinaryOp (α : BinaryAction G X) (g : G) :
    (α.toInvertibleBinaryOp g).toBinaryOp = α.toBinaryOp g := by rfl

@[simp, grind =]
theorem invBinaryOp_toInvertibleBinaryOp (α : BinaryAction G X) (g : G) :
    (α.toInvertibleBinaryOp g).invBinaryOp = α.toBinaryOp g⁻¹ := by rfl

@[simp, grind =]
theorem toInvertibleBinaryOp_apply (α : BinaryAction G X) (g : G) (p : X × X) :
    α.toInvertibleBinaryOp g p = α g p.1 p.2 := by rfl

@[simp, grind =]
theorem toInvertibleBinaryOp_one (α : BinaryAction G X) :
    α.toInvertibleBinaryOp 1 = 1 := by
  ext t x
  simp

@[simp, grind =]
theorem toInvertibleBinaryOp_mul (α : BinaryAction G X) (g h : G) :
    α.toInvertibleBinaryOp (g * h) = α.toInvertibleBinaryOp g * α.toInvertibleBinaryOp h := by
  ext t x
  simp

@[simp, grind =]
theorem toInvertibleBinaryOp_inv (α : BinaryAction G X) (g : G) :
    α.toInvertibleBinaryOp g⁻¹ = (α.toInvertibleBinaryOp g)⁻¹ := by
  apply InvertibleBinaryOp.toBinaryOp_injective
  simp

/-- Group homomorphism `G →* InvertibleBinaryOp X` sending `g ↦ α.toInvertibleBinaryOp g`. -/
def toInvertibleBinaryOpMonoidHom (α : BinaryAction G X) : G →* InvertibleBinaryOp X where
  toFun := α.toInvertibleBinaryOp
  map_one' := α.toInvertibleBinaryOp_one
  map_mul' := α.toInvertibleBinaryOp_mul

/-- Underlying-function formula for `BinaryAction.toInvertibleBinaryOpMonoidHom`. -/
theorem toInvertibleBinaryOpMonoidHom_def (α : BinaryAction G X) :
    ⇑α.toInvertibleBinaryOpMonoidHom = α.toInvertibleBinaryOp := by rfl

@[simp, grind =]
theorem toInvertibleBinaryOpMonoidHom_apply (α : BinaryAction G X) (g : G) :
    α.toInvertibleBinaryOpMonoidHom g = α.toInvertibleBinaryOp g := by rfl

/-- Continuity of `g ↦ α.toInvertibleBinaryOp g` from `G` into `InvertibleBinaryOp X` (`H_2(X)`),
holding for every topological space `X` without local compactness or Hausdorffness assumptions. -/
@[fun_prop]
theorem continuous_toInvertibleBinaryOp (α : BinaryAction G X) :
    Continuous α.toInvertibleBinaryOp := by
  rw [InvertibleBinaryOp.isInducing_toBinaryOp.continuous_iff]
  exact α.continuous_toBinaryOp

/-- Continuous group homomorphism `G →ₜ* InvertibleBinaryOp X` sending `g ↦ α_g`, valid for every
group `G` with a topology and every topological space `X`. -/
def toInvertibleBinaryOpContinuousMonoidHom (α : BinaryAction G X) :
    G →ₜ* InvertibleBinaryOp X where
  __ := α.toInvertibleBinaryOpMonoidHom
  continuous_toFun := α.continuous_toInvertibleBinaryOp

/-- Underlying `MonoidHom` of `BinaryAction.toInvertibleBinaryOpContinuousMonoidHom`. -/
theorem toInvertibleBinaryOpContinuousMonoidHom_def (α : BinaryAction G X) :
    α.toInvertibleBinaryOpContinuousMonoidHom.toMonoidHom = α.toInvertibleBinaryOpMonoidHom := by
  rfl

@[simp, grind =]
theorem toInvertibleBinaryOpContinuousMonoidHom_apply (α : BinaryAction G X) (g : G) :
    α.toInvertibleBinaryOpContinuousMonoidHom g = α.toInvertibleBinaryOp g := by rfl

end ToInvertibleBinaryOp

/-! ### 4. Induced slice `G`-spaces `α.SliceSpace t` -/

/-- Type copy of `X` carrying the `t`-slice continuous `G`-action `g • x = α g t x` induced by a
binary action `α : BinaryAction G X` at a fixed parameter `t : X`. -/
@[ext]
structure SliceSpace {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    (α : BinaryAction G X) (t : X) where
  /-- Wrap a point of `X` into the `t`-slice `G`-space `α.SliceSpace t`. -/
  toSlice ::
  /-- Underlying point of `X` in `α.SliceSpace t`. -/
  ofSlice : X

section SliceSpaceAPI
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

@[simp]
theorem ofSlice_toSlice (α : BinaryAction G X) (t x : X) :
    (SliceSpace.toSlice (α := α) (t := t) x).ofSlice = x := by rfl

@[simp, grind =]
theorem toSlice_ofSlice {α : BinaryAction G X} {t : X} (x : α.SliceSpace t) :
    SliceSpace.toSlice x.ofSlice = x := by rfl

/-- `SliceSpace.ofSlice` is injective. -/
theorem ofSlice_injective (α : BinaryAction G X) (t : X) :
    Function.Injective (SliceSpace.ofSlice : α.SliceSpace t → X) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg SliceSpace.toSlice h

/-- Topology on `α.SliceSpace t` induced from `X` along `SliceSpace.ofSlice`. -/
instance instTopologicalSpaceSliceSpace (α : BinaryAction G X) (t : X) :
    TopologicalSpace (α.SliceSpace t) :=
  TopologicalSpace.induced SliceSpace.ofSlice inferInstance

/-- `SliceSpace.ofSlice` is topology-inducing. -/
theorem isInducing_ofSlice (α : BinaryAction G X) (t : X) :
    IsInducing (SliceSpace.ofSlice : α.SliceSpace t → X) := ⟨rfl⟩

/-- `SliceSpace.ofSlice` is a topological embedding into `X`. -/
theorem isEmbedding_ofSlice (α : BinaryAction G X) (t : X) :
    IsEmbedding (SliceSpace.ofSlice : α.SliceSpace t → X) :=
  ⟨α.isInducing_ofSlice t, α.ofSlice_injective t⟩

/-- `SliceSpace.ofSlice` is continuous. -/
@[fun_prop]
theorem continuous_ofSlice (α : BinaryAction G X) (t : X) :
    Continuous (SliceSpace.ofSlice : α.SliceSpace t → X) :=
  (α.isInducing_ofSlice t).continuous

/-- `SliceSpace.toSlice` is continuous. -/
@[fun_prop]
theorem continuous_toSlice (α : BinaryAction G X) (t : X) :
    Continuous (SliceSpace.toSlice : X → α.SliceSpace t) :=
  (α.isInducing_ofSlice t).continuous_iff.mpr continuous_id

/-- Canonical homeomorphism identifying `α.SliceSpace t` with `X`. -/
def sliceSpaceHomeomorph (α : BinaryAction G X) (t : X) : α.SliceSpace t ≃ₜ X where
  toFun := SliceSpace.ofSlice
  invFun := SliceSpace.toSlice
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := α.continuous_ofSlice t
  continuous_invFun := α.continuous_toSlice t

/-- Underlying-function formula for `BinaryAction.sliceSpaceHomeomorph`. -/
theorem sliceSpaceHomeomorph_def (α : BinaryAction G X) (t : X) :
    ⇑(α.sliceSpaceHomeomorph t) = SliceSpace.ofSlice := by rfl

@[simp, grind =]
theorem sliceSpaceHomeomorph_apply {α : BinaryAction G X} {t : X} (x : α.SliceSpace t) :
    α.sliceSpaceHomeomorph t x = x.ofSlice := by rfl

@[simp, grind =]
theorem sliceSpaceHomeomorph_symm_apply (α : BinaryAction G X) (t x : X) :
    (α.sliceSpaceHomeomorph t).symm x = SliceSpace.toSlice x := by rfl

/-- `α.SliceSpace t` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2SpaceSliceSpace [T2Space X] (α : BinaryAction G X) (t : X) :
    T2Space (α.SliceSpace t) :=
  (α.isEmbedding_ofSlice t).t2Space

/-- `α.SliceSpace t` is nonempty whenever `X` is nonempty. -/
instance instNonemptySliceSpace [Nonempty X] (α : BinaryAction G X) (t : X) :
    Nonempty (α.SliceSpace t) :=
  Nonempty.map SliceSpace.toSlice inferInstance

/-- Scalar multiplication `g • x = ⟨α g t x.ofSlice⟩` of `G` on `α.SliceSpace t`. -/
instance instSMulSliceSpace (α : BinaryAction G X) (t : X) : SMul G (α.SliceSpace t) where
  smul g x := ⟨α g t x.ofSlice⟩

@[simp, grind =]
theorem ofSlice_smul {α : BinaryAction G X} {t : X} (g : G) (x : α.SliceSpace t) :
    (g • x).ofSlice = α g t x.ofSlice := by rfl

@[simp, grind =]
theorem toSlice_smul (α : BinaryAction G X) (t : X) (g : G) (x : X) :
    g • (SliceSpace.toSlice x : α.SliceSpace t) = SliceSpace.toSlice (α g t x) := by rfl

/-- The `t`-slice map `(g, x) ↦ α g t x` defines a monoid action of `G` on `α.SliceSpace t`. -/
instance instMulActionSliceSpace (α : BinaryAction G X) (t : X) :
    MulAction G (α.SliceSpace t) where
  one_smul x := by ext; simp
  mul_smul g h x := by ext; simp

/-- The induced `t`-slice action of `G` on `α.SliceSpace t` is jointly continuous. -/
instance instContinuousSMulSliceSpace (α : BinaryAction G X) (t : X) :
    ContinuousSMul G (α.SliceSpace t) where
  continuous_smul := by
    rw [(α.isInducing_ofSlice t).continuous_iff]
    exact α.continuous_comp continuous_fst continuous_const
      ((α.continuous_ofSlice t).comp continuous_snd)

end SliceSpaceAPI

/-! ### 5. Equivalences of induced slice actions for `conjMul` and `affineGL` -/

section ConjMulSlices
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation `x ↦ ⟨h * x.ofSlice * h⁻¹⟩` is a `G`-equivariant homeomorphism from the identity
slice `(conjMul G).SliceSpace 1` to `(conjMul G).SliceSpace h`. -/
def conjMulSliceEquivariantHomeomorph (h : G) :
    EquivariantHomeomorph G ((conjMul G).SliceSpace 1) ((conjMul G).SliceSpace h) where
  toHomeomorph :=
    { toFun := fun x ↦ ⟨h * x.ofSlice * h⁻¹⟩
      invFun := fun y ↦ ⟨h⁻¹ * y.ofSlice * h⟩
      left_inv := fun x ↦ by ext; simp; group
      right_inv := fun y ↦ by ext; simp; group
      continuous_toFun := by
        rw [((conjMul G).isInducing_ofSlice h).continuous_iff]
        have hx := (conjMul G).continuous_ofSlice 1
        fun_prop
      continuous_invFun := by
        rw [((conjMul G).isInducing_ofSlice 1).continuous_iff]
        have hy := (conjMul G).continuous_ofSlice h
        fun_prop }
  map_smul' g x := by
    ext
    change h * (g • x).ofSlice * h⁻¹ = conjMul G g h (h * x.ofSlice * h⁻¹)
    rw [ofSlice_smul, conjMul_apply, conjMul_apply]
    group

/-- Definitional formula for `BinaryAction.conjMulSliceEquivariantHomeomorph`. -/
theorem conjMulSliceEquivariantHomeomorph_def (h : G) (x : (conjMul G).SliceSpace 1) :
    conjMulSliceEquivariantHomeomorph h x = ⟨h * x.ofSlice * h⁻¹⟩ := by rfl

@[simp, grind =]
theorem conjMulSliceEquivariantHomeomorph_apply (h : G) (x : (conjMul G).SliceSpace 1) :
    conjMulSliceEquivariantHomeomorph h x = ⟨h * x.ofSlice * h⁻¹⟩ := by rfl

/-- Underlying-point formula for `BinaryAction.conjMulSliceEquivariantHomeomorph`. -/
theorem ofSlice_conjMulSliceEquivariantHomeomorph (h : G) (x : (conjMul G).SliceSpace 1) :
    (conjMulSliceEquivariantHomeomorph h x).ofSlice = h * x.ofSlice * h⁻¹ := by rfl

/-- Inverse conjugation `x ↦ ⟨h⁻¹ * x.ofSlice * h⟩` is a `G`-equivariant homeomorphism from
`(conjMul G).SliceSpace h` to `(conjMul G).SliceSpace 1`. -/
def conjMulSliceInvEquivariantHomeomorph (h : G) :
    EquivariantHomeomorph G ((conjMul G).SliceSpace h) ((conjMul G).SliceSpace 1) :=
  (conjMulSliceEquivariantHomeomorph h).symm

/-- Definitional formula for `BinaryAction.conjMulSliceInvEquivariantHomeomorph`. -/
theorem conjMulSliceInvEquivariantHomeomorph_def (h : G) :
    conjMulSliceInvEquivariantHomeomorph h = (conjMulSliceEquivariantHomeomorph h).symm := by rfl

@[simp, grind =]
theorem conjMulSliceInvEquivariantHomeomorph_apply (h : G) (x : (conjMul G).SliceSpace h) :
    conjMulSliceInvEquivariantHomeomorph h x = ⟨h⁻¹ * x.ofSlice * h⟩ := by
  rw [conjMulSliceInvEquivariantHomeomorph_def, ← EquivariantHomeomorph.coe_toHomeomorph_symm]
  rfl

/-- Underlying-point formula for `BinaryAction.conjMulSliceInvEquivariantHomeomorph`. -/
theorem ofSlice_conjMulSliceInvEquivariantHomeomorph (h : G) (x : (conjMul G).SliceSpace h) :
    (conjMulSliceInvEquivariantHomeomorph h x).ofSlice = h⁻¹ * x.ofSlice * h := by
  simp

/-- All induced slice actions `{(conjMul G).SliceSpace h}_{h : G}` on a topological group `G` are
mutually `G`-equivariantly homeomorphic. -/
def conjMulSliceTransEquivariantHomeomorph (h₁ h₂ : G) :
    EquivariantHomeomorph G ((conjMul G).SliceSpace h₁) ((conjMul G).SliceSpace h₂) :=
  (conjMulSliceInvEquivariantHomeomorph h₁).trans (conjMulSliceEquivariantHomeomorph h₂)

/-- Definitional formula for `BinaryAction.conjMulSliceTransEquivariantHomeomorph`. -/
theorem conjMulSliceTransEquivariantHomeomorph_def (h₁ h₂ : G) :
    conjMulSliceTransEquivariantHomeomorph h₁ h₂ =
      (conjMulSliceInvEquivariantHomeomorph h₁).trans
        (conjMulSliceEquivariantHomeomorph h₂) := by rfl

@[simp, grind =]
theorem conjMulSliceTransEquivariantHomeomorph_apply (h₁ h₂ : G)
    (x : (conjMul G).SliceSpace h₁) :
    conjMulSliceTransEquivariantHomeomorph h₁ h₂ x =
      ⟨h₂ * (h₁⁻¹ * x.ofSlice * h₁) * h₂⁻¹⟩ := by
  rw [conjMulSliceTransEquivariantHomeomorph_def, EquivariantHomeomorph.trans_apply,
    conjMulSliceEquivariantHomeomorph_apply, conjMulSliceInvEquivariantHomeomorph_apply]

/-- Underlying-point formula for `BinaryAction.conjMulSliceTransEquivariantHomeomorph`. -/
theorem ofSlice_conjMulSliceTransEquivariantHomeomorph (h₁ h₂ : G)
    (x : (conjMul G).SliceSpace h₁) :
    (conjMulSliceTransEquivariantHomeomorph h₁ h₂ x).ofSlice =
      h₂ * (h₁⁻¹ * x.ofSlice * h₁) * h₂⁻¹ := by
  simp

end ConjMulSlices

section ConjMulCounterexample

namespace PermFin3Discrete

/-- Discrete topology `⊥` on the finite symmetric group `Equiv.Perm (Fin 3)`. -/
scoped instance instTopologicalSpace : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `Equiv.Perm (Fin 3)` with `⊥` has the discrete topology, making it a compact Hausdorff
topological group. -/
scoped instance instDiscreteTopology : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

end PermFin3Discrete

open scoped PermFin3Discrete

/-- On the compact Hausdorff discrete group `Equiv.Perm (Fin 3)`, the map `y ↦ h⁻¹ * y * h` is not
equivariant from the `1`-slice action to the `h`-slice action of `BinaryAction.conjMul`
(witnessing that `y ↦ h * y * h⁻¹` is required in the `1 → h` direction). -/
theorem exists_conjMul_inv_conj_ne :
    ∃ h g x : Equiv.Perm (Fin 3),
      (fun y ↦ h⁻¹ * y * h) (conjMul (Equiv.Perm (Fin 3)) g 1 x) ≠
        conjMul (Equiv.Perm (Fin 3)) g h ((fun y ↦ h⁻¹ * y * h) x) := by
  let h : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  refine ⟨h, g, 1, ?_⟩
  rw [conjMul_apply, conjMul_apply]
  intro heq
  have h0 : (h⁻¹ * (1 * g * 1⁻¹ * 1) * h) (0 : Fin 3) =
      (h * g * h⁻¹ * (h⁻¹ * 1 * h)) (0 : Fin 3) :=
    Equiv.congr_fun heq 0
  revert h0
  decide

end ConjMulCounterexample

section AffineGLSlices

/-- At the origin `0 : Fin n → ℝ`, the affine binary action `affineGL n` reduces to ordinary matrix
multiplication `A.val *ᵥ y`. -/
theorem affineGL_zero_apply (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) ℝ) (y : Fin n → ℝ) :
    affineGL n A 0 y = A.val *ᵥ y := by
  simp

/-- Translation `x ↦ ⟨x.ofSlice - a⟩` is a `GL(n, ℝ)`-equivariant homeomorphism from
`(affineGL n).SliceSpace a` to the linear `0`-slice `(affineGL n).SliceSpace 0`. -/
def affineGLSliceEquivariantHomeomorph (n : ℕ) (a : Fin n → ℝ) :
    EquivariantHomeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
      ((affineGL n).SliceSpace a) ((affineGL n).SliceSpace 0) where
  toHomeomorph :=
    { toFun := fun x ↦ ⟨x.ofSlice - a⟩
      invFun := fun y ↦ ⟨y.ofSlice + a⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      continuous_toFun := by
        rw [((affineGL n).isInducing_ofSlice 0).continuous_iff]
        exact ((affineGL n).continuous_ofSlice a).sub continuous_const
      continuous_invFun := by
        rw [((affineGL n).isInducing_ofSlice a).continuous_iff]
        exact ((affineGL n).continuous_ofSlice 0).add continuous_const }
  map_smul' A x := by
    change SliceSpace.toSlice ((A • x).ofSlice - a) =
      A • (SliceSpace.toSlice (x.ofSlice - a) : (affineGL n).SliceSpace 0)
    rw [ofSlice_smul, toSlice_smul, affineGL_eq_add_mulVec_sub, affineGL_zero_apply,
      add_sub_cancel_left]

/-- Definitional formula for `BinaryAction.affineGLSliceEquivariantHomeomorph`. -/
theorem affineGLSliceEquivariantHomeomorph_def (n : ℕ) (a : Fin n → ℝ)
    (x : (affineGL n).SliceSpace a) :
    affineGLSliceEquivariantHomeomorph n a x = ⟨x.ofSlice - a⟩ := by rfl

@[simp, grind =]
theorem affineGLSliceEquivariantHomeomorph_apply (n : ℕ) (a : Fin n → ℝ)
    (x : (affineGL n).SliceSpace a) :
    affineGLSliceEquivariantHomeomorph n a x = ⟨x.ofSlice - a⟩ := by rfl

/-- Underlying-point formula for `BinaryAction.affineGLSliceEquivariantHomeomorph`. -/
theorem ofSlice_affineGLSliceEquivariantHomeomorph (n : ℕ) (a : Fin n → ℝ)
    (x : (affineGL n).SliceSpace a) :
    (affineGLSliceEquivariantHomeomorph n a x).ofSlice = x.ofSlice - a := by rfl

/-- All induced slice actions `{(affineGL n).SliceSpace a}_{a : Fin n → ℝ}` of `GL(n, ℝ)` on `ℝⁿ`
are mutually `GL(n, ℝ)`-equivariantly homeomorphic via translation `x ↦ x - a₁ + a₂`. -/
def affineGLSliceTransEquivariantHomeomorph (n : ℕ) (a₁ a₂ : Fin n → ℝ) :
    EquivariantHomeomorph (Matrix.GeneralLinearGroup (Fin n) ℝ)
      ((affineGL n).SliceSpace a₁) ((affineGL n).SliceSpace a₂) :=
  (affineGLSliceEquivariantHomeomorph n a₁).trans (affineGLSliceEquivariantHomeomorph n a₂).symm

/-- Definitional formula for `BinaryAction.affineGLSliceTransEquivariantHomeomorph`. -/
theorem affineGLSliceTransEquivariantHomeomorph_def (n : ℕ) (a₁ a₂ : Fin n → ℝ) :
    affineGLSliceTransEquivariantHomeomorph n a₁ a₂ =
      (affineGLSliceEquivariantHomeomorph n a₁).trans
        (affineGLSliceEquivariantHomeomorph n a₂).symm := by rfl

@[simp, grind =]
theorem affineGLSliceTransEquivariantHomeomorph_apply (n : ℕ) (a₁ a₂ : Fin n → ℝ)
    (x : (affineGL n).SliceSpace a₁) :
    affineGLSliceTransEquivariantHomeomorph n a₁ a₂ x = ⟨x.ofSlice - a₁ + a₂⟩ := by
  rw [affineGLSliceTransEquivariantHomeomorph_def, EquivariantHomeomorph.trans_apply,
    ← EquivariantHomeomorph.coe_toHomeomorph_symm]
  rfl

/-- Underlying-point formula for `BinaryAction.affineGLSliceTransEquivariantHomeomorph`. -/
theorem ofSlice_affineGLSliceTransEquivariantHomeomorph (n : ℕ) (a₁ a₂ : Fin n → ℝ)
    (x : (affineGL n).SliceSpace a₁) :
    (affineGLSliceTransEquivariantHomeomorph n a₁ a₂ x).ofSlice = x.ofSlice - a₁ + a₂ := by
  simp

end AffineGLSlices

/-! ### 6. Subset images `gA`, `KA`, `GA` and preservation of open and compact sets -/

section SubsetImagesMonoid
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]

/-- Image `gA = {α g a a' | a ∈ A, a' ∈ A}` of a subset `A : Set X` under an element `g : G`. -/
def elemImageSet (α : BinaryAction G X) (g : G) (A : Set X) : Set X :=
  {y | ∃ a ∈ A, ∃ a' ∈ A, α g a a' = y}

/-- Definitional formula for `BinaryAction.elemImageSet`. -/
theorem elemImageSet_def (α : BinaryAction G X) (g : G) (A : Set X) :
    α.elemImageSet g A = {y | ∃ a ∈ A, ∃ a' ∈ A, α g a a' = y} := by rfl

@[simp, grind =]
theorem mem_elemImageSet_iff {α : BinaryAction G X} {g : G} {A : Set X} {y : X} :
    y ∈ α.elemImageSet g A ↔ ∃ a ∈ A, ∃ a' ∈ A, α g a a' = y := Iff.rfl

/-- If `a ∈ A` and `a' ∈ A`, then `α g a a' ∈ α.elemImageSet g A`. -/
theorem apply_mem_elemImageSet (α : BinaryAction G X) (g : G) {A : Set X} {a a' : X}
    (ha : a ∈ A) (ha' : a' ∈ A) : α g a a' ∈ α.elemImageSet g A :=
  ⟨a, ha, a', ha', rfl⟩

/-- Image `KA = {α g a a' | g ∈ K, a ∈ A, a' ∈ A}` of `A : Set X` under a subset `K : Set G`. -/
def setImageSet (α : BinaryAction G X) (K : Set G) (A : Set X) : Set X :=
  {y | ∃ g ∈ K, ∃ a ∈ A, ∃ a' ∈ A, α g a a' = y}

/-- Definitional formula for `BinaryAction.setImageSet`. -/
theorem setImageSet_def (α : BinaryAction G X) (K : Set G) (A : Set X) :
    α.setImageSet K A = {y | ∃ g ∈ K, ∃ a ∈ A, ∃ a' ∈ A, α g a a' = y} := by rfl

@[simp, grind =]
theorem mem_setImageSet_iff {α : BinaryAction G X} {K : Set G} {A : Set X} {y : X} :
    y ∈ α.setImageSet K A ↔ ∃ g ∈ K, ∃ a ∈ A, ∃ a' ∈ A, α g a a' = y := Iff.rfl

/-- If `g ∈ K`, `a ∈ A`, and `a' ∈ A`, then `α g a a' ∈ α.setImageSet K A`. -/
theorem apply_mem_setImageSet (α : BinaryAction G X) {K : Set G} {A : Set X} {g : G} {a a' : X}
    (hg : g ∈ K) (ha : a ∈ A) (ha' : a' ∈ A) : α g a a' ∈ α.setImageSet K A :=
  ⟨g, hg, a, ha, a', ha', rfl⟩

/-- Full monoid/group image `GA = α.setImageSet Set.univ A = {α g a a' | g : G, a ∈ A, a' ∈ A}`. -/
def groupImageSet (α : BinaryAction G X) (A : Set X) : Set X :=
  α.setImageSet Set.univ A

/-- Definitional formula for `BinaryAction.groupImageSet`. -/
theorem groupImageSet_def (α : BinaryAction G X) (A : Set X) :
    α.groupImageSet A = α.setImageSet Set.univ A := by rfl

@[simp, grind =]
theorem mem_groupImageSet_iff {α : BinaryAction G X} {A : Set X} {y : X} :
    y ∈ α.groupImageSet A ↔ ∃ (g : G), ∃ a ∈ A, ∃ a' ∈ A, α g a a' = y := by
  simp [groupImageSet_def]

/-- If `a ∈ A` and `a' ∈ A`, then `α g a a' ∈ α.groupImageSet A` for every `g : G`. -/
theorem apply_mem_groupImageSet (α : BinaryAction G X) (g : G) {A : Set X} {a a' : X}
    (ha : a ∈ A) (ha' : a' ∈ A) : α g a a' ∈ α.groupImageSet A :=
  ⟨g, mem_univ g, a, ha, a', ha', rfl⟩

@[simp, grind =]
theorem singleton_setImageSet (α : BinaryAction G X) (g : G) (A : Set X) :
    α.setImageSet {g} A = α.elemImageSet g A := by
  ext y
  simp

/-- `α.setImageSet K A` decomposes as `⋃ g ∈ K, α.elemImageSet g A`. -/
theorem setImageSet_eq_biUnion_elemImageSet (α : BinaryAction G X) (K : Set G) (A : Set X) :
    α.setImageSet K A = ⋃ g ∈ K, α.elemImageSet g A := by
  ext y
  simp

@[simp, grind =]
theorem one_elemImageSet (α : BinaryAction G X) (A : Set X) :
    α.elemImageSet 1 A = A := by
  ext y
  constructor
  · rintro ⟨a, _, a', ha', rfl⟩
    simpa using ha'
  · exact fun hy ↦ ⟨y, hy, y, hy, α.one_apply y y⟩

/-- Every subset `A : Set X` is contained in its full binary-action image `α.groupImageSet A`. -/
theorem subset_groupImageSet (α : BinaryAction G X) (A : Set X) :
    A ⊆ α.groupImageSet A :=
  fun x hx ↦ ⟨1, mem_univ 1, x, hx, x, hx, α.one_apply x x⟩

@[simp]
theorem elemImageSet_empty (α : BinaryAction G X) (g : G) :
    α.elemImageSet g ∅ = ∅ := by
  ext y
  simp

@[simp]
theorem empty_setImageSet (α : BinaryAction G X) (A : Set X) :
    α.setImageSet ∅ A = ∅ := by
  ext y
  simp

@[simp]
theorem setImageSet_empty (α : BinaryAction G X) (K : Set G) :
    α.setImageSet K ∅ = ∅ := by
  ext y
  simp

@[simp]
theorem groupImageSet_empty (α : BinaryAction G X) :
    α.groupImageSet (∅ : Set X) = ∅ := by
  simp [groupImageSet_def]

@[simp]
theorem groupImageSet_univ (α : BinaryAction G X) :
    α.groupImageSet (Set.univ : Set X) = Set.univ :=
  eq_univ_of_univ_subset (α.subset_groupImageSet Set.univ)

/-- Monotonicity of `BinaryAction.elemImageSet` in `A`. -/
theorem elemImageSet_mono (α : BinaryAction G X) (g : G) {A₁ A₂ : Set X} (hA : A₁ ⊆ A₂) :
    α.elemImageSet g A₁ ⊆ α.elemImageSet g A₂ := by
  rintro y ⟨a, ha, a', ha', rfl⟩
  exact ⟨a, hA ha, a', hA ha', rfl⟩

/-- Monotonicity of `BinaryAction.setImageSet` in both `K` and `A`. -/
theorem setImageSet_mono (α : BinaryAction G X) {K₁ K₂ : Set G} {A₁ A₂ : Set X}
    (hK : K₁ ⊆ K₂) (hA : A₁ ⊆ A₂) :
    α.setImageSet K₁ A₁ ⊆ α.setImageSet K₂ A₂ := by
  rintro y ⟨g, hg, a, ha, a', ha', rfl⟩
  exact ⟨g, hK hg, a, hA ha, a', hA ha', rfl⟩

/-- Monotonicity of `BinaryAction.groupImageSet` in `A`. -/
theorem groupImageSet_mono (α : BinaryAction G X) {A₁ A₂ : Set X} (hA : A₁ ⊆ A₂) :
    α.groupImageSet A₁ ⊆ α.groupImageSet A₂ :=
  α.setImageSet_mono Subset.rfl hA

/-- `α.setImageSet K A` equals the ternary action image of `K ×ˢ (A ×ˢ A)`. -/
theorem setImageSet_eq_image_prod (α : BinaryAction G X) (K : Set G) (A : Set X) :
    α.setImageSet K A = (fun p : G × X × X ↦ α p.1 p.2.1 p.2.2) '' (K ×ˢ (A ×ˢ A)) := by
  ext y
  simp only [mem_setImageSet_iff, mem_image, Prod.exists, mem_prod]
  constructor
  · rintro ⟨g, hg, a, ha, a', ha', rfl⟩
    exact ⟨g, a, a', ⟨hg, ha, ha'⟩, rfl⟩
  · rintro ⟨g, a, a', ⟨hg, ha, ha'⟩, rfl⟩
    exact ⟨g, hg, a, ha, a', ha', rfl⟩

/-- If `K : Set G` and `A : Set X` are compact, then `α.setImageSet K A` is compact. -/
theorem isCompact_setImageSet_of_isCompact (α : BinaryAction G X) {A : Set X} {K : Set G}
    (hA : IsCompact A) (hK : IsCompact K) :
    IsCompact (α.setImageSet K A) := by
  rw [α.setImageSet_eq_image_prod]
  exact (hK.prod (hA.prod hA)).image α.continuous_uncurry

/-- When `G` is a compact space, if `A ⊆ X` is compact and `K ⊆ G` is closed, then
`α.setImageSet K A` is compact. -/
theorem isCompact_setImageSet [CompactSpace G] (α : BinaryAction G X) {A : Set X} {K : Set G}
    (hA : IsCompact A) (hK : IsClosed K) :
    IsCompact (α.setImageSet K A) :=
  α.isCompact_setImageSet_of_isCompact hA hK.isCompact

/-- When `G` is a compact space and `A ⊆ X` is compact, the full image `α.groupImageSet A` (`GA`)
is compact. -/
theorem isCompact_groupImageSet [CompactSpace G] (α : BinaryAction G X) {A : Set X}
    (hA : IsCompact A) :
    IsCompact (α.groupImageSet A) :=
  α.isCompact_setImageSet hA isClosed_univ

end SubsetImagesMonoid

section SubsetImagesGroup
variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]

/-- For a group `G`, `α.elemImageSet g A` decomposes into the union over `a ∈ A` of the slice
self-homeomorphism images `(α.toInvertibleBinaryOp g).sliceHomeomorph a '' A`. -/
theorem elemImageSet_eq_biUnion_sliceHomeomorph (α : BinaryAction G X) (g : G) (A : Set X) :
    α.elemImageSet g A = ⋃ a ∈ A, (α.toInvertibleBinaryOp g).sliceHomeomorph a '' A := by
  ext y
  simp

/-- For a group `G`, `α.setImageSet K A` decomposes as
`⋃ g ∈ K, ⋃ a ∈ A, (α.toInvertibleBinaryOp g).sliceHomeomorph a '' A`. -/
theorem setImageSet_eq_biUnion_sliceHomeomorph (α : BinaryAction G X) (K : Set G) (A : Set X) :
    α.setImageSet K A =
      ⋃ g ∈ K, ⋃ a ∈ A, (α.toInvertibleBinaryOp g).sliceHomeomorph a '' A := by
  ext y
  simp

/-- For a binary action of a group `G` on `X`, if `A ⊆ X` is open, then `α.elemImageSet g A`
(`gA`) is open for every `g : G`. -/
theorem isOpen_elemImageSet (α : BinaryAction G X) {A : Set X} (hA : IsOpen A) (g : G) :
    IsOpen (α.elemImageSet g A) := by
  rw [α.elemImageSet_eq_biUnion_sliceHomeomorph]
  exact isOpen_biUnion fun a _ ↦ ((α.toInvertibleBinaryOp g).sliceHomeomorph a).isOpenMap A hA

/-- For a binary action of a group `G` on `X`, if `A ⊆ X` is open, then `α.setImageSet K A` (`KA`)
is open for every subset `K : Set G` (without requiring `G` to be compact or `X` to be
Hausdorff). -/
theorem isOpen_setImageSet (α : BinaryAction G X) {A : Set X} (hA : IsOpen A) (K : Set G) :
    IsOpen (α.setImageSet K A) := by
  rw [α.setImageSet_eq_biUnion_sliceHomeomorph]
  exact isOpen_biUnion fun g _ ↦ isOpen_biUnion fun a _ ↦
    ((α.toInvertibleBinaryOp g).sliceHomeomorph a).isOpenMap A hA

/-- For a binary action of a group `G` on `X`, if `A ⊆ X` is open, then `α.groupImageSet A` (`GA`)
is open. -/
theorem isOpen_groupImageSet (α : BinaryAction G X) {A : Set X} (hA : IsOpen A) :
    IsOpen (α.groupImageSet A) :=
  α.isOpen_setImageSet hA Set.univ

/-- For a binary action of a compact group `G` on `X` and subsets `A ⊆ X`, `K ⊆ G`:
(1) if `A` is open, then `α.setImageSet K A` (`KA`) is open; and
(2) if `A` is compact and `K` is closed, then `α.setImageSet K A` (`KA`) is compact. -/
theorem isOpen_and_isCompact_setImageSet [CompactSpace G] (α : BinaryAction G X)
    (A : Set X) (K : Set G) :
    (IsOpen A → IsOpen (α.setImageSet K A)) ∧
      (IsCompact A → IsClosed K → IsCompact (α.setImageSet K A)) :=
  ⟨fun hA ↦ α.isOpen_setImageSet hA K, fun hA hK ↦ α.isCompact_setImageSet hA hK⟩

/-- For a binary action of a compact group `G` on `X` and `A ⊆ X`: if `A` is open (respectively,
compact), then `α.groupImageSet A` (`GA`) is open (respectively, compact). -/
theorem isOpen_and_isCompact_groupImageSet [CompactSpace G] (α : BinaryAction G X) (A : Set X) :
    (IsOpen A → IsOpen (α.groupImageSet A)) ∧
      (IsCompact A → IsCompact (α.groupImageSet A)) :=
  ⟨α.isOpen_groupImageSet, α.isCompact_groupImageSet⟩

end SubsetImagesGroup

end BinaryAction

end Papers.arxiv_2307_06256
