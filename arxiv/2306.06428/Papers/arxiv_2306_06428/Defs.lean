module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Nijenhuis
   operators on Leibniz algebras", arXiv:2306.06428, https://arxiv.org/abs/2306.06428, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic

/-!
# Nijenhuis Operators, Morphisms, and Deformed Nijenhuis Left Leibniz Algebras

This module formalizes the foundational operator definitions, morphisms, and deformed-bracket
constructions of Bibhash Mondal and Ripan Saha, *Nijenhuis operators on Leibniz algebras*
(`arXiv:2306.06428v1`, Section 2), generalized from vector spaces over a field of characteristic
zero to left Leibniz algebras over an arbitrary commutative ring `R`.

## Main declarations

- `Papers.arxiv_2306_06428.IsNijenhuisOp`, `Papers.arxiv_2306_06428.isNijenhuisOp_def`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_iff`,
  `Papers.arxiv_2306_06428.IsNijenhuisOp.map_lie_eq`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_zero`, `Papers.arxiv_2306_06428.isNijenhuisOp_id`,
  `Papers.arxiv_2306_06428.IsNijenhuisOp.smul`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_smul_id`,
  `Papers.arxiv_2306_06428.isNijenhuisOp_add_smul_id_iff`: Nijenhuis operators on left Leibniz
  algebras and closure under scalar multiples and shifts by scalar multiples of the identity.
- `Papers.arxiv_2306_06428.IsRotaBaxterOp`,
  `Papers.arxiv_2306_06428.IsLiteralPaperRotaBaxterOp`,
  `Papers.arxiv_2306_06428.IsModifiedRotaBaxterOp`: weighted Rota-Baxter operators (alongside the
  source display with an extra inner `N`) and modified Rota-Baxter operators on left Leibniz
  algebras.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizHom`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizEquiv`: bundled `R`-linear morphisms and equivalences
  of Nijenhuis left Leibniz algebras intertwining the distinguished operators.
- `Papers.arxiv_2306_06428.nijenhuisBracket`,
  `Papers.arxiv_2306_06428.IsNijenhuisOp.map_nijenhuisBracket`,
  `Papers.arxiv_2306_06428.IsNijenhuisOp.leibniz_nijenhuisBracket`: the deformed `R`-bilinear
  bracket `[x, y]_* = ⁅x, N y⁆ + ⁅N x, y⁆ - N ⁅x, y⁆`, operator intertwining
  `N [x, y]_* = ⁅N x, N y⁆`, and the left Leibniz derivation identity for `[·, ·]_*`.
- `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.valLinearEquiv`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.ofVal`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.deformedOp`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.isNijenhuisOp_deformedOp`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.toOriginalHom`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.map_lie_ofVal_comp_iff`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.map_lie_ofVal_smul_id_iff`: the deformed
  Nijenhuis left Leibniz algebra `(L, [·, ·]_*, N)`, the canonical Nijenhuis morphism
  `(L, [·, ·]_*, N) → (L, ⁅·, ·⁆, N)`, and the exact bracket-preservation criterion for the
  reverse map `x ↦ ofVal hN (N x)`.

## Source correspondence

- `main.tex`, `\label{chap2}` (lines 137–155):
  `Papers.arxiv_2306_06428.IsNijenhuisOp`, `Papers.arxiv_2306_06428.IsRotaBaxterOp`,
  `Papers.arxiv_2306_06428.IsLiteralPaperRotaBaxterOp`,
  `Papers.arxiv_2306_06428.IsModifiedRotaBaxterOp`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizHom`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizEquiv`.
- `main.tex`, `\label{prop basic}` (lines 158–215):
  `Papers.arxiv_2306_06428.nijenhuisBracket`,
  `Papers.arxiv_2306_06428.IsNijenhuisOp.map_nijenhuisBracket`,
  `Papers.arxiv_2306_06428.IsNijenhuisOp.leibniz_nijenhuisBracket`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.instLeftLeibnizRing`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.instLeftLeibnizAlgebra`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.deformedOp`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.isNijenhuisOp_deformedOp`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.toOriginalHom`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.map_lie_ofVal_comp_iff`,
  `Papers.arxiv_2306_06428.DeformedNijenhuisLeibniz.map_lie_ofVal_smul_id_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06428

universe u v w w₁

/-! ### Nijenhuis, Rota-Baxter, and modified Rota-Baxter operators -/

section Operators

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- An `R`-linear endomorphism `N : L →ₗ[R] L` of a left Leibniz `R`-algebra `L` is a Nijenhuis
operator if `⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)` for all `x, y : L`. -/
def IsNijenhuisOp (N : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)

/-- Definitional unfolding of `IsNijenhuisOp`. -/
theorem isNijenhuisOp_def (N : L →ₗ[R] L) :
    IsNijenhuisOp N = ∀ x y : L, ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) := rfl

/-- Pointwise bracket characterization of a Nijenhuis operator. -/
@[simp, grind =] theorem isNijenhuisOp_iff (N : L →ₗ[R] L) :
    IsNijenhuisOp N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) := Iff.rfl

/-- Pointwise Nijenhuis bracket identity for an operator satisfying `IsNijenhuisOp`. -/
theorem IsNijenhuisOp.map_lie_eq {N : L →ₗ[R] L} (hN : IsNijenhuisOp N) (x y : L) :
    ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) := hN x y

/-- The zero `R`-linear endomorphism is a Nijenhuis operator. -/
theorem isNijenhuisOp_zero : IsNijenhuisOp (0 : L →ₗ[R] L) := fun _ _ ↦ by simp

/-- The identity `R`-linear endomorphism is a Nijenhuis operator. -/
theorem isNijenhuisOp_id : IsNijenhuisOp (LinearMap.id : L →ₗ[R] L) := fun _ _ ↦ by simp

/-- Any scalar multiple of a Nijenhuis operator is a Nijenhuis operator. -/
theorem IsNijenhuisOp.smul {N : L →ₗ[R] L} (hN : IsNijenhuisOp N) (c : R) :
    IsNijenhuisOp (c • N) := by
  rw [isNijenhuisOp_iff]
  intro x y
  simp only [LinearMap.smul_apply, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
    hN.map_lie_eq x y, map_add, map_sub, map_smul, smul_add, smul_sub]

/-- Every scalar multiple of the identity endomorphism is a Nijenhuis operator. -/
theorem isNijenhuisOp_smul_id (c : R) : IsNijenhuisOp (c • (LinearMap.id : L →ₗ[R] L)) :=
  isNijenhuisOp_id.smul c

/-- Shifting an `R`-linear operator by a scalar multiple of the identity preserves the Nijenhuis
operator property in both directions. -/
theorem isNijenhuisOp_add_smul_id_iff (N : L →ₗ[R] L) (c : R) :
    IsNijenhuisOp (N + c • LinearMap.id) ↔ IsNijenhuisOp N := by
  let M : L →ₗ[R] L := N + c • LinearMap.id
  have hdiff : ∀ x y : L,
      ⁅M x, M y⁆ - M (⁅M x, y⁆ + ⁅x, M y⁆ - M ⁅x, y⁆) =
        ⁅N x, N y⁆ - N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) := by
    intro x y
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizAlgebra.lie_smul, map_add, map_sub, map_smul, smul_add]
    abel
  rw [isNijenhuisOp_iff, isNijenhuisOp_iff]
  exact forall₂_congr fun x y ↦ by
    rw [← sub_eq_zero, ← sub_eq_zero (a := ⁅N x, N y⁆), hdiff x y]

/-- An `R`-linear endomorphism `N : L →ₗ[R] L` is a Rota-Baxter operator of weight `wt : R` if
`⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • ⁅x, y⁆)` for all `x, y : L`. -/
def IsRotaBaxterOp (wt : R) (N : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • ⁅x, y⁆)

/-- Definitional unfolding of `IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_def (wt : R) (N : L →ₗ[R] L) :
    IsRotaBaxterOp wt N = ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • ⁅x, y⁆) := rfl

/-- Pointwise bracket characterization of a weighted Rota-Baxter operator. -/
@[simp, grind =] theorem isRotaBaxterOp_iff (wt : R) (N : L →ₗ[R] L) :
    IsRotaBaxterOp wt N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • ⁅x, y⁆) := Iff.rfl

/-- Pointwise Rota-Baxter identity for an operator satisfying `IsRotaBaxterOp wt`. -/
theorem IsRotaBaxterOp.map_lie_eq {wt : R} {N : L →ₗ[R] L} (hN : IsRotaBaxterOp wt N) (x y : L) :
    ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • ⁅x, y⁆) := hN x y

/-- A Rota-Baxter operator of weight `0` satisfies `⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆)`. -/
theorem isRotaBaxterOp_zero_iff (N : L →ₗ[R] L) :
    IsRotaBaxterOp (0 : R) N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆) := by simp

/-- Literal formula `[N x, N y] = N ([x, N y] + [N x, y] + wt • N [x, y])` printed in the source
display for weighted Rota-Baxter operators with a repeated inner `N`. -/
def IsLiteralPaperRotaBaxterOp (wt : R) (N : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • N ⁅x, y⁆)

/-- Definitional unfolding of `IsLiteralPaperRotaBaxterOp`. -/
theorem isLiteralPaperRotaBaxterOp_def (wt : R) (N : L →ₗ[R] L) :
    IsLiteralPaperRotaBaxterOp wt N =
      ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • N ⁅x, y⁆) := rfl

/-- Pointwise characterization of `IsLiteralPaperRotaBaxterOp`. -/
@[simp, grind =] theorem isLiteralPaperRotaBaxterOp_iff (wt : R) (N : L →ₗ[R] L) :
    IsLiteralPaperRotaBaxterOp wt N ↔
      ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆ + wt • N ⁅x, y⁆) := Iff.rfl

/-- An `R`-linear endomorphism `N : L →ₗ[R] L` is a modified Rota-Baxter operator of weight
`wt : R` if `⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆) + wt • ⁅x, y⁆` for all `x, y : L`. -/
def IsModifiedRotaBaxterOp (wt : R) (N : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆) + wt • ⁅x, y⁆

/-- Definitional unfolding of `IsModifiedRotaBaxterOp`. -/
theorem isModifiedRotaBaxterOp_def (wt : R) (N : L →ₗ[R] L) :
    IsModifiedRotaBaxterOp wt N =
      ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆) + wt • ⁅x, y⁆ := rfl

/-- Pointwise bracket characterization of a weighted modified Rota-Baxter operator. -/
@[simp, grind =] theorem isModifiedRotaBaxterOp_iff (wt : R) (N : L →ₗ[R] L) :
    IsModifiedRotaBaxterOp wt N ↔
      ∀ x y : L, ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆) + wt • ⁅x, y⁆ := Iff.rfl

/-- Pointwise modified Rota-Baxter identity for an operator satisfying
`IsModifiedRotaBaxterOp wt`. -/
theorem IsModifiedRotaBaxterOp.map_lie_eq {wt : R} {N : L →ₗ[R] L}
    (hN : IsModifiedRotaBaxterOp wt N) (x y : L) :
    ⁅N x, N y⁆ = N (⁅x, N y⁆ + ⁅N x, y⁆) + wt • ⁅x, y⁆ := hN x y

end Operators

/-! ### Bundled morphisms and equivalences of Nijenhuis left Leibniz algebras -/

/-- A morphism of Nijenhuis left Leibniz `R`-algebras `(L₁, N₁) → (L₂, N₂)` is a left Leibniz
algebra homomorphism `f : LeibnizHom R L₁ L₂` intertwining the operators via
`N₂ (f x) = f (N₁ x)`. -/
structure NijenhuisLeibnizHom (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (N₁ : L₁ →ₗ[R] L₁) (N₂ : L₂ →ₗ[R] L₂) extends LeibnizHom R L₁ L₂ where
  /-- Compatibility of the underlying homomorphism with the distinguished linear operators. -/
  map_op' : ∀ x : L₁, N₂ (toLeibnizHom x) = toLeibnizHom (N₁ x)

namespace NijenhuisLeibnizHom

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
variable [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]
variable {N₁ : L₁ →ₗ[R] L₁} {N₂ : L₂ →ₗ[R] L₂} {N₃ : L₃ →ₗ[R] L₃}

attribute [coe] NijenhuisLeibnizHom.toLeibnizHom

/-- Coercion from a `NijenhuisLeibnizHom` to its underlying `LeibnizHom`. -/
instance instCoeToLeibnizHom : CoeOut (NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) (LeibnizHom R L₁ L₂) :=
  ⟨NijenhuisLeibnizHom.toLeibnizHom⟩

/-- `FunLike` instance on `NijenhuisLeibnizHom`. -/
instance instFunLike : FunLike (NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) L₁ L₂ where
  coe f := f.toLeibnizHom
  coe_injective f g h := by
    cases f; cases g; congr
    exact LeibnizHom.ext (congrFun h)

/-- `LinearMapClass` instance on `NijenhuisLeibnizHom`. -/
instance instLinearMapClass : LinearMapClass (NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) R L₁ L₂ where
  map_add f x y := map_add f.toLeibnizHom x y
  map_smulₛₗ f r x := map_smul f.toLeibnizHom r x

@[simp, norm_cast] theorem coe_toLeibnizHom (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :
    ⇑(f : LeibnizHom R L₁ L₂) = f := rfl

theorem toLeibnizHom_apply (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) (x : L₁) :
    f.toLeibnizHom x = f x := rfl

@[simp] theorem coe_toLinearMap (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :
    ⇑f.toLinearMap = f := rfl

@[simp] theorem mk_apply (f : LeibnizHom R L₁ L₂) (h) (x : L₁) :
    (⟨f, h⟩ : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) x = f x := rfl

/-- Two morphisms of Nijenhuis left Leibniz algebras are equal if they agree pointwise. -/
@[ext] theorem ext {f g : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- A morphism of Nijenhuis left Leibniz algebras preserves brackets. -/
@[simp] theorem map_lie (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) (x y : L₁) :
    f ⁅x, y⁆ = ⁅f x, f y⁆ := f.toLeibnizHom.map_lie x y

/-- A morphism of Nijenhuis left Leibniz algebras intertwines the operators. -/
@[simp] theorem map_op (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) (x : L₁) :
    f (N₁ x) = N₂ (f x) := (f.map_op' x).symm

/-- Linear-map composition form `N₂ ∘ₗ f = f ∘ₗ N₁` of operator intertwining. -/
theorem comp_op_eq (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :
    N₂.comp f.toLinearMap = f.toLinearMap.comp N₁ :=
  LinearMap.ext fun x ↦ (f.map_op x).symm

/-- The identity morphism of a Nijenhuis left Leibniz algebra. -/
def id : NijenhuisLeibnizHom R L₁ L₁ N₁ N₁ where
  toLeibnizHom := LeibnizHom.id
  map_op' _ := rfl

@[simp, norm_cast] theorem coe_id : ⇑(id : NijenhuisLeibnizHom R L₁ L₁ N₁ N₁) = _root_.id := rfl

theorem id_apply (x : L₁) : (id : NijenhuisLeibnizHom R L₁ L₁ N₁ N₁) x = x := rfl

@[simp] theorem toLeibnizHom_id :
    ((id : NijenhuisLeibnizHom R L₁ L₁ N₁ N₁) : LeibnizHom R L₁ L₁) = LeibnizHom.id := rfl

@[simp] theorem toLinearMap_id :
    (id : NijenhuisLeibnizHom R L₁ L₁ N₁ N₁).toLinearMap = LinearMap.id := rfl

/-- Composition of morphisms of Nijenhuis left Leibniz algebras. -/
def comp (f : NijenhuisLeibnizHom R L₂ L₃ N₂ N₃) (g : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :
    NijenhuisLeibnizHom R L₁ L₃ N₁ N₃ where
  toLeibnizHom := f.toLeibnizHom.comp g.toLeibnizHom
  map_op' x := by simp

@[simp, norm_cast] theorem coe_comp (f : NijenhuisLeibnizHom R L₂ L₃ N₂ N₃)
    (g : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) : ⇑(f.comp g) = f ∘ g := rfl

theorem comp_apply (f : NijenhuisLeibnizHom R L₂ L₃ N₂ N₃)
    (g : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) (x : L₁) : f.comp g x = f (g x) := rfl

@[simp] theorem toLeibnizHom_comp (f : NijenhuisLeibnizHom R L₂ L₃ N₂ N₃)
    (g : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :
    (f.comp g : LeibnizHom R L₁ L₃) = (f : LeibnizHom R L₂ L₃).comp (g : LeibnizHom R L₁ L₂) :=
  rfl

@[simp] theorem toLinearMap_comp (f : NijenhuisLeibnizHom R L₂ L₃ N₂ N₃)
    (g : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :
    (f.comp g).toLinearMap = f.toLinearMap.comp g.toLinearMap := rfl

@[simp] theorem comp_id (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) : f.comp id = f := rfl

@[simp] theorem id_comp (f : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) : id.comp f = f := rfl

/-- Associativity of composition for morphisms of Nijenhuis left Leibniz algebras. -/
theorem comp_assoc {L₄ : Type*} [LeftLeibnizRing L₄] [LeftLeibnizAlgebra R L₄]
    {N₄ : L₄ →ₗ[R] L₄} (f : NijenhuisLeibnizHom R L₃ L₄ N₃ N₄)
    (g : NijenhuisLeibnizHom R L₂ L₃ N₂ N₃) (h : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- The zero morphism between Nijenhuis left Leibniz algebras. -/
instance instZero : Zero (NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) :=
  ⟨{ toLeibnizHom := 0, map_op' := fun _ ↦ by simp }⟩

@[simp] theorem zero_apply (x : L₁) : (0 : NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) x = 0 := rfl

/-- `NijenhuisLeibnizHom R L₁ L₂ N₁ N₂` is inhabited by the zero morphism. -/
instance instInhabited : Inhabited (NijenhuisLeibnizHom R L₁ L₂ N₁ N₂) := ⟨0⟩

end NijenhuisLeibnizHom

/-- An equivalence of Nijenhuis left Leibniz `R`-algebras `(L₁, N₁) ≃ (L₂, N₂)` is a left Leibniz
algebra equivalence `e : LeibnizEquiv R L₁ L₂` intertwining the operators via
`N₂ (e x) = e (N₁ x)`. -/
structure NijenhuisLeibnizEquiv (R : Type u) (L₁ : Type v) (L₂ : Type w) [CommRing R]
    [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (N₁ : L₁ →ₗ[R] L₁) (N₂ : L₂ →ₗ[R] L₂) extends LeibnizEquiv R L₁ L₂ where
  /-- Compatibility of the underlying equivalence with the distinguished linear operators. -/
  map_op' : ∀ x : L₁, N₂ (toLeibnizEquiv x) = toLeibnizEquiv (N₁ x)

namespace NijenhuisLeibnizEquiv

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} {L₃ : Type w₁} [CommRing R]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
variable [LeftLeibnizRing L₃] [LeftLeibnizAlgebra R L₃]
variable {N₁ : L₁ →ₗ[R] L₁} {N₂ : L₂ →ₗ[R] L₂} {N₃ : L₃ →ₗ[R] L₃}

attribute [coe] NijenhuisLeibnizEquiv.toLeibnizEquiv

/-- Coercion from a `NijenhuisLeibnizEquiv` to its underlying `LeibnizEquiv`. -/
instance instCoeToLeibnizEquiv :
    CoeOut (NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) (LeibnizEquiv R L₁ L₂) :=
  ⟨NijenhuisLeibnizEquiv.toLeibnizEquiv⟩

/-- `EquivLike` instance on `NijenhuisLeibnizEquiv`. -/
instance instEquivLike : EquivLike (NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) L₁ L₂ where
  coe e := e.toLeibnizEquiv
  inv e := e.toLeibnizEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact LeibnizEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `NijenhuisLeibnizEquiv`. -/
instance instLinearEquivClass :
    LinearEquivClass (NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) R L₁ L₂ where
  map_add e x y := map_add e.toLeibnizEquiv x y
  map_smulₛₗ e r x := map_smul e.toLeibnizEquiv r x

@[simp, norm_cast] theorem coe_toLeibnizEquiv (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    ⇑(e : LeibnizEquiv R L₁ L₂) = e := rfl

@[simp] theorem coe_toLinearEquiv (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    ⇑e.toLinearEquiv = e := rfl

@[simp] theorem mk_apply (e : LeibnizEquiv R L₁ L₂) (h) (x : L₁) :
    (⟨e, h⟩ : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) x = e x := rfl

/-- Two equivalences of Nijenhuis left Leibniz algebras are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- An equivalence of Nijenhuis left Leibniz algebras preserves brackets. -/
@[simp] theorem map_lie (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) (x y : L₁) :
    e ⁅x, y⁆ = ⁅e x, e y⁆ := e.toLeibnizEquiv.map_lie x y

/-- An equivalence of Nijenhuis left Leibniz algebras intertwines the operators. -/
@[simp] theorem map_op (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) (x : L₁) :
    e (N₁ x) = N₂ (e x) := (e.map_op' x).symm

/-- Reinterprets a `NijenhuisLeibnizEquiv` as a `NijenhuisLeibnizHom`. -/
def toNijenhuisLeibnizHom (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    NijenhuisLeibnizHom R L₁ L₂ N₁ N₂ where
  toLeibnizHom := e.toLeibnizEquiv.toLeibnizHom
  map_op' := e.map_op'

@[simp] theorem coe_toNijenhuisLeibnizHom (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    ⇑e.toNijenhuisLeibnizHom = e := rfl

theorem toNijenhuisLeibnizHom_apply (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) (x : L₁) :
    e.toNijenhuisLeibnizHom x = e x := rfl

/-- The identity equivalence on a Nijenhuis left Leibniz algebra. -/
def refl : NijenhuisLeibnizEquiv R L₁ L₁ N₁ N₁ where
  toLeibnizEquiv := LeibnizEquiv.refl
  map_op' _ := rfl

@[simp] theorem refl_apply (x : L₁) : (refl : NijenhuisLeibnizEquiv R L₁ L₁ N₁ N₁) x = x := rfl

/-- `NijenhuisLeibnizEquiv R L₁ L₁ N₁ N₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (NijenhuisLeibnizEquiv R L₁ L₁ N₁ N₁) := ⟨refl⟩

/-- Inverse of an equivalence of Nijenhuis left Leibniz algebras. -/
@[symm]
def symm (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    NijenhuisLeibnizEquiv R L₂ L₁ N₂ N₁ where
  toLeibnizEquiv := e.toLeibnizEquiv.symm
  map_op' y := (EquivLike.injective e) <| by
    have hy : e (e.toLeibnizEquiv.symm y) = y := e.toLeibnizEquiv.apply_symm_apply y
    have hNy : e (e.toLeibnizEquiv.symm (N₂ y)) = N₂ y :=
      e.toLeibnizEquiv.apply_symm_apply (N₂ y)
    change e (N₁ (e.toLeibnizEquiv.symm y)) = e (e.toLeibnizEquiv.symm (N₂ y))
    rw [e.map_op, hy, hNy]

/-- Left-inverse cancellation `e.symm (e x) = x` for a `NijenhuisLeibnizEquiv`. -/
@[simp] theorem symm_apply_apply (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) (x : L₁) :
    NijenhuisLeibnizEquiv.symm e (e x) = x :=
  e.toLeibnizEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm y) = y` for a `NijenhuisLeibnizEquiv`. -/
@[simp] theorem apply_symm_apply (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) (y : L₂) :
    e (NijenhuisLeibnizEquiv.symm e y) = y :=
  e.toLeibnizEquiv.apply_symm_apply y

/-- The inverse of a `NijenhuisLeibnizEquiv` intertwines `N₂` and `N₁`. -/
@[simp] theorem symm_map_op (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) (y : L₂) :
    (e : LeibnizEquiv R L₁ L₂).symm (N₂ y) = N₁ ((e : LeibnizEquiv R L₁ L₂).symm y) :=
  (NijenhuisLeibnizEquiv.symm e).map_op y

@[simp] theorem toLeibnizEquiv_symm (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    (NijenhuisLeibnizEquiv.symm e : LeibnizEquiv R L₂ L₁) = (e : LeibnizEquiv R L₁ L₂).symm :=
  rfl

@[simp] theorem symm_symm (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    NijenhuisLeibnizEquiv.symm (NijenhuisLeibnizEquiv.symm e) = e := rfl

@[simp] theorem symm_refl :
    NijenhuisLeibnizEquiv.symm (refl : NijenhuisLeibnizEquiv R L₁ L₁ N₁ N₁) = refl := rfl

/-- Composition of equivalences of Nijenhuis left Leibniz algebras. -/
@[trans]
def trans (e₁ : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂)
    (e₂ : NijenhuisLeibnizEquiv R L₂ L₃ N₂ N₃) : NijenhuisLeibnizEquiv R L₁ L₃ N₁ N₃ where
  toLeibnizEquiv := e₁.toLeibnizEquiv.trans e₂.toLeibnizEquiv
  map_op' _ := by simp

@[simp] theorem trans_apply (e₁ : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂)
    (e₂ : NijenhuisLeibnizEquiv R L₂ L₃ N₂ N₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem refl_trans (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) : refl.trans e = e := rfl

@[simp] theorem trans_refl (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) : e.trans refl = e := rfl

@[simp] theorem self_trans_symm (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    e.trans (NijenhuisLeibnizEquiv.symm e) = refl := ext e.symm_apply_apply

@[simp] theorem symm_trans_self (e : NijenhuisLeibnizEquiv R L₁ L₂ N₁ N₂) :
    (NijenhuisLeibnizEquiv.symm e).trans e = refl := ext e.apply_symm_apply

end NijenhuisLeibnizEquiv

/-! ### Deformed bracket and deformed Nijenhuis left Leibniz algebra -/

section NijenhuisBracket

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The deformed `R`-bilinear bracket `nijenhuisBracket N x y = ⁅x, N y⁆ + ⁅N x, y⁆ - N ⁅x, y⁆`
induced by an `R`-linear endomorphism `N : L →ₗ[R] L`. -/
def nijenhuisBracket (N : L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ ⁅x, N y⁆ + ⁅N x, y⁆ - N ⁅x, y⁆)
    (fun x₁ x₂ y ↦ by simp only [map_add, LeftLeibnizRing.add_lie]; abel)
    (fun c x y ↦ by simp only [map_smul, LeftLeibnizAlgebra.smul_lie, smul_add, smul_sub])
    (fun x y₁ y₂ ↦ by simp only [map_add, LeftLeibnizRing.lie_add]; abel)
    (fun c x y ↦ by simp only [map_smul, LeftLeibnizAlgebra.lie_smul, smul_add, smul_sub])

/-- Evaluating `nijenhuisBracket N` on `x` and `y` yields `⁅x, N y⁆ + ⁅N x, y⁆ - N ⁅x, y⁆`. -/
@[simp, grind =] theorem nijenhuisBracket_apply (N : L →ₗ[R] L) (x y : L) :
    nijenhuisBracket N x y = ⁅x, N y⁆ + ⁅N x, y⁆ - N ⁅x, y⁆ :=
  rfl

/-- Every Nijenhuis operator intertwines `nijenhuisBracket N` with the original bracket:
`N (nijenhuisBracket N x y) = ⁅N x, N y⁆`. -/
theorem IsNijenhuisOp.map_nijenhuisBracket {N : L →ₗ[R] L} (hN : IsNijenhuisOp N) (x y : L) :
    N (nijenhuisBracket N x y) = ⁅N x, N y⁆ := by
  rw [nijenhuisBracket_apply, add_comm ⁅x, N y⁆ ⁅N x, y⁆, ← hN.map_lie_eq x y]

/-- When `N` is a Nijenhuis operator, `nijenhuisBracket N` satisfies the left Leibniz derivation
identity on `L`. -/
theorem IsNijenhuisOp.leibniz_nijenhuisBracket {N : L →ₗ[R] L} (hN : IsNijenhuisOp N)
    (x y z : L) :
    nijenhuisBracket N x (nijenhuisBracket N y z) =
      nijenhuisBracket N (nijenhuisBracket N x y) z +
        nijenhuisBracket N y (nijenhuisBracket N x z) := by
  have h1 (a b c : L) : nijenhuisBracket N a (nijenhuisBracket N b c) =
      ⁅a, ⁅N b, N c⁆⁆ + ⁅N a, ⁅b, N c⁆⁆ + ⁅N a, ⁅N b, c⁆⁆ -
        N (⁅N a, ⁅b, c⁆⁆ + ⁅a, ⁅b, N c⁆⁆ + ⁅a, ⁅N b, c⁆⁆) + N (N ⁅a, ⁅b, c⁆⁆) := by
    nth_rw 1 [nijenhuisBracket_apply]
    rw [hN.map_nijenhuisBracket b c, nijenhuisBracket_apply]
    simp only [LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_sub, hN.map_lie_eq a ⁅b, c⁆,
      map_add, map_sub]
    abel
  have h2 : nijenhuisBracket N (nijenhuisBracket N x y) z =
      ⁅⁅N x, N y⁆, z⁆ + ⁅⁅x, N y⁆, N z⁆ + ⁅⁅N x, y⁆, N z⁆ -
        N (⁅⁅x, y⁆, N z⁆ + ⁅⁅x, N y⁆, z⁆ + ⁅⁅N x, y⁆, z⁆) + N (N ⁅⁅x, y⁆, z⁆) := by
    nth_rw 1 [nijenhuisBracket_apply]
    rw [hN.map_nijenhuisBracket x y, nijenhuisBracket_apply]
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.sub_lie, hN.map_lie_eq ⁅x, y⁆ z,
      map_add, map_sub]
    abel
  rw [h1 x y z, h2, h1 y x z, leibniz_lie x (N y) (N z), leibniz_lie (N x) y (N z),
    leibniz_lie (N x) (N y) z, leibniz_lie (N x) y z, leibniz_lie x y (N z),
    leibniz_lie x (N y) z, leibniz_lie x y z]
  simp only [map_add]
  abel

end NijenhuisBracket

/-- Dedicated type wrapper equipping `L` with the deformed left Leibniz bracket
`⁅x, y⁆_* = nijenhuisBracket N x y` associated to a Nijenhuis operator `hN : IsNijenhuisOp N`. -/
@[ext]
structure DeformedNijenhuisLeibniz {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] {N : L →ₗ[R] L} (hN : IsNijenhuisOp N) where
  /-- Underlying element of `L`. -/
  val : L

namespace DeformedNijenhuisLeibniz

section Algebra

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {N : L →ₗ[R] L}

/-- Zero element of `DeformedNijenhuisLeibniz hN`. -/
instance instZero {hN : IsNijenhuisOp N} :
    Zero (DeformedNijenhuisLeibniz hN) := ⟨⟨0⟩⟩

/-- Addition on `DeformedNijenhuisLeibniz hN`. -/
instance instAdd {hN : IsNijenhuisOp N} :
    Add (DeformedNijenhuisLeibniz hN) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `DeformedNijenhuisLeibniz hN`. -/
instance instNeg {hN : IsNijenhuisOp N} :
    Neg (DeformedNijenhuisLeibniz hN) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `DeformedNijenhuisLeibniz hN`. -/
instance instSub {hN : IsNijenhuisOp N} :
    Sub (DeformedNijenhuisLeibniz hN) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `DeformedNijenhuisLeibniz hN`. -/
instance instSMul {S : Type*} [SMul S L] {hN : IsNijenhuisOp N} :
    SMul S (DeformedNijenhuisLeibniz hN) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp] theorem zero_val {hN : IsNijenhuisOp N} :
    (0 : DeformedNijenhuisLeibniz hN).val = 0 := rfl

@[simp] theorem add_val {hN : IsNijenhuisOp N}
    (x y : DeformedNijenhuisLeibniz hN) : (x + y).val = x.val + y.val := rfl

@[simp] theorem neg_val {hN : IsNijenhuisOp N}
    (x : DeformedNijenhuisLeibniz hN) : (-x).val = -x.val := rfl

@[simp] theorem sub_val {hN : IsNijenhuisOp N}
    (x y : DeformedNijenhuisLeibniz hN) : (x - y).val = x.val - y.val := rfl

@[simp] theorem smul_val {S : Type*} [SMul S L] {hN : IsNijenhuisOp N}
    (s : S) (x : DeformedNijenhuisLeibniz hN) : (s • x).val = s • x.val := rfl

/-- `AddCommGroup` structure on `DeformedNijenhuisLeibniz hN` transported from `L`. -/
instance instAddCommGroup {hN : IsNijenhuisOp N} :
    AddCommGroup (DeformedNijenhuisLeibniz hN) where
  add_assoc _ _ _ := DeformedNijenhuisLeibniz.ext <| add_assoc _ _ _
  zero_add _ := DeformedNijenhuisLeibniz.ext <| zero_add _
  add_zero _ := DeformedNijenhuisLeibniz.ext <| add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := DeformedNijenhuisLeibniz.ext <| zero_smul ℕ _
  nsmul_succ n _ := DeformedNijenhuisLeibniz.ext <| succ_nsmul _ n
  zsmul := (· • ·)
  zsmul_zero' _ := DeformedNijenhuisLeibniz.ext <| zero_smul ℤ _
  zsmul_succ' n _ := DeformedNijenhuisLeibniz.ext <| SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := DeformedNijenhuisLeibniz.ext <| SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg _ _ := DeformedNijenhuisLeibniz.ext <| sub_eq_add_neg _ _
  neg_add_cancel _ := DeformedNijenhuisLeibniz.ext <| neg_add_cancel _
  add_comm _ _ := DeformedNijenhuisLeibniz.ext <| add_comm _ _

/-- `Inhabited` instance on `DeformedNijenhuisLeibniz hN`. -/
instance instInhabited {hN : IsNijenhuisOp N} :
    Inhabited (DeformedNijenhuisLeibniz hN) := ⟨0⟩

/-- `Module R` structure on `DeformedNijenhuisLeibniz hN` transported from `L`. -/
instance instModule {hN : IsNijenhuisOp N} :
    Module R (DeformedNijenhuisLeibniz hN) where
  one_smul _ := DeformedNijenhuisLeibniz.ext <| one_smul R _
  mul_smul _ _ _ := DeformedNijenhuisLeibniz.ext <| mul_smul _ _ _
  smul_zero _ := DeformedNijenhuisLeibniz.ext <| smul_zero _
  smul_add _ _ _ := DeformedNijenhuisLeibniz.ext <| smul_add _ _ _
  add_smul _ _ _ := DeformedNijenhuisLeibniz.ext <| add_smul _ _ _
  zero_smul _ := DeformedNijenhuisLeibniz.ext <| zero_smul R _

/-- Canonical `R`-linear equivalence `DeformedNijenhuisLeibniz hN ≃ₗ[R] L` projecting onto `val`. -/
def valLinearEquiv (hN : IsNijenhuisOp N) :
    DeformedNijenhuisLeibniz hN ≃ₗ[R] L where
  toFun := val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-linear equivalence `L ≃ₗ[R] DeformedNijenhuisLeibniz hN` inverse to
`valLinearEquiv hN`. -/
def ofVal (hN : IsNijenhuisOp N) : L ≃ₗ[R] DeformedNijenhuisLeibniz hN :=
  (valLinearEquiv hN).symm

/-- Definitional identity `ofVal hN = (valLinearEquiv hN).symm`. -/
theorem ofVal_def (hN : IsNijenhuisOp N) :
    ofVal hN = (valLinearEquiv hN).symm := rfl

@[simp] theorem valLinearEquiv_apply (hN : IsNijenhuisOp N)
    (x : DeformedNijenhuisLeibniz hN) : valLinearEquiv hN x = x.val := rfl

@[simp] theorem valLinearEquiv_symm (hN : IsNijenhuisOp N) :
    (valLinearEquiv hN).symm = ofVal hN := rfl

@[simp] theorem ofVal_symm (hN : IsNijenhuisOp N) :
    (ofVal hN).symm = valLinearEquiv hN := rfl

@[simp] theorem val_ofVal (hN : IsNijenhuisOp N) (x : L) :
    (ofVal hN x).val = x := rfl

@[simp] theorem ofVal_val (hN : IsNijenhuisOp N)
    (x : DeformedNijenhuisLeibniz hN) : ofVal hN x.val = x := rfl

/-- Deformed bracket operation `⁅x, y⁆` on `DeformedNijenhuisLeibniz hN` given by
`nijenhuisBracket N`. -/
instance instBracket {hN : IsNijenhuisOp N} :
    Bracket (DeformedNijenhuisLeibniz hN) (DeformedNijenhuisLeibniz hN) where
  bracket x y := ofVal hN (nijenhuisBracket N x.val y.val)

@[simp, grind =] theorem lie_val {hN : IsNijenhuisOp N}
    (x y : DeformedNijenhuisLeibniz hN) :
    ⁅x, y⁆.val = nijenhuisBracket N x.val y.val := rfl

@[simp] theorem lie_ofVal (hN : IsNijenhuisOp N) (x y : L) :
    ⁅ofVal hN x, ofVal hN y⁆ = ofVal hN (nijenhuisBracket N x y) := rfl

/-- `DeformedNijenhuisLeibniz hN` is a left Leibniz ring under the deformed bracket. -/
instance instLeftLeibnizRing {hN : IsNijenhuisOp N} :
    LeftLeibnizRing (DeformedNijenhuisLeibniz hN) where
  add_lie x y z := DeformedNijenhuisLeibniz.ext <|
    LinearMap.map_add₂ (nijenhuisBracket N) x.val y.val z.val
  lie_add x y z := DeformedNijenhuisLeibniz.ext <|
    map_add (nijenhuisBracket N x.val) y.val z.val
  leibniz_lie x y z := DeformedNijenhuisLeibniz.ext <| by
    simpa using hN.leibniz_nijenhuisBracket x.val y.val z.val

/-- `DeformedNijenhuisLeibniz hN` is a left Leibniz `R`-algebra under the deformed bracket. -/
instance instLeftLeibnizAlgebra {hN : IsNijenhuisOp N} :
    LeftLeibnizAlgebra R (DeformedNijenhuisLeibniz hN) where
  smul_lie r x y := DeformedNijenhuisLeibniz.ext <|
    LinearMap.map_smul₂ (nijenhuisBracket N) r x.val y.val
  lie_smul r x y := DeformedNijenhuisLeibniz.ext <|
    map_smul (nijenhuisBracket N x.val) r y.val

/-- The operator `N` transported as an `R`-linear endomorphism of `DeformedNijenhuisLeibniz hN`. -/
def deformedOp (hN : IsNijenhuisOp N) :
    DeformedNijenhuisLeibniz hN →ₗ[R] DeformedNijenhuisLeibniz hN :=
  ((ofVal hN).toLinearMap.comp N).comp (valLinearEquiv hN).toLinearMap

@[simp, grind =] theorem deformedOp_val (hN : IsNijenhuisOp N)
    (x : DeformedNijenhuisLeibniz hN) : (deformedOp hN x).val = N x.val := rfl

@[simp] theorem deformedOp_ofVal (hN : IsNijenhuisOp N) (x : L) :
    deformedOp hN (ofVal hN x) = ofVal hN (N x) := rfl

/-- `deformedOp hN` remains a Nijenhuis operator on the deformed left Leibniz algebra
`DeformedNijenhuisLeibniz hN`. -/
theorem isNijenhuisOp_deformedOp (hN : IsNijenhuisOp N) :
    IsNijenhuisOp (deformedOp hN) := by
  rw [isNijenhuisOp_iff]
  intro x y
  ext
  simp only [lie_val, deformedOp_val, map_add, map_sub, add_val, sub_val,
    nijenhuisBracket_apply]
  rw [hN.map_lie_eq x.val (N y.val), hN.map_lie_eq (N x.val) y.val, hN.map_lie_eq x.val y.val]
  simp only [map_add, map_sub]
  abel

/-- For every Nijenhuis operator `hN`, `x ↦ N x.val` is a morphism of Nijenhuis left Leibniz
algebras from `(DeformedNijenhuisLeibniz hN, deformedOp hN)` to `(L, N)`. -/
def toOriginalHom (hN : IsNijenhuisOp N) :
    NijenhuisLeibnizHom R (DeformedNijenhuisLeibniz hN) L (deformedOp hN) N where
  toLinearMap := N.comp (valLinearEquiv hN).toLinearMap
  map_lie' x y := hN.map_nijenhuisBracket x.val y.val
  map_op' _ := rfl

@[simp] theorem toOriginalHom_apply (hN : IsNijenhuisOp N)
    (x : DeformedNijenhuisLeibniz hN) : toOriginalHom hN x = N x.val := rfl

/-- Exact necessary and sufficient condition for the reverse map `x ↦ ofVal hN (N x)` from `L`
into `DeformedNijenhuisLeibniz hN` to preserve brackets. -/
theorem map_lie_ofVal_comp_iff (hN : IsNijenhuisOp N) :
    (∀ x y : L, ofVal hN (N ⁅x, y⁆) = ⁅ofVal hN (N x), ofVal hN (N y)⁆) ↔
      ∀ x y : L, N ⁅x, y⁆ = ⁅N x, N (N y)⁆ + ⁅N (N x), N y⁆ - N ⁅N x, N y⁆ := by
  simp [DeformedNijenhuisLeibniz.ext_iff]

/-- For a scalar multiple `c • LinearMap.id` of the identity operator, the reverse map
`x ↦ ofVal (isNijenhuisOp_smul_id c) ((c • LinearMap.id) x)` preserves brackets if and only if
`c • ⁅x, y⁆ = (c ^ 3) • ⁅x, y⁆` for all `x, y : L`. -/
theorem map_lie_ofVal_smul_id_iff (c : R) :
    (∀ x y : L,
        ofVal (isNijenhuisOp_smul_id c)
            ((c • (LinearMap.id : L →ₗ[R] L)) ⁅x, y⁆) =
          ⁅ofVal (isNijenhuisOp_smul_id c)
              ((c • (LinearMap.id : L →ₗ[R] L)) x),
            ofVal (isNijenhuisOp_smul_id c)
              ((c • (LinearMap.id : L →ₗ[R] L)) y)⁆) ↔
      ∀ x y : L, c • ⁅x, y⁆ = (c ^ 3) • ⁅x, y⁆ := by
  rw [map_lie_ofVal_comp_iff]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, LeftLeibnizAlgebra.smul_lie,
    LeftLeibnizAlgebra.lie_smul, smul_smul, add_sub_cancel_right, pow_three, mul_assoc]

end Algebra

end DeformedNijenhuisLeibniz

end Papers.arxiv_2306_06428
