module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Automorphism groups of some 3-dimensional Leibniz algebras", arXiv:2305.00592 (v1),
   https://arxiv.org/abs/2305.00592v1. Original paper copyright (c) 2023 L. A. Kurdachenko,
   O. O. Pypka, M. M. Semko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Automorphism
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Three-Dimensional Nilpotent Left Leibniz Algebras `Lei1`, `Lei2`, and `Lei3`

This module defines the three concrete three-dimensional nilpotent non-Lie left Leibniz algebras
`Lei1 F`, `Lei2 F`, and `Lei3 F` from Section 2 of L. A. Kurdachenko, O. O. Pypka, and M. M. Semko,
*Automorphism groups of some 3-dimensional Leibniz algebras*
(`main.tex`, lines 96–119, `arXiv:2305.00592v1`), equips each with
its `F`-module structure, coordinate equivalence `equivFun`, canonical `Fin 3`-basis `basis`,
`finrank_eq`, basis vectors `a₁, a₂, a₃`, and multiplication table, and proves the submodule
invariants of `Lei3 F`.

## Main declarations

- `Lei1`, `Lei1.equivFun`, `Lei1.basis`, `Lei1.finrank_eq`, `Lei1.a₁`, `Lei1.a₂`, `Lei1.a₃`:
  cyclic nilpotent left Leibniz algebra of class `3` with `⁅a₁, a₁⁆ = a₂` and `⁅a₁, a₂⁆ = a₃`.
- `Lei2`, `Lei2.equivFun`, `Lei2.basis`, `Lei2.finrank_eq`, `Lei2.a₁`, `Lei2.a₂`, `Lei2.a₃`:
  nilpotent left Leibniz algebra of class `2` and 2D center with `⁅a₁, a₁⁆ = a₃`.
- `Lei3`, `Lei3.equivFun`, `Lei3.basis`, `Lei3.finrank_eq`, `Lei3.a₁`, `Lei3.a₂`, `Lei3.a₃`,
  `Lei3.leibnizKernel_eq`, `Lei3.derived_eq`, `Lei3.center_eq`, `Lei3.leftCenter_eq`,
  `Lei3.a1_sub_a2_mem_rightCenter`, `Lei3.a1_sub_a2_notMem_span_a3`,
  `Lei3.rightCenter_ne_span_a3`, `Lei3.rightCenter_eq`, `Lei3.finrank_rightCenter`:
  nilpotent left Leibniz algebra of class `2` and its core submodule invariants.

## Source correspondence

- `main.tex`, lines 96–101 (`arXiv:2305.00592v1`): `Lei1`,
  `Lei1.equivFun`, `Lei1.basis`, `Lei1.finrank_eq`, `Lei1.a₁`, `Lei1.a₂`, `Lei1.a₃`.
- `main.tex`, lines 103–108 (`arXiv:2305.00592v1`): `Lei2`,
  `Lei2.equivFun`, `Lei2.basis`, `Lei2.finrank_eq`, `Lei2.a₁`, `Lei2.a₂`, `Lei2.a₃`.
- `main.tex`, lines 112–119 (`arXiv:2305.00592v1`): `Lei3`,
  `Lei3.equivFun`, `Lei3.basis`, `Lei3.finrank_eq`, `Lei3.a₁`, `Lei3.a₂`, `Lei3.a₃`,
  `Lei3.leibnizKernel_eq`, `Lei3.derived_eq`, `Lei3.center_eq`, `Lei3.leftCenter_eq`,
  `Lei3.rightCenter_eq`, `Lei3.finrank_rightCenter`.

## Formalization Notes

- Statement discrepancy in `main.tex`, line 117: the preliminary
  remark lists $\zeta^{\mathrm{right}}(L_3) = F a_3$. Because $[x, z] = x_1 (z_1 + z_2) a_3$ in
  $L_3$, an element $z = z_1 a_1 + z_2 a_2 + z_3 a_3$ lies in $\zeta^{\mathrm{right}}(L_3)$ iff
  $z_1 + z_2 = 0$; hence $a_1 - a_2 \in \zeta^{\mathrm{right}}(L_3) \setminus F a_3$ over every
  field $F$ (`Lei3.a1_sub_a2_mem_rightCenter`, `Lei3.a1_sub_a2_notMem_span_a3`,
  `Lei3.rightCenter_ne_span_a3`), and $\zeta^{\mathrm{right}}(L_3) = F(a_1 - a_2) \oplus F a_3$ has
  dimension $2$ (`Lei3.rightCenter_eq`, `Lei3.finrank_rightCenter`). Downstream automorphism proofs
  use only $\zeta(L_3) = F a_3$ and $\zeta^{\mathrm{left}}(L_3) = F a_2 \oplus F a_3$.
-/

@[expose] public section

namespace Papers.arxiv_2305_00592

universe u

/-! ### `Lei1`: 3-dimensional cyclic nilpotent left Leibniz algebra of class 3 -/

/-- 3-dimensional nilpotent left Leibniz algebra `Lei₁(3, F)` (`⁅a₁, a₁⁆ = a₂`, `⁅a₁, a₂⁆ = a₃`). -/
@[ext] structure Lei1 (F : Type u) where
  /-- Coordinate along `a₁`. -/ c₁ : F
  /-- Coordinate along `a₂`. -/ c₂ : F
  /-- Coordinate along `a₃`. -/ c₃ : F

namespace Lei1

/-- Coordinate equivalence between `Lei1 F` and `F × F × F`. -/
def equivProd {F : Type u} : Lei1 F ≃ F × F × F :=
  ⟨fun x ↦ (x.c₁, x.c₂, x.c₃), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

section ModuleAndAlgebra
variable {F : Type u} [CommRing F]

/-- Zero vector in `Lei1 F`. -/
instance instZero : Zero (Lei1 F) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `Lei1 F`. -/
instance instAdd : Add (Lei1 F) := ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩⟩
/-- Componentwise negation on `Lei1 F`. -/
instance instNeg : Neg (Lei1 F) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃⟩⟩
/-- Componentwise subtraction on `Lei1 F`. -/
instance instSub : Sub (Lei1 F) := ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩⟩
/-- Componentwise scalar multiplication on `Lei1 F`. -/
instance instSMul {R : Type*} [SMul R F] : SMul R (Lei1 F) :=
  ⟨fun r x ↦ ⟨r • x.c₁, r • x.c₂, r • x.c₃⟩⟩
/-- Additive commutative group structure on `Lei1 F`. -/
instance instAddCommGroup : AddCommGroup (Lei1 F) :=
  equivProd.injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `F`-module structure on `Lei1 F`. -/
instance instModule : Module F (Lei1 F) :=
  Function.Injective.module F ⟨⟨equivProd, rfl⟩, fun _ _ ↦ rfl⟩ equivProd.injective fun _ _ ↦ rfl

@[simp] theorem zero_c₁ : (0 : Lei1 F).c₁ = 0 := rfl
@[simp] theorem zero_c₂ : (0 : Lei1 F).c₂ = 0 := rfl
@[simp] theorem zero_c₃ : (0 : Lei1 F).c₃ = 0 := rfl
@[simp] theorem add_c₁ (x y : Lei1 F) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem add_c₂ (x y : Lei1 F) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp] theorem add_c₃ (x y : Lei1 F) : (x + y).c₃ = x.c₃ + y.c₃ := rfl
@[simp] theorem neg_c₁ (x : Lei1 F) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem neg_c₂ (x : Lei1 F) : (-x).c₂ = -x.c₂ := rfl
@[simp] theorem neg_c₃ (x : Lei1 F) : (-x).c₃ = -x.c₃ := rfl
@[simp] theorem sub_c₁ (x y : Lei1 F) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp] theorem sub_c₂ (x y : Lei1 F) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp] theorem sub_c₃ (x y : Lei1 F) : (x - y).c₃ = x.c₃ - y.c₃ := rfl
@[simp] theorem smul_c₁ (r : F) (x : Lei1 F) : (r • x).c₁ = r * x.c₁ := rfl
@[simp] theorem smul_c₂ (r : F) (x : Lei1 F) : (r • x).c₂ = r * x.c₂ := rfl
@[simp] theorem smul_c₃ (r : F) (x : Lei1 F) : (r • x).c₃ = r * x.c₃ := rfl

/-- Coordinate `F`-linear equivalence `Lei1 F ≃ₗ[F] (Fin 3 → F)`. -/
def equivFun : Lei1 F ≃ₗ[F] (Fin 3 → F) where
  toFun x := ![x.c₁, x.c₂, x.c₃]
  map_add' _ _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  map_smul' _ _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)

@[simp, grind =] theorem equivFun_apply (x : Lei1 F) : equivFun x = ![x.c₁, x.c₂, x.c₃] := rfl
@[simp, grind =] theorem equivFun_symm_apply (v : Fin 3 → F) :
    equivFun.symm v = ⟨v 0, v 1, v 2⟩ := rfl

variable (F) in
/-- Canonical `F`-basis `(a₁, a₂, a₃)` of `Lei1 F` indexed by `Fin 3`. -/
noncomputable def basis : Module.Basis (Fin 3) F (Lei1 F) :=
  (Pi.basisFun F (Fin 3)).map equivFun.symm

/-- `Lei1 F` is a free `F`-module. -/
instance instModuleFree : Module.Free F (Lei1 F) := Module.Free.of_basis (basis F)
/-- `Lei1 F` is a finitely generated `F`-module. -/
instance instModuleFinite : Module.Finite F (Lei1 F) := Module.Finite.of_basis (basis F)

variable (F) in
/-- `Lei1 F` has `F`-rank `3` over any commutative ring satisfying `StrongRankCondition`. -/
@[simp] theorem finrank_eq [StrongRankCondition F] : Module.finrank F (Lei1 F) = 3 := by
  rw [Module.finrank_eq_card_basis (basis F), Fintype.card_fin]

/-- First canonical basis element `a₁ = (1, 0, 0)` of `Lei1 F`. -/
@[simps] def a₁ : Lei1 F := ⟨1, 0, 0⟩
/-- Second canonical basis element `a₂ = (0, 1, 0)` of `Lei1 F`. -/
@[simps] def a₂ : Lei1 F := ⟨0, 1, 0⟩
/-- Third canonical basis element `a₃ = (0, 0, 1)` of `Lei1 F`. -/
@[simps] def a₃ : Lei1 F := ⟨0, 0, 1⟩

@[simp] theorem basis_zero : basis F 0 = a₁ := by ext <;> simp [basis]
@[simp] theorem basis_one : basis F 1 = a₂ := by ext <;> simp [basis]
@[simp] theorem basis_two : basis F 2 = a₃ := by ext <;> simp [basis]
/-- Coordinate decomposition of `x : Lei1 F` along `a₁, a₂, a₃`. -/
theorem eq_smul_basis (x : Lei1 F) : x = x.c₁ • a₁ + x.c₂ • a₂ + x.c₃ • a₃ := by ext <;> simp
@[simp, grind =] theorem basis_repr_apply (x : Lei1 F) (i : Fin 3) :
    (basis F).repr x i = ![x.c₁, x.c₂, x.c₃] i := by simp [basis]

/-- Bracket `⁅x, y⁆ = (0, x₁ y₁, x₁ y₂)` on `Lei1 F`. -/
instance instBracket : Bracket (Lei1 F) (Lei1 F) := ⟨fun x y ↦ ⟨0, x.c₁ * y.c₁, x.c₁ * y.c₂⟩⟩
@[simp] theorem lie_c₁ (x y : Lei1 F) : ⁅x, y⁆.c₁ = 0 := rfl
@[simp] theorem lie_c₂ (x y : Lei1 F) : ⁅x, y⁆.c₂ = x.c₁ * y.c₁ := rfl
@[simp] theorem lie_c₃ (x y : Lei1 F) : ⁅x, y⁆.c₃ = x.c₁ * y.c₂ := rfl

/-- `LeftLeibnizRing` instance on `Lei1 F`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (Lei1 F) where
  add_lie _ _ _ := by ext <;> simp [add_mul]
  lie_add _ _ _ := by ext <;> simp [mul_add]
  leibniz_lie _ _ _ := by ext <;> simp [mul_left_comm]
/-- `LeftLeibnizAlgebra F` instance on `Lei1 F`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (Lei1 F) where
  smul_lie _ _ _ := by ext <;> simp [mul_assoc]
  lie_smul _ _ _ := by ext <;> simp [mul_left_comm]

@[simp] theorem lie_a₁_a₁ : ⁅(a₁ : Lei1 F), (a₁ : Lei1 F)⁆ = a₂ := by ext <;> simp
@[simp] theorem lie_a₁_a₂ : ⁅(a₁ : Lei1 F), (a₂ : Lei1 F)⁆ = a₃ := by ext <;> simp
@[simp] theorem lie_a₁_a₃ : ⁅(a₁ : Lei1 F), (a₃ : Lei1 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₁ : ⁅(a₂ : Lei1 F), (a₁ : Lei1 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₂ : ⁅(a₂ : Lei1 F), (a₂ : Lei1 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₃ : ⁅(a₂ : Lei1 F), (a₃ : Lei1 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₁ : ⁅(a₃ : Lei1 F), (a₁ : Lei1 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₂ : ⁅(a₃ : Lei1 F), (a₂ : Lei1 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₃ : ⁅(a₃ : Lei1 F), (a₃ : Lei1 F)⁆ = 0 := by ext <;> simp

end ModuleAndAlgebra
end Lei1

/-! ### `Lei2`: 3-dimensional nilpotent left Leibniz algebra of class 2 with 2D center -/

/-- The 3-dimensional nilpotent left Leibniz algebra `Lei₂(3, F)` with `⁅a₁, a₁⁆ = a₃`. -/
@[ext] structure Lei2 (F : Type u) where
  /-- Coordinate along `a₁`. -/ c₁ : F
  /-- Coordinate along `a₂`. -/ c₂ : F
  /-- Coordinate along `a₃`. -/ c₃ : F

namespace Lei2

/-- Coordinate equivalence between `Lei2 F` and `F × F × F`. -/
def equivProd {F : Type u} : Lei2 F ≃ F × F × F :=
  ⟨fun x ↦ (x.c₁, x.c₂, x.c₃), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

section ModuleAndAlgebra
variable {F : Type u} [CommRing F]

/-- Zero vector in `Lei2 F`. -/
instance instZero : Zero (Lei2 F) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `Lei2 F`. -/
instance instAdd : Add (Lei2 F) := ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩⟩
/-- Componentwise negation on `Lei2 F`. -/
instance instNeg : Neg (Lei2 F) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃⟩⟩
/-- Componentwise subtraction on `Lei2 F`. -/
instance instSub : Sub (Lei2 F) := ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩⟩
/-- Componentwise scalar multiplication on `Lei2 F`. -/
instance instSMul {R : Type*} [SMul R F] : SMul R (Lei2 F) :=
  ⟨fun r x ↦ ⟨r • x.c₁, r • x.c₂, r • x.c₃⟩⟩
/-- Additive commutative group structure on `Lei2 F`. -/
instance instAddCommGroup : AddCommGroup (Lei2 F) :=
  equivProd.injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `F`-module structure on `Lei2 F`. -/
instance instModule : Module F (Lei2 F) :=
  Function.Injective.module F ⟨⟨equivProd, rfl⟩, fun _ _ ↦ rfl⟩ equivProd.injective fun _ _ ↦ rfl

@[simp] theorem zero_c₁ : (0 : Lei2 F).c₁ = 0 := rfl
@[simp] theorem zero_c₂ : (0 : Lei2 F).c₂ = 0 := rfl
@[simp] theorem zero_c₃ : (0 : Lei2 F).c₃ = 0 := rfl
@[simp] theorem add_c₁ (x y : Lei2 F) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem add_c₂ (x y : Lei2 F) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp] theorem add_c₃ (x y : Lei2 F) : (x + y).c₃ = x.c₃ + y.c₃ := rfl
@[simp] theorem neg_c₁ (x : Lei2 F) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem neg_c₂ (x : Lei2 F) : (-x).c₂ = -x.c₂ := rfl
@[simp] theorem neg_c₃ (x : Lei2 F) : (-x).c₃ = -x.c₃ := rfl
@[simp] theorem sub_c₁ (x y : Lei2 F) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp] theorem sub_c₂ (x y : Lei2 F) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp] theorem sub_c₃ (x y : Lei2 F) : (x - y).c₃ = x.c₃ - y.c₃ := rfl
@[simp] theorem smul_c₁ (r : F) (x : Lei2 F) : (r • x).c₁ = r * x.c₁ := rfl
@[simp] theorem smul_c₂ (r : F) (x : Lei2 F) : (r • x).c₂ = r * x.c₂ := rfl
@[simp] theorem smul_c₃ (r : F) (x : Lei2 F) : (r • x).c₃ = r * x.c₃ := rfl

/-- Coordinate `F`-linear equivalence `Lei2 F ≃ₗ[F] (Fin 3 → F)`. -/
def equivFun : Lei2 F ≃ₗ[F] (Fin 3 → F) where
  toFun x := ![x.c₁, x.c₂, x.c₃]
  map_add' _ _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  map_smul' _ _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)

@[simp, grind =] theorem equivFun_apply (x : Lei2 F) : equivFun x = ![x.c₁, x.c₂, x.c₃] := rfl
@[simp, grind =] theorem equivFun_symm_apply (v : Fin 3 → F) :
    equivFun.symm v = ⟨v 0, v 1, v 2⟩ := rfl

variable (F) in
/-- Canonical `F`-basis `(a₁, a₂, a₃)` of `Lei2 F` indexed by `Fin 3`. -/
noncomputable def basis : Module.Basis (Fin 3) F (Lei2 F) :=
  (Pi.basisFun F (Fin 3)).map equivFun.symm

/-- `Lei2 F` is a free `F`-module. -/
instance instModuleFree : Module.Free F (Lei2 F) := Module.Free.of_basis (basis F)
/-- `Lei2 F` is a finitely generated `F`-module. -/
instance instModuleFinite : Module.Finite F (Lei2 F) := Module.Finite.of_basis (basis F)

variable (F) in
/-- `Lei2 F` has `F`-rank `3` over any commutative ring satisfying `StrongRankCondition`. -/
@[simp] theorem finrank_eq [StrongRankCondition F] : Module.finrank F (Lei2 F) = 3 := by
  rw [Module.finrank_eq_card_basis (basis F), Fintype.card_fin]

/-- First canonical basis element `a₁ = (1, 0, 0)` of `Lei2 F`. -/
@[simps] def a₁ : Lei2 F := ⟨1, 0, 0⟩
/-- Second canonical basis element `a₂ = (0, 1, 0)` of `Lei2 F`. -/
@[simps] def a₂ : Lei2 F := ⟨0, 1, 0⟩
/-- Third canonical basis element `a₃ = (0, 0, 1)` of `Lei2 F`. -/
@[simps] def a₃ : Lei2 F := ⟨0, 0, 1⟩

@[simp] theorem basis_zero : basis F 0 = a₁ := by ext <;> simp [basis]
@[simp] theorem basis_one : basis F 1 = a₂ := by ext <;> simp [basis]
@[simp] theorem basis_two : basis F 2 = a₃ := by ext <;> simp [basis]
/-- Coordinate decomposition of `x : Lei2 F` along `a₁, a₂, a₃`. -/
theorem eq_smul_basis (x : Lei2 F) : x = x.c₁ • a₁ + x.c₂ • a₂ + x.c₃ • a₃ := by ext <;> simp
@[simp, grind =] theorem basis_repr_apply (x : Lei2 F) (i : Fin 3) :
    (basis F).repr x i = ![x.c₁, x.c₂, x.c₃] i := by simp [basis]

/-- Bracket `⁅x, y⁆ = (0, 0, x₁ y₁)` on `Lei2 F`. -/
instance instBracket : Bracket (Lei2 F) (Lei2 F) := ⟨fun x y ↦ ⟨0, 0, x.c₁ * y.c₁⟩⟩
@[simp] theorem lie_c₁ (x y : Lei2 F) : ⁅x, y⁆.c₁ = 0 := rfl
@[simp] theorem lie_c₂ (x y : Lei2 F) : ⁅x, y⁆.c₂ = 0 := rfl
@[simp] theorem lie_c₃ (x y : Lei2 F) : ⁅x, y⁆.c₃ = x.c₁ * y.c₁ := rfl

/-- `LeftLeibnizRing` instance on `Lei2 F`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (Lei2 F) where
  add_lie _ _ _ := by ext <;> simp [add_mul]
  lie_add _ _ _ := by ext <;> simp [mul_add]
  leibniz_lie _ _ _ := by ext <;> simp
/-- `LeftLeibnizAlgebra F` instance on `Lei2 F`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (Lei2 F) where
  smul_lie _ _ _ := by ext <;> simp [mul_assoc]
  lie_smul _ _ _ := by ext <;> simp [mul_left_comm]

@[simp] theorem lie_a₁_a₁ : ⁅(a₁ : Lei2 F), (a₁ : Lei2 F)⁆ = a₃ := by ext <;> simp
@[simp] theorem lie_a₁_a₂ : ⁅(a₁ : Lei2 F), (a₂ : Lei2 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₁_a₃ : ⁅(a₁ : Lei2 F), (a₃ : Lei2 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₁ : ⁅(a₂ : Lei2 F), (a₁ : Lei2 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₂ : ⁅(a₂ : Lei2 F), (a₂ : Lei2 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₃ : ⁅(a₂ : Lei2 F), (a₃ : Lei2 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₁ : ⁅(a₃ : Lei2 F), (a₁ : Lei2 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₂ : ⁅(a₃ : Lei2 F), (a₂ : Lei2 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₃ : ⁅(a₃ : Lei2 F), (a₃ : Lei2 F)⁆ = 0 := by ext <;> simp

end ModuleAndAlgebra
end Lei2

/-! ### `Lei3`: 3-dimensional nilpotent left Leibniz algebra of class 2 with 1D center -/

/-- The 3-dimensional nilpotent left Leibniz algebra `Lei₃(3, F)` (`⁅a₁, a₁⁆ = ⁅a₁, a₂⁆ = a₃`). -/
@[ext] structure Lei3 (F : Type u) where
  /-- Coordinate along `a₁`. -/ c₁ : F
  /-- Coordinate along `a₂`. -/ c₂ : F
  /-- Coordinate along `a₃`. -/ c₃ : F

namespace Lei3

/-- Coordinate equivalence between `Lei3 F` and `F × F × F`. -/
def equivProd {F : Type u} : Lei3 F ≃ F × F × F :=
  ⟨fun x ↦ (x.c₁, x.c₂, x.c₃), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

section ModuleAndAlgebra
variable {F : Type u} [CommRing F]

/-- Zero vector in `Lei3 F`. -/
instance instZero : Zero (Lei3 F) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `Lei3 F`. -/
instance instAdd : Add (Lei3 F) := ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩⟩
/-- Componentwise negation on `Lei3 F`. -/
instance instNeg : Neg (Lei3 F) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃⟩⟩
/-- Componentwise subtraction on `Lei3 F`. -/
instance instSub : Sub (Lei3 F) := ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩⟩
/-- Componentwise scalar multiplication on `Lei3 F`. -/
instance instSMul {R : Type*} [SMul R F] : SMul R (Lei3 F) :=
  ⟨fun r x ↦ ⟨r • x.c₁, r • x.c₂, r • x.c₃⟩⟩
/-- Additive commutative group structure on `Lei3 F`. -/
instance instAddCommGroup : AddCommGroup (Lei3 F) :=
  equivProd.injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `F`-module structure on `Lei3 F`. -/
instance instModule : Module F (Lei3 F) :=
  Function.Injective.module F ⟨⟨equivProd, rfl⟩, fun _ _ ↦ rfl⟩ equivProd.injective fun _ _ ↦ rfl

@[simp] theorem zero_c₁ : (0 : Lei3 F).c₁ = 0 := rfl
@[simp] theorem zero_c₂ : (0 : Lei3 F).c₂ = 0 := rfl
@[simp] theorem zero_c₃ : (0 : Lei3 F).c₃ = 0 := rfl
@[simp] theorem add_c₁ (x y : Lei3 F) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem add_c₂ (x y : Lei3 F) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp] theorem add_c₃ (x y : Lei3 F) : (x + y).c₃ = x.c₃ + y.c₃ := rfl
@[simp] theorem neg_c₁ (x : Lei3 F) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem neg_c₂ (x : Lei3 F) : (-x).c₂ = -x.c₂ := rfl
@[simp] theorem neg_c₃ (x : Lei3 F) : (-x).c₃ = -x.c₃ := rfl
@[simp] theorem sub_c₁ (x y : Lei3 F) : (x - y).c₁ = x.c₁ - y.c₁ := rfl
@[simp] theorem sub_c₂ (x y : Lei3 F) : (x - y).c₂ = x.c₂ - y.c₂ := rfl
@[simp] theorem sub_c₃ (x y : Lei3 F) : (x - y).c₃ = x.c₃ - y.c₃ := rfl
@[simp] theorem smul_c₁ (r : F) (x : Lei3 F) : (r • x).c₁ = r * x.c₁ := rfl
@[simp] theorem smul_c₂ (r : F) (x : Lei3 F) : (r • x).c₂ = r * x.c₂ := rfl
@[simp] theorem smul_c₃ (r : F) (x : Lei3 F) : (r • x).c₃ = r * x.c₃ := rfl

/-- Coordinate `F`-linear equivalence `Lei3 F ≃ₗ[F] (Fin 3 → F)`. -/
def equivFun : Lei3 F ≃ₗ[F] (Fin 3 → F) where
  toFun x := ![x.c₁, x.c₂, x.c₃]
  map_add' _ _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  map_smul' _ _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv _ := by ext ⟨_ | _ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)

@[simp, grind =] theorem equivFun_apply (x : Lei3 F) : equivFun x = ![x.c₁, x.c₂, x.c₃] := rfl
@[simp, grind =] theorem equivFun_symm_apply (v : Fin 3 → F) :
    equivFun.symm v = ⟨v 0, v 1, v 2⟩ := rfl

variable (F) in
/-- Canonical `F`-basis `(a₁, a₂, a₃)` of `Lei3 F` indexed by `Fin 3`. -/
noncomputable def basis : Module.Basis (Fin 3) F (Lei3 F) :=
  (Pi.basisFun F (Fin 3)).map equivFun.symm

/-- `Lei3 F` is a free `F`-module. -/
instance instModuleFree : Module.Free F (Lei3 F) := Module.Free.of_basis (basis F)
/-- `Lei3 F` is a finitely generated `F`-module. -/
instance instModuleFinite : Module.Finite F (Lei3 F) := Module.Finite.of_basis (basis F)

variable (F) in
/-- `Lei3 F` has `F`-rank `3` over any commutative ring satisfying `StrongRankCondition`. -/
@[simp] theorem finrank_eq [StrongRankCondition F] : Module.finrank F (Lei3 F) = 3 := by
  rw [Module.finrank_eq_card_basis (basis F), Fintype.card_fin]

/-- First canonical basis element `a₁ = (1, 0, 0)` of `Lei3 F`. -/
@[simps] def a₁ : Lei3 F := ⟨1, 0, 0⟩
/-- Second canonical basis element `a₂ = (0, 1, 0)` of `Lei3 F`. -/
@[simps] def a₂ : Lei3 F := ⟨0, 1, 0⟩
/-- Third canonical basis element `a₃ = (0, 0, 1)` of `Lei3 F`. -/
@[simps] def a₃ : Lei3 F := ⟨0, 0, 1⟩

@[simp] theorem basis_zero : basis F 0 = a₁ := by ext <;> simp [basis]
@[simp] theorem basis_one : basis F 1 = a₂ := by ext <;> simp [basis]
@[simp] theorem basis_two : basis F 2 = a₃ := by ext <;> simp [basis]
/-- Coordinate decomposition of `x : Lei3 F` along `a₁, a₂, a₃`. -/
theorem eq_smul_basis (x : Lei3 F) : x = x.c₁ • a₁ + x.c₂ • a₂ + x.c₃ • a₃ := by ext <;> simp
@[simp, grind =] theorem basis_repr_apply (x : Lei3 F) (i : Fin 3) :
    (basis F).repr x i = ![x.c₁, x.c₂, x.c₃] i := by simp [basis]

/-- Bracket `⁅x, y⁆ = (0, 0, x₁ (y₁ + y₂))` on `Lei3 F`. -/
instance instBracket : Bracket (Lei3 F) (Lei3 F) :=
  ⟨fun x y ↦ ⟨0, 0, x.c₁ * (y.c₁ + y.c₂)⟩⟩
@[simp] theorem lie_c₁ (x y : Lei3 F) : ⁅x, y⁆.c₁ = 0 := rfl
@[simp] theorem lie_c₂ (x y : Lei3 F) : ⁅x, y⁆.c₂ = 0 := rfl
@[simp] theorem lie_c₃ (x y : Lei3 F) : ⁅x, y⁆.c₃ = x.c₁ * (y.c₁ + y.c₂) := rfl

/-- `LeftLeibnizRing` instance on `Lei3 F`. -/
instance instLeftLeibnizRing : LeftLeibnizRing (Lei3 F) where
  add_lie _ _ _ := by ext <;> simp [add_mul]
  lie_add _ _ _ := by ext <;> simp [add_add_add_comm, mul_add]
  leibniz_lie _ _ _ := by ext <;> simp
/-- `LeftLeibnizAlgebra F` instance on `Lei3 F`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra F (Lei3 F) where
  smul_lie _ _ _ := by ext <;> simp [mul_assoc]
  lie_smul _ _ _ := by ext <;> simp [← mul_add, mul_left_comm]

@[simp] theorem lie_a₁_a₁ : ⁅(a₁ : Lei3 F), (a₁ : Lei3 F)⁆ = a₃ := by ext <;> simp
@[simp] theorem lie_a₁_a₂ : ⁅(a₁ : Lei3 F), (a₂ : Lei3 F)⁆ = a₃ := by ext <;> simp
@[simp] theorem lie_a₁_a₃ : ⁅(a₁ : Lei3 F), (a₃ : Lei3 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₁ : ⁅(a₂ : Lei3 F), (a₁ : Lei3 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₂ : ⁅(a₂ : Lei3 F), (a₂ : Lei3 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₂_a₃ : ⁅(a₂ : Lei3 F), (a₃ : Lei3 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₁ : ⁅(a₃ : Lei3 F), (a₁ : Lei3 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₂ : ⁅(a₃ : Lei3 F), (a₂ : Lei3 F)⁆ = 0 := by ext <;> simp
@[simp] theorem lie_a₃_a₃ : ⁅(a₃ : Lei3 F), (a₃ : Lei3 F)⁆ = 0 := by ext <;> simp

/-- Every bracket in `Lei3 F` is an `F`-multiple of `a₃`. -/
theorem lie_eq_smul_a₃ (x y : Lei3 F) : ⁅x, y⁆ = (x.c₁ * (y.c₁ + y.c₂)) • a₃ := by ext <;> simp

private theorem mem_span_a₃_iff {z : Lei3 F} :
    z ∈ (F ∙ (a₃ : Lei3 F)) ↔ z.c₁ = 0 ∧ z.c₂ = 0 := by
  rw [Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨r, rfl⟩; simp, fun ⟨h₁, h₂⟩ ↦ ⟨z.c₃, by ext <;> simp [h₁, h₂]⟩⟩

private theorem a₃_mem_rightCenter :
    (a₃ : Lei3 F) ∈ LeftLeibnizAlgebra.rightCenter F (Lei3 F) := by
  rw [LeftLeibnizAlgebra.mem_rightCenter_iff]; intro x; ext <;> simp

end ModuleAndAlgebra

/-! ### Core submodule invariants of `Lei3` -/

/-- Over any commutative ring `F`, the vector `a₁ - a₂` lies in `rightCenter F (Lei3 F)`. -/
theorem a1_sub_a2_mem_rightCenter (F : Type u) [CommRing F] :
    (a₁ - a₂ : Lei3 F) ∈ LeftLeibnizAlgebra.rightCenter F (Lei3 F) := by
  rw [LeftLeibnizAlgebra.mem_rightCenter_iff]; intro x; ext <;> simp

private def rightCenterEquiv (F : Type u) [CommRing F] :
    LeftLeibnizAlgebra.rightCenter F (Lei3 F) ≃ₗ[F] (Fin 2 → F) where
  toFun z := ![z.1.c₁, z.1.c₃]
  map_add' _ _ := by ext ⟨_ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  map_smul' _ _ := by ext ⟨_ | _ | i, hi⟩ <;> first | rfl | exact absurd hi (by omega)
  invFun v := ⟨v 0 • (a₁ - a₂) + v 1 • a₃,
    add_mem (Submodule.smul_mem _ _ (a1_sub_a2_mem_rightCenter F))
      (Submodule.smul_mem _ _ a₃_mem_rightCenter)⟩
  left_inv z := by
    have h12 : z.1.c₁ + z.1.c₂ = 0 := by
      simpa using congrArg c₃ (LeftLeibnizAlgebra.mem_rightCenter_iff.mp z.2 a₁)
    ext <;> simp [eq_neg_of_add_eq_zero_right h12]
  right_inv v := by
    ext ⟨_ | _ | i, hi⟩
    · simp
    · simp
    · exact absurd hi (by omega)

/-- The Leibniz kernel of `Lei3 F` over a field `F` is spanned by `a₃`. -/
theorem leibnizKernel_eq (F : Type u) [Field F] :
    LeftLeibnizAlgebra.leibnizKernel F (Lei3 F) = F ∙ (a₃ : Lei3 F) := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩; change ⁅x, x⁆ ∈ F ∙ (a₃ : Lei3 F)
    rw [lie_eq_smul_a₃]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃)
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₁]
    exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel a₁

/-- The derived submodule `[Lei3 F, Lei3 F]` over a field `F` is spanned by `a₃`. -/
theorem derived_eq (F : Type u) [Field F] :
    LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤ = F ∙ (a₃ : Lei3 F) := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y _; rw [lie_eq_smul_a₃]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃)
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₁]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top

/-- The two-sided center of `Lei3 F` over a field `F` is spanned by `a₃`. -/
theorem center_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.center F (Lei3 F)).toSubmodule = F ∙ (a₃ : Lei3 F) := by
  ext z; rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_center_iff, mem_span_a₃_iff]
  refine ⟨fun hz ↦ ?_, fun ⟨hc₁, hc₂⟩ ↦
    ⟨fun x ↦ by ext <;> simp [hc₁], fun x ↦ by ext <;> simp [hc₁, hc₂]⟩⟩
  · have h1 : z.c₁ = 0 := by simpa using congrArg c₃ (hz.1 a₁)
    exact ⟨h1, by simpa [h1] using congrArg c₃ (hz.2 a₁)⟩

/-- The left center of `Lei3 F` over a field `F` equals `F a₂ ⊔ F a₃`. -/
theorem leftCenter_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.leftCenter F (Lei3 F)).toSubmodule =
      (F ∙ (a₂ : Lei3 F)) ⊔ (F ∙ (a₃ : Lei3 F)) := by
  refine le_antisymm (fun z hz ↦ ?_) (sup_le ?_ ?_)
  · have h1 : z.c₁ = 0 := by
      simpa using congrArg c₃ (LeftLeibnizAlgebra.mem_leftCenter_iff.mp hz a₁)
    have hz_eq : z = z.c₂ • a₂ + z.c₃ • a₃ := by ext <;> simp [h1]
    rw [hz_eq]; exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₂))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))
  · rw [Submodule.span_singleton_le_iff_mem, LeftLeibnizIdeal.mem_toSubmodule,
      LeftLeibnizAlgebra.mem_leftCenter_iff]
    exact fun x ↦ by ext <;> simp
  · rw [Submodule.span_singleton_le_iff_mem, LeftLeibnizIdeal.mem_toSubmodule,
      LeftLeibnizAlgebra.mem_leftCenter_iff]
    exact fun x ↦ by ext <;> simp

/-- Over any field `F`, the vector `a₁ - a₂` does not belong to `F ∙ a₃`. -/
theorem a1_sub_a2_notMem_span_a3 (F : Type u) [Field F] :
    (a₁ - a₂ : Lei3 F) ∉ (F ∙ (a₃ : Lei3 F)) := by rw [mem_span_a₃_iff]; simp

/-- Over any field `F`, the right center of `Lei3 F` is strictly larger than `F ∙ a₃`. -/
theorem rightCenter_ne_span_a3 (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.rightCenter F (Lei3 F)).toSubmodule ≠ (F ∙ (a₃ : Lei3 F)) :=
  fun h ↦ a1_sub_a2_notMem_span_a3 F (h ▸ a1_sub_a2_mem_rightCenter F)

/-- Over any field `F`, the right center of `Lei3 F` equals `F (a₁ - a₂) ⊔ F a₃`. -/
theorem rightCenter_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.rightCenter F (Lei3 F)).toSubmodule =
      (F ∙ (a₁ - a₂ : Lei3 F)) ⊔ (F ∙ (a₃ : Lei3 F)) := by
  refine le_antisymm (fun z hz ↦ ?_) (sup_le ?_ ?_)
  · have h12 : z.c₁ + z.c₂ = 0 := by
      simpa using congrArg c₃ (LeftLeibnizAlgebra.mem_rightCenter_iff.mp hz a₁)
    have hz_eq : z = z.c₁ • (a₁ - a₂) + z.c₃ • a₃ := by
      ext <;> simp [eq_neg_of_add_eq_zero_right h12]
    rw [hz_eq]; exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (a₁ - a₂)))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))
  · rw [Submodule.span_singleton_le_iff_mem, LeftLeibnizSubalgebra.mem_toSubmodule]
    exact a1_sub_a2_mem_rightCenter F
  · rw [Submodule.span_singleton_le_iff_mem, LeftLeibnizSubalgebra.mem_toSubmodule]
    exact a₃_mem_rightCenter

/-- Over any field `F`, the right center of `Lei3 F` has dimension `2`. -/
theorem finrank_rightCenter (F : Type u) [Field F] :
    Module.finrank F (LeftLeibnizAlgebra.rightCenter F (Lei3 F)) = 2 := by
  rw [(rightCenterEquiv F).finrank_eq, Module.finrank_fin_fun]

end Lei3

end Papers.arxiv_2305_00592
