module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17409.DualLieFormExamples

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Type [8] Dual Lie Superalgebra 2-Form Cohomology (`arXiv:2306.17409`, Example 3.3)

This module formalizes Example 3.3 in Section 3.1 of Kentaro Mikami,
Tadayoshi Mizutani, and Hajime Sato, *Poisson-like cohomologies associated with some Lie
superalgebras* (`arXiv:2306.17409v1`), under standard Lean axioms:

1. **The 5-dimensional Type [8] Lie algebra `TypeEightLieAlgebra u` and its dual differential**:
   defines `TypeEightLieAlgebra u` (`u : ℝ`) on `ℝ^5` with basis `y_1, …, y_5` satisfying
   `[y_2, y_5] = y_1`, `[y_3, y_5] = y_3`, `[y_4, y_5] = u • y_4`, and proves
   `d z_1 = -z_{25}`, `d z_2 = 0`, `d z_3 = -z_{35}`, `d z_4 = -u • z_{45}`, `d z_5 = 0`.
2. **General 2-form bracket criterion**: for any `2`-form
   `φ = ∑_{k=1}^{10} c_k e_k` on `TypeEightLieAlgebra u*`, proves
   `[φ, φ] = (2 * (1 + u) * (c_1 c_8 - c_2 c_6 + c_3 c_5)) • z_{12345}` and
   `[φ, φ] = 0 ↔ 2 * (1 + u) * (c_1 c_8 - c_2 c_6 + c_3 c_5) = 0`.
3. **The `1 + u = 0` regime**: shows `[φ, φ] = 0` and `IsCoboundaryOp` for every `2`-form `φ`,
   establishes the exact matrix representations `typeEightMinusOneMat03 c` (`1 × 10`),
   `typeEightMinusOneMat14 c` (`5 × 5`), and proves `d_φ` vanishes on `⋀^i` for `i ≥ 2`.
4. **The `1 + u ≠ 0` regime**: characterizes `[φ, φ] = 0 ↔ c_1 c_8 - c_2 c_6 + c_3 c_5 = 0`; shows
   `d_φ = 0` when `c_1 = c_2 = c_3 = c_5 = c_6 = c_8 = 0`; and when `c_8 ≠ 0` and
   `c_1 = (c_2 c_6 - c_3 c_5) / c_8`, establishes `IsCoboundaryOp`, the exact matrix
   representations `typeEightGenMat03 u c`, `typeEightGenMat14 u c`, `typeEightGenMat25 u c`, and
   proves their exact ranks `rank A(0, 3) = 1`, `rank A(1, 4) = 2`, and `rank A(2, 5) = 1`.

## Main declarations

- `Papers.arxiv_2306_17409.TypeEightLieAlgebra`, `Papers.arxiv_2306_17409.typeEightBasis`,
  `Papers.arxiv_2306_17409.diff_typeEightZ`, `Papers.arxiv_2306_17409.typeEightTwoForm`.
- `Papers.arxiv_2306_17409.dualLieSuperBracket_typeEightTwoForm_self`,
  `Papers.arxiv_2306_17409.dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff`.
- `Papers.arxiv_2306_17409.typeEightMinusOneMat03`,
  `Papers.arxiv_2306_17409.typeEightMinusOneMat14`,
  `Papers.arxiv_2306_17409.toMatrix_transpose_typeEightMinusOnePiece0`,
  `Papers.arxiv_2306_17409.toMatrix_transpose_typeEightMinusOnePiece1`.
- `Papers.arxiv_2306_17409.typeEightGenMat03`, `Papers.arxiv_2306_17409.typeEightGenMat14`,
  `Papers.arxiv_2306_17409.typeEightGenMat25`,
  `Papers.arxiv_2306_17409.rank_typeEightGenMat03`,
  `Papers.arxiv_2306_17409.rank_typeEightGenMat14`,
  `Papers.arxiv_2306_17409.rank_typeEightGenMat25`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Example 3.3 /  (`lines 1119–1221`): `TypeEightLieAlgebra`,
    `diff_typeEightZ`, `dualLieSuperBracket_typeEightTwoForm_self`,
    `dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff`,
    `toMatrix_transpose_typeEightMinusOnePiece0`,
    `toMatrix_transpose_typeEightMinusOnePiece1`,
    `coboundaryOp_typeEightTwoForm_eq_zero_of_all_zero`,
    `toMatrix_transpose_typeEightGenPiece0`, `toMatrix_transpose_typeEightGenPiece1`,
    `toMatrix_transpose_typeEightGenPiece2`, `rank_typeEightGenMat03`,
    `rank_typeEightGenMat14`, `rank_typeEightGenMat25`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum ExteriorAlgebra Matrix

namespace Papers.arxiv_2306_17409

/-! ### 1. The 5-dimensional Type [8] Lie algebra and its dual exterior algebra -/

section TypeEightCarrierAndDiff

/-- The 5-dimensional real Lie algebra of Type [8] parameterized by `u : ℝ`, spanned by
`y_1, y_2, y_3, y_4, y_5` with nonzero brackets `[y_2, y_5] = y_1`, `[y_3, y_5] = y_3`, and
`[y_4, y_5] = u • y_4`. -/
@[ext]
structure TypeEightLieAlgebra (u : ℝ) where
  /-- Coordinates `(x_1, x_2, x_3, x_4, x_5)` in the standard basis `(y_1, …, y_5)`. -/
  coords : Fin 5 → ℝ

namespace TypeEightLieAlgebra

variable {u : ℝ}

instance instZero : Zero (TypeEightLieAlgebra u) := ⟨⟨0⟩⟩
instance instAdd : Add (TypeEightLieAlgebra u) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg (TypeEightLieAlgebra u) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub (TypeEightLieAlgebra u) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulReal : SMul ℝ (TypeEightLieAlgebra u) := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

@[simp, grind =] theorem zero_coords : (0 : TypeEightLieAlgebra u).coords = 0 := by rfl
@[simp, grind =]
theorem add_coords (x y : TypeEightLieAlgebra u) :
    (x + y).coords = x.coords + y.coords := by rfl
@[simp, grind =]
theorem neg_coords (x : TypeEightLieAlgebra u) : (-x).coords = -x.coords := by rfl
@[simp, grind =]
theorem sub_coords (x y : TypeEightLieAlgebra u) :
    (x - y).coords = x.coords - y.coords := by rfl
@[simp, grind =]
theorem smul_coords (r : ℝ) (x : TypeEightLieAlgebra u) :
    (r • x).coords = r • x.coords := by rfl

instance instAddCommGroup : AddCommGroup (TypeEightLieAlgebra u) where
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  nsmul n x := ⟨n • x.coords⟩
  nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul n x := ⟨n • x.coords⟩
  zsmul_zero' x := by ext i; exact zero_zsmul (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext i; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _

instance instModule : Module ℝ (TypeEightLieAlgebra u) where
  one_smul x := by ext i; exact one_smul ℝ (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul ℝ (x.coords i)

instance instBracket : Bracket (TypeEightLieAlgebra u) (TypeEightLieAlgebra u) where
  bracket x y :=
    ⟨![x.coords 1 * y.coords 4 - x.coords 4 * y.coords 1,
      0,
      x.coords 2 * y.coords 4 - x.coords 4 * y.coords 2,
      u * (x.coords 3 * y.coords 4 - x.coords 4 * y.coords 3),
      0]⟩

theorem lie_def (x y : TypeEightLieAlgebra u) :
    ⁅x, y⁆ =
      ⟨![x.coords 1 * y.coords 4 - x.coords 4 * y.coords 1,
        0,
        x.coords 2 * y.coords 4 - x.coords 4 * y.coords 2,
        u * (x.coords 3 * y.coords 4 - x.coords 4 * y.coords 3),
        0]⟩ := by rfl

@[simp, grind =]
theorem lie_coords (x y : TypeEightLieAlgebra u) :
    ⁅x, y⁆.coords =
      ![x.coords 1 * y.coords 4 - x.coords 4 * y.coords 1,
        0,
        x.coords 2 * y.coords 4 - x.coords 4 * y.coords 2,
        u * (x.coords 3 * y.coords 4 - x.coords 4 * y.coords 3),
        0] := by rfl

instance instLieRing : LieRing (TypeEightLieAlgebra u) where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp [-mul_eq_zero] <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp <;> ring

instance instLieAlgebra : LieAlgebra ℝ (TypeEightLieAlgebra u) where
  lie_smul r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Coordinate `ℝ`-linear equivalence `TypeEightLieAlgebra u ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def equivFun : TypeEightLieAlgebra u ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := x.coords
  invFun v := ⟨v⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem equivFun_apply (x : TypeEightLieAlgebra u) : equivFun x = x.coords := by rfl

@[simp, grind =]
theorem equivFun_symm_apply (v : Fin 5 → ℝ) :
    (equivFun.symm v : TypeEightLieAlgebra u).coords = v := by rfl

end TypeEightLieAlgebra

/-- Standard basis `(y_1, y_2, y_3, y_4, y_5)` of `TypeEightLieAlgebra u`. -/
noncomputable def typeEightBasis (u : ℝ) : Module.Basis (Fin 5) ℝ (TypeEightLieAlgebra u) :=
  (Pi.basisFun ℝ (Fin 5)).map TypeEightLieAlgebra.equivFun.symm

theorem typeEightBasis_def (u : ℝ) :
    typeEightBasis u = (Pi.basisFun ℝ (Fin 5)).map TypeEightLieAlgebra.equivFun.symm := by rfl

@[simp, grind =]
theorem typeEightBasis_coords (u : ℝ) (i : Fin 5) :
    (typeEightBasis u i).coords = Pi.single i 1 := by
  simp [typeEightBasis]

@[simp, grind =]
theorem typeEightBasis_repr_apply (u : ℝ) (x : TypeEightLieAlgebra u) (i : Fin 5) :
    (typeEightBasis u).repr x i = x.coords i := by
  simp [typeEightBasis]

@[grind =]
theorem typeEightBasis_dualBasis_apply (u : ℝ) (i : Fin 5) (x : TypeEightLieAlgebra u) :
    (typeEightBasis u).dualBasis i x = x.coords i := by
  rw [Module.Basis.dualBasis_apply, typeEightBasis_repr_apply]

/-- Complete bracket relations on `typeEightBasis u`. -/
theorem lie_typeEightBasis (u : ℝ) :
    ⁅typeEightBasis u 0, typeEightBasis u 1⁆ = 0 ∧
    ⁅typeEightBasis u 0, typeEightBasis u 2⁆ = 0 ∧
    ⁅typeEightBasis u 0, typeEightBasis u 3⁆ = 0 ∧
    ⁅typeEightBasis u 0, typeEightBasis u 4⁆ = 0 ∧
    ⁅typeEightBasis u 1, typeEightBasis u 2⁆ = 0 ∧
    ⁅typeEightBasis u 1, typeEightBasis u 3⁆ = 0 ∧
    ⁅typeEightBasis u 1, typeEightBasis u 4⁆ = typeEightBasis u 0 ∧
    ⁅typeEightBasis u 2, typeEightBasis u 3⁆ = 0 ∧
    ⁅typeEightBasis u 2, typeEightBasis u 4⁆ = typeEightBasis u 2 ∧
    ⁅typeEightBasis u 3, typeEightBasis u 4⁆ = u • typeEightBasis u 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> simp)

/-- Dual degree-`1` generator `z_{i+1} = ι((typeEightBasis u).dualBasis i)`. -/
noncomputable def typeEightZ (u : ℝ) (i : Fin 5) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  ExteriorAlgebra.ι ℝ ((typeEightBasis u).dualBasis i)

theorem typeEightZ_def (u : ℝ) (i : Fin 5) :
    typeEightZ u i = ExteriorAlgebra.ι ℝ ((typeEightBasis u).dualBasis i) := by rfl

/-- Ordered `2`-form basis element `z_1 ∧ z_2` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ12 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1
/-- Ordered `2`-form basis element `z_1 ∧ z_3` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ13 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 2
/-- Ordered `2`-form basis element `z_1 ∧ z_4` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ14 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 3
/-- Ordered `2`-form basis element `z_1 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ15 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 4
/-- Ordered `2`-form basis element `z_2 ∧ z_3` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ23 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 1 * typeEightZ u 2
/-- Ordered `2`-form basis element `z_2 ∧ z_4` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ24 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 1 * typeEightZ u 3
/-- Ordered `2`-form basis element `z_2 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ25 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 1 * typeEightZ u 4
/-- Ordered `2`-form basis element `z_3 ∧ z_4` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ34 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 2 * typeEightZ u 3
/-- Ordered `2`-form basis element `z_3 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ35 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 2 * typeEightZ u 4
/-- Ordered `2`-form basis element `z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ45 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 3 * typeEightZ u 4

theorem typeEightZ12_def (u : ℝ) : typeEightZ12 u = typeEightZ u 0 * typeEightZ u 1 := by rfl
theorem typeEightZ13_def (u : ℝ) : typeEightZ13 u = typeEightZ u 0 * typeEightZ u 2 := by rfl
theorem typeEightZ14_def (u : ℝ) : typeEightZ14 u = typeEightZ u 0 * typeEightZ u 3 := by rfl
theorem typeEightZ15_def (u : ℝ) : typeEightZ15 u = typeEightZ u 0 * typeEightZ u 4 := by rfl
theorem typeEightZ23_def (u : ℝ) : typeEightZ23 u = typeEightZ u 1 * typeEightZ u 2 := by rfl
theorem typeEightZ24_def (u : ℝ) : typeEightZ24 u = typeEightZ u 1 * typeEightZ u 3 := by rfl
theorem typeEightZ25_def (u : ℝ) : typeEightZ25 u = typeEightZ u 1 * typeEightZ u 4 := by rfl
theorem typeEightZ34_def (u : ℝ) : typeEightZ34 u = typeEightZ u 2 * typeEightZ u 3 := by rfl
theorem typeEightZ35_def (u : ℝ) : typeEightZ35 u = typeEightZ u 2 * typeEightZ u 4 := by rfl
theorem typeEightZ45_def (u : ℝ) : typeEightZ45 u = typeEightZ u 3 * typeEightZ u 4 := by rfl

/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_3` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ123 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2
/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_4` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ124 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 3
/-- Ordered `3`-form basis element `z_1 ∧ z_2 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ125 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 4
/-- Ordered `3`-form basis element `z_1 ∧ z_3 ∧ z_4` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ134 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 3
/-- Ordered `3`-form basis element `z_1 ∧ z_3 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ135 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 4
/-- Ordered `3`-form basis element `z_1 ∧ z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ145 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 3 * typeEightZ u 4
/-- Ordered `3`-form basis element `z_2 ∧ z_3 ∧ z_4` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ234 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3
/-- Ordered `3`-form basis element `z_2 ∧ z_3 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ235 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 4
/-- Ordered `3`-form basis element `z_2 ∧ z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ245 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 1 * typeEightZ u 3 * typeEightZ u 4
/-- Ordered `3`-form basis element `z_3 ∧ z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ345 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4

theorem typeEightZ123_def (u : ℝ) :
    typeEightZ123 u = typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 := by rfl
theorem typeEightZ124_def (u : ℝ) :
    typeEightZ124 u = typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 3 := by rfl
theorem typeEightZ125_def (u : ℝ) :
    typeEightZ125 u = typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 4 := by rfl
theorem typeEightZ134_def (u : ℝ) :
    typeEightZ134 u = typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 3 := by rfl
theorem typeEightZ135_def (u : ℝ) :
    typeEightZ135 u = typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 4 := by rfl
theorem typeEightZ145_def (u : ℝ) :
    typeEightZ145 u = typeEightZ u 0 * typeEightZ u 3 * typeEightZ u 4 := by rfl
theorem typeEightZ234_def (u : ℝ) :
    typeEightZ234 u = typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3 := by rfl
theorem typeEightZ235_def (u : ℝ) :
    typeEightZ235 u = typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 4 := by rfl
theorem typeEightZ245_def (u : ℝ) :
    typeEightZ245 u = typeEightZ u 1 * typeEightZ u 3 * typeEightZ u 4 := by rfl
theorem typeEightZ345_def (u : ℝ) :
    typeEightZ345 u = typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4 := by rfl

/-- Ordered `4`-form basis element `z_1 ∧ z_2 ∧ z_3 ∧ z_4` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ1234 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3
/-- Ordered `4`-form basis element `z_1 ∧ z_2 ∧ z_3 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ1235 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 4
/-- Ordered `4`-form basis element `z_1 ∧ z_2 ∧ z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ1245 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 3 * typeEightZ u 4
/-- Ordered `4`-form basis element `z_1 ∧ z_3 ∧ z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ1345 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4
/-- Ordered `4`-form basis element `z_2 ∧ z_3 ∧ z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ2345 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4
/-- Top `5`-form basis element `z_1 ∧ z_2 ∧ z_3 ∧ z_4 ∧ z_5` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightZ12345 (u : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4

theorem typeEightZ1234_def (u : ℝ) :
    typeEightZ1234 u =
      typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3 := by rfl
theorem typeEightZ1235_def (u : ℝ) :
    typeEightZ1235 u =
      typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 4 := by rfl
theorem typeEightZ1245_def (u : ℝ) :
    typeEightZ1245 u =
      typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 3 * typeEightZ u 4 := by rfl
theorem typeEightZ1345_def (u : ℝ) :
    typeEightZ1345 u =
      typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4 := by rfl
theorem typeEightZ2345_def (u : ℝ) :
    typeEightZ2345 u =
      typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4 := by rfl
theorem typeEightZ12345_def (u : ℝ) :
    typeEightZ12345 u =
      typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4 := by rfl

@[simp] private lemma ez_self (u : ℝ) (i : Fin 5) : typeEightZ u i * typeEightZ u i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

@[simp] private lemma mul_ez_self (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) (i : Fin 5) :
    x * typeEightZ u i * typeEightZ u i = 0 := by rw [mul_assoc, ez_self, mul_zero]

private lemma ez_swap {u : ℝ} {i j : Fin 5} :
    typeEightZ u i * typeEightZ u j = -(typeEightZ u j * typeEightZ u i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private lemma mul_ez_swap {u : ℝ}
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) {i j : Fin 5} :
    x * typeEightZ u i * typeEightZ u j = -(x * typeEightZ u j * typeEightZ u i) := by
  rw [mul_assoc, ez_swap, mul_neg, ← mul_assoc]

@[simp] private lemma esw10 (u : ℝ) :
    typeEightZ u 1 * typeEightZ u 0 = -(typeEightZ u 0 * typeEightZ u 1) := ez_swap
@[simp] private lemma esw20 (u : ℝ) :
    typeEightZ u 2 * typeEightZ u 0 = -(typeEightZ u 0 * typeEightZ u 2) := ez_swap
@[simp] private lemma esw21 (u : ℝ) :
    typeEightZ u 2 * typeEightZ u 1 = -(typeEightZ u 1 * typeEightZ u 2) := ez_swap
@[simp] private lemma esw30 (u : ℝ) :
    typeEightZ u 3 * typeEightZ u 0 = -(typeEightZ u 0 * typeEightZ u 3) := ez_swap
@[simp] private lemma esw31 (u : ℝ) :
    typeEightZ u 3 * typeEightZ u 1 = -(typeEightZ u 1 * typeEightZ u 3) := ez_swap
@[simp] private lemma esw32 (u : ℝ) :
    typeEightZ u 3 * typeEightZ u 2 = -(typeEightZ u 2 * typeEightZ u 3) := ez_swap
@[simp] private lemma esw40 (u : ℝ) :
    typeEightZ u 4 * typeEightZ u 0 = -(typeEightZ u 0 * typeEightZ u 4) := ez_swap
@[simp] private lemma esw41 (u : ℝ) :
    typeEightZ u 4 * typeEightZ u 1 = -(typeEightZ u 1 * typeEightZ u 4) := ez_swap
@[simp] private lemma esw42 (u : ℝ) :
    typeEightZ u 4 * typeEightZ u 2 = -(typeEightZ u 2 * typeEightZ u 4) := ez_swap
@[simp] private lemma esw43 (u : ℝ) :
    typeEightZ u 4 * typeEightZ u 3 = -(typeEightZ u 3 * typeEightZ u 4) := ez_swap

@[simp] private lemma mesw10 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 1 * typeEightZ u 0 = -(x * typeEightZ u 0 * typeEightZ u 1) := mul_ez_swap x
@[simp] private lemma mesw20 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 2 * typeEightZ u 0 = -(x * typeEightZ u 0 * typeEightZ u 2) := mul_ez_swap x
@[simp] private lemma mesw21 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 2 * typeEightZ u 1 = -(x * typeEightZ u 1 * typeEightZ u 2) := mul_ez_swap x
@[simp] private lemma mesw30 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 3 * typeEightZ u 0 = -(x * typeEightZ u 0 * typeEightZ u 3) := mul_ez_swap x
@[simp] private lemma mesw31 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 3 * typeEightZ u 1 = -(x * typeEightZ u 1 * typeEightZ u 3) := mul_ez_swap x
@[simp] private lemma mesw32 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 3 * typeEightZ u 2 = -(x * typeEightZ u 2 * typeEightZ u 3) := mul_ez_swap x
@[simp] private lemma mesw40 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 4 * typeEightZ u 0 = -(x * typeEightZ u 0 * typeEightZ u 4) := mul_ez_swap x
@[simp] private lemma mesw41 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 4 * typeEightZ u 1 = -(x * typeEightZ u 1 * typeEightZ u 4) := mul_ez_swap x
@[simp] private lemma mesw42 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 4 * typeEightZ u 2 = -(x * typeEightZ u 2 * typeEightZ u 4) := mul_ez_swap x
@[simp] private lemma mesw43 (u : ℝ)
    (x : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    x * typeEightZ u 4 * typeEightZ u 3 = -(x * typeEightZ u 3 * typeEightZ u 4) := mul_ez_swap x

private def t8Emb0 : Fin 1 → (Fin 0 ↪o Fin 5) := fun _ ↦
  OrderEmbedding.ofStrictMono ![] (fun i _ _ ↦ Fin.elim0 i)
private def t8Emb1 : Fin 5 → (Fin 1 ↪o Fin 5) := mkFinOrderEmb1
private def t8Emb2 : Fin 10 → (Fin 2 ↪o Fin 5)
  | 0 => mkFinOrderEmb2 0 1 (by decide) | 1 => mkFinOrderEmb2 0 2 (by decide)
  | 2 => mkFinOrderEmb2 0 3 (by decide) | 3 => mkFinOrderEmb2 0 4 (by decide)
  | 4 => mkFinOrderEmb2 1 2 (by decide) | 5 => mkFinOrderEmb2 1 3 (by decide)
  | 6 => mkFinOrderEmb2 1 4 (by decide) | 7 => mkFinOrderEmb2 2 3 (by decide)
  | 8 => mkFinOrderEmb2 2 4 (by decide) | 9 => mkFinOrderEmb2 3 4 (by decide)
private def t8Emb3 : Fin 10 → (Fin 3 ↪o Fin 5)
  | 0 => mkFinOrderEmb3 0 1 2 (by decide) (by decide)
  | 1 => mkFinOrderEmb3 0 1 3 (by decide) (by decide)
  | 2 => mkFinOrderEmb3 0 1 4 (by decide) (by decide)
  | 3 => mkFinOrderEmb3 0 2 3 (by decide) (by decide)
  | 4 => mkFinOrderEmb3 0 2 4 (by decide) (by decide)
  | 5 => mkFinOrderEmb3 0 3 4 (by decide) (by decide)
  | 6 => mkFinOrderEmb3 1 2 3 (by decide) (by decide)
  | 7 => mkFinOrderEmb3 1 2 4 (by decide) (by decide)
  | 8 => mkFinOrderEmb3 1 3 4 (by decide) (by decide)
  | 9 => mkFinOrderEmb3 2 3 4 (by decide) (by decide)
private def t8Emb4 : Fin 5 → (Fin 4 ↪o Fin 5)
  | 0 => mkFinOrderEmb4 0 1 2 3 (by decide) (by decide) (by decide)
  | 1 => mkFinOrderEmb4 0 1 2 4 (by decide) (by decide) (by decide)
  | 2 => mkFinOrderEmb4 0 1 3 4 (by decide) (by decide) (by decide)
  | 3 => mkFinOrderEmb4 0 2 3 4 (by decide) (by decide) (by decide)
  | 4 => mkFinOrderEmb4 1 2 3 4 (by decide) (by decide) (by decide)
private def t8Emb5 : Fin 1 → (Fin 5 ↪o Fin 5) := fun _ ↦
  mkFinOrderEmb5 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ (TypeEightLieAlgebra u) 1` (`⋀^0`, `[1]`). -/
noncomputable def typeEightExtBasis0 (u : ℝ) :
    Module.Basis (Fin 1) ℝ (dualLiePosGrading ℝ (TypeEightLieAlgebra u) 1) :=
  mkDualPosGradingBasis (k := 0) (typeEightBasis u) t8Emb0 (fun i j _ ↦ Subsingleton.elim i j)
    (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ (TypeEightLieAlgebra u) 2` (`⋀^1`, `z_1..z_5`). -/
noncomputable def typeEightExtBasis1 (u : ℝ) :
    Module.Basis (Fin 5) ℝ (dualLiePosGrading ℝ (TypeEightLieAlgebra u) 2) :=
  mkDualPosGradingBasis (k := 1) (typeEightBasis u) t8Emb1
    (fun i j h ↦ by simpa [t8Emb1] using congrArg (fun g : Fin 1 ↪o Fin 5 ↦ g 0) h) (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3` (`⋀^2`, `z_{12}..z_{45}`). -/
noncomputable def typeEightExtBasis2 (u : ℝ) :
    Module.Basis (Fin 10) ℝ (dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3) :=
  mkDualPosGradingBasis (k := 2) (typeEightBasis u) t8Emb2 (fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (dsimp at h; first
      | rfl
      | (have hv := congrArg (fun g : Fin 2 ↪o Fin 5 ↦ (g 0, g 1)) h; simp [t8Emb2] at hv)))
    (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ (TypeEightLieAlgebra u) 4`
(`⋀^3`, `z_{123}..z_{345}`). -/
noncomputable def typeEightExtBasis3 (u : ℝ) :
    Module.Basis (Fin 10) ℝ (dualLiePosGrading ℝ (TypeEightLieAlgebra u) 4) :=
  mkDualPosGradingBasis (k := 3) (typeEightBasis u) t8Emb3 (fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (dsimp at h; first
      | rfl
      | (have hv := congrArg (fun g : Fin 3 ↪o Fin 5 ↦ (g 0, g 1, g 2)) h; simp [t8Emb3] at hv)))
    (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ (TypeEightLieAlgebra u) 5`
(`⋀^4`, `z_{1234}..z_{2345}`). -/
noncomputable def typeEightExtBasis4 (u : ℝ) :
    Module.Basis (Fin 5) ℝ (dualLiePosGrading ℝ (TypeEightLieAlgebra u) 5) :=
  mkDualPosGradingBasis (k := 4) (typeEightBasis u) t8Emb4 (fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> (dsimp at h; first
      | rfl
      | (have hv := congrArg (fun g : Fin 4 ↪o Fin 5 ↦ (g 0, g 1, g 2, g 3)) h
         simp [t8Emb4] at hv)))
    (by decide)

/-- Ordered basis of `dualLiePosGrading ℝ (TypeEightLieAlgebra u) 6` (`⋀^5`, `[z_{12345}]`). -/
noncomputable def typeEightExtBasis5 (u : ℝ) :
    Module.Basis (Fin 1) ℝ (dualLiePosGrading ℝ (TypeEightLieAlgebra u) 6) :=
  mkDualPosGradingBasis (k := 5) (typeEightBasis u) t8Emb5 (fun i j _ ↦ Subsingleton.elim i j)
    (by decide)

@[simp, grind =]
theorem coe_typeEightExtBasis0 (u : ℝ) (i : Fin 1) :
    (typeEightExtBasis0 u i : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) = 1 :=
  coe_mkDualPosGradingBasis_zero (typeEightBasis u) t8Emb0 _ _ i

@[simp, grind =]
theorem coe_typeEightExtBasis1 (u : ℝ) (i : Fin 5) :
    (typeEightExtBasis1 u i : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) =
      typeEightZ u i := by
  refine (coe_mkDualPosGradingBasis_one (typeEightBasis u) t8Emb1 _ _ i).trans ?_
  rw [← typeEightZ_def]; simp [t8Emb1]

theorem coe_typeEightExtBasis2 (u : ℝ) :
    (fun m : Fin 10 ↦
        (typeEightExtBasis2 u m : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)))) =
      ![typeEightZ12 u, typeEightZ13 u, typeEightZ14 u, typeEightZ15 u,
        typeEightZ23 u, typeEightZ24 u, typeEightZ25 u, typeEightZ34 u,
        typeEightZ35 u, typeEightZ45 u] := by
  ext m
  refine (coe_mkDualPosGradingBasis_two (typeEightBasis u) t8Emb2 _ _ m).trans ?_
  simp only [← typeEightZ_def]
  fin_cases m <;>
    simp [t8Emb2, typeEightZ12_def, typeEightZ13_def, typeEightZ14_def, typeEightZ15_def,
      typeEightZ23_def, typeEightZ24_def, typeEightZ25_def, typeEightZ34_def,
      typeEightZ35_def, typeEightZ45_def]

theorem coe_typeEightExtBasis3 (u : ℝ) :
    (fun m : Fin 10 ↦
        (typeEightExtBasis3 u m : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)))) =
      ![typeEightZ123 u, typeEightZ124 u, typeEightZ125 u, typeEightZ134 u,
        typeEightZ135 u, typeEightZ145 u, typeEightZ234 u, typeEightZ235 u,
        typeEightZ245 u, typeEightZ345 u] := by
  ext m
  refine (coe_mkDualPosGradingBasis_three (typeEightBasis u) t8Emb3 _ _ m).trans ?_
  simp only [← typeEightZ_def]
  fin_cases m <;>
    simp [t8Emb3, typeEightZ123_def, typeEightZ124_def, typeEightZ125_def, typeEightZ134_def,
      typeEightZ135_def, typeEightZ145_def, typeEightZ234_def, typeEightZ235_def,
      typeEightZ245_def, typeEightZ345_def]

theorem coe_typeEightExtBasis4 (u : ℝ) :
    (fun m : Fin 5 ↦
        (typeEightExtBasis4 u m : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)))) =
      ![typeEightZ1234 u, typeEightZ1235 u, typeEightZ1245 u,
        typeEightZ1345 u, typeEightZ2345 u] := by
  ext m
  refine (coe_mkDualPosGradingBasis_four (typeEightBasis u) t8Emb4 _ _ m).trans ?_
  simp only [← typeEightZ_def]
  fin_cases m <;>
    simp [t8Emb4, typeEightZ1234_def, typeEightZ1235_def, typeEightZ1245_def,
      typeEightZ1345_def, typeEightZ2345_def]

@[simp, grind =]
theorem coe_typeEightExtBasis5 (u : ℝ) (i : Fin 1) :
    (typeEightExtBasis5 u i : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) =
      typeEightZ12345 u := by
  refine (coe_mkDualPosGradingBasis_five (typeEightBasis u) t8Emb5 _ _ i).trans ?_
  simp only [← typeEightZ_def]
  simp [t8Emb5, typeEightZ12345_def]

private lemma diff_ι_typeEight (u : ℝ) (α : Module.Dual ℝ (TypeEightLieAlgebra u)) :
    ChevalleyEilenberg.diff (typeEightBasis u) (ExteriorAlgebra.ι ℝ α) =
      (-α ⁅typeEightBasis u 0, typeEightBasis u 1⁆) • typeEightZ12 u +
      (-α ⁅typeEightBasis u 0, typeEightBasis u 2⁆) • typeEightZ13 u +
      (-α ⁅typeEightBasis u 0, typeEightBasis u 3⁆) • typeEightZ14 u +
      (-α ⁅typeEightBasis u 0, typeEightBasis u 4⁆) • typeEightZ15 u +
      (-α ⁅typeEightBasis u 1, typeEightBasis u 2⁆) • typeEightZ23 u +
      (-α ⁅typeEightBasis u 1, typeEightBasis u 3⁆) • typeEightZ24 u +
      (-α ⁅typeEightBasis u 1, typeEightBasis u 4⁆) • typeEightZ25 u +
      (-α ⁅typeEightBasis u 2, typeEightBasis u 3⁆) • typeEightZ34 u +
      (-α ⁅typeEightBasis u 2, typeEightBasis u 4⁆) • typeEightZ35 u +
      (-α ⁅typeEightBasis u 3, typeEightBasis u 4⁆) • typeEightZ45 u := by
  have f0 : Finset.univ.filter ((0 : Fin 5) < ·) = {1, 2, 3, 4} := by decide
  have f1 : Finset.univ.filter ((1 : Fin 5) < ·) = {2, 3, 4} := by decide
  have f2 : Finset.univ.filter ((2 : Fin 5) < ·) = {3, 4} := by decide
  have f3 : Finset.univ.filter ((3 : Fin 5) < ·) = {4} := by decide
  have f4 : Finset.univ.filter ((4 : Fin 5) < ·) = ∅ := by decide
  rw [ChevalleyEilenberg.diff_ι, ChevalleyEilenberg.oneDiff_def, Fin.sum_univ_five,
    f0, f1, f2, f3, f4]
  simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), Finset.sum_singleton, Finset.sum_empty,
    ← typeEightZ_def, ← typeEightZ12_def, ← typeEightZ13_def, ← typeEightZ14_def,
    ← typeEightZ15_def, ← typeEightZ23_def, ← typeEightZ24_def, ← typeEightZ25_def,
    ← typeEightZ34_def, ← typeEightZ35_def, ← typeEightZ45_def, add_zero]
  abel

/-- Chevalley–Eilenberg differential on the dual generators `(z_1, …, z_5)` of
`TypeEightLieAlgebra u`: `[d z_1, …, d z_5] = [-z_{25}, 0, -z_{35}, -u • z_{45}, 0]`. -/
theorem diff_typeEightZ (u : ℝ) :
    (fun i : Fin 5 ↦ ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u i)) =
      ![-typeEightZ25 u, 0, -typeEightZ35 u, (-u) • typeEightZ45 u, 0] := by
  obtain ⟨l01, l02, l03, l04, l12, l13, l14, l23, l24, l34⟩ := lie_typeEightBasis u
  ext i
  fin_cases i <;>
  · dsimp
    rw [typeEightZ_def, diff_ι_typeEight, l01, l02, l03, l04, l12, l13, l14, l23, l24, l34]
    simp [neg_smul]

@[simp] private lemma diff_ez0 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 0) = -typeEightZ25 u :=
  congrFun (diff_typeEightZ u) 0
@[simp] private lemma diff_ez1 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 1) = 0 :=
  congrFun (diff_typeEightZ u) 1
@[simp] private lemma diff_ez2 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 2) = -typeEightZ35 u :=
  congrFun (diff_typeEightZ u) 2
@[simp] private lemma diff_ez3 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 3) = (-u) • typeEightZ45 u :=
  congrFun (diff_typeEightZ u) 3
@[simp] private lemma diff_ez4 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 4) = 0 :=
  congrFun (diff_typeEightZ u) 4

private lemma diff_ez_mul (u : ℝ) (i : Fin 5)
    (ω : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u i * ω) =
      ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u i) * ω -
        typeEightZ u i * ChevalleyEilenberg.diff (typeEightBasis u) ω := by
  rw [typeEightZ_def, ChevalleyEilenberg.diff_mul_of_mem_exteriorPower (typeEightBasis u)
    (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _) ω, pow_one, neg_one_smul, sub_eq_add_neg]

@[simp] private lemma diff_ez01 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 0 * typeEightZ u 1) = 0 := by
  rw [diff_ez_mul]; simp [typeEightZ25_def]
@[simp] private lemma diff_ez02 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 0 * typeEightZ u 2) =
      typeEightZ135 u + typeEightZ235 u := by
  rw [diff_ez_mul]
  simp [typeEightZ25_def, typeEightZ35_def, typeEightZ135_def, typeEightZ235_def, ← mul_assoc]
  module
@[simp] private lemma diff_ez03 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 0 * typeEightZ u 3) =
      u • typeEightZ145 u + typeEightZ245 u := by
  rw [diff_ez_mul]
  simp [typeEightZ25_def, typeEightZ45_def, typeEightZ145_def, typeEightZ245_def, ← mul_assoc]
  module
@[simp] private lemma diff_ez04 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 0 * typeEightZ u 4) = 0 := by
  rw [diff_ez_mul]; simp [typeEightZ25_def]
@[simp] private lemma diff_ez12 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 1 * typeEightZ u 2) =
      typeEightZ235 u := by
  rw [diff_ez_mul]; simp [typeEightZ35_def, typeEightZ235_def, ← mul_assoc]
@[simp] private lemma diff_ez13 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 1 * typeEightZ u 3) =
      u • typeEightZ245 u := by
  rw [diff_ez_mul]; simp [typeEightZ45_def, typeEightZ245_def, ← mul_assoc, neg_smul]
@[simp] private lemma diff_ez14 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 1 * typeEightZ u 4) = 0 := by
  rw [diff_ez_mul]; simp
@[simp] private lemma diff_ez23 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 2 * typeEightZ u 3) =
      (u + 1) • typeEightZ345 u := by
  rw [diff_ez_mul]
  simp [typeEightZ35_def, typeEightZ45_def, typeEightZ345_def, ← mul_assoc]
  module
@[simp] private lemma diff_ez24 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 2 * typeEightZ u 4) = 0 := by
  rw [diff_ez_mul]; simp [typeEightZ35_def]
@[simp] private lemma diff_ez34 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u) (typeEightZ u 3 * typeEightZ u 4) = 0 := by
  rw [diff_ez_mul]; simp [typeEightZ45_def]

@[simp] private lemma diff_ez012 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2) = -typeEightZ1235 u := by
  rw [mul_assoc, diff_ez_mul]
  simp [typeEightZ25_def, typeEightZ235_def, typeEightZ1235_def, ← mul_assoc]
@[simp] private lemma diff_ez013 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 3) = (-u) • typeEightZ1245 u := by
  rw [mul_assoc, diff_ez_mul]
  simp [typeEightZ25_def, typeEightZ245_def, typeEightZ1245_def, ← mul_assoc, neg_smul]
@[simp] private lemma diff_ez014 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 4) = 0 := by
  rw [mul_assoc, diff_ez_mul]; simp [typeEightZ25_def, ← mul_assoc]
@[simp] private lemma diff_ez023 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 3) =
      (-(u + 1)) • typeEightZ1345 u - typeEightZ2345 u := by
  rw [mul_assoc, diff_ez_mul]
  simp [typeEightZ25_def, typeEightZ345_def, typeEightZ1345_def, typeEightZ2345_def, ← mul_assoc]
  module
@[simp] private lemma diff_ez024 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 4) = 0 := by
  rw [mul_assoc, diff_ez_mul]; simp [typeEightZ25_def, ← mul_assoc]
@[simp] private lemma diff_ez034 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 3 * typeEightZ u 4) = 0 := by
  rw [mul_assoc, diff_ez_mul]; simp [typeEightZ25_def, ← mul_assoc]
@[simp] private lemma diff_ez123 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3) = (-(u + 1)) • typeEightZ2345 u := by
  rw [mul_assoc, diff_ez_mul]
  simp [typeEightZ345_def, typeEightZ2345_def, ← mul_assoc]
  module
@[simp] private lemma diff_ez124 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 4) = 0 := by
  rw [mul_assoc, diff_ez_mul]; simp
@[simp] private lemma diff_ez134 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 1 * typeEightZ u 3 * typeEightZ u 4) = 0 := by
  rw [mul_assoc, diff_ez_mul]; simp
@[simp] private lemma diff_ez234 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4) = 0 := by
  rw [mul_assoc, diff_ez_mul]; simp [typeEightZ35_def, ← mul_assoc]

@[simp] private lemma diff_ez0123 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3) =
      (u + 1) • typeEightZ12345 u := by
  rw [mul_assoc (typeEightZ u 0), mul_assoc (typeEightZ u 0), diff_ez_mul]
  simp [typeEightZ25_def, typeEightZ2345_def, typeEightZ12345_def, ← mul_assoc]
  module
@[simp] private lemma diff_ez0124 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 4) = 0 := by
  rw [mul_assoc (typeEightZ u 0), mul_assoc (typeEightZ u 0), diff_ez_mul]
  simp [typeEightZ25_def, ← mul_assoc]
@[simp] private lemma diff_ez0134 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 1 * typeEightZ u 3 * typeEightZ u 4) = 0 := by
  rw [mul_assoc (typeEightZ u 0), mul_assoc (typeEightZ u 0), diff_ez_mul]
  simp [typeEightZ25_def, ← mul_assoc]
@[simp] private lemma diff_ez0234 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 0 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4) = 0 := by
  rw [mul_assoc (typeEightZ u 0), mul_assoc (typeEightZ u 0), diff_ez_mul]
  simp [typeEightZ25_def, ← mul_assoc]
@[simp] private lemma diff_ez1234 (u : ℝ) :
    ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightZ u 1 * typeEightZ u 2 * typeEightZ u 3 * typeEightZ u 4) = 0 := by
  rw [mul_assoc (typeEightZ u 1), mul_assoc (typeEightZ u 1), diff_ez_mul]
  simp [← mul_assoc]

end TypeEightCarrierAndDiff

/-! ### 2. General 2-form coboundary action and bracket condition -/

section TypeEightTwoFormGeneral

/-- Lexicographically ordered `2`-form basis tuple on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightTwoBasisVec (u : ℝ) :
    Fin 10 → ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  ![typeEightZ12 u, typeEightZ13 u, typeEightZ14 u, typeEightZ15 u,
    typeEightZ23 u, typeEightZ24 u, typeEightZ25 u, typeEightZ34 u,
    typeEightZ35 u, typeEightZ45 u]

theorem typeEightTwoBasisVec_def (u : ℝ) :
    typeEightTwoBasisVec u =
      ![typeEightZ12 u, typeEightZ13 u, typeEightZ14 u, typeEightZ15 u,
        typeEightZ23 u, typeEightZ24 u, typeEightZ25 u, typeEightZ34 u,
        typeEightZ35 u, typeEightZ45 u] := by rfl

/-- General `2`-form `φ = ∑_{k=1}^{10} c_k e_k` on `(TypeEightLieAlgebra u)*`. -/
noncomputable def typeEightTwoForm (u : ℝ) (c : Fin 10 → ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) :=
  ∑ k : Fin 10, c k • typeEightTwoBasisVec u k

theorem typeEightTwoForm_def (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightTwoForm u c = ∑ k : Fin 10, c k • typeEightTwoBasisVec u k := by rfl

theorem typeEightTwoForm_eq (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightTwoForm u c =
      c 0 • typeEightZ12 u + c 1 • typeEightZ13 u + c 2 • typeEightZ14 u +
      c 3 • typeEightZ15 u + c 4 • typeEightZ23 u + c 5 • typeEightZ24 u +
      c 6 • typeEightZ25 u + c 7 • typeEightZ34 u + c 8 • typeEightZ35 u +
      c 9 • typeEightZ45 u := by
  rw [typeEightTwoForm_def, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [typeEightTwoBasisVec_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  abel

theorem typeEightTwoForm_mem_exteriorPower (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightTwoForm u c ∈ ⋀[ℝ]^2 (Module.Dual ℝ (TypeEightLieAlgebra u)) := by
  rw [typeEightTwoForm_def]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  have hb : (typeEightExtBasis2 u k : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) =
      typeEightTwoBasisVec u k := congrFun (coe_typeEightExtBasis2 u) k
  rw [← hb, ← dualLiePosGrading_succ_natCast ℝ _ 2]
  exact (typeEightExtBasis2 u k).2

theorem typeEightTwoForm_mem_posGrading (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightTwoForm u c ∈ dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3 := by
  rw [show (3 : ℤ) = (2 : ℕ) + 1 by rfl, dualLiePosGrading_succ_natCast]
  exact typeEightTwoForm_mem_exteriorPower u c

/-- Homogeneous degree-`3` shift of `d_φ` on `dualLiePosGrading ℝ (TypeEightLieAlgebra u)`. -/
theorem typeEightTwoForm_coboundaryOp_mem (u : ℝ) (c : Fin 10 → ℝ) ⦃i : ℤ⦄
    ⦃U : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))⦄
    (hU : U ∈ dualLiePosGrading ℝ (TypeEightLieAlgebra u) i) :
    coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) U ∈
      dualLiePosGrading ℝ (TypeEightLieAlgebra u) (i + 3) := by
  rw [dualLiePosGrading_apply]
  rw [dualLiePosGrading_apply] at hU
  exact coboundaryOp_mem (isGradedLieAlgebra_dualLie_pos (typeEightBasis u))
    (by simpa [dualLiePosGrading_apply] using typeEightTwoForm_mem_posGrading u c) hU

private lemma typeEightTwoForm_mem_integerGrading (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightTwoForm u c ∈
      TauCeti.ExteriorAlgebra.integerGrading ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)) (2 : ℤ) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, TauCeti.ExteriorAlgebra.integerGrading_natCast]
  exact typeEightTwoForm_mem_exteriorPower u c

private lemma coboundaryOp_typeEightTwoForm_apply (u : ℝ) (c : Fin 10 → ℝ)
    (U : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) U =
      ChevalleyEilenberg.diff (typeEightBasis u) (typeEightTwoForm u c * U) := by
  rw [dualLieSuperBracket_def,
    cdga_coboundaryOp_eq_comp_mulLeft even_two (typeEightTwoForm_mem_integerGrading u c)]
  rfl

/-- Action of `d_φ` on `1 ∈ ⋀^0` for general `(u, c)`. -/
theorem coboundaryOp_typeEightTwoForm_one (u : ℝ) (c : Fin 10 → ℝ) :
    coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) 1 =
      c 1 • typeEightZ135 u + (u * c 2) • typeEightZ145 u +
        (c 1 + c 4) • typeEightZ235 u + (c 2 + u * c 5) • typeEightZ245 u +
        ((u + 1) * c 7) • typeEightZ345 u := by
  rw [coboundaryOp_typeEightTwoForm_apply, mul_one, typeEightTwoForm_eq]
  simp only [map_add, map_smul, typeEightZ12_def, typeEightZ13_def, typeEightZ14_def,
    typeEightZ15_def, typeEightZ23_def, typeEightZ24_def, typeEightZ25_def, typeEightZ34_def,
    typeEightZ35_def, typeEightZ45_def, diff_ez01, diff_ez02, diff_ez03, diff_ez04, diff_ez12,
    diff_ez13, diff_ez14, diff_ez23, diff_ez24, diff_ez34]
  module

/-- Action of `d_φ` on the `1`-form basis `[z_1, …, z_5]` for general `(u, c)`. -/
theorem coboundaryOp_typeEightTwoForm_on_basis1 (u : ℝ) (c : Fin 10 → ℝ) :
    (fun i : Fin 5 ↦
        coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)
          (typeEightZ u i)) =
      ![(-c 4) • typeEightZ1235 u + (-u * c 5) • typeEightZ1245 u +
          (-(u + 1) * c 7) • typeEightZ1345 u + (-c 7) • typeEightZ2345 u,
        c 1 • typeEightZ1235 u + (u * c 2) • typeEightZ1245 u +
          (-(u + 1) * c 7) • typeEightZ2345 u,
        (-c 0) • typeEightZ1235 u + ((u + 1) * c 2) • typeEightZ1345 u +
          (c 2 + (u + 1) * c 5) • typeEightZ2345 u,
        (-u * c 0) • typeEightZ1245 u + (-(u + 1) * c 1) • typeEightZ1345 u +
          (-c 1 - (u + 1) * c 4) • typeEightZ2345 u,
        0] := by
  ext i
  rw [coboundaryOp_typeEightTwoForm_apply, typeEightTwoForm_eq]
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, typeEightZ12_def, typeEightZ13_def,
    typeEightZ14_def, typeEightZ15_def, typeEightZ23_def, typeEightZ24_def, typeEightZ25_def,
    typeEightZ34_def, typeEightZ35_def, typeEightZ45_def]
  fin_cases i <;>
  · dsimp
    simp only [ez_self, mul_ez_self, zero_mul, esw10, esw20, esw21, esw30, esw31, esw32, mesw10,
      mesw20, mesw21, mesw30, mesw31, mesw32, mesw40, mesw41, mesw42, mesw43, neg_mul, map_neg,
      map_zero, smul_zero, add_zero, zero_add]
    simp only [diff_ez012, diff_ez013, diff_ez014, diff_ez023, diff_ez024, diff_ez034,
      diff_ez123, diff_ez124, diff_ez134, diff_ez234]
    module

/-- Action of `d_φ` on the `2`-form basis `typeEightTwoBasisVec u` for general `(u, c)`. -/
theorem coboundaryOp_typeEightTwoForm_on_basis2 (u : ℝ) (c : Fin 10 → ℝ) :
    (fun k : Fin 10 ↦
        coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)
          (typeEightTwoBasisVec u k)) =
      ![((u + 1) * c 7) • typeEightZ12345 u, (-(u + 1) * c 5) • typeEightZ12345 u,
        ((u + 1) * c 4) • typeEightZ12345 u, 0,
        ((u + 1) * c 2) • typeEightZ12345 u, (-(u + 1) * c 1) • typeEightZ12345 u,
        0, ((u + 1) * c 0) • typeEightZ12345 u, 0, 0] := by
  ext k
  rw [coboundaryOp_typeEightTwoForm_apply, typeEightTwoForm_eq, typeEightTwoBasisVec_def]
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, typeEightZ12_def, typeEightZ13_def,
    typeEightZ14_def, typeEightZ15_def, typeEightZ23_def, typeEightZ24_def, typeEightZ25_def,
    typeEightZ34_def, typeEightZ35_def, typeEightZ45_def]
  fin_cases k <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ', Nat.succ_eq_add_one, Nat.reduceAdd, ← mul_assoc, ez_self,
      mul_ez_self, zero_mul, esw10, esw20, esw21, esw30, esw31, esw32, mesw10, mesw20, mesw21,
      mesw30, mesw31, mesw32, mesw40, mesw41, mesw42, mesw43, neg_mul, map_neg, map_zero,
      smul_zero, add_zero, zero_add]
    simp only [diff_ez0123, diff_ez0124, diff_ez0134, diff_ez0234, diff_ez1234]
    module

/-- `d_φ` vanishes on `⋀^j (TypeEightLieAlgebra u*)` whenever `3 ≤ j` (`A(i, i+3) = 0`). -/
theorem coboundaryOp_typeEightTwoForm_eq_zero_of_three_le (u : ℝ) (c : Fin 10 → ℝ) {j : ℕ}
    (hj : 3 ≤ j) {U : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))}
    (hU : U ∈ ⋀[ℝ]^j (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) U = 0 := by
  have hm : coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) U ∈
      dualLiePosGrading ℝ (TypeEightLieAlgebra u) (((j : ℤ) + 1) + 3) :=
    typeEightTwoForm_coboundaryOp_mem u c (by rwa [dualLiePosGrading_succ_natCast])
  rw [show ((j : ℤ) + 1) + 3 = ((j + 3 : ℕ) : ℤ) + 1 by push_cast; ring,
    dualLiePosGrading_succ_natCast,
    exteriorPower_dual_eq_bot_of_card_lt (typeEightBasis u) (by simp; omega),
    Submodule.mem_bot] at hm
  exact hm

private lemma typeEightZ12345_ne_zero (u : ℝ) : typeEightZ12345 u ≠ 0 := by
  rw [← coe_typeEightExtBasis5 u 0]
  exact fun h ↦ (typeEightExtBasis5 u).ne_zero 0 (Subtype.ext h)

/-- Explicit formula for `[φ, φ]` on `TypeEightLieAlgebra u*`:
`[φ, φ] = (2 * (1 + u) * (c_1 c_8 - c_2 c_6 + c_3 c_5)) • z_{12345}`. -/
theorem dualLieSuperBracket_typeEightTwoForm_self (u : ℝ) (c : Fin 10 → ℝ) :
    dualLieSuperBracket (typeEightBasis u) (typeEightTwoForm u c) (typeEightTwoForm u c) =
      (2 * (1 + u) * (c 0 * c 7 - c 1 * c 5 + c 2 * c 4)) • typeEightZ12345 u := by
  have hb := coboundaryOp_typeEightTwoForm_on_basis2 u c
  rw [← coboundaryOp_apply]
  conv_lhs => arg 2; rw [typeEightTwoForm_def]
  rw [map_sum]
  simp only [map_smul]
  have hsum : (∑ x : Fin 10, c x • coboundaryOp (dualLieSuperBracket (typeEightBasis u))
        (typeEightTwoForm u c) (typeEightTwoBasisVec u x)) =
      ∑ x : Fin 10, c x • ![((u + 1) * c 7) • typeEightZ12345 u,
        (-(u + 1) * c 5) • typeEightZ12345 u, ((u + 1) * c 4) • typeEightZ12345 u, 0,
        ((u + 1) * c 2) • typeEightZ12345 u, (-(u + 1) * c 1) • typeEightZ12345 u, 0,
        ((u + 1) * c 0) • typeEightZ12345 u, 0, 0] x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congrFun hb k]
  have h10 : ∀ g : Fin 10 → ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)),
      ∑ x : Fin 10, g x =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := fun g ↦ by
    rw [Fin.sum_univ_def, show List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  rw [hsum, h10]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  module

/-- **Equation `(\ref{eqn:gen:one})`**: `[φ, φ] = 0` on `TypeEightLieAlgebra u*` if and only if
`2 * (1 + u) * (c_1 c_8 - c_2 c_6 + c_3 c_5) = 0`. -/
theorem dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff (u : ℝ) (c : Fin 10 → ℝ) :
    dualLieSuperBracket (typeEightBasis u) (typeEightTwoForm u c) (typeEightTwoForm u c) = 0 ↔
      2 * (1 + u) * (c 0 * c 7 - c 1 * c 5 + c 2 * c 4) = 0 := by
  rw [dualLieSuperBracket_typeEightTwoForm_self, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (typeEightZ12345_ne_zero u), fun h ↦ Or.inl h⟩

/-- Whenever `2 * (1 + u) * (c_1 c_8 - c_2 c_6 + c_3 c_5) = 0`, `d_φ` is a degree-`3` coboundary
operator on `dualLiePosGrading ℝ (TypeEightLieAlgebra u)` and degree-`(-3)` on
`dualLieNegGrading ℝ (TypeEightLieAlgebra u)`. -/
theorem typeEightTwoForm_isCoboundaryOp {u : ℝ} {c : Fin 10 → ℝ}
    (hc : 2 * (1 + u) * (c 0 * c 7 - c 1 * c 5 + c 2 * c 4) = 0) :
    IsCoboundaryOp (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
      (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)) := by
  let _ := dualLie_isAddTorsionFree_real
    (ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)))
  have hbr : dualLieSuperBracket (typeEightBasis u) (typeEightTwoForm u c)
      (typeEightTwoForm u c) = 0 :=
    (dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff u c).mpr hc
  have hdiff : ChevalleyEilenberg.diff (typeEightBasis u)
      (typeEightTwoForm u c * typeEightTwoForm u c) = 0 := by
    rwa [dualLieSuperBracket_of_even_left _ even_two
      (typeEightTwoForm_mem_exteriorPower u c)] at hbr
  rw [dualLiePosGrading_def, dualLieSuperBracket_def]
  exact cdga_isCoboundaryOp_of_even_pos (ChevalleyEilenberg.isCommDGAlgebra (typeEightBasis u))
    even_two (typeEightTwoForm_mem_integerGrading u c) hdiff

theorem typeEightTwoForm_isCoboundaryOp_neg {u : ℝ} {c : Fin 10 → ℝ}
    (hc : 2 * (1 + u) * (c 0 * c 7 - c 1 * c 5 + c 2 * c 4) = 0) :
    IsCoboundaryOp (dualLieNegGrading ℝ (TypeEightLieAlgebra u)) (-3)
      (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)) := by
  rw [dualLieNegGrading_def]
  have hpos := typeEightTwoForm_isCoboundaryOp hc
  rw [dualLiePosGrading_def] at hpos
  exact isCoboundaryOp_cdga_neg_iff_pos.mpr hpos

end TypeEightTwoFormGeneral

/-! ### 3. The 1 + u = 0 regime -/

section TypeEightMinusOneRegime

/-- Row-matrix `A(0, 3)` (`1 × 10`) in the `1 + u = 0` branch (`u = -1`). -/
def typeEightMinusOneMat03 (c : Fin 10 → ℝ) : Matrix (Fin 1) (Fin 10) ℝ :=
  Matrix.of ![![0, 0, 0, 0, c 1, -c 2, 0, c 1 + c 4, c 2 - c 5, 0]]

theorem typeEightMinusOneMat03_def (c : Fin 10 → ℝ) :
    typeEightMinusOneMat03 c =
      Matrix.of ![![0, 0, 0, 0, c 1, -c 2, 0, c 1 + c 4, c 2 - c 5, 0]] := by rfl

/-- Row-matrix `A(1, 4)` (`5 × 5`) in the `1 + u = 0` branch (`u = -1`). -/
def typeEightMinusOneMat14 (c : Fin 10 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, -c 4, c 5, 0, -c 7],
    ![0, c 1, -c 2, 0, 0],
    ![0, -c 0, 0, 0, c 2],
    ![0, 0, c 0, 0, -c 1],
    ![0, 0, 0, 0, 0]]

theorem typeEightMinusOneMat14_def (c : Fin 10 → ℝ) :
    typeEightMinusOneMat14 c =
      Matrix.of ![![0, -c 4, c 5, 0, -c 7],
        ![0, c 1, -c 2, 0, 0],
        ![0, -c 0, 0, 0, c 2],
        ![0, 0, c 0, 0, -c 1],
        ![0, 0, 0, 0, 0]] := by rfl

theorem typeEightTwoForm_isCoboundaryOp_of_one_add_eq_zero {u : ℝ} (hu : 1 + u = 0)
    (c : Fin 10 → ℝ) :
    dualLieSuperBracket (typeEightBasis u) (typeEightTwoForm u c) (typeEightTwoForm u c) = 0 ∧
      IsCoboundaryOp (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)) ∧
      IsCoboundaryOp (dualLieNegGrading ℝ (TypeEightLieAlgebra u)) (-3)
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)) := by
  have hzero : 2 * (1 + u) * (c 0 * c 7 - c 1 * c 5 + c 2 * c 4) = 0 := by simp [hu]
  exact ⟨(dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff u c).mpr hzero,
    typeEightTwoForm_isCoboundaryOp hzero, typeEightTwoForm_isCoboundaryOp_neg hzero⟩

/-- Matrix representation `(toMatrix ... (gradedPieceHom ... 1))ᵀ = typeEightMinusOneMat03 c` when
`1 + u = 0`. -/
theorem toMatrix_transpose_typeEightMinusOnePiece0 {u : ℝ} (hu : 1 + u = 0) (c : Fin 10 → ℝ) :
    (LinearMap.toMatrix (typeEightExtBasis0 u) (typeEightExtBasis3 u)
      (gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
        (typeEightTwoForm_coboundaryOp_mem u c) 1))ᵀ =
      typeEightMinusOneMat03 c := by
  have hueq : u = -1 := by linarith
  let f := gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
    (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
    (typeEightTwoForm_coboundaryOp_mem u c) 1
  have hb4 := congrFun (coe_typeEightExtBasis3 u) 4
  have hb5 := congrFun (coe_typeEightExtBasis3 u) 5
  have hb7 := congrFun (coe_typeEightExtBasis3 u) 7
  have hb8 := congrFun (coe_typeEightExtBasis3 u) 8
  have hb9 := congrFun (coe_typeEightExtBasis3 u) 9
  have hf0 : f (typeEightExtBasis0 u 0) =
      c 1 • typeEightExtBasis3 u 4 + (-c 2) • typeEightExtBasis3 u 5 +
        (c 1 + c 4) • typeEightExtBasis3 u 7 + (c 2 - c 5) • typeEightExtBasis3 u 8 :=
    Subtype.ext (by
      have h1 := coboundaryOp_typeEightTwoForm_one u c
      simp only [hueq, neg_one_mul, neg_add_cancel, zero_mul, zero_smul, add_zero] at h1
      simpa [f, coe_typeEightExtBasis0, hb4, hb5, hb7, hb8, hb9, sub_eq_add_neg] using h1)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change ((typeEightExtBasis3 u).repr (f (typeEightExtBasis0 u i))) j = typeEightMinusOneMat03 c i j
  fin_cases i
  fin_cases j <;> simp [hf0, typeEightMinusOneMat03_def]

/-- Matrix representation `(toMatrix ... (gradedPieceHom ... 2))ᵀ = typeEightMinusOneMat14 c` when
`1 + u = 0`. -/
theorem toMatrix_transpose_typeEightMinusOnePiece1 {u : ℝ} (hu : 1 + u = 0) (c : Fin 10 → ℝ) :
    (LinearMap.toMatrix (typeEightExtBasis1 u) (typeEightExtBasis4 u)
      (gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
        (typeEightTwoForm_coboundaryOp_mem u c) 2))ᵀ =
      typeEightMinusOneMat14 c := by
  have hueq : u = -1 := by linarith
  let f := gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
    (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
    (typeEightTwoForm_coboundaryOp_mem u c) 2
  have hb := coboundaryOp_typeEightTwoForm_on_basis1 u c
  have hc1 := congrFun (coe_typeEightExtBasis4 u) 1
  have hc2 := congrFun (coe_typeEightExtBasis4 u) 2
  have hc3 := congrFun (coe_typeEightExtBasis4 u) 3
  have hc4 := congrFun (coe_typeEightExtBasis4 u) 4
  have hf0 : f (typeEightExtBasis1 u 0) =
      (-c 4) • typeEightExtBasis4 u 1 + c 5 • typeEightExtBasis4 u 2 +
        (-c 7) • typeEightExtBasis4 u 4 :=
    Subtype.ext (by
      have h0 := congrFun hb 0
      simp only [Matrix.cons_val_zero, hueq, neg_neg, one_mul, neg_add_cancel, zero_mul,
        zero_smul, add_zero] at h0
      simpa [f, coe_typeEightExtBasis1, hc1, hc2, hc4] using h0)
  have hf1 : f (typeEightExtBasis1 u 1) =
      c 1 • typeEightExtBasis4 u 1 + (-c 2) • typeEightExtBasis4 u 2 :=
    Subtype.ext (by
      have h1 := congrFun hb 1
      simp only [Matrix.cons_val_one, hueq, neg_one_mul, neg_add_cancel, zero_mul, zero_smul,
        add_zero] at h1
      simpa [f, coe_typeEightExtBasis1, hc1, hc2] using h1)
  have hf2 : f (typeEightExtBasis1 u 2) =
      (-c 0) • typeEightExtBasis4 u 1 + c 2 • typeEightExtBasis4 u 4 :=
    Subtype.ext (by
      have h2 := congrFun hb 2
      simp only [Matrix.cons_val, hueq, neg_add_cancel, zero_mul, zero_smul, add_zero] at h2
      simpa [f, coe_typeEightExtBasis1, hc1, hc4] using h2)
  have hf3 : f (typeEightExtBasis1 u 3) =
      c 0 • typeEightExtBasis4 u 2 + (-c 1) • typeEightExtBasis4 u 4 :=
    Subtype.ext (by
      have h3 := congrFun hb 3
      simp only [Matrix.cons_val, hueq, neg_neg, one_mul, neg_add_cancel, zero_mul, zero_smul,
        add_zero, sub_zero] at h3
      simpa [f, coe_typeEightExtBasis1, hc2, hc4] using h3)
  have hf4 : f (typeEightExtBasis1 u 4) = 0 :=
    Subtype.ext (by
      have h4 := congrFun hb 4
      simpa [f, coe_typeEightExtBasis1] using h4)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change ((typeEightExtBasis4 u).repr (f (typeEightExtBasis1 u i))) j = typeEightMinusOneMat14 c i j
  fin_cases i <;> fin_cases j <;> simp [hf0, hf1, hf2, hf3, hf4, typeEightMinusOneMat14_def]

/-- In the `1 + u = 0` branch, `d_φ` vanishes on all `i`-forms with `2 ≤ i`. -/
theorem coboundaryOp_typeEightTwoForm_eq_zero_of_two_le_of_one_add_eq_zero {u : ℝ}
    (hu : 1 + u = 0) (c : Fin 10 → ℝ) {j : ℕ} (hj : 2 ≤ j)
    {U : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))}
    (hU : U ∈ ⋀[ℝ]^j (Module.Dual ℝ (TypeEightLieAlgebra u))) :
    coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) U = 0 := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hgt
  · have hU' : U ∈ dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3 := by
      rwa [show (3 : ℤ) = (2 : ℕ) + 1 by rfl, dualLiePosGrading_succ_natCast]
    let y : dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3 := ⟨U, hU'⟩
    have hy : y = ∑ k : Fin 10, (typeEightExtBasis2 u).repr y k • typeEightExtBasis2 u k :=
      ((typeEightExtBasis2 u).sum_repr y).symm
    have hval : U = ∑ k : Fin 10, (typeEightExtBasis2 u).repr y k • typeEightTwoBasisVec u k :=
      calc
        U = (y : ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) := rfl
        _ = ((∑ k : Fin 10, (typeEightExtBasis2 u).repr y k • typeEightExtBasis2 u k :
                dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3) :
              ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :=
            congrArg Subtype.val hy
        _ = ∑ k : Fin 10, (typeEightExtBasis2 u).repr y k • typeEightTwoBasisVec u k := by
            rw [Submodule.coe_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [SetLike.val_smul, congrFun (coe_typeEightExtBasis2 u) k, typeEightTwoBasisVec_def]
    rw [hval, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, congrFun (coboundaryOp_typeEightTwoForm_on_basis2 u c) k]
    have hu1 : u + 1 = 0 := by linarith
    fin_cases k <;> simp [hu1]
  · exact coboundaryOp_typeEightTwoForm_eq_zero_of_three_le u c hgt hU

end TypeEightMinusOneRegime

/-! ### 4. The 1 + u ≠ 0 regime and exact matrix ranks -/

section TypeEightGeneralRegime

theorem dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff_of_one_add_ne_zero {u : ℝ}
    (hu : 1 + u ≠ 0) (c : Fin 10 → ℝ) :
    dualLieSuperBracket (typeEightBasis u) (typeEightTwoForm u c) (typeEightTwoForm u c) = 0 ↔
      c 0 * c 7 - c 1 * c 5 + c 2 * c 4 = 0 := by
  rw [dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff, mul_assoc]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h2 | hrest
    · norm_num at h2
    · exact (mul_eq_zero.mp hrest).resolve_left hu
  · intro h
    simp [h]

/-- When `1 + u ≠ 0` and `c_1 = c_2 = c_3 = c_5 = c_6 = c_8 = 0`, `d_φ = 0` on the whole exterior
algebra. -/
theorem coboundaryOp_typeEightTwoForm_eq_zero_of_all_zero (u : ℝ) (c : Fin 10 → ℝ)
    (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 0) (h4 : c 4 = 0) (h5 : c 5 = 0) (h7 : c 7 = 0) :
    coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) = 0 := by
  classical
  apply LinearMap.ext
  intro U
  let 𝒟 : ℕ → Submodule ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :=
    fun n ↦ ⋀[ℝ]^n (Module.Dual ℝ (TypeEightLieAlgebra u))
  rw [← DirectSum.sum_support_decompose 𝒟 U, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let x := (DirectSum.decompose 𝒟 U j :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)))
  have hx : x ∈ 𝒟 j := (DirectSum.decompose 𝒟 U j).2
  change coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c) x = 0
  rcases j with _ | j
  · have hx' : x ∈ dualLiePosGrading ℝ (TypeEightLieAlgebra u) 1 := by
      rwa [show (1 : ℤ) = (0 : ℕ) + 1 by rfl, dualLiePosGrading_succ_natCast]
    let y : dualLiePosGrading ℝ (TypeEightLieAlgebra u) 1 := ⟨x, hx'⟩
    have hy : y = ((typeEightExtBasis0 u).repr y 0) • typeEightExtBasis0 u 0 := by
      simpa using ((typeEightExtBasis0 u).sum_repr y).symm
    have hval : x = ((typeEightExtBasis0 u).repr y 0) • 1 := calc
      x = y.1 := rfl
      _ = ((((typeEightExtBasis0 u).repr y 0 • typeEightExtBasis0 u 0 :
              dualLiePosGrading ℝ (TypeEightLieAlgebra u) 1) :
            ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u)))) := congrArg Subtype.val hy
      _ = ((typeEightExtBasis0 u).repr y 0) • 1 := by
            simp only [SetLike.val_smul, coe_typeEightExtBasis0]
    rw [hval, map_smul, coboundaryOp_typeEightTwoForm_one, h1, h2, h4, h5, h7]
    simp
  · rcases j with _ | j
    · have hx' : x ∈ dualLiePosGrading ℝ (TypeEightLieAlgebra u) 2 := by
        rwa [show (2 : ℤ) = (1 : ℕ) + 1 by rfl, dualLiePosGrading_succ_natCast]
      let y : dualLiePosGrading ℝ (TypeEightLieAlgebra u) 2 := ⟨x, hx'⟩
      have hy : y = ∑ i : Fin 5, ((typeEightExtBasis1 u).repr y i) • typeEightExtBasis1 u i :=
        ((typeEightExtBasis1 u).sum_repr y).symm
      have hval : x = ∑ i : Fin 5, ((typeEightExtBasis1 u).repr y i) • typeEightZ u i := calc
        x = y.1 := rfl
        _ = ((∑ i : Fin 5, ((typeEightExtBasis1 u).repr y i) • typeEightExtBasis1 u i :
                dualLiePosGrading ℝ (TypeEightLieAlgebra u) 2) :
              ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) := congrArg Subtype.val hy
        _ = ∑ i : Fin 5, ((typeEightExtBasis1 u).repr y i) • typeEightZ u i := by
              rw [Submodule.coe_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [SetLike.val_smul, coe_typeEightExtBasis1]
      rw [hval, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, congrFun (coboundaryOp_typeEightTwoForm_on_basis1 u c) i]
      fin_cases i <;> simp [h0, h1, h2, h4, h5, h7]
    · rcases j with _ | j
      · have hx' : x ∈ dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3 := by
          rwa [show (3 : ℤ) = (2 : ℕ) + 1 by rfl, dualLiePosGrading_succ_natCast]
        let y : dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3 := ⟨x, hx'⟩
        have hy : y = ∑ k : Fin 10,
            ((typeEightExtBasis2 u).repr y k) • typeEightExtBasis2 u k :=
          ((typeEightExtBasis2 u).sum_repr y).symm
        have hval : x = ∑ k : Fin 10,
            ((typeEightExtBasis2 u).repr y k) • typeEightTwoBasisVec u k := calc
          x = y.1 := rfl
          _ = ((∑ k : Fin 10, ((typeEightExtBasis2 u).repr y k) • typeEightExtBasis2 u k :
                  dualLiePosGrading ℝ (TypeEightLieAlgebra u) 3) :
                ExteriorAlgebra ℝ (Module.Dual ℝ (TypeEightLieAlgebra u))) :=
              congrArg Subtype.val hy
          _ = ∑ k : Fin 10, ((typeEightExtBasis2 u).repr y k) • typeEightTwoBasisVec u k := by
                rw [Submodule.coe_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [SetLike.val_smul, congrFun (coe_typeEightExtBasis2 u) k,
                  typeEightTwoBasisVec_def]
        rw [hval, map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul, congrFun (coboundaryOp_typeEightTwoForm_on_basis2 u c) k]
        fin_cases k <;> simp [h0, h1, h2, h4, h5, h7]
      · exact coboundaryOp_typeEightTwoForm_eq_zero_of_three_le u c (by omega) hx

/-- Row-matrix `A(0, 3)` (`1 × 10`) in the generic `1 + u ≠ 0`, `c_8 ≠ 0` branch. -/
noncomputable def typeEightGenMat03 (u : ℝ) (c : Fin 10 → ℝ) : Matrix (Fin 1) (Fin 10) ℝ :=
  Matrix.of ![![0, 0, 0, 0, c 1, u * c 2, 0, c 1 + c 4, c 2 + u * c 5, (u + 1) * c 7]]

theorem typeEightGenMat03_def (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightGenMat03 u c =
      Matrix.of ![![0, 0, 0, 0, c 1, u * c 2, 0, c 1 + c 4, c 2 + u * c 5, (u + 1) * c 7]] := by
  rfl

/-- Row-matrix `A(1, 4)` (`5 × 5`) in the generic `1 + u ≠ 0`, `c_8 ≠ 0` branch with
`c_1 = (c_2 c_6 - c_3 c_5) / c_8`. -/
noncomputable def typeEightGenMat14 (u : ℝ) (c : Fin 10 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![0, -c 4, -u * c 5, -(u + 1) * c 7, -c 7],
    ![0, c 1, u * c 2, 0, -(u + 1) * c 7],
    ![0, (-c 1 * c 5 + c 2 * c 4) / c 7, 0, (u + 1) * c 2, c 2 + (u + 1) * c 5],
    ![0, 0, -((c 1 * c 5 - c 2 * c 4) * u) / c 7, -(u + 1) * c 1, -c 1 - (u + 1) * c 4],
    ![0, 0, 0, 0, 0]]

theorem typeEightGenMat14_def (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightGenMat14 u c =
      Matrix.of ![
        ![0, -c 4, -u * c 5, -(u + 1) * c 7, -c 7],
        ![0, c 1, u * c 2, 0, -(u + 1) * c 7],
        ![0, (-c 1 * c 5 + c 2 * c 4) / c 7, 0, (u + 1) * c 2, c 2 + (u + 1) * c 5],
        ![0, 0, -((c 1 * c 5 - c 2 * c 4) * u) / c 7, -(u + 1) * c 1, -c 1 - (u + 1) * c 4],
        ![0, 0, 0, 0, 0]] := by rfl

/-- Row-matrix `A(2, 5)` (`10 × 1`) in the generic `1 + u ≠ 0`, `c_8 ≠ 0` branch with
`c_1 = (c_2 c_6 - c_3 c_5) / c_8`. -/
noncomputable def typeEightGenMat25 (u : ℝ) (c : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 1) ℝ :=
  Matrix.of ![![(u + 1) * c 7], ![-(u + 1) * c 5], ![(u + 1) * c 4], ![0],
    ![(u + 1) * c 2], ![-(u + 1) * c 1], ![0],
    ![(u + 1) * ((c 1 * c 5 - c 2 * c 4) / c 7)], ![0], ![0]]

theorem typeEightGenMat25_def (u : ℝ) (c : Fin 10 → ℝ) :
    typeEightGenMat25 u c =
      Matrix.of ![![(u + 1) * c 7], ![-(u + 1) * c 5], ![(u + 1) * c 4], ![0],
        ![(u + 1) * c 2], ![-(u + 1) * c 1], ![0],
        ![(u + 1) * ((c 1 * c 5 - c 2 * c 4) / c 7)], ![0], ![0]] := by rfl

theorem typeEightTwoForm_isCoboundaryOp_of_gen {u : ℝ} {c : Fin 10 → ℝ} (hc7 : c 7 ≠ 0)
    (hc0 : c 0 = (c 1 * c 5 - c 2 * c 4) / c 7) :
    dualLieSuperBracket (typeEightBasis u) (typeEightTwoForm u c) (typeEightTwoForm u c) = 0 ∧
      IsCoboundaryOp (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)) ∧
      IsCoboundaryOp (dualLieNegGrading ℝ (TypeEightLieAlgebra u)) (-3)
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c)) := by
  have hdet : c 0 * c 7 - c 1 * c 5 + c 2 * c 4 = 0 := by
    rw [hc0, div_mul_cancel₀ _ hc7]; ring
  have hzero : 2 * (1 + u) * (c 0 * c 7 - c 1 * c 5 + c 2 * c 4) = 0 := by rw [hdet, mul_zero]
  exact ⟨(dualLieSuperBracket_typeEightTwoForm_self_eq_zero_iff u c).mpr hzero,
    typeEightTwoForm_isCoboundaryOp hzero, typeEightTwoForm_isCoboundaryOp_neg hzero⟩

/-- Matrix representation `(toMatrix ... (gradedPieceHom ... 1))ᵀ = typeEightGenMat03 u c`. -/
theorem toMatrix_transpose_typeEightGenPiece0 (u : ℝ) (c : Fin 10 → ℝ) :
    (LinearMap.toMatrix (typeEightExtBasis0 u) (typeEightExtBasis3 u)
      (gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
        (typeEightTwoForm_coboundaryOp_mem u c) 1))ᵀ =
      typeEightGenMat03 u c := by
  let f := gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
    (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
    (typeEightTwoForm_coboundaryOp_mem u c) 1
  have hb4 := congrFun (coe_typeEightExtBasis3 u) 4
  have hb5 := congrFun (coe_typeEightExtBasis3 u) 5
  have hb7 := congrFun (coe_typeEightExtBasis3 u) 7
  have hb8 := congrFun (coe_typeEightExtBasis3 u) 8
  have hb9 := congrFun (coe_typeEightExtBasis3 u) 9
  have hf0 : f (typeEightExtBasis0 u 0) =
      c 1 • typeEightExtBasis3 u 4 + (u * c 2) • typeEightExtBasis3 u 5 +
        (c 1 + c 4) • typeEightExtBasis3 u 7 + (c 2 + u * c 5) • typeEightExtBasis3 u 8 +
        ((u + 1) * c 7) • typeEightExtBasis3 u 9 :=
    Subtype.ext (by
      simpa [f, coe_typeEightExtBasis0, hb4, hb5, hb7, hb8, hb9] using
        coboundaryOp_typeEightTwoForm_one u c)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change ((typeEightExtBasis3 u).repr (f (typeEightExtBasis0 u i))) j = typeEightGenMat03 u c i j
  fin_cases i
  fin_cases j <;> simp [hf0, typeEightGenMat03_def]

/-- Matrix representation `(toMatrix ... (gradedPieceHom ... 2))ᵀ = typeEightGenMat14 u c` when
`c_8 ≠ 0` and `c_1 c_8 - c_2 c_6 + c_3 c_5 = 0`. -/
theorem toMatrix_transpose_typeEightGenPiece1 (u : ℝ) {c : Fin 10 → ℝ} (hc7 : c 7 ≠ 0)
    (hrel : c 0 * c 7 - c 1 * c 5 + c 2 * c 4 = 0) :
    (LinearMap.toMatrix (typeEightExtBasis1 u) (typeEightExtBasis4 u)
      (gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
        (typeEightTwoForm_coboundaryOp_mem u c) 2))ᵀ =
      typeEightGenMat14 u c := by
  have hc0 : c 0 = (c 1 * c 5 - c 2 * c 4) / c 7 := (eq_div_iff hc7).mpr (by linarith)
  let f := gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
    (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
    (typeEightTwoForm_coboundaryOp_mem u c) 2
  have hb := coboundaryOp_typeEightTwoForm_on_basis1 u c
  have hc1 := congrFun (coe_typeEightExtBasis4 u) 1
  have hc2 := congrFun (coe_typeEightExtBasis4 u) 2
  have hc3 := congrFun (coe_typeEightExtBasis4 u) 3
  have hc4 := congrFun (coe_typeEightExtBasis4 u) 4
  have hf0 : f (typeEightExtBasis1 u 0) =
      (-c 4) • typeEightExtBasis4 u 1 + (-u * c 5) • typeEightExtBasis4 u 2 +
        (-(u + 1) * c 7) • typeEightExtBasis4 u 3 + (-c 7) • typeEightExtBasis4 u 4 :=
    Subtype.ext (by simpa [f, coe_typeEightExtBasis1, hc1, hc2, hc3, hc4] using congrFun hb 0)
  have hf1 : f (typeEightExtBasis1 u 1) =
      c 1 • typeEightExtBasis4 u 1 + (u * c 2) • typeEightExtBasis4 u 2 +
        (-(u + 1) * c 7) • typeEightExtBasis4 u 4 :=
    Subtype.ext (by simpa [f, coe_typeEightExtBasis1, hc1, hc2, hc4] using congrFun hb 1)
  have hf2 : f (typeEightExtBasis1 u 2) =
      (-c 0) • typeEightExtBasis4 u 1 + ((u + 1) * c 2) • typeEightExtBasis4 u 3 +
        (c 2 + (u + 1) * c 5) • typeEightExtBasis4 u 4 :=
    Subtype.ext (by simpa [f, coe_typeEightExtBasis1, hc1, hc3, hc4] using congrFun hb 2)
  have hf3 : f (typeEightExtBasis1 u 3) =
      (-u * c 0) • typeEightExtBasis4 u 2 + (-(u + 1) * c 1) • typeEightExtBasis4 u 3 +
        (-c 1 - (u + 1) * c 4) • typeEightExtBasis4 u 4 :=
    Subtype.ext (by simpa [f, coe_typeEightExtBasis1, hc2, hc3, hc4] using congrFun hb 3)
  have hf4 : f (typeEightExtBasis1 u 4) = 0 :=
    Subtype.ext (by simpa [f, coe_typeEightExtBasis1] using congrFun hb 4)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change ((typeEightExtBasis4 u).repr (f (typeEightExtBasis1 u i))) j = typeEightGenMat14 u c i j
  fin_cases i <;> fin_cases j <;>
    simp [hf0, hf1, hf2, hf3, hf4, typeEightGenMat14_def, hc0] <;> ring

/-- Matrix representation `(toMatrix ... (gradedPieceHom ... 3))ᵀ = typeEightGenMat25 u c` when
`c_8 ≠ 0` and `c_1 c_8 - c_2 c_6 + c_3 c_5 = 0`. -/
theorem toMatrix_transpose_typeEightGenPiece2 (u : ℝ) {c : Fin 10 → ℝ} (hc7 : c 7 ≠ 0)
    (hrel : c 0 * c 7 - c 1 * c 5 + c 2 * c 4 = 0) :
    (LinearMap.toMatrix (typeEightExtBasis2 u) (typeEightExtBasis5 u)
      (gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
        (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
        (typeEightTwoForm_coboundaryOp_mem u c) 3))ᵀ =
      typeEightGenMat25 u c := by
  have hc0 : c 0 = (c 1 * c 5 - c 2 * c 4) / c 7 := (eq_div_iff hc7).mpr (by linarith)
  let f := gradedPieceHom (dualLiePosGrading ℝ (TypeEightLieAlgebra u)) 3
    (coboundaryOp (dualLieSuperBracket (typeEightBasis u)) (typeEightTwoForm u c))
    (typeEightTwoForm_coboundaryOp_mem u c) 3
  have hb := coboundaryOp_typeEightTwoForm_on_basis2 u c
  have hc5 := coe_typeEightExtBasis5 u 0
  have hrep : ∀ k : Fin 10, f (typeEightExtBasis2 u k) =
      (![(u + 1) * c 7, -(u + 1) * c 5, (u + 1) * c 4, 0, (u + 1) * c 2, -(u + 1) * c 1, 0,
        (u + 1) * c 0, 0, 0] k) • typeEightExtBasis5 u 0 := fun k ↦ Subtype.ext (by
    have hbk := congrFun hb k
    have hck := congrFun (coe_typeEightExtBasis2 u) k
    rw [typeEightTwoBasisVec_def] at hbk; rw [← hck] at hbk; rw [coe_gradedPieceHom_apply]
    refine hbk.trans ?_; fin_cases k <;> simp [hc5])
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change ((typeEightExtBasis5 u).repr (f (typeEightExtBasis2 u i))) j = typeEightGenMat25 u c i j
  fin_cases i <;> fin_cases j <;> simp [hrep, typeEightGenMat25_def, hc0]

/-- Exact rank `rank A(0, 3) = 1` whenever `1 + u ≠ 0` and `c_8 ≠ 0`. -/
theorem rank_typeEightGenMat03 {u : ℝ} (hu : 1 + u ≠ 0) {c : Fin 10 → ℝ} (hc7 : c 7 ≠ 0) :
    (typeEightGenMat03 u c).rank = 1 := by
  have hle : (typeEightGenMat03 u c).rank ≤ 1 := Matrix.rank_le_height (typeEightGenMat03 u c)
  have hne : (u + 1) * c 7 ≠ 0 := mul_ne_zero (by intro h; apply hu; linarith) hc7
  have hdet : ((typeEightGenMat03 u c).submatrix ![0] ![9]).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simpa [typeEightGenMat03_def] using hne
  have hr : ((typeEightGenMat03 u c).submatrix ![0] ![9]).rank = 1 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  exact le_antisymm hle
    (le_trans (by rw [hr]) (Matrix.rank_submatrix_le (typeEightGenMat03 u c) ![0] ![9]))

/-- Exact rank `rank A(1, 4) = 2` whenever `1 + u ≠ 0` and `c_8 ≠ 0`. -/
theorem rank_typeEightGenMat14 {u : ℝ} (hu : 1 + u ≠ 0) {c : Fin 10 → ℝ} (hc7 : c 7 ≠ 0) :
    (typeEightGenMat14 u c).rank = 2 := by
  let P : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of ![
    ![1, 0],
    ![0, 1],
    ![-(c 2 / c 7), -(c 5 / c 7)],
    ![c 1 / c 7, c 4 / c 7],
    ![0, 0]]
  let Q : Matrix (Fin 2) (Fin 5) ℝ := Matrix.of ![
    ![0, -c 4, -u * c 5, -(u + 1) * c 7, -c 7],
    ![0, c 1, u * c 2, 0, -(u + 1) * c 7]]
  have hPQ : typeEightGenMat14 u c = P * Q := by
    have hmul : ∀ a b : ℝ, a / c 7 * (b * c 7) = a * b := fun a b ↦ by
      calc a / c 7 * (b * c 7) = (a / c 7 * c 7) * b := by ring
      _ = a * b := by rw [div_mul_cancel₀ _ hc7]
    have hmulneg : ∀ a : ℝ, a / c 7 * (-c 7) = -a := fun a ↦ by
      calc a / c 7 * (-c 7) = -(a / c 7 * c 7) := by ring
      _ = -a := by rw [div_mul_cancel₀ _ hc7]
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [P, Q, typeEightGenMat14_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ← neg_div, hmul, hmulneg]
      ring1
  have hle : (typeEightGenMat14 u c).rank ≤ 2 := calc
    (typeEightGenMat14 u c).rank = (P * Q).rank := by rw [hPQ]
    _ ≤ Q.rank := Matrix.rank_mul_le_right P Q
    _ ≤ 2 := Matrix.rank_le_height Q
  have hu1 : u + 1 ≠ 0 := fun h ↦ hu (by linarith)
  have hdet : ((typeEightGenMat14 u c).submatrix ![0, 1] ![3, 4]).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hval : ((typeEightGenMat14 u c).submatrix ![0, 1] ![3, 4] 0 0 *
        (typeEightGenMat14 u c).submatrix ![0, 1] ![3, 4] 1 1 -
        (typeEightGenMat14 u c).submatrix ![0, 1] ![3, 4] 0 1 *
        (typeEightGenMat14 u c).submatrix ![0, 1] ![3, 4] 1 0) =
        ((u + 1) * c 7) ^ 2 := by
      simp [typeEightGenMat14_def]; ring
    rw [hval]
    exact pow_ne_zero 2 (mul_ne_zero hu1 hc7)
  have hr : ((typeEightGenMat14 u c).submatrix ![0, 1] ![3, 4]).rank = 2 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  exact le_antisymm hle
    (le_trans (by rw [hr]) (Matrix.rank_submatrix_le (typeEightGenMat14 u c) ![0, 1] ![3, 4]))

/-- Exact rank `rank A(2, 5) = 1` whenever `1 + u ≠ 0` and `c_8 ≠ 0`. -/
theorem rank_typeEightGenMat25 {u : ℝ} (hu : 1 + u ≠ 0) {c : Fin 10 → ℝ} (hc7 : c 7 ≠ 0) :
    (typeEightGenMat25 u c).rank = 1 := by
  have hle : (typeEightGenMat25 u c).rank ≤ 1 := Matrix.rank_le_width (typeEightGenMat25 u c)
  have hne : (u + 1) * c 7 ≠ 0 := mul_ne_zero (by intro h; apply hu; linarith) hc7
  have hdet : ((typeEightGenMat25 u c).submatrix ![0] ![0]).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simpa [typeEightGenMat25_def] using hne
  have hr : ((typeEightGenMat25 u c).submatrix ![0] ![0]).rank = 1 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  exact le_antisymm hle
    (le_trans (by rw [hr]) (Matrix.rank_submatrix_le (typeEightGenMat25 u c) ![0] ![0]))

end TypeEightGeneralRegime

end Papers.arxiv_2306_17409
