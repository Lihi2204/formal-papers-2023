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

public import PaperLib.Algebra.LieSuperalgebra.ExteriorSchouten
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_17409.CoboundaryCohomology

import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The 4-Dimensional Type [1] Lie Algebra, Ordered Multivector Bases, and Poisson Bivectors

This module formalizes the 4-dimensional real Lie algebra of Type [1], its ordered exterior
multivector bases, its Schouten–Nijenhuis bracket and Poisson bivector classification, the explicit
coboundary action `d_π = [π, ·]_S` on multivector basis elements, and the `2 × 2` core rank matrix
from Section 2.1 (Example 2.1) of Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`), under
standard Lean axioms:

1. **The 4-dimensional Type [1] Lie algebra and ordered multivector bases**: defines
   `TypeOneLieAlgebra` on `ℝ^4` with basis `typeOneBasis` (`y_1, y_2, y_3, y_4`) satisfying
   `[y_2, y_4] = y_1` and `[y_3, y_4] = y_2`, proves `LieRing` and `LieAlgebra ℝ` instances, and
   constructs the ordered exterior bases of `⋀[ℝ]^p` and `ExteriorAlgebra.posGrading` in degrees
   `1, 2, 3, 4`.
2. **Schouten half-bracket, Poisson bivectors, coboundary action, and `2 × 2` rank regimes**:
   proves the exact Schouten half-bracket formula on general bivectors `typeOneBivector c`,
   characterizes `[π, π]_S = 0` both by the 4-equation system and by `c 4 = 0 ∧ c 5 = 0`, computes
   `π ∧ π = (2 * c₃ * c₄) • y_{1234}`, proves the explicit action of `d_π` on all basis elements of
   `⋀^1, ⋀^2, ⋀^3`, and determines `Matrix.rank (typeOneSubmat c₂ c₃ c₄)` across all three regimes.

Positive multivector Euler-characteristic results and the matrix / Betti-number cohomology theorems
for `TypeOneLieAlgebra` are established in `Papers.arxiv_2306_17409.TypeOneCohomology`.

## Main declarations

- `posGrading_natCast_eq_exteriorPower`, `posGradingEquivExteriorPower`.
- `TypeOneLieAlgebra`, `typeOneBasis`, `finrank_typeOneLieAlgebra`, `lie_typeOneBasis`.
- `typeOneY`, `typeOneY12`..`typeOneY34`, `typeOneY123`..`typeOneY234`, `typeOneY1234`,
  `typeOneExteriorPowerBasis1`..`typeOneExteriorPowerBasis4`,
  `typeOnePosBasis0`..`typeOnePosBasis3`.
- `typeOneBivector`, `half_schoutenBracket_typeOneBivector`,
  `schoutenBracket_typeOneBivector_eq_zero_iff_eqns`,
  `schoutenBracket_typeOneBivector_eq_zero_iff`.
- `typeOnePoissonBivector`, `schoutenBracket_typeOnePoissonBivector_self`,
  `typeOnePoissonIsCoboundaryOp`, `typeOnePoissonBivector_mul_self`,
  `coboundaryOp_typeOnePoisson_on_basis0`, `coboundaryOp_typeOnePoisson_on_basis1`,
  `coboundaryOp_typeOnePoisson_on_basis2`.
- `typeOneSubmat`, `rank_typeOneSubmat_symplectic`, `rank_typeOneSubmat_zero`,
  `rank_typeOneSubmat_one`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 2.1,  (`lines 489–604`): `TypeOneLieAlgebra`, `typeOneBasis`,
    `typeOneBivector`, `half_schoutenBracket_typeOneBivector`,
    `schoutenBracket_typeOneBivector_eq_zero_iff_eqns`,
    `schoutenBracket_typeOneBivector_eq_zero_iff`, `typeOnePoissonBivector`,
    `typeOnePoissonBivector_mul_self`, `coboundaryOp_typeOnePoisson_on_basis0`,
    `coboundaryOp_typeOnePoisson_on_basis1`, `coboundaryOp_typeOnePoisson_on_basis2`,
    `typeOneSubmat`, `rank_typeOneSubmat_symplectic`, `rank_typeOneSubmat_zero`,
    `rank_typeOneSubmat_one`.

## Formalization Notes

None.
-/

public section

open scoped ExteriorAlgebra Matrix

namespace Papers.arxiv_2306_17409

/-! ### 1. Positive grading identification with exterior powers -/

section PosGradingEquiv

variable (R 𝔪 : Type*) [CommRing R] [LieRing 𝔪] [LieAlgebra R 𝔪]

/-- Degree-`(j : ℤ)` piece of `ExteriorAlgebra.posGrading R 𝔪` equals `⋀[R]^(j + 1) 𝔪`. -/
@[grind =]
theorem posGrading_natCast_eq_exteriorPower (j : ℕ) :
    ExteriorAlgebra.posGrading R 𝔪 (j : ℤ) = ⋀[R]^(j + 1) 𝔪 := by
  rw [ExteriorAlgebra.posGrading_natCast,
    show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
    TauCeti.ExteriorAlgebra.integerGrading_natCast]

/-- Canonical `R`-linear equivalence identifying `ExteriorAlgebra.posGrading R 𝔪 j` with
`⋀[R]^(j + 1) 𝔪` for `j : ℕ`. -/
def posGradingEquivExteriorPower (j : ℕ) :
    ExteriorAlgebra.posGrading R 𝔪 (j : ℤ) ≃ₗ[R] ⋀[R]^(j + 1) 𝔪 :=
  LinearEquiv.ofEq _ _ (posGrading_natCast_eq_exteriorPower R 𝔪 j)

theorem posGradingEquivExteriorPower_def (j : ℕ) :
    posGradingEquivExteriorPower R 𝔪 j =
      LinearEquiv.ofEq _ _ (posGrading_natCast_eq_exteriorPower R 𝔪 j) := by rfl

@[simp, grind =]
theorem coe_posGradingEquivExteriorPower (j : ℕ)
    (x : ExteriorAlgebra.posGrading R 𝔪 (j : ℤ)) :
    (posGradingEquivExteriorPower R 𝔪 j x : ExteriorAlgebra R 𝔪) = x.1 := by rfl

@[simp, grind =]
theorem coe_posGradingEquivExteriorPower_symm (j : ℕ) (x : ⋀[R]^(j + 1) 𝔪) :
    ((posGradingEquivExteriorPower R 𝔪 j).symm x : ExteriorAlgebra R 𝔪) = x.1 := by rfl

end PosGradingEquiv

/-! ### 2. The 4-dimensional Type [1] Lie algebra and ordered multivector bases -/

section TypeOneCarrierAndBases

/-- The 4-dimensional real Lie algebra of Type [1], spanned by `y_1, y_2, y_3, y_4` with nonzero
brackets `[y_2, y_4] = y_1` and `[y_3, y_4] = y_2`. -/
@[ext]
structure TypeOneLieAlgebra where
  /-- Coordinates `(x_1, x_2, x_3, x_4)` in the standard basis `(y_1, y_2, y_3, y_4)`. -/
  coords : Fin 4 → ℝ

namespace TypeOneLieAlgebra

instance instZero : Zero TypeOneLieAlgebra := ⟨⟨0⟩⟩
instance instAdd : Add TypeOneLieAlgebra := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg TypeOneLieAlgebra := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub TypeOneLieAlgebra := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulReal : SMul ℝ TypeOneLieAlgebra := ⟨fun r x ↦ ⟨r • x.coords⟩⟩

@[simp, grind =] theorem zero_coords : (0 : TypeOneLieAlgebra).coords = 0 := by rfl
@[simp, grind =]
theorem add_coords (x y : TypeOneLieAlgebra) : (x + y).coords = x.coords + y.coords := by rfl
@[simp, grind =] theorem neg_coords (x : TypeOneLieAlgebra) : (-x).coords = -x.coords := by rfl
@[simp, grind =]
theorem sub_coords (x y : TypeOneLieAlgebra) : (x - y).coords = x.coords - y.coords := by rfl
@[simp, grind =]
theorem smul_coords (r : ℝ) (x : TypeOneLieAlgebra) : (r • x).coords = r • x.coords := by rfl

instance instAddCommGroup : AddCommGroup TypeOneLieAlgebra where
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

instance instModule : Module ℝ TypeOneLieAlgebra where
  one_smul x := by ext i; exact one_smul ℝ (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul ℝ (x.coords i)

instance instBracket : Bracket TypeOneLieAlgebra TypeOneLieAlgebra where
  bracket x z :=
    ⟨![x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1,
      x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2, 0, 0]⟩

theorem lie_def (x z : TypeOneLieAlgebra) :
    ⁅x, z⁆ =
      ⟨![x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1,
        x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2, 0, 0]⟩ := by rfl

@[simp, grind =]
theorem lie_coords (x z : TypeOneLieAlgebra) :
    ⁅x, z⁆.coords =
      ![x.coords 1 * z.coords 3 - x.coords 3 * z.coords 1,
        x.coords 2 * z.coords 3 - x.coords 3 * z.coords 2, 0, 0] := by rfl

instance instLieRing : LieRing TypeOneLieAlgebra where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp; ring

instance instLieAlgebra : LieAlgebra ℝ TypeOneLieAlgebra where
  lie_smul r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Coordinate `ℝ`-linear equivalence `TypeOneLieAlgebra ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def equivFun : TypeOneLieAlgebra ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := x.coords
  invFun v := ⟨v⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem equivFun_apply (x : TypeOneLieAlgebra) : equivFun x = x.coords := by rfl

@[simp, grind =]
theorem equivFun_symm_apply (v : Fin 4 → ℝ) : (equivFun.symm v).coords = v := by rfl

end TypeOneLieAlgebra

/-- The standard basis `(y_1, y_2, y_3, y_4)` of `TypeOneLieAlgebra`, indexed by `Fin 4`. -/
noncomputable def typeOneBasis : Module.Basis (Fin 4) ℝ TypeOneLieAlgebra :=
  (Pi.basisFun ℝ (Fin 4)).map TypeOneLieAlgebra.equivFun.symm

theorem typeOneBasis_def :
    typeOneBasis = (Pi.basisFun ℝ (Fin 4)).map TypeOneLieAlgebra.equivFun.symm := by rfl

@[simp, grind =]
theorem typeOneBasis_coords (i : Fin 4) : (typeOneBasis i).coords = Pi.single i 1 := by
  simp [typeOneBasis]

@[simp, grind =]
theorem typeOneBasis_repr_apply (x : TypeOneLieAlgebra) (i : Fin 4) :
    typeOneBasis.repr x i = x.coords i := by
  simp [typeOneBasis]

instance instModuleFiniteTypeOneLieAlgebra : Module.Finite ℝ TypeOneLieAlgebra :=
  Module.Finite.equiv TypeOneLieAlgebra.equivFun.symm

instance instModuleFreeTypeOneLieAlgebra : Module.Free ℝ TypeOneLieAlgebra :=
  Module.Free.of_basis typeOneBasis

@[simp]
theorem finrank_typeOneLieAlgebra : Module.finrank ℝ TypeOneLieAlgebra = 4 := by
  rw [Module.finrank_eq_card_basis typeOneBasis, Fintype.card_fin]

/-- Complete bracket table on `typeOneBasis`: `[y_2, y_4] = y_1`, `[y_3, y_4] = y_2`, antisymmetric
partners, and `0` on all remaining basis pairs. -/
@[simp]
theorem lie_typeOneBasis (i j : Fin 4) :
    ⁅typeOneBasis i, typeOneBasis j⁆ =
      if i = 1 ∧ j = 3 then typeOneBasis 0
      else if i = 3 ∧ j = 1 then -typeOneBasis 0
      else if i = 2 ∧ j = 3 then typeOneBasis 1
      else if i = 3 ∧ j = 2 then -typeOneBasis 1
      else 0 := by
  fin_cases i <;> fin_cases j <;> (ext k; fin_cases k <;> simp)

theorem lie_typeOneBasis_one_three : ⁅typeOneBasis 1, typeOneBasis 3⁆ = typeOneBasis 0 := by simp
theorem lie_typeOneBasis_two_three : ⁅typeOneBasis 2, typeOneBasis 3⁆ = typeOneBasis 1 := by simp

/-- Degree-`1` exterior algebra generator `y_{i+1} = ι(typeOneBasis i)`. -/
noncomputable def typeOneY (i : Fin 4) : ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  ExteriorAlgebra.ι ℝ (typeOneBasis i)

theorem typeOneY_def (i : Fin 4) :
    typeOneY i = ExteriorAlgebra.ι ℝ (typeOneBasis i) := by rfl

@[simp]
private lemma ι_typeOneBasis (i : Fin 4) :
    ExteriorAlgebra.ι ℝ (typeOneBasis i) = typeOneY i :=
  (typeOneY_def i).symm

/-- Ordered bivector basis element `y_{12} = y_1 ∧ y_2`. -/
noncomputable def typeOneY12 : ExteriorAlgebra ℝ TypeOneLieAlgebra := typeOneY 0 * typeOneY 1
/-- Ordered bivector basis element `y_{13} = y_1 ∧ y_3`. -/
noncomputable def typeOneY13 : ExteriorAlgebra ℝ TypeOneLieAlgebra := typeOneY 0 * typeOneY 2
/-- Ordered bivector basis element `y_{14} = y_1 ∧ y_4`. -/
noncomputable def typeOneY14 : ExteriorAlgebra ℝ TypeOneLieAlgebra := typeOneY 0 * typeOneY 3
/-- Ordered bivector basis element `y_{23} = y_2 ∧ y_3`. -/
noncomputable def typeOneY23 : ExteriorAlgebra ℝ TypeOneLieAlgebra := typeOneY 1 * typeOneY 2
/-- Ordered bivector basis element `y_{24} = y_2 ∧ y_4`. -/
noncomputable def typeOneY24 : ExteriorAlgebra ℝ TypeOneLieAlgebra := typeOneY 1 * typeOneY 3
/-- Ordered bivector basis element `y_{34} = y_3 ∧ y_4`. -/
noncomputable def typeOneY34 : ExteriorAlgebra ℝ TypeOneLieAlgebra := typeOneY 2 * typeOneY 3

theorem typeOneY12_def : typeOneY12 = typeOneY 0 * typeOneY 1 := by rfl
theorem typeOneY13_def : typeOneY13 = typeOneY 0 * typeOneY 2 := by rfl
theorem typeOneY14_def : typeOneY14 = typeOneY 0 * typeOneY 3 := by rfl
theorem typeOneY23_def : typeOneY23 = typeOneY 1 * typeOneY 2 := by rfl
theorem typeOneY24_def : typeOneY24 = typeOneY 1 * typeOneY 3 := by rfl
theorem typeOneY34_def : typeOneY34 = typeOneY 2 * typeOneY 3 := by rfl

/-- Ordered trivector basis element `y_{123} = y_1 ∧ y_2 ∧ y_3`. -/
noncomputable def typeOneY123 : ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  typeOneY 0 * typeOneY 1 * typeOneY 2
/-- Ordered trivector basis element `y_{124} = y_1 ∧ y_2 ∧ y_4`. -/
noncomputable def typeOneY124 : ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  typeOneY 0 * typeOneY 1 * typeOneY 3
/-- Ordered trivector basis element `y_{134} = y_1 ∧ y_3 ∧ y_4`. -/
noncomputable def typeOneY134 : ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  typeOneY 0 * typeOneY 2 * typeOneY 3
/-- Ordered trivector basis element `y_{234} = y_2 ∧ y_3 ∧ y_4`. -/
noncomputable def typeOneY234 : ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  typeOneY 1 * typeOneY 2 * typeOneY 3

theorem typeOneY123_def : typeOneY123 = typeOneY 0 * typeOneY 1 * typeOneY 2 := by rfl
theorem typeOneY124_def : typeOneY124 = typeOneY 0 * typeOneY 1 * typeOneY 3 := by rfl
theorem typeOneY134_def : typeOneY134 = typeOneY 0 * typeOneY 2 * typeOneY 3 := by rfl
theorem typeOneY234_def : typeOneY234 = typeOneY 1 * typeOneY 2 * typeOneY 3 := by rfl

/-- Top 4-vector basis element `y_{1234} = y_1 ∧ y_2 ∧ y_3 ∧ y_4`. -/
noncomputable def typeOneY1234 : ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  typeOneY 0 * typeOneY 1 * typeOneY 2 * typeOneY 3

theorem typeOneY1234_def :
    typeOneY1234 = typeOneY 0 * typeOneY 1 * typeOneY 2 * typeOneY 3 := by rfl

@[simp]
private lemma typeOneY_mul_self (i : Fin 4) : typeOneY i * typeOneY i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

@[simp]
private lemma mul_typeOneY_self (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) (i : Fin 4) :
    x * typeOneY i * typeOneY i = 0 := by
  rw [mul_assoc, typeOneY_mul_self, mul_zero]

private lemma typeOneY_swap {i j : Fin 4} :
    typeOneY i * typeOneY j = -(typeOneY j * typeOneY i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

private lemma mul_typeOneY_swap (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) (i j : Fin 4) :
    x * typeOneY i * typeOneY j = -(x * typeOneY j * typeOneY i) := by
  rw [mul_assoc, typeOneY_swap, mul_neg, ← mul_assoc]

@[simp] private lemma sw10 : typeOneY 1 * typeOneY 0 = -(typeOneY 0 * typeOneY 1) := typeOneY_swap
@[simp] private lemma sw20 : typeOneY 2 * typeOneY 0 = -(typeOneY 0 * typeOneY 2) := typeOneY_swap
@[simp] private lemma sw21 : typeOneY 2 * typeOneY 1 = -(typeOneY 1 * typeOneY 2) := typeOneY_swap
@[simp] private lemma sw30 : typeOneY 3 * typeOneY 0 = -(typeOneY 0 * typeOneY 3) := typeOneY_swap
@[simp] private lemma sw31 : typeOneY 3 * typeOneY 1 = -(typeOneY 1 * typeOneY 3) := typeOneY_swap
@[simp] private lemma sw32 : typeOneY 3 * typeOneY 2 = -(typeOneY 2 * typeOneY 3) := typeOneY_swap

@[simp] private lemma msw10 (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) :
    x * typeOneY 1 * typeOneY 0 = -(x * typeOneY 0 * typeOneY 1) := mul_typeOneY_swap x 1 0
@[simp] private lemma msw20 (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) :
    x * typeOneY 2 * typeOneY 0 = -(x * typeOneY 0 * typeOneY 2) := mul_typeOneY_swap x 2 0
@[simp] private lemma msw21 (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) :
    x * typeOneY 2 * typeOneY 1 = -(x * typeOneY 1 * typeOneY 2) := mul_typeOneY_swap x 2 1
@[simp] private lemma msw30 (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) :
    x * typeOneY 3 * typeOneY 0 = -(x * typeOneY 0 * typeOneY 3) := mul_typeOneY_swap x 3 0
@[simp] private lemma msw31 (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) :
    x * typeOneY 3 * typeOneY 1 = -(x * typeOneY 1 * typeOneY 3) := mul_typeOneY_swap x 3 1
@[simp] private lemma msw32 (x : ExteriorAlgebra ℝ TypeOneLieAlgebra) :
    x * typeOneY 3 * typeOneY 2 = -(x * typeOneY 2 * typeOneY 3) := mul_typeOneY_swap x 3 2

private def mkOrderEmb {n : ℕ} (v : Fin n → Fin 4) (hmono : StrictMono v) : Fin n ↪o Fin 4 :=
  ⟨⟨v, hmono.injective⟩, hmono.le_iff_le⟩

private def mkEmb2 (a b : Fin 4) (h : a < b) : Fin 2 ↪o Fin 4 :=
  mkOrderEmb ![a, b] (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [h] at hij ⊢)

private def mkEmb3 (a b c : Fin 4) (h1 : a < b) (h2 : b < c) : Fin 3 ↪o Fin 4 :=
  mkOrderEmb ![a, b, c]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [h1, h2, h1.trans h2] at hij ⊢)

private def fin4OrderEmb1 : Fin 4 → (Fin 1 ↪o Fin 4) := fun a ↦
  mkOrderEmb ![a] (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)

private def fin6OrderEmb2 : Fin 6 → (Fin 2 ↪o Fin 4)
  | 0 => mkEmb2 0 1 (by decide) | 1 => mkEmb2 0 2 (by decide) | 2 => mkEmb2 0 3 (by decide)
  | 3 => mkEmb2 1 2 (by decide) | 4 => mkEmb2 1 3 (by decide) | 5 => mkEmb2 2 3 (by decide)

private def fin4OrderEmb3 : Fin 4 → (Fin 3 ↪o Fin 4)
  | 0 => mkEmb3 0 1 2 (by decide) (by decide) | 1 => mkEmb3 0 1 3 (by decide) (by decide)
  | 2 => mkEmb3 0 2 3 (by decide) (by decide) | 3 => mkEmb3 1 2 3 (by decide) (by decide)

private def fin1OrderEmb4 : Fin 1 → (Fin 4 ↪o Fin 4) := fun _ ↦ mkOrderEmb id strictMono_id

private lemma fin4OrderEmb1_inj : Function.Injective fin4OrderEmb1 :=
  fun _ _ h ↦ congrArg (fun g : Fin 1 ↪o Fin 4 ↦ g 0) h

private lemma fin6OrderEmb2_inj : Function.Injective fin6OrderEmb2 := fun i j h ↦ by
  have hp : ((fin6OrderEmb2 i) 0, (fin6OrderEmb2 i) 1) =
      ((fin6OrderEmb2 j) 0, (fin6OrderEmb2 j) 1) := by rw [h]
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hp (by decide)

private lemma fin4OrderEmb3_inj : Function.Injective fin4OrderEmb3 := fun i j h ↦ by
  have ht : ((fin4OrderEmb3 i) 0, (fin4OrderEmb3 i) 1, (fin4OrderEmb3 i) 2) =
      ((fin4OrderEmb3 j) 0, (fin4OrderEmb3 j) 1, (fin4OrderEmb3 j) 2) := by rw [h]
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd ht (by decide)

private lemma fin1OrderEmb4_inj : Function.Injective fin1OrderEmb4 :=
  fun i j _ ↦ Subsingleton.elim i j

private lemma card_powersetCard_fin4 (n : ℕ) :
    Fintype.card (Set.powersetCard (Fin 4) n) = Nat.choose 4 n := by
  rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def mkExtPowerBasis {n m : ℕ} (f : Fin m → (Fin n ↪o Fin 4))
    (hinj : Function.Injective f) (hm : m = Nat.choose 4 n) :
    Module.Basis (Fin m) ℝ (⋀[ℝ]^n TypeOneLieAlgebra) :=
  (typeOneBasis.exteriorPower n).reindex
    (((Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by
        rw [Fintype.card_fin, Fintype.card_congr Set.powersetCard.ofFinEmbEquiv,
          card_powersetCard_fin4, hm]⟩)).trans
      Set.powersetCard.ofFinEmbEquiv).symm)

private lemma coe_mkExtPowerBasis {n m : ℕ} (f : Fin m → (Fin n ↪o Fin 4))
    (hinj : Function.Injective f) (hm : m = Nat.choose 4 n) (k : Fin m) :
    (mkExtPowerBasis f hinj hm k : ExteriorAlgebra ℝ TypeOneLieAlgebra) =
      ExteriorAlgebra.ιMulti ℝ n (typeOneBasis ∘ f k) := by
  simp [mkExtPowerBasis, exteriorPower.ιMulti_family]

/-- Ordered basis of `⋀[ℝ]^1 TypeOneLieAlgebra` (`y_1, y_2, y_3, y_4`). -/
noncomputable def typeOneExteriorPowerBasis1 :
    Module.Basis (Fin 4) ℝ (⋀[ℝ]^1 TypeOneLieAlgebra) :=
  mkExtPowerBasis fin4OrderEmb1 fin4OrderEmb1_inj rfl

/-- Ordered basis of `⋀[ℝ]^2 TypeOneLieAlgebra` (`y_{12}..y_{34}`). -/
noncomputable def typeOneExteriorPowerBasis2 :
    Module.Basis (Fin 6) ℝ (⋀[ℝ]^2 TypeOneLieAlgebra) :=
  mkExtPowerBasis fin6OrderEmb2 fin6OrderEmb2_inj rfl

/-- Ordered basis of `⋀[ℝ]^3 TypeOneLieAlgebra` (`y_{123}..y_{234}`). -/
noncomputable def typeOneExteriorPowerBasis3 :
    Module.Basis (Fin 4) ℝ (⋀[ℝ]^3 TypeOneLieAlgebra) :=
  mkExtPowerBasis fin4OrderEmb3 fin4OrderEmb3_inj rfl

/-- Ordered basis of `⋀[ℝ]^4 TypeOneLieAlgebra` (`y_{1234}`). -/
noncomputable def typeOneExteriorPowerBasis4 :
    Module.Basis (Fin 1) ℝ (⋀[ℝ]^4 TypeOneLieAlgebra) :=
  mkExtPowerBasis fin1OrderEmb4 fin1OrderEmb4_inj rfl

/-- Ordered basis of `ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 0` (`y_1..y_4`). -/
noncomputable def typeOnePosBasis0 :
    Module.Basis (Fin 4) ℝ (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 0) :=
  typeOneExteriorPowerBasis1.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 0).symm

theorem typeOnePosBasis0_def :
    typeOnePosBasis0 =
      typeOneExteriorPowerBasis1.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 0).symm := by
  rfl

/-- Ordered basis of `ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 1` (`y_{12}..y_{34}`). -/
noncomputable def typeOnePosBasis1 :
    Module.Basis (Fin 6) ℝ (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 1) :=
  typeOneExteriorPowerBasis2.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 1).symm

theorem typeOnePosBasis1_def :
    typeOnePosBasis1 =
      typeOneExteriorPowerBasis2.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 1).symm := by
  rfl

/-- Ordered basis of `ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 2` (`y_{123}..y_{234}`). -/
noncomputable def typeOnePosBasis2 :
    Module.Basis (Fin 4) ℝ (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 2) :=
  typeOneExteriorPowerBasis3.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 2).symm

theorem typeOnePosBasis2_def :
    typeOnePosBasis2 =
      typeOneExteriorPowerBasis3.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 2).symm := by
  rfl

/-- Ordered basis of `ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 3` (`y_{1234}`). -/
noncomputable def typeOnePosBasis3 :
    Module.Basis (Fin 1) ℝ (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra 3) :=
  typeOneExteriorPowerBasis4.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 3).symm

theorem typeOnePosBasis3_def :
    typeOnePosBasis3 =
      typeOneExteriorPowerBasis4.map (posGradingEquivExteriorPower ℝ TypeOneLieAlgebra 3).symm := by
  rfl

private lemma ιMulti_one_eq {L : Type*} [AddCommGroup L] [Module ℝ L] (v : Fin 1 → L) :
    ExteriorAlgebra.ιMulti ℝ 1 v = ExteriorAlgebra.ι ℝ (v 0) := by
  simp [ExteriorAlgebra.ιMulti_succ_apply]

private lemma ιMulti_two_eq {L : Type*} [AddCommGroup L] [Module ℝ L] (v : Fin 2 → L) :
    ExteriorAlgebra.ιMulti ℝ 2 v = ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, ιMulti_one_eq]; rfl

private lemma ιMulti_three_eq {L : Type*} [AddCommGroup L] [Module ℝ L] (v : Fin 3 → L) :
    ExteriorAlgebra.ιMulti ℝ 3 v =
      ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) * ExteriorAlgebra.ι ℝ (v 2) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, ιMulti_two_eq, mul_assoc]; rfl

private lemma ιMulti_four_eq {L : Type*} [AddCommGroup L] [Module ℝ L] (v : Fin 4 → L) :
    ExteriorAlgebra.ιMulti ℝ 4 v =
      ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (v 1) *
        ExteriorAlgebra.ι ℝ (v 2) * ExteriorAlgebra.ι ℝ (v 3) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, ιMulti_three_eq]
  simp only [Matrix.vecTail, mul_assoc]; rfl

@[simp, grind =]
theorem coe_typeOneExteriorPowerBasis1 (i : Fin 4) :
    (typeOneExteriorPowerBasis1 i : ExteriorAlgebra ℝ TypeOneLieAlgebra) = typeOneY i :=
  (coe_mkExtPowerBasis fin4OrderEmb1 fin4OrderEmb1_inj rfl i).trans
    (by rw [ιMulti_one_eq]; fin_cases i <;> rfl)

@[simp, grind =]
theorem coe_typeOneExteriorPowerBasis2 (m : Fin 6) :
    (typeOneExteriorPowerBasis2 m : ExteriorAlgebra ℝ TypeOneLieAlgebra) =
      ![typeOneY12, typeOneY13, typeOneY14, typeOneY23, typeOneY24, typeOneY34] m :=
  (coe_mkExtPowerBasis fin6OrderEmb2 fin6OrderEmb2_inj rfl m).trans
    (by rw [ιMulti_two_eq]; fin_cases m <;> rfl)

@[simp, grind =]
theorem coe_typeOneExteriorPowerBasis3 (m : Fin 4) :
    (typeOneExteriorPowerBasis3 m : ExteriorAlgebra ℝ TypeOneLieAlgebra) =
      ![typeOneY123, typeOneY124, typeOneY134, typeOneY234] m :=
  (coe_mkExtPowerBasis fin4OrderEmb3 fin4OrderEmb3_inj rfl m).trans
    (by rw [ιMulti_three_eq]; fin_cases m <;> rfl)

@[simp, grind =]
theorem coe_typeOneExteriorPowerBasis4 (m : Fin 1) :
    (typeOneExteriorPowerBasis4 m : ExteriorAlgebra ℝ TypeOneLieAlgebra) = typeOneY1234 := by
  fin_cases m
  exact (coe_mkExtPowerBasis fin1OrderEmb4 fin1OrderEmb4_inj rfl 0).trans
    (by rw [ιMulti_four_eq]; rfl)

@[simp, grind =]
theorem coe_typeOnePosBasis0 (i : Fin 4) :
    (typeOnePosBasis0 i : ExteriorAlgebra ℝ TypeOneLieAlgebra) = typeOneY i := by
  rw [typeOnePosBasis0_def, Module.Basis.map_apply, coe_posGradingEquivExteriorPower_symm,
    coe_typeOneExteriorPowerBasis1]

@[simp, grind =]
theorem coe_typeOnePosBasis1 (m : Fin 6) :
    (typeOnePosBasis1 m : ExteriorAlgebra ℝ TypeOneLieAlgebra) =
      ![typeOneY12, typeOneY13, typeOneY14, typeOneY23, typeOneY24, typeOneY34] m := by
  rw [typeOnePosBasis1_def, Module.Basis.map_apply, coe_posGradingEquivExteriorPower_symm,
    coe_typeOneExteriorPowerBasis2]

@[simp, grind =]
theorem coe_typeOnePosBasis2 (m : Fin 4) :
    (typeOnePosBasis2 m : ExteriorAlgebra ℝ TypeOneLieAlgebra) =
      ![typeOneY123, typeOneY124, typeOneY134, typeOneY234] m := by
  rw [typeOnePosBasis2_def, Module.Basis.map_apply, coe_posGradingEquivExteriorPower_symm,
    coe_typeOneExteriorPowerBasis3]

@[simp, grind =]
theorem coe_typeOnePosBasis3 (m : Fin 1) :
    (typeOnePosBasis3 m : ExteriorAlgebra ℝ TypeOneLieAlgebra) = typeOneY1234 := by
  rw [typeOnePosBasis3_def, Module.Basis.map_apply, coe_posGradingEquivExteriorPower_symm,
    coe_typeOneExteriorPowerBasis4]

end TypeOneCarrierAndBases

/-! ### 3. Schouten half-bracket, Poisson bivectors, coboundary action, and `2 × 2` core rank -/

section TypeOnePoissonBivectors

/-- General bivector `π = c_1 y_{12} + c_2 y_{13} + c_3 y_{14} + c_4 y_{23} + c_5 y_{24} +
c_6 y_{34}` on `TypeOneLieAlgebra`. -/
noncomputable def typeOneBivector (c : Fin 6 → ℝ) : ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  c 0 • typeOneY12 + c 1 • typeOneY13 + c 2 • typeOneY14 +
    c 3 • typeOneY23 + c 4 • typeOneY24 + c 5 • typeOneY34

theorem typeOneBivector_def (c : Fin 6 → ℝ) :
    typeOneBivector c =
      c 0 • typeOneY12 + c 1 • typeOneY13 + c 2 • typeOneY14 +
        c 3 • typeOneY23 + c 4 • typeOneY24 + c 5 • typeOneY34 := by rfl

theorem typeOneBivector_mem_exteriorPower (c : Fin 6 → ℝ) :
    typeOneBivector c ∈ ⋀[ℝ]^2 TypeOneLieAlgebra := by
  have hm : ∀ m : Fin 6,
      (![typeOneY12, typeOneY13, typeOneY14, typeOneY23, typeOneY24, typeOneY34] m) ∈
        ⋀[ℝ]^2 TypeOneLieAlgebra := fun m ↦ by
    rw [← coe_typeOneExteriorPowerBasis2 m]; exact (typeOneExteriorPowerBasis2 m).2
  rw [typeOneBivector_def]
  exact add_mem (add_mem (add_mem (add_mem (add_mem
    (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
    (Submodule.smul_mem _ _ (hm 2))) (Submodule.smul_mem _ _ (hm 3)))
    (Submodule.smul_mem _ _ (hm 4))) (Submodule.smul_mem _ _ (hm 5))

private lemma schouten_typeOneY_two_one (a b d : Fin 4) :
    ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
        (typeOneY a * typeOneY b) (typeOneY d) =
      ExteriorAlgebra.ι ℝ ⁅typeOneBasis a, typeOneBasis d⁆ * typeOneY b -
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis b, typeOneBasis d⁆ * typeOneY a := by
  have h2 : typeOneY a * typeOneY b =
      ExteriorAlgebra.ιMulti ℝ 2 ![typeOneBasis a, typeOneBasis b] := by
    rw [ιMulti_two_eq]; rfl
  rw [h2, typeOneY_def d, ExteriorAlgebra.schoutenBracket_ιMulti_ι, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

private lemma schouten_typeOneY_two_two (a b d e : Fin 4) :
    ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
        (typeOneY a * typeOneY b) (typeOneY d * typeOneY e) =
      ExteriorAlgebra.ι ℝ ⁅typeOneBasis a, typeOneBasis d⁆ * typeOneY b * typeOneY e -
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis b, typeOneBasis d⁆ * typeOneY a * typeOneY e -
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis a, typeOneBasis e⁆ * typeOneY b * typeOneY d +
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis b, typeOneBasis e⁆ * typeOneY a * typeOneY d := by
  have h1 : typeOneY a * typeOneY b =
      ExteriorAlgebra.ιMulti ℝ 2 ![typeOneBasis a, typeOneBasis b] := by
    rw [ιMulti_two_eq]; rfl
  have h2 : typeOneY d * typeOneY e =
      ExteriorAlgebra.ιMulti ℝ 2 ![typeOneBasis d, typeOneBasis e] := by
    rw [ιMulti_two_eq]; rfl
  rw [h1, h2, ExteriorAlgebra.schoutenBracket_ιMulti_mul_ιMulti, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, ιMulti_one_eq, Function.comp_apply,
    show (0 : Fin 2).succAbove 0 = 1 from rfl, show (1 : Fin 2).succAbove 0 = 0 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, ι_typeOneBasis]
  norm_num; abel

private lemma schouten_typeOneY_two_three (a b d e f : Fin 4) :
    ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
        (typeOneY a * typeOneY b) (typeOneY d * typeOneY e * typeOneY f) =
      ExteriorAlgebra.ι ℝ ⁅typeOneBasis a, typeOneBasis d⁆ * typeOneY b *
          (typeOneY e * typeOneY f) -
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis b, typeOneBasis d⁆ * typeOneY a *
          (typeOneY e * typeOneY f) -
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis a, typeOneBasis e⁆ * typeOneY b *
          (typeOneY d * typeOneY f) +
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis b, typeOneBasis e⁆ * typeOneY a *
          (typeOneY d * typeOneY f) +
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis a, typeOneBasis f⁆ * typeOneY b *
          (typeOneY d * typeOneY e) -
        ExteriorAlgebra.ι ℝ ⁅typeOneBasis b, typeOneBasis f⁆ * typeOneY a *
          (typeOneY d * typeOneY e) := by
  have h1 : typeOneY a * typeOneY b =
      ExteriorAlgebra.ιMulti ℝ 2 ![typeOneBasis a, typeOneBasis b] := by
    rw [ιMulti_two_eq]; rfl
  have h2 : typeOneY d * typeOneY e * typeOneY f =
      ExteriorAlgebra.ιMulti ℝ 3 ![typeOneBasis d, typeOneBasis e, typeOneBasis f] := by
    rw [ιMulti_three_eq]; rfl
  rw [h1, h2, ExteriorAlgebra.schoutenBracket_ιMulti_mul_ιMulti, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ιMulti_one_eq, ιMulti_two_eq,
    Function.comp_apply, show (2 : Fin 3).succAbove 1 = 1 from rfl]
  norm_num; abel

/-- Exact Schouten half-bracket formula `[π, π]_S / 2` for `π = typeOneBivector c`. -/
theorem half_schoutenBracket_typeOneBivector (c : Fin 6 → ℝ) :
    (1 / 2 : ℝ) •
        ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
          (typeOneBivector c) (typeOneBivector c) =
      (-c 1 * c 5 + c 3 * c 4) • typeOneY123 + (-c 2 * c 5 + c 4 ^ 2) • typeOneY124 +
        (c 4 * c 5) • typeOneY134 + c 5 ^ 2 • typeOneY234 := by
  let sb := ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra (typeOneBivector c)
  have h0 : sb typeOneY12 = 0 := by
    simp [sb, typeOneBivector_def, typeOneY12_def, typeOneY13_def, typeOneY14_def, typeOneY23_def,
      typeOneY24_def, typeOneY34_def, schouten_typeOneY_two_two]
  have h1 : sb typeOneY13 = -(c 5 • typeOneY123) := by
    simp [sb, typeOneBivector_def, typeOneY12_def, typeOneY13_def, typeOneY14_def, typeOneY23_def,
      typeOneY24_def, typeOneY34_def, schouten_typeOneY_two_two, typeOneY123_def]
  have h2 : sb typeOneY14 = -(c 5 • typeOneY124) := by
    simp [sb, typeOneBivector_def, typeOneY12_def, typeOneY13_def, typeOneY14_def, typeOneY23_def,
      typeOneY24_def, typeOneY34_def, schouten_typeOneY_two_two, typeOneY124_def]
  have h3 : sb typeOneY23 = c 4 • typeOneY123 := by
    simp [sb, typeOneBivector_def, typeOneY12_def, typeOneY13_def, typeOneY14_def, typeOneY23_def,
      typeOneY24_def, typeOneY34_def, schouten_typeOneY_two_two, typeOneY123_def]
  have h4 : sb typeOneY24 =
      c 3 • typeOneY123 + (c 4 • typeOneY124 + c 4 • typeOneY124) + c 5 • typeOneY134 := by
    simp [sb, typeOneBivector_def, typeOneY12_def, typeOneY13_def, typeOneY14_def, typeOneY23_def,
      typeOneY24_def, typeOneY34_def, schouten_typeOneY_two_two, typeOneY123_def, typeOneY124_def,
      typeOneY134_def]
  have h5 : sb typeOneY34 = -(c 1 • typeOneY123) + -(c 2 • typeOneY124) + c 4 • typeOneY134 +
      (c 5 • typeOneY234 + c 5 • typeOneY234) := by
    simp [sb, typeOneBivector_def, typeOneY12_def, typeOneY13_def, typeOneY14_def, typeOneY23_def,
      typeOneY24_def, typeOneY34_def, schouten_typeOneY_two_two, typeOneY123_def, typeOneY124_def,
      typeOneY134_def, typeOneY234_def]
  change (1 / 2 : ℝ) • sb (typeOneBivector c) = _
  rw [typeOneBivector_def]
  simp only [map_add, map_smul, h0, h1, h2, h3, h4, h5]
  match_scalars <;> ring

private lemma trivector_linComb_eq_zero_iff (a₀ a₁ a₂ a₃ : ℝ) :
    a₀ • typeOneY123 + a₁ • typeOneY124 + a₂ • typeOneY134 + a₃ • typeOneY234 = 0 ↔
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ ↦ by simp [h0, h1, h2, h3]⟩
  have hsub : a₀ • typeOnePosBasis2 0 + a₁ • typeOnePosBasis2 1 +
      a₂ • typeOnePosBasis2 2 + a₃ • typeOnePosBasis2 3 = 0 := Subtype.ext <| by
    simpa [coe_typeOnePosBasis2] using h
  have hr := congrArg typeOnePosBasis2.repr hsub
  simp only [map_add, map_smul, Module.Basis.repr_self, map_zero] at hr
  exact ⟨by simpa using DFunLike.congr_fun hr 0, by simpa using DFunLike.congr_fun hr 1,
    by simpa using DFunLike.congr_fun hr 2, by simpa using DFunLike.congr_fun hr 3⟩

/-- System of four polynomial equations characterizing `[π, π]_S = 0` for
`π = typeOneBivector c`. -/
theorem schoutenBracket_typeOneBivector_eq_zero_iff_eqns (c : Fin 6 → ℝ) :
    ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
        (typeOneBivector c) (typeOneBivector c) = 0 ↔
      (-c 1 * c 5 + c 3 * c 4 = 0 ∧ -c 2 * c 5 + c 4 ^ 2 = 0 ∧
        c 4 * c 5 = 0 ∧ c 5 ^ 2 = 0) := by
  have hhalf : ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
        (typeOneBivector c) (typeOneBivector c) = 0 ↔
      (1 / 2 : ℝ) • ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
        (typeOneBivector c) (typeOneBivector c) = 0 :=
    ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ by simpa [smul_smul] using congrArg ((2 : ℝ) • ·) h⟩
  rw [hhalf, half_schoutenBracket_typeOneBivector, trivector_linComb_eq_zero_iff]

/-- Solved Poisson condition on `TypeOneLieAlgebra`: `[π, π]_S = 0 ↔ c 4 = 0 ∧ c 5 = 0`. -/
theorem schoutenBracket_typeOneBivector_eq_zero_iff (c : Fin 6 → ℝ) :
    ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
        (typeOneBivector c) (typeOneBivector c) = 0 ↔
      c 4 = 0 ∧ c 5 = 0 := by
  rw [schoutenBracket_typeOneBivector_eq_zero_iff_eqns]
  refine ⟨fun ⟨_, h2, _, h4⟩ ↦ ?_, fun ⟨hc4, hc5⟩ ↦ by simp [hc4, hc5]⟩
  have hc5 : c 5 = 0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h4
  rw [hc5, mul_zero, zero_add] at h2
  exact ⟨pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h2, hc5⟩

/-- The general 4-parameter Poisson bivector `π = c₁ y_{12} + c₂ y_{13} + c₃ y_{14} + c₄ y_{23}`. -/
noncomputable def typeOnePoissonBivector (c₁ c₂ c₃ c₄ : ℝ) :
    ExteriorAlgebra ℝ TypeOneLieAlgebra :=
  c₁ • typeOneY12 + c₂ • typeOneY13 + c₃ • typeOneY14 + c₄ • typeOneY23

theorem typeOnePoissonBivector_def (c₁ c₂ c₃ c₄ : ℝ) :
    typeOnePoissonBivector c₁ c₂ c₃ c₄ =
      c₁ • typeOneY12 + c₂ • typeOneY13 + c₃ • typeOneY14 + c₄ • typeOneY23 := by rfl

theorem typeOnePoissonBivector_eq_typeOneBivector (c₁ c₂ c₃ c₄ : ℝ) :
    typeOnePoissonBivector c₁ c₂ c₃ c₄ = typeOneBivector ![c₁, c₂, c₃, c₄, 0, 0] := by
  simp [typeOnePoissonBivector_def, typeOneBivector_def]

theorem typeOnePoissonBivector_mem (c₁ c₂ c₃ c₄ : ℝ) :
    typeOnePoissonBivector c₁ c₂ c₃ c₄ ∈ ⋀[ℝ]^2 TypeOneLieAlgebra := by
  rw [typeOnePoissonBivector_eq_typeOneBivector]
  exact typeOneBivector_mem_exteriorPower _

@[simp, grind =]
theorem schoutenBracket_typeOnePoissonBivector_self (c₁ c₂ c₃ c₄ : ℝ) :
    ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra
      (typeOnePoissonBivector c₁ c₂ c₃ c₄) (typeOnePoissonBivector c₁ c₂ c₃ c₄) = 0 := by
  rw [typeOnePoissonBivector_eq_typeOneBivector, schoutenBracket_typeOneBivector_eq_zero_iff]
  simp

/-- Degree-`1` coboundary operator witness for `d_π` on `TypeOneLieAlgebra`. -/
theorem typeOnePoissonIsCoboundaryOp (c₁ c₂ c₃ c₄ : ℝ) :
    IsCoboundaryOp (ExteriorAlgebra.posGrading ℝ TypeOneLieAlgebra) 1
      (coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
        (typeOnePoissonBivector c₁ c₂ c₃ c₄)) := by
  let _ : HasUniqueDiv (ExteriorAlgebra ℝ TypeOneLieAlgebra) :=
    HasUniqueDiv.of_isTorsionFree ℝ (ExteriorAlgebra ℝ TypeOneLieAlgebra)
  exact multivector_isCoboundaryOp_posGrading (by decide : Even 2) (by decide : 0 < 2)
    (typeOnePoissonBivector_mem c₁ c₂ c₃ c₄)
    (schoutenBracket_typeOnePoissonBivector_self c₁ c₂ c₃ c₄)

/-- Exterior wedge square `π ∧ π = 2 c₃ c₄ y_{1234}` of `typeOnePoissonBivector c₁ c₂ c₃ c₄`. -/
theorem typeOnePoissonBivector_mul_self (c₁ c₂ c₃ c₄ : ℝ) :
    typeOnePoissonBivector c₁ c₂ c₃ c₄ * typeOnePoissonBivector c₁ c₂ c₃ c₄ =
      (2 * c₃ * c₄) • typeOneY1234 := by
  calc
    typeOnePoissonBivector c₁ c₂ c₃ c₄ * typeOnePoissonBivector c₁ c₂ c₃ c₄
      = c₃ • c₄ • typeOneY1234 + c₄ • c₃ • typeOneY1234 := by
        rw [typeOnePoissonBivector_def, typeOneY12_def, typeOneY13_def, typeOneY14_def,
          typeOneY23_def, typeOneY1234_def]
        simp [add_mul, mul_add, ← mul_assoc]
    _ = (2 * c₃ * c₄) • typeOneY1234 := by match_scalars; ring

/-- Explicit action of `d_π` on `[y_1, y_2, y_3, y_4]`. -/
theorem coboundaryOp_typeOnePoisson_on_basis0 (c₁ c₂ c₃ c₄ : ℝ) :
    (fun i : Fin 4 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄) (typeOneY i)) =
      ![0, 0, -c₃ • typeOneY12, c₄ • typeOneY13 + c₂ • typeOneY12] := by
  rw [add_comm (c₄ • typeOneY13) (c₂ • typeOneY12)]
  ext i; fin_cases i <;>
    simp [coboundaryOp_apply, typeOnePoissonBivector_def, typeOneY12_def, typeOneY13_def,
      typeOneY14_def, typeOneY23_def, schouten_typeOneY_two_one]

/-- Explicit action of `d_π` on `[y_{12}, y_{13}, y_{14}, y_{23}, y_{24}, y_{34}]`. -/
theorem coboundaryOp_typeOnePoisson_on_basis1 (c₁ c₂ c₃ c₄ : ℝ) :
    (fun m : Fin 6 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)
          (![typeOneY12, typeOneY13, typeOneY14, typeOneY23, typeOneY24, typeOneY34] m)) =
      ![0, 0, 0, 0, c₄ • typeOneY123, -c₂ • typeOneY123 - c₃ • typeOneY124] := by
  ext m; fin_cases m <;>
  · simp [coboundaryOp_apply, typeOnePoissonBivector_def, typeOneY12_def, typeOneY13_def,
      typeOneY14_def, typeOneY23_def, typeOneY24_def, typeOneY34_def, typeOneY123_def,
      typeOneY124_def, schouten_typeOneY_two_two, sub_eq_add_neg]

/-- Explicit action of `d_π` on `[y_{123}, y_{124}, y_{134}, y_{234}]`. -/
theorem coboundaryOp_typeOnePoisson_on_basis2 (c₁ c₂ c₃ c₄ : ℝ) :
    (fun m : Fin 4 ↦
        coboundaryOp (ExteriorAlgebra.schoutenBracket ℝ TypeOneLieAlgebra)
          (typeOnePoissonBivector c₁ c₂ c₃ c₄)
          (![typeOneY123, typeOneY124, typeOneY134, typeOneY234] m)) =
      ![0, 0, 0, 0] := by
  ext m; fin_cases m <;>
  · simp [coboundaryOp_apply, typeOnePoissonBivector_def, typeOneY12_def, typeOneY13_def,
      typeOneY14_def, typeOneY23_def, typeOneY123_def, typeOneY124_def, typeOneY134_def,
      typeOneY234_def, schouten_typeOneY_two_three, ← mul_assoc]

/-- The `2 × 2` core matrix `![![c₂, c₃], ![c₄, 0]]` governing `rank A(1, 2)` and `rank A(2, 3)`. -/
def typeOneSubmat (c₂ c₃ c₄ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![c₂, c₃], ![c₄, 0]]

theorem typeOneSubmat_def (c₂ c₃ c₄ : ℝ) :
    typeOneSubmat c₂ c₃ c₄ = Matrix.of ![![c₂, c₃], ![c₄, 0]] := by rfl

/-- In the symplectic regime `c₃ * c₄ ≠ 0`, `typeOneSubmat c₂ c₃ c₄` has rank `2`. -/
theorem rank_typeOneSubmat_symplectic {c₂ c₃ c₄ : ℝ} (hc : c₃ * c₄ ≠ 0) :
    (typeOneSubmat c₂ c₃ c₄).rank = 2 := by
  have hdet : (typeOneSubmat c₂ c₃ c₄).det ≠ 0 := by
    rw [typeOneSubmat_def, Matrix.det_fin_two]; simpa [mul_zero, zero_sub, neg_eq_zero] using hc
  simpa using Matrix.rank_of_det_ne_zero hdet

/-- When `c₃ = c₄ = c₂ = 0`, `typeOneSubmat c₂ c₃ c₄` has rank `0`. -/
theorem rank_typeOneSubmat_zero {c₂ c₃ c₄ : ℝ}
    (hc₃ : c₃ = 0) (hc₄ : c₄ = 0) (hc₂ : c₂ = 0) :
    (typeOneSubmat c₂ c₃ c₄).rank = 0 := by
  have hz : typeOneSubmat c₂ c₃ c₄ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [typeOneSubmat_def, hc₂, hc₃, hc₄]
  rw [hz, Matrix.rank_zero]

private lemma one_le_rank_of_entry_ne_zero {B : Matrix (Fin 2) (Fin 2) ℝ} (i j : Fin 2)
    (hij : B i j ≠ 0) : 1 ≤ B.rank := by
  have hdet : (B.submatrix ![i] ![j]).det ≠ 0 := by rw [Matrix.det_fin_one]; exact hij
  have hr : (B.submatrix ![i] ![j]).rank = 1 := by simpa using Matrix.rank_of_det_ne_zero hdet
  rw [← hr]; exact Matrix.rank_submatrix_le B ![i] ![j]

/-- In the rank-`1` regime `(c₃ = 0 ∧ c₄ = 0 ∧ c₂ ≠ 0) ∨ (c₃ * c₄ = 0 ∧ c₃ ^ 2 + c₄ ^ 2 > 0)`,
`typeOneSubmat c₂ c₃ c₄` has rank `1`. -/
theorem rank_typeOneSubmat_one {c₂ c₃ c₄ : ℝ}
    (h : (c₃ = 0 ∧ c₄ = 0 ∧ c₂ ≠ 0) ∨ (c₃ * c₄ = 0 ∧ c₃ ^ 2 + c₄ ^ 2 > 0)) :
    (typeOneSubmat c₂ c₃ c₄).rank = 1 := by
  have hprod : c₃ * c₄ = 0 := by
    rcases h with ⟨hc₃, _, _⟩ | ⟨hp, _⟩
    · simp [hc₃]
    · exact hp
  have hle : (typeOneSubmat c₂ c₃ c₄).rank ≤ 1 := by
    rcases mul_eq_zero.mp hprod with rfl | rfl
    · have hv : typeOneSubmat c₂ 0 c₄ = Matrix.vecMulVec ![c₂, c₄] ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [typeOneSubmat_def, Matrix.vecMulVec_apply]
      rw [hv]; exact Matrix.rank_vecMulVec_le _ _
    · have hv : typeOneSubmat c₂ c₃ 0 = Matrix.vecMulVec ![1, 0] ![c₂, c₃] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [typeOneSubmat_def, Matrix.vecMulVec_apply]
      rw [hv]; exact Matrix.rank_vecMulVec_le _ _
  have hge : 1 ≤ (typeOneSubmat c₂ c₃ c₄).rank := by
    rcases h with ⟨_, _, hc₂⟩ | ⟨_, hpos⟩
    · exact one_le_rank_of_entry_ne_zero 0 0 (by simpa [typeOneSubmat_def] using hc₂)
    · by_cases hc₃ : c₃ = 0
      · have hc₄ : c₄ ≠ 0 := fun hc₄ ↦ by simp [hc₃, hc₄] at hpos
        exact one_le_rank_of_entry_ne_zero 1 0 (by simpa [typeOneSubmat_def] using hc₄)
      · exact one_le_rank_of_entry_ne_zero 0 1 (by simpa [typeOneSubmat_def] using hc₃)
  exact le_antisymm hle hge

end TypeOnePoissonBivectors

end Papers.arxiv_2306_17409
